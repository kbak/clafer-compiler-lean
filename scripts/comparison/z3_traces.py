#!/usr/bin/env python3
"""Check actual Z3 temporal traces (bounded, k-induction, l2s) with Lean and Alloy."""
import argparse
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import xml.etree.ElementTree as ET

import behavioral_source as bs
from behavioral_observation import Observation, Undefined
import choco_build
import compare

oracle = compare.oracle
ROOT = oracle.ROOT
MODES = ('generate', 'check', 'kinduction')
DEFAULT_PROFILE = 'behavioral-initializer-clocks/1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def identity():
    paths = [Path(__file__), Path(choco_build.__file__), Path(__file__).with_name('Z3Traces.java'),
             ROOT/'tests/Z3InspectNative.lean', ROOT/'tests/test_z3_traces.py']
    return dict(bs.source_identity(), **{str(p.relative_to(ROOT)): oracle.digest(p) for p in paths})


def seal(output):
    oracle.write(output/'manifest.json', {str(p.relative_to(output)): oracle.digest(p)
        for p in sorted(output.rglob('*')) if p.is_file() and p != output/'manifest.json'})


def verify(output):
    recorded = json.loads((output/'manifest.json').read_text())
    observed = {str(p.relative_to(output)): oracle.digest(p)
        for p in sorted(output.rglob('*')) if p.is_file() and p != output/'manifest.json'}
    require(recorded == observed, 'Replay bundle identity changed')


def attributes(element, tag, keys):
    require(element.tag == tag and set(element.attrib) == set(keys.split()), 'Malformed '+tag+' attributes')
    require(not (element.text or '').strip() and not (element.tail or '').strip(), 'Unexpected XML text')
    return element.attrib


def number(text, minimum=0):
    require(isinstance(text, str) and text == str(int(text)) and int(text) >= minimum, 'Invalid numeric field')
    return int(text)


def integer(text):
    require(isinstance(text, str) and text == str(int(text)), 'Invalid integer field')
    return int(text)


class Runtime:
    def __init__(self, choco_tools, oracle_tools, directory):
        self.choco_tools_path = oracle.external(choco_tools)
        self.oracle_tools_path = oracle.external(oracle_tools)
        self.tools = choco_build.load(self.choco_tools_path)
        self.directory = self.choco_tools_path.parent
        self.work = oracle.external(directory)
        self.work.mkdir(parents=True, exist_ok=False)
        self.behavioral = bs.Runtime(self.oracle_tools_path, self.work/'behavioral')
        self.inspector = self._build_inspector(self.work/'inspector')
        self.source = identity()

    def _build_inspector(self, out_dir):
        out_dir.mkdir(parents=True, exist_ok=False)
        module = 'tests.Z3InspectNative'
        def run_cmd(name, args, timeout=240):
            bs.tc.run(args, out_dir, name, timeout=timeout)
            return (out_dir/(name+'-stdout.log')).read_text()
        run_cmd('build', ['lake', 'build', '+'+module])
        modules = [module, *json.loads(run_cmd('imports', ['lake', 'query', '--json', '+'+module+':transImports']))]
        require(not any(m.startswith(('Clafer.', 'Mathlib.', 'ClaferCompiler.SemanticsBridge',
                                      'ClaferCompiler.Correctness')) for m in modules),
                'Z3 inspector imports semantics/proofs')
        objects = [json.loads(s) for s in run_cmd(
            'objects', ['lake', 'query', '--json', *[f'+{m}:o.export' for m in modules]]).splitlines()]
        harness = out_dir/'Harness.lean'
        c_file = out_dir/'Harness.c'
        binary = out_dir/'inspect'
        harness.write_text(f'import {module}\ndef main (args : List String) : IO Unit := ClaferCompiler.Tests.Z3Inspect.run args\n')
        run_cmd('compile', ['lake', 'env', 'lean', f'--root={out_dir}', '-c', c_file, harness])
        run_cmd('link', ['lake', 'env', 'leanc', c_file, *objects, '-o', binary])
        return binary

    def inspect(self, directory, source_text, profile, query):
        (directory/'input.cfr').write_text(source_text)
        args = [self.inspector, directory/'input.cfr', profile]
        if query['kind'] == 'check':
            args += ['--assertion', str(int(query['assertion']))]
        elif query['kind'] != 'model':
            raise ValueError('Unsupported Z3 inspection query kind: '+str(query))
        bs.tc.run(args, directory, 'inspect', timeout=30)
        inspected = json.loads((directory/'inspect-stdout.log').read_text())
        require('status' not in inspected and inspected.get('version') == 'clafer-behavioral-inspect/1',
                'Lean behavioral inspection failed: '+str(inspected))
        oracle.write(directory/'inspection.json', inspected)
        return inspected


def lean_paths(compiled):
    ds = {d['id']: d for d in compiled['declarations']}
    root_id = compiled['root']
    paths = {}
    for d_id, d in ds.items():
        if d_id == root_id or d['primitive']:
            continue
        parts = []
        cur = d_id
        seen = set()
        while cur is not None and cur != root_id:
            require(cur not in seen, 'Cyclic Lean parent chain')
            seen.add(cur)
            parts.append(ds[cur]['name'])
            cur = ds[cur]['parent']
        path = '/'.join(reversed(parts))
        require(path not in paths, 'Duplicate Lean declaration path: '+path)
        paths[path] = d_id
    return paths, ds


def expected_scopes(compiled, bounds):
    by_id = {row['id']: row['size'] for row in bounds['declarations']}
    paths, ds = lean_paths(compiled)
    result = {}
    for path, d_id in paths.items():
        require(d_id in by_id, 'Missing scope for Lean declaration: '+path)
        result[path] = by_id[d_id]
    return result, paths, ds


def interval_tuple(bound):
    if bound is None:
        return (0, None)
    return (bound['lower'], bound['upper'])


def effective_modifiers(uid, z3_decls):
    mods = set()
    cur = uid
    seen = set()
    while cur:
        require(cur not in seen, 'Cyclic Z3 super chain')
        seen.add(cur)
        mods.update(z3_decls[cur]['modifiers'])
        cur = z3_decls[cur]['super']
    return mods


# [impl->req~compiler-z3-traces~1]
def envelope(raw, compiled, bounds, mode):
    require(mode in MODES, 'Unknown Z3 trace mode')
    require(b'<!DOCTYPE' not in raw and b'<!ENTITY' not in raw, 'XML declarations forbidden')
    tree = ET.fromstring(raw)
    attrs = attributes(tree, 'z3-traces', 'schema mode')
    require(attrs['schema'] == 'clafer-z3-traces/1' and attrs['mode'] == mode, 'Wrong Z3 trace schema or mode')
    children = list(tree)
    require(len(children) >= 2 and children[0].tag == 'declarations' and children[-1].tag == 'search',
            'Missing declaration/search inventory')
    attributes(children[0], 'declarations', '')

    scope_by_path, path_to_lean, ds = expected_scopes(compiled, bounds)
    root_id = compiled['root']
    primitive_id = next(d['id'] for d in ds.values() if d['primitive'])

    raw_decls = {}
    for elem in children[0]:
        a = attributes(elem, 'declaration',
                       'uid ident parent super abstract enum cardLow cardHigh groupLow groupHigh mode target modifiers scope')
        require(not list(elem) and a['uid'] not in raw_decls, 'Duplicate or nested Z3 declaration')
        require(a['abstract'] in ('true', 'false') and a['enum'] in ('true', 'false')
                and a['mode'] in ('basic', 'set', 'bag'),
                'Invalid Z3 declaration attribute')
        raw_decls[a['uid']] = dict(
            uid=a['uid'], ident=a['ident'], parent=a['parent'], super=a['super'],
            abstract=(a['abstract'] == 'true'), enum=(a['enum'] == 'true'),
            card=(number(a['cardLow']), None if number(a['cardHigh'], -1) == -1 else number(a['cardHigh'])),
            group=(number(a['groupLow']), None if number(a['groupHigh'], -1) == -1 else number(a['groupHigh'])),
            mode=a['mode'], target=a['target'],
            modifiers=sorted(m for m in a['modifiers'].split(',') if m),
            scope=number(a['scope']))

    uid_to_path = {}
    path_to_uid = {}
    for uid in raw_decls:
        parts = []
        cur = uid
        seen = set()
        while cur:
            require(cur in raw_decls and cur not in seen, 'Invalid Z3 declaration parent chain')
            seen.add(cur)
            parts.append(raw_decls[cur]['ident'])
            cur = raw_decls[cur]['parent']
        path = '/'.join(reversed(parts))
        require(path not in path_to_uid, 'Duplicate Z3 declaration path: '+path)
        uid_to_path[uid] = path
        path_to_uid[path] = uid

    require(set(path_to_uid) == set(path_to_lean),
            f'Z3 declaration inventory differs from Lean: z3={sorted(path_to_uid)} lean={sorted(path_to_lean)}')
    uid_to_lean = {uid: path_to_lean[path] for uid, path in uid_to_path.items()}

    observed = {}
    for uid, z in raw_decls.items():
        path = uid_to_path[uid]
        lean_id = uid_to_lean[uid]
        d = ds[lean_id]
        z_parent = None if not z['parent'] else uid_to_lean[z['parent']]
        l_parent = None if d['parent'] in (None, root_id) else d['parent']
        require(z_parent == l_parent, 'Parent differs for '+path)
        z_super = None if not z['super'] else uid_to_lean[z['super']]
        require(z_super == d['super'], 'Super differs for '+path)
        require(z['abstract'] == d['abstract'], 'Abstractness differs for '+path)
        require(z['mode'] == d['reference']['kind'], 'Reference mode differs for '+path)
        if not z['target']:
            z_target = None
        elif z['target'] in ('int', 'integer'):
            z_target = primitive_id
        else:
            require(z['target'] in uid_to_lean, 'Unknown Z3 reference target: '+z['target'])
            z_target = uid_to_lean[z['target']]
        require(z_target == d['reference']['target'], 'Reference target differs for '+path)
        l_card = interval_tuple(d['authoredBounds'] if (d['abstract'] and d['authoredBounds'] is not None) else d['localBounds'])
        require(z['card'] == l_card, f'Cardinality differs for {path}: z3={z["card"]} lean={l_card}')
        require(z['group'] == interval_tuple(d['groupBounds']), f'Group cardinality differs for {path}')
        z_mods = effective_modifiers(uid, raw_decls)
        l_mods = set(d['modifiers'])
        expected_z_mods = (l_mods | {'final'}) if (d['abstract'] and z['enum']) else l_mods
        require(z_mods == expected_z_mods,
                f'Effective modifiers differ for {path}: z3={z_mods} lean={l_mods}')
        require(z['scope'] == scope_by_path[path], f'Scope differs for {path}: z3={z["scope"]} lean={scope_by_path[path]}')
        observed[path] = dict(z, lean_id=lean_id)

    body = children[1:-1]
    if mode == 'generate':
        search = attributes(children[-1], 'search', 'generated termination')
        require(not list(children[-1]) and search['termination'] in ('exhausted', 'limit'), 'Search termination')
        require(number(search['generated']) == len(body), 'Generated trace count mismatch')
        for index, trace in enumerate(body):
            a = attributes(trace, 'trace', 'index length loop')
            require(number(a['index']) == index, 'Trace sequence')
        return body, dict(generated=len(body), termination=search['termination']), observed, uid_to_lean

    if mode == 'check':
        search = attributes(children[-1], 'search', 'assertions')
        require(not list(children[-1]) and number(search['assertions']) == len(body), 'Assertion count mismatch')
        assertions = []
        for index, elem in enumerate(body):
            a = attributes(elem, 'assertion', 'index status')
            require(number(a['index']) == index and a['status'] in ('HOLDS', 'COUNTEREXAMPLE', 'UNDEFINED'),
                    'Assertion metadata')
            traces = list(elem)
            require(len(traces) <= 1, 'Multiple witness traces for assertion')
            if a['status'] == 'HOLDS':
                require(not traces, 'Holding assertion must not carry a witness trace')
            else:
                require(len(traces) == 1, 'Failing assertion missing witness trace')
                attributes(traces[0], 'trace', 'index length loop')
            assertions.append(dict(index=index, status=a['status'], trace=traces[0] if traces else None))
        return assertions, dict(assertion_count=len(assertions)), observed, uid_to_lean

    search = attributes(children[-1], 'search', 'assertions maxK maxSuffix')
    require(not list(children[-1]) and number(search['assertions']) == len(body), 'K-induction assertion count mismatch')
    valid_statuses = {'PROVED', 'VACUOUS', 'COUNTEREXAMPLE', 'UNDEFINED',
                      'UNCONFIRMED_COUNTEREXAMPLE', 'UNCONFIRMED_UNDEFINED', 'INCONCLUSIVE'}
    assertions = []
    for index, elem in enumerate(body):
        a = attributes(elem, 'assertion', 'index status depth detail')
        require(number(a['index']) == index and a['status'] in valid_statuses, 'K-induction assertion metadata')
        traces = list(elem)
        require(len(traces) <= 1, 'Multiple witness traces for k-induction assertion')
        if a['status'] in ('COUNTEREXAMPLE', 'UNDEFINED'):
            require(len(traces) == 1, 'Certified k-induction counterexample missing witness trace')
            attributes(traces[0], 'trace', 'index length loop')
        else:
            require(not traces, 'Non-counterexample k-induction status must not carry a witness trace')
        assertions.append(dict(index=index, status=a['status'], depth=number(a['depth']),
                               detail=a['detail'], trace=traces[0] if traces else None))
    return assertions, dict(assertion_count=len(assertions), maxK=number(search['maxK']),
                            maxSuffix=number(search['maxSuffix'])), observed, uid_to_lean


def ancestors(ds, d_id):
    result = []
    cur = d_id
    seen = set()
    while cur is not None:
        require(cur not in seen, 'Cyclic Lean super chain')
        seen.add(cur)
        result.append(cur)
        cur = ds[cur]['super']
    return result


# [impl->req~compiler-z3-traces~1]
def decode(trace_elem, compiled, bounds, uid_to_lean):
    """Decode a Z3 XML trace into clafer-behavioral-trace/2 with strict identity checks."""
    a = attributes(trace_elem, 'trace', 'index length loop')
    length, loop = number(a['length'], 1), number(a['loop'])
    require(0 <= loop < length, 'Invalid lasso loop')
    states = list(trace_elem)
    require(len(states) == length, 'State count differs from trace length')

    ds = {d['id']: d for d in compiled['declarations']}
    root_id = compiled['root']
    primitive_id = next(d['id'] for d in ds.values() if d['primitive'])
    lo, hi = bounds['integers']['lower'], bounds['integers']['upper']
    fill_int = 0 if lo <= 0 <= hi else lo

    # Pass 1: validate every state and collect fixed trace-wide object inventory.
    objects = {}  # z3_id -> (lean_decl_id, parent_z3_id)
    parsed_states = []
    for t, state_elem in enumerate(states):
        sa = attributes(state_elem, 'state', 'index')
        require(number(sa['index']) == t, 'State sequence mismatch')
        seen_in_state = set()
        rows = []
        for obj_elem in state_elem:
            oa = attributes(obj_elem, 'object', 'uid id parentId')
            uid, obj_id, parent_id = oa['uid'], oa['id'], oa['parentId']
            require(obj_id != 'root' and obj_id not in seen_in_state, 'Invalid or duplicate object in state')
            require(uid in uid_to_lean, 'Unknown Z3 object declaration UID: '+uid)
            lean_decl = ds[uid_to_lean[uid]]
            require(not lean_decl['abstract'] and not lean_decl['primitive'],
                    'Abstract or primitive direct object identity: '+uid)
            seen_in_state.add(obj_id)
            if obj_id in objects:
                require(objects[obj_id] == (lean_decl['id'], parent_id),
                        'Object changed direct type or parent across states: '+obj_id)
            else:
                objects[obj_id] = (lean_decl['id'], parent_id)
            val_elems = list(obj_elem)
            require(len(val_elems) <= 1, 'Multiple values on object: '+obj_id)
            ref_target = None
            int_val = None
            if val_elems:
                ve = val_elems[0]
                if ve.tag == 'ref':
                    ref_target = attributes(ve, 'ref', 'target')['target']
                    require(not list(ve), 'Nested ref element')
                elif ve.tag == 'int':
                    int_val = integer(attributes(ve, 'int', 'value')['value'])
                    require(not list(ve), 'Nested int element')
                else:
                    raise ValueError('Unknown object value tag: '+ve.tag)
            rows.append((obj_id, lean_decl['id'], parent_id, ref_target, int_val))
        parsed_states.append(rows)

    key_map = {'root': 0, **{obj_id: idx + 1 for idx, obj_id in enumerate(sorted(objects))}}
    for obj_id, (_, parent_id) in objects.items():
        require(parent_id in key_map, 'Dangling parent identity: '+parent_id+' for '+obj_id)

    identities = [dict(id=0, type=root_id, parent=None)] + [
        dict(id=key_map[obj_id], type=objects[obj_id][0], parent=key_map[objects[obj_id][1]])
        for obj_id in sorted(objects)]

    frames = []
    live_ints = []
    for rows in parsed_states:
        live = [0] + sorted(key_map[r[0]] for r in rows)
        refs = []
        values_by_obj = {}
        for obj_id, decl_id, _parent_id, ref_target, int_val in rows:
            num = key_map[obj_id]
            d = ds[decl_id]
            owner = d['referenceOwner']
            if ref_target is not None:
                require(ref_target in key_map and ref_target != 'root', 'Dangling reference target: '+ref_target)
                require(owner is not None and ds[owner]['reference']['target'] != primitive_id,
                        'Object reference value on non-object-reference declaration')
                target_num = key_map[ref_target]
                for anc_id in ancestors(ds, decl_id):
                    ref = ds[anc_id]['reference']
                    if ref['kind'] != 'basic' and ref['target'] != primitive_id:
                        refs.append([anc_id, num, target_num])
            elif int_val is not None:
                require(owner is not None and ds[owner]['reference']['target'] == primitive_id,
                        'Integer value on non-integer-reference declaration')
                values_by_obj[num] = int_val
                live_ints.append(int_val)
            else:
                if owner is not None and ds[owner]['reference']['target'] == primitive_id:
                    raise ValueError('Missing integer value on live integer reference: '+obj_id)
        refs.sort()
        values = [[r['id'], values_by_obj.get(r['id'], fill_int)] for r in identities]
        frames.append(dict(live=live, references=refs, values=values))

    candidate = dict(version='clafer-behavioral-trace/2', profile=compiled['profile'],
                     root=0, length=length, loop=loop, identities=identities, frames=frames)
    mapping = [dict(z3_id='root', object=0, lean_id=root_id)] + [
        dict(z3_id=obj_id, object=key_map[obj_id], lean_id=objects[obj_id][0])
        for obj_id in sorted(objects)]
    int_bounds = dict(min=min(live_ints), max=max(live_ints)) if live_ints else None
    return candidate, mapping, int_bounds


def alloy_fit_error(candidate, compiled, bounds):
    if not (bounds['minSteps'] <= candidate['length'] <= bounds['maxSteps']):
        return f'length {candidate["length"]} outside [{bounds["minSteps"]}, {bounds["maxSteps"]}]'
    if len(candidate['identities']) > bounds['objects']:
        return f'identities {len(candidate["identities"])} exceed objects bound {bounds["objects"]}'
    ds = {d['id']: d for d in compiled['declarations']}
    for row in bounds['declarations']:
        count = sum(row['id'] in ancestors(ds, obj['type']) for obj in candidate['identities'])
        if count > row['size'] or (row['exact'] and count != row['size']):
            return f'declaration {row["id"]} count {count} outside bound {row}'
    bw = bounds['bitwidth']
    bw_lo, bw_hi = -(2 ** (bw - 1)), (2 ** (bw - 1)) - 1
    int_lo, int_hi = bounds['integers']['lower'], bounds['integers']['upper']
    for frame in candidate['frames']:
        for _, z in frame['values']:
            if not (bw_lo <= z <= bw_hi):
                return f'integer {z} outside {bw}-bit signed range [{bw_lo}, {bw_hi}]'
            if not (int_lo <= z <= int_hi):
                return f'integer {z} outside declared interval [{int_lo}, {int_hi}]'
    return None


def inspect_observation(compiled, candidate):
    """Run independent arbitrary-precision Observation, separating model and assertion verdicts."""
    obs = Observation(compiled, candidate)
    structural = obs.structural()
    if not structural:
        return dict(status='violated', structural=False, model='violated', assertion=None)
    resolved = compiled['resolved']
    try:
        model_ok = obs.modifiers() and all(obs.attached(c) for c in resolved['constraints'])
    except Undefined as exc:
        return dict(status='undefined', structural=True, model='undefined', assertion=None, detail=str(exc))
    if not model_ok:
        return dict(status='violated', structural=True, model='violated', assertion=None)
    if compiled['command']['kind'] == 'check':
        assertion_idx = compiled['command']['assertion']
        try:
            holds = obs.attached(resolved['assertions'][assertion_idx])
            assertion_state = 'holds' if holds else 'false'
        except Undefined as exc:
            return dict(status='satisfied', structural=True, model='satisfied',
                        assertion='undefined', detail=str(exc))
        return dict(status='violated' if holds else 'satisfied', structural=True,
                    model='satisfied', assertion=assertion_state)
    elif compiled['command']['kind'] == 'checkAll':
        for assertion_idx in compiled['command']['assertions']:
            try:
                if not obs.attached(resolved['assertions'][assertion_idx]):
                    return dict(status='satisfied', structural=True, model='satisfied',
                                assertion='false')
            except Undefined as exc:
                return dict(status='satisfied', structural=True, model='satisfied',
                            assertion='undefined', detail=str(exc))
        return dict(status='violated', structural=True, model='satisfied', assertion='holds')
    elif compiled['command']['kind'] == 'run':
        try:
            scenario_ok = all(obs.attached(c) for c in resolved['scenario'])
        except Undefined as exc:
            return dict(status='undefined', structural=True, model='undefined', assertion=None, detail=str(exc))
        return dict(status='satisfied' if scenario_ok else 'violated', structural=True,
                    model='satisfied' if scenario_ok else 'violated', assertion=None)
    else:
        raise ValueError(f"unknown command kind: {compiled['command']['kind']!r}")


def alloy_range_unsupported(exact_dir):
    stderr = exact_dir/'compile-stderr.log'
    if not stderr.is_file():
        return None
    try:
        diag = json.loads(stderr.read_text())
    except ValueError:
        return None
    if diag.get('category') == 'unsupported' and diag.get('code') in (
            'behavioral.integer-range', 'behavioral.possible-zero-divisor'):
        return diag['code']
    return None


def check_candidate(runtime, source_text, query, bounds, compiled, candidate, directory, *, heap_mb=512):
    directory.mkdir()
    oracle.write(directory/'candidate.json', candidate)
    observation = inspect_observation(compiled, candidate)
    oracle.write(directory/'observation.json', observation)
    fit_err = alloy_fit_error(candidate, compiled, bounds)
    if fit_err is not None:
        result = dict(status=observation['status'], structural=observation['structural'],
                      model=observation['model'], assertion=observation['assertion'],
                      alloy='outside_alloy_bounds', alloy_detail=fit_err, complete=True)
    else:
        case = dict(version='clafer-behavioral-source-case/1', source=source_text,
                    query=query, bounds=bounds, candidate=candidate)
        exact = runtime.behavioral.compare(case, directory/'exact', heap_mb=heap_mb)
        range_code = alloy_range_unsupported(directory/'exact') if exact['status'] == 'unsupported' else None
        if range_code is not None:
            result = dict(status=observation['status'], structural=observation['structural'],
                          model=observation['model'], assertion=observation['assertion'],
                          alloy='outside_alloy_bounds', alloy_detail=range_code, complete=True)
        else:
            alloy_ok = exact['status'] == 'complete' and not exact['directions']
            result = dict(status=observation['status'], structural=observation['structural'],
                          model=observation['model'], assertion=observation['assertion'],
                          alloy=exact['target'] if exact['status'] == 'complete' else exact['status'],
                          alloy_directions=exact['directions'], complete=alloy_ok)
    oracle.write(directory/'result.json', result)
    return result


def write_z3_config(path, scope_by_path, settings):
    lines = [
        f'traceLength={settings["trace_length"]}',
        f'limit={settings["limit"]}',
        f'maxK={settings["max_k"]}',
        f'maxSuffix={settings["max_suffix"]}',
        f'timeoutMillis={settings["z3_timeout_ms"]}',
        f'encodingTimeoutMillis={settings["encoding_timeout_ms"]}',
    ]
    if settings['min_int'] is not None:
        lines.append(f'minInt={settings["min_int"]}')
    if settings['max_int'] is not None:
        lines.append(f'maxInt={settings["max_int"]}')
    for decl_path, size in sorted(scope_by_path.items()):
        lines.append(f'scopePath.{decl_path}={size}')
    path.write_text('\n'.join(lines) + '\n')


def solve(runtime, output, mode, timeout):
    require(type(timeout) is int and timeout > 0, 'Positive timeout required')
    java = Path(runtime.tools['java_home'])/'bin/java'
    command = [java, '-Xmx1024m', '-Xss2m',
               '-cp', os.pathsep.join(map(str, [runtime.directory/'classes', runtime.directory/'chocosolver.jar'])),
               'Z3Traces', mode, output/'input.cfr', output/'z3.properties', output/'raw.xml']
    compare.run(command, output, 'z3', timeout=timeout)


# [impl->req~compiler-z3-traces~1]
def run_case(runtime, source, bounds, output, *, mode='generate', assertion=None,
             trace_length=4, limit=5, max_k=10, max_suffix=10,
             min_int=None, max_int=None, z3_timeout_ms=30000, encoding_timeout_ms=15000,
             timeout=60, heap_mb=512, supplied=None):
    require(mode in MODES, 'Unknown Z3 trace mode: '+str(mode))
    output = oracle.external(output)
    output.mkdir(parents=True, exist_ok=False)
    source_text = Path(source).read_text() if isinstance(source, Path) else source
    (output/'input.cfr').write_text(source_text)
    oracle.write(output/'bounds.json', bounds)
    settings = dict(mode=mode, assertion=assertion, trace_length=trace_length, limit=limit,
                    max_k=max_k, max_suffix=max_suffix, min_int=min_int, max_int=max_int,
                    z3_timeout_ms=z3_timeout_ms, encoding_timeout_ms=encoding_timeout_ms,
                    timeout=timeout, heap_mb=heap_mb)
    oracle.write(output/'settings.json', settings)
    oracle.write(output/'source.json', runtime.source)
    oracle.write(output/'tools.json', runtime.tools)
    oracle.write(output/'supplied.json', supplied or {})
    oracle.write(output/'replay-command.json', [
        'python3', str(Path(__file__).resolve()), 'replay',
        '--choco-tools', str(runtime.choco_tools_path),
        '--oracle-tools', str(runtime.oracle_tools_path),
        str(output), str(output.with_name(output.name+'-replay'))])

    result = dict(schema='clafer-z3-trace-check/1', mode=mode, status='error',
                  generated=None, decoded=0, checked=0, satisfies=0, violates=0,
                  traces=[], assertions=[], supplied={})
    try:
        # Elaborate model with Lean (without Alloy bitwidth restriction) to obtain the
        # authoritative declaration table and arbitrary-precision resolved IR.
        compile_dir = output/'lean-model'
        compile_dir.mkdir()
        profile = bounds['profile']
        compiled_model = runtime.inspect(compile_dir, source_text, profile, dict(kind='model'))
        scope_by_path, _, _ = expected_scopes(compiled_model, bounds)
        write_z3_config(output/'z3.properties', scope_by_path, settings)
        solve(runtime, output, mode, timeout)
        items, search, declarations, uid_to_lean = envelope(
            (output/'raw.xml').read_bytes(), compiled_model, bounds, mode)
        result.update(search)
        oracle.write(output/'declarations.json', declarations)

        if mode == 'generate':
            for idx, trace_elem in enumerate(items):
                trace_dir = output/f'trace-{idx}'
                obs_res = dict(status='malformed', complete=False)
                try:
                    candidate, mapping, int_bounds = decode(trace_elem, compiled_model, bounds, uid_to_lean)
                    result['decoded'] += 1
                    obs_res = check_candidate(runtime, source_text, dict(kind='model'), bounds,
                                              compiled_model, candidate, trace_dir, heap_mb=heap_mb)
                    oracle.write(trace_dir/'mapping.json', mapping)
                    oracle.write(trace_dir/'int-bounds.json', int_bounds)
                    result['checked'] += 1
                    if obs_res['status'] in ('satisfied', 'violated'):
                        result['satisfies' if obs_res['status'] == 'satisfied' else 'violates'] += 1
                except (ValueError, KeyError, TypeError) as exc:
                    trace_dir.mkdir(exist_ok=True)
                    obs_res = dict(status='malformed', detail=str(exc), complete=False)
                    oracle.write(trace_dir/'result.json', obs_res)
                result['traces'].append(obs_res)
            supplied_query = dict(kind='model')
            supplied_compiled = compiled_model
        else:
            selected = items if assertion is None else [items[assertion]]
            supplied_query = dict(kind='check', assertion=assertion if assertion is not None else 0)
            supplied_compiled = None
            for item in selected:
                idx = item['index']
                a_dir = output/f'assertion-{idx}'
                a_dir.mkdir()
                query = dict(kind='check', assertion=idx)
                compiled_a = runtime.inspect(a_dir, source_text, profile, query)
                if idx == supplied_query['assertion']:
                    supplied_compiled = compiled_a
                entry = {k: item[k] for k in item if k != 'trace'}
                if item['trace'] is not None:
                    witness_dir = a_dir/'witness'
                    try:
                        candidate, mapping, int_bounds = decode(item['trace'], compiled_a, bounds, uid_to_lean)
                        result['decoded'] += 1
                        checked = check_candidate(runtime, source_text, query, bounds,
                                                  compiled_a, candidate, witness_dir, heap_mb=heap_mb)
                        oracle.write(witness_dir/'mapping.json', mapping)
                        oracle.write(witness_dir/'int-bounds.json', int_bounds)
                        result['checked'] += 1
                        expected_assertion = 'undefined' if item['status'] == 'UNDEFINED' else 'false'
                        agrees = (checked['complete'] and checked['status'] == 'satisfied'
                                  and checked['model'] == 'satisfied'
                                  and checked['assertion'] == expected_assertion)
                        entry['witness'] = dict(checked, agrees_with_z3=agrees)
                        if checked['status'] == 'satisfied':
                            result['satisfies'] += 1
                        elif checked['status'] == 'violated':
                            result['violates'] += 1
                    except (ValueError, KeyError, TypeError) as exc:
                        witness_dir.mkdir(exist_ok=True)
                        entry['witness'] = dict(status='malformed', detail=str(exc), complete=False, agrees_with_z3=False)
                        oracle.write(witness_dir/'result.json', entry['witness'])
                else:
                    entry['witness'] = None
                result['assertions'].append(entry)
            if supplied_compiled is None and supplied:
                sup_dir = output/'lean-supplied'
                sup_dir.mkdir()
                supplied_compiled = runtime.inspect(sup_dir, source_text, profile, supplied_query)

        for label, candidate in (supplied or {}).items():
            require(label and Path(label).name == label and label not in ('.', '..'), 'Invalid candidate label')
            result['supplied'][label] = check_candidate(
                runtime, source_text, supplied_query, bounds, supplied_compiled,
                candidate, output/('supplied-'+label), heap_mb=heap_mb)

        if mode == 'generate':
            ok = all(t.get('complete') and t.get('status') in ('satisfied', 'violated') for t in result['traces'])
        else:
            ok = all(a['witness'] is None or (a['witness'].get('complete') and a['witness'].get('agrees_with_z3'))
                     for a in result['assertions'])
        ok = ok and all(s.get('complete') for s in result['supplied'].values())
        result['status'] = 'completed' if ok else 'inconclusive'
    except subprocess.TimeoutExpired as exc:
        result.update(status='timeout', detail=str(exc))
    except subprocess.CalledProcessError as exc:
        result.update(status='unsupported' if exc.returncode == 3 else 'error', detail=str(exc))
    except (OSError, subprocess.SubprocessError) as exc:
        result.update(status='error', detail=str(exc))
    except (ValueError, KeyError, TypeError, ET.ParseError) as exc:
        result.update(status='malformed', detail=str(exc))

    oracle.write(output/'result.json', result)
    seal(output)
    return result


def replay(runtime, original, output):
    original = oracle.external(original)
    verify(original)
    require(json.loads((original/'source.json').read_text()) == runtime.source, 'Replay source changed')
    require(json.loads((original/'tools.json').read_text()) == runtime.tools, 'Replay tools changed')
    settings = json.loads((original/'settings.json').read_text())
    result = run_case(runtime, original/'input.cfr', json.loads((original/'bounds.json').read_text()),
                      output, supplied=json.loads((original/'supplied.json').read_text()), **settings)
    for idx, exact_dir in enumerate(sorted(original.glob('**/exact'))):
        replayed = bs.replay(runtime.behavioral, exact_dir, Path(output)/f'retained-exact-{idx}')
        require(replayed['status'] == 'complete' and not replayed['directions'],
                'Retained exact Alloy comparison failed on replay')
    seal(Path(output))
    return result


def demo_bounds(decls, *, objects=5, bitwidth=6, min_steps=1, max_steps=6, interval=(-4, 8)):
    return dict(version='clafer-behavioral-bounds/2', profile=DEFAULT_PROFILE,
                objects=objects, bitwidth=bitwidth, minSteps=min_steps, maxSteps=max_steps,
                integers=dict(lower=interval[0], upper=interval[1]),
                declarations=[dict(id=i, size=s, exact=False) for i, s in enumerate(decls)])


def demonstration(runtime, output):
    output = oracle.external(output)
    output.mkdir(parents=True, exist_ok=False)
    results = {}

    # 1. Bounded temporal generation with finalref stability + negative mutation.
    gen_src = 'ECU 2\nfinalref server -> ECU ?\n[initially some server]\n[F (no server)]\n'
    gen_bounds = demo_bounds([1, 2, 1], objects=4, max_steps=4, interval=(0, 1))
    results['generate'] = run_case(runtime, gen_src, gen_bounds, output/'generate',
                                   mode='generate', trace_length=3, limit=2)
    require(results['generate']['status'] == 'completed' and results['generate']['satisfies'] >= 1
            and results['generate']['violates'] == 0, 'Demo Z3 generation failed')

    # 2. Unbounded k-induction proof + certified counterexample on unbounded integer domain.
    ki_src = (
        'x -> integer := 0\n'
        '[G (x = 0 => X (x = 1))]\n'
        '[G (x = 1 => X (x = 2))]\n'
        '[G (x = 2 => X (x = 3))]\n'
        '[G (x >= 3 => X (x >= 3))]\n'
        'assert [G (x >= 0)]\n'
        'assert [G (x < 3)]\n'
    )
    ki_bounds = demo_bounds([1, 1], objects=2, bitwidth=4, max_steps=6, interval=(0, 3))
    results['kinduction'] = run_case(runtime, ki_src, ki_bounds, output/'kinduction',
                                     mode='kinduction', trace_length=4, max_k=6, max_suffix=6)
    require(results['kinduction']['status'] == 'completed', 'Demo k-induction check failed')

    # 3. Finite-state generalized Buchi l2s liveness counterexample.
    l2s_src = 'a ?\ndone ?\n[initially some a && no done]\n[G (some a => X (some a && no done))]\nassert [F (some done)]\n'
    l2s_bounds = demo_bounds([1, 1, 1], objects=3, bitwidth=4, max_steps=6, interval=(0, 1))
    results['l2s'] = run_case(runtime, l2s_src, l2s_bounds, output/'l2s',
                              mode='kinduction', trace_length=4, max_k=6, max_suffix=6)
    require(results['l2s']['status'] == 'completed', 'Demo l2s check failed')

    oracle.write(output/'summary.json', results)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    for name in ('demo', 'check', 'replay'):
        p = sub.add_parser(name)
        p.add_argument('--choco-tools', required=True, type=Path)
        p.add_argument('--oracle-tools', required=True, type=Path)
        if name in ('check', 'replay'):
            p.add_argument('input', type=Path)
        if name == 'check':
            p.add_argument('--bounds', required=True, type=Path)
            p.add_argument('--mode', choices=MODES, default='generate')
            p.add_argument('--tl', type=int, default=4)
            p.add_argument('--limit', type=int, default=5)
            p.add_argument('--max-k', type=int, default=10)
            p.add_argument('--max-suffix', type=int, default=10)
        p.add_argument('output', type=Path)
    args = parser.parse_args()
    runtime = Runtime(args.choco_tools, args.oracle_tools, args.output.with_name(args.output.name+'-runtime'))
    if args.command == 'demo':
        result = demonstration(runtime, args.output)
    elif args.command == 'replay':
        result = replay(runtime, args.input, args.output)
    else:
        result = run_case(runtime, args.input, json.loads(args.bounds.read_text()), args.output,
                          mode=args.mode, trace_length=args.tl, limit=args.limit,
                          max_k=args.max_k, max_suffix=args.max_suffix)
    print(json.dumps(result, indent=2))
    if args.command != 'demo' and result['status'] != 'completed':
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())

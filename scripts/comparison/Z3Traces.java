import java.io.StringReader;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Properties;
import java.util.Set;
import java.util.stream.Collectors;
import javax.xml.stream.XMLOutputFactory;
import javax.xml.stream.XMLStreamWriter;
import org.clafer.frontend.Ir;
import org.clafer.frontend.ToIr;
import org.clafer.ig.ClaferModel;
import org.clafer.ig.JsonGenerator;
import org.clafer.ig.Solution;
import org.clafer.z3.UnsupportedModel;
import org.clafer.z3.Z3Backend;
import org.clafer.z3.Z3Options;

/** External Z3 temporal trace extraction only: semantic verdicts belong to Lean and Alloy. */
// [impl->req~compiler-z3-traces~1]
public final class Z3Traces {
    private static XMLStreamWriter out;

    private static void attr(String name, Object value) throws Exception {
        out.writeAttribute(name, String.valueOf(value));
    }

    private static void card(String prefix, Ir.Card card) throws Exception {
        attr(prefix + "Low", card.low());
        attr(prefix + "High", card.isUnbounded() ? -1 : card.high());
    }

    private static void declaration(Ir.ClaferDecl d, String parentUid, Z3Backend backend, Set<String> seen)
            throws Exception {
        String uid = d.name().text();
        if (!seen.add(uid)) throw new IllegalArgumentException("Duplicate declaration UID: " + uid);
        JsonGenerator.Info info = backend.jsonInfo(uid);
        String ident = info != null ? info.ident() : uid;
        String mods = d.modifiers().stream()
                .map(m -> m.kind().keyword())
                .sorted()
                .collect(Collectors.joining(","));
        Ir.Card effectiveCard = d.abstractMultiplicity().map(Ir.AbstractMultiplicity::card).orElse(d.card());
        out.writeEmptyElement("declaration");
        attr("uid", uid);
        attr("ident", ident);
        attr("parent", parentUid);
        attr("super", d.superName().map(Ir.Name::text).orElse(""));
        attr("abstract", d.isAbstract());
        attr("enum", false);
        card("card", effectiveCard);
        card("group", d.groupCard());
        attr("mode", d.ref().isEmpty() ? "basic" : (d.ref().get().isSet() ? "set" : "bag"));
        attr("target", d.ref().map(r -> r.target().text()).orElse(""));
        attr("modifiers", mods);
        attr("scope", backend.scopes().getOrDefault(uid, 0L));
        for (Ir.Element child : d.elements()) {
            walkElement(child, uid, backend, seen);
        }
    }

    private static void walkElement(Ir.Element element, String parentUid, Z3Backend backend, Set<String> seen)
            throws Exception {
        if (element instanceof Ir.ClaferDecl d) {
            declaration(d, parentUid, backend, seen);
        } else if (element instanceof Ir.EnumDecl e) {
            String enumUid = e.name().text();
            if (!seen.add(enumUid)) throw new IllegalArgumentException("Duplicate enum UID: " + enumUid);
            JsonGenerator.Info enumInfo = backend.jsonInfo(enumUid);
            out.writeEmptyElement("declaration");
            attr("uid", enumUid);
            attr("ident", enumInfo != null ? enumInfo.ident() : enumUid);
            attr("parent", parentUid);
            attr("super", "");
            attr("abstract", true);
            attr("enum", true);
            attr("cardLow", 0);
            attr("cardHigh", -1);
            attr("groupLow", 0);
            attr("groupHigh", -1);
            attr("mode", "basic");
            attr("target", "");
            attr("modifiers", "final");
            attr("scope", backend.scopes().getOrDefault(enumUid, 0L));
            for (Ir.Name literal : e.literals()) {
                String litUid = literal.text();
                if (!seen.add(litUid)) throw new IllegalArgumentException("Duplicate enum literal UID: " + litUid);
                JsonGenerator.Info litInfo = backend.jsonInfo(litUid);
                out.writeEmptyElement("declaration");
                attr("uid", litUid);
                attr("ident", litInfo != null ? litInfo.ident() : litUid);
                attr("parent", parentUid);
                attr("super", enumUid);
                attr("abstract", false);
                attr("enum", false);
                attr("cardLow", 1);
                attr("cardHigh", 1);
                attr("groupLow", 0);
                attr("groupHigh", -1);
                attr("mode", "basic");
                attr("target", "");
                attr("modifiers", "final");
                attr("scope", backend.scopes().getOrDefault(litUid, 0L));
            }
        }
    }

    private static void writeObject(ClaferModel.Clafer c, String parentId) throws Exception {
        String id = c.id().name();
        out.writeStartElement("object");
        attr("uid", c.uid());
        attr("id", id);
        attr("parentId", parentId);
        ClaferModel.Value value = c.value();
        if (value != null) {
            if (value instanceof ClaferModel.AliasValue a) {
                out.writeEmptyElement("ref");
                attr("target", a.alias().name());
            } else if (value instanceof ClaferModel.IntValue i) {
                out.writeEmptyElement("int");
                attr("value", i.value());
            } else if (value instanceof ClaferModel.BigIntValue b) {
                out.writeEmptyElement("int");
                attr("value", b.value().toString());
            } else {
                throw new IllegalArgumentException("Unsupported primitive value kind: "
                        + value.getClass().getSimpleName());
            }
        }
        out.writeEndElement();
        for (ClaferModel.Clafer child : c.children()) {
            writeObject(child, id);
        }
    }

    private static void writeTrace(int index, Solution.Trace trace) throws Exception {
        List<ClaferModel> states = trace.states();
        out.writeStartElement("trace");
        attr("index", index);
        attr("length", states.size());
        attr("loop", trace.loopState());
        for (int t = 0; t < states.size(); t++) {
            out.writeStartElement("state");
            attr("index", t);
            for (ClaferModel.Clafer top : states.get(t).topLevel()) {
                writeObject(top, "root");
            }
            out.writeEndElement();
        }
        out.writeEndElement();
    }

    private static BigInteger optionalBigInt(Properties props, String key) {
        String raw = props.getProperty(key, "").trim();
        return raw.isEmpty() ? null : new BigInteger(raw);
    }

    private static int intProp(Properties props, String key, int fallback, int min) {
        String raw = props.getProperty(key, "").trim();
        int value = raw.isEmpty() ? fallback : Integer.parseInt(raw);
        if (value < min) throw new IllegalArgumentException("Invalid " + key + ": " + value);
        return value;
    }

    private static void collectPaths(Ir.Element element, String parentPath,
            Map<String, JsonGenerator.Info> infos, Map<String, String> pathToUid) {
        if (element instanceof Ir.ClaferDecl d) {
            String uid = d.name().text();
            JsonGenerator.Info info = infos.get(uid);
            String ident = info != null ? info.ident() : uid;
            String path = parentPath.isEmpty() ? ident : parentPath + "/" + ident;
            if (pathToUid.put(path, uid) != null) {
                throw new IllegalArgumentException("Duplicate declaration path: " + path);
            }
            for (Ir.Element child : d.elements()) {
                collectPaths(child, path, infos, pathToUid);
            }
        } else if (element instanceof Ir.EnumDecl e) {
            String enumUid = e.name().text();
            JsonGenerator.Info enumInfo = infos.get(enumUid);
            String enumIdent = enumInfo != null ? enumInfo.ident() : enumUid;
            String enumPath = parentPath.isEmpty() ? enumIdent : parentPath + "/" + enumIdent;
            if (pathToUid.put(enumPath, enumUid) != null) {
                throw new IllegalArgumentException("Duplicate enum path: " + enumPath);
            }
            for (Ir.Name literal : e.literals()) {
                String litUid = literal.text();
                JsonGenerator.Info litInfo = infos.get(litUid);
                String litIdent = litInfo != null ? litInfo.ident() : litUid;
                String litPath = parentPath.isEmpty() ? litIdent : parentPath + "/" + litIdent;
                if (pathToUid.put(litPath, litUid) != null) {
                    throw new IllegalArgumentException("Duplicate enum literal path: " + litPath);
                }
            }
        }
    }

    public static void main(String[] args) throws Exception {
        if (args.length != 4) {
            throw new IllegalArgumentException("Usage: Z3Traces <generate|check|kinduction> model.cfr config.properties output.xml");
        }
        String mode = args[0];
        if (!List.of("generate", "check", "kinduction").contains(mode)) {
            throw new IllegalArgumentException("Unknown mode: " + mode);
        }
        String source = Files.readString(Path.of(args[1]));
        Properties props = new Properties();
        props.load(new StringReader(Files.readString(Path.of(args[2]))));

        int traceLength = intProp(props, "traceLength", 4, 1);
        int limit = intProp(props, "limit", 5, 1);
        if (limit > 100) throw new IllegalArgumentException("Trace limit 1..100 required");
        int maxK = intProp(props, "maxK", 10, 1);
        int maxSuffix = intProp(props, "maxSuffix", 10, 1);
        int timeoutMillis = intProp(props, "timeoutMillis", 30000, 0);
        int encodingTimeoutMillis = intProp(props, "encodingTimeoutMillis", 15000, 0);
        BigInteger minInt = optionalBigInt(props, "minInt");
        BigInteger maxInt = optionalBigInt(props, "maxInt");

        ToIr.Result parsed = ToIr.toIr(source, ToIr.LetMode.CAPTURE);
        if (!parsed.messages().isEmpty()) {
            throw new IllegalArgumentException(String.join("\n", parsed.messages()));
        }
        Map<String, JsonGenerator.Info> infos = JsonGenerator.infos(parsed.names().clafers());
        Map<String, String> pathToUid = new LinkedHashMap<>();
        for (Ir.Element element : parsed.model().elements()) {
            collectPaths(element, "", infos, pathToUid);
        }
        Map<String, Long> scopes = new LinkedHashMap<>();
        for (String name : props.stringPropertyNames()) {
            if (name.startsWith("scope.")) {
                String uid = name.substring("scope.".length());
                long scope = Long.parseLong(props.getProperty(name).trim());
                if (scope < 0) throw new IllegalArgumentException("Negative scope for " + uid);
                scopes.put(uid, scope);
            } else if (name.startsWith("scopePath.")) {
                String path = name.substring("scopePath.".length());
                String uid = pathToUid.get(path);
                if (uid == null) throw new IllegalArgumentException("Unknown declaration path: " + path);
                long scope = Long.parseLong(props.getProperty(name).trim());
                if (scope < 0) throw new IllegalArgumentException("Negative scope for " + path);
                scopes.put(uid, scope);
            }
        }
        Z3Options options = new Z3Options(
                scopes, minInt, maxInt,
                timeoutMillis, 0, Z3Options.DEFAULT.maxSlots(),
                true, false, Z3Options.DEFAULT.maxImprovementSteps(),
                traceLength, Z3Options.TemporalObjectivePolicy.REJECT,
                encodingTimeoutMillis, false,
                mode.equals("kinduction") ? maxK : 0);

        try (var backend = new Z3Backend(parsed, options);
             var stream = Files.newOutputStream(Path.of(args[3]))) {
            if (!backend.isDynamic()) {
                throw new IllegalArgumentException("Expected a temporal Z3 model");
            }
            out = XMLOutputFactory.newInstance().createXMLStreamWriter(stream, "UTF-8");
            out.writeStartDocument("UTF-8", "1.0");
            out.writeStartElement("z3-traces");
            attr("schema", "clafer-z3-traces/1");
            attr("mode", mode);

            out.writeStartElement("declarations");
            Set<String> seen = new HashSet<>();
            for (Ir.Element element : parsed.model().elements()) {
                walkElement(element, "", backend, seen);
            }
            out.writeEndElement();

            if (mode.equals("generate")) {
                int generated = 0;
                String termination = "exhausted";
                while (generated < limit) {
                    Solution.Trace trace = backend.nextTrace();
                    if (trace == null) break;
                    writeTrace(generated++, trace);
                }
                if (generated == limit) {
                    termination = backend.nextTrace() != null ? "limit" : "exhausted";
                }
                out.writeEmptyElement("search");
                attr("generated", generated);
                attr("termination", termination);
            } else if (mode.equals("check")) {
                List<Z3Backend.AssertionResult> results = backend.checkAssertions();
                for (int i = 0; i < results.size(); i++) {
                    Z3Backend.AssertionResult r = results.get(i);
                    out.writeStartElement("assertion");
                    attr("index", i);
                    attr("status", r.status().name());
                    if (r.witness() != null) {
                        if (!(r.witness() instanceof Solution.Trace trace)) {
                            throw new IllegalArgumentException("Expected temporal trace witness");
                        }
                        writeTrace(0, trace);
                    }
                    out.writeEndElement();
                }
                out.writeEmptyElement("search");
                attr("assertions", results.size());
            } else {
                List<Z3Backend.InductionResult> results = backend.checkAssertionsByKInduction(maxK, maxSuffix);
                for (int i = 0; i < results.size(); i++) {
                    Z3Backend.InductionResult r = results.get(i);
                    out.writeStartElement("assertion");
                    attr("index", i);
                    attr("status", r.status().name());
                    attr("depth", r.depth());
                    attr("detail", r.detail() == null ? "" : r.detail());
                    if (r.witness() != null) {
                        writeTrace(0, r.witness());
                    }
                    out.writeEndElement();
                }
                out.writeEmptyElement("search");
                attr("assertions", results.size());
                attr("maxK", maxK);
                attr("maxSuffix", maxSuffix);
            }

            out.writeEndElement();
            out.writeEndDocument();
            out.close();
        } catch (UnsupportedModel error) {
            System.err.println(error.getMessage());
            System.exit(3);
        }
    }
}

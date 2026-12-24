module

public import ClaferCompiler.Backend.Alloy.Temporal.Syntax
public import ClaferCompiler.Backend.Alloy.Semantics

@[expose] public section
namespace ClaferCompiler.Backend.Alloy.Temporal

-- [impl->req~compiler-alloy-temporal-target~1]
inductive Atom where
  | object (id : Nat) | integer (value : Int)
  deriving DecidableEq, BEq

abbrev Relation := List (List Atom)
abbrev Environment := List Atom
/-- Alloy 6 `let` binds relational expressions by name (evaluated at each use
time rather than frozen at the binding state). -/
abbrev LetEnv := List (Nat → Relation)

/-- Object tables reuse the static relational representation. Integer atoms are
separate and cannot alias object IDs. There are no String literals or seq terms. -/
abbrev State := Alloy.Instance

structure Trace where
  /-- Finite shared allocation pool. Spare entries have no relational denotation. -/
  inventory : List Nat
  state : Nat → State

def integerAtoms (width : Nat) : List Atom :=
  (List.range (2 ^ width)).map fun n => .integer (minInt width + Int.ofNat n)

def State.universe (s : Schema) (width : Nat) (i : State) : List Atom :=
  ((s.declarations.signatures.zipIdx.filter fun (sig, _) => sig.parent.isNone).flatMap
    fun (_, id) => (i.signatures[id]?.getD []).map Atom.object).eraseDups ++ integerAtoms width

abbrev RelMeaning := Environment → LetEnv → Nat → Relation
abbrev FormulaMeaning := Environment → LetEnv → Nat → Prop

/-- Priming changes time, never the captured lexical environment. -/
def relationAlgebra (s : Schema) (width : Nat) (τ : Trace) : RelAlgebra RelMeaning where
  empty := fun _ _ _ _ => []
  sig := fun n _ _ t => (τ.state t |>.signatures[n]?.getD []).map fun x => [.object x]
  field := fun n _ _ t => (τ.state t |>.fields[n]?.getD []).map (List.map Atom.object)
  var := fun n env _ _ => (env[n]?).toList.map fun x => [x]
  letVar := fun n _ lets t => (lets[n]?.map fun f => f t).getD []
  univ := fun _ _ t => ((τ.state t).universe s width).map fun x => [x]
  iden := fun _ _ t => ((τ.state t).universe s width).map fun x => [x, x]
  ints := fun _ _ _ => (integerAtoms width).map fun x => [x]
  integer := fun n _ _ _ => if fitsInt width n then [[.integer n]] else []
  values := fun owner _ _ t => (τ.state t |>.values[owner]?.getD []).map
    fun (x, n) => [.object x, .integer n]
  union := fun a b env lets t => (a env lets t ++ b env lets t).eraseDups
  inter := fun a b env lets t => (a env lets t).filter (b env lets t).contains
  diff := fun a b env lets t => (a env lets t).filter fun x => !(b env lets t).contains x
  product := fun a b env lets t => ((a env lets t).flatMap fun x => (b env lets t).map (x ++ ·)).eraseDups
  join := fun a b env lets t => ((a env lets t).flatMap fun x =>
    ((b env lets t).filter fun y => x.getLast? == y.head?).map fun y => x.dropLast ++ y.drop 1).eraseDups
  transpose := fun a env lets t => ((a env lets t).map List.reverse).eraseDups
  prime := fun a env lets t => a env lets (t + 1)

def Rel.eval (s : Schema) (width : Nat) (τ : Trace) (env : Environment) (t : Nat) (r : Rel)
    (lets : LetEnv := []) : Relation :=
  r.fold (relationAlgebra s width τ) (fun _ _ _ => []) env lets t

/-- Total guarded extraction. Source partiality is encoded by a separate formula;
an invalid collection selects a bounded fallback, including under negation. -/
def scalarValue (lo hi : Int) (rows : Relation) : Int :=
  match rows.eraseDups with
  | [[.integer n]] => if lo ≤ n && n ≤ hi then n else lo
  | _ => lo

def Integer.eval (s : Schema) (width : Nat) (τ : Trace) (env : Environment) (t : Nat) (n : Integer)
    (lets : LetEnv := []) : Option Int :=
  n.fold {
    literal := boundedInt width
    scalar := fun lo hi r => boundedInt width (scalarValue lo hi (r.eval s width τ env t lets))
    count := fun r => boundedInt width (Int.ofNat (r.eval s width τ env t lets).eraseDups.length)
    add := fun a b => do boundedInt width ((← a) + (← b))
    subtract := fun a b => do boundedInt width ((← a) - (← b))
    multiply := fun a b => do boundedInt width ((← a) * (← b))
    divide := fun a b => do
      let x ← a; let y ← b
      if y = 0 then none else boundedInt width (x.tdiv y)
    remainder := fun a b => do
      let x ← a; let y ← b
      if y = 0 then none else boundedInt width (x.tmod y) } none

/-- Ordinary classical temporal truth over natural time. The fold carries
closures, so neither captured environments nor time are reset by evaluation. -/
def formulaAlgebra (s : Schema) (width : Nat) (τ : Trace) : FormulaAlgebra FormulaMeaning where
  truth := fun _ _ _ => True
  falsity := fun _ _ _ => False
  equal := fun a b env lets t => ∀ row, row ∈ a.eval s width τ env t lets ↔ row ∈ b.eval s width τ env t lets
  subset := fun a b env lets t => ∀ row, row ∈ a.eval s width τ env t lets → row ∈ b.eval s width τ env t lets
  mult := fun m r env lets t => m.holds (r.eval s width τ env t lets).eraseDups.length = true
  compare := fun op a b env lets t => ∃ x y, a.eval s width τ env t lets = some x ∧
    b.eval s width τ env t lets = some y ∧ op.holds x y = true
  unary := fun op p env lets t => match op with
    | .neg => ¬ p env lets t
    | .after => p env lets (t + 1)
    | .always => ∀ j, t ≤ j → p env lets j
    | .eventually => ∃ j, t ≤ j ∧ p env lets j
    | .before => ∃ j, t = j + 1 ∧ p env lets j
    | .once => ∃ j, j ≤ t ∧ p env lets j
    | .historically => ∀ j, j ≤ t → p env lets j
  binary := fun op p q env lets t => match op with
    | .conj => p env lets t ∧ q env lets t
    | .disj => p env lets t ∨ q env lets t
    | .implies => p env lets t → q env lets t
    | .until => ∃ j, t ≤ j ∧ q env lets j ∧ ∀ k, t ≤ k → k < j → p env lets k
    | .releases => ∀ j, t ≤ j → (∀ k, t ≤ k → k < j → ¬ p env lets k) → q env lets j
    | .since => ∃ j, j ≤ t ∧ q env lets j ∧ ∀ k, j < k → k ≤ t → p env lets k
    | .triggered => ∀ j, j ≤ t → (∀ k, j < k → k ≤ t → ¬ p env lets k) → q env lets j
  all := fun r p env lets t => ∀ x, [x] ∈ r.eval s width τ env t lets → p (x :: env) lets t
  exists_ := fun r p env lets t => ∃ x, [x] ∈ r.eval s width τ env t lets ∧ p (x :: env) lets t
  let_ := fun r p env lets t => p env ((fun u => r.eval s width τ env u lets) :: lets) t

def Formula.Holds (s : Schema) (width : Nat) (τ : Trace) (env : Environment) (t : Nat) (p : Formula)
    (lets : LetEnv := []) : Prop :=
  p.fold (formulaAlgebra s width τ) (fun _ _ _ => False) env lets t

/-- Strict observation definedness is separate from truth: negating an overflowing
atom cannot make a model satisfy the command. Every arithmetic branch is checked. -/
def definedAlgebra (s : Schema) (width : Nat) (τ : Trace) : FormulaAlgebra FormulaMeaning where
  truth := fun _ _ _ => True
  falsity := fun _ _ _ => True
  equal := fun _ _ _ _ _ => True
  subset := fun _ _ _ _ _ => True
  mult := fun _ _ _ _ _ => True
  compare := fun _ a b env lets t => (a.eval s width τ env t lets).isSome = true ∧
    (b.eval s width τ env t lets).isSome = true
  unary := fun op p env lets t => match op with
    | .neg => p env lets t
    | .after => p env lets (t + 1)
    | .before => ∀ j, t = j + 1 → p env lets j
    | .once | .historically => ∀ j, j ≤ t → p env lets j
    | .always | .eventually => ∀ j, t ≤ j → p env lets j
  binary := fun op p q env lets t => match op with
    | .conj | .disj | .implies => p env lets t ∧ q env lets t
    | .until | .releases => ∀ j, t ≤ j → p env lets j ∧ q env lets j
    | .since | .triggered => ∀ j, j ≤ t → p env lets j ∧ q env lets j
  all := fun r p env lets t => ∀ x, [x] ∈ r.eval s width τ env t lets → p (x :: env) lets t
  exists_ := fun r p env lets t => ∀ x, [x] ∈ r.eval s width τ env t lets → p (x :: env) lets t
  let_ := fun r p env lets t => p env ((fun u => r.eval s width τ env u lets) :: lets) t

def Formula.Defined (s : Schema) (width : Nat) (τ : Trace) (env : Environment) (t : Nat) (p : Formula)
    (lets : LetEnv := []) : Prop :=
  p.fold (definedAlgebra s width τ) (fun _ _ _ => False) env lets t

/-- Inventory is shared; declarations hold in every state. Type disjointness is
trace-wide, so an object cannot migrate between sibling types on reappearance. -/
def Trace.Declarations (s : Schema) (τ : Trace) : Prop :=
  τ.inventory.Pairwise (· ≠ ·) ∧
  (∀ t, (τ.state t).wellFormed s.declarations = true ∧
    (τ.state t).declarations s.declarations = true ∧
    ∀ xs ∈ (τ.state t).signatures, ∀ x ∈ xs, x ∈ τ.inventory) ∧
  (∀ (i : Nat), s.mutableSignatures[i]? = some false → ∀ t x,
    x ∈ ((τ.state t).signatures[i]?.getD []) ↔ x ∈ ((τ.state 0).signatures[i]?.getD [])) ∧
  (∀ (i : Nat), s.mutableFields[i]? = some false → ∀ t row,
    row ∈ ((τ.state t).fields[i]?.getD []) ↔ row ∈ ((τ.state 0).fields[i]?.getD [])) ∧
  (∀ (i j : Nat) (a b : Alloy.Signature), s.declarations.signatures[i]? = some a →
    s.declarations.signatures[j]? = some b → i ≠ j → a.parent = b.parent →
    ∀ t u x, x ∈ ((τ.state t).signatures[i]?.getD []) →
      x ∉ ((τ.state u).signatures[j]?.getD []))

/-- Per-signature scopes bound the union over all times, never frame population.
Exact scopes are admitted only on static signatures. Spare pool entries are ignored. -/
def Trace.InScope (scopes : List Scope) (τ : Trace) : Prop :=
  ∀ (i : Nat) (scope : Scope), scopes[i]? = some scope → ∃ used : List Nat,
    used.Pairwise (· ≠ ·) ∧
    (∀ x, x ∈ used ↔ ∃ t, x ∈ ((τ.state t).signatures[i]?.getD [])) ∧
    (if scope.exact then used.length = scope.size else used.length ≤ scope.size)

-- [impl->req~compiler-alloy-temporal-target~1]
def Satisfies (m : Module) (τ : Trace) : Prop :=
  m.wellTyped = true ∧ m.safeBounds = true ∧ τ.Declarations m.schema ∧
  τ.InScope m.command.scopes ∧
  (∀ f ∈ m.facts, f.Defined m.schema m.command.bitwidth τ [] 0 ∧
    f.Holds m.schema m.command.bitwidth τ [] 0) ∧
  m.command.body.Defined m.schema m.command.bitwidth τ [] 0 ∧
  (match m.command.kind with
   | .run => m.command.body.Holds m.schema m.command.bitwidth τ [] 0
   | .check => ¬ m.command.body.Holds m.schema m.command.bitwidth τ [] 0) ∧
  (∀ t, (τ.state t).scalarFields m.command.bitwidth m.schema.declarations = true)

/-- Lasso frames are valuations, not temporal truth caches. -/
structure Lasso where
  inventory : List Nat
  frames : List State
  loop : Nat
  nonempty : 0 < frames.length
  loopValid : loop < frames.length

inductive LassoError where
  | emptyTrace | invalidLoop | malformedFrame | invalidInventory
  deriving DecidableEq, BEq

/-- Shape admission does not assume declaration/fact truth. A well-formed
candidate may still violate scopes, immutability or any target formula. -/
def checkLasso (s : Schema) (inventory : List Nat) (frames : List State) (loop : Nat) :
    Except LassoError Lasso :=
  if hn : 0 < frames.length then
    if hl : loop < frames.length then
      if !(frames.all fun frame => frame.wellFormed s.declarations) then
        .error .malformedFrame
      else if !(inventory.Pairwise (· ≠ ·)) || !(frames.all fun frame =>
          frame.signatures.all fun xs => xs.all inventory.contains) then
        .error .invalidInventory
      else .ok ⟨inventory, frames, loop, hn, hl⟩
    else .error .invalidLoop
  else .error .emptyTrace

def Lasso.index (l : Lasso) (t : Nat) : Nat :=
  if t < l.frames.length then t else
    l.loop + (t - l.frames.length) % (l.frames.length - l.loop)

def Lasso.unfold (l : Lasso) : Trace :=
  ⟨l.inventory, fun t => l.frames[l.index t]?.getD ⟨[], [], []⟩⟩

def Lasso.Fits (l : Lasso) (c : Command) : Prop :=
  c.minSteps ≤ l.frames.length ∧ l.frames.length ≤ c.maxSteps

def Lasso.Satisfies (m : Module) (l : Lasso) : Prop :=
  l.Fits m.command ∧ Temporal.Satisfies m l.unfold

-- [proof->req~compiler-alloy-temporal-target~1]
theorem Lasso.index_lt (l : Lasso) (t : Nat) : l.index t < l.frames.length := by
  unfold Lasso.index
  split
  · assumption
  · have h := Nat.mod_lt (t - l.frames.length) (show 0 < l.frames.length - l.loop by
      have := l.loopValid; omega)
    have := l.loopValid
    omega

theorem Lasso.index_initial (l : Lasso) : l.index 0 = 0 := by
  simp [Lasso.index, l.nonempty]

theorem Lasso.index_loop (l : Lasso) : l.index l.frames.length = l.loop := by
  simp [Lasso.index]

theorem Lasso.index_periodic (l : Lasso) (t : Nat) (h : l.frames.length ≤ t) :
    l.index (t + (l.frames.length - l.loop)) = l.index t := by
  have ht : ¬ t < l.frames.length := by omega
  have hs : ¬ t + (l.frames.length - l.loop) < l.frames.length := by omega
  simp only [Lasso.index, ite_eq_right ht, ite_eq_right hs]
  rw [show t + (l.frames.length - l.loop) - l.frames.length =
    (t - l.frames.length) + (l.frames.length - l.loop) by omega]
  simp

theorem prime_eval (s : Schema) (w : Nat) (τ : Trace) (e : Environment) (t : Nat) (r : Rel)
    (lets : LetEnv := []) :
    (Rel.prime r).eval s w τ e t lets = r.eval s w τ e (t + 1) lets := by
  simp only [Rel.eval, Rel.fold, Rel.prime, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases h : r.code.foldl (relationAlgebra s w τ).step (some []) with
  | none => rfl
  | some xs =>
    cases xs with
    | nil => rfl
    | cons x xs => cases xs <;> rfl

theorem prime_capture (s : Schema) (w : Nat) (τ : Trace) (e : Environment) (t i : Nat)
    (lets : LetEnv := []) :
    (Rel.prime (.var i)).eval s w τ e t lets = (Rel.var i).eval s w τ e t lets := rfl

/-- Immutability is extensional; tuple/list ordering has no semantic significance. -/
theorem static_signature_prime (s : Schema) (w : Nat) (τ : Trace) (e : Environment) (t i : Nat)
    (hd : τ.Declarations s) (hs : s.mutableSignatures[i]? = some false) (lets : LetEnv := []) :
    (Formula.equal (.sig i) (.prime (.sig i))).Holds s w τ e t lets := by
  intro row
  have same := hd.2.2.1 i hs
  change row ∈ (((τ.state t).signatures[i]?.getD []).map fun x => [Atom.object x]) ↔
    row ∈ (((τ.state (t + 1)).signatures[i]?.getD []).map fun x => [Atom.object x])
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨x, (same (t + 1) x).mpr ((same t x).mp hx), rfl⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨x, (same t x).mpr ((same (t + 1) x).mp hx), rfl⟩

-- [proof->req~compiler-alloy-temporal-target~1]
theorem before_initial (s : Schema) (w : Nat) (τ : Trace) (e : Environment)
    (p : Formula) (hp : p.Built) (lets : LetEnv := []) :
    ¬ (Formula.unary .before p).Holds s w τ e 0 lets := by
  unfold Formula.Holds
  rw [Formula.fold_unary _ _ _ _ hp]
  simp [formulaAlgebra]

theorem before_succ (s : Schema) (w : Nat) (τ : Trace) (e : Environment)
    (p : Formula) (hp : p.Built) (t : Nat) (lets : LetEnv := []) :
    (Formula.unary .before p).Holds s w τ e (t + 1) lets ↔ p.Holds s w τ e t lets := by
  unfold Formula.Holds
  rw [Formula.fold_unary _ _ _ _ hp]
  simp [formulaAlgebra]

theorem birth_initial (s : Schema) (w : Nat) (τ : Trace) (e : Environment)
    (p : Formula) (hp : p.Built) (lets : LetEnv := []) :
    p.birth.Holds s w τ e 0 lets ↔ p.Holds s w τ e 0 lets := by
  unfold Formula.birth Formula.Holds
  rw [Formula.fold_binary _ _ _ _ _ hp (.unary .neg (.unary .before hp)),
    Formula.fold_unary _ _ _ _ (.unary .before hp), Formula.fold_unary _ _ _ _ hp]
  simp [formulaAlgebra]

theorem birth_succ (s : Schema) (w : Nat) (τ : Trace) (e : Environment)
    (p : Formula) (hp : p.Built) (t : Nat) (lets : LetEnv := []) :
    p.birth.Holds s w τ e (t + 1) lets ↔
      p.Holds s w τ e (t + 1) lets ∧ ¬ p.Holds s w τ e t lets := by
  unfold Formula.birth Formula.Holds
  rw [Formula.fold_binary _ _ _ _ _ hp (.unary .neg (.unary .before hp)),
    Formula.fold_unary _ _ _ _ (.unary .before hp), Formula.fold_unary _ _ _ _ hp]
  simp [formulaAlgebra]

theorem weakUntil_meaning (s : Schema) (w : Nat) (τ : Trace) (e : Environment)
    (p q : Formula) (hp : p.Built) (hq : q.Built) (t : Nat) (lets : LetEnv := []) :
    (p.weakUntil q).Holds s w τ e t lets ↔
      (Formula.binary .until p q).Holds s w τ e t lets ∨
      (Formula.unary .always p).Holds s w τ e t lets := by
  simp only [Formula.weakUntil, Formula.Holds,
    Formula.fold_binary _ _ _ _ _ (.binary .until hp hq) (.unary .always hp)]
  rfl

-- [proof->req~compiler-alloy-temporal-target~1]
theorem let_holds (s : Schema) (w : Nat) (τ : Trace) (e : Environment) (t : Nat)
    (r : Rel) (p : Formula) (hp : p.Built) (lets : LetEnv := []) :
    (Formula.let_ r p).Holds s w τ e t lets ↔
      p.Holds s w τ e t ((fun u => r.eval s w τ e u lets) :: lets) := by
  simp only [Formula.Holds, Formula.fold_let _ _ _ _ hp]
  rfl

theorem let_defined (s : Schema) (w : Nat) (τ : Trace) (e : Environment) (t : Nat)
    (r : Rel) (p : Formula) (hp : p.Built) (lets : LetEnv := []) :
    (Formula.let_ r p).Defined s w τ e t lets ↔
      p.Defined s w τ e t ((fun u => r.eval s w τ e u lets) :: lets) := by
  simp only [Formula.Defined, Formula.fold_let _ _ _ _ hp]
  rfl

end ClaferCompiler.Backend.Alloy.Temporal

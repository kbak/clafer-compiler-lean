module

public import ClaferCompiler.Backend.Alloy.Behavioral.Full.LetAnalysis
public import ClaferCompiler.Correctness.Behavioral.Full.CollectionsObservations
public import ClaferCompiler.Correctness.Behavioral.Full.RangesValues
public import ClaferCompiler.Correctness.Behavioral.Full.StructureSteps
public import Clafer.Behavioral.StructuralObservation

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full.LetAnalysis
open Backend.Alloy.Temporal
open Backend.Alloy.Behavioral.Full
open Backend.Alloy.Behavioral.Full.LetAnalysis
open IR.Behavioral

/-! ## 1. Variable occurrence monotonicity and `VarsOk` invariants -/

/-- Exact variable-occurrence specification over `SetExpr` via the kernel
recursor (reduces definitionally on every constructor; zero `_unsafe_rec`). -/
def varUsedSet (under : Bool) (idx : Nat) {n : Nat} (a : SetExpr k n) : Bool :=
  SetExpr.rec (motive := fun _ => Bool → Nat → Bool)
    (fun _ _ => false)
    (fun _ _ => false)
    (fun _ _ => false)
    (fun i u j => u && i.val == j)
    (fun _ _ _ => false)
    (fun _ _ ha hb u j => ha u j || hb u j)
    (fun _ _ ha hb u j => ha u j || hb u j)
    (fun _ _ ha hb u j => ha u j || hb u j)
    (fun _ _ ha u j => ha u j)
    (fun _ _ _ => false)
    a under idx

/-- Exact variable-occurrence specification over the 6 mutually nested expression
sorts via the kernel recursors (reduces definitionally on every constructor). -/
def varUsedCollection (under : Bool) (idx : Nat) {n : Nat} (a : Expression.Collection k n) : Bool :=
  Expression.Collection.rec
    (motive_1 := fun _ _ => Bool → Nat → Bool)
    (motive_2 := fun _ _ => Bool → Nat → Bool)
    (motive_3 := fun _ _ => Bool → Nat → Bool)
    (motive_4 := fun _ _ => Bool → Nat → Bool)
    (motive_5 := fun _ _ => Bool → Nat → Bool)
    (motive_6 := fun _ _ => Bool → Nat → Bool)
    (fun {_} s u j => varUsedSet u j s)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hds ha u j => hds u j || ha u (j + 1))
    (fun {_} _ _ _ _ hd hf ha u j => hd u j || hf u (j + 1) || ha u (j + 1))
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ => false)
    (fun {_} _ _ ha hds u j => ha u j || hds u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} s _ ha u j => varUsedSet u j s || ha u j)
    (fun {_} l _ _ u j => varUsedSet u j l)
    (fun {_} _ arity _ _ _ hd ha u j => hd u j || ha u (j + arity))
    (fun {_} _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hd ha u j => hd u j || ha u (j + 1))
    (fun {_} _ _ hd ha u j => hd u j || ha u (j + 1))
    a under idx

def varUsedInteger (under : Bool) (idx : Nat) {n : Nat} (a : Expression.Integer k n) : Bool :=
  Expression.Integer.rec
    (motive_1 := fun _ _ => Bool → Nat → Bool)
    (motive_2 := fun _ _ => Bool → Nat → Bool)
    (motive_3 := fun _ _ => Bool → Nat → Bool)
    (motive_4 := fun _ _ => Bool → Nat → Bool)
    (motive_5 := fun _ _ => Bool → Nat → Bool)
    (motive_6 := fun _ _ => Bool → Nat → Bool)
    (fun {_} s u j => varUsedSet u j s)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hds ha u j => hds u j || ha u (j + 1))
    (fun {_} _ _ _ _ hd hf ha u j => hd u j || hf u (j + 1) || ha u (j + 1))
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ => false)
    (fun {_} _ _ ha hds u j => ha u j || hds u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} s _ ha u j => varUsedSet u j s || ha u j)
    (fun {_} l _ _ u j => varUsedSet u j l)
    (fun {_} _ arity _ _ _ hd ha u j => hd u j || ha u (j + arity))
    (fun {_} _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hd ha u j => hd u j || ha u (j + 1))
    (fun {_} _ _ hd ha u j => hd u j || ha u (j + 1))
    a under idx

def varUsedCollections (under : Bool) (idx : Nat) {n : Nat} (a : Expression.Collections k n) : Bool :=
  Expression.Collections.rec
    (motive_1 := fun _ _ => Bool → Nat → Bool)
    (motive_2 := fun _ _ => Bool → Nat → Bool)
    (motive_3 := fun _ _ => Bool → Nat → Bool)
    (motive_4 := fun _ _ => Bool → Nat → Bool)
    (motive_5 := fun _ _ => Bool → Nat → Bool)
    (motive_6 := fun _ _ => Bool → Nat → Bool)
    (fun {_} s u j => varUsedSet u j s)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hds ha u j => hds u j || ha u (j + 1))
    (fun {_} _ _ _ _ hd hf ha u j => hd u j || hf u (j + 1) || ha u (j + 1))
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ => false)
    (fun {_} _ _ ha hds u j => ha u j || hds u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} s _ ha u j => varUsedSet u j s || ha u j)
    (fun {_} l _ _ u j => varUsedSet u j l)
    (fun {_} _ arity _ _ _ hd ha u j => hd u j || ha u (j + arity))
    (fun {_} _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hd ha u j => hd u j || ha u (j + 1))
    (fun {_} _ _ hd ha u j => hd u j || ha u (j + 1))
    a under idx

def varUsedPredicate (under : Bool) (idx : Nat) {n : Nat} (a : Expression.Predicate k n) : Bool :=
  Expression.Predicate.rec
    (motive_1 := fun _ _ => Bool → Nat → Bool)
    (motive_2 := fun _ _ => Bool → Nat → Bool)
    (motive_3 := fun _ _ => Bool → Nat → Bool)
    (motive_4 := fun _ _ => Bool → Nat → Bool)
    (motive_5 := fun _ _ => Bool → Nat → Bool)
    (motive_6 := fun _ _ => Bool → Nat → Bool)
    (fun {_} s u j => varUsedSet u j s)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hds ha u j => hds u j || ha u (j + 1))
    (fun {_} _ _ _ _ hd hf ha u j => hd u j || hf u (j + 1) || ha u (j + 1))
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ => false)
    (fun {_} _ _ ha hds u j => ha u j || hds u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} s _ ha u j => varUsedSet u j s || ha u j)
    (fun {_} l _ _ u j => varUsedSet u j l)
    (fun {_} _ arity _ _ _ hd ha u j => hd u j || ha u (j + arity))
    (fun {_} _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hd ha u j => hd u j || ha u (j + 1))
    (fun {_} _ _ hd ha u j => hd u j || ha u (j + 1))
    a under idx

def varUsedAtom (under : Bool) (idx : Nat) {n : Nat} (a : Expression.Atom k n) : Bool :=
  Expression.Atom.rec
    (motive_1 := fun _ _ => Bool → Nat → Bool)
    (motive_2 := fun _ _ => Bool → Nat → Bool)
    (motive_3 := fun _ _ => Bool → Nat → Bool)
    (motive_4 := fun _ _ => Bool → Nat → Bool)
    (motive_5 := fun _ _ => Bool → Nat → Bool)
    (motive_6 := fun _ _ => Bool → Nat → Bool)
    (fun {_} s u j => varUsedSet u j s)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hds ha u j => hds u j || ha u (j + 1))
    (fun {_} _ _ _ _ hd hf ha u j => hd u j || hf u (j + 1) || ha u (j + 1))
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ => false)
    (fun {_} _ _ ha hds u j => ha u j || hds u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} s _ ha u j => varUsedSet u j s || ha u j)
    (fun {_} l _ _ u j => varUsedSet u j l)
    (fun {_} _ arity _ _ _ hd ha u j => hd u j || ha u (j + arity))
    (fun {_} _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hd ha u j => hd u j || ha u (j + 1))
    (fun {_} _ _ hd ha u j => hd u j || ha u (j + 1))
    a under idx

def varUsedFormula (under : Bool) (idx : Nat) {n : Nat} (a : Expression.Formula k n) : Bool :=
  Expression.Collection.rec_1
    (motive_1 := fun _ _ => Bool → Nat → Bool)
    (motive_2 := fun _ _ => Bool → Nat → Bool)
    (motive_3 := fun _ _ => Bool → Nat → Bool)
    (motive_4 := fun _ _ => Bool → Nat → Bool)
    (motive_5 := fun _ _ => Bool → Nat → Bool)
    (motive_6 := fun _ _ => Bool → Nat → Bool)
    (fun {_} s u j => varUsedSet u j s)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ ha u j => ha u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hds ha u j => hds u j || ha u (j + 1))
    (fun {_} _ _ _ _ hd hf ha u j => hd u j || hf u (j + 1) || ha u (j + 1))
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ _ => false)
    (fun {_} _ _ ha hds u j => ha u j || hds u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} s _ ha u j => varUsedSet u j s || ha u j)
    (fun {_} l _ _ u j => varUsedSet u j l)
    (fun {_} _ arity _ _ _ hd ha u j => hd u j || ha u (j + arity))
    (fun {_} _ _ => false)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ ha hb u j => ha u j || hb u j)
    (fun {_} _ _ _ hc ha hb u j => hc u j || ha u j || hb u j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ ha _ j => ha true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ _ ha hb _ j => ha true j || hb true j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ ha u j => ha u j)
    (fun {_} _ _ _ hd ha u j => hd u j || ha u (j + 1))
    (fun {_} _ _ hd ha u j => hd u j || ha u (j + 1))
    a under idx

theorem varUsedSet_false (idx : Nat) (a : SetExpr k n) :
    varUsedSet false idx a = false := by
  induction a with
  | empty | this | root | var | extent | thisStep => rfl
  | union _ _ iha ihb | inter _ _ iha ihb | diff _ _ iha ihb =>
    exact Bool.or_eq_false_iff.mpr ⟨iha, ihb⟩
  | step _ _ iha => exact iha

theorem varUsedFormula_mono {n : Nat} {idx : Nat} (a : Expression.Formula k n) :
    varUsedFormula true idx a = false → varUsedFormula false idx a = false := by
  refine Expression.Collection.rec_1
    (motive_1 := fun _ x => ∀ idx, varUsedCollection true idx x = false → varUsedCollection false idx x = false)
    (motive_2 := fun _ x => ∀ idx, varUsedInteger true idx x = false → varUsedInteger false idx x = false)
    (motive_3 := fun _ x => ∀ idx, varUsedCollections true idx x = false → varUsedCollections false idx x = false)
    (motive_4 := fun _ x => ∀ idx, varUsedPredicate true idx x = false → varUsedPredicate false idx x = false)
    (motive_5 := fun _ x => ∀ idx, varUsedAtom true idx x = false → varUsedAtom false idx x = false)
    (motive_6 := fun _ x => ∀ idx, varUsedFormula true idx x = false → varUsedFormula false idx x = false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a idx
  · intro _ s idx _; exact varUsedSet_false idx s
  · intro _ _ _ _; rfl
  · intro _ _ ih idx h; exact ih idx h
  · intro _ _ _ ih idx h; exact ih idx h
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ _ ih idx h; exact ih idx h
  · intro _ _ _ ih idx h; exact ih idx h
  · intro _ _ _ _ ihc iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨hca, hb⟩
    rcases Bool.or_eq_false_iff.mp hca with ⟨hc, ha⟩
    exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨ihc idx hc, iha idx ha⟩, ihb idx hb⟩
  · intro _ _ _ _; rfl
  · intro _ _ ih idx h; exact ih idx h
  · intro _ _ ih idx h; exact ih idx h
  · intro _ _ ih idx h; exact ih idx h
  · intro _ _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ ih idx h; exact ih idx h
  · intro _ _ _ _ ihds iha idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨hds, ha⟩
    exact Bool.or_eq_false_iff.mpr ⟨ihds idx hds, iha (idx + 1) ha⟩
  · intro _ _ _ _ _ ihd ihf iha idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨hdf, ha⟩
    rcases Bool.or_eq_false_iff.mp hdf with ⟨hd, hf⟩
    exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨ihd idx hd, ihf (idx + 1) hf⟩, iha (idx + 1) ha⟩
  · intro _ _ _ _ ihc iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨hca, hb⟩
    rcases Bool.or_eq_false_iff.mp hca with ⟨hc, ha⟩
    exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨ihc idx hc, iha idx ha⟩, ihb idx hb⟩
  · intro _ _ _; rfl
  · intro _ _ _ iha ihds idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hds⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihds idx hds⟩
  · intro _ _ ih idx h; exact ih idx h
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ ih idx h; exact ih idx h
  · intro _ s _ iha idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨_, ha⟩
    exact Bool.or_eq_false_iff.mpr ⟨varUsedSet_false idx s, iha idx ha⟩
  · intro _ l _ _ idx _; exact varUsedSet_false idx l
  · intro _ _ arity _ _ _ ihd iha idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨hd, ha⟩
    exact Bool.or_eq_false_iff.mpr ⟨ihd idx hd, iha (idx + arity) ha⟩
  · intro _ _ _; rfl
  · intro _ _ ih idx h; exact ih idx h
  · intro _ _ ih idx h; exact ih idx h
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ _ iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
    exact Bool.or_eq_false_iff.mpr ⟨iha idx ha, ihb idx hb⟩
  · intro _ _ _ _ ihc iha ihb idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨hca, hb⟩
    rcases Bool.or_eq_false_iff.mp hca with ⟨hc, ha⟩
    exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨ihc idx hc, iha idx ha⟩, ihb idx hb⟩
  · intro _ _ _ idx h; exact h
  · intro _ _ _ idx h; exact h
  · intro _ _ _ idx h; exact h
  · intro _ _ _ _ _ idx h; exact h
  · intro _ _ _ _ _ idx h; exact h
  · intro _ _ _ idx h; exact h
  · intro _ _ _ idx h; exact h
  · intro _ _ _ idx h; exact h
  · intro _ _ _ idx h; exact h
  · intro _ _ _ _ _ idx h; exact h
  · intro _ _ _ _ _ idx h; exact h
  · intro _ _ ih idx h; exact ih idx h
  · intro _ _ ih idx h; exact ih idx h
  · intro _ _ _ _ ihd iha idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨hd, ha⟩
    exact Bool.or_eq_false_iff.mpr ⟨ihd idx hd, iha (idx + 1) ha⟩
  · intro _ _ _ ihd iha idx h
    rcases Bool.or_eq_false_iff.mp h with ⟨hd, ha⟩
    exact Bool.or_eq_false_iff.mpr ⟨ihd idx hd, iha (idx + 1) ha⟩

theorem varUsedAt_sound (k : Nat) (d : Nat) :
    (∀ {n} under idx (a : SetExpr k n),
      (varUsedAt k d).set under idx a = false → varUsedSet under idx a = false) ∧
    (∀ {n} under idx (a : Expression.Collection k n),
      (varUsedAt k d).collection under idx a = false → varUsedCollection under idx a = false) ∧
    (∀ {n} under idx (a : Expression.Integer k n),
      (varUsedAt k d).integer under idx a = false → varUsedInteger under idx a = false) ∧
    (∀ {n} under idx (a : Expression.Collections k n),
      (varUsedAt k d).collections under idx a = false → varUsedCollections under idx a = false) ∧
    (∀ {n} under idx (a : Expression.Predicate k n),
      (varUsedAt k d).predicate under idx a = false → varUsedPredicate under idx a = false) ∧
    (∀ {n} under idx (a : Expression.Atom k n),
      (varUsedAt k d).atom under idx a = false → varUsedAtom under idx a = false) ∧
    (∀ {n} under idx (a : Expression.Formula k n),
      (varUsedAt k d).formula under idx a = false → varUsedFormula under idx a = false) := by
  induction d with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ _ _ _ h <;> cases h
  | succ d ih =>
    obtain ⟨ihS, ihC, ihI, ihCs, ihP, ihA, ihF⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ under idx a h
      cases a with
      | empty | this | root | var _ | extent _ | thisStep _ => exact h
      | union a b | inter a b | diff a b =>
        rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihS under idx a ha, ihS under idx b hb⟩
      | step _ a => exact ihS under idx a h
    · intro _ under idx a h
      cases a with
      | set a => exact ihS under idx a h
      | literal _ => rfl
      | integer a => exact ihI under idx a h
      | extreme _ a | step _ a | ofType _ a => exact ihC under idx a h
      | union a b | inter a b | diff a b =>
        rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihC under idx a ha, ihC under idx b hb⟩
      | ite c a b =>
        rcases Bool.or_eq_false_iff.mp h with ⟨hca, hb⟩
        rcases Bool.or_eq_false_iff.mp hca with ⟨hc, ha⟩
        exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨ihF under idx c hc, ihC under idx a ha⟩,
          ihC under idx b hb⟩
    · intro _ under idx a h
      cases a with
      | literal _ => rfl
      | coerce a | extract a | cardinality a => exact ihC under idx a h
      | binary _ a b =>
        rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihI under idx a ha, ihI under idx b hb⟩
      | negate a => exact ihI under idx a h
      | fold _ ds a =>
        rcases Bool.or_eq_false_iff.mp h with ⟨hds, ha⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihCs under idx ds hds, ihI under (idx + 1) a ha⟩
      | filteredFold _ d f a =>
        rcases Bool.or_eq_false_iff.mp h with ⟨hdf, ha⟩
        rcases Bool.or_eq_false_iff.mp hdf with ⟨hd, hf⟩
        exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨ihC under idx d hd, ihF under (idx + 1) f hf⟩,
          ihI under (idx + 1) a ha⟩
      | ite c a b =>
        rcases Bool.or_eq_false_iff.mp h with ⟨hca, hb⟩
        rcases Bool.or_eq_false_iff.mp hca with ⟨hc, ha⟩
        exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨ihF under idx c hc, ihI under idx a ha⟩,
          ihI under idx b hb⟩
    · intro _ under idx a h
      cases a with
      | nil => rfl
      | cons a ds =>
        rcases Bool.or_eq_false_iff.mp h with ⟨ha, hds⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihC under idx a ha, ihCs under idx ds hds⟩
    · intro _ under idx a h
      cases a with
      | inhabited a => exact ihC under idx a h
      | equal a b | subset a b =>
        rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihC under idx a ha, ihC under idx b hb⟩
      | integerEqual a b | less a b =>
        rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihI under idx a ha, ihI under idx b hb⟩
    · intro _ under idx a h
      cases a with
      | primitive a => exact ihP under idx a h
      | inContext s a =>
        rcases Bool.or_eq_false_iff.mp h with ⟨hs, ha⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihS under idx s hs, ihF under idx a ha⟩
      | equalClosed l _ => exact ihS under idx l h
      | count _ arity _ dom a =>
        rcases Bool.or_eq_false_iff.mp h with ⟨hd, ha⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihC under idx dom hd, ihF under (idx + arity) a ha⟩
    · intro _ under idx a h
      cases a with
      | truth => rfl
      | atom a => exact ihA under idx a h
      | not a | initially a | «finally» a => exact ihF under idx a h
      | and a b | or a b | implies a b | iff a b | xor a b =>
        rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihF under idx a ha, ihF under idx b hb⟩
      | ite c a b =>
        rcases Bool.or_eq_false_iff.mp h with ⟨hca, hb⟩
        rcases Bool.or_eq_false_iff.mp hca with ⟨hc, ha⟩
        exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨ihF under idx c hc, ihF under idx a ha⟩,
          ihF under idx b hb⟩
      | next a | eventually a | always a | previous a | weakPrevious a | once a | historically a =>
        exact ihF true idx a h
      | strongUntil a b | weakUntil a b | since a b | triggered a b =>
        rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihF true idx a ha, ihF true idx b hb⟩
      | quant _ dom a | letSet dom a =>
        rcases Bool.or_eq_false_iff.mp h with ⟨hd, ha⟩
        exact Bool.or_eq_false_iff.mpr ⟨ihC under idx dom hd, ihF under (idx + 1) a ha⟩

/-- `VarsOk` tracks two invariants across nested scopes:
1. Inactive variables (non-rigid `let` binders whose capture time has been left by a
   temporal operator) do not occur anywhere in the subexpression.
2. Non-rigid variables do not occur under a time-shifting temporal operator. -/
def VarsOk (used : Bool → Nat → α → Bool) (active rigid : Fin n → Bool) (a : α) : Prop :=
  (∀ i : Fin n, active i = false → used true i.val a = false) ∧
  (∀ i : Fin n, rigid i = false → used false i.val a = false)

abbrev VarsOkSet (active rigid : Fin n → Bool) (a : SetExpr k n) : Prop :=
  VarsOk (fun u i x => varUsedSet u i x) active rigid a

abbrev VarsOkCollection (active rigid : Fin n → Bool) (a : Expression.Collection k n) : Prop :=
  VarsOk (fun u i x => varUsedCollection u i x) active rigid a

abbrev VarsOkInteger (active rigid : Fin n → Bool) (a : Expression.Integer k n) : Prop :=
  VarsOk (fun u i x => varUsedInteger u i x) active rigid a

abbrev VarsOkCollections (active rigid : Fin n → Bool) (a : Expression.Collections k n) : Prop :=
  VarsOk (fun u i x => varUsedCollections u i x) active rigid a

abbrev VarsOkPredicate (active rigid : Fin n → Bool) (a : Expression.Predicate k n) : Prop :=
  VarsOk (fun u i x => varUsedPredicate u i x) active rigid a

abbrev VarsOkAtom (active rigid : Fin n → Bool) (a : Expression.Atom k n) : Prop :=
  VarsOk (fun u i x => varUsedAtom u i x) active rigid a

abbrev VarsOkFormula (active rigid : Fin n → Bool) (a : Expression.Formula k n) : Prop :=
  VarsOk (fun u i x => varUsedFormula u i x) active rigid a

def extendActive (active : Fin n → Bool) (arity : Nat) : Fin (n + arity) → Bool :=
  fun i => if h : i.val < arity then true else active ⟨i.val - arity, by omega⟩

theorem VarsOk.closed {used : Bool → Nat → α → Bool} {active rigid : Fin 0 → Bool} (a : α) :
    VarsOk used active rigid a :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

theorem VarsOkSet.var_active {active rigid : Fin n → Bool} {i : Fin n}
    (hok : VarsOkSet (k := k) active rigid (.var i)) : active i = true := by
  cases h : active i with
  | true => rfl
  | false =>
    have hf := hok.1 i h
    simp [varUsedSet] at hf

theorem VarsOk.step {usedA : Bool → Nat → α → Bool} {usedB : Bool → Nat → β → Bool}
    {active rigid : Fin n → Bool} {a : α} {b : β}
    (hok : VarsOk usedA active rigid a)
    (hstep : ∀ under idx, usedA under idx a = false → usedB under idx b = false) :
    VarsOk usedB active rigid b :=
  ⟨fun i hi => hstep true i.val (hok.1 i hi), fun i hi => hstep false i.val (hok.2 i hi)⟩

theorem VarsOkFormula.of_temporal {active rigid : Fin n → Bool} {parent child : Expression.Formula k n}
    (hok : VarsOkFormula active rigid parent)
    (hstep : ∀ under idx, varUsedFormula under idx parent = false →
      varUsedFormula true idx child = false) :
    VarsOkFormula (fun i => active i && rigid i) rigid child := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases Bool.and_eq_false_iff.mp hi with ha | hr
    · exact hstep true i.val (hok.1 i ha)
    · exact hstep false i.val (hok.2 i hr)
  · intro i hr
    exact varUsedFormula_mono child (hstep false i.val (hok.2 i hr))

theorem VarsOk.push_rigid {usedParent : Bool → Nat → α → Bool} {usedChild : Bool → Nat → β → Bool}
    {active rigid : Fin n → Bool} {parent : α} {child : β}
    (hok : VarsOk usedParent active rigid parent)
    (hstep : ∀ under idx, usedParent under idx parent = false →
      usedChild under (idx + 1) child = false) :
    VarsOk usedChild (Fin.cases true active) (Fin.cases true rigid) child := by
  refine ⟨?_, ?_⟩
  · intro i hi
    cases i using Fin.cases with
    | zero => simp at hi
    | succ j => exact hstep true j.val (hok.1 j hi)
  · intro i hi
    cases i using Fin.cases with
    | zero => simp at hi
    | succ j => exact hstep false j.val (hok.2 j hi)

theorem VarsOk.push_nonRigid {usedParent : Bool → Nat → α → Bool}
    {active rigid : Fin n → Bool} {parent : α} {child : Expression.Formula k (n + 1)}
    (hok : VarsOk usedParent active rigid parent)
    (hnot : varUsedFormula false 0 child = false)
    (hstep : ∀ under idx, usedParent under idx parent = false →
      varUsedFormula under (idx + 1) child = false) :
    VarsOkFormula (Fin.cases true active) (Fin.cases false rigid) child := by
  refine ⟨?_, ?_⟩
  · intro i hi
    cases i using Fin.cases with
    | zero => simp at hi
    | succ j => exact hstep true j.val (hok.1 j hi)
  · intro i hi
    cases i using Fin.cases with
    | zero => exact hnot
    | succ j => exact hstep false j.val (hok.2 j hi)

theorem VarsOkAtom.of_count {active rigid : Fin n → Bool} {q : Grouped.Count}
    {arity : Nat} {disjoint : Bool} {d : Expression.Collection k n}
    {a : Expression.Formula k (n + arity)}
    (hok : VarsOkAtom active rigid (.count q arity disjoint d a)) :
    VarsOkFormula (extendActive active arity) (extendActive rigid arity) a := by
  refine ⟨?_, ?_⟩
  · intro i hi
    unfold extendActive at hi
    split at hi
    · simp at hi
    · rename_i hge
      have h := hok.1 ⟨i.val - arity, by omega⟩ hi
      simp only [varUsedAtom, Bool.or_eq_false_iff] at h
      have hidx : i.val - arity + arity = i.val := by omega
      exact hidx ▸ h.2
  · intro i hi
    unfold extendActive at hi
    split at hi
    · simp at hi
    · rename_i hge
      have h := hok.2 ⟨i.val - arity, by omega⟩ hi
      simp only [varUsedAtom, Bool.or_eq_false_iff] at h
      have hidx : i.val - arity + arity = i.val := by omega
      exact hidx ▸ h.2

/-! ## 2. Soundness of `isRigid` -/

/-- All signatures `0..k` have time-invariant atom membership. -/
abbrev StaticSigs (k : Nat) (τ : Trace) : Prop :=
  ∀ i ≤ k, ∀ t₁ t₂ x,
    x ∈ (τ.state t₁).signatures[i]?.getD [] ↔ x ∈ (τ.state t₂).signatures[i]?.getD []

/-- Field 0 (`parent`) has time-invariant tuple membership. -/
abbrev StaticParent (τ : Trace) : Prop :=
  ∀ t₁ t₂ row,
    row ∈ (τ.state t₁).fields[0]?.getD [] ↔ row ∈ (τ.state t₂).fields[0]?.getD []

/-- Rigid `let` bindings in scope evaluate to time-invariant relations. -/
abbrev LetRigidOk (letRigid : List Bool) (lets : LetEnv) : Prop :=
  ∀ i : Nat, letRigid[i]? = some true →
    ∃ fn : Nat → Relation, lets[i]? = some fn ∧ ∀ u₁ u₂ row, row ∈ fn u₁ ↔ row ∈ fn u₂

theorem TraceRep.staticSigs {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) : StaticSigs k target.unfold := by
  intro i hi t₁ t₂ x
  cases i with
  | zero =>
    rw [rep.allObjects t₁ x, rep.allObjects t₂ x]
  | succ j =>
    have hj : j < k := by omega
    have hsig : signatureId (⟨j, hj⟩ : Fin k) = j + 1 := Nat.add_comm 1 j
    rw [← hsig, rep.directTypes t₁ ⟨j, hj⟩ x, rep.directTypes t₂ ⟨j, hj⟩ x]

theorem TraceRep.staticParent {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) : StaticParent target.unfold := by
  intro t₁ t₂ row
  rw [rep.parents t₁ row, rep.parents t₂ row]

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem isRigid_sound {k : Nat} {s : Schema} {w : Nat} {τ : Trace} {e : Environment}
    {letRigid : List Bool} {lets : LetEnv} {r : Rel}
    (hsigs : StaticSigs k τ) (hpar : StaticParent τ) (hlets : LetRigidOk letRigid lets)
    (hterm : r.Term) (hrigid : isRigid k letRigid r = true) :
    Stable s w τ e r lets := by
  refine ⟨hterm, ?_⟩
  induction hterm with
  | empty _ | var _ | ints | integer _ =>
    intro _ _ _; exact Iff.rfl
  | sig i =>
    have hi : i ≤ k := by simpa [isRigid, Rel.sig, isRigidOp] using hrigid
    intro t u row
    change row ∈ ((τ.state t).signatures[i]?.getD []).map (fun x => [Atom.object x]) ↔
      row ∈ ((τ.state u).signatures[i]?.getD []).map (fun x => [Atom.object x])
    simp only [List.mem_map]
    exact exists_congr fun x => and_congr_left fun _ => hsigs i hi t u x
  | field i =>
    cases i with
    | zero =>
      intro t u row
      change row ∈ ((τ.state t).fields[0]?.getD []).map (List.map Atom.object) ↔
        row ∈ ((τ.state u).fields[0]?.getD []).map (List.map Atom.object)
      simp only [List.mem_map]
      exact exists_congr fun r => and_congr_left fun _ => hpar t u r
    | succ j =>
      simp [isRigid, Rel.field, isRigidOp] at hrigid
  | letVar i =>
    have hi : letRigid[i]? = some true := by
      simp only [isRigid, Rel.letVar, List.all_cons, List.all_nil, Bool.and_true, isRigidOp] at hrigid
      cases hl : letRigid[i]? with
      | none => simp [hl] at hrigid
      | some b =>
        cases b
        · simp [hl] at hrigid
        · rfl
    obtain ⟨fn, hfn, hstable⟩ := hlets i hi
    intro t u row
    change row ∈ ((lets[i]?.map fun f => f t).getD []) ↔
      row ∈ ((lets[i]?.map fun f => f u).getD [])
    simp only [hfn, Option.map_some, Option.getD_some]
    exact hstable t u row
  | univ => simp [isRigid, Rel.univ, isRigidOp] at hrigid
  | iden => simp [isRigid, Rel.iden, isRigidOp] at hrigid
  | values _ => simp [isRigid, Rel.values, isRigidOp] at hrigid
  | @union a b ha hb iha ihb =>
    have hsplit : isRigid k letRigid a = true ∧ isRigid k letRigid b = true := by
      simp only [isRigid, Rel.union, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, isRigidOp, Bool.and_eq_true] at hrigid
      exact hrigid
    have ia := iha hsplit.1
    have ib := ihb hsplit.2
    intro t u row
    simp only [Rel.eval_union ha hb, List.mem_eraseDups, List.mem_append]
    exact or_congr (ia t u row) (ib t u row)
  | @inter a b ha hb iha ihb =>
    have hsplit : isRigid k letRigid a = true ∧ isRigid k letRigid b = true := by
      simp only [isRigid, Rel.inter, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, isRigidOp, Bool.and_eq_true] at hrigid
      exact hrigid
    have ia := iha hsplit.1
    have ib := ihb hsplit.2
    intro t u row
    simp only [Rel.eval_inter ha hb, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
    exact and_congr (ia t u row) (ib t u row)
  | @diff a b ha hb iha ihb =>
    have hsplit : isRigid k letRigid a = true ∧ isRigid k letRigid b = true := by
      simp only [isRigid, Rel.diff, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, isRigidOp, Bool.and_eq_true] at hrigid
      exact hrigid
    have ia := iha hsplit.1
    have ib := ihb hsplit.2
    intro t u row
    simp only [Rel.eval_diff ha hb, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    exact and_congr (ia t u row) (not_congr (ib t u row))
  | @product a b ha hb iha ihb =>
    have hsplit : isRigid k letRigid a = true ∧ isRigid k letRigid b = true := by
      simp only [isRigid, Rel.product, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, isRigidOp, Bool.and_eq_true] at hrigid
      exact hrigid
    have ia := iha hsplit.1
    have ib := ihb hsplit.2
    intro t u row
    simp only [Rel.eval_product ha hb, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
    exact exists_congr fun x => and_congr (ia t u x)
      (exists_congr fun y => and_congr_left fun _ => ib t u y)
  | @join a b ha hb iha ihb =>
    have hsplit : isRigid k letRigid a = true ∧ isRigid k letRigid b = true := by
      simp only [isRigid, Rel.join, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, isRigidOp, Bool.and_eq_true] at hrigid
      exact hrigid
    have ia := iha hsplit.1
    have ib := ihb hsplit.2
    intro t u row
    simp only [Rel.eval_join ha hb, List.mem_eraseDups, List.mem_flatMap, List.mem_map,
      List.mem_filter]
    exact exists_congr fun x => and_congr (ia t u x)
      (exists_congr fun y => and_congr_left fun _ => and_congr_left fun _ => ib t u y)
  | @transpose a ha iha =>
    have hsplit : isRigid k letRigid a = true := by
      simp only [isRigid, Rel.transpose, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, isRigidOp] at hrigid
      exact hrigid
    have ia := iha hsplit
    intro t u row
    simp only [Rel.eval_transpose ha, List.mem_eraseDups, List.mem_map]
    exact exists_congr fun x => and_congr_left fun _ => ia t u x
  | @prime a ha _ =>
    simp [isRigid, Rel.prime, isRigidOp] at hrigid

/-! ## 3. Structural laws and soundness of `singletonCollectionDecl` -/

abbrev effModel (v : IR.BehavioralStructural.Validated k) : Clafer.Semantics.EffectiveCore k :=
  (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore

/-- Structural invariants of an observed trace sufficient to prove the
guaranteed-singleton declaration analysis sound. -/
structure StructuralLaws (v : IR.BehavioralStructural.Validated k)
    (σ : Clafer.Behavioral.Trace (Fin k) U) : Prop where
  root_head : ∀ t x,
    x ∈ (σ.raw (effModel v) t).head v.core.structural.root ↔ x = σ.identities.root
  root_separate : ∀ t d, d ≠ v.core.structural.root →
    σ.identities.root ∉ (σ.raw (effModel v) t).head d
  concrete : ∀ x, v.core.authoredAbstract[σ.identities.directType x] = false
  root_type : σ.identities.directType σ.identities.root = v.core.structural.root
  parent_exists : ∀ x, x ≠ σ.identities.root → ∃ p, σ.identities.parent x = some p
  parent_live : ∀ t x p, x ∈ σ.live t → σ.identities.parent x = some p → p ∈ σ.live t
  parent_typed : ∀ x p, σ.identities.parent x = some p →
    ∃ c, (v.core.structural.get (σ.identities.directType x)).parent = some c ∧
      (effModel v).Ancestor (σ.identities.directType p) c
  multiplicities : ∀ t d c, (v.core.structural.get d).parent = some c →
    ∀ p, p ∈ (σ.raw (effModel v) t).head c →
      DPGraph.Predicates.InRange
        (SemanticsBridge.Structural.bounds (v.core.structural.get d).localBounds)
        {x : U // (σ.raw (effModel v) t).contains d p x}
  deref_unique : ∀ t d owner target,
    v.analysis.referenceOwners[d] = some owner →
    (v.core.structural.get owner).reference.target = some target →
    ∀ x, x ∈ (σ.raw (effModel v) t).head d →
      ∃! y, (SemanticsBridge.Behavioral.step (.deref d)).relation (effModel v) σ t x y
  deref_typed : ∀ t d owner target,
    v.analysis.referenceOwners[d] = some owner →
    (v.core.structural.get owner).reference.target = some target →
    ∀ x y, (SemanticsBridge.Behavioral.step (.deref d)).relation (effModel v) σ t x y →
      y ∈ (σ.raw (effModel v) t).head target

theorem structuralLaws_of_valid {U : Type} (v : IR.BehavioralStructural.Validated k)
    {τ : Clafer.Behavioral.Trace (Fin k) U}
    (valid : Clafer.Behavioral.Structural.Valid (SemanticsBridge.BehavioralStructural.interpret v.core) τ) :
    StructuralLaws v
      (Clafer.Behavioral.Structural.observed (SemanticsBridge.BehavioralStructural.interpret v.core) τ) := by
  let m := SemanticsBridge.BehavioralStructural.interpret v.core
  refine {
    root_head := fun t x => (valid.states t).root_head x
    root_separate := fun t d hd => (valid.states t).root_separate d hd
    concrete := valid.identities.concrete
    root_type := valid.identities.root_type
    parent_exists := valid.identities.parent_exists
    parent_live := valid.parent_live
    parent_typed := valid.identities.parent_typed
    multiplicities := fun t d c hc p hp => (valid.states t).multiplicities d c hc p hp
    deref_unique := ?_
    deref_typed := ?_ }
  · intro t d owner target howner _ x hx
    have ho := SemanticsBridge.BehavioralStructural.owner_sound
      v.checked.2.1 v.checked.1.2.2.2.2.1 howner
    obtain ⟨y, hy, huniq⟩ := valid.inherited_reference ho hx
    refine ⟨y, (Clafer.Behavioral.Structural.observed_deref m τ valid t d x y).mpr hy, ?_⟩
    intro z hz
    exact huniq z ((Clafer.Behavioral.Structural.observed_deref m τ valid t d x z).mp hz)
  · intro t d owner target howner htarget x y hrel
    have ho := SemanticsBridge.BehavioralStructural.owner_sound
      v.checked.2.1 v.checked.1.2.2.2.2.1 howner
    have htarget' : (m.family.reference owner).target = some target := by
      simpa [m, SemanticsBridge.BehavioralStructural.interpret,
        SemanticsBridge.Structural.interpret] using htarget
    exact valid.target_typed ho htarget'
      ((Clafer.Behavioral.Structural.observed_deref m τ valid t d x y).mp hrel)

/-- `SingletonSpec v σ t S od` states that `S = {x}` and, when `od = some d`,
that unique element `x` lies in `(σ.raw (effModel v) t).head d`. -/
def SingletonSpec (v : IR.BehavioralStructural.Validated k)
    (σ : Clafer.Behavioral.Trace (Fin k) U) (t : Nat) (S : Set U) (od : Option (Fin k)) : Prop :=
  ∃ x, S = {x} ∧ ∀ d, od = some d → x ∈ (σ.raw (effModel v) t).head d

private theorem existsUnique_of_inRange_one {U : Type u} {P : U → Prop}
    (h : DPGraph.Predicates.InRange ⟨1, .finite 1⟩ {x : U // P x}) : ∃! x, P x := by
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := h
  refine ⟨(e₁ 0).val, (e₁ 0).property, ?_⟩
  intro y hy
  have heq : (⟨y, hy⟩ : {x : U // P x}) = e₁ 0 :=
    e₂.injective (Subsingleton.elim _ _)
  exact congrArg Subtype.val heq

private theorem bounds_one_eq :
    SemanticsBridge.Structural.bounds { lower := 1, upper := .finite 1 } = ⟨1, .finite 1⟩ := rfl

theorem isRootSingleton_sound {v : IR.BehavioralStructural.Validated k}
    {σ : Clafer.Behavioral.Trace (Fin k) U}
    (laws : StructuralLaws v σ) (t : Nat) (c : Fin k)
    (h : isRootSingleton v c = true) :
    SingletonSpec v σ t ((σ.raw (effModel v) t).head c) (some c) := by
  simp only [isRootSingleton, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨_, hparent⟩, hbounds⟩, hall⟩ := h
  have hrootMem : σ.identities.root ∈ (σ.raw (effModel v) t).head v.core.structural.root :=
    (laws.root_head t σ.identities.root).mpr rfl
  have hinRange := laws.multiplicities t c v.core.structural.root hparent σ.identities.root hrootMem
  rw [hbounds, bounds_one_eq] at hinRange
  obtain ⟨x, hx, huniq⟩ := existsUnique_of_inRange_one hinRange
  have hxHead : x ∈ (σ.raw (effModel v) t).head c := ⟨hx.1.2.1, hx.2.1⟩
  refine ⟨x, Set.ext fun y => ⟨?_, ?_⟩, fun d hd => by cases Option.some.inj hd; exact hxHead⟩
  · intro hy
    have hca : c ∈ v.analysis.ancestors[σ.identities.directType y] :=
      (ancestor_iff v (σ.identities.directType y) c).mpr hy.2
    have hconc : v.core.authoredAbstract[σ.identities.directType y] = false := laws.concrete y
    have hyParentDecl : (v.core.structural.get (σ.identities.directType y)).parent =
        some v.core.structural.root := by
      rcases hall (σ.identities.directType y) with hnot | hpar
      · rcases hnot with hna | habs
        · exact (hna hca).elim
        · rw [hconc] at habs; cases habs
      · exact hpar
    have hyNeRoot : y ≠ σ.identities.root := by
      intro heq
      subst heq
      rw [laws.root_type] at hyParentDecl
      have hrootNoPar := v.checked.1.2.2.1.1
      rw [hrootNoPar] at hyParentDecl
      cases hyParentDecl
    obtain ⟨p, hp⟩ := laws.parent_exists y hyNeRoot
    have hpLive : p ∈ σ.live t := laws.parent_live t y p hy.1 hp
    obtain ⟨q, hq, hanc⟩ := laws.parent_typed y p hp
    have hqRoot : q = v.core.structural.root := Option.some.inj (hq.symm.trans hyParentDecl)
    subst hqRoot
    have hpRoot : p = σ.identities.root := (laws.root_head t p).mp ⟨hpLive, hanc⟩
    subst hpRoot
    have hcontains : (σ.raw (effModel v) t).contains c σ.identities.root y :=
      ⟨⟨hrootMem.1, hy.1, hp⟩, hy.2, hx.2.2⟩
    exact Set.mem_singleton_iff.mpr (huniq y hcontains)
  · intro hy
    exact (Set.mem_singleton_iff.mp hy) ▸ hxHead

theorem singletonStepDecl_sound {v : IR.BehavioralStructural.Validated k}
    {σ : Clafer.Behavioral.Trace (Fin k) U}
    (laws : StructuralLaws v σ) (t : Nat) (st : Step k) {S : Set U}
    {base : SingletonDecl k} {od : Option (Fin k)}
    (hbase : ∀ b, base = some b → SingletonSpec v σ t S b)
    (hstep : singletonStepDecl v st base = some od) :
    SingletonSpec v σ t ((SemanticsBridge.Behavioral.step st).image (effModel v) σ t S) od := by
  cases base with
  | none => cases hstep
  | some b =>
    cases b with
    | none => cases hstep
    | some d =>
      obtain ⟨x, rfl, hxd⟩ := hbase (some d) rfl
      have hxHead : x ∈ (σ.raw (effModel v) t).head d := hxd d rfl
      cases st with
      | child c =>
        simp only [singletonStepDecl] at hstep
        cases hpar : (v.core.structural.get c).parent with
        | none => simp [hpar] at hstep
        | some p =>
          simp only [hpar] at hstep
          split at hstep
          · rename_i hcond
            cases Option.some.inj hstep
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨_, hdp⟩, hbounds⟩ := hcond
            have hxp : x ∈ (σ.raw (effModel v) t).head p :=
              ⟨hxHead.1, hxHead.2.trans ((ancestor_iff v d p).mp hdp)⟩
            have hinRange := laws.multiplicities t c p hpar x hxp
            rw [hbounds, bounds_one_eq] at hinRange
            obtain ⟨y, hy, huniq⟩ := existsUnique_of_inRange_one hinRange
            have hyHead : y ∈ (σ.raw (effModel v) t).head c := ⟨hy.1.2.1, hy.2.1⟩
            refine ⟨y, Set.ext fun z => ?_, fun d' hd' => by cases Option.some.inj hd'; exact hyHead⟩
            simp only [Clafer.Behavioral.Step.image, SemanticsBridge.Behavioral.step,
              Clafer.Behavioral.Step.relation, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
            exact ⟨fun hz => huniq z hz, fun hz => hz ▸ hy⟩
          · cases hstep
      | deref c =>
        simp only [singletonStepDecl] at hstep
        split at hstep
        · rename_i hdc
          cases howner : v.analysis.referenceOwners[c] with
          | none => simp [howner] at hstep
          | some owner =>
            simp only [howner] at hstep
            cases htarget : (v.core.structural.get owner).reference.target with
            | none => simp [htarget] at hstep
            | some target =>
              simp only [htarget] at hstep
              cases Option.some.inj hstep
              have hxc : x ∈ (σ.raw (effModel v) t).head c :=
                ⟨hxHead.1, hxHead.2.trans ((ancestor_iff v d c).mp hdc)⟩
              obtain ⟨y, hy, huniq⟩ := laws.deref_unique t c owner target howner htarget x hxc
              have hyHead := laws.deref_typed t c owner target howner htarget x y hy
              refine ⟨y, Set.ext fun z => ?_, ?_⟩
              · simp only [Clafer.Behavioral.Step.image, Set.mem_ofPred_eq,
                  Set.mem_singleton_iff, exists_eq_left]
                exact ⟨fun hz => huniq z hz, fun hz => hz ▸ hy⟩
              · intro d' hd'
                cases hint : integerDeclaration v target with
                | true => simp [hint] at hd'
                | false =>
                  simp only [hint, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd'
                  exact hd' ▸ hyHead
        · cases hstep
      | parent =>
        simp only [singletonStepDecl] at hstep
        split at hstep
        · rename_i hne
          cases Option.some.inj hstep
          have hdNeRoot : d ≠ v.core.structural.root := by simpa using hne
          have hxNeRoot : x ≠ σ.identities.root := by
            intro heq
            exact laws.root_separate t d hdNeRoot (heq ▸ hxHead)
          obtain ⟨y, hy⟩ := laws.parent_exists x hxNeRoot
          have hyLive : y ∈ σ.live t := laws.parent_live t x y hxHead.1 hy
          refine ⟨y, Set.ext fun z => ?_, ?_⟩
          · simp only [Clafer.Behavioral.Step.image, SemanticsBridge.Behavioral.step,
              Clafer.Behavioral.Step.relation, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
            exact ⟨fun ⟨hz, _⟩ => Option.some.inj (hz.symm.trans hy), fun hz => ⟨hz ▸ hy, hz ▸ hyLive⟩⟩
          · intro p hp
            unfold uniqueParentDecl at hp
            cases hdpar : (v.core.structural.get d).parent with
            | none => simp [hdpar] at hp
            | some p' =>
              simp only [hdpar] at hp
              split at hp
              · rename_i hcond
                have hpEq : p' = p := Option.some.inj hp
                subst hpEq
                simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
                  Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hcond
                have hda : d ∈ v.analysis.ancestors[σ.identities.directType x] :=
                  (ancestor_iff v (σ.identities.directType x) d).mpr hxHead.2
                have hconc : v.core.authoredAbstract[σ.identities.directType x] = false := laws.concrete x
                have hxParDecl : (v.core.structural.get (σ.identities.directType x)).parent = some p' := by
                  rcases hcond.2 (σ.identities.directType x) with hnot | hpar
                  · rcases hnot with hna | habs
                    · exact (hna hda).elim
                    · rw [hconc] at habs; cases habs
                  · exact hpar
                obtain ⟨q, hq, hanc⟩ := laws.parent_typed x y hy
                have hqp : q = p' := Option.some.inj (hq.symm.trans hxParDecl)
                exact ⟨hyLive, hqp ▸ hanc⟩
              · cases hp
        · cases hstep

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem singletonDeclOf_toRaw {k : Nat} (sd : SingletonDecl k) :
    singletonDeclOf k (singletonDeclToRaw sd) = sd := by
  cases sd with
  | none => rfl
  | some od =>
    cases od with
    | none => rfl
    | some d => simp [singletonDeclOf, singletonDeclToRaw, d.isLt]

theorem setHeadDecl_sound {v : IR.BehavioralStructural.Validated k}
    {σ : Clafer.Behavioral.Trace (Fin k) (Completion o)} {t : Nat}
    (laws : StructuralLaws v σ)
    {varElem : Vector (Option Nat) n} {liveOwner : Option Nat}
    {ρ : Clafer.Behavioral.Environment (Completion o) n}
    (hvarElem : ∀ (i : Fin n) (d : Fin k), varElem[i] = some d.val →
      ∀ x ∈ ρ.lookup i, x ∈ (σ.raw (effModel v) t).head d)
    (hlive : ∀ d' : Fin k, liveOwner = some d'.val → ρ.this ∈ (σ.raw (effModel v) t).head d')
    (s : SetExpr k n) (d : Fin k)
    (hd : setHeadDecl v varElem liveOwner s = some d.val)
    {x : Completion o}
    (hx : x ∈ (SemanticsBridge.Behavioral.setExpr s).eval (effModel v) σ ρ t) :
    x ∈ (σ.raw (effModel v) t).head d := by
  cases s with
  | root =>
    have heq : v.core.structural.root = d := Fin.ext (Option.some.inj hd)
    subst heq
    exact (laws.root_head t x).mpr (Set.mem_singleton_iff.mp hx)
  | this =>
    have hthis : x = ρ.this := hx.1
    subst hthis
    exact hlive d hd
  | var i =>
    exact hvarElem i d hd x hx
  | extent c =>
    change (if integerDeclaration v c then none else some c.val) = some d.val at hd
    cases hi : integerDeclaration v c with
    | true => simp [hi] at hd
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
      have heq : c = d := Fin.ext hd
      subst heq
      exact hx
  | thisStep st =>
    cases st with
    | child ch =>
      change (if integerDeclaration v ch then none else some ch.val) = some d.val at hd
      cases hi : integerDeclaration v ch with
      | true => simp [hi] at hd
      | false =>
        simp only [hi, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
        have heq : ch = d := Fin.ext hd
        subst heq
        obtain ⟨_, _, hrel⟩ := hx
        exact ⟨hrel.1.2.1, hrel.2.1⟩
    | deref c =>
      change (match v.analysis.referenceOwners[c] with
        | some owner => match (v.core.structural.get owner).reference.target with
          | some target => if integerDeclaration v target then none else some target.val
          | none => none
        | none => none) = some d.val at hd
      cases ho : v.analysis.referenceOwners[c] with
      | none => simp [ho] at hd
      | some owner =>
        simp only [ho] at hd
        cases ht : (v.core.structural.get owner).reference.target with
        | none => simp [ht] at hd
        | some target =>
          simp only [ht] at hd
          cases hi : integerDeclaration v target with
          | true => simp [hi] at hd
          | false =>
            simp only [hi, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
            have heq : target = d := Fin.ext hd
            subst heq
            obtain ⟨_, _, hrel⟩ := hx
            exact laws.deref_typed t c owner target ho ht _ x hrel
    | parent => cases hd
  | step st a =>
    cases st with
    | child ch =>
      change (if integerDeclaration v ch then none else some ch.val) = some d.val at hd
      cases hi : integerDeclaration v ch with
      | true => simp [hi] at hd
      | false =>
        simp only [hi, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
        have heq : ch = d := Fin.ext hd
        subst heq
        obtain ⟨_, _, hrel⟩ := hx
        exact ⟨hrel.1.2.1, hrel.2.1⟩
    | deref c =>
      change (match v.analysis.referenceOwners[c] with
        | some owner => match (v.core.structural.get owner).reference.target with
          | some target => if integerDeclaration v target then none else some target.val
          | none => none
        | none => none) = some d.val at hd
      cases ho : v.analysis.referenceOwners[c] with
      | none => simp [ho] at hd
      | some owner =>
        simp only [ho] at hd
        cases ht : (v.core.structural.get owner).reference.target with
        | none => simp [ht] at hd
        | some target =>
          simp only [ht] at hd
          cases hi : integerDeclaration v target with
          | true => simp [hi] at hd
          | false =>
            simp only [hi, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
            have heq : target = d := Fin.ext hd
            subst heq
            obtain ⟨_, _, hrel⟩ := hx
            exact laws.deref_typed t c owner target ho ht _ x hrel
    | parent => cases hd
  | empty | union _ _ | inter _ _ | diff _ _ => cases hd

theorem collectionHeadDecl_sound {v : IR.BehavioralStructural.Validated k}
    {σ : Clafer.Behavioral.Trace (Fin k) (Completion o)} {t : Nat}
    (laws : StructuralLaws v σ)
    {varElem : Vector (Option Nat) n} {liveOwner : Option Nat}
    {ρ : Clafer.Behavioral.Environment (Completion o) n}
    (hvarElem : ∀ (i : Fin n) (d : Fin k), varElem[i] = some d.val →
      ∀ x ∈ ρ.lookup i, x ∈ (σ.raw (effModel v) t).head d)
    (hlive : ∀ d' : Fin k, liveOwner = some d'.val → ρ.this ∈ (σ.raw (effModel v) t).head d')
    (c : Expression.Collection k n) {S : Set (Completion o)}
    (hS : SemanticsBridge.Behavioral.Expression.collection (effModel v) σ completeIntegers c ρ t = some S)
    (d : Fin k) (hd : collectionHeadDecl v varElem liveOwner c = some d.val)
    {x : Completion o} (hx : x ∈ S) :
    x ∈ (σ.raw (effModel v) t).head d := by
  cases c with
  | set s =>
    have hSe : (SemanticsBridge.Behavioral.setExpr s).eval (effModel v) σ ρ t = S := Option.some.inj hS
    subst S
    exact setHeadDecl_sound laws hvarElem hlive s d hd hx
  | step st a =>
    obtain ⟨T, _, rfl⟩ := Option.map_eq_some_iff.mp hS
    cases st with
    | child ch =>
      change (if integerDeclaration v ch then none else some ch.val) = some d.val at hd
      cases hi : integerDeclaration v ch with
      | true => simp [hi] at hd
      | false =>
        simp only [hi, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
        have heq : ch = d := Fin.ext hd
        subst heq
        obtain ⟨_, _, hrel⟩ := hx
        exact ⟨hrel.1.2.1, hrel.2.1⟩
    | deref r =>
      change (match v.analysis.referenceOwners[r] with
        | some owner => match (v.core.structural.get owner).reference.target with
          | some target => if integerDeclaration v target then none else some target.val
          | none => none
        | none => none) = some d.val at hd
      cases ho : v.analysis.referenceOwners[r] with
      | none => simp [ho] at hd
      | some owner =>
        simp only [ho] at hd
        cases ht : (v.core.structural.get owner).reference.target with
        | none => simp [ht] at hd
        | some target =>
          simp only [ht] at hd
          cases hi : integerDeclaration v target with
          | true => simp [hi] at hd
          | false =>
            simp only [hi, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
            have heq : target = d := Fin.ext hd
            subst heq
            obtain ⟨_, _, hrel⟩ := hx
            exact laws.deref_typed t r owner target ho ht _ x hrel
    | parent => cases hd
  | literal _ | integer _ | extreme _ _ | union _ _ | inter _ _ | diff _ _ | ofType _ _ | ite _ _ _ =>
    cases hd

theorem singletonSpec_of_headDecl {v : IR.BehavioralStructural.Validated k}
    {σ : Clafer.Behavioral.Trace (Fin k) (Completion o)} {t : Nat}
    {elemHead : Option Nat} {x : Completion o}
    (hhead : ∀ d : Fin k, elemHead = some d.val → x ∈ (σ.raw (effModel v) t).head d) :
    ∀ od, singletonDeclOf k (some elemHead) = some od → SingletonSpec v σ t {x} od := by
  intro od hod
  cases he : elemHead with
  | none =>
    simp only [he, singletonDeclOf, Option.some.injEq] at hod
    subst od
    exact ⟨x, rfl, fun _ h => by cases h⟩
  | some id =>
    simp only [he, singletonDeclOf, Option.some.injEq] at hod
    subst od
    refine ⟨x, rfl, fun d hd => ?_⟩
    split at hd
    · rename_i hlt
      have heq : ⟨id, hlt⟩ = d := Option.some.inj hd
      subst heq
      exact hhead ⟨id, hlt⟩ he
    · cases hd

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem singletonAt_sound {v : IR.BehavioralStructural.Validated k}
    {σ : Clafer.Behavioral.Trace (Fin k) (Completion o)} {t : Nat}
    (laws : StructuralLaws v σ) (d : Nat) :
    (∀ {n} {estimates : Expression.Ranges.Context n}
      {varSingle : Vector (Option (Option Nat)) n} {liveOwner : Option Nat}
      {ρ : Clafer.Behavioral.Environment (Completion o) n} (a : SetExpr k n) {od : Option (Fin k)},
      (∀ i : Fin n, Ranges.CollectionBound completeIntegers estimates[i] (ρ.lookup i)) →
      (∀ (i : Fin n) od', singletonDeclOf k varSingle[i] = some od' → SingletonSpec v σ t (ρ.lookup i) od') →
      (∀ d' : Fin k, liveOwner = some d'.val → ρ.this ∈ (σ.raw (effModel v) t).head d') →
      (singletonAt v d).set estimates varSingle liveOwner a = some od →
      SingletonSpec v σ t ((SemanticsBridge.Behavioral.setExpr a).eval (effModel v) σ ρ t) od) ∧
    (∀ {n} {estimates : Expression.Ranges.Context n}
      {varSingle : Vector (Option (Option Nat)) n} {liveOwner : Option Nat}
      {ρ : Clafer.Behavioral.Environment (Completion o) n} (a : Expression.Collection k n)
      {S : Set (Completion o)} {od : Option (Fin k)},
      (∀ i : Fin n, Ranges.CollectionBound completeIntegers estimates[i] (ρ.lookup i)) →
      (∀ (i : Fin n) od', singletonDeclOf k varSingle[i] = some od' → SingletonSpec v σ t (ρ.lookup i) od') →
      (∀ d' : Fin k, liveOwner = some d'.val → ρ.this ∈ (σ.raw (effModel v) t).head d') →
      SemanticsBridge.Behavioral.Expression.collection (effModel v) σ completeIntegers a ρ t = some S →
      (singletonAt v d).collection estimates varSingle liveOwner a = some od →
      SingletonSpec v σ t S od) := by
  induction d with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
  | succ d ih =>
    obtain ⟨ihS, ihC⟩ := ih
    refine ⟨?_, ?_⟩
    · intro _ estimates varSingle liveOwner ρ a od hranges hvars hlive h
      cases a with
      | empty => cases h
      | this =>
        change liveOwnerDecl k liveOwner = some od at h
        unfold liveOwnerDecl at h
        cases ho : liveOwner with
        | none => simp [ho] at h
        | some id =>
          simp only [ho] at h
          split at h
          · rename_i hlt
            cases Option.some.inj h
            have hmem := hlive ⟨id, hlt⟩ ho
            refine ⟨ρ.this, Set.ext fun x => ?_, fun d' hd' => by cases Option.some.inj hd'; exact hmem⟩
            simp only [SemanticsBridge.Behavioral.setExpr, Clafer.Behavioral.SetExpr.eval,
              Set.mem_ofPred_eq, Set.mem_singleton_iff]
            exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx ▸ hmem.1⟩⟩
          · cases h
      | root =>
        cases Option.some.inj h
        refine ⟨σ.identities.root, rfl, fun d' hd' => by
          cases Option.some.inj hd'
          exact (laws.root_head t σ.identities.root).mpr rfl⟩
      | var i =>
        change (match singletonDeclOf k varSingle[i] with
          | some od' => some od'
          | none => if estimates[i].minBudget == 1 && estimates[i].budget == 1 then some none else none) = some od at h
        cases hv : singletonDeclOf k varSingle[i] with
        | some od' =>
          simp only [hv, Option.some.injEq] at h
          subst h
          exact hvars i od' hv
        | none =>
          simp only [hv] at h
          split at h
          · rename_i hcard
            cases Option.some.inj h
            simp only [Bool.and_eq_true, beq_iff_eq] at hcard
            have hb := hranges i
            have hncard : (ρ.lookup i).ncard = 1 := by
              have hlo := hb.lower
              have hhi := hb.card
              omega
            obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hncard
            exact ⟨x, hx, fun _ hd => by cases hd⟩
          · cases h
      | extent c =>
        change (if c == v.core.structural.root || isRootSingleton v c then some (some c) else none) = some od at h
        split at h
        · rename_i hcond
          cases Option.some.inj h
          simp only [Bool.or_eq_true, beq_iff_eq] at hcond
          rcases hcond with rfl | hroot
          · refine ⟨σ.identities.root, Set.ext fun x => laws.root_head t x, fun d' hd' => by
              cases Option.some.inj hd'
              exact (laws.root_head t σ.identities.root).mpr rfl⟩
          · exact isRootSingleton_sound laws t c hroot
        · cases h
      | union _ _ | inter _ _ | diff _ _ => cases h
      | step st a =>
        exact singletonStepDecl_sound laws t st (fun b hb => ihS a hranges hvars hlive hb) h
      | thisStep st =>
        apply singletonStepDecl_sound laws t st (base := liveOwnerDecl k liveOwner) _ h
        intro d' hd'
        unfold liveOwnerDecl at hd'
        cases ho : liveOwner with
        | none => simp [ho] at hd'
        | some id =>
          simp only [ho] at hd'
          split at hd'
          · rename_i hlt
            cases Option.some.inj hd'
            exact ⟨ρ.this, rfl, fun d'' hd'' => by cases Option.some.inj hd''; exact hlive ⟨id, hlt⟩ ho⟩
          · cases hd'
    · intro _ estimates varSingle liveOwner ρ a S od hranges hvars hlive hval h
      cases a with
      | set a =>
        have hS : (SemanticsBridge.Behavioral.setExpr a).eval (effModel v) σ ρ t = S :=
          Option.some.inj hval
        subst S
        exact ihS a hranges hvars hlive h
      | literal i =>
        cases Option.some.inj h
        have hS : {completeIntegers.encode i} = S := Option.some.inj hval
        exact ⟨completeIntegers.encode i, hS.symm, fun _ hd => by cases hd⟩
      | integer a =>
        cases Option.some.inj h
        obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp hval
        exact ⟨completeIntegers.encode z, rfl, fun _ hd => by cases hd⟩
      | extreme op a =>
        change (match (singletonAt v d).collection estimates varSingle liveOwner a with
          | some _ => some none | none => none) = some od at h
        cases ha : (singletonAt v d).collection estimates varSingle liveOwner a with
        | none => simp [ha] at h
        | some b' =>
          simp only [ha] at h
          cases Option.some.inj h
          obtain ⟨T, hT, hsel⟩ := Option.bind_eq_some_iff.mp hval
          obtain ⟨x, rfl, _⟩ := ihC a hranges hvars hlive hT ha
          have ⟨hfin, hdom⟩ := (Clafer.Behavioral.Aggregate.select_defined_iff _ _ _).mp ⟨S, hsel⟩
          obtain ⟨y, _, hy⟩ := Clafer.Behavioral.Aggregate.select_singleton
            (SemanticsBridge.Behavioral.Primitive.extreme op) completeIntegers hfin hdom ⟨x, rfl⟩
          exact ⟨y, Option.some.inj (hsel.symm.trans hy), fun _ hd => by cases hd⟩
      | union _ _ | inter _ _ | diff _ _ => cases h
      | step st a =>
        obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp hval
        exact singletonStepDecl_sound laws t st
          (fun b' hb' => ihC a hranges hvars hlive hT hb') h
      | ofType c a =>
        change (match (singletonAt v d).collection estimates varSingle liveOwner a with
          | some (some e) => if c ∈ v.analysis.ancestors[e] then some (some e) else none
          | _ => none) = some od at h
        cases ha : (singletonAt v d).collection estimates varSingle liveOwner a with
        | none => simp [ha] at h
        | some b' =>
          cases b' with
          | none => simp [ha] at h
          | some e =>
            simp only [ha] at h
            split at h
            · rename_i hed
              cases Option.some.inj h
              obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp hval
              obtain ⟨x, rfl, hxe⟩ := ihC a hranges hvars hlive hT ha
              have hxHead := hxe e rfl
              have hanc : (effModel v).Ancestor (σ.identities.directType x) c :=
                hxHead.2.trans ((ancestor_iff v e c).mp hed)
              refine ⟨x, Set.ext fun y => ?_, fun d' hd' => by cases Option.some.inj hd'; exact hxHead⟩
              simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
              exact ⟨fun hy => hy.1, fun hy => ⟨hy, hy ▸ hanc⟩⟩
            · cases h
      | ite c a b' =>
        have hbranch :
            SemanticsBridge.Behavioral.Expression.collection (effModel v) σ completeIntegers a ρ t = some S ∨
            SemanticsBridge.Behavioral.Expression.collection (effModel v) σ completeIntegers b' ρ t = some S := by
          change IR.BehavioralArithmetic.conditional
            (SemanticsBridge.Behavioral.Expression.condition σ
              (SemanticsBridge.Behavioral.Expression.formula (effModel v) σ completeIntegers c) ρ t)
            (SemanticsBridge.Behavioral.Expression.collection (effModel v) σ completeIntegers a ρ t)
            (SemanticsBridge.Behavioral.Expression.collection (effModel v) σ completeIntegers b' ρ t) = some S at hval
          unfold IR.BehavioralArithmetic.conditional at hval
          cases hc : SemanticsBridge.Behavioral.Expression.condition σ
              (SemanticsBridge.Behavioral.Expression.formula (effModel v) σ completeIntegers c) ρ t with
          | none => simp [hc] at hval
          | some cond =>
            cases ha' : SemanticsBridge.Behavioral.Expression.collection (effModel v) σ completeIntegers a ρ t <;>
            cases hb' : SemanticsBridge.Behavioral.Expression.collection (effModel v) σ completeIntegers b' ρ t <;>
            cases cond <;> simp [hc, ha', hb'] at hval
            · exact Or.inr (congrArg some hval)
            · exact Or.inl (congrArg some hval)
        change (match (singletonAt v d).collection estimates varSingle liveOwner a,
            (singletonAt v d).collection estimates varSingle liveOwner b' with
          | some (some da), some (some db) => some (if da == db then some da else none)
          | some _, some _ => some none
          | _, _ => none) = some od at h
        cases ha : (singletonAt v d).collection estimates varSingle liveOwner a with
        | none => simp [ha] at h
        | some oa =>
          cases hb : (singletonAt v d).collection estimates varSingle liveOwner b' with
          | none => simp [ha, hb] at h
          | some ob =>
            simp only [ha, hb] at h
            cases oa with
            | none =>
              cases Option.some.inj h
              rcases hbranch with hvalA | hvalB
              · obtain ⟨x, hx, _⟩ := ihC a hranges hvars hlive hvalA ha
                exact ⟨x, hx, fun _ hd => by cases hd⟩
              · obtain ⟨x, hx, _⟩ := ihC b' hranges hvars hlive hvalB hb
                exact ⟨x, hx, fun _ hd => by cases hd⟩
            | some da =>
              cases ob with
              | none =>
                cases Option.some.inj h
                rcases hbranch with hvalA | hvalB
                · obtain ⟨x, hx, _⟩ := ihC a hranges hvars hlive hvalA ha
                  exact ⟨x, hx, fun _ hd => by cases hd⟩
                · obtain ⟨x, hx, _⟩ := ihC b' hranges hvars hlive hvalB hb
                  exact ⟨x, hx, fun _ hd => by cases hd⟩
              | some db =>
                cases Option.some.inj h
                by_cases heq : da == db
                · have hsame : da = db := beq_iff_eq.mp heq
                  subst hsame
                  simp only [beq_self_eq_true, ↓reduceIte]
                  rcases hbranch with hvalA | hvalB
                  · exact ihC a hranges hvars hlive hvalA ha
                  · exact ihC b' hranges hvars hlive hvalB hb
                · simp only [heq, Bool.false_eq_true, ↓reduceIte]
                  rcases hbranch with hvalA | hvalB
                  · obtain ⟨x, hx, _⟩ := ihC a hranges hvars hlive hvalA ha
                    exact ⟨x, hx, fun _ hd => by cases hd⟩
                  · obtain ⟨x, hx, _⟩ := ihC b' hranges hvars hlive hvalB hb
                    exact ⟨x, hx, fun _ hd => by cases hd⟩

end ClaferCompiler.Correctness.Behavioral.Full.LetAnalysis

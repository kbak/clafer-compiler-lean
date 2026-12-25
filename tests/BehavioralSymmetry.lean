module

public import ClaferCompiler
public import ClaferCompiler.Correctness.Behavioral.Full.SymmetryBreaking

@[expose] public section
namespace ClaferCompiler.Tests.BehavioralSymmetry
open Backend.Alloy
open Backend.Alloy.Behavioral.Full

-- [utest->req~compiler-full-behavioral-correctness~1]
theorem symmetryKind_slotCount_checks :
    (SymmetryKind.staticPartition (k := 5) ⟨1, by decide⟩ 2
      [(⟨2, by decide⟩, 2), (⟨3, by decide⟩, 1)]).slotCount = 3 ∧
    (SymmetryKind.temporalOrder (k := 5) ⟨1, by decide⟩ 4 true .none).slotCount = 4 := by
  decide

-- [utest->req~compiler-full-behavioral-correctness~1]
theorem totalSlotCount_accumulates :
    totalSlotCount (k := 5) [
      ⟨⟨2, by decide⟩, 6, .staticPartition ⟨1, by decide⟩ 1 [(⟨3, by decide⟩, 1), (⟨4, by decide⟩, 1)]⟩,
      ⟨⟨4, by decide⟩, 8, .temporalOrder ⟨1, by decide⟩ 3 true (.strictParents [⟨3, by decide⟩, ⟨4, by decide⟩])⟩
    ] = 5 := by
  decide

-- [utest->req~compiler-full-behavioral-correctness~1]
theorem eraseSymmetrySlots_keeps_base_signatures :
    let st : Temporal.State := {
      signatures := [[0, 1], [0], [1], [1], []]
      fields := [[[1, 0]], [[0, 0], [0, 1]]]
      values := [[]]
    }
    let lasso : Temporal.Lasso := {
      inventory := [0, 1], frames := [st], loop := 0,
      nonempty := by decide, loopValid := by decide }
    (eraseSymmetrySlots 2 lasso).frames.map (·.signatures.length) = [3] ∧
    (eraseSymmetrySlots 2 lasso).frames.map (·.fields) = [st.fields] ∧
    (eraseSymmetrySlots 2 lasso).loop = 0 := by
  decide

end ClaferCompiler.Tests.BehavioralSymmetry

#check ClaferCompiler.Correctness.Behavioral.Full.eraseSymmetrySlots_satisfies_base
#check ClaferCompiler.Correctness.Behavioral.Full.compiledWithSymmetryBreaking_sound
#check ClaferCompiler.Correctness.Behavioral.Full.compiledWithSymmetryBreaking_complete
#check ClaferCompiler.Correctness.Behavioral.Full.compiledWithSymmetryBreaking_complete_observed
#check ClaferCompiler.Correctness.Behavioral.Full.compiledWithSymmetryBreaking_sound_and_complete

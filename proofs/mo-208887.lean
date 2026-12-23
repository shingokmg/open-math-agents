import OMAStatements.S_mo_208887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208887.main := by
  intro _ A
  by_cases hA : A.Nonempty
  · obtain ⟨x, hx⟩ := hA
    left
    refine ⟨fun l => x l.length, x, hx, fun n => ?_⟩
    simp [OMA.S_mo_208887.hist]
  · right
    refine ⟨fun l => 0, fun _ => 0, fun h => hA ⟨_, h⟩, fun n => rfl⟩

import OMAStatements.S_mo_140448
import Mathlib

open OMA.S_mo_140448 in
theorem OMA.solution : type_of% @OMA.S_mo_140448.main := by
  classical
  refine ⟨⟨fun n black white => Finset.univ.filter (HasPassport black white), ?_⟩, ?_, ?_⟩
  · intro n black white p
    simp
  · unfold HasPassport firstTree
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 4 6 * Equiv.swap 5 7, ?_, ?_⟩ <;>
      unfold firstTree <;> decide

import OMAStatements.S_mo_435498
import Mathlib

open CategoryTheory OMA.S_mo_435498 in
theorem OMA.solution : type_of% @OMA.S_mo_435498.main := by
  refine ⟨fun F => ?_⟩
  have key : ∀ i : Fin 2, i = F.middle.1 := by
    intro i
    have h := congrArg (fun f : Operator.Hom mixed (diagonal.obj twoOnes) => f.base i) F.factors
    change (F.left.base i).bind F.right.2 = some i at h
    cases hi : F.left.base i with
    | none => rw [hi] at h; cases h
    | some j => exact F.inert.2 i j hi
  exact absurd ((key 0).trans (key 1).symm) (by decide)

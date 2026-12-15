import OMAStatements.S_mo_397389
import Mathlib

open OMA.S_mo_397389 in
theorem OMA.solution : type_of% @OMA.S_mo_397389.main := by
  intro m
  let s : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun a => ∑ i, a i
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.mul_sum] }
  have hs : ∀ x ∈ LinearMap.range (topDifferential m), s x = 0 := by
    rintro _ ⟨a, rfl⟩
    simp only [s, LinearMap.coe_mk, AddHom.coe_mk, topDifferential]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro p _
    simp [Finset.sum_sub_distrib, Pi.single_apply, ← Finset.mul_sum]
  refine ⟨⟨Submodule.Quotient.mk (Pi.single 0 1), 0, ?_⟩⟩
  intro h
  rw [← Submodule.Quotient.mk_zero, Submodule.Quotient.eq, sub_zero] at h
  have := hs _ h
  simp [s] at this

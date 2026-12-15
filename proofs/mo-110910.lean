import OMAStatements.S_mo_110910
import Mathlib

open OMA.S_mo_110910 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110910.main) := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := MonoidAlgebra ℤ_[2] Unit
  let φ : R →+* ℚ_[2] :=
    (algebraMap ℤ_[2] ℚ_[2]).comp
      (MonoidAlgebra.lift ℤ_[2] ℤ_[2] Unit (1 : Unit →* ℤ_[2])).toRingHom
  letI : Module R ℚ_[2] := Module.compHom ℚ_[2] φ
  have hdec : Decomposable R (ℚ_[2] × ℚ_[2]) := by
    refine ⟨LinearMap.range (LinearMap.inl R ℚ_[2] ℚ_[2]),
      LinearMap.range (LinearMap.inr R ℚ_[2] ℚ_[2]), ?_, ?_, LinearMap.isCompl_range_inl_inr⟩
    · rw [Submodule.ne_bot_iff]
      exact ⟨(1, 0), ⟨1, rfl⟩, by simp⟩
    · rw [Submodule.ne_bot_iff]
      exact ⟨(0, 1), ⟨1, rfl⟩, by simp⟩
  obtain ⟨k, -, U, V, hU, -, -⟩ := ((h 2 Unit (ℚ_[2] × ℚ_[2])).1).1 hdec
  have htop : pPowerSubmodule R (ℚ_[2] × ℚ_[2]) 2 k = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    refine ⟨((2 : ℚ_[2]) ^ k)⁻¹ • x, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [← Nat.cast_smul_eq_nsmul ℚ_[2], smul_smul]
    push_cast
    rw [mul_inv_cancel₀ (by norm_num), one_smul]
  haveI : Subsingleton (Reduction R (ℚ_[2] × ℚ_[2]) 2 k) := by
    unfold Reduction; rw [htop]; infer_instance
  exact hU (Subsingleton.elim _ _)

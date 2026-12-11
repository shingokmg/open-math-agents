import OMAStatements.S_mo_222430

-- Proof of mo-222430
-- Credit: @shingokmg
-- Method: g = complex conjugation restricted to the algebraic closure C of ℚ in ℂ (C is normal over ℚ);
-- g ≠ 1 since g i = -i. If a number field K ⊆ C has unit discriminant then |disc K| = 1 ≤ 2, so
-- finrank ℚ K = 1 by Hermite–Minkowski (abs_discr_gt_two), K = ⊥, and g fixes K pointwise.

namespace OMA.P_mo_222430

open NumberField OMA.S_mo_222430

instance instAC : IsAlgClosure ℚ C := algebraicClosure.isAlgClosure ℚ ℂ

instance instNC : Normal ℚ C := IsAlgClosure.normal ℚ C

noncomputable def g : C ≃ₐ[ℚ] C := (Complex.conjAe.restrictScalars ℚ).restrictNormal C

lemma g_spec (x : C) : ((g x : C) : ℂ) = (starRingEnd ℂ) (x : ℂ) := by
  have := AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) C x
  rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply,
    AlgEquiv.restrictScalars_apply, Complex.conjAe_coe] at this
  exact this

lemma I_mem : Complex.I ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff]
  exact isAlgebraic_iff_isIntegral.mpr ⟨Polynomial.X ^ 2 + 1, by monicity!, by simp⟩

end OMA.P_mo_222430

open NumberField OMA.S_mo_222430 OMA.P_mo_222430 in
theorem OMA.solution : type_of% @OMA.S_mo_222430.main := by
  refine ⟨g, ?_, ?_⟩
  · intro h
    have := congrArg (fun φ : C ≃ₐ[ℚ] C => ((φ ⟨Complex.I, I_mem⟩ : C) : ℂ)) h
    simp only [g_spec, AlgEquiv.one_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2
    norm_num at h2
  · intro K _ _ hK x
    have hdisc : |discr K| = 1 := by
      rcases Int.isUnit_iff.mp hK with h | h <;> simp [h]
    have hfin : Module.finrank ℚ K = 1 := by
      by_contra hne
      have h1 : 1 < Module.finrank ℚ K := by
        have := Module.finrank_pos (R := ℚ) (M := K); omega
      have := abs_discr_gt_two (K := K) h1
      rw [hdisc] at this; norm_num at this
    have hbot : K = ⊥ := IntermediateField.finrank_eq_one_iff.mp hfin
    have hx : (x : C) ∈ (⊥ : IntermediateField ℚ C) := hbot ▸ x.2
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hx
    rw [← hr, AlgEquiv.commutes]


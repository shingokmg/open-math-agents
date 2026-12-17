import OMAStatements.S_mo_446700
import Mathlib

namespace OMA.S_mo_446700.Disproof

open scoped unitInterval

lemma no_cross (h : I → ℝ) (hc : Continuous h) (hne : ∀ t, h t ≠ 0)
    (h0 : h 0 < 0) (h1 : 0 < h 1) : False := by
  have := intermediate_value_univ (0 : I) 1 hc ⟨h0.le, h1.le⟩
  obtain ⟨t, ht⟩ := this
  exact hne t ht

noncomputable def φ : ℝˣ ⧸ (⊥ : Subgroup ℝˣ) → ℝ :=
  Quotient.lift (fun a : ℝˣ => (a : ℝ)) (fun a b hab => by
    have : a = b := by
      have h := QuotientGroup.leftRel_apply.1 hab
      rw [Subgroup.mem_bot, inv_mul_eq_one] at h
      exact h
    rw [this])

lemma φ_mk (a : ℝˣ) : φ (QuotientGroup.mk a) = (a : ℝ) := rfl

lemma φ_cont : Continuous φ :=
  Units.continuous_val.quotient_lift _

lemma φ_ne (q : ℝˣ ⧸ (⊥ : Subgroup ℝˣ)) : φ q ≠ 0 := by
  induction q using QuotientGroup.induction_on with
  | H a => rw [φ_mk]; exact a.ne_zero

end OMA.S_mo_446700.Disproof

open OMA.S_mo_446700 OMA.S_mo_446700.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446700.main) := by
  intro H
  have hcl : IsClosed ((⊥ : Subgroup ℝˣ) : Set ℝˣ) := by
    rw [Subgroup.coe_bot]; exact isClosed_singleton
  obtain ⟨g, hg, f, hf1, hhom⟩ := H ℝ ℝˣ ⊥ hcl (ZerothHomotopy.mk (-1))
  -- g lies in the negative component
  have hJ : Joined g (-1) := Quotient.exact hg
  have hgneg : (g : ℝ) < 0 := by
    rcases lt_or_gt_of_ne g.ne_zero with h | h
    · exact h
    · exfalso
      obtain γ := hJ.somePath
      refine no_cross (fun t => -((γ t : ℝˣ) : ℝ))
        (Units.continuous_val.comp γ.continuous).neg (fun t => neg_ne_zero.2 (γ t).ne_zero) ?_ ?_
      · simp [h]
      · simp
  obtain ⟨F⟩ := hhom
  refine no_cross (fun t => φ (F (t, QuotientGroup.mk 1)))
    (φ_cont.comp (F.continuous.comp (Continuous.prodMk_left _))) (fun t => φ_ne _) ?_ ?_
  · simp only [ContinuousMap.Homotopy.apply_zero]
    show φ (QuotientGroup.mk (g * 1)) < 0
    rw [φ_mk, mul_one]; exact hgneg
  · simp only [ContinuousMap.Homotopy.apply_one]
    rw [hf1, φ_mk]; simp

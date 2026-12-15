import OMAStatements.S_mo_313775
import Mathlib

namespace OMA.S_mo_313775

open WeierstrassCurve

lemma ec_coeffs : EC.a₁ = 0 ∧ EC.a₂ = 0 ∧ EC.a₃ = 0 ∧ EC.a₄ = -2 ∧ EC.a₆ = 0 := by
  simp [EC, E, WeierstrassCurve.baseChange]

lemma tors_char {x y : ℂ} (h : affineTwoTorsion x y) : y = 0 ∧ x * (x ^ 2 - 2) = 0 := by
  classical
  obtain ⟨⟨a1, a2, a3, a4, a6⟩⟩ := (⟨ec_coeffs⟩ : Nonempty _)
  unfold affineTwoTorsion at h
  obtain ⟨hns, h2⟩ := h
  rw [two_nsmul] at h2
  have hneg := eq_neg_of_add_eq_zero_left h2
  rw [Affine.Point.neg_some] at hneg
  simp only [Affine.Point.some.injEq, Affine.negY, a1, a3] at hneg
  have hy : y = 0 := by linear_combination hneg.2 / 2
  refine ⟨hy, ?_⟩
  have he := hns.1
  rw [Affine.equation_iff'] at he
  rw [a1, a2, a3, a4, a6, hy] at he
  linear_combination -he

lemma sqrt2_tors : affineTwoTorsion (Real.sqrt 2 : ℂ) 0 := by
  classical
  obtain ⟨⟨a1, a2, a3, a4, a6⟩⟩ := (⟨ec_coeffs⟩ : Nonempty _)
  have hs : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  have hns : EC.Nonsingular (Real.sqrt 2 : ℂ) 0 := by
    rw [Affine.nonsingular_iff', Affine.equation_iff', a1, a2, a3, a4, a6]
    refine ⟨by linear_combination (-(Real.sqrt 2 : ℂ)) * hs, Or.inl ?_⟩
    rw [hs]; norm_num
  unfold affineTwoTorsion
  refine ⟨hns, ?_⟩
  have : -(Affine.Point.some _ _ hns : EC.Point) = Affine.Point.some _ _ hns := by
    rw [Affine.Point.neg_some]
    simp [Affine.negY, a1, a3]
  rw [two_nsmul]
  nth_rw 1 [← this]
  exact neg_add_cancel _

def isRat (r : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = r

noncomputable def S : IntermediateField ℚ ℂ :=
  Subfield.toIntermediateField
    { carrier := {z | isRat z.re ∧ isRat z.im}
      mul_mem' := by
        rintro a b ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
        refine ⟨⟨p * r - q * s, ?_⟩, ⟨p * s + q * r, ?_⟩⟩ <;>
          simp [Complex.mul_re, Complex.mul_im, ← hp, ← hq, ← hr, ← hs]
      one_mem' := ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
      add_mem' := by
        rintro a b ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
        exact ⟨⟨p + r, by simp [hp, hr]⟩, ⟨q + s, by simp [hq, hs]⟩⟩
      zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
      neg_mem' := by
        rintro a ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
        exact ⟨⟨-p, by simp [hp]⟩, ⟨-q, by simp [hq]⟩⟩
      inv_mem' := by
        rintro a ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
        refine ⟨⟨p / (p * p + q * q), ?_⟩, ⟨-q / (p * p + q * q), ?_⟩⟩ <;>
          simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, ← hp, ← hq, neg_div] }
    (fun q => ⟨⟨q, by simp⟩, ⟨0, by simp⟩⟩)

lemma K_le_S : K ≤ S := by
  unfold K
  rw [IntermediateField.adjoin_le_iff]
  rintro z rfl
  exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

lemma weber_le : weberField ≤ K := by
  unfold weberField
  refine sup_le le_rfl ?_
  rw [IntermediateField.adjoin_le_iff]
  rintro z ⟨x, y, h, rfl⟩
  have hc := (tors_char h).2
  rcases mul_eq_zero.mp hc with h0 | h0
  · rw [h0]; simp
  · have : x ^ 2 = algebraMap ℚ ℂ 2 := by simp; linear_combination h0
    rw [this]; exact K.algebraMap_mem 2

end OMA.S_mo_313775

open OMA.S_mo_313775 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313775.main) := by
  intro h
  have hm : (Real.sqrt 2 : ℂ) ∈ torsionField :=
    le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ ⟨_, 0, sqrt2_tors, Or.inl rfl⟩)
  rw [h] at hm
  obtain ⟨⟨q, hq⟩, -⟩ := K_le_S (weber_le hm)
  exact irrational_sqrt_two ⟨q, by simpa using hq⟩

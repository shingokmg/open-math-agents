import OMAStatements.S_mo_240194
import Mathlib

namespace OMA.S_mo_240194.Proof

open Set
open scoped ContDiff

/-- A smooth step from `0` (left of `1/4`) to `1` (right of `3/4`). -/
noncomputable def s (x : ℝ) : ℝ := Real.smoothTransition ((x - 1 / 4) * 2)

/-- The gauge `exp(iπ s)`, equal to `1` near `0` and to `-1` near `1`. -/
noncomputable def g (x : ℝ) : ℂ := Complex.exp (((Real.pi * s x : ℝ) : ℂ) * Complex.I)

lemma g_contDiff : ContDiff ℝ ∞ g := by
  have hs : ContDiff ℝ ∞ s := by
    unfold s
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
  unfold g
  have h1 : ContDiff ℝ ∞ (fun x => ((Real.pi * s x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hs)
  exact Complex.contDiff_exp.comp (h1.mul contDiff_const)

lemma g_norm (x : ℝ) : ‖g x‖ = 1 := by
  unfold g; exact Complex.norm_exp_ofReal_mul_I _

lemma s_left {x : ℝ} (hx : x ≤ 1 / 4) : s x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

lemma s_right {x : ℝ} (hx : 3 / 4 ≤ x) : s x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma g0 : g 0 = 1 := by
  simp [g, s_left (show (0 : ℝ) ≤ 1 / 4 by norm_num)]

lemma g1 : g 1 = -1 := by
  simp [g, s_right (show (3 / 4 : ℝ) ≤ 1 by norm_num), Complex.exp_pi_mul_I]

lemma cauchy_iff (v : ℂ × ℂ) : v ∈ cauchyData ↔ v.2 = v.1 := by
  constructor
  · rintro ⟨f, hf, hD, rfl⟩
    have hd : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x :=
      fun x _ => (hf.differentiable (by simp)).differentiableAt
    have hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv f x‖ ≤ 0 := by
      intro x hx
      have := hD x hx
      simp only [intervalDirac, mul_eq_zero, Complex.I_ne_zero, false_or] at this
      simp [this]
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hd hb
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  · intro h
    refine ⟨fun _ => v.1, contDiff_const, fun x _ => by simp [intervalDirac], ?_⟩
    ext <;> simp [h]

end OMA.S_mo_240194.Proof

open OMA.S_mo_240194 OMA.S_mo_240194.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_240194.main := by
  refine ⟨g, -1, 1, 1, g_contDiff, g_norm, ⟨1 / 4, by norm_num, by norm_num, ?_, ?_⟩,
    by simp, by simp, by simp, ?_, ?_, ?_⟩
  · intro x hx
    simp [g, s_left hx.2, s_left (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  · intro x hx
    have hx' : 3 / 4 ≤ x := by linarith [hx.1]
    simp [g, s_right hx', s_right (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
  · intro v
    rw [cauchy_iff]
    simp only [graphProjection, star_one, one_mul, Prod.ext_iff]
    constructor
    · rintro ⟨h1, -⟩
      linear_combination 2 * h1
    · intro h
      rw [h]; constructor <;> ring
  · intro v
    simp only [graphProjection, boundaryAction, g0, g1, star_one, star_neg, one_mul, Prod.ext_iff]
    constructor <;> first | trivial | ring1
  · simp only [tripleIndex, star_one, star_neg, mul_one, mul_neg]
    rw [Complex.arg_neg_one, Complex.arg_one]
    have := Real.pi_pos
    field_simp
    norm_num

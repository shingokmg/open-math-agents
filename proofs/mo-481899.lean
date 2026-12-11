import OMAStatements.S_mo_481899

-- Proof of mo-481899
-- Credit: @shingokmg
-- Method: with t = 3/(2C+3) and a = 1 - t, φ(x) = max(x - a, 0) has ∫_[0,1] φ² = t³/3; w = (3/t²)·φ
-- gives ∫ φ w = t = φ(1) and ∫ w² = 3/t = 2C + 3 > C.

namespace OMA.P_mo_481899

open MeasureTheory Set OMA.S_mo_481899

lemma int_sq (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ x in Icc (0 : ℝ) 1, (max (x - a) 0) ^ 2 = (1 - a) ^ 3 / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hc : Continuous (fun x : ℝ => (max (x - a) 0) ^ 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ x in (0 : ℝ)..a, (max (x - a) 0) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le ha0.le] at hx
      simp [max_eq_right (by linarith [hx.2] : x - a ≤ 0)]
  have h2 : ∫ x in a..1, (max (x - a) 0) ^ 2 = ∫ x in a..1, (x - a) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ha1.le] at hx
    simp [max_eq_left (by linarith [hx.1] : 0 ≤ x - a)]
  rw [h1, h2, zero_add, intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow]
  ring

end OMA.P_mo_481899

open MeasureTheory Set OMA.S_mo_481899 OMA.P_mo_481899 in
theorem OMA.solution : type_of% @OMA.S_mo_481899.main := by
  intro C hC
  set t : ℝ := 3 / (2 * C + 3) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
  set a : ℝ := 1 - t
  have ha0 : 0 < a := by simp only [a]; linarith
  have ha1 : a < 1 := by simp only [a]; linarith
  set φ : ℝ → ℝ := fun x => max (x - a) 0 with hφ
  set c : ℝ := 3 / t ^ 2
  have hI := int_sq a ha0 ha1
  have h1a : 1 - a = t := by simp only [a]; ring
  rw [h1a] at hI
  refine ⟨a, φ, c • φ, ha0, ha1, fun x => rfl, by fun_prop, fun x => le_max_right _ _, ?_, ?_, ?_, ?_, ?_⟩
  · refine MemLp.of_bound (by fun_prop : Continuous φ).aestronglyMeasurable 1 ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    simp only [φ, Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hx.2]) zero_le_one
  · show 0 < ∫ x in Icc (0 : ℝ) 1, (max (x - a) 0) ^ 2
    rw [hI]; positivity
  · exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton φ))
  · have : (fun x => φ x * (c • φ) x) = fun x => c * (max (x - a) 0) ^ 2 := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul, φ]; ring
    rw [this, integral_const_mul, hI]
    simp only [φ, c, show (1 : ℝ) - a = t by simp only [a]; ring, max_eq_left ht0.le]
    field_simp
  · have : (fun x => ((c • φ) x) ^ 2) = fun x => c ^ 2 * (max (x - a) 0) ^ 2 := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul, φ]; ring
    rw [this, integral_const_mul, hI]
    have : c ^ 2 * (t ^ 3 / 3) = 2 * C + 3 := by
      simp only [c]; rw [ht]; field_simp
    rw [this]; linarith


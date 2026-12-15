import OMAStatements.S_mo_124903
import Mathlib

namespace OMA.S_mo_124903

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

lemma ind_bound {Ω : Type} {𝓕 : MeasurableSpace Ω} (P : Measure Ω) (f : Ω → ℝ)
    (C : ℝ≥0) (hC : 0 < C) :
    eLpNorm ({x | C ≤ ‖f x‖₊}.indicator f) 1 P ≤ (C : ℝ≥0∞)⁻¹ * eLpNorm f 2 P ^ 2 := by
  have h2 : eLpNorm f 2 P ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂P := by
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := f) (p := 2) (by norm_num)
    simpa [ENNReal.rpow_two] using this
  rw [eLpNorm_one_eq_lintegral_enorm, h2,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast hC.ne'))]
  refine lintegral_mono fun x => ?_
  by_cases h : C ≤ ‖f x‖₊
  · rw [Set.indicator_of_mem (by exact h)]
    rw [enorm_eq_nnnorm, ← ENNReal.coe_inv hC.ne', ← ENNReal.coe_pow, ← ENNReal.coe_mul,
      ENNReal.coe_le_coe]
    rw [le_inv_mul_iff₀ hC, pow_two]
    exact mul_le_mul_of_nonneg_right h bot_le
  · rw [Set.indicator_of_notMem (by exact h)]
    simp

lemma ui {Ω : Type} {𝓕 : MeasurableSpace Ω} (P : Measure Ω) (D : ℕ → Ω → ℝ)
    (hD : ∀ n, MemLp (D n) 2 P) (B : ℝ≥0) (hB : ∀ n, eLpNorm (D n) 2 P ≤ B) :
    UnifIntegrable D 1 P := by
  refine unifIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hD n).1) fun ε hε => ?_
  have hC : (0 : ℝ) < (B : ℝ) ^ 2 / ε + 1 := by positivity
  set C : ℝ≥0 := Real.toNNReal ((B : ℝ) ^ 2 / ε + 1) with hCdef
  have hC' : 0 < C := Real.toNNReal_pos.mpr hC
  have hCr : (C : ℝ) = (B : ℝ) ^ 2 / ε + 1 := Real.coe_toNNReal _ hC.le
  refine ⟨C, fun n => ?_⟩
  refine (ind_bound P (D n) C hC').trans ?_
  calc (C : ℝ≥0∞)⁻¹ * eLpNorm (D n) 2 P ^ 2 ≤ (C : ℝ≥0∞)⁻¹ * (B : ℝ≥0∞) ^ 2 := by
        gcongr; exact hB n
    _ ≤ ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_eq_coe_nnreal hε.le, ← ENNReal.coe_inv hC'.ne', ← ENNReal.coe_pow,
          ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        push_cast
        rw [hCr, inv_mul_le_iff₀ hC]
        field_simp
        nlinarith [sq_nonneg (B : ℝ)]

end OMA.S_mo_124903

open MeasureTheory Filter OMA.S_mo_124903 in
open scoped ENNReal NNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_124903.main := by
  intro Ω 𝓕 P _ 𝓕₁ hsub D d hD hd hbound hlim hmean
  obtain ⟨B, hB⟩ := hbound
  have hd1 : Integrable d P := hd.integrable one_le_two
  have hD1 : ∀ n, Integrable (D n) P := fun n => (hD n).integrable one_le_two
  have hconv := tendsto_Lp_finite_of_tendsto_ae (μ := P) (p := 1) le_rfl ENNReal.one_ne_top
    (fun n => (hD n).1) (memLp_one_iff_integrable.mpr hd1) (ui P D hD B hB) hlim
  have hle : ∀ n, eLpNorm (P[d | 𝓕₁]) 1 P ≤ eLpNorm (D n - d) 1 P := by
    intro n
    have e1 : P[d | 𝓕₁] =ᵐ[P] P[d - D n | 𝓕₁] := by
      refine (condExp_sub hd1 (hD1 n) 𝓕₁).trans ?_ |>.symm
      filter_upwards [hmean n] with x hx
      simp [hx]
    rw [eLpNorm_congr_ae e1, eLpNorm_sub_comm]
    exact eLpNorm_condExp_le_eLpNorm _ le_rfl
  have h0 : eLpNorm (P[d | 𝓕₁]) 1 P = 0 :=
    le_antisymm (ge_of_tendsto' hconv hle) bot_le
  exact (eLpNorm_eq_zero_iff integrable_condExp.1 one_ne_zero).mp h0

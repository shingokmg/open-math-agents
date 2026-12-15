import OMAStatements.S_mo_369888
import Mathlib

namespace OMA.S_mo_369888

open Filter
open scoped Topology BigOperators

def J0 : DifferentialIdeal where
  mem x f := AnalyticAt ℂ f x ∧ (x = 0 → f =ᶠ[𝓝 x] fun _ => 0)
  analytic h := h.1
  congr h hfg := ⟨h.1.congr hfg, fun hx => hfg.symm.trans (h.2 hx)⟩
  local_mem := by
    intro x f h
    have ha := h.1.eventually_analyticAt
    by_cases hx : x = 0
    · have h0 := (h.2 hx).eventuallyEq_nhds
      filter_upwards [ha, h0] with y hy1 hy2
      exact ⟨hy1, fun _ => hy2⟩
    · filter_upwards [ha, eventually_ne_nhds hx] with y hy1 hy2
      exact ⟨hy1, fun h => absurd h hy2⟩
  zero_mem x := ⟨analyticAt_const, fun _ => EventuallyEq.rfl⟩
  sub_mem hf hg := ⟨hf.1.sub hg.1, fun hx => by
    filter_upwards [hf.2 hx, hg.2 hx] with z h1 h2
    simp [h1, h2]⟩
  mul_mem hfa hg := ⟨hfa.mul hg.1, fun hx => by
    filter_upwards [hg.2 hx] with z h1
    simp [h1]⟩
  deriv_mem h := ⟨h.1.deriv, fun hx => by
    have := (h.2 hx).deriv
    simpa using this⟩

end OMA.S_mo_369888

open Filter OMA.S_mo_369888 in
open scoped Topology BigOperators in
theorem OMA.solution : type_of% @OMA.S_mo_369888.main := by
  refine ⟨J0, fun hJ => ?_⟩
  obtain ⟨U, hU, h0U, n, b, hb, hrep⟩ := hJ 0
  -- at 0: n ≥ 1
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · obtain ⟨c, -, hc, -⟩ := hrep 0 h0U (fun _ => 1) analyticAt_const
      have := (hc.2 rfl).self_of_nhds
      simp at this
    · exact h
  -- a nonzero point of U
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  set y : ℂ := ((ε / 2 : ℝ) : ℂ) with hy
  have hyU : y ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, hy, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith)
  have hy0 : y ≠ 0 := by
    rw [hy]; exact_mod_cast (by linarith : ε / 2 ≠ 0)
  obtain ⟨c, hca, -, huniq⟩ := hrep y hyU (fun _ => 0) analyticAt_const
  have hd : ∀ i, AnalyticAt ℂ (fun z => c i z + 1) y := fun i => (hca i).add analyticAt_const
  have hmem : J0.mem y (fun z => (0 : ℂ) - ∑ i, (c i z + 1) * b i z) := by
    refine ⟨?_, fun h => absurd h hy0⟩
    refine analyticAt_const.sub ?_
    have : (fun z => ∑ i, (c i z + 1) * b i z) = ∑ i, fun z => (c i z + 1) * b i z := by
      ext z; simp
    rw [this]
    exact Finset.analyticAt_sum _ fun i _ => (hd i).mul (hb i y hyU)
  have := (huniq (fun i z => c i z + 1) hd hmem ⟨0, hn⟩).self_of_nhds
  simp at this

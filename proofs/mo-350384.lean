import OMAStatements.S_mo_350384
import Mathlib

namespace OMA.S_mo_350384.Proof

open Filter Topology MeasureTheory

lemma real_zero (b : ℕ → ℝ) (E : ℝ)
    (hrec : ∀ n, b (n + 1) + (if n = 0 then 0 else b (n - 1)) = E * b n)
    (hlim : Tendsto b atTop (𝓝 0)) : ∀ n, b n = 0 := by
  have hQ : ∀ n, b (n + 1) ^ 2 - E * b (n + 1) * b n + b n ^ 2 = b 0 ^ 2 := by
    intro n
    induction n with
    | zero =>
      have h := hrec 0
      simp only [if_true, add_zero] at h
      rw [h]; ring
    | succ n ih =>
      have h := hrec (n + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
        Nat.add_sub_cancel] at h
      have h2 : b (n + 1 + 1) = E * b (n + 1) - b n := by linarith
      rw [← ih, h2]; ring
  have hlim1 : Tendsto (fun n => b (n + 1)) atTop (𝓝 0) := hlim.comp (tendsto_add_atTop_nat 1)
  have hT : Tendsto (fun n => b (n + 1) ^ 2 - E * b (n + 1) * b n + b n ^ 2) atTop
      (𝓝 (0 ^ 2 - E * 0 * 0 + 0 ^ 2)) :=
    ((hlim1.pow 2).sub ((hlim1.const_mul E).mul hlim)).add (hlim.pow 2)
  have hconst : Tendsto (fun n => b (n + 1) ^ 2 - E * b (n + 1) * b n + b n ^ 2) atTop
      (𝓝 (b 0 ^ 2)) := by
    simp_rw [hQ]; exact tendsto_const_nhds
  have h0 : b 0 ^ 2 = 0 := by
    have := tendsto_nhds_unique hconst hT
    simpa using this
  have hb0 : b 0 = 0 := by simpa using h0
  have key : ∀ n, b n = 0 ∧ b (n + 1) = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨hb0, ?_⟩
      have h := hrec 0
      simp only [if_true, add_zero] at h
      rw [h, hb0, mul_zero]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec (n + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
        Nat.add_sub_cancel] at h
      rw [ih.1, ih.2] at h
      linarith
  exact fun n => (key n).1

lemma lp_tendsto (u : lp (fun _ : ℕ => ℂ) 2) : Tendsto (fun n => u n) atTop (𝓝 0) := by
  have hs : Summable (fun i => ‖u i‖ ^ (2 : ENNReal).toReal) :=
    (lp.memℓp u).summable (by norm_num)
  have ht := hs.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  simp only [Real.dist_eq, sub_zero] at h1 ⊢
  rw [abs_of_nonneg (by positivity)] at h1
  rw [abs_of_nonneg (norm_nonneg _)]
  have h2 : ‖u n‖ ^ 2 < ε ^ 2 := by
    have : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast] at h1
    exact h1
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h2

lemma eig_zero (u : lp (fun _ : ℕ => ℂ) 2) (E : ℝ)
    (hE : ∀ n : ℕ, u (n + 1) + (if n = 0 then 0 else u (n - 1)) + ((0 : ℝ) : ℂ) * u n =
      (E : ℂ) * u n) : u = 0 := by
  have hl := lp_tendsto u
  have hre : ∀ n, (u n).re = 0 := by
    refine real_zero (fun n => (u n).re) E (fun n => ?_) ?_
    · have := congrArg Complex.re (hE n)
      split_ifs at this ⊢ <;> simpa [Complex.add_re, Complex.mul_re] using this
    · have := (Complex.continuous_re.tendsto 0).comp hl
      rw [Complex.zero_re] at this
      exact this
  have him : ∀ n, (u n).im = 0 := by
    refine real_zero (fun n => (u n).im) E (fun n => ?_) ?_
    · have := congrArg Complex.im (hE n)
      split_ifs at this ⊢ <;> simpa [Complex.add_im, Complex.mul_im] using this
    · have := (Complex.continuous_im.tendsto 0).comp hl
      rw [Complex.zero_im] at this
      exact this
  ext n
  simp only [lp.coeFn_zero, Pi.zero_apply]
  exact Complex.ext (hre n) (him n)

end OMA.S_mo_350384.Proof

open OMA.S_mo_350384 OMA.S_mo_350384.Proof MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350384.main) := by
  intro h
  have hae := h (1 / 2) (by norm_num) (by norm_num) (by norm_num) (fun _ => 0)
  obtain ⟨ω, hω⟩ := hae.exists
  have hω' : Dense (eigenspanHalf (fun _ => (0 : ℝ)) : Set (lp (fun _ : ℕ => ℂ) 2)) := hω
  have hbot : eigenspanHalf (fun _ => (0 : ℝ)) = ⊥ := by
    rw [eigenspanHalf, Submodule.span_eq_bot]
    rintro u ⟨E, hE⟩
    exact eig_zero u E hE
  rw [hbot, Submodule.bot_coe] at hω'
  have hmem : lp.single 2 (0 : ℕ) (1 : ℂ) ∈ closure ({0} : Set (lp (fun _ : ℕ => ℂ) 2)) :=
    hω'.closure_eq ▸ Set.mem_univ _
  rw [closure_singleton, Set.mem_singleton_iff] at hmem
  have := congrArg (fun f : lp (fun _ : ℕ => ℂ) 2 => f 0) hmem
  simp at this

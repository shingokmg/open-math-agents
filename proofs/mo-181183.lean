import OMAStatements.S_mo_181183
import Mathlib

namespace OMA.S_mo_181183.Proof

open OMA.S_mo_181183

noncomputable section

abbrev hline : Submodule ℂ (ℂ × ℂ) := ℂ ∙ ((1 : ℂ), Complex.I)

lemma fr_top : Module.finrank ℂ (⊤ : Submodule ℂ (ℂ × ℂ)) = 2 := by
  rw [finrank_top]; simp [Module.finrank_prod]

lemma fr_line : Module.finrank ℂ hline = 1 :=
  finrank_span_singleton (by simp)

lemma hodge_le {p q k : ℤ} (h : k ≤ p) : hodgeFil p q k = ⊤ := by
  simp [hodgeFil, h]

lemma hodge_mid {p q k : ℤ} (h1 : p < k) (h2 : k ≤ q) : hodgeFil p q k = hline := by
  simp [hodgeFil, not_le.2 h1, h2]

lemma hodge_gt {p q k : ℤ} (h1 : p < k) (h2 : q < k) : hodgeFil p q k = ⊥ := by
  simp [hodgeFil, not_le.2 h1, not_le.2 h2]

lemma gamma_top : ((⊤ : Submodule ℂ (ℂ × ℂ)).restrictScalars ℝ).comap bettiInclusion = ⊤ := by
  ext v; simp

lemma gamma_line : (hline.restrictScalars ℝ).comap bettiInclusion = ⊥ := by
  ext ⟨a, b⟩
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.mem_bot]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    have h1 : c = (a : ℂ) := by
      have := congrArg Prod.fst hc
      simpa [bettiInclusion] using this
    have h2 : c * Complex.I = (b : ℂ) := by
      have := congrArg Prod.snd hc
      simpa [bettiInclusion] using this
    rw [h1] at h2
    have ha : a = 0 := by
      have := congrArg Complex.im h2
      simpa using this
    have hb : b = 0 := by
      have := congrArg Complex.re h2
      simp [ha] at this; exact this.symm
    simp [ha, hb]
  · intro h
    rw [h]; simp

lemma gamma_bot : ((⊥ : Submodule ℂ (ℂ × ℂ)).restrictScalars ℝ).comap bettiInclusion = ⊥ := by
  ext ⟨a, b⟩
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.mem_bot]
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [bettiInclusion] at h1 h2
    simp [h1, h2]
  · intro h; rw [h]; simp

lemma fr_frob (b : Bool) : Module.finrank ℝ (frobeniusLine b) = 1 := by
  unfold frobeniusLine
  apply finrank_span_singleton
  cases b <;> simp

variable {p q : ℤ}

lemma hg_p (hpq : p + 1 ≤ q) : hodgeGrade p q p = 1 := by
  unfold hodgeGrade
  rw [hodge_le le_rfl, hodge_mid (by omega) hpq, fr_top, fr_line]; norm_num

lemma hg_q (hpq : p < q) : hodgeGrade p q q = 1 := by
  unfold hodgeGrade
  rw [hodge_mid hpq le_rfl, hodge_gt (by omega) (by omega), fr_line, finrank_bot]; norm_num

lemma gf_p : gammaFil p q p = ⊤ := by
  unfold gammaFil; rw [hodge_le le_rfl, gamma_top]

lemma gf_p1 (hpq : p + 1 ≤ q) : gammaFil p q (p + 1) = ⊥ := by
  unfold gammaFil; rw [hodge_mid (by omega) hpq, gamma_line]

lemma gf_q (hpq : p < q) : gammaFil p q q = ⊥ := by
  unfold gammaFil; rw [hodge_mid hpq le_rfl, gamma_line]

lemma gf_q1 (hpq : p < q) : gammaFil p q (q + 1) = ⊥ := by
  unfold gammaFil; rw [hodge_gt (by omega) (by omega), gamma_bot]

lemma gg_p (hpq : p + 1 ≤ q) : gammaGrade p q p = 2 := by
  unfold gammaGrade
  rw [gf_p, gf_p1 hpq, finrank_top, finrank_bot]; simp [Module.finrank_prod]

lemma gg_q (hpq : p < q) : gammaGrade p q q = 0 := by
  unfold gammaGrade
  rw [gf_q hpq, gf_q1 hpq]; simp

lemma sg_p (hpq : p + 1 ≤ q) (b : Bool) : signedGammaGrade p q p b = 1 := by
  unfold signedGammaGrade
  rw [gf_p, gf_p1 hpq, top_inf_eq, bot_inf_eq, finrank_bot, fr_frob]; norm_num

lemma sg_q (hpq : p < q) (b : Bool) : signedGammaGrade p q q b = 0 := by
  unfold signedGammaGrade
  rw [gf_q hpq, gf_q1 hpq]; simp

lemma I_pow_neg_two_mul (p : ℤ) : Complex.I ^ (-2 * p) = (-1 : ℂ) ^ p := by
  rw [show -2 * p = 2 * (-p) by ring, zpow_mul]
  rw [show (Complex.I ^ (2 : ℤ)) = -1 by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, Complex.I_sq]]
  rcases Int.even_or_odd p with h | h
  · rw [h.neg_one_zpow, h.neg.neg_one_zpow]
  · rw [h.neg_one_zpow, h.neg.neg_one_zpow]

end

end OMA.S_mo_181183.Proof

open OMA.S_mo_181183 OMA.S_mo_181183.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_181183.main := by
  intro p q hp hq hpq
  have hlt : p + 1 ≤ q := by omega
  have hlt' : p < q := by omega
  have hne : p ≠ q := by omega
  have hR : deligneReal p q = (-1 : ℂ) ^ p := by
    unfold deligneReal
    rw [show q - p + 1 = -2 * p by omega, I_pow_neg_two_mul]
  have hodd : Odd (q - p) := ⟨-p - 1, by omega⟩
  refine ⟨hR, ?_, ?_, ?_⟩
  · unfold deligneComplex deligneComplexLine
    rw [max_eq_right hlt'.le, min_eq_left hlt'.le, max_eq_left hlt'.le, min_eq_right hlt'.le,
      ← zpow_add₀ Complex.I_ne_zero, show q - p + (q - p) = 2 * (q - p) by ring, zpow_mul,
      show (Complex.I ^ (2 : ℤ)) = -1 by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, Complex.I_sq],
      hodd.neg_one_zpow]
  · unfold fontainePerrinRiouReal filtrationTerm
    rw [Finset.sum_pair hne, hg_p hlt, hg_q hlt', gg_p hlt, gg_q hlt', sg_p hlt, sg_p hlt,
      sg_q hlt', sg_q hlt']
    rw [show p * (1 - 2) + p % 2 * 1 + (1 - p % 2) * 1 + (q * (1 - 0) + q % 2 * 0 + (1 - q % 2) * 0)
        = -2 * p by omega, I_pow_neg_two_mul]
  · unfold fontainePerrinRiouComplex filtrationTerm
    rw [Finset.sum_pair hne, hg_p hlt, hg_q hlt', gg_p hlt, gg_q hlt',
      show p * (1 - 2) + q * (1 - 0) = q - p by ring, hodd.neg_one_zpow]

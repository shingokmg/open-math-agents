import OMAStatements.S_oeis_a230059

-- Proof of oeis-a230059
-- Credit: @shingokmg
-- Method: `a` is the coefficient sequence of F·D⁻¹ with D(0) = 1, so mk a · D = F (part 2). Reading
-- coefficients of mk a · D gives a 7-term recurrence; the closed form B n = ((n-1)^2-1)/12 satisfies the
-- same recurrence (write n = 6q + c and check each residue), so a = B by strong induction (part 1); the
-- three-term recurrence (part 3) is then a residue-by-residue identity for B.

namespace OMA.P_oeis_a230059

open PowerSeries OMA.S_oeis_a230059

noncomputable def Fs : PowerSeries ℚ := PowerSeries.X ^ 5 * (1 + PowerSeries.X - PowerSeries.X ^ 2)
noncomputable def Ds : PowerSeries ℚ := (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)

lemma hD : constantCoeff Ds ≠ 0 := by simp [Ds]

lemma mk_a : mk a = Fs * Ds⁻¹ := by ext n; simp [a, Fs, Ds, coeff_mk]

lemma part2 : mk a * Ds = Fs := by
  rw [mk_a, mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]

lemma rec_a (n : ℕ) : a n - (if 1 ≤ n then a (n - 1) else 0) - (if 2 ≤ n then a (n - 2) else 0)
    + (if 4 ≤ n then a (n - 4) else 0) + (if 5 ≤ n then a (n - 5) else 0)
    - (if 6 ≤ n then a (n - 6) else 0) =
    (if n = 5 then 1 else 0) + (if n = 6 then 1 else 0) - (if n = 7 then 1 else 0) := by
  have h := congrArg (coeff n) part2
  have eD : Ds = 1 - X ^ 1 - X ^ 2 + X ^ 4 + X ^ 5 - X ^ 6 := by simp only [Ds]; ring
  have eF : Fs = X ^ 5 + X ^ 6 - X ^ 7 := by simp only [Fs]; ring
  rw [eD, eF] at h
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk,
    coeff_X_pow] at h
  exact h

def B (n : ℕ) : ℕ := ((n - 1) ^ 2 - 1) / 12

lemma B_eq (q t : ℕ) (ht : 1 ≤ t) : B (6 * q + t + 1) = 3 * q ^ 2 + q * t + (t ^ 2 - 1) / 12 := by
  unfold B
  have h1 : (6 * q + t + 1 - 1) = 6 * q + t := by omega
  have h2 : (6 * q + t) ^ 2 = t ^ 2 + 12 * (3 * q ^ 2 + q * t) := by ring
  have h3 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ ht
  rw [h1, h2, show t ^ 2 + 12 * (3 * q ^ 2 + q * t) - 1 = (t ^ 2 - 1) + 12 * (3 * q ^ 2 + q * t) by omega,
    Nat.add_mul_div_left _ _ (by norm_num)]
  ring

lemma Bk (q c k : ℕ) (h : k + 2 ≤ c) :
    B (6 * q + c - k) = 3 * q ^ 2 + q * (c - k - 1) + ((c - k - 1) ^ 2 - 1) / 12 := by
  rw [show 6 * q + c - k = 6 * q + (c - k - 1) + 1 by omega]; exact B_eq _ _ (by omega)

lemma B_rec (n : ℕ) (hn : 8 ≤ n) : B n + B (n - 4) + B (n - 5) = B (n - 1) + B (n - 2) + B (n - 6) := by
  obtain ⟨q, c, rfl, hc1, hc2⟩ : ∃ q c, n = 6 * q + c ∧ 8 ≤ c ∧ c ≤ 13 :=
    ⟨(n - 8) / 6, (n - 8) % 6 + 8, by omega, by omega, by omega⟩
  have e0 : B (6 * q + c) = B (6 * q + c - 0) := by simp
  rw [e0, Bk q c 0 (by omega), Bk q c 4 (by omega), Bk q c 5 (by omega), Bk q c 1 (by omega),
    Bk q c 2 (by omega), Bk q c 6 (by omega)]
  interval_cases c <;> norm_num <;> ring

def b (n : ℕ) : ℚ := (B n : ℚ)

lemma rec_b (n : ℕ) : b n - (if 1 ≤ n then b (n - 1) else 0) - (if 2 ≤ n then b (n - 2) else 0)
    + (if 4 ≤ n then b (n - 4) else 0) + (if 5 ≤ n then b (n - 5) else 0)
    - (if 6 ≤ n then b (n - 6) else 0) =
    (if n = 5 then 1 else 0) + (if n = 6 then 1 else 0) - (if n = 7 then 1 else 0) := by
  rcases (show n < 8 ∨ 8 ≤ n by omega) with h | h
  · interval_cases n <;> simp [b, B] <;> norm_num
  · have := B_rec n h
    have hq : ((B n : ℕ) : ℚ) + B (n - 4) + B (n - 5) = B (n - 1) + B (n - 2) + B (n - 6) := by
      exact_mod_cast this
    simp only [b, show 1 ≤ n by omega, show 2 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega,
      show 6 ≤ n by omega, if_true, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega,
      if_false]
    linarith

lemma a_eq_b : ∀ n, a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := rec_a n
    have h2 := rec_b n
    have key : ∀ k, 1 ≤ k → (if k ≤ n then a (n - k) else 0) = (if k ≤ n then b (n - k) else 0) := by
      intro k hk; split_ifs with h
      · exact ih _ (by omega)
      · rfl
    rw [key 1 le_rfl, key 2 (by norm_num), key 4 (by norm_num), key 5 (by norm_num),
      key 6 (by norm_num)] at h1
    linarith

lemma part3 (n : ℕ) (hn : 5 ≤ n) : a n = (1 / 2 : ℚ) * (-2 * a (n - 3) - 4 * a (n - 2) - 4 * a (n - 1) +
    (n : ℚ) ^ 2 - 5 * (n : ℚ) + 2) := by
  simp only [a_eq_b, b]
  obtain ⟨q, c, rfl, hc1, hc2⟩ : ∃ q c, n = 6 * q + c ∧ 5 ≤ c ∧ c ≤ 10 :=
    ⟨(n - 5) / 6, (n - 5) % 6 + 5, by omega, by omega, by omega⟩
  have e0 : B (6 * q + c) = B (6 * q + c - 0) := by simp
  rw [e0, Bk q c 0 (by omega), Bk q c 3 (by omega), Bk q c 2 (by omega), Bk q c 1 (by omega)]
  interval_cases c <;> push_cast <;> norm_num <;> ring

end OMA.P_oeis_a230059

open PowerSeries OMA.P_oeis_a230059 in
theorem OMA.solution : type_of% @OMA.S_oeis_a230059.main :=
  ⟨fun n _ => a_eq_b n, part2, part3⟩

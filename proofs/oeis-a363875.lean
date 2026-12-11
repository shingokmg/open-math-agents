import OMAStatements.S_oeis_a363875

-- Proof of oeis-a363875
-- Credit: @shingokmg
-- Method: 2 and 5 are untouchable: a prime has aliquot sum 1, and a composite n has aliquot sum at least
-- n / minFac n ≥ minFac n, so aliquot n ≤ 5 forces n ≤ 25, checked by `decide`. Hence starts 5 = {5}
-- (finite, nonempty: refutes the dichotomy) and starts 2 = ∅ (member 2 without infinitely many starts:
-- refutes the equivalence). The Goldbach hypothesis is not needed.

namespace OMA.P_oeis_a363875

open OMA.S_oeis_a363875

lemma ge_div (n : ℕ) (h1 : 1 < n) : n / n.minFac ≤ aliquot n := by
  unfold aliquot
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hmem : n / n.minFac ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.div_dvd_of_dvd (Nat.minFac_dvd n), Nat.div_lt_self (by omega) hp.one_lt⟩
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem

lemma small (n : ℕ) (h : aliquot n ≤ 5) : n ≤ 25 ∨ n.Prime := by
  by_cases h1 : n ≤ 1
  · left; omega
  by_cases hp : n.Prime
  · right; exact hp
  left
  have hge := ge_div n (by omega)
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  set p := n.minFac
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hp2 : 2 ≤ p := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  obtain ⟨m, hm⟩ := hpd
  have hm' : n / p = m := by rw [hm]; exact Nat.mul_div_cancel_left m (by omega)
  rw [hm'] at hge
  have : p ≤ m := by
    by_contra hc; push Not at hc
    have : p * m < p * p := Nat.mul_lt_mul_of_pos_left hc (by omega)
    nlinarith
  nlinarith

lemma table : ∀ n < 26, aliquot n ≠ 5 ∧ aliquot n ≠ 2 := by decide

lemma no52 (n : ℕ) : aliquot n ≠ 5 ∧ aliquot n ≠ 2 := by
  by_cases hp : n.Prime
  · have : aliquot n = 1 := by unfold aliquot; simpa using Nat.sum_properDivisors_eq_one_iff_prime.mpr hp
    omega
  by_cases h : aliquot n ≤ 5
  · rcases small n h with h' | h'
    · exact table n (by omega)
    · exact absurd h' hp
  · omega

lemma starts_eq (k : ℕ) (hk : k = 5 ∨ k = 2) : starts k = {n | Odd n ∧ n = k} := by
  ext n
  simp only [starts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ho, t, ht⟩
    refine ⟨ho, ?_⟩
    cases t with
    | zero => simpa using ht
    | succ t =>
      rw [Function.iterate_succ_apply'] at ht
      have := no52 (aliquot^[t] n)
      rcases hk with rfl | rfl <;> omega
  · rintro ⟨ho, rfl⟩; exact ⟨ho, 0, rfl⟩

end OMA.P_oeis_a363875

open OMA.S_oeis_a363875 OMA.P_oeis_a363875 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363875.main := by
  intro _
  have h5 : starts 5 = {5} := by
    rw [starts_eq 5 (Or.inl rfl)]; ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨by decide, rfl⟩
  have h2 : starts 2 = ∅ := by
    rw [starts_eq 2 (Or.inr rfl)]; ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ho rfl; exact absurd ho (by decide)
  refine ⟨h5, fun h => ?_, fun h => ?_⟩
  · have := (h 2 (by norm_num)).mp ⟨by norm_num, h2⟩
    rw [h2] at this; exact Set.not_infinite.mpr Set.finite_empty this
  · rcases h 5 (by norm_num) with hm | hi
    · have := hm.2; rw [h5] at this; exact Set.singleton_ne_empty 5 this
    · rw [h5] at hi; exact hi (Set.finite_singleton 5)


import OMAStatements.S_oeis_a389638

-- Proof of oeis-a389638
-- Credit: @shingokmg
-- Method: membership in `pairs n` is exactly "p² + q² with primes p, q and p², q² ≤ n" (p ≤ √n ↔ p² ≤ n);
-- split 2k = (a² + b²) + (c² + d²) both ways.

namespace OMA.P_oeis_a389638

open OMA.S_oeis_a389638

lemma mem_pairs (n x : ℕ) : x ∈ pairs n ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 ≤ n ∧ q ^ 2 ≤ n ∧
    x = p ^ 2 + q ^ 2 := by
  simp only [pairs, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, Nat.le_sqrt']
  constructor
  · rintro ⟨⟨p, q⟩, ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩, rfl⟩
    exact ⟨p, q, hp2, hq2, by nlinarith, by nlinarith, rfl⟩
  · rintro ⟨p, q, hp, hq, hp2, hq2, rfl⟩
    exact ⟨⟨p, q⟩, ⟨⟨by nlinarith, hp⟩, ⟨by nlinarith, hq⟩⟩, rfl⟩

end OMA.P_oeis_a389638

open OMA.S_oeis_a389638 OMA.P_oeis_a389638 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389638.main := by
  intro k
  simp only [member, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, hxk, hy⟩
    obtain ⟨a, b, ha, hb, -, -, rfl⟩ := (mem_pairs _ _).mp hx
    obtain ⟨c, d, hc, hd, -, -, hcd⟩ := (mem_pairs _ _).mp hy
    exact ⟨a, b, c, d, ha, hb, hc, hd, by omega⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, h⟩
    refine ⟨a ^ 2 + b ^ 2, (mem_pairs _ _).mpr ⟨a, b, ha, hb, by omega, by omega, rfl⟩, by omega,
      (mem_pairs _ _).mpr ⟨c, d, hc, hd, by omega, by omega, by omega⟩⟩


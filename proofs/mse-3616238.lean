import OMAStatements.S_mse_3616238

-- Proof of mse-3616238
-- Credit: @shingokmg
-- Method: apply Dickson to the forms n and n + 2; no prime divides both values for every n
-- (n = 1 works for p ≠ 3, n = 2 for p = 3), so n and n + 2 are both prime for some n > N.

namespace OMA.P_mse_3616238

open OMA.S_mse_3616238

lemma adm : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ (![1, 1] : Fin 2 → ℕ) i * n + (![0, 2] : Fin 2 → ℕ) i := by
  intro p hp
  by_cases h3 : p = 3
  · subst h3
    refine ⟨2, fun i => ?_⟩
    fin_cases i <;> norm_num
  · refine ⟨1, fun i => ?_⟩
    fin_cases i
    · simpa using hp.one_lt.ne'
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
      intro hd
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by simpa using hd))

end OMA.P_mse_3616238

open OMA.S_mse_3616238 OMA.P_mse_3616238 in
theorem OMA.solution : type_of% @OMA.S_mse_3616238.main := by
  intro hD N
  obtain ⟨n, hn, h⟩ := hD 2 ![1, 1] ![0, 2] (fun i => by fin_cases i <;> simp) adm N
  exact ⟨n, hn, by simpa using h 0, by simpa using h 1⟩


import OMAReductions.R_oeis_a285796_R1

open ArithmeticFunction

-- Test whether n is 1 or a product of two distinct primes.
private abbrev Eligible (n : ℕ) : Prop :=
  n = 1 ∨ 1 < n ∧ (n / n.minFac).Prime ∧ n.minFac ≠ n / n.minFac

private theorem moebius_eq_one {n : ℕ} (h : Eligible n) : moebius n = 1 := by
  rcases h with rfl | ⟨hn, hq, hne⟩
  · exact moebius_apply_one
  · have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hcop : n.minFac.Coprime (n / n.minFac) :=
      hp.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
    calc
      moebius n = moebius (n.minFac * (n / n.minFac)) :=
        congrArg moebius (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
      _ = 1 := by
        rw [isMultiplicative_moebius.map_mul_of_coprime hcop,
          moebius_apply_prime hp, moebius_apply_prime hq]
        norm_num

private def firstSummands : List ℕ :=
  [1, 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 51, 55, 57]

private def findsPair (n : ℕ) : Bool :=
  firstSummands.any fun a => decide (0 < a ∧ a < n ∧ Eligible a ∧ Eligible (n - a))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedBlock (b : ℕ) (hb : b < 15) :
    ∀ i : Fin 64, 64 * b + (i : ℕ) < 918 → findsPair (83 + (64 * b + (i : ℕ))) = true := by
  interval_cases b <;> decide +kernel

private theorem checkRange (n : ℕ) (hn : 83 ≤ n) (hN : n ≤ 1000) : findsPair n = true := by
  have hidx : 64 * ((n - 83) / 64) + (n - 83) % 64 = n - 83 := by omega
  have h := checkedBlock ((n - 83) / 64) (by omega)
    ⟨(n - 83) % 64, by omega⟩
    (by change 64 * ((n - 83) / 64) + (n - 83) % 64 < 918; omega)
  simpa only [hidx, show 83 + (n - 83) = n by omega] using h

theorem OMA.solution : OMA.R_oeis_a285796_R1.H1 := by
  intro n hn hN
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp (checkRange n hn hN)
  obtain ⟨ha0, han, hma, hmb⟩ := of_decide_eq_true ha
  exact ⟨a, n - a, ha0, by omega, by omega, moebius_eq_one hma, moebius_eq_one hmb⟩

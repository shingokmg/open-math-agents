import OMAReductions.R_oeis_a195378_R1

-- Step oeis-a195378.R1.H2: hypothesis H2 of reduction oeis-a195378.R1
-- Credit: @shingokmg

private theorem mem_digits_of_mod_pow (k m d : ℕ)
    (h : d ∈ Nat.digits 10 (m % 10 ^ k)) : d ∈ Nat.digits 10 m := by
  induction k generalizing m with
  | zero => simp [Nat.mod_one] at h
  | succ k ih =>
    rw [pow_succ'] at h
    have hr : m % (10 * 10 ^ k) ≠ 0 := by
      intro hz
      simp [hz] at h
    have hm : m ≠ 0 := by
      intro hz
      exact hr (by simp [hz])
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hr,
      Nat.mod_mod_of_dvd m (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hm]
    exact (List.mem_cons.mp h).elim (fun hd => List.mem_cons.mpr (Or.inl hd))
      (fun hd => List.mem_cons_of_mem _ (ih _ hd))

-- Bit d records whether the scan has seen decimal digit d.
private def scanDigits : ℕ → ℕ → ℕ → ℕ
  | 0, _, seen => seen
  | k + 1, m, seen =>
    if m = 0 ∨ seen = 1023 then seen
    else scanDigits k (m / 10) (seen ||| 2 ^ (m % 10))

private theorem scanDigits_sound (k m seen d : ℕ)
    (h : (scanDigits k m seen).testBit d = true) :
    seen.testBit d = true ∨ d ∈ Nat.digits 10 m := by
  induction k generalizing m seen with
  | zero => exact Or.inl h
  | succ k ih =>
    by_cases hstop : m = 0 ∨ seen = 1023
    · exact Or.inl (by simpa [scanDigits, hstop] using h)
    rw [scanDigits, if_neg hstop] at h
    have hm : m ≠ 0 := fun hz => hstop (Or.inl hz)
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hm]
    rcases ih _ _ h with hhead | htail
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hhead
      exact hhead.imp_right (fun he => List.mem_cons.mpr (Or.inl he.symm))
    · exact Or.inr (List.mem_cons_of_mem _ htail)

private def checkIndex (n : ℕ) : Bool :=
  scanDigits 112 (Nat.fastFib n % 10 ^ 112) 0 == 1023

private def checkBlock (b : ℕ) : Bool :=
  (List.range' (286 + 100 * b) 100).all fun n => decide (5000 < n) || checkIndex n

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem checkBlocks (b : ℕ) (hb : b < 48) : checkBlock b = true := by
  interval_cases b <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a195378_R1.H2 := by
  intro n hn hmax d hd
  let b := (n - 286) / 100
  have hb : b < 48 := by omega
  have hm : n ∈ List.range' (286 + 100 * b) 100 := by
    rw [List.mem_range'_1]
    dsimp [b]
    omega
  have hcheck := List.all_eq_true.mp (checkBlocks b hb) n hm
  have hindex : checkIndex n = true := by
    simpa [show ¬ 5000 < n by omega] using hcheck
  have hmask : scanDigits 112 (Nat.fastFib n % 10 ^ 112) 0 = 1023 :=
    beq_iff_eq.mp hindex
  have hbit : (scanDigits 112 (Nat.fastFib n % 10 ^ 112) 0).testBit d = true := by
    rw [hmask]
    exact (Nat.testBit_two_pow_sub_one 10 d).trans (decide_eq_true hd)
  have hmem := (scanDigits_sound 112 _ 0 d hbit).resolve_left (by simp)
  simpa only [Nat.fastFib_eq] using mem_digits_of_mod_pow 112 _ d hmem


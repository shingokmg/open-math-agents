import OMAReductions.R_oeis_a284025_R1

open OMA.S_oeis_a284025 Finset

-- Depth d is measured from the rightmost possible live cell, at x = t.
-- At each depth the certificate packs the nonnegative heights into a bit mask.
private def rows : Array (Array ℕ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 7, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 3, 4, 13, 4, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 2, 4, 25, 4, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  #[1, 3, 1, 2, 21, 59, 21, 2, 1, 3, 1, 0, 0, 0, 0, 0],
  #[1, 1, 7, 1, 19, 23, 127, 23, 19, 1, 7, 1, 1, 0, 0, 0],
  #[1, 3, 4, 13, 20, 57, 67, 215, 67, 57, 20, 13, 4, 3, 1, 0],
  #[1, 1, 2, 4, 9, 30, 41, 73, 407, 73, 41, 30, 9, 4, 2, 1],
  #[1, 3, 1, 2, 5, 9, 27, 33, 328, 957, 328, 33, 27, 9, 5, 2],
  #[1, 1, 7, 1, 3, 5, 8, 19, 289, 328, 2029, 328, 289, 19, 8, 5],
  #[1, 3, 4, 13, 4, 3, 5, 10, 278, 937, 1112, 3429, 1112, 937, 278, 10],
  #[1, 1, 2, 4, 25, 4, 2, 7, 270, 284, 697, 1136, 6437, 1136, 697, 284],
  #[1, 3, 1, 2, 21, 59, 21, 2, 258, 900, 265, 659, 5476, 15245, 5476, 659],
  #[1, 1, 7, 1, 19, 23, 127, 23, 274, 258, 1989, 265, 5010, 6116, 32665, 6116],
  #[1, 3, 4, 13, 20, 57, 67, 215, 322, 952, 1106, 3429, 5193, 14610, 17317, 55067],
  #[1, 1, 2, 4, 9, 30, 41, 73, 150, 458, 748, 1138, 2341, 7881, 10579, 18855],
  #[1, 3, 1, 2, 5, 9, 27, 33, 73, 188, 398, 580, 1330, 2341, 7048, 8657],
  #[1, 1, 7, 1, 3, 5, 8, 19, 32, 75, 169, 294, 596, 1434, 2149, 4904],
  #[1, 3, 4, 13, 4, 3, 5, 10, 22, 40, 90, 169, 290, 596, 1422, 2629],
  #[1, 1, 2, 4, 25, 4, 2, 7, 14, 28, 56, 114, 173, 298, 596, 1934],
  #[1, 3, 1, 2, 21, 59, 21, 2, 2, 4, 8, 18, 98, 135, 302, 604],
  -- The cycle starts at generation 22.
  #[1, 1, 7, 1, 19, 23, 127, 23, 18, 2, 4, 10, 86, 96, 130, 292],
  #[1, 3, 4, 13, 20, 57, 67, 215, 66, 56, 18, 4, 78, 212, 36, 130],
  #[1, 1, 2, 4, 9, 30, 41, 73, 406, 74, 44, 18, 84, 110, 400, 44],
  #[1, 3, 1, 2, 5, 9, 27, 33, 329, 956, 334, 36, 82, 212, 314, 914],
  #[1, 1, 7, 1, 3, 5, 8, 19, 288, 331, 2025, 326, 292, 90, 132, 314],
  #[1, 3, 4, 13, 4, 3, 5, 10, 278, 936, 1114, 3433, 1090, 932, 350, 164],
  #[1, 1, 2, 4, 25, 4, 2, 7, 270, 284, 696, 1138, 6445, 1098, 740, 502],
  #[1, 3, 1, 2, 21, 59, 21, 2, 258, 900, 264, 658, 5474, 15271, 5470, 580],
  #[1, 1, 7, 1, 19, 23, 127, 23, 274, 258, 1988, 266, 5014, 6080, 32738, 5972],
  #[1, 3, 4, 13, 20, 57, 67, 215, 322, 952, 1106, 3428, 5198, 14644, 17300, 55138],
  #[1, 1, 2, 4, 9, 30, 41, 73, 150, 458, 748, 1138, 2340, 7886, 10528, 18836],
  #[1, 3, 1, 2, 5, 9, 27, 33, 73, 188, 398, 580, 1330, 2340, 7130, 8490],
  #[1, 1, 7, 1, 3, 5, 8, 19, 32, 75, 169, 294, 596, 1434, 2084, 4978],
  #[1, 3, 4, 13, 4, 3, 5, 10, 22, 40, 90, 169, 290, 596, 1422, 2724],
  #[1, 1, 2, 4, 25, 4, 2, 7, 14, 28, 56, 114, 173, 298, 596, 1838],
  #[1, 3, 1, 2, 21, 59, 21, 2, 2, 4, 8, 18, 98, 135, 302, 764],
]

private def phase (t : ℕ) : ℕ :=
  if t < 22 then t else 22 + (t - 22) % 16

private def nextPhase (p : ℕ) : ℕ :=
  if p = 37 then 22 else p + 1

private theorem phase_lt (t : ℕ) : phase t < 38 := by
  unfold phase
  split <;> omega

private theorem phase_succ (t : ℕ) : phase (t + 1) = nextPhase (phase t) := by
  simp only [phase, nextPhase]
  split_ifs <;> omega

private theorem phase_eight (t : ℕ) (ht : 22 ≤ t) :
    phase (t + 8) = 22 + (phase t - 22 + 8) % 16 := by
  have ht8 : 22 ≤ t + 8 := by omega
  simp only [phase, if_neg (Nat.not_lt.mpr ht), if_neg (Nat.not_lt.mpr ht8),
    Nat.add_sub_cancel_left]
  rw [show t + 8 - 22 = (t - 22) + 8 by omega,
    Nat.add_mod (t - 22) 8 16]

private def grid (p : ℕ) (d y : ℤ) : Bool :=
  if -d ≤ y ∧ y ≤ d ∧ d ≤ 15 then
    ((rows[p]?.getD #[])[d.toNat]?.getD 0).testBit y.natAbs
  else false

-- The centre and vertical neighbours have depth d - 1 in the previous generation.
private def step (f : ℤ → ℤ → Bool) (d y : ℤ) : Bool :=
  (782 : ℕ).testBit ((f (d - 1) y).toNat + 2 * ((f (d - 2) y).toNat +
    (f d y).toNat + (f (d - 1) (y + 1)).toNat + (f (d - 1) (y - 1)).toNat))

private theorem fromFinite {P : ℤ → ℤ → Prop}
    (hp : ∀ i : Fin 16, ∀ j : Fin 31, P (i : ℕ) ((j : ℕ) - (15 : ℤ)))
    {d y : ℤ} (hd : d ≤ 15) (hy : -d ≤ y ∧ y ≤ d) : P d y := by
  let i : Fin 16 := ⟨d.toNat, by omega⟩
  let j : Fin 31 := ⟨(y + 15).toNat, by omega⟩
  have hi : ((i : ℕ) : ℤ) = d := by dsimp [i]; omega
  have hj : ((j : ℕ) : ℤ) - 15 = y := by dsimp [j]; omega
  simpa only [hi, hj] using hp i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem initial :
    ∀ i : Fin 16, ∀ j : Fin 31,
      grid 0 (i : ℕ) ((j : ℕ) - (15 : ℤ)) =
        decide (((i : ℕ) : ℤ) = 0 ∧ ((j : ℕ) - (15 : ℤ)) = 0) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem transition (p : ℕ) (hp : p < 38) :
    ∀ i : Fin 16, ∀ j : Fin 31,
      grid (nextPhase p) (i : ℕ) ((j : ℕ) - (15 : ℤ)) =
        step (grid p) (i : ℕ) ((j : ℕ) - (15 : ℤ)) := by
  interval_cases p <;> decide +kernel

private theorem grid_next (p : ℕ) (hp : p < 38) (d y : ℤ) (hd : d ≤ 15) :
    grid (nextPhase p) d y = step (grid p) d y := by
  by_cases hy : -d ≤ y ∧ y ≤ d
  · exact fromFinite (P := fun e z => grid (nextPhase p) e z = step (grid p) e z)
      (transition p hp) hd hy
  · have outside (e z : ℤ) (hlo : e - d ≤ z - y) (hhi : z - y ≤ d - e) :
        grid p e z = false := by
      have h : ¬ (-e ≤ z ∧ z ≤ e ∧ e ≤ 15) := by omega
      simp only [grid, if_neg h]
    have h : ¬ (-d ≤ y ∧ y ≤ d ∧ d ≤ 15) := by omega
    have hz : grid (nextPhase p) d y = false := by simp only [grid, if_neg h]
    rw [hz]
    simp only [step, outside (d - 1) y (by omega) (by omega),
      outside (d - 2) y (by omega) (by omega), outside d y (by omega) (by omega),
      outside (d - 1) (y + 1) (by omega) (by omega),
      outside (d - 1) (y - 1) (by omega) (by omega)]
    decide

private theorem gridCorrect (t : ℕ) (d y : ℤ) (hd : d ≤ 15) :
    grid (phase t) d y = cell 782 t ((t : ℤ) - d) y := by
  induction t generalizing d y with
  | zero =>
    simp only [cell, Nat.cast_zero, zero_sub, neg_eq_zero]
    change grid 0 d y = decide (d = 0 ∧ y = 0)
    by_cases hy : -d ≤ y ∧ y ≤ d
    · exact fromFinite (P := fun e z => grid 0 e z = decide (e = 0 ∧ z = 0)) initial hd hy
    · have hout : ¬ (-d ≤ y ∧ y ≤ d ∧ d ≤ 15) := by omega
      have h : ¬ (d = 0 ∧ y = 0) := by omega
      simp only [grid, if_neg hout, decide_eq_false_iff_not.mpr h]
  | succ t ih =>
    rw [phase_succ, grid_next _ (phase_lt t) _ _ hd]
    simp only [cell, step, Nat.cast_succ]
    have hr : (t : ℤ) + 1 - d + 1 = t - (d - 2) := by omega
    have hl : (t : ℤ) + 1 - d - 1 = t - d := by omega
    have hc : (t : ℤ) + 1 - d = t - (d - 1) := by omega
    rw [hr, hl, hc, ih (d - 2) y (by omega), ih d y hd, ih (d - 1) y (by omega),
      ih (d - 1) (y + 1) (by omega), ih (d - 1) (y - 1) (by omega)]

private theorem axisCell (t d : ℕ) (hd : d ≤ 15) (hdt : d ≤ t) :
    cell 782 t ((t - d : ℕ) : ℤ) 0 = grid (phase t) d 0 := by
  rw [Nat.cast_sub hdt]
  exact (gridCorrect t d 0 (by exact_mod_cast hd)).symm

private theorem gap (p : ℕ) (hp : 22 ≤ p) (hp' : p < 38) :
    grid p 14 0 = false ∧ grid p 15 0 = false := by
  interval_cases p <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem axis_cycle (p : ℕ) (hp : 22 ≤ p) (hp' : p < 38) :
    ∀ d : Fin 14, grid (22 + (p - 22 + 8) % 16) (d : ℕ) 0 = grid p (d : ℕ) 0 := by
  interval_cases p <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a284025_R1.H2 := by
  constructor
  · intro n hn
    rw [axisCell n 14 (by decide) (by omega), axisCell n 15 (by decide) (by omega)]
    exact gap (phase n) (by simp [phase, Nat.not_lt.mpr hn]) (phase_lt n)
  · dsimp only
    intro n hn
    apply sum_congr rfl
    intro d hd
    have hd14 : d < 14 := mem_range.mp hd
    rw [axisCell (n + 8) d (by omega) (by omega), axisCell n d (by omega) (by omega),
      phase_eight n hn]
    have hphase : 22 ≤ phase n := by simp [phase, Nat.not_lt.mpr hn]
    rw [axis_cycle (phase n) hphase (phase_lt n) ⟨d, hd14⟩]

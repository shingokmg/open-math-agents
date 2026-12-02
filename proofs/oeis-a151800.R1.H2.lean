import OMAReductions.R_oeis_a151800_R1

-- Step oeis-a151800.R1.H2: hypothesis H2 of reduction oeis-a151800.R1
-- Credit: @shingokmg

open Real

private theorem cubic_exp_bound {t : ℝ} (ht : 0 ≤ t) : t ^ 3 ≤ 2 * exp t := by
  have hthird : t / 3 ≤ exp (t / 3 - 1) := by
    simpa using (add_one_le_exp (t / 3 - 1))
  have hexp : exp (t / 3 - 1) ^ 3 = exp (t - 3) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hbase : (27 : ℝ) ≤ 2 * exp 3 := by
    have h : (5 / 2 : ℝ) ≤ exp 1 := (by norm_num : (5 / 2 : ℝ) ≤ 2.7182818283).trans
      exp_one_gt_d9.le
    have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) h 3
    have hthree : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul, Nat.cast_ofNat, mul_one]
    rw [hthree]
    norm_num at hcube
    linarith
  calc
    t ^ 3 = 27 * (t / 3) ^ 3 := by ring
    _ ≤ 27 * exp (t - 3) := by
      rw [← hexp]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hthird 3) (by norm_num)
    _ ≤ (2 * exp 3) * exp (t - 3) :=
      mul_le_mul_of_nonneg_right hbase (exp_pos _).le
    _ = 2 * exp t := by
      rw [mul_assoc, ← exp_add]
      congr 2
      ring

private noncomputable def expGap (t : ℝ) : ℝ :=
  exp (t * exp (t * exp (-t))) - exp t

private theorem expGap_hasDerivAt (t : ℝ) :
    HasDerivAt expGap
      (let y := t * exp (-t)
       exp t * (exp (y + t * (exp y - 1)) * (1 - y * (t - 1)) - 1)) t := by
  let y := t * exp (-t)
  change HasDerivAt expGap (exp t * (exp (y + t * (exp y - 1)) *
    (1 - y * (t - 1)) - 1)) t
  have hid := hasDerivAt_id t
  have hd := ((hid.mul (hid.mul hid.neg.exp).exp).exp).sub hid.exp
  have hd' : HasDerivAt expGap
      (exp (t * exp y) * (1 * exp y + t * (exp y *
        (1 * exp (-t) + t * (exp (-t) * -1)))) - exp t * 1) t := hd
  have hexp : exp t * exp (y + t * (exp y - 1)) = exp (t * exp y) * exp y := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have hfactor :
      exp t * (exp (y + t * (exp y - 1)) * (1 - y * (t - 1)) - 1) =
        exp (t * exp y) * (1 * exp y + t * (exp y *
          (1 * exp (-t) + t * (exp (-t) * -1)))) - exp t * 1 := calc
    _ = (exp t * exp (y + t * (exp y - 1))) * (1 - y * (t - 1)) - exp t := by ring
    _ = _ := by rw [hexp]; dsimp [y]; ring
  rw [hfactor]
  exact hd'

private theorem expGap_deriv_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ deriv expGap t := by
  let y := t * exp (-t)
  let v := y * (t - 1)
  let w := y * (1 + t)
  let W := y + t * (exp y - 1)
  rw [(expGap_hasDerivAt t).deriv]
  change 0 ≤ exp t * (exp W * (1 - v) - 1)
  have hy : 0 ≤ y := mul_nonneg ht (exp_pos _).le
  have hw : 0 ≤ w := mul_nonneg hy (by linarith)
  have hwW : w ≤ W := by
    have h := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (add_one_le_exp y)) ht
    dsimp [w, W]
    linarith
  have hbound : y * (t ^ 2 - 1) ≤ 2 := calc
    y * (t ^ 2 - 1) ≤ y * t ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hy
    _ = t ^ 3 * exp (-t) := by dsimp [y]; ring
    _ ≤ (2 * exp t) * exp (-t) := mul_le_mul_of_nonneg_right (cubic_exp_bound ht) (exp_pos _).le
    _ = 2 := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hprod : 1 ≤ (1 - v) * (1 + w) := calc
    1 ≤ 1 + y * (2 - y * (t ^ 2 - 1)) :=
      le_add_of_nonneg_right (mul_nonneg hy (sub_nonneg.mpr hbound))
    _ = (1 - v) * (1 + w) := by dsimp [v, w]; ring
  have hv : 0 ≤ 1 - v := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (by linarith : 0 < 1 + w)
    linarith
  have he : 1 + w ≤ exp W := calc
    1 + w ≤ exp w := by simpa [add_comm] using add_one_le_exp w
    _ ≤ exp W := exp_le_exp.mpr hwW
  refine mul_nonneg (exp_pos _).le (sub_nonneg.mpr ?_)
  calc
    1 ≤ (1 - v) * (1 + w) := hprod
    _ ≤ (1 - v) * exp W := mul_le_mul_of_nonneg_left he hv
    _ = exp W * (1 - v) := mul_comm _ _

private theorem expGap_monotone : MonotoneOn expGap (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
  · intro t _
    exact (expGap_hasDerivAt t).continuousAt.continuousWithinAt
  · intro t _
    exact (expGap_hasDerivAt t).differentiableAt.differentiableWithinAt
  · intro t ht
    exact expGap_deriv_nonneg (interior_subset ht)

private theorem expGap_log {x : ℝ} (hx : 0 < x) :
    expGap (log x) = x ^ (x ^ (1 / x)) - x := by
  unfold expGap
  rw [exp_neg, exp_log hx, rpow_def_of_pos hx, rpow_def_of_pos hx, one_div]

theorem OMA.solution : OMA.R_oeis_a151800_R1.H2 := by
  constructor
  · intro x hx z hz hxz
    have hx' : (4 : ℝ) ≤ x := hx
    have hz' : (4 : ℝ) ≤ z := hz
    have hxpos : 0 < x := by linarith
    have hzpos : 0 < z := by linarith
    change x ^ (x ^ (1 / x)) - x ≤ z ^ (z ^ (1 / z)) - z
    rw [← expGap_log hxpos, ← expGap_log hzpos]
    exact expGap_monotone (log_nonneg (by linarith)) (log_nonneg (by linarith))
      (log_le_log hxpos hxz)
  · let r := (4 : ℝ) ^ (1 / 4 : ℝ)
    have hr0 : 0 ≤ r := rpow_nonneg (by norm_num) _
    have hr4 : r ^ (4 : ℕ) = 4 := calc
      r ^ (4 : ℕ) = r ^ (4 : ℝ) := (rpow_natCast r 4).symm
      _ = (4 : ℝ) ^ ((1 / 4 : ℝ) * 4) := (rpow_mul (by norm_num) _ _).symm
      _ = 4 := by norm_num
    have hr : (5 / 4 : ℝ) < r := by
      apply lt_of_pow_lt_pow_left₀ 4 hr0
      rw [hr4]
      norm_num
    calc
      (5 : ℝ) < 4 * r := by linarith
      _ = (4 : ℝ) ^ (1 + 1 / 4 : ℝ) := by rw [rpow_add (by norm_num), rpow_one]
      _ < (4 : ℝ) ^ r := rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)


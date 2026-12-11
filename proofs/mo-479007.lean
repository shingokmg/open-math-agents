import OMAStatements.S_mo_479007

-- Proof of mo-479007
-- Credit: @shingokmg
-- Method: a nonzero 3-adic norm is 1, ≤ 1/3 or ≥ 3, so ‖v₁‖^p + ‖v₂‖^p = 1 forces one coordinate of
-- norm 1 and the other 0. Each such point is the image of (1, 0) under a linear isometry (scale one
-- coordinate by a unit, possibly followed by the swap), and g = h_y ∘ h_x⁻¹. Works for every p ≥ 1.

namespace OMA.P_mo_479007

open OMA.S_mo_479007

lemma normcases (x : K) : x = 0 ∨ ‖x‖ = 1 ∨ ‖x‖ ≤ 1 / 3 ∨ 3 ≤ ‖x‖ := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  rw [Padic.norm_eq_zpow_neg_valuation hx]
  push_cast
  set k : ℤ := -x.valuation
  rcases lt_trichotomy k 0 with h | h | h
  · right; left
    have : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this
  · left; rw [h]; simp
  · right; right
    have : (3 : ℝ) ^ (1 : ℤ) ≤ (3 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this

lemma powcases (t : ℝ) (p : ℕ) (hp : 1 ≤ p) (ht : t = 0 ∨ t = 1 ∨ (0 ≤ t ∧ t ≤ 1 / 3) ∨ 3 ≤ t) :
    t ^ p = 0 ∨ t ^ p = 1 ∨ (0 < t ^ p ∧ t ^ p ≤ 1 / 3) ∨ 3 ≤ t ^ p := by
  rcases ht with rfl | rfl | ⟨h0, h1⟩ | h
  · left; exact zero_pow (by omega)
  · right; left; simp
  · rcases h0.eq_or_lt with h0 | h0
    · left; rw [← h0]; exact zero_pow (by omega)
    · right; right; left
      refine ⟨pow_pos h0 _, le_trans (pow_le_of_le_one h0.le (by linarith) (by omega)) h1⟩
  · right; right; right
    exact le_trans h (le_self_pow₀ (by linarith) (by omega))

lemma sphere (p : ℕ) (hp : 1 ≤ p) (v : V) (h : length p v = 1) :
    (‖v.1‖ = 1 ∧ v.2 = 0) ∨ (v.1 = 0 ∧ ‖v.2‖ = 1) := by
  unfold length at h
  have hs0 : 0 ≤ ‖v.1‖ ^ p + ‖v.2‖ ^ p := by positivity
  have hs : ‖v.1‖ ^ p + ‖v.2‖ ^ p = 1 := by
    have := congrArg (fun r : ℝ => r ^ (p : ℝ)) h
    simp only [Real.one_rpow] at this
    rwa [← Real.rpow_mul hs0, one_div, inv_mul_cancel₀ (by exact_mod_cast (show p ≠ 0 by omega)),
      Real.rpow_one] at this
  have c1 := powcases ‖v.1‖ p hp (by
    rcases normcases v.1 with h | h | h | h
    · left; simp [h]
    · right; left; exact h
    · right; right; left; exact ⟨norm_nonneg _, h⟩
    · right; right; right; exact h)
  have c2 := powcases ‖v.2‖ p hp (by
    rcases normcases v.2 with h | h | h | h
    · left; simp [h]
    · right; left; exact h
    · right; right; left; exact ⟨norm_nonneg _, h⟩
    · right; right; right; exact h)
  have n1 := pow_nonneg (norm_nonneg v.1) p
  have n2 := pow_nonneg (norm_nonneg v.2) p
  rcases c1 with h1 | h1 | h1 | h1 <;> rcases c2 with h2 | h2 | h2 | h2 <;>
    first
    | (exfalso; linarith [h1, h2])
    | (left; refine ⟨?_, ?_⟩
       · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h1
       · exact norm_eq_zero.mp (pow_eq_zero_iff (by omega) |>.mp h2))
    | (right; refine ⟨?_, ?_⟩
       · exact norm_eq_zero.mp (pow_eq_zero_iff (by omega) |>.mp h1)
       · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h2)

/-- The scaling of the first coordinate by a unit. -/
noncomputable def sc (u : Kˣ) : V ≃ₗ[K] V := LinearEquiv.prodCongr (LinearEquiv.smulOfUnit u) (LinearEquiv.refl K K)

lemma iso_sc (p : ℕ) (u : Kˣ) (hu : ‖(u : K)‖ = 1) (v : V) : length p (sc u v) = length p v := by
  simp only [length, sc, LinearEquiv.prodCongr_apply, LinearEquiv.smulOfUnit, LinearEquiv.refl_apply]
  rw [show (DistribMulAction.toLinearEquiv K K u) v.1 = (u : K) * v.1 from rfl, norm_mul, hu, one_mul]

lemma iso_swap (p : ℕ) (v : V) : length p (LinearEquiv.prodComm K K K v) = length p v := by
  simp [length, add_comm]

lemma hx_spec (p : ℕ) (hp : 1 ≤ p) (x : V) (hxs : length p x = 1) :
    ∃ h : V ≃ₗ[K] V, h (1, 0) = x ∧ ∀ v, length p (h v) = length p v := by
  rcases sphere p hp x hxs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hne : x.1 ≠ 0 := by intro h; rw [h, norm_zero] at h1; norm_num at h1
    refine ⟨sc (Units.mk0 x.1 hne), ?_, fun v => iso_sc p _ (by simpa using h1) v⟩
    ext
    · show (x.1 : K) * 1 = x.1; ring
    · show (0 : K) = x.2; rw [h2]
  · have hne : x.2 ≠ 0 := by intro h; rw [h, norm_zero] at h2; norm_num at h2
    refine ⟨(sc (Units.mk0 x.2 hne)).trans (LinearEquiv.prodComm K K K), ?_, fun v => ?_⟩
    · ext
      · show (0 : K) = x.1; rw [h1]
      · show (x.2 : K) * 1 = x.2; ring
    · rw [LinearEquiv.trans_apply, iso_swap, iso_sc p _ (by simpa using h2)]

lemma trans_sphere (p : ℕ) (hp : 1 ≤ p) : TransitiveSphere p := by
  intro x y hx1 hy1
  obtain ⟨hX, ex, ix⟩ := hx_spec p hp x hx1
  obtain ⟨hY, ey, iy⟩ := hx_spec p hp y hy1
  refine ⟨hX.symm.trans hY, fun v => ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, iy]
    have := ix (hX.symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  · rw [LinearEquiv.trans_apply, ← ex, LinearEquiv.symm_apply_apply, ey]

end OMA.P_mo_479007

open OMA.S_mo_479007 OMA.P_mo_479007 in
theorem OMA.solution : type_of% @OMA.S_mo_479007.main :=
  ⟨trans_sphere 1 le_rfl, trans_sphere 2 (by norm_num)⟩

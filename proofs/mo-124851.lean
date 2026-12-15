import OMAStatements.S_mo_124851
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124851.main) := by
  intro h
  let a : ℕ → ℝ := fun n => Nat.rec (2 : ℝ) (fun _ y => y ^ 2) n
  have ha : ∀ n, a (n + 1) = (Polynomial.X ^ 2 : Polynomial ℝ).eval (a n) := by
    intro n; simp [a]
  obtain ⟨r, f, k, F, hr, hx⟩ := h _ a ha
  have hge : ∀ n : ℕ, (n : ℝ) + 2 ≤ a n := by
    intro n
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have e : a (n + 1) = a n ^ 2 := by simp [a]
      rw [e]; push_cast; nlinarith
  have hmono : ∀ n, a n ≤ a (n + 1) := by
    intro n
    have e : a (n + 1) = a n ^ 2 := by simp [a]
    have := hge n
    rw [e]; nlinarith
  set x : ℝ := r / 2 with hxd
  have xpos : 0 < x := by positivity
  have hs := (hx x (by rw [abs_of_pos xpos]; linarith)).1
  have ht := hs.summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
  have hbig : ∀ n, N ≤ n → 1 ≤ a n * x := by
    intro n hn
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := hge n
    have h3 : 1 / x * x = 1 := by field_simp
    nlinarith
  have hpos : ∀ n, 0 < a n * x ^ n := by
    intro n; have : 0 < a n := by linarith [hge n]
    positivity
  have hinc : ∀ n, N ≤ n → a N * x ^ N ≤ a n * x ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_refl _
    | succ n hn ih =>
      have e : a (n + 1) = a n ^ 2 := by simp [a]
      have hb := hbig n hn
      have hp := hpos n
      calc a N * x ^ N ≤ a n * x ^ n := ih
        _ ≤ a n * x ^ n * (a n * x) := le_mul_of_one_le_right hp.le hb
        _ = a (n + 1) * x ^ (n + 1) := by rw [e]; ring
  have hp := hpos N
  have := (ht.eventually (gt_mem_nhds hp))
  rw [Filter.eventually_atTop] at this
  obtain ⟨M, hM⟩ := this
  have := hM (max M N) (le_max_left _ _)
  have := hinc (max M N) (le_max_right _ _)
  linarith

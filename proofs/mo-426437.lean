import OMAStatements.S_mo_426437
import Mathlib

open OMA.S_mo_426437 in
theorem OMA.solution : type_of% @OMA.S_mo_426437.main := by
  refine ⟨0, 0, 1, by norm_num, ?_⟩
  rintro ⟨f, hf⟩
  have h1 : finitePrincipal f = 0 := by
    have := congrArg Prod.fst hf; simp [principal] at this; exact this.symm
  have h2 : (-1 : ℝ) = -Real.log (|((f : ℚ) : ℝ)| ^ 2) := by
    have := congrArg Prod.snd hf; simpa [principal] using this
  set q : ℚ := (f : ℚ) with hq
  have hfac : ∀ p : ℕ, p.Prime → q.num.natAbs.factorization p = q.den.factorization p := by
    intro p hp
    have := congrArg (fun F : FiniteDivisor => F ⟨p, hp⟩) h1
    simp [finitePrincipal, Finsupp.comapDomain_apply, ← hq] at this
    omega
  have cop := q.reduced
  have hden : q.den = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hd
    have hpos : 0 < q.den.factorization p := hp.factorization_pos_of_dvd q.den_nz hd
    rw [← hfac p hp] at hpos
    have hn : p ∣ q.num.natAbs := Nat.dvd_of_factorization_pos hpos.ne'
    exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_gcd hn hd).trans
      (by rw [cop])))
  have hnum : q.num.natAbs = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hd
    have hq0 : q.num.natAbs ≠ 0 := by
      intro h0
      have : q.num = 0 := Int.natAbs_eq_zero.1 h0
      have : q = 0 := Rat.zero_of_num_zero this
      exact f.ne_zero (by rw [← hq]; exact this)
    have hpos : 0 < q.num.natAbs.factorization p := hp.factorization_pos_of_dvd hq0 hd
    rw [hfac p hp] at hpos
    have hd' : p ∣ q.den := Nat.dvd_of_factorization_pos hpos.ne'
    exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_gcd hd hd').trans
      (by rw [cop])))
  have habs : |q| = 1 := by
    rw [← Rat.num_div_den q, hden, abs_div]
    simp only [Nat.cast_one, abs_one, div_one]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, hnum]; simp
  have : |(q : ℝ)| = 1 := by exact_mod_cast habs
  rw [this] at h2
  norm_num at h2

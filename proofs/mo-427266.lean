import OMAStatements.S_mo_427266

-- Proof of mo-427266
-- Credit: @shingokmg
-- Method: F = X² + 1 is irreducible over ℚ (no rational root) and splits as (X - r)(X + r) with r ≠ -r
-- modulo every prime p ≡ 1 (mod 4), of which there are infinitely many; F = X has the single monic
-- irreducible factor X modulo every prime.

namespace OMA.P_mo_427266

open Polynomial OMA.S_mo_427266

lemma partX : ∃ F : ℤ[X], F.Monic ∧ Irreducible (F.map (Int.castRingHom ℚ)) ∧
      ∀ p : ℕ, Nat.Prime p → ∃! g, Component F p g := by
  refine ⟨X, monic_X, by simpa using irreducible_X, fun p hp => ?_⟩
  have := Fact.mk hp
  refine ⟨X, ⟨monic_X, irreducible_X, by simp⟩, fun g ⟨hgm, hgi, hgd⟩ => ?_⟩
  rw [Polynomial.map_X] at hgd
  obtain ⟨c, hc⟩ := hgd
  have hcu : IsUnit c := by
    rcases irreducible_X.isUnit_or_isUnit hc with h | h
    · exact absurd h hgi.not_isUnit
    · exact h
  exact eq_of_monic_of_associated hgm monic_X ⟨hcu.unit, hc.symm⟩

lemma part2 : ∃ F : ℤ[X], F.Monic ∧ Irreducible (F.map (Int.castRingHom ℚ)) ∧
    ∀ N : ℕ, ∃ p > N, Nat.Prime p ∧ ∃ g h : (ZMod p)[X], Component F p g ∧ Component F p h ∧ g ≠ h := by
  refine ⟨X ^ 2 + 1, by monicity!, ?_, fun N => ?_⟩
  · have hm : ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℚ)) = X ^ 2 + 1 := by simp
    rw [hm]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      rw [this]; simp
    · intro x hx
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
      nlinarith [sq_nonneg x]
  · obtain ⟨p, hp, hNp, hmod⟩ := Nat.exists_prime_gt_modEq_one (max N 2) (k := 4) (by norm_num)
    have := Fact.mk hp
    have hp4 : p % 4 ≠ 3 := by
      have := Nat.ModEq.symm hmod; unfold Nat.ModEq at this; omega
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hp4
    have hfac : ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod p))) = (X - C r) * (X + C r) := by
      have hC : (C r) * (C r) = (-1 : (ZMod p)[X]) := by rw [← C_mul, ← hr, C_neg, C_1]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      linear_combination hC
    refine ⟨p, by omega, hp, X - C r, X + C r, ⟨monic_X_sub_C r, irreducible_X_sub_C r, ?_⟩,
      ⟨monic_X_add_C r, ?_, ?_⟩, ?_⟩
    · rw [hfac]; exact dvd_mul_right _ _
    · simpa [sub_neg_eq_add] using irreducible_X_sub_C (-r)
    · rw [hfac]; exact dvd_mul_left _ _
    · intro h
      have h0 := congrArg (coeff · 0) h
      simp at h0
      have h2 : (2 : ZMod p) * r = 0 := by linear_combination -h0
      have hp2 : (2 : ZMod p) ≠ 0 := by
        intro h2'
        have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2'
        rw [ZMod.natCast_eq_zero_iff] at this
        have := Nat.le_of_dvd (by norm_num) this; omega
      have hr0 : r = 0 := (mul_eq_zero.mp h2).resolve_left hp2
      rw [hr0] at hr; simp at hr

end OMA.P_mo_427266

open Polynomial OMA.S_mo_427266 OMA.P_mo_427266 in
theorem OMA.solution : type_of% @OMA.S_mo_427266.main := ⟨part2, partX⟩

import OMAStatements.S_mo_496276
import Mathlib

namespace OMA.S_mo_496276.Disproof

open PowerSeries

noncomputable def g : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else 1

lemma coeff_g (n : ℕ) : coeff n g = if n = 0 then 0 else 1 := by
  simp [g]

lemma g_ode : (PowerSeries.X - PowerSeries.X ^ 2) * derivative ℚ g = g := by
  ext n
  rcases n with _ | _ | n
  · simp [coeff_g, sub_mul]
  · simp [coeff_g, sub_mul, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative, coeff_g]
    simp
  · simp [coeff_g, sub_mul, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative]

end OMA.S_mo_496276.Disproof

open OMA.S_mo_496276 OMA.S_mo_496276.Disproof PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496276.main) := by
  intro h
  let P : Fin 2 → Polynomial ℤ := ![Polynomial.X - Polynomial.X ^ 2, 1]
  have hP0 : P 0 ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.coeff · 1) h0
    simp [P, Polynomial.coeff_X, Polynomial.coeff_X_pow] at this
  have hsolves : ∀ f : PowerSeries ℚ,
      (PowerSeries.X - PowerSeries.X ^ 2) * derivative ℚ f = f → solves P f := by
    intro f hf
    simp only [solves]
    simpa [P, Fin.sum_univ_one] using hf
  have hcomp : ∀ f : PowerSeries ℚ, (∀ n, coeff n f = if n = 0 then 0 else 1) →
      Computable (fun n : ℕ => Encodable.encode (coeff n f)) := by
    intro f hf
    have : (fun n : ℕ => Encodable.encode (coeff n f)) =
        fun n => if n = 0 then Encodable.encode (0 : ℚ) else Encodable.encode (1 : ℚ) := by
      funext n; rw [hf]; split_ifs <;> rfl
    rw [this]
    exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const _) (Primrec.const _)).to_comp
  have hint0 : integralComputable 2 0 := by
    refine ⟨fun n => by simp, ?_⟩
    simpa using (Computable.const (Encodable.encode (0 : ℚ)))
  have hintg : integralComputable 2 g := by
    refine ⟨fun n => ?_, hcomp g coeff_g⟩
    rw [coeff_g]; split_ifs <;> simp
  have hb0 : beyondUnit 2 0 := ⟨2, by norm_num, 0, fun n => by simp⟩
  have hbg : ¬ beyondUnit 2 g := by
    rintro ⟨r, hr, C, hC⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hr
    have h1 := hC (n + 1)
    rw [coeff_g, if_neg (Nat.succ_ne_zero n)] at h1
    simp at h1
    have : r ^ n < r ^ (n + 1) := pow_lt_pow_right₀ hr (Nat.lt_succ_self n)
    linarith
  have := h 2 Nat.prime_two 2 (by norm_num) 1 one_pos P hP0 0 g hint0 hintg
    (Or.inr fun r _ _ => ⟨0, fun n => by simp⟩) (Or.inl hbg)
    (hsolves 0 (by simp)) (hsolves g g_ode)
    (fun i => by
      fin_cases i
      show constantCoeff (0 : PowerSeries ℚ) = constantCoeff g
      rw [map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_g]
      simp)
  exact hbg (this.mp hb0)

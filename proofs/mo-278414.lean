import OMAStatements.S_mo_278414
import Mathlib

open OMA.S_mo_278414 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278414.main) := by
  rintro ⟨recover, h⟩
  let r1 : Roots := ⟨2, 1, 0, by norm_num, by norm_num⟩
  let r2 : Roots := ⟨3, 1, 0, by norm_num, by norm_num⟩
  have hc : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have e1 := h (1 / 2) (1 / 2) 1 r1 hc rfl
  have e2 := h (1 / 2) (1 / 2) 1 r2 hc rfl
  have : r1 = r2 := e1.symm.trans e2
  have := congrArg Roots.e₁ this
  norm_num [r1, r2] at this


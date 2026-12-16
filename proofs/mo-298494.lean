import OMAStatements.S_mo_298494
import Mathlib

open OMA.S_mo_298494 in
theorem OMA.solution : type_of% @OMA.S_mo_298494.main := by
  rintro i j hij ⟨f, hf⟩
  have hinj : Function.Injective (fun k : Fin 5 => ((k.val : ℕ) : ℂ)) :=
    fun a b h => by
      have h' : ((a.val : ℕ) : ℂ) = ((b.val : ℕ) : ℂ) := h
      exact Fin.ext (by exact_mod_cast h')
  let z : Configuration := ⟨fun k => ((k.val : ℕ) : ℂ), hinj⟩
  let w : Configuration := ⟨fun k => 2 * ((k.val : ℕ) : ℂ),
    fun a b h => hinj (mul_left_cancel₀ two_ne_zero h)⟩
  have hzw : orbit z = orbit w := Quot.sound ⟨2, 0, two_ne_zero, fun k => by simp [z, w]⟩
  have h1 := hf z
  have h2 := hf w
  rw [hzw] at h1
  rw [h1] at h2
  have h3 : z.val i - z.val j = 0 := by
    simp only [z, w] at h2 ⊢
    linear_combination -h2
  have : z.val i = z.val j := sub_eq_zero.mp h3
  exact hij (hinj this)

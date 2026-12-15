import OMAStatements.S_mo_297275
import Mathlib

open OMA.S_mo_297275 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297275.main) := by
  intro h
  have hc : CrossesOnce (n := 1) [((0 : Fin 1), true)] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [crossedPairs]
  have h2 := h 1 _ hc
  simp only [braidOf, if_true, mul_one] at h2
  let φ : Braid 1 →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) (by
      intro r hr
      cases hr with
      | commute i j hij => omega
      | adjacent i j hij => omega)
  have := congrArg φ h2
  rw [map_pow, map_one] at this
  have h3 : φ (PresentedGroup.of 0) = Multiplicative.ofAdd (1 : ℤ) := PresentedGroup.toGroup.of _
  rw [h3] at this
  exact absurd this (by decide)

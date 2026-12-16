import OMAStatements.S_mo_308250
import Mathlib

namespace OMA.S_mo_308250.Disproof

/-- The natural numbers, as one of the four number systems. -/
abbrev N : Set ℝ := Set.range (fun n : ℕ => (n : ℝ))

lemma N_mem : N ∈ NumberSystems := by
  simp [NumberSystems]

lemma one_mem : (1 : ℝ) ∈ N := ⟨1, by simp⟩

end OMA.S_mo_308250.Disproof

open OMA.S_mo_308250 OMA.S_mo_308250.Disproof in
/-- With `f x y = x`, the line through `(1,0)` and `(1,1)` is vertical, so it has no intercept. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308250.main) := by
  intro h
  obtain ⟨rev, hrev⟩ := h N N N_mem N_mem (fun x _ => x)
  obtain ⟨_, t, ht, _⟩ := (hrev ⟨1, one_mem⟩ ⟨1, one_mem⟩).1
  norm_num at ht

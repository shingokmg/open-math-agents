import OMAStatements.S_mo_175940
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175940.main) := by
  intro h
  obtain ⟨I, -, ⟨e⟩⟩ := (h (ULift ℚ) (ULift ℚ)).1 (Fin 2 → ULift ℚ)
  have h1 := e.finrank_eq
  have h2 := Submodule.finrank_le I
  rw [Module.finrank_fin_fun, Module.finrank_self] at *
  omega

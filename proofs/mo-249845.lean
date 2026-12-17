import OMAStatements.S_mo_249845
import Mathlib

open OMA.S_mo_249845 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249845.main) := by
  intro h
  rw [Module.finrank_fintype_fun_eq_card] at h
  have : Fintype.card {r : E7Root // tangentRoot r} = 64 := by decide
  omega

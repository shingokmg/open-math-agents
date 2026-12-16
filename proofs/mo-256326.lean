import OMAStatements.S_mo_256326
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_256326.main :=
  fun n _ => MvPolynomial.esymmAlgHom_fin_bijective ℂ n

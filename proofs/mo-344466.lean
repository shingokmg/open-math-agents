import OMAStatements.S_mo_344466
import Mathlib

open OMA.S_mo_344466 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344466.main) := by
  intro h
  have hB : InBargmannSpace (fun _ : ℂ => (1 : ℂ)) := by
    refine ⟨fun z _ => analyticAt_const, ?_⟩
    have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := 1) (by norm_num) 0 0).norm
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp, neg_mul, one_mul, norm_one, one_pow]
    norm_cast
  have hS : SolvesHermite 0 (fun _ : ℂ => (1 : ℂ)) := by
    intro z
    simp
  have := congrFun (h 0 _ hB hS) 0
  simp at this

import OMAStatements.S_mo_427064
import Mathlib

namespace OMA.S_mo_427064.Disproof
open OMA.S_mo_427064
open scoped ContDiff Matrix.Norms.Elementwise

lemma eval_smul {n : ℕ} (T : Tensor n) (t : ℝ) (v : Vec n) :
    eval T (t • v) (t • v) = t ^ 2 • eval T v v := by
  ext k
  simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma eval_zero_left {n : ℕ} (T : Tensor n) (v : Vec n) : eval T 0 v = 0 := by
  ext k; simp [eval]

lemma contDiff_geodesic (n : ℕ) :
    ContDiff ℝ ∞ (fun z : Jet n × Vec n => (z.2, -eval z.1.2 z.2 z.2)) := by
  refine ContDiff.prodMk contDiff_snd (ContDiff.neg ?_)
  refine contDiff_pi.2 fun k => ?_
  simp only [eval]
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  refine ContDiff.mul (ContDiff.mul ?_ ?_) ?_
  · have h1 : ContDiff ℝ ∞ (fun T : Tensor n => T k i j) :=
      (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin n → ℝ) i).comp
        (contDiff_apply ℝ (Fin n → Fin n → ℝ) k))
    exact h1.comp (contDiff_snd.comp contDiff_fst)
  · exact (contDiff_apply ℝ ℝ i).comp contDiff_snd
  · exact (contDiff_apply ℝ ℝ j).comp contDiff_snd

lemma admissible_geodesic (n : ℕ) : Admissible (@geodesic n) := by
  refine ⟨(contDiff_geodesic n).contDiffOn, ?_, ?_⟩
  · rintro J K A B - - - - ⟨-, hK⟩ v
    show (A.mulVec v, -eval J.2 (A.mulVec v) (A.mulVec v)) =
      (A.mulVec v, A.mulVec (-eval K.2 v v) + eval B v v)
    rw [Matrix.mulVec_neg, hK v v]
    simp
  · intro J _ t _ v
    show (t • v, -eval J.2 (t • v) (t • v)) = (t • v, t ^ 2 • -eval J.2 v v)
    rw [eval_smul, smul_neg]

lemma admissible_zero (n : ℕ) : Admissible (0 : Rule n) := by
  refine ⟨contDiffOn_const, ?_, ?_⟩
  · intro J K A B _ _ _ _ _ v
    simp [push, eval_zero_left]; rfl
  · intro J _ t _ v
    simp; rfl

lemma valid_std (n : ℕ) : Valid ((1, 0) : Jet n) := by
  refine ⟨Matrix.transpose_one, by simp, fun _ _ _ => rfl⟩

end OMA.S_mo_427064.Disproof

open scoped Matrix.Norms.Elementwise in
open OMA.S_mo_427064 OMA.S_mo_427064.Disproof in
/-- Admissible rules may use a different multiple of the geodesic rule in each dimension:
`S 1 = geodesic`, `S n = 0` otherwise, so no single constant `c` works. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427064.main) := by
  rintro ⟨-, h2⟩
  let S : (n : ℕ) → Rule n := fun n => if n = 1 then @geodesic n else 0
  have hS : ∀ n, Admissible (S n) := by
    intro n
    by_cases hn : n = 1
    · subst hn; simp only [S, if_true]; exact admissible_geodesic 1
    · simp only [S, hn, if_false]; exact admissible_zero n
  obtain ⟨c, hc⟩ := h2 S hS
  have e1 := congrFun (congrArg Prod.fst (hc 1 (1, 0) (valid_std 1) (fun _ => 1))) 0
  have e2 := congrFun (congrArg Prod.fst (hc 2 (1, 0) (valid_std 2) (fun _ => 1))) 0
  simp [S, geodesic] at e1 e2
  rw [← e1] at e2
  norm_num at e2

import OMAStatements.S_mo_388985
import Mathlib

namespace OMA.S_mo_388985.Proof
open OMA.S_mo_388985

lemma dd_zero {k : ℕ} (U : Set Spacetime) (hU : IsOpen U) (ω : Form k)
    (hω : ContDiffOn ℝ 2 ω U) {x : Spacetime} (hx : x ∈ U) :
    extDerivWithin (extDerivWithin ω U) U x = 0 := by
  refine extDerivWithin_extDerivWithin_apply (hω.contDiffWithinAt hx) ?_ hU.uniqueDiffOn
    (by rw [hU.interior_eq]; exact subset_closure hx) hx
  rw [minSmoothness_of_isRCLikeNormedField]

theorem main_proof : type_of% @OMA.S_mo_388985.main := by
  intro U hU star hstar A V hA hV F Ke Km h1 h2 h3 h4
  constructor
  · intro x hx
    rw [← h4 hx, Pi.zero_apply]
    have e : Set.EqOn (fun x ↦ star x (F x))
        (fun x ↦ (-1 : ℝ) • extDerivWithin V U x) U := by
      intro y hy
      simp only
      rw [h2 hy, hstar y hy, neg_one_smul]
    rw [extDerivWithin_congr' e hx,
      extDerivWithin_fun_smul (-1 : ℝ) _ (hU.uniqueDiffOn x hx), dd_zero U hU V hV hx,
      smul_zero]
  · intro x hx
    rw [← h3 hx, Pi.zero_apply, extDerivWithin_congr' h1 hx, dd_zero U hU A hA hx]

end OMA.S_mo_388985.Proof

theorem OMA.solution : type_of% @OMA.S_mo_388985.main :=
  OMA.S_mo_388985.Proof.main_proof

import OMAStatements.S_mo_284789
import Mathlib

namespace OMA.S_mo_284789.Proof

/-- Scaling `[0,a] ≃ₜ [0,c a]` for `c > 0`. -/
noncomputable def scale (a b c : ℝ) (hc : 0 < c) (hb : b = c * a) :
    Set.Icc (0 : ℝ) a ≃ₜ Set.Icc (0 : ℝ) b where
  toFun x := ⟨c * x.1, by
    subst hb
    exact ⟨mul_nonneg hc.le x.2.1, mul_le_mul_of_nonneg_left x.2.2 hc.le⟩⟩
  invFun y := ⟨y.1 / c, by
    subst hb
    refine ⟨div_nonneg y.2.1 hc.le, ?_⟩
    rw [div_le_iff₀ hc]; have h := y.2.2; linarith [mul_comm c a]⟩
  left_inv x := by ext; simp [hc.ne']
  right_inv y := by ext; simp; field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma count22 : dimerCount 2 2 = 2 := by decide +kernel
lemma count24 : dimerCount 2 4 = 5 := by decide +kernel

end OMA.S_mo_284789.Proof

open OMA.S_mo_284789 OMA.S_mo_284789.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_284789.main := by
  refine ⟨1, 1, 1, 2, one_pos, one_pos, one_pos, two_pos, ⟨?_⟩, ?_⟩
  · exact (Homeomorph.refl _).prodCongr (scale _ _ 2 two_pos (by push_cast; ring))
  · rw [show 2 * 1 = 2 from rfl, show 2 * 2 = 4 from rfl, count22, count24]; decide

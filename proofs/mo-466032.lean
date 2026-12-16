import OMAStatements.S_mo_466032
import Mathlib

namespace OMA.S_mo_466032.Proof

lemma hh : halfPeriod + halfPeriod = 0 := by
  unfold halfPeriod
  rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
  exact ⟨1, by norm_num⟩

lemma h_ne : halfPeriod ≠ 0 := by
  unfold halfPeriod
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  have h1 : (2 : ℝ) * n = 1 := by rw [hn]; norm_num
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast h1
  omega

lemma two_torsion (x : Coeff) (hx : x + x = 0) : x = 0 ∨ x = halfPeriod := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at hx
    obtain ⟨n, hn⟩ := hx
    simp only [zsmul_eq_mul, mul_one] at hn
    rcases Int.even_or_odd' n with ⟨k, hk | hk⟩
    · left
      show ((r : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_eq_zero_iff]
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one]
      subst hk; push_cast at hn; linarith
    · right
      show ((r : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one]
      subst hk; push_cast at hn; linarith

lemma meas3 (w : G → G → G → Coeff) : BorelThree w := measurable_of_countable _
lemma meas2 (f : G → G → Coeff) : BorelTwo f := measurable_of_countable _

end OMA.S_mo_466032.Proof

open OMA.S_mo_466032 OMA.S_mo_466032.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_466032.main := by
  have hG : ∀ a : G, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : G) + 1 = 0 := rfl
  refine ⟨meas3 _, ?_, ?_, ?_⟩
  · intro a b c d
    rcases hG a with rfl | rfl <;> rcases hG b with rfl | rfl <;>
      rcases hG c with rfl | rfl <;> rcases hG d with rfl | rfl <;>
      simp +decide [generator, h11] <;>
      first | abel1 | exact hh | (abel_nf; simp [hh, two_nsmul])
  · rintro ⟨f, -, hf⟩
    have e1 := hf 1 1 1
    have e2 := hf 0 1 1
    have e3 := hf 1 1 0
    simp +decide only [generator, deltaTwo, h11, zero_add, add_zero, and_self, if_true,
      if_false] at e1 e2 e3
    apply h_ne
    rw [e1]
    have : f 1 1 - f 0 1 + f 1 0 - f 1 1 = (f 1 0 - f 0 0) + (f 0 0 - f 0 1) := by abel
    rw [this]
    linear_combination (norm := module) -e3 - e2
  · intro w _ hw
    have E0000 := hw 0 0 0 0
    have E0100 := hw 0 1 0 0
    have E0011 := hw 0 0 1 1
    have E1100 := hw 1 1 0 0
    have E1101 := hw 1 1 0 1
    have E1111 := hw 1 1 1 1
    simp only [h11, add_zero, zero_add] at E0000 E0100 E0011 E1100 E1101 E1111
    have h000 : w 0 0 0 = 0 := by linear_combination (norm := module) E0000
    have h010 : w 0 1 0 = 0 := by linear_combination (norm := module) E0100
    have h011 : w 0 1 1 = -w 0 0 1 := by linear_combination (norm := module) E0011 + h000
    have h100 : w 1 0 0 = -w 1 1 0 := by linear_combination (norm := module) E1100 + h000
    have h101 : w 1 0 1 = w 0 0 1 - w 1 1 0 := by linear_combination (norm := module) E1101
    have hX2 : (w 1 1 1 - w 1 1 0 + w 0 0 1) + (w 1 1 1 - w 1 1 0 + w 0 0 1) = 0 := by
      linear_combination (norm := module) E1111 + h011 - h101
    let f : G → G → Coeff := fun a b =>
      if a = 0 ∧ b = 1 then w 0 0 1 else if a = 1 ∧ b = 0 then w 1 1 0 else 0
    rcases two_torsion _ hX2 with hX | hX
    · refine ⟨0, f, meas2 _, ?_⟩
      intro a b c
      rcases hG a with rfl | rfl <;> rcases hG b with rfl | rfl <;> rcases hG c with rfl | rfl <;>
        simp +decide [generator, deltaTwo, f, h11, h000, h010, h011, h100, h101] <;>
        first | abel1 | linear_combination (norm := module) hX
    · refine ⟨1, f, meas2 _, ?_⟩
      intro a b c
      rcases hG a with rfl | rfl <;> rcases hG b with rfl | rfl <;> rcases hG c with rfl | rfl <;>
        simp +decide [generator, deltaTwo, f, h11, h000, h010, h011, h100, h101] <;>
        first | abel1 | linear_combination (norm := module) hX

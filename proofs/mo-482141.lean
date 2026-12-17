import OMAStatements.S_mo_482141
import Mathlib

namespace OMA.S_mo_482141.Proof

lemma HH (α c t : ℂ) (hα : α ^ 4 = -1) :
    hermiteQuartic (α * c) t * hermiteQuartic (α * c) (-t) =
      16 * (t ^ 2 + 1) ^ 4 + c ^ 4 * t ^ 2 * (t ^ 2 - 1) ^ 2 := by
  unfold hermiteQuartic
  linear_combination (-(c ^ 4 * t ^ 2 * (t ^ 2 - 1) ^ 2)) * hα

lemma octic_eq (α c k t : ℂ) (hα : α ^ 4 = -1) (ht : t ^ 2 * (k ^ 2 - 1) = k ^ 2) :
    octic c k = (k ^ 2 - 1) ^ 4 *
      (hermiteQuartic (α * c) t * hermiteQuartic (α * c) (-t)) := by
  rw [HH α c t hα]
  have h1 : (t ^ 2 + 1) * (k ^ 2 - 1) = 2 * k ^ 2 - 1 := by linear_combination ht
  have h2 : (t ^ 2 - 1) * (k ^ 2 - 1) = 1 := by linear_combination ht
  have : (k ^ 2 - 1) ^ 4 * (16 * (t ^ 2 + 1) ^ 4 + c ^ 4 * t ^ 2 * (t ^ 2 - 1) ^ 2) =
      16 * ((t ^ 2 + 1) * (k ^ 2 - 1)) ^ 4 +
        c ^ 4 * (t ^ 2 * (k ^ 2 - 1)) * ((t ^ 2 - 1) * (k ^ 2 - 1)) ^ 2 * (k ^ 2 - 1) := by
    ring
  rw [this, h1, h2, ht]
  unfold octic
  ring

end OMA.S_mo_482141.Proof

open OMA.S_mo_482141 OMA.S_mo_482141.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_482141.main := by
  intro α hα
  refine ⟨?_, ?_, fun c k t ht => octic_eq α c k t hα ht, ?_⟩
  · intro a b d k hd hk had hb
    have hd8 : d ^ 8 ≠ 0 := pow_ne_zero _ hd
    have hb' : b ^ 8 = 1 / d ^ 8 - 1 := by linear_combination -hb
    rw [hb', hk]
    field_simp
    linear_combination (-1 : ℂ) * had
  · intro c y
    have : α ^ 5 = -α := by linear_combination α * hα
    linear_combination (-(5 * y + c)) * this
  · intro c k
    constructor
    · intro h0
      have hk1 : k ^ 2 - 1 ≠ 0 := by
        intro hk1
        have hk : k ^ 2 = 1 := by linear_combination hk1
        have : octic c k = 16 := by
          unfold octic
          have h4 : k ^ 4 = 1 := by rw [show k ^ 4 = (k ^ 2) ^ 2 by ring, hk]; norm_num
          have h6 : k ^ 6 = 1 := by rw [show k ^ 6 = (k ^ 2) ^ 3 by ring, hk]; norm_num
          have h8 : k ^ 8 = 1 := by rw [show k ^ 8 = (k ^ 2) ^ 4 by ring, hk]; norm_num
          rw [h4, h6, h8, hk]; ring
        rw [this] at h0; norm_num at h0
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self (k ^ 2 / (k ^ 2 - 1))
      have ht' : t ^ 2 * (k ^ 2 - 1) = k ^ 2 := by
        rw [pow_two, ← ht]; field_simp
      have := octic_eq α c k t hα ht'
      rw [h0] at this
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hk1
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨t, ht', h⟩
      · exact ⟨-t, by rw [neg_sq]; exact ht', h⟩
    · rintro ⟨t, ht, h⟩
      rw [octic_eq α c k t hα ht, h]; ring

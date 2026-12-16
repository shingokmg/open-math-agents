import OMAStatements.S_mo_360093
import Mathlib

namespace OMA.S_mo_360093.Disproof

/-- The parabola family `t ↦ (t, t² + s t)`. -/
def P (s : ℝ) (t : ℝ) : ℝ × ℝ := (t, t ^ 2 + s * t)

lemma hasDerivAt_P (s t : ℝ) : HasDerivAt (P s) ((1 : ℝ), 2 * t + s) t := by
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + s * t) (2 * t + s) t := by
    have := ((hasDerivAt_id t).pow 2).add ((hasDerivAt_id t).const_mul s)
    refine this.congr_deriv ?_
    simp only [id, Nat.cast_ofNat]
    ring
  exact (hasDerivAt_id t).prodMk h2

lemma deriv_P (s : ℝ) : deriv (P s) = fun t => ((1 : ℝ), 2 * t + s) :=
  funext fun t => (hasDerivAt_P s t).deriv

lemma deriv2_P (s : ℝ) : deriv (deriv (P s)) = fun _ => ((0 : ℝ), (2 : ℝ)) := by
  rw [deriv_P]
  funext t
  have h2 : HasDerivAt (fun t : ℝ => 2 * t + s) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const s
  exact ((hasDerivAt_const t (1 : ℝ)).prodMk h2).deriv

lemma regular_P (s : ℝ) : Regular (P s) := by
  intro t h
  rw [deriv_P] at h
  simp [Prod.ext_iff] at h

lemma curv_P (s : ℝ) : curvatureSq (P s) 0 = 4 / (1 + s ^ 2) ^ 3 := by
  simp only [curvatureSq]
  rw [deriv2_P, deriv_P]
  norm_num

end OMA.S_mo_360093.Disproof

open OMA.S_mo_360093 OMA.S_mo_360093.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360093.main) := by
  intro h
  have hγ : (fun t : ℝ => ((t, t ^ 2) : ℝ × ℝ)) = P 0 := by
    funext t; simp [P]
  have hvar : ∀ s, variation (fun t : ℝ => ((t, t ^ 2) : ℝ × ℝ)) (fun t => ((0 : ℝ), t)) s = P s := by
    intro s; funext t; simp [variation, P]
  obtain ⟨ε, hε, H⟩ := h (fun t => (t, t ^ 2)) (fun t => (0, t))
    (by rw [hγ]; unfold P; fun_prop) (by fun_prop) (by rw [hγ]; exact regular_P 0)
    ⟨0, by rw [hγ, deriv2_P]; simp⟩
    (by
      intro t
      have hJ : deriv (fun t : ℝ => ((0 : ℝ), t)) = fun _ => ((0 : ℝ), (1 : ℝ)) :=
        funext fun t => ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)).deriv
      rw [hJ]; simp)
  have hs : |ε / 2| < ε := by rw [abs_of_pos (by positivity)]; linarith
  have e := H (ε / 2) hs (by rw [hvar]; exact regular_P _) 0
  rw [hvar, hγ, curv_P, curv_P] at e
  have hpos : (0 : ℝ) < ε / 2 := by positivity
  have h1 : 1 < (1 + (ε / 2) ^ 2) ^ 3 := by
    have : 1 < 1 + (ε / 2) ^ 2 := by nlinarith
    exact one_lt_pow₀ this (by norm_num)
  have : (4 : ℝ) / (1 + (ε / 2) ^ 2) ^ 3 < 4 / (1 + 0 ^ 2) ^ 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

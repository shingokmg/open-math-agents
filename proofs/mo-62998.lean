import OMAStatements.S_mo_62998
import Mathlib

open scoped Manifold ContDiff

namespace OMA.S_mo_62998

instance subsingleton_alt {k : ℕ} : Subsingleton (Unit [⋀^Fin (k + 1)]→L[ℝ] ℝ) := by
  constructor
  intro f g
  ext v
  have hv : v = fun _ => (0 : Unit) := Subsingleton.elim _ _
  subst hv
  rw [ContinuousAlternatingMap.map_zero, ContinuousAlternatingMap.map_zero]

instance lieUnit : LieGroup 𝓘(ℝ, Unit) ∞ Unit where
  contMDiff_mul := by
    have : (fun p : Unit × Unit => p.1 * p.2) = fun _ => () := funext fun _ => rfl
    rw [this]; exact contMDiff_const
  contMDiff_inv := by
    have : (fun p : Unit => p⁻¹) = fun _ => () := funext fun _ => rfl
    rw [this]; exact contMDiff_const

end OMA.S_mo_62998

open OMA.S_mo_62998 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62998.main) := by
  intro h
  obtain ⟨α, -, hα, huniq⟩ := h Unit Unit 0 (fun _ _ => by simp) (fun u hu => (hu rfl).elim)
    (fun _ _ _ => by simp)
  obtain ⟨r, -, hr⟩ := huniq α hα
  have hex : ∀ s : ℝ, Exact (α - s • α) := by
    intro s
    refine ⟨0, ?_, ?_⟩
    · intro p
      have : inChart (0 : Form Unit Unit 2) p = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
      rw [this]; exact contDiffOn_const
    · intro p y _
      exact Subsingleton.elim _ _
  have h0 := hr 0 (hex 0)
  have h1 := hr 1 (hex 1)
  exact zero_ne_one (h0.trans h1.symm)

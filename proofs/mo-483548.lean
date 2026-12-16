import OMAStatements.S_mo_483548
import Mathlib

namespace OMA.S_mo_483548.Pf
open OMA.S_mo_483548

lemma companion_map (B : Type) [CommRing B] (f : ZMod 2 →+* B) :
    (companion (ZMod 2)).map f = companion B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [companion]

lemma companion_det_unit (A : Type) [CommRing A] : IsUnit (companion A).det := by
  rw [companion, Matrix.det_fin_two_of]; simp

lemma companion_mem (A : Type) [CommRing A] : companion A ∈ torusPoints A :=
  ⟨companion_det_unit A, rfl⟩

lemma no_diag : ∀ P : Mat₂ (ZMod 2), P.det ≠ 0 → ∀ a b : ZMod 2,
    companion (ZMod 2) * P ≠ P * !![a, 0; 0, b] := by
  unfold companion; decide

lemma shear_not_comm :
    (!![1, 1; 0, 1] : Mat₂ (ZMod 2)) * companion (ZMod 2) ≠
      companion (ZMod 2) * !![1, 1; 0, 1] := by
  unfold companion; decide

end OMA.S_mo_483548.Pf

open OMA.S_mo_483548 OMA.S_mo_483548.Pf in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483548.main) := by
  intro h
  rcases h with h1 | ⟨P, hP, h2⟩
  · have hdet : IsUnit (!![1, 1; 0, 1] : Mat₂ (ZMod 2)).det := by
      rw [Matrix.det_fin_two_of]; simp
    have hm := ((h1 (ZMod 2) (RingHom.id _) _).mpr hdet).2 (ZMod 2) (RingHom.id _)
      (companion (ZMod 2)) (companion_mem _)
    rw [RingHom.coe_id, Matrix.map_id] at hm
    exact shear_not_comm hm
  · have hc : companion (ZMod 2) ∈ centralizerPoints (ZMod 2) := by
      refine ⟨companion_det_unit _, fun B _ f Y hY => ?_⟩
      rw [companion_map]
      exact hY.2.symm
    obtain ⟨-, a, b, hab⟩ := (h2 (ZMod 2) (RingHom.id _) _).mp hc
    rw [RingHom.coe_id, Matrix.map_id] at hab
    exact no_diag P (isUnit_iff_ne_zero.mp hP) a b hab

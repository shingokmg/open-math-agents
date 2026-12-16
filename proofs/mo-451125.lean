import OMAStatements.S_mo_451125
import Mathlib

open OMA.S_mo_451125 in
/-- For `g = 1` and `w = (-1, 1)`: `w ^ 2 = 1`, but a lift must send `w` to `c • R` with
`R = !![0, -I; I, 0]` and `c ^ 2 = -1` (determinant), so its square is `-1`, not `1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451125.main) := by
  intro hmain
  obtain ⟨h, -, -, hlift⟩ := hmain 1 (by simp)
  set w : DelignePoints := (-1, 1) with hw
  obtain ⟨c, hc⟩ := hlift w
  set M : Matrix (Fin 2) (Fin 2) ℂ := (h w : Matrix (Fin 2) (Fin 2) ℂ) with hMdef
  have hR : rotationRep w = !![0, -Complex.I; Complex.I, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> (simp [rotationRep, hw]; try ring)
  have hM : M = (c : ℂ) • !![0, -Complex.I; Complex.I, 0] := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h1, Matrix.mul_one, Matrix.one_mul, hR] at hc
    exact hc
  have hdet : M.det = 1 := (h w).2
  have hww : w * w = 1 := by
    ext <;> simp [hw]
  have hsq : M * M = 1 := by
    have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ => (x : Matrix (Fin 2) (Fin 2) ℂ))
      (map_mul h w w)
    simp only [hww, map_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at this
    exact this.symm
  rw [hM, Matrix.det_fin_two] at hdet
  have h00 := congrFun (congrFun hsq 0) 0
  rw [hM] at h00
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hdet h00
  have : (1 : ℂ) = -1 := by linear_combination -(hdet + h00)
  norm_num at this

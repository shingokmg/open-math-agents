import OMAStatements.S_mo_38741
import Mathlib

namespace OMA.S_mo_38741.Proof
open OMA.S_mo_38741 Polynomial

lemma part1 (R : Type) [CommRing R] [IsDomain R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0)
    (a b : (FractionRing R)ˣ) :
    cartierEquation R (b / a) = cartierEquation R (jacobian M hM) ↔
      b / (a * jacobian M hM) ∈ regularUnits R := by
  unfold cartierEquation
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    ← inv_mem_iff]
  have : ((b / a)⁻¹ * jacobian M hM)⁻¹ = b / (a * jacobian M hM) := by
    rw [mul_inv, inv_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ac_rfl
  rw [this]

lemma part2 (R : Type) [CommRing R] [IsDomain R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0)
    (P Q : (Matrix (Fin n) (Fin n) R)ˣ) :
    ∃ h' : (P.val * M * Q.val).det ≠ 0,
      cartierEquation R (jacobian (P.val * M * Q.val) h') =
        cartierEquation R (jacobian M hM) := by
  have hP : IsUnit P.val.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  have hQ : IsUnit Q.val.det := (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
  have hdet : (P.val * M * Q.val).det = P.val.det * M.det * Q.val.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
  have h' : (P.val * M * Q.val).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero hP.ne_zero hM) hQ.ne_zero
  refine ⟨h', ?_⟩
  unfold cartierEquation
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  refine ⟨(hP.unit * hQ.unit)⁻¹, ?_⟩
  apply Units.ext
  simp only [Units.coe_map, Units.val_mul, Units.val_inv_eq_inv_val,
    jacobian, Units.val_mk0, map_mul, hdet]
  have hM' : algebraMap R (FractionRing R) M.det ≠ 0 :=
    fun h => hM (IsFractionRing.to_map_eq_zero_iff.mp h)
  have hP' : algebraMap R (FractionRing R) P.val.det ≠ 0 :=
    fun h => hP.ne_zero (IsFractionRing.to_map_eq_zero_iff.mp h)
  have hQ' : algebraMap R (FractionRing R) Q.val.det ≠ 0 :=
    fun h => hQ.ne_zero (IsFractionRing.to_map_eq_zero_iff.mp h)
  have key : ((hP.unit * hQ.unit)⁻¹ : Rˣ).val * (P.val.det * Q.val.det) = 1 := by
    have e : ((hP.unit * hQ.unit : Rˣ) : R) = P.val.det * Q.val.det := by simp
    rw [← e, Units.inv_mul]
  have key2 := congrArg (algebraMap R (FractionRing R)) key
  simp only [map_mul, map_one] at key2
  field_simp
  linear_combination key2

lemma part3 :
    cartierEquation ℚ[X] (affineLineCoordinate / 1) ≠
      cartierEquation ℚ[X]
        (jacobian (1 : Matrix (Fin 1) (Fin 1) ℚ[X]) (by simp)) := by
  unfold cartierEquation
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, Ne, QuotientGroup.eq]
  rintro ⟨u, hu⟩
  have h := congrArg Units.val hu
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_mul, Units.val_inv_eq_inv_val,
    jacobian, Units.val_mk0, affineLineCoordinate, div_one, Matrix.det_one, map_one,
    mul_one, RingHom.toMonoidHom_eq_coe] at h
  have hX : algebraMap ℚ[X] (FractionRing ℚ[X]) X ≠ 0 :=
    fun h => X_ne_zero (IsFractionRing.to_map_eq_zero_iff.mp h)
  have h2 : algebraMap ℚ[X] (FractionRing ℚ[X]) (u.val * X) = 1 := by
    rw [map_mul, h]; field_simp
  rw [← map_one (algebraMap ℚ[X] (FractionRing ℚ[X]))] at h2
  have h3 := IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]) h2
  exact not_isUnit_X (IsUnit.of_mul_eq_one (u.val) ((mul_comm _ _).trans h3))

end OMA.S_mo_38741.Proof

theorem OMA.solution : type_of% @OMA.S_mo_38741.main :=
  ⟨OMA.S_mo_38741.Proof.part1, OMA.S_mo_38741.Proof.part2, OMA.S_mo_38741.Proof.part3⟩

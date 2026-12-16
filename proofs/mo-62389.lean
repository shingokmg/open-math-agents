import OMAStatements.S_mo_62389
import Mathlib

namespace OMA.S_mo_62389.Disproof

/-- The quaternion `i`. -/
def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
/-- The quaternion `j`. -/
def qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩

lemma qi_re : qi.re = 0 := rfl
lemma qi_imI : qi.imI = 1 := rfl
lemma qi_imJ : qi.imJ = 0 := rfl
lemma qi_imK : qi.imK = 0 := rfl
lemma qj_re : qj.re = 0 := rfl
lemma qj_imI : qj.imI = 0 := rfl
lemma qj_imJ : qj.imJ = 1 := rfl
lemma qj_imK : qj.imK = 0 := rfl

lemma qi_mem : qi ∈ unitary (Quaternion ℝ) := by
  rw [Unitary.mem_iff]
  constructor <;> ext <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      qi_re, qi_imI, qi_imJ, qi_imK] <;> rfl

lemma qj_mem : qj ∈ unitary (Quaternion ℝ) := by
  rw [Unitary.mem_iff]
  constructor <;> ext <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      qj_re, qj_imI, qj_imJ, qj_imK] <;> rfl

noncomputable def u : SU2 := ⟨qi, qi_mem⟩
noncomputable def w : SU2 := ⟨qj, qj_mem⟩

/-- Abelianization of the `(0,1)` filling: both meridians go to `1`. -/
def φ : FillingGroup 0 1 →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    simp only [fillingRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    apply Multiplicative.toAdd.injective
    rcases hr with rfl | rfl <;>
      simp [knotRelator, longitudeWord, meridianWord, secondWord])

noncomputable def ρ : FillingGroup 0 1 →* SU2 := (zpowersHom SU2 u).comp φ

noncomputable def c (g : FillingGroup 0 1) : Quaternion ℝ := ((φ g).toAdd : ℝ) • qi

lemma adjoint_fix (g : FillingGroup 0 1) (r : ℝ) : adjoint (ρ g) (r • qi) = r • qi := by
  have hc : ρ g * u = u * ρ g := by
    simp only [ρ, MonoidHom.comp_apply, zpowersHom_apply]
    exact ((Commute.refl u).zpow_left _).eq
  have hc' : ((ρ g : SU2) : Quaternion ℝ) * qi = qi * (ρ g : SU2) := congrArg Subtype.val hc
  have hinv : ((ρ g : SU2) : Quaternion ℝ) * ((ρ g)⁻¹ : SU2) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  simp only [adjoint, mul_smul_comm, smul_mul_assoc, hc', mul_assoc, hinv, mul_one]

end OMA.S_mo_62389.Disproof

open OMA.S_mo_62389 OMA.S_mo_62389.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62389.main) := by
  intro h
  have hφμ : φ (PresentedGroup.of false) = Multiplicative.ofAdd 1 := PresentedGroup.toGroup.of _
  have hρμ : ρ (PresentedGroup.of false) = u := by
    simp [ρ, hφμ]
  obtain ⟨v, -, hv⟩ := h 0 1 (isCoprime_zero_left.mpr isUnit_one) ρ
    ⟨PresentedGroup.of false, w, by
      rw [hρμ]
      intro he
      have := congrArg (fun x : SU2 => ((x : Quaternion ℝ)).imK) he
      simp [u, w, Quaternion.imK_mul, qi_re, qi_imI, qi_imJ, qi_imK,
        qj_re, qj_imI, qj_imJ, qj_imK] at this
      norm_num at this⟩
    c (fun g => by simp [c, qi_re])
    (fun g k => by
      simp only [c]
      rw [adjoint_fix]
      simp only [map_mul, toAdd_mul, Int.cast_add, add_smul])
  have hcμ : c (PresentedGroup.of false) = qi := by simp [c, hφμ]
  have hv := hv (PresentedGroup.of false)
  rw [hcμ, hρμ] at hv
  have hu : ((u⁻¹ : SU2) : Quaternion ℝ) = qi⁻¹ := Unitary.coe_inv u
  have hqi : qi⁻¹ = -qi := by
    have h1 : qi * qi = -1 := by
      ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        qi_re, qi_imI, qi_imJ, qi_imK] <;> rfl
    rw [inv_eq_of_mul_eq_one_right (a := qi) (b := -qi) (by rw [mul_neg, h1, neg_neg])]
  have := congrArg (fun x : Quaternion ℝ => x.imI) hv
  simp only [adjoint, hu, hqi] at this
  simp [u, Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    qi_re, qi_imI, qi_imJ, qi_imK] at this

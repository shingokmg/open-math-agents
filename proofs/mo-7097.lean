import OMAStatements.S_mo_7097

-- Disproof of mo-7097
-- Credit: @shingokmg
-- Method: G = S₃ (discrete, compact), H = A₃ ≅ ℤ/3, n = 1, ρ = a faithful character of A₃ acting by a
-- primitive cube root of unity. Linear isometries of ℂ¹ commute, so any π : S₃ → U(ℂ¹) kills commutators;
-- every element of A₃ is a commutator in S₃, so π restricted to A₃ is trivial and cannot be unitarily
-- equivalent to ρ. (The restriction only contains, not equals, every representation of H.)

namespace OMA.P_mo_7097

open OMA.S_mo_7097

abbrev E1 := EuclideanSpace ℂ (Fin 1)

/-- Scalar multiplication by a unit complex number, as a linear isometry of ℂ¹. -/
noncomputable def scal (z : Circle) : E1 ≃ₗᵢ[ℂ] E1 :=
  { LinearEquiv.smulOfUnit (Circle.toUnits z) with
    norm_map' := fun v => by
      show ‖((Circle.toUnits z : ℂˣ) : ℂ) • v‖ = ‖v‖
      rw [norm_smul]; simp [Circle.norm_coe] }

noncomputable def scalHom : Circle →* (E1 ≃ₗᵢ[ℂ] E1) where
  toFun := scal
  map_one' := by ext v i; simp [scal, LinearEquiv.smulOfUnit]
  map_mul' z w := by ext v i; simp [scal, LinearEquiv.smulOfUnit, mul_smul]; ring

lemma scal_apply (z : Circle) (v : E1) : scal z v = (z : ℂ) • v := rfl

lemma lin_apply (f : E1 ≃ₗᵢ[ℂ] E1) (v : E1) : (f v) 0 = v 0 * (f (EuclideanSpace.single 0 1)) 0 := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 := by
    ext i; fin_cases i; simp
  conv_lhs => rw [hv]
  rw [map_smul]; simp

lemma comm1 (f g : E1 ≃ₗᵢ[ℂ] E1) : f * g = g * f := by
  ext v i
  fin_cases i
  show (f (g v)) 0 = (g (f v)) 0
  rw [lin_apply f (g v), lin_apply g v, lin_apply g (f v), lin_apply f v]
  ring

lemma commutators0 : ∀ h : Equiv.Perm (Fin 3), Equiv.Perm.sign h = 1 →
    ∃ a b : Equiv.Perm (Fin 3), h = a * b * a⁻¹ * b⁻¹ := by decide

lemma commutators (h : Equiv.Perm (Fin 3)) (hh : h ∈ alternatingGroup (Fin 3)) :
    ∃ a b : Equiv.Perm (Fin 3), h = a * b * a⁻¹ * b⁻¹ :=
  commutators0 h (Equiv.Perm.mem_alternatingGroup.mp hh)

lemma card3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

noncomputable def isoA3 : alternatingGroup (Fin 3) ≃* Multiplicative (ZMod 3) :=
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  mulEquivOfPrimeCardEq card3 (by simp)

noncomputable def rho : alternatingGroup (Fin 3) →* (E1 ≃ₗᵢ[ℂ] E1) :=
  scalHom.comp ((ZMod.toCircle (N := 3)).toMonoidHom.comp isoA3.toMonoidHom)

end OMA.P_mo_7097

open OMA.S_mo_7097 OMA.P_mo_7097 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_7097.main) := by
  intro h
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  obtain ⟨π, -, U, hU⟩ := h (Equiv.Perm (Fin 3)) (alternatingGroup (Fin 3)) 1 rho
  set h0 : alternatingGroup (Fin 3) := isoA3.symm (Multiplicative.ofAdd 1)
  have hπ : π h0 = 1 := by
    obtain ⟨a, b, hab⟩ := commutators h0.1 h0.2
    rw [hab, map_mul, map_mul, map_mul, map_inv, map_inv, comm1 (π a) (π b)]
    group
  have hz : (ZMod.toCircle (1 : ZMod 3)) ≠ 1 := by
    intro e
    have := ZMod.injective_toCircle (N := 3) (e.trans (ZMod.toCircle.map_zero_eq_one).symm)
    exact absurd this (by decide)
  apply hz
  have key := hU h0 (U.symm (EuclideanSpace.single 0 1))
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, hπ,
    LinearIsometryEquiv.coe_one, id_eq, LinearIsometryEquiv.apply_symm_apply] at key
  have k0 := congrArg (fun v : E1 => v 0) key
  simp only [rho, h0, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, scalHom, MonoidHom.coe_mk, OneHom.coe_mk, scal_apply] at k0
  simp at k0
  exact Subtype.ext (by simpa using k0.symm)


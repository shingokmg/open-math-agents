import OMAStatements.S_mo_281435
import Mathlib

namespace OMA.S_mo_281435

abbrev kk := RatFunc (ZMod 2)

noncomputable abbrev pp : Polynomial kk := Polynomial.X ^ 2 - Polynomial.C RatFunc.X

lemma pp_natDegree : pp.natDegree = 2 := by
  unfold pp; compute_degree!

lemma pp_ne_zero : pp ≠ 0 := by
  intro h; have := pp_natDegree; rw [h] at this; simp at this

lemma not_sq (s : kk) : s ^ 2 ≠ RatFunc.X := by
  intro h
  have hs : s ≠ 0 := by rintro rfl; simp at h; exact RatFunc.X_ne_zero h.symm
  have := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul hs hs, RatFunc.intDegree_X] at this
  omega

lemma pp_irr : Irreducible pp := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [pp_natDegree]; decide
  · intro x hx
    simp [pp, Polynomial.IsRoot, sub_eq_zero] at hx
    exact not_sq x hx

instance : Fact (Irreducible pp) := ⟨pp_irr⟩

abbrev AA := AdjoinRoot pp

noncomputable abbrev pb : PowerBasis kk AA := AdjoinRoot.powerBasis pp_ne_zero

lemma pb_dim : pb.dim = 2 := by
  rw [AdjoinRoot.powerBasis_dim]; exact pp_natDegree

instance : FiniteDimensional kk AA := pb.finite

noncomputable def c (i : ℕ) (hi : i < 2) : AA →ₗ[kk] kk :=
  pb.basis.coord ⟨i, by rw [pb_dim]; exact hi⟩

lemma c_pow (i j : ℕ) (hi : i < 2) (hj : j < 2) :
    c i hi ((AdjoinRoot.root pp) ^ j) = if i = j then 1 else 0 := by
  have : (AdjoinRoot.root pp) ^ j = pb.basis ⟨j, by rw [pb_dim]; exact hj⟩ := by
    rw [PowerBasis.coe_basis]; rfl
  rw [this, c, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (by intro e; exact h (by simpa using congrArg Fin.val e.symm)), if_neg h]

lemma frob : HasFrobeniusForm kk AA := by
  refine ⟨c 0 (by norm_num), fun a ha => ?_⟩
  by_contra hne
  have := ha a⁻¹
  rw [mul_inv_cancel₀ hne] at this
  have h1 := c_pow 0 0 (by norm_num) (by norm_num)
  simp only [pow_zero] at h1
  rw [h1] at this; simp at this

end OMA.S_mo_281435

open OMA.S_mo_281435 in
open scoped TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281435.main) := by
  intro h
  have H := h kk AA AA frob frob
  have hbot : (⊥ : Ideal AA).jacobson = ⊥ := Ideal.jacobson_eq_self_of_isMaximal
  rw [hbot, Ideal.map_bot, Ideal.map_bot, sup_bot_eq] at H
  set x : AA := AdjoinRoot.root pp with hxdef
  set z : AA ⊗[kk] AA := x ⊗ₜ 1 - 1 ⊗ₜ x
  have hx2 : x ^ 2 = algebraMap kk AA RatFunc.X := by
    have := AdjoinRoot.eval₂_root pp
    simp [pp, sub_eq_zero] at this
    simpa [x] using this
  have h2 : (2 : kk) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) kk) 2]
    rw [show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  have hz2 : z ^ 2 = 0 := by
    have e1 : (x ⊗ₜ[kk] (1:AA)) ^ 2 = algebraMap kk _ RatFunc.X := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, hx2]; rfl
    have e2 : ((1:AA) ⊗ₜ[kk] x) ^ 2 = algebraMap kk _ RatFunc.X := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, hx2, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have e3 : (2 : AA ⊗[kk] AA) = 0 := by
      rw [← map_ofNat (algebraMap kk (AA ⊗[kk] AA)) 2, h2, map_zero]
    have : z ^ 2 = (x ⊗ₜ[kk] (1:AA)) ^ 2 + ((1:AA) ⊗ₜ[kk] x) ^ 2
        - 2 * ((x ⊗ₜ[kk] (1:AA)) * ((1:AA) ⊗ₜ[kk] x)) := by
      simp only [z]; ring
    rw [this, e1, e2, e3]; ring_nf
    rw [e3, mul_zero]
  have hzmem : z ∈ (⊥ : Ideal (AA ⊗[kk] AA)).jacobson :=
    Ideal.radical_le_jacobson ⟨2, by rw [hz2]; exact Submodule.zero_mem _⟩
  rw [H, Ideal.mem_bot] at hzmem
  let f : AA ⊗[kk] AA →ₗ[kk] kk :=
    TensorProduct.lift ((LinearMap.mul kk kk).compl₁₂ (c 0 (by norm_num)) (c 1 (by norm_num)))
  have hf := congrArg f hzmem
  have a1 := c_pow 0 1 (by norm_num) (by norm_num)
  have a0 := c_pow 1 0 (by norm_num) (by norm_num)
  have b0 := c_pow 0 0 (by norm_num) (by norm_num)
  have b1 := c_pow 1 1 (by norm_num) (by norm_num)
  simp only [pow_one, pow_zero] at a1 a0 b0 b1
  simp [f, z, map_sub, TensorProduct.lift.tmul, a0, b0] at hf
  simp at b1
  rw [hxdef, b1] at hf
  exact one_ne_zero hf

import OMAStatements.S_mo_446272
import Mathlib

namespace OMA.S_mo_446272.Disproof

open MvPolynomial

noncomputable section

def u : Matrix.unitaryGroup (Fin 1) ℂ := -1

lemma u_val : (u : Matrix (Fin 1) (Fin 1) ℂ) = -1 := rfl

lemma u_mul : u * u = 1 := Subtype.ext (by simp [u_val])

def G : Subgroup (Matrix.unitaryGroup (Fin 1) ℂ) where
  carrier := {1, u}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [u_mul]
  one_mem' := by simp
  inv_mem' := by
    rintro a (rfl | rfl)
    · simp
    · right; exact inv_eq_of_mul_eq_one_right u_mul

instance : Finite G := by
  change Finite (({1, u} : Set (Matrix.unitaryGroup (Fin 1) ℂ)))
  infer_instance

lemma pb_one : pullbackPoly (1 : Matrix.unitaryGroup (Fin 1) ℂ) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  simp [pullbackPoly]

lemma pb_u : pullbackPoly u = aeval (fun _ : Fin 1 => -X 0) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  simp [pullbackPoly, u_val]

lemma mem_iff (p : MvPolynomial (Fin 1) ℂ) :
    p ∈ quotientAlgebra G ↔ pullbackPoly u p = p := by
  constructor
  · intro h; exact h u (Or.inr rfl)
  · rintro h g (rfl | rfl)
    · simp [pb_one]
    · exact h

lemma pb_expand : (pullbackPoly u).comp (expand 2) = expand 2 := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  simp [pb_u]

abbrev Uq := uniqueAlgEquiv ℂ (Fin 1)

lemma U_pb (p : MvPolynomial (Fin 1) ℂ) :
    Uq (pullbackPoly u p) = Polynomial.aeval (-Polynomial.X) (Uq p) := by
  have : (Uq.toAlgHom.comp (pullbackPoly u)) =
      (Polynomial.aeval (-Polynomial.X)).comp Uq.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [pb_u]
  exact congrArg (fun φ => φ p) this

lemma U_expand (q : MvPolynomial (Fin 1) ℂ) :
    Uq (expand 2 q) = Polynomial.expand ℂ 2 (Uq q) := by
  have : (Uq.toAlgHom.comp (expand 2)) =
      (Polynomial.expand ℂ 2).comp Uq.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact congrArg (fun φ => φ q) this

lemma coeff_neg (f : Polynomial ℂ) (n : ℕ) :
    (Polynomial.aeval (-Polynomial.X) f).coeff n = (-1) ^ n * f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, neg_pow, Polynomial.algebraMap_eq]
    rw [show ((-1 : Polynomial ℂ) ^ k) = Polynomial.C ((-1) ^ k) by simp]
    rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

def φ : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] quotientAlgebra G :=
  (expand 2).codRestrict (quotientAlgebra G) (fun q => by
    rw [mem_iff]
    exact congrArg (fun ψ => ψ q) pb_expand)

lemma φ_bij : Function.Bijective φ := by
  constructor
  · intro a b h
    have : expand 2 a = expand 2 b := congrArg Subtype.val h
    exact expand_injective (by norm_num) this
  · rintro ⟨p, hp⟩
    rw [mem_iff] at hp
    set f := Uq p with hf
    have hodd : ∀ n, ¬ 2 ∣ n → f.coeff n = 0 := by
      intro n hn
      have h1 := congrArg (fun g => Polynomial.coeff g n) (U_pb p)
      simp only [hp, coeff_neg] at h1
      have : Odd n := Nat.odd_iff.mpr (by omega)
      rw [this.neg_one_pow] at h1
      rw [← hf] at h1
      linear_combination h1 / 2
    refine ⟨Uq.symm (Polynomial.contract 2 f), ?_⟩
    apply Subtype.ext
    change expand 2 (Uq.symm (Polynomial.contract 2 f)) = p
    apply Uq.injective
    rw [U_expand, AlgEquiv.apply_symm_apply, ← hf]
    ext n
    rw [Polynomial.coeff_expand (by norm_num), Polynomial.coeff_contract (by norm_num)]
    split_ifs with h
    · rw [Nat.div_mul_cancel h]
    · exact (hodd n h).symm

instance : Algebra.Smooth ℂ (MvPolynomial (Fin 1) ℂ) := ⟨inferInstance, inferInstance⟩

lemma smooth : Algebra.Smooth ℂ (quotientAlgebra G) :=
  Algebra.Smooth.of_equiv (AlgEquiv.ofBijective φ φ_bij)

lemma free : ∀ g ∈ G, ∀ v : Fin 1 → ℂ, v ≠ 0 → g.val.mulVec v = v → g = 1 := by
  rintro g (rfl | rfl) v hv h
  · rfl
  · exfalso
    apply hv
    funext i
    have := congrFun h i
    simp [u_val, Matrix.neg_mulVec] at this
    simp only [Pi.zero_apply]; linear_combination -this / 2

end

end OMA.S_mo_446272.Disproof

open OMA.S_mo_446272.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446272.main) := by
  intro h
  have := h 1 G inferInstance free (Or.inl smooth) u (Or.inr rfl)
  rw [u_val, Matrix.det_unique] at this
  norm_num at this

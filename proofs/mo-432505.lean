import OMAStatements.S_mo_432505
import Mathlib

namespace OMA.S_mo_432505.Pf
open OMA.S_mo_432505 Polynomial

noncomputable def r : Fin 5 → ℂ := fun i => ((i : ℕ) : ℂ) + 2
noncomputable def s : Fin 5 → ℂ := fun i => 1 - r i

noncomputable def σ : ℂ[X] →ₐ[ℂ] ℂ[X] := aeval (1 - X)

lemma σσ (p : ℂ[X]) : σ (σ p) = p := by
  have : σ.comp σ = AlgHom.id ℂ ℂ[X] := by
    apply Polynomial.algHom_ext
    simp [σ]
  exact congrArg (fun φ : ℂ[X] →ₐ[ℂ] ℂ[X] => φ p) this

lemma σC (c : ℂ) (p : ℂ[X]) : σ (C c * p) = C c * σ p := by
  simp [σ, map_mul]

lemma key_r : σ (branchPolynomial r) = -branchPolynomial s := by
  have h1 : ∀ i, σ (X - C (r i)) = -(X - C (s i)) := by
    intro i
    simp only [σ, map_sub, aeval_X, aeval_C, algebraMap_eq, s, C_1]
    ring
  simp only [branchPolynomial, map_mul, map_prod, h1, Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin]
  simp only [σ, map_sub, aeval_X, map_one]
  ring

lemma key_s : σ (branchPolynomial s) = -branchPolynomial r := by
  have := congrArg σ key_r
  rw [σσ, map_neg] at this
  rw [this, neg_neg]

/-- Twisted ring map `⟨a, b⟩ ↦ ⟨σ a, c • σ b⟩`. -/
noncomputable def tw (D D' : ℂ[X]) (h : σ D = -D') (c : ℂ) (hc : C c * C c = -1) :
    QuadraticAlgebra ℂ[X] D 0 →+* QuadraticAlgebra ℂ[X] D' 0 where
  toFun z := ⟨σ z.re, C c * σ z.im⟩
  map_one' := by
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by refine QuadraticAlgebra.ext ?_ ?_ <;> simp
  map_add' z w := by refine QuadraticAlgebra.ext ?_ ?_ <;> simp [map_add, mul_add]
  map_mul' z w := by
    refine QuadraticAlgebra.ext ?_ ?_
    · show σ (z.re * w.re + D * z.im * w.im) =
        σ z.re * σ w.re + D' * (C c * σ z.im) * (C c * σ w.im)
      simp only [map_add, map_mul]
      linear_combination (σ z.im * σ w.im) * h - (D' * σ z.im * σ w.im) * hc
    · show C c * σ (z.re * w.im + z.im * w.re + 0 * z.im * w.im) =
        σ z.re * (C c * σ w.im) + C c * σ z.im * σ w.re + 0 * (C c * σ z.im) * (C c * σ w.im)
      simp only [map_add, map_mul, zero_mul, add_zero]
      ring

lemma tw_tw (D D' : ℂ[X]) (h : σ D = -D') (h' : σ D' = -D) (c c' : ℂ)
    (hc : C c * C c = -1) (hc' : C c' * C c' = -1) (hcc : c' * c = 1)
    (z : QuadraticAlgebra ℂ[X] D 0) : tw D' D h' c' hc' (tw D D' h c hc z) = z := by
  refine QuadraticAlgebra.ext ?_ ?_
  · show σ (σ z.re) = z.re
    exact σσ _
  · show C c' * σ (C c * σ z.im) = z.im
    rw [σC, σσ, ← mul_assoc, ← C_mul, hcc, C_1, one_mul]

lemma hI : C Complex.I * C Complex.I = (-1 : ℂ[X]) := by
  rw [← C_mul, Complex.I_mul_I, C_neg, C_1]

lemma hI' : C (-Complex.I) * C (-Complex.I) = (-1 : ℂ[X]) := by
  rw [← C_mul, neg_mul_neg, Complex.I_mul_I, C_neg, C_1]

noncomputable def e : CurveRing r ≃+* CurveRing s :=
  { tw _ _ key_r Complex.I hI with
    invFun := tw _ _ key_s (-Complex.I) hI'
    left_inv := fun z => tw_tw _ _ key_r key_s _ _ hI hI' (by rw [neg_mul, Complex.I_mul_I, neg_neg]) z
    right_inv := fun z => tw_tw _ _ key_s key_r _ _ hI' hI (by rw [mul_neg, Complex.I_mul_I, neg_neg]) z }

noncomputable def F : CurveField r ≃+* CurveField s :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors (CurveRing r))
    (T := nonZeroDivisors (CurveRing s)) (FractionRing (CurveRing r))
    (FractionRing (CurveRing s)) e
    (show (nonZeroDivisors (CurveRing r)).map e.toMonoidHom = nonZeroDivisors (CurveRing s) from
      MulEquivClass.map_nonZeroDivisors e)

noncomputable def Falg : CurveField r ≃ₐ[ℂ] CurveField s :=
  AlgEquiv.ofRingEquiv (f := F) (fun x => by
    show F (algebraMap (CurveRing r) _ (algebraMap ℂ (CurveRing r) x)) =
      algebraMap (CurveRing s) _ (algebraMap ℂ (CurveRing s) x)
    rw [F, IsLocalization.ringEquivOfRingEquiv_eq]
    congr 1
    refine QuadraticAlgebra.ext ?_ ?_
    · show σ (algebraMap ℂ ℂ[X] x) = algebraMap ℂ ℂ[X] x
      exact σ.commutes x
    · show C Complex.I * σ 0 = 0
      simp)

end OMA.S_mo_432505.Pf

open OMA.S_mo_432505 OMA.S_mo_432505.Pf in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432505.main) := by
  intro h
  have hr : Function.Injective r := by
    intro i j hij
    have : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := add_right_cancel hij
    exact Fin.ext (by exact_mod_cast this)
  have hs : Function.Injective s := by
    intro i j hij
    exact hr (by simpa [s] using hij)
  have hre : ∀ i, (r i).re = (i : ℕ) + 2 := by intro i; simp [r]
  have hr0 : ∀ i, r i ≠ 0 := by
    intro i hi; have := hre i; rw [hi, Complex.zero_re] at this
    linarith [(Nat.cast_nonneg (i : ℕ) : (0:ℝ) ≤ _)]
  have hr1 : ∀ i, r i ≠ 1 := by
    intro i hi; have := hre i; rw [hi, Complex.one_re] at this
    linarith [(Nat.cast_nonneg (i : ℕ) : (0:ℝ) ≤ _)]
  have := h (n := 5) (m := 5) le_rfl le_rfl r s hr hs hr0 hr1
    (by intro i hi; exact hr1 i (by simp only [s, sub_eq_zero] at hi; exact hi.symm))
    (by intro i hi; exact hr0 i (by simp only [s, sub_eq_self] at hi; exact hi))
    ⟨Falg⟩
  have h2 : (2 : ℂ) ∈ Set.range r := ⟨0, by simp [r]⟩
  rw [this] at h2
  obtain ⟨i, hi⟩ := h2
  have := congrArg Complex.re hi
  simp only [s, Complex.sub_re, Complex.one_re, hre, Complex.re_ofNat] at this
  linarith [(Nat.cast_nonneg (i : ℕ) : (0:ℝ) ≤ _)]

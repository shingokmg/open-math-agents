import OMAStatements.S_mo_401060
import Mathlib

namespace OMA.S_mo_401060.Pf
open OMA.S_mo_401060

lemma includeFinite_apply (y : FiniteParticles) (m : ℕ) :
    (includeFinite y : ℕ → ℂ) m = y m := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single n c =>
    simp only [includeFinite, Finsupp.linearCombination_single]
    rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Finsupp.single_apply]
    by_cases h : n = m
    · subst h; simp
    · simp [h, Ne.symm h]

noncomputable def v : Fock :=
  ⟨fun n => ((1 / 2 : ℂ)) ^ n, by
    refine memℓp_gen ?_
    have : (2 : ENNReal).toReal = 2 := by norm_num
    simp only [this, norm_pow, norm_div, norm_one, Complex.norm_ofNat]
    have h : Summable (fun n : ℕ => ((1 / 4 : ℝ)) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine h.congr fun n => ?_
    rw [Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
    norm_num⟩

lemma partA : ¬ everyBoundedOperatorGenerated := by
  intro h
  let e0 : Fock := lp.single 2 0 1
  let A : Fock →L[ℂ] Fock := (innerSL ℂ e0).smulRight v
  obtain ⟨P, -, hP⟩ := h A
  have h1 := hP (Finsupp.single 0 1)
  have hi : includeFinite (Finsupp.single 0 1) = e0 := by
    simp [includeFinite, e0]
  rw [hi] at h1
  have hee : inner ℂ e0 e0 = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [e0, lp.norm_single]
  have hA : A e0 = v := by
    show inner ℂ e0 e0 • v = v
    rw [hee, one_smul]
  rw [hA] at h1
  set y := P (Finsupp.single 0 1)
  let m := y.support.sup id + 1
  have hm : m ∉ y.support := fun hm =>
    Nat.not_succ_le_self _ (Finset.le_sup (f := id) hm)
  have hy : y m = 0 := Finsupp.notMem_support_iff.mp hm
  have := congrArg (fun z : Fock => (z : ℕ → ℂ) m) h1
  simp only [includeFinite_apply, hy] at this
  simp [v] at this

lemma partB : ¬ forwardEvolutionByHeisenbergCreation := by
  intro h
  have h1 := h 1 1 [1]
  simp only [List.length_singleton, List.prod_singleton, List.foldr_cons, List.foldr_nil,
    Nat.factorial_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul,
    heisenbergCreate, LinearMap.comp_apply, evolve, create,
    Finsupp.linearCombination_single] at h1
  have h2 := congrArg (fun z : FiniteParticles => z 1) h1
  simp at h2
  have h3 : Complex.exp (-Complex.I) = Complex.exp Complex.I := by
    simpa [Complex.exp_neg, mul_comm] using h2
  have h4 := congrArg Complex.im h3
  rw [Complex.exp_im, Complex.exp_im] at h4
  simp at h4
  have := Real.sin_pos_of_pos_of_lt_pi (x := 1) one_pos (by linarith [Real.pi_gt_three])
  linarith

end OMA.S_mo_401060.Pf

theorem OMA.solution : type_of% @OMA.S_mo_401060.main :=
  ⟨OMA.S_mo_401060.Pf.partA, OMA.S_mo_401060.Pf.partB⟩

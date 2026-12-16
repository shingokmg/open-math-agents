import OMAStatements.S_mo_461286
import Mathlib

namespace OMA.S_mo_461286.Disproof

open Filter Topology

/-- The trivial Hecke character with norm exponent `e`. -/
noncomputable def chi (e : ℂ) : HeckeCharacter :=
  ⟨1, one_pos, 1, DirichletCharacter.isPrimitive_one_level_one, e⟩

/-- Any higher-rank data will do. -/
def D0 : HigherRankData := ⟨fun _ => PUnit, fun _ x => x, fun _ _ => True, fun _ _ _ => 0⟩

lemma zeta_meromorphicAt_one : MeromorphicAt riemannZeta 1 := by
  let G := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1
  have hG : AnalyticAt ℂ G 1 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 1 := ht
      have hev : G =ᶠ[𝓝 t] fun s ↦ (s - 1) * riemannZeta s := by
        filter_upwards [isOpen_ne.mem_nhds ht'] with u hu
        simp [G, Function.update_of_ne hu]
      exact (((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta ht'))).congr_of_eventuallyEq hev
    · simpa only [G, continuousAt_update_same] using riemannZeta_residue_one
  refine ⟨2, ?_⟩
  have h2 : AnalyticAt ℂ (fun z => (z - 1) * G z) 1 :=
    (analyticAt_id.sub analyticAt_const).mul hG
  refine h2.congr (Eventually.of_forall fun z => ?_)
  rcases eq_or_ne z 1 with rfl | hz
  · simp
  · simp [G, Function.update_of_ne hz, smul_eq_mul]; ring

lemma zeta_meromorphic : MeromorphicOn riemannZeta Set.univ := by
  intro s _
  rcases eq_or_ne s 1 with rfl | hs
  · exact zeta_meromorphicAt_one
  · have hd : DifferentiableOn ℂ riemannZeta {z | z ≠ 1} :=
      fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact (hd.analyticAt (isOpen_ne.mem_nhds hs)).meromorphicAt

lemma zeta_not_analytic : ¬ AnalyticAt ℂ riemannZeta 1 := by
  intro h
  have hc : Tendsto riemannZeta (𝓝[≠] 1) (𝓝 (riemannZeta 1)) :=
    h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 ((1 - 1) * riemannZeta 1)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).mul hc
  have := tendsto_nhds_unique h0 riemannZeta_residue_one
  simp at this

lemma chi_char (e : ℂ) (n : ℕ) : (chi e).character n = 1 :=
  show (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 from MulChar.one_apply (isUnit_of_subsingleton _)

lemma chi_exp (e : ℂ) : (chi e).exponent = e := rfl

lemma factor_eq (p : Nat.Primes) (s : ℂ) :
    localFactor D0 (n := 0) (m := 0) (chi 1) (chi (-1)) p s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  show (∏ _i : Fin 1, ∏ _j : Fin 1, (1 - (chi 1).character (p : ℕ) * (p : ℂ) ^ (-(chi 1).exponent) *
    ((chi (-1)).character (p : ℕ) * (p : ℂ) ^ (-(chi (-1)).exponent)) * (p : ℂ) ^ (-s)))⁻¹ = _
  rw [chi_char, chi_char, chi_exp, chi_exp, neg_neg, Complex.cpow_one, Complex.cpow_neg_one,
    one_mul, one_mul, inv_mul_cancel₀ hp, one_mul]
  simp

end OMA.S_mo_461286.Disproof

open OMA.S_mo_461286 OMA.S_mo_461286.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461286.main) := by
  intro h
  have hc := h D0 (n := 0) (m := 0) (chi 1) (chi (-1)) ?_ ∅ ?_ riemannZeta ?_ 1 (by simp)
  · exact zeta_not_analytic hc
  · intro hmn t heq
    cases hmn
    have := congrArg HeckeCharacter.exponent heq
    simp [chi, twist] at this
    have := congrArg Complex.re this
    simp at this
    norm_num at this
  · intro p _
    have hp1 : ¬ (p : ℕ) ∣ 1 := fun hd => p.prop.one_lt.ne' (Nat.dvd_one.mp hd)
    exact ⟨hp1, hp1⟩
  · refine ⟨zeta_meromorphic, 1, fun s hs => ?_⟩
    have hP := riemannZeta_eulerProduct_hasProd hs
    rw [← (Equiv.subtypeUnivEquiv (p := fun p : Nat.Primes => p ∉ (∅ : Finset Nat.Primes))
      (fun p => Finset.notMem_empty p)).hasProd_iff] at hP
    convert hP using 1
    funext p
    simp only [Function.comp_apply]
    rw [factor_eq]
    rfl

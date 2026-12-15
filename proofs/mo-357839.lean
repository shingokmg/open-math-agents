import OMAStatements.S_mo_357839
import Mathlib

namespace OMA.S_mo_357839.Disproof

open OMA.S_mo_357839
open scoped ContDiff NNReal

abbrev U : Set (Coord 0) := Set.univ

lemma ext_const (f : U → ℝ) : extendByZero f = fun _ => f ⟨0, trivial⟩ := by
  funext x
  simp only [extendByZero, Set.mem_univ, dite_true]
  congr 1
  exact Subsingleton.elim _ _

lemma hsm (f : U → ℝ) : ContDiffOn ℝ ∞ (extendByZero f) U := by
  rw [ext_const]; exact contDiffOn_const

lemma cmm_zero {j : ℕ} (hj : 1 ≤ j)
    (φ : ContinuousMultilinearMap ℝ (fun _ : Fin j => Coord 0) ℝ) : φ = 0 := by
  ext m
  exact φ.map_coord_zero ⟨0, hj⟩ (Subsingleton.elim _ _)

lemma deriv_norm (j : ℕ) (f : U → ℝ) (x : U) :
    ‖derivative j f x‖ = if j = 0 then ‖f x‖ else 0 := by
  split_ifs with h
  · subst h
    simp only [derivative, norm_iteratedFDerivWithin_zero, extendByZero, Set.mem_univ,
      dite_true]
  · rw [cmm_zero (by omega) (derivative j f x), norm_zero]

lemma holder (C α : ℝ≥0) {E : Type} [PseudoEMetricSpace E] (g : U → E) : HolderWith C α g := by
  intro x y
  rw [Subsingleton.elim x y, edist_self]
  exact bot_le

noncomputable def vals : ℝ →ₗ[ℝ] (U → ℝ) where
  toFun r := fun _ => r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def SS (k : ℕ) : HolderSpace U k 1 where
  carrier := ℝ
  values := vals
  values_injective := fun a b h => congrFun h ⟨0, trivial⟩
  values_range := by
    intro f
    constructor
    · rintro -
      exact ⟨by rw [ext_const]; exact contDiffOn_const, ⟨0, holder _ _ _⟩⟩
    · intro _
      refine ⟨f ⟨0, trivial⟩, funext fun x => ?_⟩
      show f ⟨0, trivial⟩ = f x
      exact congrArg f (Subsingleton.elim _ _)
  norm_le_iff := by
    intro u C
    refine ⟨fun h => ⟨fun j _ x => ?_, holder _ _ _⟩, fun h => ?_⟩
    · rw [deriv_norm]
      split_ifs
      · exact h
      · exact C.2
    · have := h.1 0 (Nat.zero_le _) ⟨0, trivial⟩
      rwa [deriv_norm, if_pos rfl] at this

lemma cube_surj : Function.Surjective (fun x : ℝ => x ^ 3) := by
  refine Continuous.surjective (by fun_prop) (Filter.tendsto_pow_atTop (by norm_num)) ?_
  have h1 : Filter.Tendsto (fun x : ℝ => (-x) ^ 3) Filter.atBot Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num)).comp Filter.tendsto_neg_atBot_atTop
  have h2 := Filter.tendsto_neg_atTop_atBot.comp h1
  refine h2.congr fun x => ?_
  simp only [Function.comp]; ring

noncomputable def e : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (Odd.strictMono_pow (by decide : Odd 3)) cube_surj

lemma e_apply (x : ℝ) : e x = x ^ 3 := rfl

end OMA.S_mo_357839.Disproof

open OMA.S_mo_357839 OMA.S_mo_357839.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357839.main) := by
  intro h
  let pt : U := ⟨0, trivial⟩
  let i : (k : ℕ) → SmoothFunctions U → (SS k).carrier := fun _ u => u.val pt
  have hi : ∀ k u, (SS k).values (i k u) = u.val := by
    intro k u; funext x
    show u.val pt = u.val x
    exact congrArg u.val (Subsingleton.elim _ _)
  let P : SmoothFunctions U → SmoothFunctions U := fun u => ⟨fun x => u.val x ^ 3, hsm _⟩
  let Q : SmoothFunctions U → SmoothFunctions U := fun u => ⟨fun x => e.symm (u.val x), hsm _⟩
  let cst : ℝ → SmoothFunctions U := fun r => ⟨fun _ => r, hsm _⟩
  have hP : HasOrderAtMost 0 P := by
    refine ⟨fun p => (p.2 0 0) ^ 3, ?_, ?_⟩
    · let L : (Coord 0 × Jets 0 0) →L[ℝ] ℝ :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin ((0 : Fin 1) : ℕ) => Coord 0) ℝ 0).comp
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun j : Fin 1 => ContinuousMultilinearMap ℝ
              (fun _ : Fin (j : ℕ) => Coord 0) ℝ) 0).comp
            (ContinuousLinearMap.snd ℝ _ _)))
      have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : Coord 0 × Jets 0 0 => p.2 0 0) := by
        have hL : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑L := L.contDiff
        exact hL
      exact (this.pow 3).contDiffOn
    · intro u x
      show u.val x ^ 3 = (derivative 0 u.val x 0) ^ 3
      simp only [derivative, iteratedFDerivWithin_zero_apply, extendByZero, Set.mem_univ,
        dite_true]
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun r : ℝ => r ^ 3 := contDiff_id.pow 3
  have := h 0 U isCompact_univ Set.univ_nonempty uniqueDiffOn_univ 0 0 1 one_pos le_rfl
    SS i hi P Q hP (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun u => Subtype.ext (funext fun x => by
      show e.symm (u.val x ^ 3) = u.val x
      rw [← e_apply, e.symm_apply_apply]))
    (fun u => Subtype.ext (funext fun x => e.apply_symm_apply _))
    (fun k _ => ⟨fun r : ℝ => r ^ 3, fun u => rfl, by exact h3⟩)
    (fun k => ⟨fun r : ℝ => e.symm r, ⟨fun u => rfl, e.symm.continuous⟩,
      fun G hG => funext fun r => hG.1 (cst r)⟩)
    0 (fun r : ℝ => e.symm r) (fun u => rfl) e.symm.continuous
  have hd : DifferentiableAt ℝ (fun r : ℝ => e.symm r) 0 :=
    (this.differentiable (by simp)) 0
  have h0 : e.symm 0 = 0 := by
    rw [OrderIso.symm_apply_eq, e_apply]; norm_num
  have h1 := hd.hasDerivAt.pow 3
  have h2 : ((fun r : ℝ => e.symm r) ^ 3) = id := funext fun r => by
    show e.symm r ^ 3 = r
    rw [← e_apply, e.apply_symm_apply]
  rw [h2] at h1
  have := h1.unique (hasDerivAt_id 0)
  rw [h0] at this
  norm_num at this

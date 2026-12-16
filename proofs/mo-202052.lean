import OMAStatements.S_mo_202052
import Mathlib

namespace OMA.S_mo_202052.Pf
open OMA.S_mo_202052 Matrix

lemma simple_C : IsSimpleCStar ℂ :=
  ⟨inferInstance, fun I _ _ => eq_bot_or_eq_top I⟩

lemma proj_C (z : ℂ) (h : IsStarProjection z) : z = 0 ∨ z = 1 := by
  have h1 : z * z = z := h.isIdempotentElem
  have : z * (z - 1) = 0 := by rw [mul_sub, h1, mul_one, sub_self]
  rcases mul_eq_zero.mp this with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h0)

instance : Finite (Projections ℂ) := by
  refine Finite.of_injective (fun p : Projections ℂ => (decide (p.1 = 0) : Bool)) ?_
  intro p q hpq
  apply Subtype.ext
  rcases proj_C p.1 p.2 with hp | hp <;> rcases proj_C q.1 q.2 with hq | hq <;>
    simp_all

lemma comp_subsingleton (p : Projections ℂ) : Subsingleton (connectedComponent p) := by
  rw [connectedComponent_eq_singleton]
  infer_instance

lemma grass_full (p : Grass 2 2) : p.1 = 1 := by
  obtain ⟨p, hp, hr⟩ := p
  have hrange : LinearMap.range p.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hr
  have hid : p * p = p := hp.isIdempotentElem
  ext i j
  have hv : ∀ v, p *ᵥ v = v := by
    intro v
    obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.mp hrange v
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hid]
  have := congrFun (hv (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this

lemma has_full : HasGrassComponent ℂ 2 2 := by
  let p : Projections ℂ := ⟨1, IsStarProjection.one _⟩
  refine ⟨p, ?_⟩
  have := comp_subsingleton p
  letI : Unique (connectedComponent p) := uniqueOfSubsingleton ⟨p, mem_connectedComponent⟩
  have hsub : Subsingleton (Grass 2 2) :=
    ⟨fun a b => Subtype.ext ((grass_full a).trans (grass_full b).symm)⟩
  have hr : (1 : Matrix (Fin 2) (Fin 2) ℂ).rank = 2 := by
    rw [Matrix.rank_one]; simp
  letI : Unique (Grass 2 2) := uniqueOfSubsingleton ⟨1, IsStarProjection.one _, hr⟩
  exact ⟨Homeomorph.homeomorphOfUnique _ _⟩

lemma diag_proj (a b : ℂ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    IsStarProjection (diagonal ![a, b]) := by
  refine ⟨?_, ?_⟩
  · show diagonal ![a, b] * diagonal ![a, b] = diagonal ![a, b]
    rw [diagonal_mul_diagonal]
    congr 1
    ext i; fin_cases i <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · show star (diagonal ![a, b]) = diagonal ![a, b]
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    ext i; fin_cases i <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

lemma not_half : ¬ HasGrassComponent ℂ 1 2 := by
  rintro ⟨p, ⟨e⟩⟩
  have := comp_subsingleton p
  have hs : Subsingleton (Grass 1 2) := e.symm.injective.subsingleton
  have r1 : (diagonal ![(1 : ℂ), 0]).rank = 1 := by
    classical
    rw [rank_diagonal, Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ => ?_⟩
    fin_cases i
    · rfl
    · simp at hi
  have r2 : (diagonal ![(0 : ℂ), 1]).rank = 1 := by
    classical
    rw [rank_diagonal, Fintype.card_eq_one_iff]
    refine ⟨⟨1, by simp⟩, fun ⟨i, hi⟩ => ?_⟩
    fin_cases i
    · simp at hi
    · rfl
  have := hs.elim ⟨_, diag_proj 1 0 (Or.inr rfl) (Or.inl rfl), r1⟩
    ⟨_, diag_proj 0 1 (Or.inl rfl) (Or.inr rfl), r2⟩
  have h2 := congrArg (fun q : Grass 1 2 => q.1 0 0) this
  simp at h2

end OMA.S_mo_202052.Pf

open OMA.S_mo_202052 OMA.S_mo_202052.Pf in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202052.main) := by
  intro h
  exact not_half (h ℂ simple_C 2 2 le_rfl has_full 1 (by norm_num))

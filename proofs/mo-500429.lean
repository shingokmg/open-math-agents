import OMAStatements.S_mo_500429
import Mathlib

namespace OMA.S_mo_500429.Disproof

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ PUnit
abbrev O : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

noncomputable def M (i : ℤ) : ModuleCat.{0} ℤ := if i = 1 then O else Z
noncomputable def N (i : ℤ) : ModuleCat.{0} ℤ := if i = -1 then O else Z

lemma isZero_Z : IsZero Z := ModuleCat.isZero_of_subsingleton _

lemma M_zero {i : ℤ} (h : i ≠ 1) : IsZero (M i) := by
  rw [M, if_neg h]; exact isZero_Z

lemma N_one_zero : IsZero (N (1 + 0)) := by
  rw [N, if_neg (by decide)]; exact isZero_Z

lemma id_O_ne : (𝟙 O : O ⟶ O) ≠ 0 := by
  intro h
  have := congrArg (fun f : O ⟶ O => f.hom (1 : ℤ)) h
  simp at this

lemma lhs_sub : Subsingleton (GradedExt (R := ℤ) M N 0 0) := by
  rw [(Ext.homEquiv₀).subsingleton_congr]
  refine ⟨fun f g => ?_⟩
  ext ⟨i⟩ : 2
  by_cases h : i = 1
  · subst h
    exact N_one_zero.eq_of_tgt _ _
  · exact (M_zero h).eq_of_src _ _

end OMA.S_mo_500429.Disproof

open OMA.S_mo_500429 OMA.S_mo_500429.Disproof CategoryTheory CategoryTheory.Abelian in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500429.main) := by
  intro h
  obtain ⟨e⟩ := h ℤ M N 0 0
  have := lhs_sub
  let i0 : {ij : ℤ × ℤ // ij.1 + ij.2 = 0} := ⟨(1, -1), by norm_num⟩
  let y : Ext (M 1) (N (-1)) 0 := (Ext.addEquiv₀).symm (show M 1 ⟶ N (-1) from 𝟙 O)
  have hy : y ≠ 0 := by
    intro hy
    have := congrArg (Ext.addEquiv₀) hy
    simp only [y, map_zero] at this
    exact id_O_ne ((Ext.addEquiv₀.apply_symm_apply _).symm.trans this)
  let x := DirectSum.of (fun ij : {ij : ℤ × ℤ // ij.1 + ij.2 = 0} =>
    Ext (M ij.1.1) (N ij.1.2) 0) i0 y
  have hx : x ≠ 0 := by
    intro hx
    apply hy
    exact DirectSum.of_injective (β := fun ij : {ij : ℤ × ℤ // ij.1 + ij.2 = 0} =>
      Ext (M ij.1.1) (N ij.1.2) 0) i0 (by simpa [x] using hx)
  apply hx
  have h0 : e.symm x = 0 := Subsingleton.elim _ _
  calc x = e (e.symm x) := (e.apply_symm_apply x).symm
    _ = 0 := by rw [h0, map_zero]

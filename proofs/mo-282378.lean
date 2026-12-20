import OMAStatements.S_mo_282378
import Mathlib

namespace OMA.S_mo_282378.Proof

open OMA.S_mo_282378

theorem solution_main :
    ∀ {A : Type} [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A]
      (D : EGFamilyData A),
      D.reg ⊥ ≤ (D.deg : ℤ) - D.codim + 1 →
      ∃ f : A, f ≠ 0 ∧ ∀ m : Ideal A, m.IsMaximal → f ∉ m →
        D.reg m ≤ (D.deg : ℤ) - D.codim + 1 := by
  intro A _ _ _ D hgen
  set B : ℤ := (D.deg : ℤ) - D.codim + 1
  choose f hf0 hf using D.baseChangeOpen
  refine ⟨∏ q ∈ Finset.Icc 1 D.N, f q B, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun q _ => hf0 q B
  · intro m hm hfm
    have hgv := (D.reg_le_iff ⊥ B).mp hgen
    refine (D.reg_le_iff m B).mpr fun q h1 h2 => ?_
    have hq : f q B ∉ m := by
      intro hin
      apply hfm
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q => f q B) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      rw [hc]
      exact m.mul_mem_right c hin
    exact (hf q B m hm.isPrime hq).mpr (hgv q h1 h2)

end OMA.S_mo_282378.Proof

theorem OMA.solution : type_of% @OMA.S_mo_282378.main := OMA.S_mo_282378.Proof.solution_main

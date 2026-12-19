import OMAStatements.S_mo_310327
import Mathlib

namespace OMA.S_mo_310327.Proof

open OMA.S_mo_310327 MvPolynomial

variable {Op V D I K : Type} {ar : Op → ℕ} [CommRing K]

theorem interpret_eq {B : Type} [CommRing B] [Algebra K B] (p : Operations K D ar)
    (x : V → D → B) (t : Term ar V) (j : D) :
    interpret p x t j = aeval (fun u : V × D => x u.1 u.2) (coord p t j) := by
  induction t generalizing j with
  | var v => simp [interpret, coord]
  | app o args ih =>
    simp only [interpret, coord, aeval_bind₁]
    congr 2
    funext u
    exact ih u.1 u.2

theorem mono (p : Operations K D ar) (s t : I → Term ar V) {A B : Set I} (h : A ⊆ B) :
    equationIdeal (V := V) p s t A ≤ equationIdeal p s t B := by
  apply Ideal.span_mono
  rintro q ⟨i, hi, j, rfl⟩
  exact ⟨i, h hi, j, rfl⟩

end OMA.S_mo_310327.Proof

open OMA.S_mo_310327 OMA.S_mo_310327.Proof MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_310327.main := by
  intro K _ _ Op V D I _ _ ar p s t
  classical
  obtain ⟨_, ⟨F, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPolynomial (V × D) K) (MvPolynomial (V × D) K))
    (Set.range (fun F : Finset I => equationIdeal p s t (F : Set I))) ⟨_, ⟨∅, rfl⟩⟩
  have heq : equationIdeal p s t (F : Set I) = equationIdeal p s t Set.univ := by
    apply le_antisymm (mono p s t (Set.subset_univ _))
    apply Ideal.span_le.mpr
    rintro q ⟨i, -, j, rfl⟩
    have hle : equationIdeal p s t (F : Set I) ≤ equationIdeal p s t ((insert i F : Finset I) : Set I) :=
      mono p s t (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
    have heq' := eq_of_le_of_not_lt hle (hmax _ ⟨insert i F, rfl⟩)
    rw [heq']
    exact Ideal.subset_span ⟨i, by simp, j, rfl⟩
  refine ⟨F, heq, fun B _ _ x => ⟨fun h i => ?_, fun h i _ => h i⟩⟩
  funext j
  have hmem : coord p (s i) j - coord p (t i) j ∈ equationIdeal p s t (F : Set I) :=
    heq ▸ Ideal.subset_span ⟨i, trivial, j, rfl⟩
  have hker : equationIdeal p s t (F : Set I) ≤
      RingHom.ker (aeval (R := K) (fun u : V × D => x u.1 u.2)).toRingHom := by
    apply Ideal.span_le.mpr
    rintro q ⟨i', hi', j', rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      ← interpret_eq, ← interpret_eq, h i' (Finset.mem_coe.mp hi'), sub_self]
  have h2 := hker hmem
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub] at h2
  rw [interpret_eq, interpret_eq]
  exact sub_eq_zero.mp h2

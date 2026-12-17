import OMAStatements.S_mo_329857
import Mathlib

namespace OMA.S_mo_329857.Disproof

open MvPowerSeries

variable {k : Type} [Field k]

lemma coeff_lin_mul (i : Fin 2) (f g : NodeSeries k) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
        coeff (Finsupp.single i 1) f * constantCoeff g := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_mul, Finsupp.antidiagonal_single]
  simp only [Finset.sum_map, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero]
  simp [Finsupp.single_zero]

lemma coeff_lin_rel (i : Fin 2) (c : NodeSeries k) :
    coeff (Finsupp.single i 1) (X 0 * X 1 * c) = 0 := by
  rw [coeff_lin_mul]
  simp [coeff_lin_mul]

lemma mem_rel {a : NodeSeries k} (ha : a ∈ nodeRelation k) (i : Fin 2) :
    coeff (Finsupp.single i 1) a = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [mul_comm]; exact coeff_lin_rel i c

lemma not_principal :
    ¬ Submodule.IsPrincipal ((origin k).map (Ideal.Quotient.mk (nodeRelation k))) := by
  rintro ⟨g, hg⟩
  have hsurj := Ideal.Quotient.mk_surjective (I := nodeRelation k)
  have hgm : g ∈ (origin k).map (Ideal.Quotient.mk (nodeRelation k)) := by
    rw [hg]; exact Submodule.mem_span_singleton_self g
  obtain ⟨h, hh, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hgm
  have h0 : constantCoeff h = 0 := hh
  have key : ∀ j : Fin 2, ∃ A : NodeSeries k,
      constantCoeff A * coeff (Finsupp.single 0 1) h = coeff (Finsupp.single 0 1) (X j) ∧
      constantCoeff A * coeff (Finsupp.single 1 1) h = coeff (Finsupp.single 1 1) (X j) := by
    intro j
    have hx : Ideal.Quotient.mk (nodeRelation k) (X j) ∈
        (origin k).map (Ideal.Quotient.mk (nodeRelation k)) :=
      Ideal.mem_map_of_mem _ (by simp [origin])
    rw [hg] at hx
    obtain ⟨A', hA'⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨A, rfl⟩ := hsurj A'
    have hd : X j - A * h ∈ nodeRelation k := by
      rw [← Ideal.Quotient.eq]; rw [← hA']; simp [smul_eq_mul]
    refine ⟨A, ?_, ?_⟩
    · have := mem_rel hd 0
      rw [map_sub, coeff_lin_mul, h0] at this
      linear_combination -this
    · have := mem_rel hd 1
      rw [map_sub, coeff_lin_mul, h0] at this
      linear_combination -this
  obtain ⟨A, a1, a2⟩ := key 0
  obtain ⟨B, b1, b2⟩ := key 1
  have c00 : coeff (Finsupp.single (0 : Fin 2) 1) (X (0 : Fin 2) : NodeSeries k) = 1 := by
    simp [coeff_X]
  have c11 : coeff (Finsupp.single (1 : Fin 2) 1) (X (1 : Fin 2) : NodeSeries k) = 1 := by
    simp [coeff_X]
  have c01 : coeff (Finsupp.single (1 : Fin 2) 1) (X (0 : Fin 2) : NodeSeries k) = 0 := by
    rw [coeff_X, if_neg]; rw [Finsupp.single_left_inj one_ne_zero]; decide
  rw [c00] at a1; rw [c01] at a2; rw [c11] at b2
  rcases mul_eq_zero.1 a2 with a2 | a2
  · rw [a2] at a1; simp at a1
  · rw [a2] at b2; simp at b2

lemma cc_alg (r : k) : constantCoeff (algebraMap k (NodeSeries k) r) = r := by
  rw [MvPowerSeries.algebraMap_apply]; simp

noncomputable def ccAlg : NodeSeries k →ₐ[k] k :=
  AlgHom.mk (constantCoeff : NodeSeries k →+* k) cc_alg

noncomputable def cluster : FramedCluster k 1 where
  ideal := origin k
  relation_le := by
    rw [nodeRelation, Ideal.span_le]
    rintro _ rfl
    simp [origin]
  power_le := by simp
  le_origin := le_rfl
  frame := by
    have e := Ideal.quotientKerAlgEquivOfSurjective (f := (ccAlg (k := k)))
      (fun r => ⟨C r, by simp [ccAlg]⟩)
    exact (show origin k = RingHom.ker (ccAlg (k := k)) from rfl) ▸
      (e.toLinearEquiv.trans (LinearEquiv.funUnique (Fin 1) k k).symm)

end OMA.S_mo_329857.Disproof

open OMA.S_mo_329857 OMA.S_mo_329857.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_329857.main) := by
  intro H
  have hd := H ℂ 1 (fun _ => 1) (fun _ => one_pos)
  have hempty : {z : FibreFrames ℂ (fun _ : Fin 1 => 1) | locallyPrincipal z} = ∅ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hz
    have hI : (z 0).ideal = origin ℂ :=
      le_antisymm (z 0).le_origin (by simpa using (z 0).power_le)
    have := hz 0
    rw [hI] at this
    exact not_principal this
  rw [hempty] at hd
  let _ := frameTopology ℂ (fun _ : Fin 1 => 1)
  have : Nonempty (FibreFrames ℂ (fun _ : Fin 1 => 1)) := ⟨fun _ => cluster⟩
  rw [dense_iff_closure_eq, closure_empty] at hd
  exact Set.empty_ne_univ hd

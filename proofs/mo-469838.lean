import OMAStatements.S_mo_469838
import Mathlib

namespace OMA.S_mo_469838

open Matrix

/-- Edge matrix of a labeled tetrahedron. -/
def edges (p : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i => p i.succ - p 0

lemma vecMul_edges (p : Fin 4 → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    v ᵥ* edges p = ∑ i, v i • (p i.succ - p 0) := by
  ext j
  simp [Matrix.vecMul, dotProduct, edges, Finset.sum_apply]

lemma ai_iff (p : Fin 4 → Fin 3 → ℝ) :
    AffineIndependent ℝ p ↔ (edges p).det ≠ 0 := by
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro h hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    let w : Fin 4 → ℝ := Fin.cons (-∑ i, v i) v
    have hw : ∑ i, w i = 0 := by simp [w, Fin.sum_univ_succ]
    have hvs : Finset.univ.weightedVSub p w = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (p 0),
        Finset.weightedVSubOfPoint_apply, Fin.sum_univ_succ]
      simp only [w, Fin.cons_zero, Fin.cons_succ, vsub_eq_sub, sub_self, smul_zero, zero_add]
      rw [← vecMul_edges, hv]
    apply hv0
    ext i
    have := h w hw hvs i.succ
    simpa [w] using this
  · intro hdet w hw hvs i
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (p 0),
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_succ] at hvs
    simp only [vsub_eq_sub, sub_self, smul_zero, zero_add] at hvs
    rw [← vecMul_edges] at hvs
    have hv : (fun j : Fin 3 => w j.succ) = 0 := by
      by_contra hne
      exact hdet (Matrix.exists_vecMul_eq_zero_iff.mp ⟨_, hne, hvs⟩)
    have hs : ∀ j : Fin 3, w j.succ = 0 := fun j => congrFun hv j
    rw [Fin.sum_univ_succ] at hw
    simp only [hs, Finset.sum_const_zero, add_zero] at hw
    refine Fin.cases hw (fun j => hs j) i

def P1 : Fin 4 → Fin 3 → ℝ := ![0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
def P2 : Fin 4 → Fin 3 → ℝ := ![0, ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]

lemma det1 : (edges P1).det = 1 := by
  simp [edges, P1, Matrix.det_fin_three]
lemma det2 : (edges P2).det = -1 := by
  simp [edges, P2, Matrix.det_fin_three]

lemma cont : Continuous fun p : Fin 4 → Fin 3 → ℝ => (edges p).det := by
  apply Continuous.matrix_det
  unfold edges
  fun_prop

end OMA.S_mo_469838

open OMA.S_mo_469838 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469838.main) := by
  intro h
  have hc := (h.image _ cont.continuousOn).isPreconnected
  have m1 : (1 : ℝ) ∈ (fun p => (edges p).det) '' tetrahedronRealizations :=
    ⟨P1, (ai_iff P1).mpr (by rw [det1]; norm_num), det1⟩
  have m2 : (-1 : ℝ) ∈ (fun p => (edges p).det) '' tetrahedronRealizations :=
    ⟨P2, (ai_iff P2).mpr (by rw [det2]; norm_num), det2⟩
  have h0 := hc.Icc_subset m2 m1 (show (0:ℝ) ∈ Set.Icc (-1) 1 by norm_num)
  obtain ⟨p, hp, hp0⟩ := h0
  exact (ai_iff p).mp hp hp0

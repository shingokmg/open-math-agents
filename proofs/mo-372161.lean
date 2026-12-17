import OMAStatements.S_mo_372161
import Mathlib

namespace OMA.S_mo_372161.Proof

open OMA.S_mo_372161

noncomputable section

def Q (w : Entries) : ℂ := -w.1 ^ 2 - w.2.1 * w.2.2

lemma hv (x : Point) (u : Sections) : hitchinValue x u = Q (evalFiber x u) := rfl

lemma evalPoly_single (n : ℕ) (x w : ℂ) :
    evalPoly (n + 1) x (Pi.single 0 w) = w := by
  simp [evalPoly, Pi.single_apply]

/-- General criterion: `L u = 0` iff adding `u` preserves the null cone of `Q ∘ L`. -/
lemma crit (L : Sections →ₗ[ℂ] Entries)
    (hdeg : ∀ u, (L u).2 = 0 ∨ ∀ w, ∃ v, L v = w)
    (u : Sections) :
    u ∈ L.ker ↔ ∀ v : Sections, Q (L v) = 0 → Q (L (u + v)) = 0 := by
  constructor
  · intro hu v hv0
    rw [map_add, LinearMap.mem_ker.1 hu, zero_add]; exact hv0
  · intro H
    rw [LinearMap.mem_ker]
    have h0 := H 0 (by simp [Q])
    simp only [add_zero] at h0
    rcases hdeg u with hd | hall
    · simp only [Q] at h0
      have h21 : (L u).2.1 = 0 := by rw [hd]; rfl
      rw [h21, zero_mul, sub_zero, neg_eq_zero] at h0
      exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h0) hd
    · obtain ⟨v2, hv2⟩ := hall (0, 1, 0)
      obtain ⟨v3, hv3⟩ := hall (0, 0, 1)
      have e2 := H v2 (by rw [hv2]; simp [Q])
      have e3 := H v3 (by rw [hv3]; simp [Q])
      rw [map_add, hv2] at e2
      rw [map_add, hv3] at e3
      simp only [Q, Prod.fst_add, Prod.snd_add] at e2 e3 h0
      have hc : (L u).2.2 = 0 := by linear_combination h0 - e2
      have hb : (L u).2.1 = 0 := by linear_combination h0 - e3
      rw [hb, zero_mul, sub_zero, neg_eq_zero] at h0
      exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h0) (Prod.ext hb hc)

lemma diag_crit (f : Sections →ₗ[ℂ] ℂ) (u : Sections) :
    u ∈ (diagonal f).ker ↔ ∀ v : Sections, Q (diagonal f v) = 0 → Q (diagonal f (u + v)) = 0 :=
  crit _ (fun _ => Or.inl (by simp [diagonal])) u

lemma affine_surj (x : ℂ) (hx : x ≠ 0) (w : Entries) : ∃ v, affineEval x v = w := by
  obtain ⟨a, b, c⟩ := w
  refine ⟨(Pi.single 0 a, Pi.single 0 b, Pi.single 0 (c / x)), ?_⟩
  show (evalPoly (3 + 1) x (Pi.single 0 a), evalPoly (2 + 1) x (Pi.single 0 b),
    x * evalPoly (2 + 1) x (Pi.single 0 (c / x))) = (a, b, c)
  rw [evalPoly_single, evalPoly_single, evalPoly_single, mul_div_cancel₀ _ hx]

lemma affine_crit (x : ℂ) (hx : x ≠ 0) (u : Sections) :
    u ∈ (affineEval x).ker ↔
      ∀ v : Sections, Q (affineEval x v) = 0 → Q (affineEval x (u + v)) = 0 :=
  crit _ (fun _ => Or.inr (affine_surj x hx)) u

lemma finrank_sections : Module.finrank ℂ Sections = 10 := by
  simp [Module.finrank_prod]

lemma diagAt_surj (w : ℂ) : diagAt 0 (Pi.single 0 w, 0, 0) = w := by
  simp only [diagAt, LinearMap.comp_apply, LinearMap.fst_apply]
  exact evalPoly_single 3 0 w

end

end OMA.S_mo_372161.Proof

open OMA.S_mo_372161 OMA.S_mo_372161.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_372161.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u
    simp only [vanishing, hv]
    rcases x with _ | ⟨⟨x, y⟩, h⟩
    · exact diag_crit _ u
    · by_cases hx : x = 0
      · simp only [evalFiber, hx, if_true]; exact diag_crit _ u
      · simp only [evalFiber, hx, if_false]; exact affine_crit x hx u
  · have hker : vanishing q = (diagAt 0).ker := by
      simp [vanishing, evalFiber, q, diagonal, LinearMap.ker_prod]
    rw [hker]
    have hr : LinearMap.range (diagAt 0) = ⊤ :=
      LinearMap.range_eq_top.2 fun w => ⟨_, diagAt_surj w⟩
    have := LinearMap.finrank_range_add_finrank_ker (diagAt 0)
    rw [hr, finrank_top, finrank_sections, Module.finrank_self] at this
    omega
  · have hker : vanishing s = (affineEval 1).ker := by
      simp [vanishing, evalFiber, s]
    rw [hker]
    have hr : LinearMap.range (affineEval 1) = ⊤ :=
      LinearMap.range_eq_top.2 (affine_surj 1 one_ne_zero)
    have := LinearMap.finrank_range_add_finrank_ker (affineEval 1)
    rw [hr, finrank_top, finrank_sections] at this
    simp [Module.finrank_prod] at this
    omega

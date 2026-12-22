import OMAStatements.S_mo_365980

namespace OMA.P_mo_365980

open Function

variable {N E G : Type} [Group N] [Group E] [Group G]

lemma conj_mem (i : N →* E) (p : E →* G) (hr : i.range = p.ker) (e : E) (n : N) :
    ∃ m : N, i m = e * i n * e⁻¹ := by
  have h1 : i n ∈ p.ker := hr ▸ ⟨n, rfl⟩
  have h2 : e * i n * e⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker] at h1 ⊢
    simp [h1]
  rw [← hr] at h2
  exact h2

noncomputable def c (i : N →* E) (p : E →* G) (hr : i.range = p.ker) (e : E) (n : N) : N :=
  (conj_mem i p hr e n).choose

lemma c_spec (i : N →* E) (p : E →* G) (hr : i.range = p.ker) (e : E) (n : N) :
    i (c i p hr e n) = e * i n * e⁻¹ :=
  (conj_mem i p hr e n).choose_spec

lemma c_mul (i : N →* E) (p : E →* G) (hr : i.range = p.ker) (hi : Injective i)
    (e : E) (n m : N) : c i p hr e (n * m) = c i p hr e n * c i p hr e m := by
  apply hi
  rw [map_mul, c_spec, c_spec, c_spec, map_mul]
  group

lemma c_comp (i : N →* E) (p : E →* G) (hr : i.range = p.ker) (hi : Injective i)
    (e f : E) (n : N) : c i p hr (e * f) n = c i p hr e (c i p hr f n) := by
  apply hi
  rw [c_spec, c_spec, c_spec]
  group

lemma c_one (i : N →* E) (p : E →* G) (hr : i.range = p.ker) (hi : Injective i)
    (n : N) : c i p hr 1 n = n := by
  apply hi
  rw [c_spec]
  group

noncomputable def cE (i : N →* E) (p : E →* G) (hr : i.range = p.ker) (hi : Injective i)
    (e : E) : N ≃* N where
  toFun := c i p hr e
  invFun := c i p hr e⁻¹
  left_inv n := by rw [← c_comp i p hr hi, inv_mul_cancel, c_one i p hr hi]
  right_inv n := by rw [← c_comp i p hr hi, mul_inv_cancel, c_one i p hr hi]
  map_mul' := c_mul i p hr hi e

lemma aut_ext {σ τ : MulAut (Abelianization N)}
    (h : ∀ n : N, σ (Abelianization.of n) = τ (Abelianization.of n)) : σ = τ := by
  apply MulEquiv.toMonoidHom_injective
  apply Abelianization.hom_ext
  ext n
  exact h n

noncomputable def A (i : N →* E) (p : E →* G) (hr : i.range = p.ker) (hi : Injective i) :
    E →* MulAut (Abelianization N) where
  toFun e := MulEquiv.abelianizationCongr (cE i p hr hi e)
  map_one' := by
    apply aut_ext
    intro n
    rw [abelianizationCongr_of]
    show Abelianization.of (c i p hr 1 n) = Abelianization.of n
    rw [c_one i p hr hi]
  map_mul' e f := by
    apply aut_ext
    intro n
    rw [abelianizationCongr_of]
    show Abelianization.of (c i p hr (e * f) n) =
      (MulEquiv.abelianizationCongr (cE i p hr hi e))
        ((MulEquiv.abelianizationCongr (cE i p hr hi f)) (Abelianization.of n))
    rw [abelianizationCongr_of, abelianizationCongr_of, c_comp i p hr hi]
    rfl

lemma A_of (i : N →* E) (p : E →* G) (hr : i.range = p.ker) (hi : Injective i) (e : E) (n : N) :
    A i p hr hi e (Abelianization.of n) = Abelianization.of (c i p hr e n) := by
  show MulEquiv.abelianizationCongr (cE i p hr hi e) (Abelianization.of n) = _
  rw [abelianizationCongr_of]
  rfl

lemma ker_le (i : N →* E) (p : E →* G) (hr : i.range = p.ker) (hi : Injective i) :
    p.ker ≤ (A i p hr hi).ker := by
  intro x hx
  rw [← hr] at hx
  obtain ⟨m, rfl⟩ := hx
  rw [MonoidHom.mem_ker]
  apply aut_ext
  intro n
  rw [A_of]
  have hc : c i p hr (i m) n = m * n * m⁻¹ := by
    apply hi
    rw [c_spec, map_mul, map_mul, map_inv]
  rw [hc, map_mul, map_mul, map_inv, mul_comm (Abelianization.of m) (Abelianization.of n),
    mul_assoc, mul_inv_cancel, mul_one]
  rfl

end OMA.P_mo_365980

open OMA.P_mo_365980 in
theorem OMA.solution : type_of% @OMA.S_mo_365980.main := by
  intro N E G _ _ _ i p hi hp hr
  let ρ : G →* MulAut (Abelianization N) :=
    (QuotientGroup.lift p.ker (A i p hr hi) (ker_le i p hr hi)).comp
      (QuotientGroup.quotientKerEquivOfSurjective p hp).symm.toMonoidHom
  have hρ : ∀ e : E, ρ (p e) = A i p hr hi e := by
    intro e
    have : (QuotientGroup.quotientKerEquivOfSurjective p hp).symm (p e) = (e : E ⧸ p.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    show QuotientGroup.lift p.ker (A i p hr hi) (ker_le i p hr hi)
      ((QuotientGroup.quotientKerEquivOfSurjective p hp).symm (p e)) = _
    rw [this, QuotientGroup.lift_mk]
  have key : ∀ (e : E) (n n' : N), i n' = e * i n * e⁻¹ → c i p hr e n = n' := by
    intro e n n' h
    apply hi
    rw [c_spec, h]
  refine ⟨ρ, ?_, ?_⟩
  · intro e n n' h
    rw [hρ, A_of, key e n n' h]
  · intro ρ' h'
    ext1 g
    obtain ⟨e, rfl⟩ := hp g
    apply aut_ext
    intro n
    rw [h' e n (c i p hr e n) (c_spec i p hr e n), hρ, A_of]

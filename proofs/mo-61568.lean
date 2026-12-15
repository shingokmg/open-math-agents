import OMAStatements.S_mo_61568
import Mathlib

open OMA.S_mo_61568 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61568.main) := by
  intro h
  let ρ : Representation ℂ ℂˣ ℂ :=
    { toFun := fun g => (g : ℂ) • LinearMap.id
      map_one' := by rw [Units.val_one, one_smul]; rfl
      map_mul' := fun a b => by ext; simp [mul_comm] }
  have hirr : ρ.IsIrreducible := by
    have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun e => by
      have := congrArg (fun s : Subrepresentation ρ => s.toSubmodule) e
      exact bot_ne_top (α := Submodule ℂ ℂ) this⟩⟩
    refine ⟨fun σ => ?_⟩
    · rcases eq_bot_or_eq_top σ.toSubmodule with hs | hs
      · left; exact Subrepresentation.toSubmodule_injective hs
      · right; exact Subrepresentation.toSubmodule_injective hs
  obtain ⟨k, hk, v, f, hfv, hv, -⟩ := h ℂˣ ℂ ρ hirr
  let g : ℂˣ := Units.mk0 2 (by norm_num)
  have hmap : tensorPowerAction ρ k g = ((2 : ℂ) ^ k) • LinearMap.id := by
    apply PiTensorProduct.ext
    refine MultilinearMap.ext fun m => ?_
    simp only [tensorPowerAction, LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
      LinearMap.smul_apply, LinearMap.id_apply]
    have : (fun i => ρ g (m i)) = fun i => (2 : ℂ) • m i := by
      funext i; simp [ρ, g]
    rw [this, MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := hv g
  rw [hmap, LinearMap.smul_apply, LinearMap.id_apply] at h1
  have h2 : ((2 : ℂ) ^ k - 1) • v = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  have hne : (2 : ℂ) ^ k - 1 ≠ 0 := by
    intro h0
    have : (2 : ℂ) ^ k = ((2 ^ k : ℕ) : ℂ) := by push_cast; rfl
    rw [sub_eq_zero, this] at h0
    have : 2 ^ k = 1 := by exact_mod_cast h0
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact hne h3
  · rw [h3, map_zero] at hfv; exact zero_ne_one hfv

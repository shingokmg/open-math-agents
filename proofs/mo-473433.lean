import OMAStatements.S_mo_473433
import Mathlib

namespace OMA.S_mo_473433.Disproof

universe u

/-- A 2-torsion element that is not divisible by 2. -/
def Bad (N : Type*) [AddCommGroup N] [Module (ZMod 4) N] : Prop :=
  ∃ x : N, (2 : ZMod 4) • x = 0 ∧ ∀ y : N, (2 : ZMod 4) • y ≠ x

def half (a : ZMod 4) : ZMod 4 := if a = 2 then 1 else 0

lemma half_spec : ∀ a : ZMod 4, 2 * a = 0 → 2 * half a = a := by decide

lemma free_div {I : Type*} (v : I →₀ ZMod 4) (hv : (2 : ZMod 4) • v = 0) :
    ∃ w : I →₀ ZMod 4, (2 : ZMod 4) • w = v := by
  refine ⟨v.mapRange half (by decide), ?_⟩
  ext i
  have := congrArg (fun f => f i) hv
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this
  simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  exact half_spec _ this

lemma free_not_bad (I : Type*) : ¬ Bad (I →₀ ZMod 4) := by
  rintro ⟨x, hx, hn⟩
  obtain ⟨w, hw⟩ := free_div x hx
  exact hn w hw

lemma bad_of_equiv {A B : Type*} [AddCommGroup A] [Module (ZMod 4) A]
    [AddCommGroup B] [Module (ZMod 4) B] (e : A ≃ₗ[ZMod 4] B) (h : Bad B) : Bad A := by
  obtain ⟨x, hx, hn⟩ := h
  refine ⟨e.symm x, by rw [← map_smul, hx, map_zero], fun y hy => hn (e y) ?_⟩
  rw [← map_smul, hy, LinearEquiv.apply_symm_apply]

lemma bad_ker {I M : Type*} [AddCommGroup M] [Module (ZMod 4) M]
    (d : (I →₀ ZMod 4) →ₗ[ZMod 4] M) (hd : Function.Surjective d) (h : Bad M) :
    Bad (LinearMap.ker d) := by
  obtain ⟨x, hx, hn⟩ := h
  obtain ⟨y, rfl⟩ := hd x
  refine ⟨⟨(2 : ZMod 4) • y, by simp [LinearMap.mem_ker, map_smul, hx]⟩, ?_, ?_⟩
  · apply Subtype.ext
    simp only [SetLike.mk_smul_mk, smul_smul, ZeroMemClass.coe_zero]
    have : (2 : ZMod 4) * 2 = 0 := by decide
    rw [this, zero_smul]
  · rintro ⟨k, hk⟩ hkk
    have h2 : (2 : ZMod 4) • k = (2 : ZMod 4) • y := congrArg Subtype.val hkk
    have h3 : (2 : ZMod 4) • (y - k) = 0 := by rw [smul_sub, h2, sub_self]
    obtain ⟨z, hz⟩ := free_div (y - k) h3
    apply hn (d z)
    rw [← map_smul, hz, map_sub, LinearMap.mem_ker.mp hk, sub_zero]

lemma no_res : ∀ (n : ℕ) (M : ModuleCat.{u} (ZMod 4)), Bad M → ¬ HasFreeResolution n M := by
  intro n
  induction n with
  | zero =>
    rintro M hM ⟨I, ⟨e⟩⟩
    exact free_not_bad I (bad_of_equiv e hM)
  | succ n ih =>
    rintro M hM ⟨I, d, hd, hr⟩
    exact ih _ (bad_ker d hd hM) hr

abbrev Q := ZMod 4 ⧸ Ideal.span ({2} : Set (ZMod 4))

lemma two_mem : (2 : ZMod 4) ∈ Ideal.span ({2} : Set (ZMod 4)) := Ideal.subset_span rfl

lemma one_not_mem : (1 : ZMod 4) ∉ Ideal.span ({2} : Set (ZMod 4)) := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨c, hc⟩
  revert c
  decide

lemma Q_bad : Bad Q := by
  refine ⟨Ideal.Quotient.mk _ 1, ?_, ?_⟩
  · change Ideal.Quotient.mk _ ((2 : ZMod 4) * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact two_mem
  · intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    intro h
    change Ideal.Quotient.mk _ ((2 : ZMod 4) * a) = Ideal.Quotient.mk _ 1 at h
    rw [Ideal.Quotient.eq] at h
    apply one_not_mem
    have h2 : 2 * a - 1 ∈ Ideal.span ({2} : Set (ZMod 4)) := h
    have h3 : 2 * a ∈ Ideal.span ({2} : Set (ZMod 4)) :=
      Ideal.mul_mem_right _ _ two_mem
    have := Ideal.sub_mem _ h3 h2
    simpa using this

def M : ModuleCat.{u} (ZMod 4) := ModuleCat.of (ZMod 4) (ULift.{u} Q)

lemma M_bad : Bad (M.{u}) :=
  bad_of_equiv (ULift.moduleEquiv (R := ZMod 4) (M := Q)) Q_bad

instance : Finite (M.{u}) := by
  change Finite (ULift.{u} Q)
  infer_instance

end OMA.S_mo_473433.Disproof

open OMA.S_mo_473433.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473433.main) := by
  intro h
  obtain ⟨n, hn⟩ := h M inferInstance
  exact no_res n M M_bad hn

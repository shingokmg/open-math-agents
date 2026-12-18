import OMAStatements.S_mo_509695
import Mathlib

namespace OMA.S_mo_509695.Proof
open OMA.S_mo_509695 Filter
open scoped Topology

def bad : TateVariation := ⟨fun z => z, differentiable_id⟩
def good : TateVariation := ⟨fun _ => 0, differentiable_const _⟩

lemma bad_not : ¬ bad.Admissible := by
  rintro ⟨g, hg, h⟩
  have h1 : Tendsto (fun t : ℂ => ‖g t‖) (𝓝[≠] 0) (𝓝 ‖g 0‖) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm
  have h2 : Tendsto (fun t : ℂ => ‖t⁻¹‖) (𝓝[≠] 0) atTop :=
    tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero
  have h3 : Tendsto (fun t : ℂ => ‖g t‖) (𝓝[≠] 0) atTop :=
    h2.congr' (h.mono fun t ht => by simp only [bad] at ht; rw [ht])
  exact not_tendsto_atTop_of_tendsto_nhds h1 h3

lemma good_adm : good.Admissible :=
  ⟨fun _ => 0, analyticAt_const, EventuallyEq.rfl⟩

end OMA.S_mo_509695.Proof

theorem OMA.solution : type_of% @OMA.S_mo_509695.main :=
  ⟨OMA.S_mo_509695.Proof.bad, OMA.S_mo_509695.Proof.good, fun _ => ⟨rfl, rfl⟩,
    OMA.S_mo_509695.Proof.bad_not, OMA.S_mo_509695.Proof.good_adm⟩

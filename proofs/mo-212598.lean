import OMAStatements.S_mo_212598
import Mathlib

namespace OMA.S_mo_212598.Disproof
open OMA.S_mo_212598 Bundle

abbrev B1 := Euc 1
abbrev S0 := Sphere 0
abbrev E0 := TotalSpace S0 (Bundle.Trivial B1 S0)

noncomputable def Q : B1 := EuclideanSpace.single 0 3
def A : Set B1 := {0, Q}

instance : Finite A := by unfold A; infer_instance

noncomputable def z : S0 := ⟨EuclideanSpace.single 0 1, by simp⟩
noncomputable def mz : S0 := ⟨-(z : B1), by simp [z]⟩

lemma Q_ne : (Q : B1) ≠ 0 := by
  intro h
  have := congrArg (fun v : B1 => ‖v‖) h
  simp [Q, PiLp.norm_single] at this

noncomputable def a : C(A, E0) :=
  ⟨fun x => ⟨x.1, if x.1 = 0 then z else mz⟩, continuous_of_discreteTopology⟩

lemma dist_far (x y : B1) (hx : x ∈ A) (hy : y ∈ A) (hxy : dist y x < 1) : y = x := by
  have hQ : ‖Q‖ = 3 := by simp [Q, PiLp.norm_single]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · simp [dist_eq_norm, hQ] at hxy
  · simp [dist_eq_norm, hQ] at hxy
  · rfl

lemma manifoldPair : ManifoldPair A := by
  refine ⟨inferInstance, inferInstance, 1, 0, ⟨inferInstance⟩, fun x hx => ?_⟩
  refine ⟨OpenPartialHomeomorph.ofSet (Metric.ball x 1) Metric.isOpen_ball,
    AffineSubspace.mk' x ⊥, by simp, by simp, fun y hy => ?_⟩
  simp only [OpenPartialHomeomorph.ofSet_source] at hy
  simp only [OpenPartialHomeomorph.ofSet_apply, id_eq, AffineSubspace.mem_mk',
    Submodule.mem_bot, vsub_eq_sub, sub_eq_zero]
  constructor
  · intro hyA; exact dist_far x y hx hyA hy
  · rintro rfl; exact hx

lemma coord_ne_zero (v : S0) : (EuclideanSpace.proj (0 : Fin 1) : B1 →L[ℝ] ℝ) (v : B1) ≠ 0 := by
  intro h
  have hv : ‖(v : B1)‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at hv
  simp at h
  simp [h] at hv

end OMA.S_mo_212598.Disproof

open OMA.S_mo_212598 OMA.S_mo_212598.Disproof Bundle in
/-- For `n = 0` the fiber `S⁰` is two points. On the trivial bundle over `ℝ¹` with `A = {0, 3}`
and boundary values `z`, `-z`, no section exists (a continuous `S⁰`-valued map on a connected
space cannot change sign), but the constant map is a based map: the two spaces differ. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212598.main) := by
  intro h
  obtain ⟨e⟩ := h 0 B1 E0 A TotalSpace.proj a z (Or.inl manifoldPair)
    (fun b => ⟨Bundle.Trivial.trivialization B1 S0, Set.mem_univ b⟩) (fun _ => rfl)
  obtain ⟨s, -, hs⟩ := e.symm ⟨ContinuousMap.const _ z, rfl⟩
  let π0 : B1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let f : B1 → ℝ := fun b => π0 (((Bundle.Trivial.homeomorphProd B1 S0 (s b)).2 : S0) : B1)
  have hf : Continuous f :=
    π0.continuous.comp (continuous_subtype_val.comp
      (continuous_snd.comp ((Bundle.Trivial.homeomorphProd B1 S0).continuous.comp s.continuous)))
  have h0 : f 0 = 1 := by
    have := hs ⟨0, Or.inl rfl⟩
    simp only [f, this, a]
    simp [π0, z, Bundle.Trivial.homeomorphProd, TotalSpace.toProd]
  have hQ : f Q = -1 := by
    have := hs ⟨Q, Or.inr rfl⟩
    simp only [f, this, a, Q_ne, if_false]
    simp [π0, mz, z, Q_ne, Bundle.Trivial.homeomorphProd, TotalSpace.toProd]
  have hivt := isPreconnected_univ.intermediate_value (Set.mem_univ Q) (Set.mem_univ (0 : B1))
    hf.continuousOn
  rw [hQ, h0] at hivt
  obtain ⟨b, -, hb⟩ := hivt (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
  exact coord_ne_zero _ hb

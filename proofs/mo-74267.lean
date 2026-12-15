import OMAStatements.S_mo_74267
import Mathlib

open OMA.S_mo_74267 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74267.main) := by
  intro h
  have hd : ∀ z : ℂ, z ∈ disk ↔ ‖z‖ < 1 := by
    intro z; simp [disk, Metric.mem_ball, dist_zero_right]
  have hW : ∀ v : ℂ, WeakDerivative (fun _ => 0) (fun _ => 0) v := by
    intro v φ _ _ _; simp
  have hS : Sobolev 3 (fun _ => 0) :=
    ⟨MeasureTheory.MemLp.zero' , fun _ => 0, fun _ => 0, MeasureTheory.MemLp.zero', MeasureTheory.MemLp.zero', hW 1, hW Complex.I⟩
  have h0 : (0 : ℂ) ∈ disk := by rw [hd]; simp
  obtain ⟨⟨-, -, g, -, hinv, -⟩, -⟩ := h 3 (by norm_num) (fun _ => 0)
    (fun _ _ => h0) hS (fun _ _ => analyticAt_const) (fun _ => 0)
    (fun z _ => ⟨differentiableAt_const _, by simp⟩)
  have h2 : (1 / 2 : ℂ) ∈ disk := by rw [hd]; norm_num
  have e1 := hinv.1 h0
  have e2 := hinv.1 h2
  simp only at e1 e2
  rw [e1] at e2
  norm_num at e2

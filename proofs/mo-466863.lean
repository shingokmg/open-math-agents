import OMAStatements.S_mo_466863
import Mathlib

open OMA.S_mo_466863 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466863.main) := by
  intro h
  let A : Fin 1 → Mat 1 := fun _ => 1
  have hnr : ∀ j, Nonresonant (A j) := by
    intro j a ha b hb k hk
    simp only [A, spectrum.one_eq] at ha hb
    rw [Set.mem_singleton_iff] at ha hb
    rw [ha, hb, sub_self] at hk
    exact_mod_cast hk.symm
  obtain ⟨e⟩ := h 1 1 one_pos one_pos A hnr
  have hE : localExponential (1 : Mat 1) = 1 := by
    unfold localExponential
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal]
    have : NormedSpace.exp (fun _ : Fin 1 => 2 * (Real.pi : ℂ) * Complex.I) = fun _ => 1 := by
      funext i
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I]
    rw [this, Matrix.diagonal_one]
  let M : MultiplicativeTuples A :=
    ⟨fun _ => 1, fun j => ⟨1, by simp [conjugate, A, hE]⟩, by simp⟩
  have key : ∀ x : AdditiveSpace A, False := by
    intro x
    induction x using Quot.ind with
    | mk B =>
      obtain ⟨B, hB, hs⟩ := B
      obtain ⟨g, hg⟩ := hB 0
      have h0 : B 0 = 1 := by
        rw [← hg]; simp only [conjugate, A, mul_one]; exact g.mul_inv
      rw [Fin.sum_univ_one, h0] at hs
      have := congrFun (congrFun hs 0) 0
      simp at this
  exact key (e.symm (Quot.mk _ M))

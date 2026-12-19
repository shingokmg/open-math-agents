import OMAStatements.S_mo_495439
import Mathlib

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495439.main) := by
  intro h
  let R : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.mk₂ ℝ (fun u v => Matrix.of fun i j => u i * v j - v i * u j)
      (by intros; ext; simp; ring) (by intros; ext; simp; ring)
      (by intros; ext; simp; ring) (by intros; ext; simp; ring)
  have hRapp : ∀ u v, R u v = Matrix.of fun i j => u i * v j - v i * u j := fun _ _ => rfl
  have h1 : ∀ u v, R u v ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ := by
    intro u v
    rw [LieAlgebra.Orthogonal.mem_so, hRapp]
    ext i j
    simp
    ring
  have h2 : ∀ u, R u u = 0 := by
    intro u
    rw [hRapp]
    ext i j
    simp [mul_comm]
  have h3 : ∀ u v w, R u v *ᵥ w + R v w *ᵥ u + R w u *ᵥ v = 0 := by
    intro u v w
    rw [hRapp, hRapp, hRapp]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  obtain ⟨T, hso, hsym, hR⟩ := h 2 le_rfl R h1 h2 h3
  have hB : ∀ w u v x : Fin 2 → ℝ, x ⬝ᵥ (T w u *ᵥ v) = 0 := by
    intro w u v x
    have skew : ∀ u v x : Fin 2 → ℝ, x ⬝ᵥ (T w u *ᵥ v) = -(v ⬝ᵥ (T w u *ᵥ x)) := by
      intro u v x
      have hs : (T w u)ᵀ = -(T w u) := (LieAlgebra.Orthogonal.mem_so _ _ _).mp (hso w u)
      rw [dotProduct_mulVec, ← mulVec_transpose, hs, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    have sym : ∀ u v x : Fin 2 → ℝ, x ⬝ᵥ (T w u *ᵥ v) = x ⬝ᵥ (T w v *ᵥ u) :=
      fun u v x => by rw [hsym]
    linarith [skew u v x, sym u x v, skew x u v, sym x v u, skew v x u, sym v u x]
  have hT : ∀ w u v : Fin 2 → ℝ, T w u *ᵥ v = 0 := by
    intro w u v
    funext i
    have := hB w u v (Pi.single i 1)
    simpa using this
  have key := congrFun (congrArg (fun M => M *ᵥ (Pi.single 1 1 : Fin 2 → ℝ))
    (hR (Pi.single 0 1) (Pi.single 1 1))) 0
  simp only [sub_mulVec, hT, sub_zero] at key
  rw [hRapp] at key
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at key

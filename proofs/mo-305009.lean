import OMAStatements.S_mo_305009
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_305009.main := by
  intro A _
  let M : NonUnitalStarSubalgebra ℂ A := (⊥ : StarSubalgebra ℂ A).toNonUnitalStarSubalgebra
  have hM : ∀ x ∈ M, ∃ c : ℂ, algebraMap ℂ A c = x := by
    intro x hx
    exact StarSubalgebra.mem_bot.mp hx
  refine ⟨M, ⟨?_, ?_, ⟨pure 1, Filter.IsApproximateUnit.pure_one _, ?_⟩⟩⟩
  · have : (M : Set A) = Set.range (algebraMap ℂ A) := by
      ext x; constructor
      · intro hx; exact hM x hx
      · rintro ⟨c, rfl⟩; exact StarSubalgebra.mem_bot.mpr ⟨c, rfl⟩
    rw [this, ← Algebra.coe_linearMap]
    exact (LinearMap.range (Algebra.linearMap ℂ A)).closed_of_finiteDimensional
      |> fun h => by simpa [LinearMap.coe_range] using h
  · intro x hx y hy
    obtain ⟨c, rfl⟩ := hM x hx
    exact Algebra.commutes c y
  · rw [Filter.mem_pure]
    exact StarSubalgebra.mem_bot.mpr ⟨1, map_one _⟩

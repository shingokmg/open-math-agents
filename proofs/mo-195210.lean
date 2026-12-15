import OMAStatements.S_mo_195210
import Mathlib

namespace OMA.S_mo_195210.Pf
open OMA.S_mo_195210

abbrev F := FreeGroup Bool
abbrev A := MonoidAlgebra ℚ F
abbrev ga : F := FreeGroup.of true
abbrev gb : F := FreeGroup.of false

noncomputable abbrev y : A := MonoidAlgebra.of ℚ F ga + MonoidAlgebra.of ℚ F gb
noncomputable abbrev x : A := y * y

/-- The character sending both generators to `s`. -/
noncomputable def chi (s : ℚˣ) : A →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ F ((Units.coeHom ℚ).comp (FreeGroup.lift fun _ => s))

lemma chi_y (s : ℚˣ) : chi s y = 2 * (s : ℚ) := by
  simp [chi, y, two_mul]

lemma x_expand : x = MonoidAlgebra.single (ga * ga) 1 + MonoidAlgebra.single (ga * gb) 1 +
    MonoidAlgebra.single (gb * ga) 1 + MonoidAlgebra.single (gb * gb) 1 := by
  simp only [x, y, MonoidAlgebra.of_apply, add_mul, mul_add, MonoidAlgebra.single_mul_single,
    mul_one]
  abel

lemma coeff_aa : x.coeff (ga * ga) = 1 := by
  rw [x_expand]
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]
  have h1 : ga * gb ≠ ga * ga := by decide
  have h2 : gb * ga ≠ ga * ga := by decide
  have h3 : gb * gb ≠ ga * ga := by decide
  simp [h1, h2, h3]

lemma coeff_bb : x.coeff (gb * gb) = 1 := by
  rw [x_expand]
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]
  have h1 : ga * gb ≠ gb * gb := by decide
  have h2 : gb * ga ≠ gb * gb := by decide
  have h3 : ga * ga ≠ gb * gb := by decide
  simp [h1, h2, h3]

lemma not_scalar : x ∉ Set.range (algebraMap ℚ A) := by
  rintro ⟨c, hc⟩
  have := coeff_aa
  rw [← hc] at this
  have h1 : (1 : F) ≠ ga * ga := by decide
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.coeff_single] at this
  simp [h1] at this

lemma not_cyclic : ¬ ∃ g, SupportedInZPowers x g := by
  rintro ⟨g, hg⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg _ (by rw [coeff_aa]; norm_num))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg _ (by rw [coeff_bb]; norm_num))
  have hc : (ga * ga) * (gb * gb) = (gb * gb) * (ga * ga) := by
    rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
  exact absurd hc (by decide)

end OMA.S_mo_195210.Pf

open OMA.S_mo_195210 OMA.S_mo_195210.Pf in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195210.main) := by
  intro h
  have hc := (h ℚ Bool x not_scalar).2 not_cyclic
  have hy : y ∈ Subalgebra.centralizer ℚ {x} := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro g rfl
    simp only [x, mul_assoc]
  rw [hc] at hy
  have hle : Algebra.adjoin ℚ {x} ≤ AlgHom.equalizer (chi 1) (chi (-1)) := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    show chi 1 x = chi (-1) x
    simp only [x, map_mul, chi_y]
    push_cast; ring
  have := hle hy
  change chi 1 y = chi (-1) y at this
  rw [chi_y, chi_y] at this
  norm_num at this

import OMAStatements.S_mo_450746
import Mathlib

namespace OMA.S_mo_450746.Proof
open OMA.S_mo_450746 FirstOrder
universe u

lemma realize_graph {ι : ℕ → Type} (ops : Operations.{u} ι) (n : ℕ) (r : ι n)
    (xs : Fin (n + 1) → Ordinal.{u}) (y : Ordinal.{u}) :
    (letI := graphStructure ops; (graphFormula n r).Realize xs (fun _ => y)) ↔
      ops n r xs = some y := by
  letI := graphStructure ops
  simp only [graphFormula, Language.BoundedFormula.Realize]
  show ops n r (Fin.init (α := fun _ => Ordinal.{u}) _) = some _ ↔ _
  have key : ∀ g : Fin (n + 2) → Ordinal.{u}, (∀ i : Fin (n + 1), g i.castSucc = xs i) →
      Fin.init (α := fun _ => Ordinal.{u}) g = xs := fun g hg => funext fun i => hg i
  rw [key _ (fun i => by simp)]
  simp

noncomputable def fsk {ι : ℕ → Type} (ops : Operations.{u} ι) :
    ∀ n, ι n → (Fin (n + 1) → Ordinal.{u}) → Ordinal.{u} :=
  fun n r xs => (ops n r xs).getD (xs 0)

lemma closed_iff {ι : ℕ → Type} (ops : Operations.{u} ι) (S : Set Ordinal.{u}) :
    OpClosed ops S ↔ ∀ n r xs, (∀ i, xs i ∈ S) → fsk ops n r xs ∈ S := by
  constructor
  · intro h n r xs hxs
    unfold fsk
    cases e : ops n r xs with
    | none => simpa using hxs 0
    | some y => simpa using h n r xs y hxs e
  · intro h n r xs y hxs e
    have := h n r xs hxs
    simpa [fsk, e] using this

theorem main_proof : type_of% @OMA.S_mo_450746.main.{u} := by
  intro ι ops
  letI := graphStructure ops
  refine ⟨fsk ops, fun n r xs y => realize_graph ops n r xs y, ?_, fun S => closed_iff ops S, ?_⟩
  · intro n r xs h
    rw [Language.BoundedFormula.realize_ex] at h
    obtain ⟨y, hy⟩ := h
    have hy' : (graphFormula n r).Realize xs (fun _ => y) := by
      convert hy using 2
      rename_i i; fin_cases i; rfl
    have e := (realize_graph ops n r xs y).1 hy'
    rw [realize_graph]
    simp [fsk, e]
  · intro A
    have : (OpClosed ops) = (fun S => ∀ n r xs, (∀ i, xs i ∈ S) → fsk ops n r xs ∈ S) :=
      funext fun S => propext (closed_iff ops S)
    rw [this]

end OMA.S_mo_450746.Proof

theorem OMA.solution : type_of% @OMA.S_mo_450746.main :=
  OMA.S_mo_450746.Proof.main_proof

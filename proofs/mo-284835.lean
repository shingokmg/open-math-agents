import OMAStatements.S_mo_284835
import Mathlib

open OMA.S_mo_284835 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284835.main) := by
  intro H
  have hC : OMA.S_mo_284835.IsClub (Set.univ : Set Ordinal) :=
    ⟨isClosed_univ, fun α => ⟨Order.succ α, trivial, Order.lt_succ α⟩⟩
  obtain ⟨α, -, β, -, hab, h⟩ :=
    H (fun α => {α}) (fun α => bddAbove_singleton) Set.univ hC
  have : α ∈ ({β} : Set Ordinal) ∩ Set.Iio α := by
    rw [h]; exact Set.mem_singleton α
  exact lt_irrefl α this.2

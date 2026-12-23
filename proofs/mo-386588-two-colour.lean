import OMAStatements.S_mo_386588_two_colour
import Mathlib

namespace OMA.P_mo_386588_two_colour

open OMA.S_mo_386588_two_colour

lemma bool3 {x y z : Bool} (h1 : x ≠ y) (h2 : y ≠ z) : x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

lemma part1 : Avoids 11 (fun x => decide (x ∈ ({1, 3, 4, 5, 9} : Finset ℕ))) := by
  intro b xs hnd hxs hsum
  have key : ∀ b : Bool, ∀ s ∈ ((Finset.range 11).filter
      (fun x => 0 < x ∧ decide (x ∈ ({1, 3, 4, 5, 9} : Finset ℕ)) = b)).powerset,
      ∑ x ∈ s, x ≠ 11 := by decide
  have hsub : xs.toFinset ⊆ (Finset.range 11).filter
      (fun x => 0 < x ∧ decide (x ∈ ({1, 3, 4, 5, 9} : Finset ℕ)) = b) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨h1, h2, h3⟩ := hxs x hx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨h2, h1, h3⟩
  have := key b xs.toFinset (Finset.mem_powerset.mpr hsub)
  rw [List.sum_toFinset _ hnd, List.map_id'] at this
  exact this hsum

lemma part2 : ¬ Avoids 11 (fun _ => false) := by
  intro h
  exact h false [1, 10] (by decide)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> simp) rfl

lemma part3 (n : ℕ) (hn : 12 ≤ n) (c : ℕ → Bool) : ¬ Avoids n c := by
  intro h
  have pair : ∀ x, 0 < x → x < n → 2 * x ≠ n → c x ≠ c (n - x) := by
    intro x hx0 hxn h2 hc
    apply h (c x) [x, n - x]
    · simp only [List.nodup_cons, List.mem_cons, or_false,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      omega
    · intro y hy
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨hx0, hxn, rfl⟩
      · exact ⟨by omega, by omega, hc.symm⟩
    · simp only [List.sum_cons, List.sum_nil]
      omega
  have triple : ∀ a b d, 0 < a → 0 < b → 0 < d → a ≠ b → a ≠ d → b ≠ d → a + b + d = n →
      c a = c b → c b = c d → False := by
    intro a b d ha hb hd hab had hbd hs h1 h2
    apply h (c a) [a, b, d]
    · simp only [List.nodup_cons, List.mem_cons, or_false,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      omega
    · intro y hy
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨ha, by omega, rfl⟩
      · exact ⟨hb, by omega, h1.symm⟩
      · exact ⟨hd, by omega, (h1.trans h2).symm⟩
    · simp only [List.sum_cons, List.sum_nil]
      omega
  have step : ∀ a b, 0 < a → 0 < b → a ≠ b → 2 * (a + b) < n → c a = c b →
      c (a + b) = c a := by
    intro a b ha hb hab hlt hc
    have h1 : c (n - (a + b)) ≠ c a := by
      intro he
      exact triple a b (n - (a + b)) ha hb (by omega) hab (by omega) (by omega) (by omega)
        hc (hc.symm.trans he.symm)
    have h2 : c (a + b) ≠ c (n - (a + b)) := pair (a + b) (by omega) (by omega) (by omega)
    exact bool3 h2 h1
  set K := (n - 1) / 2 with hK
  have hK1 : 2 * K < n := by omega
  have hK2 : n ≤ 2 * K + 2 := by omega
  have hK5 : 5 ≤ K := by omega
  by_cases h21 : c 2 = c 1
  · -- Case A: 1, 2, ..., K all have the colour of 1
    have hA : ∀ k, 1 ≤ k → k ≤ K → c k = c 1 := by
      intro k
      induction k with
      | zero => intro h0; omega
      | succ k ih =>
        intro _ hk
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · interval_cases k
          · rfl
          · exact h21
        · have := step 1 k (by norm_num) (by omega) (by omega) (by omega) (ih (by omega) (by omega)).symm
          rw [show 1 + k = k + 1 by omega] at this
          exact this
    exact triple K (K - 1) (n - 2 * K + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      ((hA K (by omega) le_rfl).trans (hA (K - 1) (by omega) (by omega)).symm)
      ((hA (K - 1) (by omega) (by omega)).trans (hA (n - 2 * K + 1) (by omega) (by omega)).symm)
  · by_cases h32 : c 3 = c 2
    · -- Case B1: 2, 3, ..., K all have the colour of 2
      have h42 : c 4 = c 2 := by
        by_contra h4
        have h41 : c 4 = c 1 := bool3 h4 h21
        have e1 := step 1 4 (by norm_num) (by norm_num) (by norm_num) (by omega) h41.symm
        have e2 := step 2 3 (by norm_num) (by norm_num) (by norm_num) (by omega) h32.symm
        exact h21 ((e2.symm.trans e1))
      have hB : ∀ k, 2 ≤ k → k ≤ K → c k = c 2 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk2 hk
          rcases Nat.lt_or_ge k 5 with hk5 | hk5
          · interval_cases k
            · rfl
            · exact h32
            · exact h42
          · have := step 2 (k - 2) (by norm_num) (by omega) (by omega) (by omega)
              (ih (k - 2) (by omega) (by omega) (by omega)).symm
            rw [show 2 + (k - 2) = k by omega] at this
            exact this
      exact triple K (K - 1) (n - 2 * K + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
        ((hB K (by omega) le_rfl).trans (hB (K - 1) (by omega) (by omega)).symm)
        ((hB (K - 1) (by omega) (by omega)).trans (hB (n - 2 * K + 1) (by omega) (by omega)).symm)
    · -- Case B2: 1 and 3, 4, ..., K all have the colour of 1
      have h31 : c 3 = c 1 := bool3 h32 h21
      have hC : ∀ k, 3 ≤ k → k ≤ K → c k = c 1 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk3 hk
          rcases Nat.lt_or_ge k 4 with hk4 | hk4
          · interval_cases k
            exact h31
          · have := step 1 (k - 1) (by norm_num) (by omega) (by omega) (by omega)
              (ih (k - 1) (by omega) (by omega) (by omega)).symm
            rw [show 1 + (k - 1) = k by omega] at this
            exact this
      rcases Nat.lt_or_ge n (2 * K + 2) with hodd | heven
      · -- n = 2K + 1, K ≥ 6: K + (K - 2) + 3 = n
        exact triple K (K - 2) 3 (by omega) (by omega) (by norm_num) (by omega) (by omega)
          (by omega) (by omega)
          ((hC K (by omega) le_rfl).trans (hC (K - 2) (by omega) (by omega)).symm)
          ((hC (K - 2) (by omega) (by omega)).trans h31.symm)
      · -- n = 2K + 2: K + (K - 1) + 3 = n
        exact triple K (K - 1) 3 (by omega) (by omega) (by norm_num) (by omega) (by omega)
          (by omega) (by omega)
          ((hC K (by omega) le_rfl).trans (hC (K - 1) (by omega) (by omega)).symm)
          ((hC (K - 1) (by omega) (by omega)).trans h31.symm)

end OMA.P_mo_386588_two_colour

theorem OMA.solution : type_of% @OMA.S_mo_386588_two_colour.main :=
  ⟨⟨_, OMA.P_mo_386588_two_colour.part1⟩, OMA.P_mo_386588_two_colour.part2,
    fun n hn c => OMA.P_mo_386588_two_colour.part3 n hn c⟩

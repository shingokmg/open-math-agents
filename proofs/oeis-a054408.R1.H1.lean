import OMAReductions.R_oeis_a054408_R1

namespace OMA.A054408

open OMA.S_oeis_a054408 OMA.R_oeis_a054408_R1

private abbrev canAppend (s : ℕ) (U : Finset ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ U ∧ (s + m).Prime

private theorem extension_exists (s : ℕ) (U : Finset ℕ) : ∃ m, canAppend s U m := by
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (s + U.sup id + 1)
  refine ⟨p - s, by omega, ?_, ?_⟩
  · intro hmem
    have hle : p - s ≤ U.sup id := Finset.le_sup (f := id) hmem
    omega
  · have hadd : s + (p - s) = p := by omega
    simpa only [hadd] using hp

private def leastExtension (s : ℕ) (U : Finset ℕ) : ℕ :=
  Nat.find (extension_exists s U)

-- The state after n terms consists of the partial sum and the finite set of used terms.
private def history : ℕ → ℕ × Finset ℕ
  | 0 => (0, ∅)
  | n + 1 =>
    let prev := history n
    let m := leastExtension prev.1 prev.2
    (prev.1 + m, insert m prev.2)

private def sequence : ℕ → ℕ
  | 0 => 0
  | n + 1 => leastExtension (history n).1 (history n).2

private theorem history_spec (n : ℕ) :
    history n = (partialSum sequence n, used sequence n) := by
  induction n with
  | zero => simp [history, partialSum_zero, used_zero]
  | succ n ih =>
    rw [partialSum_succ, used_succ]
    change ((history n).1 + sequence (n + 1), insert (sequence (n + 1)) (history n).2) =
      (partialSum sequence n + sequence (n + 1), insert (sequence (n + 1)) (used sequence n))
    rw [ih]

theorem greedy_exists : ∃ a : ℕ → ℕ, IsGreedy a := by
  refine ⟨sequence, fun n => ?_⟩
  have hsum : (history n).1 = partialSum sequence n := congrArg Prod.fst (history_spec n)
  have hused : (history n).2 = used sequence n := congrArg Prod.snd (history_spec n)
  have helig (m : ℕ) : eligible sequence n m ↔ canAppend (history n).1 (history n).2 m := by
    simp only [eligible, canAppend, hsum, hused]
  exact ⟨(helig _).mpr (Nat.find_spec (extension_exists _ _)),
    fun m hm => Nat.find_min' (extension_exists _ _) ((helig m).mp hm)⟩

end OMA.A054408

theorem OMA.solution : OMA.R_oeis_a054408_R1.H1 := OMA.A054408.greedy_exists


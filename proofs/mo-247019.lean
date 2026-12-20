import OMAStatements.S_mo_247019
import Mathlib

namespace OMA.S_mo_247019.Proof

open OMA.S_mo_247019

/-- The minimal points: `y = 0`, `z = v = 0`, `x i = t i`, `u i = m - t i`. -/
def pmin {n : ℕ} (m : ℕ) (t : Fin n → Fin (m + 1)) : Point n :=
  ⟨fun i => (t i : ℕ), fun _ => 0, fun i => m - (t i : ℕ), fun _ => 0, 0⟩

theorem point_ext {n : ℕ} {p q : Point n} (hx : ∀ i, p.x i = q.x i) (hz : ∀ i, p.z i = q.z i)
    (hu : ∀ i, p.u i = q.u i) (hv : ∀ i, p.v i = q.v i) (hy : p.y = q.y) : p = q := by
  cases p; cases q
  simp only at hx hz hu hv hy
  have h1 := funext hx; have h2 := funext hz; have h3 := funext hu; have h4 := funext hv
  subst h1 h2 h3 h4 hy; rfl

theorem pmin_inj {n m : ℕ} : Function.Injective (pmin (n := n) m) := by
  intro s t h
  funext i
  have := congrArg (fun p : Point n => p.x i) h
  simp only [pmin] at this
  exact Fin.ext this

/-- A member of a lead cover dividing a minimal point equals it. -/
theorem key {n m : ℕ} (hm : 0 < m) (g h : Point n) (hgh : SameFiber m g h) (hne : g ≠ h)
    (t : Fin n → Fin (m + 1)) (hd : Divides g (pmin m t)) : g = pmin m t := by
  obtain ⟨hy, hd⟩ := hd
  simp only [pmin] at hy hd
  have gy : g.y = 0 := by omega
  by_cases hhy : h.y = 0
  · exfalso; apply hne
    apply point_ext
    · intro i; have := hgh i; have := hd i; rw [gy, hhy] at *; simp at *; omega
    · intro i; have := hgh i; have := hd i; rw [gy, hhy] at *; simp at *; omega
    · intro i; have := hgh i; have := hd i; rw [gy, hhy] at *; simp at *; omega
    · intro i; have := hgh i; have := hd i; rw [gy, hhy] at *; simp at *; omega
    · rw [gy, hhy]
  · have hmy : m ≤ m * h.y := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hhy)
    apply point_ext
    · intro i; have := hgh i; have := hd i; have := (t i).isLt; rw [gy] at *; simp [pmin] at *
      generalize m * h.y = w at *; omega
    · intro i; have := hd i; simp [pmin]; omega
    · intro i; have := hgh i; have := hd i; have := (t i).isLt; rw [gy] at *; simp [pmin] at *
      generalize m * h.y = w at *; omega
    · intro i; have := hd i; simp [pmin]; omega
    · simp [pmin, gy]

theorem solution_main :
    ∀ n m : ℕ, 0 < n → 0 < m →
    (∀ G : Finset (Point n), LeadCover m G → (m + 1)^n ≤ G.card) ∧
    (∃ G : Finset (Point n), LeadCover m G ∧ G.card = (m + 1)^n ∧
      ∀ g ∈ G, ∃ h, SameFiber m g h ∧ g.y < h.y) ∧
    (∀ b c d : Fin n → ℕ, ∃ j : Fin n, (∀ i, d j ≤ d i) ∧
      let k := d j / m
      (∀ p, Feasible m b c d p → p.y ≤ k) ∧
      ((∃ p, Feasible m b c d p) ↔ ∀ i, d i ≤ b i + c i + m * k) ∧
      ((∀ i, d i ≤ b i + c i + m * k) →
        Feasible m b c d (fill m b c d k) ∧ (fill m b c d k).y = k)) := by
  intro n m hn hm
  -- partner of a minimal point with larger `y`
  have partner : ∀ t : Fin n → Fin (m + 1),
      SameFiber m (pmin m t) ⟨fun _ => 0, fun i => (t i : ℕ), fun _ => 0,
        fun i => m - (t i : ℕ), 1⟩ := by
    intro t i
    have := (t i).isLt
    simp [pmin]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro G hG
    classical
    have hsel : ∀ t : Fin n → Fin (m + 1), ∃ g ∈ G, Divides g (pmin m t) := fun t =>
      hG.2 _ _ (partner t) (by simp [pmin])
    choose f hfG hfd using hsel
    have hfeq : ∀ t, f t = pmin m t := by
      intro t
      obtain ⟨h, hgh, hne⟩ := hG.1 _ (hfG t)
      exact key hm _ h hgh hne t (hfd t)
    have hinj : Function.Injective f := by
      intro s t hst
      rw [hfeq, hfeq] at hst
      exact pmin_inj hst
    calc (m + 1) ^ n = Fintype.card (Fin n → Fin (m + 1)) := by simp
      _ = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ G.card := Finset.card_le_card (by
          intro g hg
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hg
          exact hfG t)
  · classical
    refine ⟨Finset.univ.image (pmin m), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro g hg
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hg
      exact ⟨_, partner t, fun h => by
        have := congrArg Point.y h; simp [pmin] at this⟩
    · intro p q hpq hlt
      have hge : ∀ i, m ≤ p.x i + p.u i := by
        intro i
        have := (hpq i).2.2
        have h1 : m * p.y + m ≤ m * q.y := by
          have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
          simpa [Nat.mul_succ] using this
        omega
      refine ⟨pmin m (fun i => ⟨min (p.x i) m, by omega⟩), Finset.mem_image_of_mem _
        (Finset.mem_univ _), ?_⟩
      refine ⟨by simp [pmin], fun i => ?_⟩
      have := hge i
      simp only [pmin]
      omega
    · rw [Finset.card_image_of_injective _ pmin_inj, Finset.card_univ]
      simp
    · intro g hg
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hg
      exact ⟨_, partner t, by simp [pmin]⟩
  · intro b c d
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ d
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    have hjm : ∀ i, d j ≤ d i := fun i => hj i (Finset.mem_univ _)
    refine ⟨j, hjm, ?_⟩
    intro k
    have hk : m * k ≤ d j := Nat.mul_div_le (d j) m
    have hfill : (∀ i, d i ≤ b i + c i + m * k) →
        Feasible m b c d (fill m b c d k) ∧ (fill m b c d k).y = k := by
      intro h
      refine ⟨fun i => ?_, rfl⟩
      have := h i; have := hjm i
      simp only [fill]
      generalize m * k = w at *
      omega
    refine ⟨?_, ⟨?_, ?_⟩, hfill⟩
    · intro p hp
      have := (hp j).2.2
      exact (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega)
    · rintro ⟨p, hp⟩ i
      have hpy : p.y ≤ k := by
        have := (hp j).2.2
        exact (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega)
      have := hp i
      have := Nat.mul_le_mul_left m hpy
      omega
    · intro h
      exact ⟨_, (hfill h).1⟩

end OMA.S_mo_247019.Proof

theorem OMA.solution : type_of% @OMA.S_mo_247019.main := OMA.S_mo_247019.Proof.solution_main

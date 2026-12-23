import OMAStatements.S_mo_476598
import Mathlib

namespace OMA.P_mo_476598

open OMA.S_mo_476598 FormalMultilinearSeries

lemma step_zero : step 0 = 0 := by simp [step]

lemma reach_step (n : ℕ) : (∃ k, step^[k] (step n) = 0) ↔ (∃ k, step^[k] n = 0) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      subst hk
      exact ⟨0, by simp [step_zero]⟩
    | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩

lemma coeff_eq {g : ℂ → ℂ} {a : ℕ → ℂ}
    (h1 : HasFPowerSeriesOnBall g (ofScalars ℂ a) 0 1)
    (h2 : HasFPowerSeriesOnBall g (ofScalars ℂ (fun n => a (step n))) 0 1) :
    ∀ n, a (step n) = a n := by
  have h := h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  rw [ofScalars_series_eq_iff] at h
  intro n
  exact (congrFun h n).symm

lemma value_zero {g : ℂ → ℂ} {a : ℕ → ℂ} (h1 : HasFPowerSeriesOnBall g (ofScalars ℂ a) 0 1) :
    g 0 = a 0 := by
  rw [← h1.coeff_zero (fun _ => 0), ofScalars_apply_zero]
  simp

lemma mem_ball_one {x : ℂ} (hx : ‖x‖ < 1) : x ∈ Metric.eball (0 : ℂ) 1 := by
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
  exact hx

lemma forward (hall : ∀ n : ℕ, ∃ k : ℕ, step^[k] n = 0) (g : ℂ → ℂ → ℂ) (hg : Stationary g)
    (x y : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : g x y = g 0 y / (1 - x) := by
  obtain ⟨a, h1, h2⟩ := hg y hy
  have hs := coeff_eq h1 h2
  have hiter : ∀ k n, a (step^[k] n) = a n := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k ih => intro n; rw [Function.iterate_succ_apply, ih, hs]
  have hconst : ∀ n, a n = a 0 := by
    intro n
    obtain ⟨k, hk⟩ := hall n
    rw [← hiter k n, hk]
  have h0 : g 0 y = a 0 := value_zero h1
  have hsum := h1.hasSum (mem_ball_one hx)
  simp only [ofScalars_apply_eq, hconst, zero_add, smul_eq_mul] at hsum
  have hgeom := (hasSum_geometric_of_norm_lt_one hx).mul_left (a 0)
  rw [hsum.unique hgeom, h0, div_eq_mul_inv]

lemma backward (H : ∀ g : ℂ → ℂ → ℂ, Stationary g →
      ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → g x y = g 0 y / (1 - x)) :
    ∀ n : ℕ, ∃ k : ℕ, step^[k] n = 0 := by
  classical
  by_contra hne
  simp only [not_forall, not_exists] at hne
  obtain ⟨n0, hn0⟩ := hne
  set a : ℕ → ℂ := fun n => if ∃ k, step^[k] n = 0 then 0 else 1 with ha_def
  have ha : ∀ n, a (step n) = a n := by
    intro n
    simp only [ha_def, reach_step]
  set p : FormalMultilinearSeries ℂ ℂ ℂ := ofScalars ℂ a with hp
  have hrad : (1 : ENNReal) ≤ p.radius := by
    have := p.le_radius_of_bound 1 (r := 1) (fun n => by
      rw [hp, ofScalars_norm]
      simp only [ha_def]
      split_ifs <;> simp)
    simpa using this
  have hball : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).mono zero_lt_one hrad
  have hstep : ofScalars ℂ (fun n => a (step n)) = p := by
    rw [hp]
    congr 1
    funext n
    exact ha n
  have hstat : Stationary (fun x _ => p.sum x) := by
    intro y _
    exact ⟨a, hball, by rw [hstep]; exact hball⟩
  have ha0 : a 0 = 0 := by
    simp only [ha_def]
    rw [if_pos ⟨0, rfl⟩]
  have hzero : ∀ x : ℂ, ‖x‖ < 1 → p.sum x = 0 := by
    intro x hx
    have h : p.sum x = p.sum 0 / (1 - x) := H _ hstat x 0 hx (by simp)
    rw [h, value_zero hball, ha0, zero_div]
  have hpz : p = 0 := by
    apply HasFPowerSeriesAt.eq_zero (x := (0 : ℂ))
    apply hball.hasFPowerSeriesAt.congr
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with x hx
    rw [Pi.zero_apply]
    exact hzero x (by simpa using hx)
  have hn : a n0 = 0 := by
    have h := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q n0) hpz
    simp only [hp] at h
    exact (ofScalars_eq_zero (E := ℂ) (c := a) n0).mp h
  have : ¬ ∃ k, step^[k] n0 = 0 := by
    rintro ⟨k, hk⟩
    exact hn0 k hk
  simp only [ha_def, if_neg this] at hn
  exact one_ne_zero hn

end OMA.P_mo_476598

theorem OMA.solution : type_of% @OMA.S_mo_476598.main :=
  ⟨fun h g hg x y hx hy => OMA.P_mo_476598.forward h g hg x y hx hy, OMA.P_mo_476598.backward⟩

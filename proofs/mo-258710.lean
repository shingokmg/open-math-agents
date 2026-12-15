import OMAStatements.S_mo_258710
import Mathlib

namespace OMA.S_mo_258710

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma scale_anti {n k : ℕ} (h : n ≤ k) : scale k ≤ scale n := by
  unfold scale
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right h 1

lemma recip_tail (n : ℕ) : CauchyTail reciprocal n n := by
  intro k m hk hm
  have h1 : (0 : ℚ) < reciprocal k := by unfold reciprocal; positivity
  have h2 : (0 : ℚ) < reciprocal m := by unfold reciprocal; positivity
  have h3 : reciprocal k ≤ reciprocal n := by
    unfold reciprocal; apply one_div_le_one_div_of_le (by positivity); have : (n:ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have h4 : reciprocal m ≤ reciprocal n := by
    unfold reciprocal; apply one_div_le_one_div_of_le (by positivity); have : (n:ℚ) ≤ m := by exact_mod_cast hm
    linarith
  rw [abs_le]; constructor <;> linarith

def haltsP (n : ℕ) (b : Bool) : Prop :=
  (b = true ↔ (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom)

end OMA.S_mo_258710

open OMA.S_mo_258710 in
theorem OMA.solution : type_of% @OMA.S_mo_258710.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X P h
    choose f hf using h
    exact ⟨f, hf⟩
  · refine ⟨fun X P h => ⟨fun n => (h n).val, fun n => (h n).property⟩, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro u hu
      choose f hf using hu
      exact ⟨f, hf⟩
    · exact ⟨fun n => ⟨n, recip_tail n⟩, fun n => rfl⟩
  · refine ⟨haltsP, fun n => ?_, fun f hf hc => ?_⟩
    · classical
      exact ⟨decide ((Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom),
        by simp [haltsP]⟩
    · apply ComputablePred.halting_problem 0
      rw [ComputablePred.computable_iff]
      refine ⟨fun c => f (Encodable.encode c), hc.comp Computable.encode, ?_⟩
      funext c
      have := hf (Encodable.encode c)
      simp only [haltsP, Denumerable.ofNat_encode] at this
      exact propext this.symm
  · intro X _ A x d p test _ _
    by_cases hd : 0 < d
    · refine ⟨fun _ => (p 0).val, fun _ => (p 0).property.1, fun n k m _ _ => ?_,
        fun _ _ _ => hd⟩
      simp only [dist_self]; have := scale_pos n; linarith
    · push Not at hd
      have hpx : ∀ n, dist x (p n).val < scale n := fun n => by
        have := (p n).property.2; linarith
      have hlim : Filter.Tendsto (fun n => (p n).val) Filter.atTop (nhds x) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (g := scale) (fun n => dist_nonneg) (fun n => ?_) ?_
        · rw [dist_comm]; exact (hpx n).le
        · have : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have e : scale = fun n : ℕ => 1 / ((n : ℝ) + 1) := rfl
          rw [e]; exact this
      refine ⟨fun n => (p n).val, fun n => (p n).property.1, fun n k m hk hm => ?_, ?_⟩
      · have e1 := hpx k; have e2 := hpx m
        have e3 := scale_anti hk; have e4 := scale_anti hm; have e5 := scale_pos n
        calc dist (p k).val (p m).val ≤ dist (p k).val x + dist x (p m).val := dist_triangle _ _ _
          _ ≤ 4 * scale n := by rw [dist_comm]; linarith
      · intro a ha hpos
        have := tendsto_nhds_unique ha hlim
        subst this; simp at hpos
  · intro X _ A x d hA hloc
    obtain ⟨a0, ha0, -⟩ := hloc.2 1 one_pos
    by_cases hd : 0 < d
    · exact ⟨a0, ha0, fun _ => hd⟩
    · push Not at hd
      have hx : x ∈ closure A := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨a, ha, hda⟩ := hloc.2 ε hε
        exact ⟨a, ha, by linarith⟩
      rw [hA.isClosed.closure_eq] at hx
      exact ⟨x, hx, fun h => by simp at h⟩

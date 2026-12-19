import OMAStatements.S_mo_390407
import Mathlib

namespace OMA.S_mo_390407.Proof

open OMA.S_mo_390407

variable {Op X Y Z A : Type} {ar : Op → ℕ}

theorem subst_var (t : Term ar X) : substTerm Term.var t = t := by
  induction t with
  | var x => rfl
  | app o f ih =>
    show Term.app o (fun i => substTerm Term.var (f i)) = Term.app o f
    congr 1
    funext i
    exact ih i

theorem subst_comp (σ : X → Term ar Y) (τ : Y → Term ar Z) (t : Term ar X) :
    substTerm τ (substTerm σ t) = substTerm (fun x => substTerm τ (σ x)) t := by
  induction t with
  | var x => rfl
  | app o f ih =>
    show Term.app o (fun i => substTerm τ (substTerm σ (f i))) =
      Term.app o (fun i => substTerm (fun x => substTerm τ (σ x)) (f i))
    congr 1
    funext i
    exact ih i

theorem encode_well (t : Term ar X) : Well ar (encode (Op := Op) t) := by
  induction t with
  | var x => exact Well.atom x
  | app o f ih => exact Well.app o (fun i => encode (f i)) ih

theorem pack_inj : ∀ {n : ℕ} (f g : Fin n → Datum Op X), pack f = pack g → f = g
  | 0, f, g, _ => funext fun i => i.elim0
  | n + 1, f, g, h => by
    change Datum.pair (f 0) (pack fun i => f i.succ) =
      Datum.pair (g 0) (pack fun i => g i.succ) at h
    obtain ⟨h0, h1⟩ := Datum.pair.inj h
    have h2 := pack_inj _ _ h1
    funext i
    refine Fin.cases h0 (fun j => congrFun h2 j) i

theorem encode_inj : ∀ (t s : Term ar X), encode (Op := Op) t = encode s → t = s := by
  intro t
  induction t with
  | var x =>
    intro s h
    cases s with
    | var y =>
      have : x = y := Datum.atom.inj h
      rw [this]
    | app o g =>
      change Datum.atom x = Datum.pair _ _ at h
      cases h
  | app o f ih =>
    intro s h
    cases s with
    | var y =>
      change Datum.pair _ _ = Datum.atom y at h
      cases h
    | app o' g =>
      change Datum.pair (Datum.symbol o) (pack fun i => encode (f i)) =
        Datum.pair (Datum.symbol o') (pack fun i => encode (g i)) at h
      obtain ⟨h0, h1⟩ := Datum.pair.inj h
      have ho : o = o' := Datum.symbol.inj h0
      subst ho
      have h2 := pack_inj _ _ h1
      congr 1
      funext i
      exact ih i (g i) (congrFun h2 i)

theorem decode_exists {d : Datum Op X} (h : Well ar d) : ∃ t : Term ar X, encode t = d := by
  induction h with
  | atom x => exact ⟨Term.var x, rfl⟩
  | app o f h ih =>
    choose t ht using ih
    refine ⟨Term.app o t, ?_⟩
    change Datum.pair (Datum.symbol o) (pack fun i => encode (t i)) =
      Datum.pair (Datum.symbol o) (pack f)
    congr 2
    funext i
    exact ht i

theorem subst_pack (σ : X → Datum Op Y) :
    ∀ {n : ℕ} (f : Fin n → Datum Op X), substData σ (pack f) = pack (fun i => substData σ (f i))
  | 0, f => rfl
  | n + 1, f => by
    change Datum.pair (substData σ (f 0)) (substData σ (pack fun i => f i.succ)) =
      Datum.pair (substData σ (f 0)) (pack fun i => substData σ (f i.succ))
    rw [subst_pack σ (fun i => f i.succ)]

theorem encode_subst (σ : X → Term ar Y) (t : Term ar X) :
    encode (Op := Op) (substTerm σ t) = substData (fun x => encode (σ x)) (encode t) := by
  induction t with
  | var x => rfl
  | app o f ih =>
    change Datum.pair (Datum.symbol o) (pack fun i => encode (substTerm σ (f i))) =
      Datum.pair (Datum.symbol o)
        (substData (fun x => encode (σ x)) (pack fun i => encode (f i)))
    rw [subst_pack]
    congr 2
    funext i
    exact ih i

theorem well_subst (σ : X → Datum Op Y) (hσ : ∀ x, Well ar (σ x)) {d : Datum Op X}
    (hd : Well ar d) : Well ar (substData σ d) := by
  induction hd with
  | atom x => exact hσ x
  | app o f h ih =>
    change Well ar (Datum.pair (Datum.symbol o) (substData σ (pack f)))
    rw [subst_pack]
    exact Well.app o _ ih

def fold (η : X → A) (op : (o : Op) → (Fin (ar o) → A) → A) : Term ar X → A
  | .var x => η x
  | .app o f => op o (fun i => fold η op (f i))

noncomputable def evalD (η : X → A) (op : (o : Op) → (Fin (ar o) → A) → A)
    (p : {d : Datum Op X // Well ar d}) : A :=
  fold η op (Classical.choose (decode_exists p.2))

theorem evalD_isEval (η : X → A) (op : (o : Op) → (Fin (ar o) → A) → A) :
    IsEvaluation η op (evalD (ar := ar) η op) := by
  constructor
  · intro x
    have hs := Classical.choose_spec (decode_exists (ar := ar) (Well.atom (Op := Op) x))
    have : Classical.choose (decode_exists (ar := ar) (Well.atom (Op := Op) x)) = Term.var x :=
      encode_inj _ _ hs
    unfold evalD
    rw [this]
    rfl
  · intro o f h
    have hs := Classical.choose_spec (decode_exists (Well.app o f h))
    have ht : ∀ i, encode (Classical.choose (decode_exists (h i))) = f i :=
      fun i => Classical.choose_spec (decode_exists (h i))
    have : Classical.choose (decode_exists (Well.app o f h)) =
        Term.app o (fun i => Classical.choose (decode_exists (h i))) := by
      apply encode_inj
      rw [hs]
      change Datum.pair (Datum.symbol o) (pack f) =
        Datum.pair (Datum.symbol o) (pack fun i => encode (Classical.choose (decode_exists (h i))))
      congr 2
      funext i
      exact (ht i).symm
    unfold evalD
    rw [this]
    rfl

theorem eval_unique (η : X → A) (op : (o : Op) → (Fin (ar o) → A) → A)
    (e₁ e₂ : {d : Datum Op X // Well ar d} → A)
    (h₁ : IsEvaluation η op e₁) (h₂ : IsEvaluation η op e₂) : e₁ = e₂ := by
  funext ⟨d, hd⟩
  induction hd with
  | atom x => rw [h₁.1, h₂.1]
  | app o f h ih => rw [h₁.2, h₂.2]; congr 1; funext i; exact ih i

end OMA.S_mo_390407.Proof

open OMA.S_mo_390407 OMA.S_mo_390407.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_390407.main := by
  intro Op ar
  refine ⟨fun t => subst_var t, fun σ τ t => subst_comp σ τ t, fun x => rfl,
    fun t => encode_well t, ?_, fun σ t => encode_subst σ t,
    fun σ d hσ hd => well_subst σ hσ hd, ?_⟩
  · intro X Y d hd
    choose σ hσ using fun x => decode_exists (hd x)
    refine ⟨σ, hσ, fun σ' h' => ?_⟩
    funext x
    exact encode_inj _ _ ((h' x).trans (hσ x).symm)
  · intro X A η op
    exact ⟨evalD η op, evalD_isEval η op, fun e he => eval_unique η op e _ he (evalD_isEval η op)⟩

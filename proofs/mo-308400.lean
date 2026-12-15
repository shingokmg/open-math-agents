import OMAStatements.S_mo_308400
import Mathlib

namespace OMA.S_mo_308400

lemma realizes_unique {a b n m : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Euc a)} {L : Geometry.SimplicialComplex ℝ (Euc b)}
    {eK : ↥K.space ≃ₜ Sphere n} {eL : ↥L.space ≃ₜ Sphere m}
    {p : ↥K.vertices → ↥L.vertices} {g g' : C(Sphere n, Sphere m)}
    (hg : Realizes eK eL p g) (hg' : Realizes eK eL p g') : g = g' := by
  ext1 y
  set x := eK.symm y with hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.2
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxs
  have e1 : ∑ i : ↥s, w i = 1 := by rw [Finset.sum_coe_sort s w]; exact hw1
  have e2 : ∑ i : ↥s, w i • (i : Euc a) = (x : Euc a) := by
    rw [Finset.sum_coe_sort s (fun y => w y • y)]; exact hwx
  have h1 := hg s hs ↥s (fun i => w i) (fun i => i) (fun i => i.2) x
    (fun i => hw0 _ i.2) e1 e2
  have h2 := hg' s hs ↥s (fun i => w i) (fun i => i) (fun i => i.2) x
    (fun i => hw0 _ i.2) e1 e2
  have h3 : eL.symm (g (eK x)) = eL.symm (g' (eK x)) := Subtype.ext (h1.trans h2.symm)
  have h4 := eL.symm.injective h3
  simpa [hx] using h4

end OMA.S_mo_308400

open OMA.S_mo_308400 in
theorem OMA.solution : type_of% @OMA.S_mo_308400.main := by
  intro a b n m K L hK hL eK eL h
  have : Finite ↥K.vertices := by
    rw [Geometry.SimplicialComplex.vertices_eq]
    exact (hK.biUnion fun s _ => s.finite_toSet).to_subtype
  have : Finite ↥L.vertices := by
    rw [Geometry.SimplicialComplex.vertices_eq]
    exact (hL.biUnion fun s _ => s.finite_toSet).to_subtype
  have : Finite ↥K.faces := hK.to_subtype
  choose P G hT hR hH using h
  let F : SphereMapClasses n m → (↥K.vertices → ↥L.vertices) :=
    fun c => P (Quotient.out (s := sphereMapSetoid n m) c)
  have hinj : Function.Injective F := by
    intro c d hcd
    have hcd' : P (Quotient.out (s := sphereMapSetoid n m) c) =
        P (Quotient.out (s := sphereMapSetoid n m) d) := hcd
    have hRd := hR (Quotient.out (s := sphereMapSetoid n m) d)
    rw [← hcd'] at hRd
    have hG := realizes_unique (hR (Quotient.out (s := sphereMapSetoid n m) c)) hRd
    have ec : c = Quotient.mk (sphereMapSetoid n m) (G (Quotient.out (s := sphereMapSetoid n m) c)) := by
      conv_lhs => rw [← Quotient.out_eq (s := sphereMapSetoid n m) c]
      exact Quotient.sound (hH _)
    have ed : d = Quotient.mk (sphereMapSetoid n m) (G (Quotient.out (s := sphereMapSetoid n m) d)) := by
      conv_lhs => rw [← Quotient.out_eq (s := sphereMapSetoid n m) d]
      exact Quotient.sound (hH _)
    rw [ec, ed, hG]
  have hfin : Finite (SphereMapClasses n m) := Finite.of_injective F hinj
  have hcard : Nat.card (SphereMapClasses n m) ≤ Nat.card ↥L.vertices ^ Nat.card ↥K.vertices := by
    rw [← Nat.card_fun]
    exact Nat.card_le_card_of_injective F hinj
  have hvf : Nat.card ↥K.vertices ≤ Nat.card ↥K.faces :=
    Nat.card_le_card_of_injective (fun v : ↥K.vertices => (⟨{(v : Euc a)}, v.2⟩ : ↥K.faces))
      (fun v w hvw => Subtype.ext (by simpa using congrArg Subtype.val hvw))
  have hclog := Nat.clog_le_of_le_pow hcard
  exact ⟨hfin, hcard, hclog, hclog.trans hvf⟩

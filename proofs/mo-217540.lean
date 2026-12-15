import OMAStatements.S_mo_217540
import Mathlib

namespace OMA.S_mo_217540

lemma step {R : Type} [CommRing R] (A : CommAlgCat.{0} R) (p q : PrimeSpectrum R)
    (hpq : p.asIdeal ≤ q.asIdeal) [IsLocalization.AtPrime A q.asIdeal] :
    IsLocalization.AtPrime (localizeStep A p) p.asIdeal := by
  let P : Ideal A := p.asIdeal.map (algebraMap R A)
  have hd : Disjoint (q.asIdeal.primeCompl : Set R) (p.asIdeal : Set R) := by
    rw [Set.disjoint_left]; intro x hx hxp; exact hx (hpq hxp)
  have hP : P.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl A p.asIdeal p.isPrime hd
  have hS : stepDenominators A p = P.primeCompl := by
    unfold stepDenominators
    exact Submonoid.closure_eq P.primeCompl
  let _ : Algebra A (localizeStep A p) :=
    inferInstanceAs (Algebra A (Localization (stepDenominators A p)))
  have : IsScalarTower R A (localizeStep A p) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsLocalization.AtPrime (localizeStep A p) P := by
    unfold IsLocalization.AtPrime
    rw [← hS]
    exact inferInstanceAs
      (IsLocalization (stepDenominators A p) (Localization (stepDenominators A p)))
  have h := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (M := q.asIdeal.primeCompl) (S := A) (T := localizeStep A p) P
  have hc : P.comap (algebraMap R A) = p.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A p.isPrime hd
  simp only [hc] at h
  exact h

lemma key {R : Type} [CommRing R] :
    ∀ (qs : List (PrimeSpectrum R)) (p : PrimeSpectrum R), (p :: qs).Pairwise (· ≤ ·) →
      IsLocalization.AtPrime (iteratedLocalization p qs) p.asIdeal
  | [], p, _ => by
    show IsLocalization.AtPrime (Localization.AtPrime p.asIdeal) p.asIdeal
    infer_instance
  | q :: qs, p, hpw => by
    rw [List.pairwise_cons] at hpw
    have hpq : p.asIdeal ≤ q.asIdeal := hpw.1 q (by simp)
    have IH := key qs q hpw.2
    exact step (iteratedLocalization q qs) p q hpq

end OMA.S_mo_217540

open OMA.S_mo_217540 in
theorem OMA.solution : type_of% @OMA.S_mo_217540.main := by
  intro R _ p qs hpw
  have := key qs p hpw
  exact ⟨IsLocalization.algEquiv p.asIdeal.primeCompl _ _⟩

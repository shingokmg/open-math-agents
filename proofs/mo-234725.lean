import OMAStatements.S_mo_234725
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_234725.main := by
  refine ⟨fun D P => D.compat P, fun D P P' => ?_⟩
  obtain ⟨e⟩ := D.compat P
  obtain ⟨e'⟩ := D.compat P'
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ D.satakeL.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (e ≪≫ e'.symm) D.satakeL.inverse ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ D.satakeL.unitIso.symm ≪≫
    Functor.rightUnitor _⟩

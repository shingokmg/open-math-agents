import OMAStatements.S_mo_128124

theorem OMA.solution : type_of% @OMA.S_mo_128124.main := by
  intro k A _ _ _ _ _
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have hN : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero]
  refine ⟨hN, Ring.KrullDimLE.mk₀ fun I hI => ?_⟩
  have h1 : I.jacobson = IsLocalRing.maximalIdeal A :=
    IsLocalRing.jacobson_eq_maximalIdeal I hI.ne_top
  rw [← hI.radical, Ideal.radical_eq_jacobson, h1]
  exact IsLocalRing.maximalIdeal.isMaximal A

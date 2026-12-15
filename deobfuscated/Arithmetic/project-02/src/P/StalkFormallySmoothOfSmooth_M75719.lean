import P.ExistsChartForParameterFiber_M78473
noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1.integer_integral_estimate
open CategoryTheory AlgebraicGeometry

theorem stalk_formally_smooth_of_smooth {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (x : X) :
    (f.stalkMap x).hom.FormallySmooth := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  have hxf : x ∈ f ⁻¹ᵁ V := hxV
  obtain ⟨W, hW, hxW, h_ne_55⟩ := exists_isAffineOpen_mem_and_subset hxf
  have hWV : W ≤ f ⁻¹ᵁ V := h_ne_55
  let h_loc_16516 : W := ⟨x, hxW⟩
  let h_loc_14089 : V := ⟨f x, hxV⟩
  let R := Γ(Y, V)
  let B := Γ(X, W)
  let S := X.presheaf.stalk (h_loc_16516 : X)
  let LieRepresentationData := Y.presheaf.stalk (h_loc_14089 : Y)
  letI : Algebra R B := (f.appLE V W hWV).hom.toAlgebra
  letI : Algebra B S := (X.presheaf.germ W x hxW).hom.toAlgebra
  letI : Algebra R LieRepresentationData := (Y.presheaf.germ V (f x) hxV).hom.toAlgebra
  have : IsLocalization.AtPrime S (hW.primeIdealOf h_loc_16516).asIdeal := hW.isLocalization_stalk h_loc_16516
  have : IsLocalization.AtPrime LieRepresentationData (hV.primeIdealOf h_loc_14089).asIdeal := hV.isLocalization_stalk h_loc_14089
  letI : Algebra LieRepresentationData S := (f.stalkMap x).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R LieRepresentationData S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (X.presheaf.germ W x hxW).hom ((f.appLE V W hWV).hom r) =
      (f.stalkMap x).hom ((Y.presheaf.germ V (f x) hxV).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  have : Algebra.FormallySmooth R B := (Smooth.smooth_appLE f hV hW hWV).formallySmooth
  have : Algebra.FormallySmooth B S := Algebra.FormallySmooth.of_isLocalization (hW.primeIdealOf h_loc_16516).asIdeal.primeCompl
  have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R B S
  exact Algebra.FormallySmooth.localization_base (hV.primeIdealOf h_loc_14089).asIdeal.primeCompl

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1.integer_integral_estimate

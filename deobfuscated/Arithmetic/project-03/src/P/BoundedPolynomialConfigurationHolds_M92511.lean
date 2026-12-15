import P.FrobeniusScalingOfPowMemSubring_M11475

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron_1

namespace bounded_polynomial_configuration_holds

open scoped Obj

theorem pullback_hom_equiv_mul {X Y : Scheme.{0}} (f : X ⟶ Y) (A : Over X) (G : Grp (Over Y))
    (u v : (Over.map f).obj A ⟶ G.X) :
    (Over.mapPullbackAdj f).homEquiv A G.X (u * v) =
      (Over.mapPullbackAdj f).homEquiv A G.X u * (Over.mapPullbackAdj f).homEquiv A G.X v := by
  simp only [Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]

end bounded_polynomial_configuration_holds

theorem bounded_polynomial_configuration_holds : bounded_polynomial_configuration := by
  intro R S _ _ e G Y y y' h
  subst h
  refine ⟨MulEquiv.symm
    { toEquiv := (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom e))).homEquiv (Over.mk y) G.X
      map_mul' := fun u v => bounded_polynomial_configuration_holds.pullback_hom_equiv_mul _ (Over.mk y) G u v }, fun P => ?_⟩
  rfl

end w_arith.AbelianHeights_1.WeierstrassModelHeights

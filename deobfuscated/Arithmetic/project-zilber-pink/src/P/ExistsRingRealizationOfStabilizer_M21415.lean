import P.AuxiliaryPolynomialBounds_M62117
import P.ValOfCrossMul_M27543

theorem PolynomialMethods.J.exists_ring_realization_of_stabilizer (lv : finite_scale_index.F.CanonicalHeights_1) {F : ℕ → ℕ} (h : AdjointGeneratingTriple.square_corner_polynomial_condition F) : AnalyticCoordinates.adjoint_projector_polynomial_family_condition F := fun D R s => ⟨(h D R s).1, fun B b M m l p q =>
  let ⟨w, r, η, a, c, d, e⟩ := (h D R s).2 B b M m l p q
  ⟨w, r, η, a, c, ⟨d.1.2.2.2.1, PolynomialMethods.AnalyticCoordinates.differential_height_of_parametrization lv d.1⟩, e⟩⟩

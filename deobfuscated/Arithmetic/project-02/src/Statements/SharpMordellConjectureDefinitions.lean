import Statements.SharpMordellConjecture
import P.SharpMordellGrowthOfSharpMordellBound_M68378
import P.ExistsBoundOfReciprocalBounds_M12372
import P.HeightAckermannBoundsIffSharpMordell_M08516

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace SharpMordell_2

theorem definitions_eq_2 :
    @_root_.SharpMordellConjecture.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.w_arith.V.EffectiveForm_1.jump_1 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight = @_root_.w_arith.PolynomialLinearAlgebra_1.vector_height ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc = @_root_.w_arith.PolynomialLinearAlgebra_1.local_series_growth ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HeightLe = @_root_.w_arith.PolynomialLinearAlgebra_1.HeightLe_1 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPluriform = @_root_.w_arith.PolynomialLinearAlgebra_1.laurent_approximation ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsIntegralForm = @_root_.w_arith.PolynomialLinearAlgebra_1.series_approximation_condition ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HasUnitMass = @_root_.w_arith.PolynomialLinearAlgebra_1.laurent_embedding_condition_1 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.FormsLe = @_root_.w_arith.PolynomialLinearAlgebra_1.laurent_subalgebra_height_bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.extend = @_root_.w_arith.PolynomialLinearAlgebra_1.exists_countable_compatible_extension ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.regularOff = @_root_.w_arith.PolynomialLinearAlgebra_1.regular_away_from_pole_algebra ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDivisorDisc = @_root_.w_arith.PolynomialLinearAlgebra_1.local_character_expansion_condition ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightLe = @_root_.w_arith.PolynomialLinearAlgebra_1.sharp_mordell_bound_for_ideal_height ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPolarForm = @_root_.w_arith.PolynomialLinearAlgebra_1.character_expansion_condition ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PolarFormsLe = @_root_.w_arith.PolynomialLinearAlgebra_1.character_family_height_bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.SamePoints = @_root_.w_arith.PolynomialLinearAlgebra_1.compatible_character_extensions ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.formsOn = @_root_.w_arith.SmoothCurve_1.formsOn_1 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.constants = @_root_.w_arith.SmoothCurve_1.constants_1 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.localRing = @_root_.w_arith.SmoothCurve_1.localRing_1 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.VanishesAt = @_root_.w_arith.SmoothCurve_1.regular_at_point ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.bound = @_root_.w_arith.SmoothCurve_1.bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.power = @_root_.w_arith.SmoothCurve_1.exists_joint_modular_model ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.pluriformsOn = @_root_.w_arith.SmoothCurve_1.differential_tensor_span ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsLogarithmic = @_root_.w_arith.SmoothCurve_1.local_differential_bound_1 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HasValue = @_root_.w_arith.SmoothCurve_1.has_value_at ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.jacobianWith = @_root_.w_arith.SmoothCurve_1.auxiliary_polynomial_transform ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsDualising = @_root_.w_arith.SmoothCurve_1.relative_derivation_condition_1 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodal = @_root_.w_arith.SmoothCurve_1.mordell_derivation_hypothesis ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsUnitAt = @_root_.w_arith.SmoothCurve_1.is_unit_at ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Value = @_root_.w_arith.SmoothCurve_1.has_rational_function_value ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsFrame = @_root_.w_arith.SmoothCurve_1.IntegralDifferentialBasis ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsImage = @_root_.w_arith.SmoothCurve_1.rational_functions_take_values ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPresentation = @_root_.w_arith.SmoothCurve_1.BoundedIntegralFrame ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Base = @_root_.w_arith.SmoothCurve_1.Base ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodalChart = @_root_.w_arith.SmoothCurve_1.regular_differential_on ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsAmple = @_root_.w_arith.SmoothCurve_1.relative_function_field_condition ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.primeSum = @_root_.w_arith.PolynomialLinearAlgebra_1.finite_place_set_weight ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPointedCurve = @_root_.w_arith.PolynomialLinearAlgebra_1.laurent_genus_condition ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.GoodReduction = @_root_.w_arith.PolynomialLinearAlgebra_1.GoodReduction_1 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsMarkedDisc = @_root_.w_arith.PolynomialLinearAlgebra_1.laurent_embedding_bound_1 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedReduction = @_root_.w_arith.PolynomialLinearAlgebra_1.sharp_mordell_character_bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightLe = @_root_.w_arith.PolynomialLinearAlgebra_1.character_height_bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorReduction = @_root_.w_arith.PolynomialLinearAlgebra_1.ideal_absolute_value_condition_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mordell_bound_eq : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound = @_root_.w_arith.PolynomialLinearAlgebra_1.mordell_bound_1 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound _root_.w_arith.PolynomialLinearAlgebra_1.mordell_bound_1
  rw [definitions_eq_2.1]

theorem point_height_at_eq_internal : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightAt = @_root_.w_arith.PolynomialLinearAlgebra_1.sharp_mordell_bound_3 := rfl

theorem point_height_diagonal_eq_internal : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal = @_root_.w_arith.PolynomialLinearAlgebra_1.mordell_growth_condition := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal _root_.w_arith.PolynomialLinearAlgebra_1.mordell_growth_condition
  rw [mordell_bound_eq, point_height_at_eq_internal]

theorem marked_height_at_eq_internal : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightAt = @_root_.w_arith.PolynomialLinearAlgebra_1.sharp_mordell_bound_with_epsilon := rfl

theorem divisor_height_at_eq_internal : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightAt = @_root_.w_arith.PolynomialLinearAlgebra_1.uniform_approximation_bound_1 := rfl

theorem pair_height_with_eq_internal : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith = @_root_.w_arith.PolynomialLinearAlgebra_1.iteration_growth_condition := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith _root_.w_arith.PolynomialLinearAlgebra_1.iteration_growth_condition
  rw [marked_height_at_eq_internal, divisor_height_at_eq_internal]

theorem pair_height_diagonal_eq_internal : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal = @_root_.w_arith.PolynomialLinearAlgebra_1.mordell_height_condition := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal _root_.w_arith.PolynomialLinearAlgebra_1.mordell_height_condition
  rw [mordell_bound_eq, pair_height_with_eq_internal]

abbrev to_arithmetic_curve {F : Type} [Field F] (C : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F) : _root_.w_arith.SmoothCurve_1 F :=
  @_root_.w_arith.SmoothCurve_1.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev fixed_pair_of_finite_monotone {F : Type} [Field F] (C : _root_.w_arith.SmoothCurve_1 F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev to_arithmetic_pair {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) : _root_.w_arith.SmoothCurve_1.Pair F :=
  @_root_.w_arith.SmoothCurve_1.Pair.mk F _ (to_arithmetic_curve P.C) P.x P.Δ P.closed P.off

abbrev pair_of_derivation_basis {F : Type} [Field F] (P : _root_.w_arith.SmoothCurve_1.Pair F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.mk F _ (fixed_pair_of_finite_monotone P.C) P.x P.Δ P.closed P.off

abbrev adjoint_condition_of_split {F : Type} [Field F] {P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.Split E n) : (to_arithmetic_pair P).MatrixSplittingConditions E n :=
  @_root_.w_arith.SmoothCurve_1.Pair.MatrixSplittingConditions.mk F _ (to_arithmetic_pair P) E _ _ n (to_arithmetic_curve σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev split_of_adjoint_spectral_condition {F : Type} [Field F] {P : _root_.w_arith.SmoothCurve_1.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.MatrixSplittingConditions E n) : (pair_of_derivation_basis P).Split E n :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.Split.mk F _ (pair_of_derivation_basis P) E _ _ n (fixed_pair_of_finite_monotone σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev to_mordell_family (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily) : _root_.w_arith.SmoothCurve_1.SchemeFamilyOverRationals :=
  @_root_.w_arith.SmoothCurve_1.SchemeFamilyOverRationals.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.properBase Φ.connected Φ.θ Φ.ne Φ.c
    Φ.chart

abbrev to_nodal_family (Φ : _root_.w_arith.SmoothCurve_1.SchemeFamilyOverRationals) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.is_proper_spec_map_rat Φ.connected Φ.θ Φ.ne Φ.c
    Φ.exists_chart_for_parameter_fiber

abbrev pointed_to_marked_family (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) : _root_.w_arith.SmoothCurve_1.EtaleMarkedSchemeFamily :=
  @_root_.w_arith.SmoothCurve_1.EtaleMarkedSchemeFamily.mk (to_mordell_family Φ.toNodalFamily) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.equation

abbrev to_pointed_family (Φ : _root_.w_arith.SmoothCurve_1.EtaleMarkedSchemeFamily) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily.mk (to_nodal_family Φ.toSchemeFamilyOverRationals) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.exists_local_hypersurface_presentation

abbrev weil_to_marked_functions (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily) : _root_.w_arith.SmoothCurve_1.MarkedFamilyRationalFunctions :=
  @_root_.w_arith.SmoothCurve_1.MarkedFamilyRationalFunctions.mk (pointed_to_marked_family Φ.toPointedFamily) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos Φ.presentation

abbrev marked_functions_to_weil (Φ : _root_.w_arith.SmoothCurve_1.MarkedFamilyRationalFunctions) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily.mk (to_pointed_family Φ.toEtaleMarkedSchemeFamily) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.relative_function_field_iff_valuation_patch_cover Φ.pos Φ.presentation

abbrev pair_function_to_mordell_parameter_space (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) : _root_.w_arith.SmoothCurve_1.mordell_parameter_space :=
  fun F ist_101 ite_101 P => @h F ist_101 ite_101 (pair_of_derivation_basis P)

abbrev smooth_curve_pair_function (h : _root_.w_arith.SmoothCurve_1.mordell_parameter_space) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction :=
  fun F ist_101 ite_101 P => @h F ist_101 ite_101 (to_arithmetic_pair P)

theorem mordell_bound_transfer (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) (w : ℝ)
    (H : Φ.HasHeight s r k n P w) : (pointed_to_marked_family Φ).pair_weight_condition s r k n (to_arithmetic_pair P) w := by
  obtain ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, σ, com_108⟩ := H
  exact ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, adjoint_condition_of_split σ, com_108⟩

theorem smooth_curve_weight_bound (Φ : _root_.w_arith.SmoothCurve_1.EtaleMarkedSchemeFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.w_arith.SmoothCurve_1.Pair F) (w : ℝ)
    (H : Φ.pair_weight_condition s r k n P w) : (to_pointed_family Φ).HasHeight s r k n (pair_of_derivation_basis P) w := by
  obtain ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, σ, com_108⟩ := H
  exact ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, split_of_adjoint_spectral_condition σ, com_108⟩

theorem mordell_parameter_condition_of_is_height_of_psi (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n h) :
    _root_.w_arith.SmoothCurve_1.mordell_parameter_condition γ n (pair_function_to_mordell_parameter_space h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (marked_functions_to_weil Φ)
  exact ⟨c, fun F ist_101 ite_101 P w hg hw =>
    @hc F ist_101 ite_101 (pair_of_derivation_basis P) w hg (smooth_curve_weight_bound Φ.toEtaleMarkedSchemeFamily Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem pair_function_is_height_of_psi (γ n : ℕ) (h : _root_.w_arith.SmoothCurve_1.mordell_parameter_space) (H : _root_.w_arith.SmoothCurve_1.mordell_parameter_condition γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n (smooth_curve_pair_function h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (weil_to_marked_functions Φ)
  exact ⟨c, fun F ist_101 ite_101 P w hg hw =>
    @hc F ist_101 ite_101 (to_arithmetic_pair P) w hg (mordell_bound_transfer Φ.toPointedFamily Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem transport_psi_height (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n h) :
    _root_.w_arith.SmoothCurve_1.sharp_mordell_condition_at_parameter γ n (pair_function_to_mordell_parameter_space h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨pointed_to_marked_family Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (fixed_pair_of_finite_monotone C) x y, hk, hp, ?_⟩
  intro F ist_101 ite_101 P hg hd
  obtain ⟨w, ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, σ, com_108⟩, hc⟩ := @hw F ist_101 ite_101 (pair_of_derivation_basis P) hg hd
  exact ⟨w, ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, adjoint_condition_of_split σ, com_108⟩, hc⟩

theorem valuation_transfer_product (γ n : ℕ) (h : _root_.w_arith.SmoothCurve_1.mordell_parameter_space) (H : _root_.w_arith.SmoothCurve_1.sharp_mordell_condition_at_parameter γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n (smooth_curve_pair_function h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨to_pointed_family Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (to_arithmetic_curve C) x y, hk, hp, ?_⟩
  intro F ist_101 ite_101 P hg hd
  obtain ⟨w, ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, σ, com_108⟩, hc⟩ := @hw F ist_101 ite_101 (to_arithmetic_pair P) hg hd
  exact ⟨w, ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, split_of_adjoint_spectral_condition σ, com_108⟩, hc⟩

theorem psi_exists_to_internal (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists) : _root_.w_arith.SmoothCurve_1.monotone_chain_mordell_height_condition := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨pair_function_to_mordell_parameter_space h, mordell_parameter_condition_of_is_height_of_psi γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (smooth_curve_pair_function h')).1 (pair_function_is_height_of_psi γ n h' H')
    exact ⟨c, fun F ist_101 ite_101 P hg hd => @hc F ist_101 ite_101 (pair_of_derivation_basis P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact mordell_parameter_condition_of_is_height_of_psi γ n (smooth_curve_pair_function h') ((hu (smooth_curve_pair_function h')).2 ⟨c, fun F ist_101 ite_101 P hg hd => @hc F ist_101 ite_101 (to_arithmetic_pair P) hg hd⟩)

theorem psi_exists_of_mordell_height_condition (H : _root_.w_arith.SmoothCurve_1.monotone_chain_mordell_height_condition) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨smooth_curve_pair_function h, pair_function_is_height_of_psi γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (pair_function_to_mordell_parameter_space h')).1 (mordell_parameter_condition_of_is_height_of_psi γ n h' H')
    exact ⟨c, fun F ist_101 ite_101 P hg hd => @hc F ist_101 ite_101 (to_arithmetic_pair P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact pair_function_is_height_of_psi γ n (pair_function_to_mordell_parameter_space h') ((hu (pair_function_to_mordell_parameter_space h')).2 ⟨c, fun F ist_101 ite_101 P hg hd => @hc F ist_101 ite_101 (pair_of_derivation_basis P) hg hd⟩)

theorem sharp_mordell_all_to_internal (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll) : _root_.w_arith.SmoothCurve_1.mordell_point_bound_condition := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (smooth_curve_pair_function h) (pair_function_is_height_of_psi γ n h hh)
  exact ⟨C, fun F ist_101 ite_101 hr P hg hd => @hC F ist_101 ite_101 hr (pair_of_derivation_basis P) hg hd⟩

theorem sharp_mordell_all_of_mordell_point_bound (H : _root_.w_arith.SmoothCurve_1.mordell_point_bound_condition) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (pair_function_to_mordell_parameter_space h) (mordell_parameter_condition_of_is_height_of_psi γ n h hh)
  exact ⟨C, fun F ist_101 ite_101 hr P hg hd => @hC F ist_101 ite_101 hr (to_arithmetic_pair P) hg hd⟩

theorem finite_bad_to_internal (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad) : _root_.w_arith.SmoothCurve_1.sharp_mordell_bound :=
  fun F ist_101 ite_101 P => @H F ist_101 ite_101 (pair_of_derivation_basis P)

theorem finite_bad_to_external (H : _root_.w_arith.SmoothCurve_1.sharp_mordell_bound) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad :=
  fun F ist_101 ite_101 P => @H F ist_101 ite_101 (to_arithmetic_pair P)

theorem complete_to_internal (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete) : _root_.w_arith.SmoothCurve_1.MonotoneChainCompleteness := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => weil_to_marked_functions (Φ i), fun F ist_101 ite_101 P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F ist_101 ite_101 (pair_of_derivation_basis P) hg hd
  exact ⟨i, w, mordell_bound_transfer (Φ i).toPointedFamily (Φ i).s (Φ i).r (Φ i).k m (pair_of_derivation_basis P) w hw⟩

theorem complete_to_external (H : _root_.w_arith.SmoothCurve_1.MonotoneChainCompleteness) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => marked_functions_to_weil (Φ i), fun F ist_101 ite_101 P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F ist_101 ite_101 (to_arithmetic_pair P) hg hd
  exact ⟨i, w, smooth_curve_weight_bound (Φ i).toEtaleMarkedSchemeFamily (Φ i).s (Φ i).r (Φ i).k m (to_arithmetic_pair P) w hw⟩

theorem comparable_to_internal (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable) : _root_.w_arith.SmoothCurve_1.sharp_mordell_height_condition := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (marked_functions_to_weil Φ) (marked_functions_to_weil Ψ) g m h
  exact ⟨c, fun F ist_101 ite_101 P w w' hg hw hw' => @hc F ist_101 ite_101 (pair_of_derivation_basis P) w w' hg
    (smooth_curve_weight_bound Φ.toEtaleMarkedSchemeFamily Φ.s Φ.r Φ.k m P w hw) (smooth_curve_weight_bound Ψ.toEtaleMarkedSchemeFamily Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem comparable_to_external (H : _root_.w_arith.SmoothCurve_1.sharp_mordell_height_condition) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (weil_to_marked_functions Φ) (weil_to_marked_functions Ψ) g m h
  exact ⟨c, fun F ist_101 ite_101 P w w' hg hw hw' => @hc F ist_101 ite_101 (to_arithmetic_pair P) w w' hg
    (mordell_bound_transfer Φ.toPointedFamily Φ.s Φ.r Φ.k m P w hw) (mordell_bound_transfer Ψ.toPointedFamily Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem psi_of_one_to_internal (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne) : _root_.w_arith.SmoothCurve_1.mordell_uniformity_condition := by
  intro γ n h1 h2 h hh
  exact mordell_parameter_condition_of_is_height_of_psi γ n (smooth_curve_pair_function h) (H γ n h1 h2 (smooth_curve_pair_function h) (valuation_transfer_product γ n h hh))

theorem oneOf (H : _root_.w_arith.SmoothCurve_1.mordell_uniformity_condition) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne := by
  intro γ n h1 h2 h hh
  exact pair_function_is_height_of_psi γ n (pair_function_to_mordell_parameter_space h) (H γ n h1 h2 (pair_function_to_mordell_parameter_space h) (transport_psi_height γ n h hh))

theorem growth_condition_of_sharp_mordell_all (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G) : _root_.w_arith.SmoothCurve_1.chain_growth_condition G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (smooth_curve_pair_function h) (pair_function_is_height_of_psi γ n h hh)
  exact ⟨c, fun s F ist_101 ite_101 hr hs P hg hd => @hc s F ist_101 ite_101 hr hs (pair_of_derivation_basis P) hg hd⟩

theorem sharp_mordell_all_with_of_growth_condition (G : ℕ → ℕ) (H : _root_.w_arith.SmoothCurve_1.chain_growth_condition G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (pair_function_to_mordell_parameter_space h) (mordell_parameter_condition_of_is_height_of_psi γ n h hh)
  exact ⟨c, fun s F ist_101 ite_101 hr hs P hg hd => @hc s F ist_101 ite_101 hr hs (to_arithmetic_pair P) hg hd⟩

theorem pair_height_bound_to_arithmetic_pair_eq_disc_le {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.w_arith.SmoothCurve_1.Pair.pair_height_bound (to_arithmetic_pair P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe P := rfl

theorem disc_le_pair_of_derivation_basis_eq_height_bound {F : Type} [Field F] [NumberField F] (P : _root_.w_arith.SmoothCurve_1.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe (pair_of_derivation_basis P) = _root_.w_arith.SmoothCurve_1.Pair.pair_height_bound P := rfl

theorem coefficient_height_bound_to_pair_eq_disc_height {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.w_arith.SmoothCurve_1.coefficient_height_bound_2 F (to_arithmetic_pair P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (pair_height_bound_to_arithmetic_pair_eq_disc_le P)

theorem valueOf {F : Type} [Field F] [NumberField F] (P : _root_.w_arith.SmoothCurve_1.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F (pair_of_derivation_basis P) = _root_.w_arith.SmoothCurve_1.coefficient_height_bound_2 F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (disc_le_pair_of_derivation_basis_eq_height_bound P)

theorem disc_is_psi_to_internal (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi) : _root_.w_arith.SmoothCurve_1.scaled_estimate_sharp_mordell_condition := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := mordell_parameter_condition_of_is_height_of_psi γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F ist_101 ite_101 P w hg hw => ?_⟩
  rw [← valueOf P]
  exact @hc F ist_101 ite_101 P w hg hw

theorem disc_is_psi_to_external (H : _root_.w_arith.SmoothCurve_1.scaled_estimate_sharp_mordell_condition) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := pair_function_is_height_of_psi γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F ist_101 ite_101 P w hg hw => ?_⟩
  rw [← coefficient_height_bound_to_pair_eq_disc_height P]
  exact @hc F ist_101 ite_101 P w hg hw

theorem sharp_mordell_disc_to_internal (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G) : _root_.w_arith.SmoothCurve_1.sharp_mordell_bound_for_function G := by
  intro s F ist_101 ite_101 P hr hy hs
  rw [← valueOf P]
  exact @H s F ist_101 ite_101 (pair_of_derivation_basis P) hr hy hs

theorem sharp_mordell_disc_to_external (G : ℕ → ℕ) (H : _root_.w_arith.SmoothCurve_1.sharp_mordell_bound_for_function G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G := by
  intro s F ist_101 ite_101 P hr hy hs
  rw [← coefficient_height_bound_to_pair_eq_disc_height P]
  exact @H s F ist_101 ite_101 (to_arithmetic_pair P) hr hy hs

theorem discs_of_weil_to_internal (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil) : _root_.w_arith.SmoothCurve_1.sharp_mordell_reduction_1 := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (to_pointed_family Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F ist_101 ite_101 P w hg hw =>
    (congrFun (disc_le_pair_of_derivation_basis_eq_height_bound P) (w + c)).mp (@hc F ist_101 ite_101 (pair_of_derivation_basis P) w hg (smooth_curve_weight_bound Φ s r k n P w hw))⟩

theorem discs_of_weil_to_external (H : _root_.w_arith.SmoothCurve_1.sharp_mordell_reduction_1) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (pointed_to_marked_family Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F ist_101 ite_101 P w hg hw =>
    (congrFun (pair_height_bound_to_arithmetic_pair_eq_disc_le P) (w + c)).mp (@hc F ist_101 ite_101 (to_arithmetic_pair P) w hg (mordell_bound_transfer Φ s r k n P w hw))⟩

theorem sharp_mordell_explicit_to_internal (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G) : _root_.w_arith.SmoothCurve_1.sharp_mordell_growth_condition G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := mordell_parameter_condition_of_is_height_of_psi γ n _ hp Φ
    refine ⟨c, fun F ist_101 ite_101 P w hg hw => ?_⟩
    rw [← valueOf P]
    exact @hc F ist_101 ite_101 P w hg hw
  · intro r s ε hr hs he F ist_101 ite_101 hd P hg hn
    rw [← valueOf P]
    exact @hi r s ε hr hs he F ist_101 ite_101 hd (pair_of_derivation_basis P) hg hn

theorem sharp_mordell_explicit_to_external (G : ℕ → ℕ) (H : _root_.w_arith.SmoothCurve_1.sharp_mordell_growth_condition G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := pair_function_is_height_of_psi γ n _ hp Φ
    refine ⟨c, fun F ist_101 ite_101 P w hg hw => ?_⟩
    rw [← coefficient_height_bound_to_pair_eq_disc_height P]
    exact @hc F ist_101 ite_101 P w hg hw
  · intro r s ε hr hs he F ist_101 ite_101 hd P hg hn
    rw [← coefficient_height_bound_to_pair_eq_disc_height P]
    exact @hi r s ε hr hs he F ist_101 ite_101 hd (to_arithmetic_pair P) hg hn

theorem iterate_bound_of_sharp_mordell_with (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G) : _root_.w_arith.SmoothCurve_1.iterate_bound_condition G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (smooth_curve_pair_function h) (valuation_transfer_product γ n h hh)
  exact ⟨c, fun s F ist_101 ite_101 hr hs P hg hd => @hc s F ist_101 ite_101 hr hs (pair_of_derivation_basis P) hg hd⟩

theorem sharp_mordell_with_to_external (G : ℕ → ℕ) (H : _root_.w_arith.SmoothCurve_1.iterate_bound_condition G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (pair_function_to_mordell_parameter_space h) (transport_psi_height γ n h hh)
  exact ⟨c, fun s F ist_101 ite_101 hr hs P hg hd => @hc s F ist_101 ite_101 hr hs (to_arithmetic_pair P) hg hd⟩

theorem weil_of_discs_to_internal (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs) : _root_.w_arith.SmoothCurve_1.pair_height_sharp_mordell_conjecture := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (to_pointed_family Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F ist_101 ite_101 P w hg hw
  obtain ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, σ, com_108⟩ := hw
  exact @hc F ist_101 ite_101 (pair_of_derivation_basis P) w hg ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, split_of_adjoint_spectral_condition σ, com_108⟩

theorem weil_of_discs_of_sharp_mordell (H : _root_.w_arith.SmoothCurve_1.pair_height_sharp_mordell_conjecture) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (pointed_to_marked_family Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F ist_101 ite_101 P w hg hw
  obtain ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, σ, com_108⟩ := hw
  exact @hc F ist_101 ite_101 (to_arithmetic_pair P) w hg ⟨E, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, adjoint_condition_of_split σ, com_108⟩

theorem sharp_mordell_to_internal (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell) : _root_.w_arith.SmoothCurve_1.arithmetic_reduction_sharp_mordell_condition := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (smooth_curve_pair_function h) (valuation_transfer_product γ n h hh)
  exact ⟨C, fun F ist_101 ite_101 hr P hg hd => @hC F ist_101 ite_101 hr (pair_of_derivation_basis P) hg hd⟩

theorem sharp_mordell_of_sharp_mordell_condition (H : _root_.w_arith.SmoothCurve_1.arithmetic_reduction_sharp_mordell_condition) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (pair_function_to_mordell_parameter_space h) (transport_psi_height γ n h hh)
  exact ⟨C, fun F ist_101 ite_101 hr P hg hd => @hC F ist_101 ite_101 hr (to_arithmetic_pair P) hg hd⟩

theorem pointed_height_to_internal (g n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n) : _root_.w_arith.SmoothCurve_1.sharp_mordell_two_parameter_condition g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (to_pointed_family Φ) ν ν' s r k ha (fun K i C x y => @hf K i (to_arithmetic_curve C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply P σ S
  exact @hB F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (pair_of_derivation_basis P) (split_of_adjoint_spectral_condition σ) S

theorem pointed_height_to_external (g n : ℕ) (h : _root_.w_arith.SmoothCurve_1.sharp_mordell_two_parameter_condition g n) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (pointed_to_marked_family Φ) ν ν' s r k ha (fun K i C x y => @hf K i (fixed_pair_of_finite_monotone C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply P σ S
  exact @hB F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (to_arithmetic_pair P) (adjoint_condition_of_split σ) S

theorem splitting_properties_to_internal (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties) : _root_.w_arith.SmoothCurve_1.spectral_sharp_mordell_condition := by
  intro F ist_101 ite_101 P E ite_102 fou_104 iterate_five_apply
  obtain ⟨h1, E', derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound, h_loc_22924, ⟨σ⟩⟩ := @h F ist_101 ite_101 (pair_of_derivation_basis P) E ite_102 fou_104 iterate_five_apply
  exact ⟨fun n τ => h1 n (split_of_adjoint_spectral_condition τ), E', derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound, h_loc_22924, ⟨adjoint_condition_of_split σ⟩⟩

theorem splitting_properties_of_sharp_mordell_condition (h : _root_.w_arith.SmoothCurve_1.spectral_sharp_mordell_condition) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties := by
  intro F ist_101 ite_101 P E ite_102 fou_104 iterate_five_apply
  obtain ⟨h1, E', derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound, h_loc_22924, ⟨σ⟩⟩ := @h F ist_101 ite_101 (to_arithmetic_pair P) E ite_102 fou_104 iterate_five_apply
  exact ⟨fun n τ => h1 n (adjoint_condition_of_split τ), E', derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound, h_loc_22924, ⟨split_of_adjoint_spectral_condition σ⟩⟩

theorem inverse {F : Type} [Field F] [NumberField F] :
    (∀ P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F, pair_of_derivation_basis (to_arithmetic_pair P) = P ∧ (to_arithmetic_pair P).C.prime_matrix_condition_of_siegel_geometry = P.C.genus ∧
      (to_arithmetic_pair P).residue_degree_eq_finrank_of_surjective = P.degree ∧ (to_arithmetic_pair P).conductor_1 = P.conductor) ∧
    (∀ P : _root_.w_arith.SmoothCurve_1.Pair F, to_arithmetic_pair (pair_of_derivation_basis P) = P) ∧
    (∀ Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily, marked_functions_to_weil (weil_to_marked_functions Φ) = Φ) ∧ ∀ Φ : _root_.w_arith.SmoothCurve_1.MarkedFamilyRationalFunctions, weil_to_marked_functions (marked_functions_to_weil Φ) = Φ :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem sharp_mordell_all_nested_bound_iff_growth : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.w_arith.SmoothCurve_1.chain_growth_condition (_root_.w_arith.PolynomialLinearAlgebra_1.mordell_bound_1 24) := by
  rw [mordell_bound_eq]
  exact ⟨growth_condition_of_sharp_mordell_all _, sharp_mordell_all_with_of_growth_condition _⟩

theorem sharp_mordell_disc_bound_iff : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.w_arith.SmoothCurve_1.sharp_mordell_bound_for_function (_root_.w_arith.PolynomialLinearAlgebra_1.mordell_bound_1 24) := by
  rw [mordell_bound_eq]
  exact ⟨sharp_mordell_disc_to_internal _, sharp_mordell_disc_to_external _⟩

theorem least : _root_.SharpMordellConjecture.Least ↔ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.w_arith.SmoothCurve_1.Pair F),
    2 < 2 * P.C.prime_matrix_condition_of_siegel_geometry + P.residue_degree_eq_finrank_of_surjective → IsGLB {h | P.pair_height_bound h} (_root_.w_arith.SmoothCurve_1.coefficient_height_bound_2 F P) :=
  ⟨fun H F ist_101 ite_101 P hy => @H F ist_101 ite_101 (pair_of_derivation_basis P) hy, fun H F ist_101 ite_101 P hy => @H F ist_101 ite_101 (to_arithmetic_pair P) hy⟩

theorem scaled_ball_mean_le_integral (G : ℕ → ℕ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscMordell G ↔ _root_.w_arith.SmoothCurve_1.sharp_mordell_bound_condition G := by
  constructor
  · intro h s F ist_101 ite_101 P
    exact @h s F ist_101 ite_101 (pair_of_derivation_basis P)
  · intro h s F ist_101 ite_101 P
    exact @h s F ist_101 ite_101 (to_arithmetic_pair P)

theorem line (n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith n r a b B ↔ _root_.w_arith.SmoothCurve_1.sharp_mordell_rank_bound n r a b B := by
  constructor
  · intro h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply P
    exact @h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (pair_of_derivation_basis P)
  · intro h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply P
    exact @h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (to_arithmetic_pair P)

theorem point (g r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscHeightAt g r ε B ↔ _root_.w_arith.SmoothCurve_1.mordell_bound g r ε B := by
  constructor
  · intro h F ist_101 ite_101 C
    exact @h F ist_101 ite_101 (fixed_pair_of_finite_monotone C)
  · intro h F ist_101 ite_101 C
    exact @h F ist_101 ite_101 (to_arithmetic_curve C)

theorem specializes_to_endomorphism_polynomial (g r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightWith g r a b B ↔ _root_.w_arith.SmoothCurve_1.uniform_bound_with_two_nat_three_real_params g r a b B := by
  constructor
  · intro h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply C
    exact @h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (fixed_pair_of_finite_monotone C)
  · intro h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply C
    exact @h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (to_arithmetic_curve C)

theorem pair (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairHeightAt g n r ε B ↔ _root_.w_arith.SmoothCurve_1.uniform_height_estimate g n r ε B := by
  constructor
  · intro h F ist_101 ite_101 P
    exact @h F ist_101 ite_101 (pair_of_derivation_basis P)
  · intro h F ist_101 ite_101 P
    exact @h F ist_101 ite_101 (to_arithmetic_pair P)

theorem pole (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PoleHeightAt g n r ε B ↔ _root_.w_arith.SmoothCurve_1.uniform_error_estimate g n r ε B := by
  constructor
  · intro h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply P
    exact @h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (pair_of_derivation_basis P)
  · intro h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply P
    exact @h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (to_arithmetic_pair P)

theorem canonical (g n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalHeightWith g n r a b B ↔ _root_.w_arith.SmoothCurve_1.sharp_mordell_bound_with_three_real_params g n r a b B := by
  constructor
  · intro h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply P C
    exact @h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (pair_of_derivation_basis P) (fixed_pair_of_finite_monotone C)
  · intro h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply P C
    exact @h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (to_arithmetic_pair P) (to_arithmetic_curve C)

theorem forms (g n d : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorFormsAt g n d ε B ↔ _root_.w_arith.SmoothCurve_1.sharp_mordell_degree_bound g n d ε B := by
  constructor
  · intro h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply P σ S
    exact @h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (pair_of_derivation_basis P) (split_of_adjoint_spectral_condition σ) S
  · intro h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply P σ S
    exact @h F E ist_101 ite_101 ite_102 fou_104 iterate_five_apply (to_arithmetic_pair P) (adjoint_condition_of_split σ) S

theorem exists_marked_curve_family : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiFibre ↔ _root_.w_arith.SmoothCurve_1.mordell_bound_hypothesis :=
  ⟨fun ⟨h, H⟩ => ⟨_, transport_psi_height 0 4 h H⟩, fun ⟨h, H⟩ => ⟨_, valuation_transfer_product 0 4 h H⟩⟩

theorem height_ackermann_bounds_iff_sharp_mordell : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds ↔ _root_.w_arith.SmoothCurve_1.sharp_mordell_conjecture_8 := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds _root_.w_arith.SmoothCurve_1.sharp_mordell_conjecture_8
  exact forall_congr' fun s => and_congr (forall_congr' fun n => imp_congr_right fun _ => line _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => and_congr
      (imp_congr_right fun _ => and_congr (point _ _ _ _) (specializes_to_endomorphism_polynomial _ _ _ _ _))
      (forall_congr' fun n => imp_congr_right fun _ => and_congr (pair _ _ _ _ _) (pole _ _ _ _ _)))

theorem canonical_ackermann_bounds_iff : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds ↔ _root_.w_arith.SmoothCurve_1.canonical_ackermann_bounds := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds _root_.w_arith.SmoothCurve_1.canonical_ackermann_bounds
  exact forall_congr' fun s => forall_congr' fun g => forall_congr' fun n =>
    imp_congr_right fun _ => imp_congr_right fun _ => canonical _ _ _ _ _ _

theorem divisor_ackermann_bounds_iff : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds ↔ _root_.w_arith.SmoothCurve_1.divisor_ackermann_bounds := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds _root_.w_arith.SmoothCurve_1.divisor_ackermann_bounds
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem named (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G ↔ _root_.w_arith.SmoothCurve_1.sharp_mordell_growth_condition G :=
  ⟨sharp_mordell_explicit_to_internal G, sharp_mordell_explicit_to_external G⟩

theorem sharp_mordell_all_with_iff_growth (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G ↔ _root_.w_arith.SmoothCurve_1.chain_growth_condition G :=
  ⟨growth_condition_of_sharp_mordell_all G, sharp_mordell_all_with_of_growth_condition G⟩

theorem sharp_mordell_with_iff (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G ↔ _root_.w_arith.SmoothCurve_1.iterate_bound_condition G :=
  ⟨iterate_bound_of_sharp_mordell_with G, sharp_mordell_with_to_external G⟩

theorem divisor_forms_iff_mordell_estimate : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms ↔ _root_.w_arith.SmoothCurve_1.mordell_estimate := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms _root_.w_arith.SmoothCurve_1.mordell_estimate
  rw [mordell_bound_eq]
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem explicit_inequalities_iff : _root_.SharpMordellConjecture.ExplicitInequalities ↔
    ((_root_.w_arith.SmoothCurve_1.sharp_mordell_growth_condition fun s => ack 19 (s + 5)) ∧
      _root_.w_arith.SmoothCurve_1.chain_growth_condition fun s => ack 19 (s + 5)) := by
  unfold _root_.SharpMordellConjecture.ExplicitInequalities
  rw [named, sharp_mordell_all_with_iff_growth]

theorem sharp_inequality_iff : _root_.SharpMordellConjecture.SharpInequality ↔
    (_root_.w_arith.SmoothCurve_1.monotone_chain_mordell_height_condition ∧ _root_.w_arith.SmoothCurve_1.mordell_point_bound_condition ∧ _root_.w_arith.SmoothCurve_1.sharp_mordell_bound) :=
  and_congr ⟨psi_exists_to_internal, psi_exists_of_mordell_height_condition⟩ (and_congr ⟨sharp_mordell_all_to_internal, sharp_mordell_all_of_mordell_point_bound⟩ ⟨finite_bad_to_internal, finite_bad_to_external⟩)

theorem comparisons_iff : _root_.SharpMordellConjecture.Comparisons ↔
    (_root_.w_arith.SmoothCurve_1.MonotoneChainCompleteness ∧ _root_.w_arith.SmoothCurve_1.sharp_mordell_height_condition ∧ _root_.w_arith.SmoothCurve_1.mordell_uniformity_condition ∧
      _root_.w_arith.SmoothCurve_1.chain_growth_condition (_root_.w_arith.PolynomialLinearAlgebra_1.mordell_bound_1 24)) :=
  and_congr ⟨complete_to_internal, complete_to_external⟩ (and_congr ⟨comparable_to_internal, comparable_to_external⟩ (and_congr ⟨psi_of_one_to_internal, oneOf⟩ sharp_mordell_all_nested_bound_iff_growth))

theorem explicit_constants_form_iff : _root_.SharpMordellConjecture.ExplicitConstantsForm ↔
    (_root_.w_arith.SmoothCurve_1.scaled_estimate_sharp_mordell_condition ∧ _root_.w_arith.SmoothCurve_1.sharp_mordell_bound_for_function (_root_.w_arith.PolynomialLinearAlgebra_1.mordell_bound_1 24) ∧
      _root_.w_arith.SmoothCurve_1.sharp_mordell_reduction_1 ∧ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.w_arith.SmoothCurve_1.Pair F),
        2 < 2 * P.C.prime_matrix_condition_of_siegel_geometry + P.residue_degree_eq_finrank_of_surjective → IsGLB {h | P.pair_height_bound h} (_root_.w_arith.SmoothCurve_1.coefficient_height_bound_2 F P)) :=
  and_congr ⟨disc_is_psi_to_internal, disc_is_psi_to_external⟩ (and_congr sharp_mordell_disc_bound_iff (and_congr ⟨discs_of_weil_to_internal, discs_of_weil_to_external⟩ least))

theorem ackermann_bounds_iff_sharp_mordell_conditions : _root_.SharpMordellConjecture.AckermannBounds ↔
    ((_root_.w_arith.SmoothCurve_1.iterate_bound_condition fun s => ack 19 (s + 5)) ∧
      (_root_.w_arith.SmoothCurve_1.sharp_mordell_bound_condition fun s => ack 19 (s + 5)) ∧
      _root_.w_arith.SmoothCurve_1.sharp_mordell_conjecture_8 ∧ _root_.w_arith.SmoothCurve_1.canonical_ackermann_bounds ∧ _root_.w_arith.SmoothCurve_1.divisor_ackermann_bounds) := by
  unfold _root_.SharpMordellConjecture.AckermannBounds
  rw [sharp_mordell_with_iff, scaled_ball_mean_le_integral, height_ackermann_bounds_iff_sharp_mordell, canonical_ackermann_bounds_iff, divisor_ackermann_bounds_iff]

theorem auxiliary_inequalities_iff : _root_.SharpMordellConjecture.AuxiliaryInequalities ↔
    (_root_.w_arith.SmoothCurve_1.pair_height_sharp_mordell_conjecture ∧ _root_.w_arith.SmoothCurve_1.mordell_bound_hypothesis ∧ _root_.w_arith.SmoothCurve_1.arithmetic_reduction_sharp_mordell_condition) :=
  and_congr ⟨weil_of_discs_to_internal, weil_of_discs_of_sharp_mordell⟩ (and_congr exists_marked_curve_family ⟨sharp_mordell_to_internal, sharp_mordell_of_sharp_mordell_condition⟩)

theorem families_iff : _root_.SharpMordellConjecture.Families ↔
    ((∀ g n : ℕ, 2 < 2 * g + n → _root_.w_arith.SmoothCurve_1.sharp_mordell_two_parameter_condition g n) ∧
      _root_.w_arith.SmoothCurve_1.mordell_estimate ∧ _root_.w_arith.SmoothCurve_1.spectral_sharp_mordell_condition) :=
  and_congr (forall_congr' fun g => forall_congr' fun n => imp_congr_right fun _ => ⟨pointed_height_to_internal g n, pointed_height_to_external g n⟩)
    (and_congr divisor_forms_iff_mordell_estimate ⟨splitting_properties_to_internal, splitting_properties_of_sharp_mordell_condition⟩)

theorem rings_iff : _root_.SharpMordellConjecture.Rings ↔
    (_root_.w_arith.PolynomialLinearAlgebra_1.mordell_growth_condition ∧ _root_.w_arith.PolynomialLinearAlgebra_1.mordell_height_condition) :=
  Iff.of_eq (congrArg₂ And point_height_diagonal_eq_internal pair_height_diagonal_eq_internal)

end SharpMordell_2

end

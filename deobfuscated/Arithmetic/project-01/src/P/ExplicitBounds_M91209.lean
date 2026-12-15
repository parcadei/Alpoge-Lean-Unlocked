import P.ArithmeticGrowthOfAuxiliaryBounds_M39457
import P.ValuationReductionLaws_M50898
import P.PolynomialRelationCondition_M53518
import P.PointTransferHypotheses_M36082

noncomputable section

open MvPolynomial Metric w_arith w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1

namespace SmoothHypersurfaces_1

def valuation_growth_condition_1 : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → IsSmoothForm_1 F → (∀ O : ValuationSubring K, Over k O → Log_1.OffBoundary_1 g e x O → extension_height_condition O F) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios_1 k p m (fun i => dyadic_derivation_condition.exists_joint_modular_model k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), Over k O → Log_1.IsLogOn_1 g e x O (dyadic_derivation_condition.exists_joint_modular_model k m τ (f i))

def EquivariantDomainMap : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K) (f : K),
  (AlgebraicIndependent k τ → f ≠ 0 → IndependentRatios_1 k p m fun i => dyadic_derivation_condition.exists_joint_modular_model k m τ (f * tendsto_of_flat_valuation_transfer τ i)) ∧
  ∀ (O : ValuationSubring K) (Z : Set K) (ρ : K), Over k O → Frame k O Z τ ρ → f * ρ ^ m ∈ O →
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧ (∀ a e i, z a e i ≠ 0 ∧ z a e i ∈ Z) ∧
      dyadic_derivation_condition.exists_joint_modular_model k m τ f =
        ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD_1 k p (z a e) : PluriForm_1 k K p m)

def projective_height_bound_of_valuation_tests : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∃ l, aeval x (ψ l) ≠ 0) →
  ∃ (Y : ProjectiveImageCriterion ℚ K) (Δ : dyadic_derivation_condition.GradedEquationFamily Y) (j : Fin Δ.count) (π : Fin (Y.M + 1) → MvPolynomial ι ℚ),
    π 0 = 1 ∧ (∀ b, Y.x b = aeval x (π b)) ∧ Δ.weight j = 0 ∧
    (∀ O : ValuationSubring K, Over ℚ O → ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) ∨
      ∃ w, Δ.IntegralMonicRelation O j w ∧ O.valuation w < 1) ∧
    (∀ (F : Type) [Field F] [CharZero F] (T : Finset F) (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.finite_parameter_condition T fun b => aeval y (π b)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (N : ℕ), 0 < N →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, O.valuation (N : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.projective_height (fun b => aeval y (π b)) ≤ Module.finrank ℚ F * Real.log N

def explicit_finite_place_condition : Prop := ∀ (k E ι : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Finite ι] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (ξ : Fin p → E) (u : ι → E),
  Nonempty (ProjectiveImageCriterion k E) → A.FG → IsTranscendenceBasis k (fun i => (τ i : E)) →
  (∀ i j, δ i (τ j) = if i = j then 1 else 0) → (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) →
  IsTranscendenceBasis k ξ →
  ∃ (t : E) (Δ : MvPolynomial (Fin p) k) (Z : SeparatingFormFamily p) (R : Subalgebra k E) (h : A ≤ R) (ev : Space_1 p × ℂ → R →ₐ[k] ℂ),
    invariant_specialization_condition ξ t Δ Z ∧ (∀ i, u i ∈ R ∧ ∃ S : Polynomial (MvPolynomial (Fin p) k), eval_section_at_point ξ t S = aeval ξ Δ * u i) ∧
    (∀ S : Polynomial (MvPolynomial (Fin p) k), ∃ hS : eval_section_at_point ξ t S ∈ R,
      ∀ q ∈ Z.homogeneous_system_of_integral_extension, ev q ⟨_, hS⟩ = eval_nested_mv_polynomial (complexify_polynomial S) q) ∧
    ∀ U σ, Z.evaluation_chart_condition U σ → (∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U) ∧
      ∃ V : Space_1 p → Matrix (Fin p) (Fin p) ℂ, ContinuousOn V U ∧ ∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ (a : A) j,
        fderiv ℂ (fun y' => ev (y', σ y') (Subalgebra.inclusion h a)) y (drop_nonpos_of_zero_direction j) =
          ∑ i, V y j i * ev (y, σ y) (Subalgebra.inclusion h (δ i a))

def analytic_valuation_condition : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (Space_1 p)) (Φ : Space_1 p → A →ₐ[k] ℂ) (g : Space_1 p → ℂ)
  (V : Space_1 p → Matrix (Fin p) (Fin p) ℂ), 0 < p → derivation_height_condition δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U → ContinuousOn V U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (drop_nonpos_of_zero_direction j) = ∑ i, V y j i * Φ y (δ i a)) →
    analytic_weight_condition_2 U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, weight_domain_condition (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

def is_adapted_family : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p M m j r : ℕ)
  (x : Fin M → E) (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : SeparatingFormFamily p)
  (X : Fin M → Polynomial (MvPolynomial (Fin p) k)) (S : Fin r → Polynomial (MvPolynomial (Fin p) ℂ)),
  invariant_specialization_condition ξ t Δ Z → (∀ b, eval_section_at_point ξ t (X b) = aeval ξ Δ * x b) → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ q ∈ Z.homogeneous_system_of_integral_extension,
    ‖eval_nested_mv_polynomial (S i) q‖ ^ 2 * exists_bounded_radical_certificate (Z.tangent_minor_cross_identity (fun b => complexify_polynomial (X b)) 1 q) ^ m ≤ B * (1 + exists_bounded_radical_certificate q.1) ^ j) →
      ∃ w : Fin r → E, LinearIndependent k w ∧ ∀ a, Wei_100 k x ξ m j (w a)

def rooted_direction_relation : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ) (Y : ProjectiveImageCriterion k E)
  (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : SeparatingFormFamily p)
  (X : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin p) k)) (w : Space_1 p × ℂ → ℝ) (B : ℝ), 0 < p →
  IsTranscendenceBasis k ξ → invariant_specialization_condition ξ t Δ Z → X 0 = Polynomial.C Δ → (∀ b, eval_section_at_point ξ t (X b) = aeval ξ Δ * Y.x b) →
  Z.weight_regularity w →
  (∀ q ∈ Z.homogeneous_system_of_integral_extension, w q ≤ B + Real.log (1 + exists_bounded_radical_certificate q.1) - Real.log (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity (fun b => complexify_polynomial (X b)) 1 q))) →
    ∃ (m : ℕ) (s : E), s ≠ 0 ∧ Wei_100 k Y.x ξ (m + 1) m s

def number_field_polynomial_criterion : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] [Nonempty J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A)
  (b : J → A), A.FG → (∀ j, b j ≠ 0 ∧ ∃ β, a j β ≠ 0) →
  ∃ (q : ℕ) (z : Fin (q + 1) → A) (Y : ProjectiveImageCriterion k E) (X : Fin (Y.M + 1) → A), z 0 ≠ 0 ∧
    IntermediateField.adjoin k (Set.range fun i => (z i : E) / z 0) = ⊤ ∧ (∀ i, Y.x i = (X i : E) / X 0) ∧
    (∀ W : (A →ₐ[k] ℂ) → ℝ, (∀ φ, 0 ≤ W φ) → (∀ j, ∃ B : ℝ, ∀ φ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
      ∃ B : ℝ, ∀ φ, W φ * ∑ i, ‖φ (X i)‖ ^ 2 ≤ B * ∑ i, ‖φ (z i)‖ ^ 2) ∧
    ∀ (O : ValuationSubring E) (m : ℕ) (s : E), (∀ i, ∃ i', O.valuation (s * (X i : E) ^ (m + 1)) ≤
      O.valuation (z i' : E) ^ m) → ∀ i j, ∃ β,
        O.valuation (s * (z 0 : E) * (tendsto_of_flat_valuation_transfer τ i : A) * (b j : E) ^ (m + 1)) ≤ O.valuation (a j β : E) ^ (m + 1)

structure AtlasReductionPrinciple : Prop where
  hypersurface_valuation_condition_4 : dyadic_derivation_condition.bombieri_lang_conjecture → valuation_subring_finite_subcover
  hypersurface_valuation_condition_2 : dyadic_derivation_condition.bombieri_lang_conjecture_3 → log_deriv_linear_combination
  chart_submodule_1 : Log_1.valuation_subalgebra_condition → valuation_comparison_condition_8 → finite_log_jacobian_valuation_cover
  reg : dyadic_derivation_condition.polynomial_bound_hypothesis → valuation_comparison_condition_8 → EquivariantDomainMap
  field_valuation_condition_10 : projective_height_bound_of_valuation_tests
  number_field_valuation_condition_18 : dyadic_derivation_condition.bombieri_lang_condition_3 → EquivariantDomainMap → projective_height_bound_of_valuation_tests → log_height_ratio_bound_by_discriminant
  matrix_submodule_structure : BoxMeasureSpace → analytic_map_measure_condition → binary_growth_bound_condition → bombieri_lang_condition_6 → valuation_comparison_condition_8 → explicit_finite_place_condition
  log_continuity_1 : matrix_analyticity_hypothesis → analytic_valuation_condition
  exists_bounded_rational_representation : weighted_frame_bombieri_lang_conjecture → is_adapted_family
  below : differential_measure_condition_8 → bombieri_lang_conjecture_5 → is_adapted_family → rooted_direction_relation
  bounded_forms : number_field_polynomial_criterion
  finite_valuation_condition_15 : dominating_transcendence_basis → bombieri_lang_condition_7 → explicit_finite_place_condition → analytic_valuation_condition → rooted_direction_relation → number_field_polynomial_criterion → translated_threshold_valuation_condition
  projective_valuation_zero : PointSubgroupData → EquivariantDomainMap → valuation_growth_condition_1
  intermediate_field_integer_eq : dyadic_derivation_condition.point_transfer_valuation_condition → EquivariantDomainMap → projective_height_bound_of_valuation_tests → valuation_approximation_condition_3

structure ExplicitBounds_1 : Prop where
  compactness : dyadic_derivation_condition.bombieri_lang_conjecture
  intermediate_field_polynomial_law : dyadic_derivation_condition.bombieri_lang_conjecture_3
  evaluation : dyadic_derivation_condition.polynomial_bound_hypothesis
  bombieri_lang_condition_holds_3 : dyadic_derivation_condition.bombieri_lang_condition_3
  scheme_criterion_1 : Log_1.valuation_subalgebra_condition
  local_trivialization_of_constant_fibers : BoxMeasureSpace
  analytic_measure_law : analytic_map_measure_condition
  continuous_polynomial_condition_33 : binary_growth_bound_condition
  polynomial_condition_8 : bombieri_lang_condition_6
  analytic_matrix_condition_11 : matrix_analyticity_hypothesis
  auxiliary_condition_26 : weighted_frame_bombieri_lang_conjecture
  auxiliary_condition_2 : bombieri_lang_condition_7
  base_condition_25 : differential_measure_condition_8
  initial_condition_6 : bombieri_lang_conjecture_5
  dominating_transcendence_basis_holds : dominating_transcendence_basis
  number_field_valuation_condition_holds_4 : dyadic_derivation_condition.point_transfer_valuation_condition

theorem valuation_reduction_of_local_conditions (hm : rational_matrix_bound) (l : DedekindValuationImplications) (g : ValuationReductionLaws) (x : AtlasReductionPrinciple) (a : ExplicitBounds_1) :
    (polynomial_degree_condition_1 ∧ shafarevich_finiteness_condition_2 ∧ shafarevich_finiteness_2 ∧ Szpiro_1 ∧ shafarevich_finiteness_3) ∧ valuation_growth_condition_1 ∧ shafarevich_finiteness_1 :=
  have weierstrass_invariants_and_torsion_mem := x.reg a.evaluation l.smooth_hypersurface_condition_1
  have transcendence_basis_specialization_step : ValuationExtensionAxioms := ⟨x.hypersurface_valuation_condition_4 a.compactness, x.hypersurface_valuation_condition_2 a.intermediate_field_polynomial_law,
    x.number_field_valuation_condition_18 a.bombieri_lang_condition_holds_3 weierstrass_invariants_and_torsion_mem x.field_valuation_condition_10, x.chart_submodule_1 a.scheme_criterion_1 l.smooth_hypersurface_condition_1,
    x.finite_valuation_condition_15 a.dominating_transcendence_basis_holds a.auxiliary_condition_2
      (x.matrix_submodule_structure a.local_trivialization_of_constant_fibers a.analytic_measure_law a.continuous_polynomial_condition_33 a.polynomial_condition_8 l.smooth_hypersurface_condition_1) (x.log_continuity_1 a.analytic_matrix_condition_11)
      (x.below a.base_condition_25 a.initial_condition_6 (x.exists_bounded_rational_representation a.auxiliary_condition_26)) x.bounded_forms⟩
  ⟨arithmetic_growth_of_auxiliary_bounds hm l transcendence_basis_specialization_step, x.projective_valuation_zero (point_subgroup_of_valuation_conditions hm l transcendence_basis_specialization_step) weierstrass_invariants_and_torsion_mem,
    shafarevich_finiteness_of_specialization g l.valuation_integrality_4 l.multivariate_polynomial_condition_12 (l.valuation_of_polynomial_condition l.multivariate_polynomial_condition_12) (point_subgroup_of_valuation_conditions hm l transcendence_basis_specialization_step)
      (x.intermediate_field_integer_eq a.number_field_valuation_condition_holds_4 weierstrass_invariants_and_torsion_mem x.field_valuation_condition_10)⟩

end SmoothHypersurfaces_1

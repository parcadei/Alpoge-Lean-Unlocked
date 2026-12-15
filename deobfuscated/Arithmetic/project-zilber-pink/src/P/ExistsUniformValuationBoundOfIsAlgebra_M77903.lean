import P.PadicComplexValuation_M31693
import P.ExistsBoundedRationalWitness_M26497
import P.ExistsMonicDivisionDegreeBound_M57049
import P.AuxiliaryPolynomialBounds_M96979
import P.EventuallyDistanceBoundOfRationality_M94563

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix MvPolynomial Complex Filter Topology
open scoped Real

def analytic_family_order_condition {a : ℕ} {ι : Type} (g : V a → ι → ℂ) (b : ℕ) : Prop := ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
  (L : List (LinearApproximation.Mie_100 J)) (K : LinearApproximation.PolynomialListBounds 14) (z : (J → ℝ) → V a), Fintype.card J ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : J ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S → K.ok S (L.map (LinearApproximation.pull e))) ∧
  Continuous z ∧ Function.Injective z ∧ Set.range z = PolarizedPeriodData a ∧ ∀ i, PolynomialMatrix_4.satisfies_lie_constraints L b fun t => g (z t) i
def analytic_continuation_property : Prop := ∀ s (ζ : V s) R a n q m (f : V a → V m) (G : V a → analytic_polynomial_indices n q) G' T (κ : InvolutionPreservingRepresentation n), ContainsSpecialLinear_1 R → m ≤ R → GeometricallyPrimeLinearPresentation R (BoundedMatrixComparison 1000 a) f →
  (∀ i, characters_agree_on_domain ζ R (BoundedMatrixComparison 1000 a) (f · i)) → dist_le_of_observable_family_close R G G' T → DerivationEmbeddingInvariance R (fun z => Fin.append (f (eval_product_coeff_relation z)) (eval_product_coeff_relation z)) G → κ.det ≠ 0 →
  (∀ i k, PadicComplexValuation R (WeightedColumnData (3 / 4) a) (fun z => f (eval_product_coeff_relation z)) fun z => ((G z)ᵀ * κ * G z : InvolutionPreservingRepresentation q) i k) →
  analytic_family_order_condition (fun z => Sum.elim (f (eval_product_coeff_relation z)) fun p : Fin n × Fin q => G z p.1 p.2) (A 3 R)

def exists_uniform_valuation_bound_of_is_algebraic (b : ℕ) (x : ℝ) : ℝ := (b * (1 + x)) ^ b
section
variable (D : IsHypersurfacePresentation)
def exi_107 (y : complex_coordinate_condition D.n ℝ) (e : complex_coordinate_condition D.n ℂ) : ℝ := (star e ⬝ᵥ (D.exists_exponential_summability y).map ofReal *ᵥ e).re
structure TranslatedThresholdFamily (b : ℕ) : Prop where
  cont_diff_at_smul_fderiv_apply : ContainsSpecialLinear_1 b ∧ projective_point_field_condition D.L b
  exists_scalar_matrix : ∀ (β : ℂ → complex_coordinate_condition D.n ℝ) z (ρ : ℝ), Set.MapsTo β (Metric.ball z ρ) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (Metric.ball z ρ) → ∀ t ∈ Metric.ball z ρ, H.Eqv D ((ρ / (ρ - ‖t - z‖)) ^ b) (β z) (β t)
  symmetric_transform_components : ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, exi_107 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ b * exi_107 D y (D.pm y *ᵥ e)
structure BoundedAnalyticChart (K : analytic_matrix_data.ScaledLaurentMonomialData D) (b : ℕ) : Prop where
  sz : ‖D.y₀‖ ≤ b ∧ ∀ i p, ‖K.A p i‖ ≤ b ∧ ‖K.B i p‖ ≤ b
  block_diagonal_adjoint : ∀ y ∈ D.X, ‖K.cd y‖ ≤ b ∧ ∀ v ∈ Metric.closedBall (K.cd y) (exists_uniform_valuation_bound_of_is_algebraic b ‖y‖)⁻¹, v ∈ K.Ω ∧ ‖K.pt v - y‖ ≤ 1
  mid : ∃ e Ψ : transform_compatible D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.complex_structure_intertwine D.y₀ = 0 ∧
    Ψ * ((scaled_mul_mem_filtration D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
      e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.exi_101 D.y₀)) = 1 ∧ ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b
def BoundedLieFiltration {q : ℕ} (S₀ : InvolutionPreservingRepresentation q) (S₁ : analytic_polynomial_indices q D.n) (y : complex_coordinate_condition D.n ℝ) (G : analytic_polynomial_indices D.n q) : Prop := S₁ * D.exi_101 D.y₀ = S₁ ∧
  (∀ v, D.exi_101 y *ᵥ v = v ↔ ∃ u, (G * S₁) *ᵥ u = v) ∧ ∀ v, D.pm y *ᵥ v = 0 ↔ ∃ u, (G * S₀) *ᵥ u = v
structure MultiplicativeBifiltration (M : ℕ) {κ : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) {r : ℕ} (O : Set (complex_coordinate_condition D.n ℝ))
    (ψ : complex_coordinate_condition D.n ℝ → V r) : Prop where
  op : r ≤ b ∧ ∀ y ∈ O, y ∈ D.X ∧ O ∈ 𝓝[D.X] y ∧ ∀ i, analytic_matrix_data.analytic_at_point D (ψ · i) y
  inv : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ y ∈ O, arithmeticAction_1 γ y ∈ O ∧ ψ (arithmeticAction_1 γ y) = ψ y
  exists_rational_intertwiner_of_weight_vanishing : ∃ ι : κ → Fin r, ∀ y ∈ O, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ y i = c * ψ y (ι i)
  im : ∀ y ∈ O, ∀ p, (∀ Q, complex_polynomial_condition_2 ζ b Q → (eval (ψ y) Q = 0 ↔ eval p Q = 0)) → p ∈ ψ '' O
  mab_100 : ∀ y ∈ O, ∃ γ ∈ D.norm_kronecker_eq_mul M, ‖arithmeticAction_1 γ y‖ ≤ exists_uniform_valuation_bound_of_is_algebraic b ‖ψ y‖
structure DifferentialGeneratingSystem (M b : ℕ) {r q : ℕ} (O : Set (complex_coordinate_condition D.n ℝ)) (ψ : complex_coordinate_condition D.n ℝ → V r) (G : complex_coordinate_condition D.n ℝ → analytic_polynomial_indices D.n q) (G' : complex_coordinate_condition D.n ℝ → analytic_polynomial_indices q D.n)
    (S₀ : InvolutionPreservingRepresentation q) (S₁ : analytic_polynomial_indices q D.n) : Prop where
  integral_of_derivation_valuation_bounds : q ≤ b ∧ ∀ y ∈ O, ∀ i k, analytic_matrix_data.analytic_at_point D (G · i k) y ∧ analytic_matrix_data.analytic_at_point D (G' · k i) y
  inv : ∀ γ ∈ D.norm_kronecker_eq_mul M, (analytic_on_complex_ball.local_parameter D γ - 1) ^ 3 = 0 → ∀ y ∈ O, G (arithmeticAction_1 γ y) = analytic_on_complex_ball.local_parameter D γ * G y ∧ G' (arithmeticAction_1 γ y) * analytic_on_complex_ball.local_parameter D γ = G' y
  fl : ∀ y ∈ O, G y * G' y = 1 ∧ BoundedLieFiltration D S₀ S₁ y (G y)
  aev_100 : ∃ Ω : Fin r → transform_compatible q (MvPolynomial (Fin r) ℂ), (∀ l i k, (Ω l i k).totalDegree ≤ b) ∧ ∀ β : ℂ → complex_coordinate_condition D.n ℝ,
    (∀ᶠ u in 𝓝 0, β u ∈ O) → AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0 → ∀ i k, deriv (fun u => G (β u) i k) 0 =
      (G (β 0) * ∑ l, deriv (fun u => ψ (β u) l) 0 • (Ω l).map (eval (ψ (β 0))) : analytic_polynomial_indices D.n q) i k
  exists_congruent_lift_of_small_coordinates : ∃ Γ : transform_compatible q (MvPolynomial (Fin r) ℂ), (∀ i k, (Γ i k).totalDegree ≤ b) ∧
    ∀ y ∈ O, (G y)ᵀ * scaled_mul_mem_filtration D.L ℂ * G y = Γ.map (eval (ψ y))
  transfer_invariant_valuation_predicate : ∀ y ∈ O, ∀ i k, ‖G y i k‖ ≤ exists_uniform_valuation_bound_of_is_algebraic b (‖y‖ + ‖ψ y‖) ∧ ‖G' y k i‖ ≤ exists_uniform_valuation_bound_of_is_algebraic b (‖y‖ + ‖ψ y‖)
def GradedAnalyticSystem (M : ℕ) {κ : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop := ∃ 𝒪 : Finset (Set (complex_coordinate_condition D.n ℝ)), 𝒪.card ≤ b ∧
  (∀ y ∈ D.X, ∃ O ∈ 𝒪, y ∈ O) ∧ ∀ O ∈ 𝒪, ∃ (r q : ℕ) (ψ : complex_coordinate_condition D.n ℝ → V r) (G : _ → analytic_polynomial_indices D.n q), ∃ G' S₀ S₁,
    MultiplicativeBifiltration D M θ ζ b O ψ ∧ DifferentialGeneratingSystem D M b O ψ G G' S₀ S₁
variable {D} {a : ℕ}
def EquivariantAnalyticProjection (M : ℕ) (y : V a → complex_coordinate_condition D.n ℝ) (T : Fin a → matrix_transformation_group D.n) : Prop := 3 ∣ M ∧ Set.MapsTo y (WeightedColumnData 1 a) D.X ∧
  AnalyticOnNhd ℂ (fun z => D.co D.y₀ (y z)) (WeightedColumnData 1 a) ∧
    ∀ j, T j ∈ D.norm_kronecker_eq_mul M ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ z ∈ WeightedColumnData 1 a, y (z + Pi.single j 1) = arithmeticAction_1 (T j) (y z)
def complex_linear_combination_1 (N : Fin a → complex_coordinate_condition D.n ℚ) (z : V a) : complex_coordinate_condition D.n ℂ := ∑ j, z j • block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (N j))
def lie_index_condition (R : ℕ) (N : Fin a → complex_coordinate_condition D.n ℚ) : Prop := a ≤ R ∧ IteratedIdealBounds R (Matrix.of N) ∧
  ∀ i j k, ad D.L ℚ (N i) *ᵥ N j = 0 ∧ ad D.L ℚ (N i) * ad D.L ℚ (N j) * ad D.L ℚ (N k) = 0
def AlgebraicCoordinateData (e : complex_coordinate_condition D.n ℝ) : Prop := ∀ w : ℂ, 0 ≤ w.im → ∀ x ∈ D.X, ∃ y, D.PeriodUniformization (w • block_mem_lie_algebra_iff e) x y
def IndicatorDecomposition {K : Type} [Field K] (e h f : complex_coordinate_condition D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
def analytic_shift_condition (h : complex_coordinate_condition D.n ℝ) (l : ℤ) (w : complex_coordinate_condition D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (l : ℝ) • w
def derivation_order_submodule (R : ℕ) (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ ∃ P : transform_compatible D.n ℤ, P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ R) ∧
  ∃ χ, SiegelGeometry.DifferentialHeightData (1 / R) ((SiegelGeometry.real_matrix_of_int P)ᵀ * D.exists_exponential_summability y * SiegelGeometry.real_matrix_of_int P) χ
end

def normalized_weight_valuation_condition : Prop := indexed_box_principle fun D M _ _ θ => ∀ s (ζ : V s) b r O (ψ : _ → V r) a (g : V a → V r), MultiplicativeBifiltration D M θ ζ b O ψ →
  AnalyticOnNhd ℂ g (BoundedMatrixComparison 1000 a) → Set.MapsTo g (BoundedMatrixComparison 1000 a) (ψ '' O) → ∀ y₁ ∈ O, ψ y₁ = g 1 →
    ∃ y T, EquivariantAnalyticProjection M y T ∧ y 0 = y₁ ∧ ∀ z ∈ WeightedColumnData 1 a, y z ∈ O ∧ ψ (y z) = g (eval_product_coeff_relation z)
def parabolic_automorphism_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) M R a (y : V a → complex_coordinate_condition D.n ℝ) T, TranslatedThresholdFamily D R → a ≤ R → EquivariantAnalyticProjection M y T → ‖y 0‖ ≤ R → ∃ N, lie_index_condition (A 1 R) N ∧
  (∀ j, analytic_on_complex_ball.local_parameter D (T j) = D.e2 (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (N j))) ∧ Adj_101 (A 1 R) (T j)) ∧ ∀ z ∈ WeightedColumnData (3 / 4) a, ‖y z‖ ≤ A 1 R * (1 + ‖z‖) ^ A 1 R
def signed_level_modular_matrix_condition : Prop := ∀ (D : IsHypersurfacePresentation) e, ad D.L ℝ e ^ 3 = 0 → ∀ x ∈ D.X, (∀ w : ℂ, 0 ≤ w.im → ∃ y, D.PeriodUniformization (w • block_mem_lie_algebra_iff e) x y) → AlgebraicCoordinateData e
def intermediate_field_place_condition_5 : Prop := ∀ (D : IsHypersurfacePresentation) M R R' a q (y : V a → complex_coordinate_condition D.n ℝ) T N (G : _ → analytic_polynomial_indices D.n q) G' S₀ S₁, TranslatedThresholdFamily D R → EquivariantAnalyticProjection M y T → ‖y 0‖ ≤ R → lie_index_condition R N →
  (∀ j, analytic_on_complex_ball.local_parameter D (T j) = D.e2 (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (N j)))) → dist_le_of_observable_family_close R' G G' (fun j => analytic_on_complex_ball.local_parameter D (T j)) →
  (∀ z ∈ WeightedColumnData (3 / 4) a, BoundedLieFiltration D S₀ S₁ (y z) (G z)) → (∀ j, AlgebraicCoordinateData (cartier_operator_of_perfect_field (N j))) ∧ ∀ z : V a,
    (∀ j, |(z j).re| ≤ 1 ∧ 0 ≤ (z j).im) → ∃ x ∈ D.X, ‖x‖ ≤ A 1 R ∧ D.PeriodUniformization (complex_linear_combination_1 N fun j => I * (z j).im) x (y z)
def coordinate_field : Prop := ∀ (D : IsHypersurfacePresentation) R e, TranslatedThresholdFamily D R → ad D.L ℝ e ^ 3 = 0 → AlgebraicCoordinateData e → ∀ t : ℝ, 0 ≤ t → ∀ x ∈ D.X, ∀ y, D.PeriodUniformization ((I * t) • block_mem_lie_algebra_iff e) x y →
  (∀ v, exi_107 D y (D.pm y *ᵥ D.e2 ((I * t) • block_mem_lie_algebra_iff e) *ᵥ v) ≤ R * exi_107 D x v) ∧ t ^ 2 * exi_107 D y (block_mem_lie_algebra_iff e) ≤ A 1 R
def coordinate_degree_condition : Prop := ∀ (D : IsHypersurfacePresentation) (R : ℕ) (e h f y : complex_coordinate_condition D.n ℝ) (t : ℝ), ContainsSpecialLinear_1 R → projective_point_field_condition D.L R → y ∈ homogeneous_system_of_integral_extension D.L → IndicatorDecomposition e h f →
  ‖e‖ ≤ R → ‖h‖ ≤ R → ‖f‖ ≤ R → 0 ≤ t → (∀ v, exi_107 D y (D.pm y *ᵥ D.e2 ((I * t) • block_mem_lie_algebra_iff e) *ᵥ v) ≤ R * ‖v‖ ^ 2) →
    ∀ l w, analytic_shift_condition h l w → exi_107 D y (block_mem_lie_algebra_iff w) * (1 + t) ^ l ≤ exists_ring_maps_with_nilpotent_images 4 R * ‖w‖ ^ 2
def lie_matrix_subgroup : Prop := ∀ (D : IsHypersurfacePresentation) (e h f : complex_coordinate_condition D.n ℝ), IndicatorDecomposition e h f → AlgebraicCoordinateData e → ∀ x ∈ D.X, ∃ w₁ w₂, analytic_shift_condition h 1 w₁ ∧ analytic_shift_condition h 2 w₂ ∧
  ∀ u y, analytic_shift_condition h 2 u → D.PeriodUniformization (I • block_mem_lie_algebra_iff u) x y → finite_scale_index.N.exists_rational_intertwiner_of_weight_vanishing D y *ᵥ (h + w₁ + w₂) = -(h + w₁ + w₂)
def joint_eigenvalue_integrality_and_bound : Prop := ∀ (D : IsHypersurfacePresentation) R a (N : Fin a → complex_coordinate_condition D.n ℚ), ContainsSpecialLinear_1 R → projective_point_field_condition D.L R → lie_index_condition R N → (∀ j, AlgebraicCoordinateData (cartier_operator_of_perfect_field (N j))) →
  ∃ (h f : Fin a → complex_coordinate_condition D.n ℚ) (P : transform_compatible D.n ℤ) (l : Fin a → Fin D.n → ℤ), IteratedIdealBounds (A 1 R) (Matrix.of h) ∧ IteratedIdealBounds (A 1 R) (Matrix.of f) ∧
    P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, IndicatorDecomposition (∑ j ∈ Finset.Iic k, N j) (h k) (f k) ∧
      (∀ j ≤ k, analytic_shift_condition (cartier_operator_of_perfect_field (h k)) 2 (cartier_operator_of_perfect_field (N j))) ∧ (∀ j, analytic_shift_condition (cartier_operator_of_perfect_field (h k)) 0 (cartier_operator_of_perfect_field (h j))) ∧
        ∀ i, analytic_shift_condition (cartier_operator_of_perfect_field (h k)) (l k i) (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pᵀ i))) ∧ ∀ j, 0 < l k i → 0 ≤ l j i
def theta_locus_cardinality_criterion : Prop := ∀ (D : IsHypersurfacePresentation) R a (N : Fin a → complex_coordinate_condition D.n ℚ), TranslatedThresholdFamily D R → lie_index_condition R N → (∀ j, AlgebraicCoordinateData (cartier_operator_of_perfect_field (N j))) → ∀ t : Fin a → ℝ,
  (∀ j, 0 ≤ t j) → ∀ x ∈ D.X, ‖x‖ ≤ R → ∀ y, D.PeriodUniformization (complex_linear_combination_1 N fun j => I * t j) x y → derivation_order_submodule (A 3 R) y
def trace_ratio_polynomial_relation_condition : Prop := ∀ n R (Q : transform_compatible n ℝ) (U : transform_compatible n ℤ) χ χ', ContainsSpecialLinear_1 R → n ≤ R → U.det ≠ 0 → |U.det| ≤ R → SiegelGeometry.DifferentialHeightData (1 / R) Q χ →
  SiegelGeometry.DifferentialHeightData (1 / R) ((SiegelGeometry.real_matrix_of_int U)ᵀ * Q * SiegelGeometry.real_matrix_of_int U) χ' → ∀ i j, |U i j| ≤ A 1 R
def analytic_continuation_hypothesis_3 : Prop := indexed_box_principle fun D M _ _ θ => ∀ R 𝔉 c P, ContainsSpecialLinear_1 R → D.n ≤ R → Adj_101 R P →
  (∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul M, 𝔉 (arithmeticAction_1 γ y) ∧ derivation_order_submodule R (arithmeticAction_1 γ y)) → PolynomialMethods.F.coordinate_polynomial_complexity D θ 𝔉 c → PolynomialMethods.F.coordinate_polynomial_complexity D θ (D.CompatibleValuationFamily P (1 / R)) fun δ e => A 3 R * c δ e
def intermediate_field_ideal_condition : Prop := ∀ (D : IsHypersurfacePresentation) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) M b a m q (y : V a → complex_coordinate_condition D.n ℝ) T (g : V a → V m) (ι : κ → Fin m)
  (G : V a → analytic_polynomial_indices D.n q) S₀ S₁, ContainsSpecialLinear_1 b → D.n ≤ b → EquivariantAnalyticProjection M y T → AnalyticOnNhd ℂ g (PolarizedPeriodData a) → (∀ i k, AnalyticOnNhd ℂ (G · i k) (PolarizedPeriodData a)) →
  (∀ z ∈ PolarizedPeriodData a, (∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ (y z) i = c * g z (ι i)) ∧ BoundedLieFiltration D S₀ S₁ (y z) (G z) ∧ ∀ᶠ w in 𝓝[≠] z, y w ≠ y z) →
  analytic_family_order_condition (fun z => Sum.elim (g z) fun p : Fin D.n × Fin q => G z p.1 p.2) b →
  PolynomialMethods.F.coordinate_polynomial_complexity D θ (· ∈ y '' PolarizedPeriodData a) fun δ e => exists_ring_maps_with_nilpotent_images (D.n ^ 2 + 40) (δ + e + b)
def polynomial_filtration_condition_2 : Prop := indexed_box_principle fun D M _ _ θ => ∀ s (ζ : V s) F b, GradedGeneratorBounds ζ F → TranslatedThresholdFamily D b → GradedAnalyticSystem D M θ ζ b →
  ∀ P, Adj_101 b P → PolynomialMethods.F.coordinate_polynomial_complexity D θ (D.CompatibleValuationFamily P (1 / b)) (exists_auxiliary_polynomial_degree_bound D.n (derivation_finset_prod (mem_succ_of_bounded_iteration F) b))
def dehomogenization_coeff_spec_1 : Prop := ∀ (D : IsHypersurfacePresentation) (K : analytic_matrix_data.ScaledLaurentMonomialData D) M b k r (θ : complex_coordinate_condition D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r), ContainsSpecialLinear_1 b → projective_point_field_condition D.L b → BoundedAnalyticChart D K b →
  0 < k → k ≤ b → r ≤ b → (∀ i, D.OrthogonalTripotentDecomposition M k (θ · i)) →
  (∀ j f, D.OrthogonalTripotentDecomposition M (k * j) f → ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) →
  (∀ y ∈ D.X, ‖θ y‖ ≤ exists_uniform_valuation_bound_of_is_algebraic b ‖y‖ ∧ 1 ≤ exists_uniform_valuation_bound_of_is_algebraic b ‖y‖ * ‖θ y‖) → let W := fib_100.exists_auxiliary_polynomial_degree_bound K.toHomogeneousConePresentation fun i x => θ x (J i)
  D.OrthogonalTripotentDecomposition M (k * (K.N + 1) + 1) W ∧ ∃ (q : ℕ) (G : _ → analytic_polynomial_indices D.n q), ∃ G' S₀ S₁, DifferentialGeneratingSystem D M (A 1 b) {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}
    (fun y => (Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / W y ^ k) fun i => θ y i / θ y (J 0) : V (r + 1))) G G' S₀ S₁
def parabolic_automorphism_condition : Prop := ∀ (D : IsHypersurfacePresentation) M M' b r r' q O O' (ψ : _ → V r) (ψ' : _ → V r') (G : _ → analytic_polynomial_indices D.n q) G' S₀ S₁
  (Q : Fin r → MvPolynomial (Fin r') ℂ), ContainsSpecialLinear_1 b → M ∣ M' → O' ⊆ O → DifferentialGeneratingSystem D M b O ψ G G' S₀ S₁ → (∀ l, (Q l).totalDegree ≤ b) →
  (∀ y ∈ O', y ∈ D.X ∧ (∀ i, analytic_matrix_data.analytic_at_point D (ψ' · i) y) ∧ (∀ l, ψ y l = eval (ψ' y) (Q l)) ∧ ‖ψ y‖ ≤ exists_uniform_valuation_bound_of_is_algebraic b (‖y‖ + ‖ψ' y‖)) →
    ∀ b', A 1 b ≤ b' → DifferentialGeneratingSystem D M' b' O' ψ' G G' S₀ S₁
def global_valuation_condition_6 : Prop := ∀ D : IsHypersurfacePresentation, ∃ K, ∀ᶠ b in atTop, TranslatedThresholdFamily D b ∧ BoundedAnalyticChart D K b
def analytic_multivariate_polynomial_condition : Prop := indexed_box_principle fun D M _ _ θ => ∃ (s : ℕ) (ζ : V s), ∀ᶠ b in atTop, GradedAnalyticSystem D M θ ζ b
def intermediate_field_matrix_condition_of_bounds : Prop := polynomial_filtration_condition_2 → exists_graded_generator_bounds → global_valuation_condition_6 → analytic_multivariate_polynomial_condition → finite_scale_index.valuation_reduction_principle → finite_scale_index.unlikely_intersection_height_bound → eventual_bounded_theta_family
def nat_function_growth_condition_3 (F : ℕ → ℕ) : Prop := ∀ D R b, HeightGrowthBounds D R → F R ≤ b → TranslatedThresholdFamily D b ∧ ∃ K : analytic_matrix_data.ScaledLaurentMonomialData D, dependent_automorphy_entries ℂ b K.B ∧ BoundedAnalyticChart D K b
def analytic_continuity_condition_48 (F : ℕ → ℕ) : Prop := local_section_map_property fun D C M R => ∃ ζ : ℂ, is_dependent_over_set (F R) ζ ∧ ∀ b, F R ≤ b → GradedAnalyticSystem D M (C.θ M) ![ζ] b

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue

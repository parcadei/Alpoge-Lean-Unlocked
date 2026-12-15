import P.FieldRangeLeOfRatiosGenerate_M79294

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

structure SmallHeightProjectorCriteria {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n) : Prop where
  low : ∀ c y, K.sequence_level_condition c y → c ≤ K.Q ^ 200 → K.S.wit_100 y
  mid : ∀ c y, K.sequence_level_condition c y → c ≤ K.Q ^ 10 → K.AdjointInvariantProjector y
  polynomial_subspace_of_projector : ∀ y, K.AdjointInvariantProjector y → K.S.wit_100 y
  mono : ∀ c c' y, K.sequence_level_condition c y → c ≤ c' → K.sequence_level_condition c' y
  mv : ∀ (g : configuration_permutation_subgroup) y, A.type_a_weight_parity_condition y → A.D (g • y) = A.D y ∧ isi_100 (g • y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation ∧ (∀ c, K.sequence_level_condition c y → K.sequence_level_condition c (g • y)) ∧
    (K.is_scale_bounded_sequence y → K.is_scale_bounded_sequence (g • y)) ∧ (K.AdjointInvariantProjector y → K.AdjointInvariantProjector (g • y))
  box : ∀ c c' y y', K.sequence_level_condition c y → K.sequence_level_condition c' y' → c + c' ≤ K.Q ^ 60 → K.sequence_level_condition (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.sequence_level_condition c y → K.sequence_level_condition (N * c) ((N : ℝ≥0) • y)
  dist_segment_le_max : ∀ y, K.is_scale_bounded_sequence y → K.sequence_level_condition 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.sequence_level_condition c y → A.GeneratedSublattice (y.step l) ∧ -A.finrank_adjoin_le_card_of_galois_labels (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.GeneratedSublattice T → -A.finrank_adjoin_le_card_of_galois_labels T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.sequence_level_condition 1 x →
    K.AdjointInvariantProjector ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ∧ K.AdjointInvariantProjector (x ⊞₂ (N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T)
  zero : K.sequence_level_condition 0 0
def prime_index_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), K.ScaleSeparationBounds_1 → SmallHeightProjectorCriteria K

structure RepresentationMonotonicity {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) : Prop where
  mono : ∀ a y e e' i i' c c', K.LieRepresentationData Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.LieRepresentationData Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → augmented_index_sum) φ (w' : σ → 𝒜' → A.Pol_101) (g : configuration_permutation_subgroup) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply φ Z') (i' * K.π) → weight_map_compatible φ w w' → K.LieRepresentationData Z w a y e (i + i') c →
    K.LieRepresentationData Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.Pol_101) (g : configuration_permutation_subgroup) a y e i c, (∀ α, Loc (Z α)) → uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply φ Z) K.π →
    (∀ v, ψ (φ v) = v) → weight_map_compatible ψ w w' → K.LieRepresentationData Z w a y e (i + 1) c → K.LieRepresentationData Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.LieRepresentationData Z w a y e i c → K.LieRepresentationData Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.LieRepresentationData Z w (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.LieRepresentationData Z w a y e i c → K.LieRepresentationData Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  dist_segment_le_max : ∀ a y e i, K.is_scale_bounded_sequence y → K.LieRepresentationData Z w a y e i 1 → K.LieRepresentationData Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, projective_direction_relation P w) → K.LieRepresentationData Z w 0 0 0 i 0
  finite_polynomial_system_estimate : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.Pol_101) (a : σ × Fin n → ℝ≥0) y e i m, FilteredValuationUnit top bot →
    (∀ β, c β = 0 ∨ ∀ l, norm_kronecker_eq_mul (fun j => a (top β, j)) l ≤ norm_kronecker_eq_mul (fun j => a (bot β, j)) l) →
    (K.LieRepresentationData Z (weighted_incidence_operator top bot c w) a y e i m ↔ K.LieRepresentationData Z w a y e i m)
  rescaled_level_condition : ∀ a y e i c, K.LieRepresentationData Z w a y e i c → K.S.algebraic_coordinate_polynomial_condition Z y e (i * K.π) (c * K.μ)
def finite_prime_condition_6 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), K.ScaleSeparationBounds_1 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101), RepresentationMonotonicity K Z w
structure BlockFrameCompatibility {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n) (σ : Type) [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ] : Prop where
  frame : ∀ P, projective_direction_relation P (K.exists_complementary_rank_minor σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [exponent_vector_bound τ] (f : τ → σ), Function.Injective f →
    (∀ β, exponent_vector_bound.int (f β) = exponent_vector_bound.int β) → weight_map_compatible (fun v => v ∘ Prod.map f id) (K.exists_complementary_rank_minor τ) (K.exists_complementary_rank_minor σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → exponent_vector_bound.int γ = true →
    weight_map_compatible (lift_exponent_transform (transfer_exponent α γ u)) (K.exists_complementary_rank_minor σ) (weighted_incidence_operator (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.Pol_101)) (K.exists_complementary_rank_minor σ))
  finite_polynomial_system_estimate : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), FilteredValuationUnit top bot →
    (∀ v, weighted_incidence_operator_1 top bot (-c) (weighted_incidence_operator_1 top bot c v) = v) ∧ matrix_row_condition (weighted_incidence_operator_1 top bot c) ∧
    ((∀ β, exponent_vector_bound.int (top β) = false ∧ exponent_vector_bound.int (bot β) = true) → ∀ e : B → A.Pol_101,
      weight_map_compatible (weighted_incidence_operator_1 top bot c) (weighted_incidence_operator top bot e (K.exists_complementary_rank_minor σ)) (weighted_incidence_operator top bot (fun β => e β + K.val (c β)) (K.exists_complementary_rank_minor σ)))
def block_frame_and_weight_action_laws : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ], BlockFrameCompatibility K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), normalized_weight_polynomial K dep 0 = K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep) ∧
    weight_coordinate_operator K dep 0 = id ∧ (∀ v, weight_coordinate_operator K dep (-z) (weight_coordinate_operator K dep z v) = v) ∧ weight_map_compatible (weight_coordinate_operator K dep z) (normalized_weight_polynomial K dep z') (normalized_weight_polynomial K dep (z' + z)) ∧
    (∀ P, projective_direction_relation P (normalized_weight_polynomial K dep z)) ∧ normalized_weight_polynomial K dep z =
      weighted_incidence_operator (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep)) (fun β => (β, true)) (fun β => K.val (z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))) (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))
def prime_ideal_condition_33 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), K.ScaleSeparationBounds_1 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ] {τ : Type} [Fintype τ] [DecidableEq τ] [exponent_vector_bound τ] (f : τ → σ)
  (Z : σ × K.C → augmented_index_sum) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, exponent_vector_bound.int (f β) = exponent_vector_bound.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.LieRepresentationData (Z ∘ Prod.map f id) (K.exists_complementary_rank_minor τ) b y e i c → K.LieRepresentationData Z (K.exists_complementary_rank_minor σ) a y e i c
def finite_prime_condition_1 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), K.ScaleSeparationBounds_1 → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : NormalizedWeightCoordinates dep × K.C → augmented_index_sum)
  (z z' : ι → K.C → ℤ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ),
  (∀ β, s β ≤ t β ∨ z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = z' (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) →
  K.LieRepresentationData F (normalized_weight_polynomial K dep z) (ξ • G.wt dep s t) y e i m → K.LieRepresentationData F (normalized_weight_polynomial K dep z') (ξ • G.wt dep s t) y e i m
def separated_scale_invariance_and_permutation : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), K.ScaleSeparationBounds_1 → (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → augmented_index_sum) (z : 𝒜 → ℝ) (i : ℕ), CharZeroCoordinateData Z z 0 →
    (∀ α, K.prime_parameter_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.Inv_100 Z (i * K.π) ∧ K.S.Inv_100 Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → augmented_index_sum) (z : σ → ℝ), CharZeroCoordinateData Z (K.image_kernel_factorizations z) 0 → Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.prime_parameter_2 ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.Inv_100 Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → K.prime_parameter_2 ≤ z γ → |(u : ℝ)| * Real.exp (z γ + K.prime_parameter_2) ≤ Real.exp (z α) →
      ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply (lift_exponent_transform (transfer_exponent α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), FilteredValuationUnit top bot → (∀ β, K.prime_parameter_2 ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.prime_parameter_2) ≤ Real.exp (z (top β) - K.exists_common_exceptional_integer I)) →
      ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply (weighted_incidence_operator_1 top bot c) Z) (K.π / 4)
def lie_representation_approximation_bounds : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), K.ScaleSeparationBounds_1 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → augmented_index_sum)
  (w : σ → 𝒜 → A.Pol_101) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ), K.S.Inv_100 Z ((10 : ℕ) * K.π) →
  K.LieRepresentationData Z w a y e i c → K.LieRepresentationData Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 → |dist y y' - g_of_lefschetz_and_symmetric_operators K.S a b| ≤ e + e' + 1 ∧
  |matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation - map_111 K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * g_of_lefschetz_and_symmetric_operators K.S b 0 + e' * (g_of_lefschetz_and_symmetric_operators K.S a 0 + 2 * e) + 1 ∧
  |isi_100 y.exists_maximal_ideal_of_valuation - g_of_lefschetz_and_symmetric_operators K.S a 0| ≤ e ∧ |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ e ∧ g_of_lefschetz_and_symmetric_operators K.S a a = 0
def finite_prime_projector_condition : Prop := ∀ {X : Type} [MetricSpace X] [MulAction configuration_permutation_subgroup X] [IsIsometricSMul configuration_permutation_subgroup X] {σ : Type} [Fintype σ] (Z : σ → augmented_index_sum)
  (pt : X), (∀ α, Loc (Z α)) → orbit_approximation Z pt id 0 0 ∧ (∀ φ p δ p' δ', orbit_approximation Z pt φ p δ → p ≤ p' → δ ≤ δ' → orbit_approximation Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', orbit_approximation Z pt φ p δ → orbit_approximation Z pt φ' p' δ' → orbit_approximation Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (exists_specialization_aeval_ne_zero : X), orbit_approximation Z pt φ p δ → orbit_approximation Z exists_specialization_aeval_ne_zero φ p (δ + 2 * dist pt exists_specialization_aeval_ne_zero)
def prime_distribution_condition_13 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ] (Z : σ × K.C → augmented_index_sum) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  CharZeroCoordinateData Z (K.image_kernel_factorizations z) 0 → (∀ α, K.Pol_100 (exponent_vector_bound.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.is_scale_bounded_sequence y ∧ K.LieRepresentationData Z (K.exists_complementary_rank_minor σ) a y (K.eval_append_rename_right 60) 100 1 ∧ A.D y ≤ K.affineHeight_1 z a + K.eval_append_rename_right 60 * K.lam * K.J
def prime_place_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), K.ScaleSeparationBounds_1 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → augmented_index_sum)
  (w w' : σ → 𝒜 → A.Pol_101) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ) (g : Fin K.k → configuration_permutation_subgroup)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ → weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.is_scale_bounded_sequence y → K.LieRepresentationData Z w a y (K.eval_append_rename_right 60) 100 1 → (∀ P, projective_direction_relation P w') →
  (∀ v, uniform_polynomial_criterion (permute_configuration (g v) Z) (cont_diff_at_complex_linear_apply (φ v) Z) K.π ∧
    weight_map_compatible (φ v) w (weighted_incidence_operator (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.Pol_101)) w')) →
  ∃ C : A.FixedPairDecomposition K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.Pol_101, lie_hom_of_commutator s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.LieRepresentationData Z (weighted_incidence_operator (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w') ((K.k : ℝ≥0) • a) (C.exi_113 s)
      (K.k * (2 * K.eval_append_rename_right 60)) 99 2
def finite_type_prime_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), K.ScaleSeparationBounds_1 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ] (Z : σ × K.C → augmented_index_sum) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), CharZeroCoordinateData Z (K.image_kernel_factorizations z) 0 → (∀ δ, K.prime_parameter_2 ≤ z δ) → Fintype.card σ ≤ K.Q ^ 15 → α ≠ γ →
  exponent_vector_bound.int γ = true → z γ + 2 * K.prime_parameter_2 ≤ z α → K.is_scale_bounded_sequence y → K.LieRepresentationData Z (K.exists_complementary_rank_minor σ) a y (K.eval_append_rename_right 60) 100 1 →
  weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.hol_101 K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.prime_parameter_2 ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    orbit_approximation (X := A.X P.1) Z ((A.exi_101 P.1).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) (lift_exponent_transform (transfer_exponent α γ (((P.1 : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20)
      (m * K.eval_append_rename_right 59)
def prime_exponent_bound : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), K.ScaleSeparationBounds_1 → ∀ {𝒮 𝒜 σ : Type} [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z₀ : 𝒮 → augmented_index_sum) (Z : 𝒜 → augmented_index_sum) (z₀ : 𝒮 → ℝ) (z : 𝒜 → ℝ) (I₀ I : Finset prime_measure_index)
  (w : σ → 𝒮 ⊕ 𝒜 → A.Pol_101) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), CharZeroCoordinateData (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 →
  Disjoint I₀ I → (∀ s, DependsOn (Z₀ s) (I₀ : Set prime_measure_index)) → (∀ α, DependsOn (Z α) (I : Set prime_measure_index)) →
  (∀ P, projective_direction_relation P fun α => w α ∘ Sum.inr) → K.LieRepresentationData (Sum.elim Z₀ Z) w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : configuration_permutation_subgroup) (Z' : 𝒜 → augmented_index_sum) (I' : Finset prime_measure_index), weighted_witt_matrix_condition I₀ h ∧ Disjoint I₀ I' ∧
    (∀ α, DependsOn (Sum.elim Z Z' α) (I' : Set prime_measure_index)) ∧ (∀ P, projective_direction_relation P fun α => split_weights w α ∘ Sum.inr) ∧
    CharZeroCoordinateData (Sum.elim Z₀ (Sum.elim Z Z')) (Sum.elim z₀ (Sum.elim z z)) 0 ∧
    K.LieRepresentationData (Sum.elim Z₀ (Sum.elim Z Z')) (split_weights w) (sum_weights a a) (y ⊞₂ h • y) (2 * e + 1) i (2 * c + 1) ∧
    g_of_lefschetz_and_symmetric_operators K.S (sum_weights a a) 0 = √2 * g_of_lefschetz_and_symmetric_operators K.S a 0
def DisjointPrimeBlocks : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n), K.ScaleSeparationBounds_1 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ]
  (Z : σ × K.C → augmented_index_sum) (z : σ → ℝ) (I₀ I : Finset prime_measure_index) (a : σ × Fin n → ℝ≥0) (y : A.M.F), CharZeroCoordinateData Z (K.image_kernel_factorizations z) 0 →
  Fintype.card σ ≤ K.Q ^ 15 → Disjoint I₀ I → (∀ α c, c ≠ ∅ → DependsOn (Z (α, c)) (I₀ : Set prime_measure_index)) →
  (∀ α, DependsOn (Z (α, ∅)) (I : Set prime_measure_index)) → K.LieRepresentationData Z (K.exists_complementary_rank_minor σ) a y (K.eval_append_rename_right 60) 100 1 →
  ∃ (U : ℕ → A.M.F) (h : ℕ → configuration_permutation_subgroup), (∀ l, weighted_witt_matrix_condition I₀ (h l)) ∧ U 0 = y ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧
    ∀ l ≤ K.j₀, K.sequence_level_condition (K.Q ^ 43) (U l) ∧ isi_100 (U l).exists_maximal_ideal_of_valuation ≤ √2 ^ l * g_of_lefschetz_and_symmetric_operators K.S a 0 + 2 ^ l * (2 * K.eval_append_rename_right 60)

def polynomial_parameter_bound : Prop := ∀ {A : MaskedCoefficientBounds} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), ResidueActionInvariance A C → 1 ≤ R → k ≤ R → A.type_a_weight_parity_condition x → weighted_atlas_transform.is_bounded_integral_filtration x R → A.GeneratedSublattice T → (A.exi_101 q).compact_chart_density_gluing Λ = 0 →
  (A.exi_101 q).compact_chart_density_gluing p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (isi_100 x.exists_maximal_ideal_of_valuation + δ) →
  Real.log (q : ℕ) * (A.exi_101 q).b x Λ + J * matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - δ * J * isi_100 x.exists_maximal_ideal_of_valuation ≤ Real.log (q : ℕ) * (A.exi_101 q).b x p →
  -A.prime_local_weight_1 q Λ (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ X → A.prime_local_weight_1 q Λ x ≤ Y →
  k * A.projective_residue_value q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + (k : ℝ) ^ 2 / 2 + δ * (2 * isi_100 x.exists_maximal_ideal_of_valuation + k))
def projector_finite_prime_condition : Prop := ∀ {A : MaskedCoefficientBounds} (C J c log_104 eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : configuration_permutation_subgroup)
  (x x' : A.M.F) (S K : A.M.Sub Unit), ResidueActionInvariance A C → A.GeneratedSublattice S → A.GeneratedSublattice K → (A.exi_101 q).compact_chart_density_gluing p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.projective_residue_value q p T ≤ J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + log_104) →
  (∀ T, A.projective_residue_value q Λ T + J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - eL ≤ A.projective_residue_value q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.prime_local_pairing q S K ≤ J * c * Con_101.rel S K - A.projective_residue_value q (g • Λ) S - A.projective_residue_value q Λ K + 4 + 2 * log_104 + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

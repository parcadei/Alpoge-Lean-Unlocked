import P.TranslatedFrame_M84806
import P.Height_M71792
import P.NumberFieldCoordinateConditions_M76127

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module CategoryTheory AlgebraicGeometry ComplexTorusAction IsDedekindDomain

abbrev torus_action_principle (p : ∀ {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}, ComplexTorusAction g k Γ → Prop) : Prop :=
  ∀ g k Γ (X : ComplexTorusAction g k Γ), p X

def lattice_span_and_projective_evaluation : Prop := torus_action_principle fun {g _ _} X => ∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ) (f : _ → Fin m → ℂ) (Λ : _),
  Submodule.span ℂ (Set.range ψ) = theta_function_space X.Ω X.lattice (16 ^ 2) ∧ Pro_100 f Λ ∧
    (∀ a, eve_101 X.Ω a ∈ Λ ↔ a ∈ X.period_subgroup_locus) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (eve_101 X.Ω a)

def ideal_class_condition : Prop := torus_action_principle fun X => ∀ σ a, ∃ a', X.paired_label_condition σ a a'

def ideal_class_condition_4 : Prop := torus_action_principle fun {g _ _} X => ∀ σ,
  (∀ a a' b b', X.paired_label_condition σ a a' → b - a ∈ X.period_subgroup_locus → (X.paired_label_condition σ b b' ↔ b' - a' ∈ X.period_subgroup_locus)) ∧
    (∀ a a' : auxiliary_index_type (Fin g), X.action σ a = a' → X.paired_label_condition σ (chain_of_injective_reindexing a) (chain_of_injective_reindexing a')) ∧ ∀ a a', X.paired_label_condition σ a a' → X.paired_label_condition σ⁻¹ a' a

def paired_label_condition_sub : Prop := torus_action_principle fun X => ∀ σ a a' b b', X.paired_label_condition σ a a' → X.paired_label_condition σ b b' → X.paired_label_condition σ (a - b) (a' - b')

def polarized_period_relations : Prop := torus_action_principle fun {g k Γ} X => ∀ N ≠ 0, Even N → X.EvenThetaFamily N (theta_series_summand N X.Ω) ∧
  (∀ a, ∃ b, theta_series_summand N X.Ω b a ≠ 0) ∧ ∀ d, Γ.index ≠ 0 → Γ.index ≤ d →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), finrank ℚ L ≤ (d * integral_degree_bound_7 g k N).factorial ∧
      ∀ a, X.preserves_edge_data a → ∃ y, is_etale_polynomial_presentation i y (theta_series_summand N X.Ω · a)

def ideal_norm_condition_3 : Prop := ∀ (ι L L' : Type) [Fintype ι] [Field L] [NumberField L] [Field L'] [NumberField L']
  (i : L →+* ℂ) (i' : L' →+* ℂ) (v : ι → ℂ) y y', is_etale_polynomial_presentation i y v → is_etale_polynomial_presentation i' y' v →
    logHeight y / finrank ℚ L = logHeight y' / finrank ℚ L'

def operator_matrix_transport_and_adjoint : Prop := torus_action_principle fun {g _ Γ} X => ∀ (r s : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ]
  (F : ι → V (Fin g) → ℂ) (G : κ → V (Fin g) → ℂ), Γ.index ≠ 0 → X.EvenThetaFamily r F → X.EvenThetaFamily s G →
    (∀ a, ∃ l, F l a ≠ 0) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (c : ℝ), ∀ a, X.preserves_edge_data a →
      ∃ x y, is_etale_polynomial_presentation i x (F · a) ∧ is_etale_polynomial_presentation i y (G · a) ∧ r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c

def dedekind_integrality_condition_17 : Prop := torus_action_principle fun {g _ Γ} X => ∀ a (η : ℝ), X.preserves_edge_data a →
  (∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ), Γ.index ≠ 0 → X.EvenThetaFamily r F → (∀ x, ∃ l, F l x ≠ 0) →
    local_function_family_bound F a (r ^ 2 * η) → X.period_value_model_condition a η) ∧ ∀ (ν : ℕ) a', ν ≠ 0 → ν • a - a' ∈ X.period_subgroup_locus →
      X.preserves_edge_data a' ∧ (X.period_value_model_condition a η → X.period_value_model_condition a' (ν ^ 2 * η))

def number_field_ideal_condition_15 : Prop := torus_action_principle fun {_ _ Γ} X => ∀ g' k' (Y : ComplexTorusAction g' k' Γ) (φ : Hom Y X) b, φ.PolarizedTorusEmbedding →
  (X.preserves_edge_data (φ.real b) ↔ Y.preserves_edge_data b) ∧ (Γ.index ≠ 0 → Y.preserves_edge_data b → ∀ η, X.period_value_model_condition (φ.real b) η ↔ Y.period_value_model_condition b η)

def exists_split_polarized_torus_embedding : Prop := torus_action_principle fun {g _ Γ} X => ∃ (W : ComplexTorusAction (8 * g) 1 Γ) (ψ : Hom X W) (χ : Hom W X),
  ψ.PolarizedTorusEmbedding ∧ ∀ a, χ.real (ψ.real a) = a

def linear_period_action_of_rank_failure : Prop := torus_action_principle fun {g k _} X => ∀ r t a, g + k + r ≤ t → r ≠ 0 → Even r → X.preserves_edge_data a →
  ¬ X.vector_rank_condition r a → ∃ (p : _) (q : V (Fin g) →ₗ[ℝ] V (Fin g)), X.LinearPeriodAction p (logarithmic_error_term t).factorial ∧
    (∀ x, chain_of_injective_reindexing (p x) = q (chain_of_injective_reindexing x)) ∧ ∃ x, (logarithmic_error_term t).factorial • a - q x ∈ X.period_subgroup_locus

def torus_hom_lifting : Prop := torus_action_principle fun {g k Γ} X => ∀ c p (q : V (Fin g) →ₗ[ℝ] V (Fin g)), c ≠ 0 →
  X.LinearPeriodAction p c → (∀ x, chain_of_injective_reindexing (p x) = q (chain_of_injective_reindexing x)) →
    ∃ g' < g, ∃ (Y : ComplexTorusAction g' (k * k * c) Γ) (φ : Hom Y X), φ.PolarizedTorusEmbedding ∧ ∀ x, ∃ b, φ.real b = q x

abbrev weighted_order_bound (e C : ℕ → ℕ → ℕ) : Prop := ∀ t, NumberFieldPolynomials_2.degree_bound_condition_3 t (e t) (C t)

def quadratic_height_growth : Prop := ∀ e C (g N d : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : ℕ → FiniteRelationWitnesses (Fin g) N → L) (η : ℝ), weighted_order_bound e C → g ≠ 0 → 2 * matrix_dimension_bound_1 g ≤ N →
  4 ∣ N → Adj_101 Ω → finrank ℚ L ≤ d → (∀ j, is_etale_polynomial_presentation i (y j) (exi_109 N Ω (j • a))) → number_field_sequence_condition y η →
  ComputableCoordinatePredicates N (translated_frame_prime_degree_bound e C g N d) Ω (fun j : ℕ => j • a) → 1 + logHeight (y 0) ≤ computation_limit e C g N d * η ∧
    ∀ j : ℕ, logHeight (y j) ≤ η * j ^ 2 + logHeight (y 0) + 4 ^ g * d

def number_ring_condition_2 : Prop := torus_action_principle fun {g k _} X => ∀ r N n a, N ≠ 0 → Even N → r ≠ 0 →
  ((n + 2) * N ^ 2).factorial ∣ r → X.vector_rank_condition r a → ComputableCoordinatePredicates N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) ∧ ∀ σ, X.preserves_edge_data a →
    (∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ, σ.1 ∘ (theta_series_summand N X.Ω · (j • a)) = κ • (theta_series_summand N X.Ω · (j • a))) →
      X.weighted_witt_matrix_condition σ (theta_series_summand N X.Ω)

def padic_embedding_condition_1 {L ι : Type} [Field L] {p : ℕ} [Fact p.Prime] (f : L →+* PadicAlgCl p) (y : ι → L) : Prop :=
  ∀ b b', y b ≠ 0 → y b' ≠ 0 → ‖f (y b)‖ = ‖f (y b')‖

def sub_mem_of_theta_proportionality : Prop := ∀ (g p : ℕ) [Fact p.Prime] (Ω : Matrix (Fin g) (Fin g) ℂ) (e : Alg_100 →+* ℂ)
  (ι : Alg_100 →+* PadicAlgCl p) (y : FiniteRelationWitnesses (Fin g) 8 → Alg_100) (σ : RingAut ℂ) (γ : RingAut Alg_100) (a a' : auxiliary_index_type (Fin g)) (n : ℕ) (κ : ℂ),
  Adj_101 Ω → p ≠ 2 → is_etale_polynomial_presentation e y (theta_coefficient 8 Ω) → padic_embedding_condition_1 ι y → (∀ z, σ (e z) = e (γ z)) → padic_automorphism_condition ι 1 γ → ¬ p ∣ n →
  n • (a - a') ∈ NondegenerateAdjointRepresentation _ → σ ∘ (theta_series_summand 4 Ω · (chain_of_injective_reindexing a)) = κ • (theta_series_summand 4 Ω · (chain_of_injective_reindexing a')) → a - a' ∈ NondegenerateAdjointRepresentation _

def uniform_prime_ideal_bound : Prop := ∀ (L : Type) [Field L] [NumberField L],
  (∀ (ι : Type) [Fintype ι] (y : ι → L), ∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ 2 * Fintype.card ι * logHeight y ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : L →+* PadicAlgCl p), p ∉ S → padic_embedding_condition_1 f y) ∧
  (∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ Real.log |(discr L : ℝ)| ∧ ∀ (p : ℕ) [Fact p.Prime] (f : L →+* Alg_100)
    (ι : Alg_100 →+* PadicAlgCl p) (γ : RingAut Alg_100), p ∉ S → padic_automorphism_condition ι 1 γ → ∀ z, γ (f z) = f z) ∧
  ∀ S : Finset ℕ, ∃ T : Finset (HeightOneSpectrum (𝓞 L)), ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤
    finrank ℚ L * ∑ p ∈ S, Real.log p ∧ ∀ w ∉ T, ∀ p ∈ S, p.Prime → (p : 𝓞 L) ∉ w.asIdeal

def field_bound_of_weighted_order : Prop := ∀ e C, weighted_order_bound e C → torus_action_principle fun {g k Γ} X => ∀ d t a (η : ℝ), g ≠ 0 → g + k ≤ t →
  Γ.index ≠ 0 → Γ.index ≤ d → X.preserves_edge_data a → X.period_value_model_condition a η → X.vector_rank_condition (degree_threshold_2 e C d t) a →
    X.ArithmeticComplexityBounds (height_degree_bound e C d t) (height_degree_bound e C d t * η)

def coordinate_weight_condition : Prop := ∀ e C, weighted_order_bound e C → ∀ G Γ (X : ComplexTorusAction G 1 Γ) d a (η : ℝ), Γ.index ≠ 0 → Γ.index ≤ d →
  X.preserves_edge_data a → X.period_value_model_condition a η → X.directional_order_condition a (weight_factor e C G d) η

def rational_subspace_condition {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Submodule ℚ (auxiliary_index_type (Fin g))) : Prop :=
  ∀ v ∈ Submodule.span ℝ (chain_of_injective_reindexing '' U), ∀ w, eve_101 Ω w = Complex.I • eve_101 Ω v → w ∈ Submodule.span ℝ (chain_of_injective_reindexing '' U)

def explicit_inequalities_dedekind_condition : Prop := torus_action_principle fun {g _ _} X => ∀ (U : Submodule ℚ (auxiliary_index_type (Fin g))) (ν : ℕ), U ≠ ⊤ → ν ≠ 0 →
  rational_subspace_condition X.Ω U → ∃ r ≠ 0, Even r ∧ ∃ F ≠ 0, period_function_condition_1 X.Ω X.lattice (r ^ 2) F ∧
    ∀ x, ∀ v ∈ Submodule.span ℝ (chain_of_injective_reindexing '' U), ν • x - v ∈ X.period_subgroup_locus → F x = 0

def torus_action_condition {g k Γ} (X : ComplexTorusAction g k Γ) (S : Set (V (Fin g))) : Prop :=
  ∀ r ≠ 0, Even r → ∀ F, period_function_condition_1 X.Ω X.lattice (r ^ 2) F → (∀ x ∈ S, F x = 0) → F = 0

def IntegralZeroSetBounds : Prop := torus_action_principle fun {g _ Γ} X => ∀ a (ν : ℕ), g ≠ 0 → ν ≠ 0 →
  torus_action_condition X (.range fun ρ : Hom X X => ρ.real a) → ν • a ∉ X.period_subgroup_locus ∧ ∀ g' k' (Y : ComplexTorusAction g' k' Γ)
    (φ : Hom Y X) b, ν • a - φ.real b ∈ X.period_subgroup_locus → ∀ S, Y.prime_action_outside_finset S → X.prime_action_outside_finset S

def dedekind_ideal_inequality_condition : Prop := torus_action_principle fun {g _ Γ} X => ∀ G (W : ComplexTorusAction G 1 Γ) (ψ : Hom X W) (χ : Hom W X) g' k'
  (Y : ComplexTorusAction g' k' Γ) (φ : Hom Y W) a b (ν : ℕ), ψ.PolarizedTorusEmbedding → (∀ x, χ.real (ψ.real x) = x) → φ.PolarizedTorusEmbedding →
  ν ≠ 0 → torus_action_condition X (.range fun j : ℤ => j • a) → ν • ψ.real a - φ.real b ∈ W.period_subgroup_locus →
    ∃ (N : Matrix (Fin g') (Fin g) ℂ) (Q : Matrix (Fin g) (Fin g') ℂ), Q * N = k' • 1 ∧
      (∀ x ∈ X.period_subgroup_locus, ∃ l, N *ᵥ eve_101 X.Ω x = eve_101 Y.Ω (exists_kernel_vector_or_bounded_multiplier l)) ∧
        ∀ l, ∃ x ∈ X.period_subgroup_locus, Q *ᵥ eve_101 Y.Ω (exists_kernel_vector_or_bounded_multiplier l) = eve_101 X.Ω x

abbrev universal_coordinate_lift_property (p : ∀ {K : Equ_100} [NumberField K] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {m : ℕ}, AffineRatioCover A.X (Fin m) →
    ((Fin (dim A) → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))) → Prop) : Prop :=
  ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (e : Alg_100 →+* ℂ) m (c : AffineRatioCover A.X (Fin m)) U (t : Fin (dim A) → _) u,
    AbelianUniformizationCondition (U := U) t u → p (e := e) c u

def dedekind_prime_ideal_condition_2 : Prop := universal_coordinate_lift_property fun c u => ∃ k, Nonempty (PeriodCoverData c u k)

def dedekind_arithmetic_condition_71 : Prop := universal_coordinate_lift_property fun c u => ∀ k (Z : PeriodCoverData c u k), ∃ X, Z.RelativeSlopeMeasure X

def number_field_ideal_factorization_condition : Prop := universal_coordinate_lift_property fun c u => ∀ k (Z : PeriodCoverData c u k) X, Z.RelativeSlopeMeasure X →
  X.EvenThetaFamily 2 Z.embedding_comparison_of_local_bounds ∧ (∀ a, ∃ i, Z.embedding_comparison_of_local_bounds i a ≠ 0) ∧ ∀ σ a a', X.paired_label_condition σ a a' ↔ Z.TranslatedFrame σ.1 a a'

def valuation_lift_with_prescribed_residue : Prop := universal_coordinate_lift_property fun {K _ A e m} c u => ∀ k (Z : PeriodCoverData c u k) X (P : WittCoordinateLift A (RingHom.id K)),
  Z.RelativeSlopeMeasure X → ∃ a, X.preserves_edge_data a ∧ ∀ j : ℤ, Z.witt_point_condition (j • P) (j • a) ∧ (j • a ∈ X.period_subgroup_locus ↔ j • P = 0) ∧
    ∀ y y' : Fin m → K, c.represents_in_ratio_cover (j • P).derivation_compatibility_of_realizations y → c.represents_in_ratio_cover (-(j • P)).derivation_compatibility_of_realizations y' → ∃ w,
      is_etale_polynomial_presentation (e.comp (algebraMap K Alg_100)) w (Z.embedding_comparison_of_local_bounds · (j • a)) ∧ logHeight w = 2 * (logHeight y + logHeight y')

def is_fractional_ideal : Prop := universal_coordinate_lift_property fun {K _ A _ _} c u => ∀ k (Z : PeriodCoverData c u k) X (α : Type)
  (P : α → WittCoordinateLift A (RingHom.id K)) (a : α → _), Z.RelativeSlopeMeasure X → (∀ j, Z.witt_point_condition (P j) (a j)) →
    (∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).derivation_compatibility_of_realizations ⁻¹ᵁ O) → torus_action_condition X (.range a)

def endomorphism_embedding_condition : Prop := universal_coordinate_lift_property fun {_ _ A _ _} c u => ∀ k (Z : PeriodCoverData c u k) X
  (f : Grp.mk A.X ⟶ Grp.mk A.X), Z.RelativeSlopeMeasure X →
    ∃ ρ : Hom X X, ∀ a, (Z.cover (ρ.real a)).hom = (Z.cover a).hom ≫ f.hom.hom

def iterated_derivative_bound_away_from_primes : Prop := universal_coordinate_lift_property fun {K _ A _ _} c u => ∀ k (Z : PeriodCoverData c u k) X S (w : Pad_200 K), Z.RelativeSlopeMeasure X →
  X.prime_action_outside_finset S → (∀ p ∈ S, p.Prime → (p : 𝓞 K) ∉ w.asIdeal) → iterated_derivative_bound A w

def siegel_height_transfer : Prop := ∀ g (Ω : AbelianSetting_1.Siegel_1 g) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) y,
  is_etale_polynomial_presentation i y (theta_coefficient 8 Ω.1) → AbelianSetting_1.theta_coordinate_height_bound Ω (128 * finrank ℚ L) (128 * logHeight y)

def dedekind_number_ring_condition : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : ℕ → FiniteRelationWitnesses (Fin g) N → L), Adj_101 Ω → N ≠ 0 → 4 ∣ N → (∀ j, is_etale_polynomial_presentation i (y j) (exi_109 N Ω (j • a))) →
    ∃ η : ℝ, Filter.Tendsto (fun j : ℕ => logHeight (y j) / j ^ 2) Filter.atTop (nhds η)

open AbelianSetting_1 in
def ExplicitInequalities_1 : Prop := ∀ e C, weighted_order_bound e C → lang_silverman_height_bound (scaled_translated_frame_bound e C) ∧ binary_growth_condition (scaled_translated_frame_bound e C) ∧
  uniform_lang_silverman_bound (scaled_translated_frame_bound e C) ∧
    ∀ c, AbelianSetting_1.polynomial_jet_compatibility c → uniform_double_index_bound fun g d => scaled_translated_frame_bound e C g d * (c (g, d, 1) + 1)

def CommonModulusApproximation_1 : Prop := ∀ e C : ℕ → ℕ → ℕ, (Computable₂ e → Computable₂ C → Computable₂ (scaled_translated_frame_bound e C)) ∧
  ∀ G, Closed_1.Num_100 G → (∀ t n, e t n ≤ G (t + n)) → (∀ t n, C t n ≤ G (t + n)) →
    ∀ g d, scaled_translated_frame_bound e C g d ≤ Closed_1.jump_1^[3] G (g + d)

open AbelianSetting_1 in
def height_and_growth_bounds_mono : Prop := ∀ c c' : ℕ → ℕ → ℕ, (∀ g d, c g d ≤ c' g d) → (lang_silverman_height_bound c → lang_silverman_height_bound c') ∧
  (binary_growth_condition c → binary_growth_condition c') ∧ (uniform_lang_silverman_bound c → uniform_lang_silverman_bound c') ∧
    (uniform_double_index_bound c → uniform_double_index_bound c')

def integer_ring_condition : Prop := AbelianSetting_1.height_representation_and_dense_point_condition ∧ ExplicitInequalities_1 ∧ CommonModulusApproximation_1 ∧ height_and_growth_bounds_mono

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

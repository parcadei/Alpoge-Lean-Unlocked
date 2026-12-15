import P.InvariantSiegelFamily_M45369

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)

structure SmallExceptionLaws {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) : Prop where
  mono : ∀ {m m' q q'}, S.hol_101 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.hol_101 m' q'
  and : ∀ {m m' q q'}, S.hol_101 m q → S.hol_101 m' q' → S.hol_101 (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.IntegralFieldRealization → Prop), (∀ i ∈ s, S.hol_101 m (r i)) →
    S.hol_101 (s.card * m) fun P => ∀ i ∈ s, r i P
  exists_of_small_exception : ∀ {m q}, S.hol_101 m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.hol_101 0 q
  small_outside_exception : ∀ {f g} {X ε : ℝ}, A.rooted_direction_relation f g → prime_weight_threshold_condition g X → 0 < ε →
      S.hol_101 (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, prime_weight_threshold_condition g X → 0 < ε → S.hol_101 (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.Pol_101) (X : ℝ), u ≠ 0 → log_residue_norm u ≤ X → S.hol_101 (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.hol_101 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.Pol_101) (X : ℝ), M ≠ 0 → log_residue_norm M ≤ X → S.hol_101 (2 * X) fun P =>
    ∀ (u : A.Pol_101) (G : ℕ), u ∣ M → log_residue_norm (u ^ G) = G * log_residue_norm u ∧ G * (log_residue_norm u - S.residue_polynomial_1) ≤
        prime_integral_weight P.1 (u ^ G)
def subobject_interval_small_exception_laws : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n), SmallExceptionLaws S
def log_residue_norm_and_arithmetic_bounds : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ log_residue_norm x ∧
    log_residue_norm x ≤ lie_hom_of_commutator x ∧
  lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y ∧ lie_hom_of_commutator (x + y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y + 1 ∧ lie_hom_of_commutator (-x) = lie_hom_of_commutator x ∧
           (y ≠ 0 → x ∣ y → log_residue_norm x ≤ log_residue_norm y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → lie_hom_of_commutator (N : 𝓞 F) ≤ X) ∧ 0 ≤ number_field_prime_constant F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, lie_hom_of_commutator (f i) ≤ X) →
    lie_hom_of_commutator (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ lie_hom_of_commutator (∏ i, f i) ≤ Fintype.card ι * X
def HeightTransfer_1 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (y y' : A.M.F), S.wit_100 y → S.wit_100 y' →
  A.D (y ⊞₂ y') ≤ A.D y + A.D y' + S.scaled_observable_preserves_invariant_tensors ∧ 0 ≤ S.prime_density_constant ∧ S.hol_101 S.prime_density_constant fun P =>
      A.B.homogeneous_gradient_estimate P.1 y y' ≤ S.η ∧
    dist (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') ≤ S.trdeg_of_independent_coordinate_polynomials ∧
    dist y y' ≤ dist (A.map_105 P y) (A.map_105 P y') + S.trdeg_of_independent_coordinate_polynomials ∧ matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P y') ≤
        matrix_family_bilinear_form y y' + S.trdeg_of_independent_coordinate_polynomials ^ 2 / 2
def prime_local_model_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  g_of_lefschetz_and_symmetric_operators S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ g_of_lefschetz_and_symmetric_operators S a 0 ≤
      √(n * S.κ) * ∑ x, (a x : ℝ) ∧ g_of_lefschetz_and_symmetric_operators S a a = 0
structure ResidueMetricCompatibility {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (P : A.IntegralFieldRealization) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.Pol_101) (E : prime_power_residue_family_condition A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.field_range_le_of_ratios_generate w a P E) (S.field_range_le_of_ratios_generate w b P E) = g_of_lefschetz_and_symmetric_operators S a b ∧ isi_100 (S.field_range_le_of_ratios_generate w a P E) = g_of_lefschetz_and_symmetric_operators S a 0 ∧
      (S.field_range_le_of_ratios_generate w a P E).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
    matrix_family_bilinear_form (S.field_range_le_of_ratios_generate w a P E) (S.field_range_le_of_ratios_generate w b P E) = map_111 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : configuration_permutation_subgroup), (∀ α, prime_power_lift_condition_reindex h (E α) = E α) → h • S.field_range_le_of_ratios_generate w a P E = S.field_range_le_of_ratios_generate w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f →
      (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → projective_direction_relation P (w ∘ f) ∧ S.field_range_le_of_ratios_generate w a P E = S.field_range_le_of_ratios_generate (w ∘ f) b P E
  finite_polynomial_system_estimate : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.Pol_101), FilteredValuationUnit top bot →
      projective_direction_relation P (weighted_incidence_operator top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, norm_kronecker_eq_mul (fun j => a (top β, j)) l ≤
        norm_kronecker_eq_mul (fun j => a (bot β, j)) l) →
      S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot c w) a P E = S.field_range_le_of_ratios_generate w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.field_range_le_of_ratios_generate w a P E).prime_weight_bound_of_uniform_estimate x) (S.field_range_le_of_ratios_generate w a P E) ≤ 2 * g_of_lefschetz_and_symmetric_operators S a 0 ^ 2 / x
def number_field_prime_condition_7 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (P : A.IntegralFieldRealization) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.Pol_101) (E : prime_power_residue_family_condition A n P 𝒜), P ∈ S.W → projective_direction_relation P w → siegel_uniformization_1 (fun ω α => E α ω) →
      ResidueMetricCompatibility S P w E
structure WeightedIntervalRealization {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (P : A.IntegralFieldRealization) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) :
        Prop where
  mab_100 : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.weighted_realization_estimate P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.weighted_realization_estimate P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.weighted_realization_estimate P Z w b y' e' p →
      dist (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') ≤ t →
    S.weighted_realization_estimate P Z w (a + b) (y ⊞₂ y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → augmented_index_sum) (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
      (w' : σ → 𝒜' → A.Pol_101) (g : configuration_permutation_subgroup)
    (p' : ℝ), (∀ α, Loc (Z α)) → uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply φ Z') p' → weight_map_compatible φ w w' →
        S.weighted_realization_estimate P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → augmented_index_sum) (φ : (𝒜 → ℤ) → 𝒜' → ℤ)
      (w' : σ → 𝒜' → A.Pol_101) (g : configuration_permutation_subgroup)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : prime_power_residue_family_condition A n P 𝒜, modular_observable_condition ((P.1 : ℕ) ^ n) Z E p) →
        uniform_polynomial_criterion (permute_configuration g (cont_diff_at_complex_linear_apply φ Z)) Z' p' →
    weight_map_compatible φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.weighted_realization_estimate P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.exists_uniform_approximation_exponent (p + p' + p'')) p''
def prime_arithmetic_condition_3 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (P : A.IntegralFieldRealization) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      S.weighted_realization_estimate P Z w a y e p →
  WeightedIntervalRealization S P Z w a y e p
def number_field_prime_condition_13 : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → augmented_index_sum) (z : 𝒜 → ℝ) (x : ℝ),
    CharZeroCoordinateData Z z 0 →
  (∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n), (∀ α, x ≤ z α) →
      S.Inv_100 Z (2 * Fintype.card 𝒜 * Real.exp (n * S.residue_polynomial_1 - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) →
      (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
def number_field_prime_condition_2 : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → augmented_index_sum) (z z₁ : 𝒜 → ℝ)
    (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → CharZeroCoordinateData Z (Sum.elim z₁ fun α => z α - Real.log u) 0 →
      (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  CharZeroCoordinateData (cont_diff_at_complex_linear_apply (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
def prime_place_bound : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
      S.Inv_100 Z p → S.wit_100 y → S.wit_100 y' →
  S.PeriodicSubmodule Z w a y e p m → S.PeriodicSubmodule Z w b y' e' p m' → m + m' + S.prime_density_constant < S.card →
  |dist y y' - g_of_lefschetz_and_symmetric_operators S a b| ≤ e + e' + S.trdeg_of_independent_coordinate_polynomials ∧ |matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation - map_111 S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ)| ≤
    e * g_of_lefschetz_and_symmetric_operators S b 0 + e' * (g_of_lefschetz_and_symmetric_operators S a 0 + 2 * e) + S.trdeg_of_independent_coordinate_polynomials ^ 2 / 2 ∧ |isi_100 y.exists_maximal_ideal_of_valuation - g_of_lefschetz_and_symmetric_operators S a 0| ≤
        e ∧ |isi_100 y - g_of_lefschetz_and_symmetric_operators S a 0| ≤ e ∧ |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ e
def weighted_subobject_bound : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ)
  (p m : ℝ),
  (∀ i, A.ProbabilityAction R (D i) (y i)) → Fintype.card ι * R ≤ S.ThetaAdditionLaw → ∑ i, (D i + S.scaled_observable_preserves_invariant_tensors) ≤ S.auxiliary_matrix_minor →
  S.hol_101 m (fun P => projective_direction_relation P w ∧ ∀ i, S.weighted_realization_estimate P Z w (a i) (y i) (e i) p) →
  ∃ x, A.ProbabilityAction (Fintype.card ι * R) (∑ i, (D i + S.scaled_observable_preserves_invariant_tensors)) x ∧
    S.PeriodicSubmodule Z w (∑ i, a i) x (∑ i, (e i + S.trdeg_of_independent_coordinate_polynomials)) p (m + Fintype.card ι * S.prime_density_constant)
def prime_extension_condition_2 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {k R H : ℕ} {N : Fin k → ℤ}
    {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z)
  (s : A.Pol_101) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + prime_counting_scale S.c₀ k R H ≤
      X → lie_hom_of_commutator s + H + 1 ≤ T →
  S.hol_101 (4 * (k * R) * X / S.η + 2 * k * T) fun P =>
      Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : witt_vector_ring P.1))) ∧ dist (A.map_105 P (C.exi_113 s))
      (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (z v)) (witt_to_projective_point (P.2 s))) ≤
               √(4 * (k * R) * S.η)
def prime_ramification_condition_2 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ}
  {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.FixedPairDecomposition k R H N z) (s : A.Pol_101) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, weight_vector_condition (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (paired_integrals_eq_diagonal n S.κ (fun j => a (top β, j)) - paired_integrals_eq_diagonal n S.κ fun j => a (bot β, j)) ≤ μ →
      (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + prime_counting_scale S.c₀ k R H ≤ X → lie_hom_of_commutator s + H + 1 ≤ T →
  S.hol_101 m (fun P => projective_direction_relation P w ∧ ∀ v, S.weighted_realization_estimate P Z (weighted_incidence_operator top bot (fun _ => N v) w) a (z v) e p) →
  S.PeriodicSubmodule Z (weighted_incidence_operator top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.exi_113 s)
      (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))

structure PeriodicRepresentationPrinciple {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → augmented_index_sum) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.Pol_101) a y e p m,
      S.PeriodicSubmodule F w a y e p m → S.algebraic_coordinate_polynomial_condition F y e p m
  mono : ∀ y e p m e' p' m', S.algebraic_coordinate_polynomial_condition F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.algebraic_coordinate_polynomial_condition F y e' p' m'
  box : ∀ y y' e e' p m m', S.algebraic_coordinate_polynomial_condition F y e p m → S.algebraic_coordinate_polynomial_condition F y' e' p m' → S.wit_100 y → S.wit_100 y' →
    S.algebraic_coordinate_polynomial_condition F (y ⊞₂ y') (e + e' + S.trdeg_of_independent_coordinate_polynomials) p (m + m' + S.prime_density_constant)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : Mri_100.ThresholdIndexedPath φ), LipschitzWith 1 φ → S.algebraic_coordinate_polynomial_condition F y e p m →
      S.algebraic_coordinate_polynomial_condition F (Mri_100.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : configuration_permutation_subgroup) y e p p' m, (∀ α, Loc (F α)) →
      uniform_polynomial_criterion (permute_configuration g F) (cont_diff_at_complex_linear_apply φ F) p' → matrix_row_condition ψ →
    (∀ v, ψ (φ v) = v) → S.algebraic_coordinate_polynomial_condition F y e (p + p') m → S.algebraic_coordinate_polynomial_condition F (g⁻¹ • y) e p m
  sym : ∀ I (g : configuration_permutation_subgroup) y e p m m', S.algebraic_coordinate_polynomial_condition F y e p m → S.IndependentTriple I F g p m' →
      S.mem_valuation_relation_of_basis_power I (g • y) (2 * (isi_100 y.exists_maximal_ideal_of_valuation + e)) e (m + m')
def number_field_prime_condition_12 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → augmented_index_sum), PeriodicRepresentationPrinciple S F
def prime_midpoint_lower_bound : Prop := ∀ {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ : Type} (E : characteristic_locus → Γ)
    (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h E = E → h • x = x) → (∀ g : configuration_permutation_subgroup, Indep (prime_power_lift_condition_reindex g E) E → dist x (g • x) ≤ δ) →
  (∀ h : configuration_permutation_subgroup, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : configuration_permutation_subgroup, Indep (prime_power_lift_condition_reindex g E) E →
    Indep (prime_power_lift_condition_reindex g' (PrimeLocalAnalysis.exi_114 (prime_power_lift_condition_reindex g E) E)) (PrimeLocalAnalysis.exi_114 (prime_power_lift_condition_reindex g E) E) →
        dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def orbit_sum_and_distance_bounds : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (I : Finset prime_measure_index) (y : A.M.F)
    (δ e m : ℝ), S.wit_100 y → S.mem_valuation_relation_of_basis_power I y δ e m →
  (∃ g : configuration_permutation_subgroup, E.IntegralZeroSetBounds.permutation_support_condition I g ∧ S.mem_valuation_relation_of_basis_power I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.trdeg_of_independent_coordinate_polynomials) (m + S.prime_density_constant)) ∧
  (m + S.prime_density_constant < S.card → ∀ h : configuration_permutation_subgroup, dist y (h • y) ≤ 2 * δ + 2 * e + S.trdeg_of_independent_coordinate_polynomials)
def place_above_prime_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (I : Finset prime_measure_index) (Φ : A.M.F → ℝ)
    {j₀ : ℕ} (h : Fin j₀ → configuration_permutation_subgroup) (a₀ a₁ a' μ : ℝ),
  S.ApproximateInvariantBounds I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ →
      ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.ProbabilityAction ρ D y →
  2 ^ j * ρ ≤ S.ThetaAdditionLaw → 2 ^ j * (D + S.scaled_observable_preserves_invariant_tensors) ≤ S.auxiliary_matrix_minor → S.mem_valuation_relation_of_basis_power I y δ e m → 0 ≤ δ → 0 ≤ e →
      m + (j + 1) * S.prime_density_constant < S.card →
  Φ y ≤ (a₀ + j * a') * isi_100 y.exists_maximal_ideal_of_valuation + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.trdeg_of_independent_coordinate_polynomials)) + μ
def place_midpoint_bound : Prop := ∀ {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) (x x' T : Mri_100 𝔏) (c : ℝ),
  v.b x' (v.exists_fixed_tripotent_of_idempotent x) - matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation ≤ c → v.b x (v.exists_fixed_tripotent_of_idempotent x') - matrix_family_bilinear_form x'.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation ≤ c →
  (v.b T (v.exists_fixed_tripotent_of_idempotent x) + v.b T (v.exists_fixed_tripotent_of_idempotent x')) / 2 - isi_100 T.exists_maximal_ideal_of_valuation * √(2 * c + isi_100 x.exists_maximal_ideal_of_valuation * √c) ≤
      v.b T (v.exists_fixed_tripotent_of_idempotent ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

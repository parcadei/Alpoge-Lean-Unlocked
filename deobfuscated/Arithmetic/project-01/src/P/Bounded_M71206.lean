import P.TrivialPolynomialReduction_M69148

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces_1 MeasureTheory Matrix
open Filter hiding map

namespace ProjectiveVarieties_1

section Defs
variable {k A J' : Type} [Field k] [CommRing A] {σ : ValuativeRankOneBounds} {p : ℕ}

def sum_bilinear_columns_mul_transpose {ι : Type} [Fintype ι] [DecidableEq ι] (π : (ι → Fin p) → A) (v : ι → Fin p → A) : A :=
  ∑ I, π I * ∏ i, v i (I i)

variable [Algebra k ℂ] [Algebra k A]

def differentiable_on_fderiv_apply {N : ℕ} (δ : Fin p → Derivation k A A) (G : J' → is_polynomial_map N A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ) : J' → GeneratedDegreeBound N :=
  ∑ a, v a • eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) fun j => derive_coefficients (δ a) (G j)

def coordinate_condition_iterate (ϑ : indexed_valuation_space σ J') (δ : Fin p → Derivation k A A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A) (φ : A →ₐ[k] ℂ) {j : ℕ}
    (v : Fin j → Fin p → ℂ) : analytic_parameter_space_3 := ϑ (eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ)) j fun i => differentiable_on_fderiv_apply δ G' φ (v i)

variable {K L : Type} [Field K] [Field L]

def log_derivation_matrix_integrality (k : Type) [Field k] [Algebra k L] [Algebra K L] (O : ValuationSubring L) (Z : Set K) (τ : Fin p → K) {m : ℕ}
    (π : (Fin m → Fin p) → L) : Prop := ∃ (q : ℕ) (z : Fin q → K) (c : Fin p → Fin q → L)
  (M M' : Matrix (Fin p) (Fin p) L), (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧ (∀ b i, c b i ∈ O) ∧
  (∀ (D : Derivation k L L) (b : Fin p),
    ∑ a, M b a * D (algebraMap K L (τ a)) = ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) ∧
  M' * Mᵀ = 1 ∧ ∀ i (I : Fin m → Fin p), algebraMap K L (tendsto_of_flat_valuation_transfer τ i) * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O

def valuation_subring_expansion_condition (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (Z : Set K) (τ : Fin p → K) {m : ℕ}
    (π : (Fin m → Fin p) → K) : Prop := ∃ (q : ℕ) (z : Fin q → K) (t : Fin p → Fin q → K), (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧
  (∀ (D : Derivation k K K) (a : Fin p), D (τ a) = ∑ i, t a i * (D (z i) / z i)) ∧
    ∀ i (I : Fin m → Fin q), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun s a => t a (I s)) ∈ O

end Defs

def forall_compatible_differential_affine_models (Q : ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p m : ℕ) (A : Subalgebra k E)
    (_ : Fin p → A) (_ : Fin p → Derivation k E E) (_ : Fin p → Derivation k A A) (_ : Fin m → A), Prop) : Prop :=
  ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p m : ℕ) (A : Subalgebra k E) (τ : Fin p → A)
    (δ₀ : Fin p → Derivation k E E) (δ : Fin p → Derivation k A A) (y : Fin m → A), TrivialPolynomialReduction (fun i => (τ i : E)) δ₀ →
    DifferentialAffineModel (fun i => (τ i : E)) δ₀ (fun i => (y i : E)) A → (∀ i (x : A), (δ i x : E) = δ₀ i x) → Q k E p m A τ δ₀ δ y

def chart_number_field_extension_condition : Prop := forall_compatible_differential_affine_models fun k _ _ _ _ _ _ _ A τ _ _ y => ∃ (B : ℝ) (c : ℕ), 1 ≤ B ∧ ∀ (φ : A →ₐ[k] ℂ) (R : ℝ),
  1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → ∃ Φ, evaluation_chart_condition τ (Metric.ball (fun i => φ (τ i)) (B * R ^ c)⁻¹) Φ ∧
    Φ (fun i => φ (τ i)) = φ ∧ ∀ w ∈ Metric.ball (fun i => φ (τ i)) (B * R ^ c)⁻¹, ∀ i, ‖Φ w (y i) - φ (y i)‖ ≤ 1 / 2

def extend_family_off_zero_locus : Prop := forall_compatible_differential_affine_models fun k E _ _ _ _ p _ A τ _ δ _ => ∀ (U : Set (Fin p → ℂ)) (Φ : _ → A →ₐ[k] ℂ),
  evaluation_chart_condition τ U Φ → (∀ w ∈ U, ∀ x v, fderiv ℂ (fun w' => Φ w' x) w v = ∑ a, v a * Φ w (δ a x)) ∧
    ∀ (Δ : MvPolynomial (Fin p) k) (A' : Subalgebra k E) (h : A ≤ A'), Δ ≠ 0 →
      A' = Algebra.adjoin k (insert (aeval (fun i => (τ i : E)) Δ)⁻¹ (A : Set E)) →
      (∀ φ φ' : A' →ₐ[k] ℂ, aeval (fun i => φ (Subalgebra.inclusion h (τ i))) Δ ≠ 0 ∧
        (φ.comp (Subalgebra.inclusion h) = φ'.comp (Subalgebra.inclusion h) → φ = φ')) ∧
      ∃ Φ' : _ → A' →ₐ[k] ℂ, evaluation_chart_condition (fun i => Subalgebra.inclusion h (τ i)) {w ∈ U | aeval w Δ ≠ 0} Φ' ∧
        ∀ w ∈ U, aeval w Δ ≠ 0 → (Φ' w).comp (Subalgebra.inclusion h) = Φ w

def evaluation_chart_frequent_nonvanishing : Prop := forall_compatible_differential_affine_models fun k _ _ _ _ _ _ _ A τ _ _ _ => ∀ g : A, g ≠ 0 → (∃ φ : A →ₐ[k] ℂ, φ g ≠ 0) ∧
  ∀ (U) (Φ : _ → A →ₐ[k] ℂ), evaluation_chart_condition τ U Φ → ∀ w ∈ U, ∃ᶠ w' in 𝓝 w, Φ w' g ≠ 0

def separated_basis_arithmetic_scheme_condition : Prop := ∀ (p : ℕ) (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Fintype J]
  [Fintype J'] (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ), IsOpen U →
  (∀ x, AnalyticOnNhd ℂ (fun w => Φ w x) U) →
  (∀ (N n d a b : ℕ) (G : J → is_polynomial_map N A), polynomial_family_bounds n d a b G → polynomial_family_bounds n d 0 0 G ∧
    SmoothHomogeneousFamily n d a b U (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G) ∧ ∀ (q : ℕ) (δ : Fin q → Derivation k A A) (c : Fin q → ℂ) w v,
      (∀ x, fderiv ℂ (fun w' => Φ w' x) w v = ∑ i, c i * Φ w (δ i x)) →
        has_deriv_at_matrix_subst d (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G) w v = differentiable_on_fderiv_apply δ G (Φ w) c) ∧
  ∀ (σ : ValuativeRankOneBounds) (G : J → is_polynomial_map σ.N A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A), polynomial_family_bounds σ.n σ.d 0 0 G →
    polynomial_family_bounds (σ.r * σ.n) σ.d' 0 0 G' → HomogeneousCoordinateCompatibility G G' P → Isc_100 U (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G)
      (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G') fun w => P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ)

structure WeightedCoordinateComparison (k : Type) {A J J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {σ : ValuativeRankOneBounds} (u u' : ℕ)
    (θ : reindexed_weighted_element σ.N' J') (ϑ : indexed_valuation_space σ J') (ν : (J' → GeneratedDegreeBound σ.N') → CompatibleCoordinateModel σ ℂ → ℝ) (G : J → is_polynomial_map σ.N A) (G' : J' → is_polynomial_map σ.N' A)
    (P : CompatibleCoordinateModel σ A) : Prop where
  iter : WeightedVanishingCondition J u u' θ ϑ ν
  base : polynomial_family_bounds σ.n σ.d 0 0 G
  top : polynomial_family_bounds (σ.r * σ.n) σ.d' 0 0 G'
  patch : HomogeneousCoordinateCompatibility G G' P
  ne : compatible_polynomial_coordinates k G' P

def valuation_integrality_condition_7 : Prop := ∀ (s N n d u u' : ℕ) (e : IntegralPolynomialTests s N (N - (n + 1)) d), ∃ u₁ : ℕ,
  forall_compatible_differential_affine_models fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (N' d' r q e' : ℕ) (l S) (J' : Type) [Fintype J'] θ ϑ ν (F : matrix_coordinate_polynomial s N A) G'
    (P : CompatibleCoordinateModel ⟨N, n, d, N', d', r, q, e', l, S⟩ A) (g : GL (Fin N) A), WeightedCoordinateComparison (J' := J') k u u' θ ϑ ν (exists_ratio_generators d F) G' P →
    matrix_polynomial_degree_bound d F → polynomial_family_bounds n d 0 0 (exists_ratio_generators d (matrix_action_on_polynomial g.val F)) → ∃ B : ℝ, ∀ (φ : A →ₐ[k] ℂ) (t : Fin e.t) (j : ℕ)
      (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 < ρ → (∀ α, ‖φ ((matrix_action_on_polynomial g.val F).coeff α)‖ ≤ R ∧
        ∀ i, ‖∑ a, v i a * φ (δ a ((matrix_action_on_polynomial g.val F).coeff α))‖ ≤ ρ) →
      ‖coordinate_condition_iterate ϑ δ G' P φ v‖ * ‖φ (coefficient_eval_hom (matrix_action_on_polynomial g.val F) (e.φ t))‖ ^ (u' * j) ≤ (B * R ^ u₁ * ρ) ^ j * ‖coordinate_condition_iterate ϑ δ G' P φ ![]‖

def valuation_field_condition_6 : Prop := ∀ (N n d p : ℕ) (J : Type) [Fintype J] (c : ℝ) (θ : reindexed_weighted_element N J) (k E : Type) [Field k]
  [Algebra k ℂ] [Field E] [Algebra k E] (G₀ : J → is_polynomial_map N E), IntertwinerKernelBounds n d 0 0 c θ → polynomial_family_bounds n d 0 0 G₀ →
  ∃ T : Set E, T.Finite ∧ ∀ (A' A : Subalgebra k E) (e : E) (D : Fin p → Derivation k E E)
    (δ : Fin p → Derivation k A A) (M : Matrix (Fin p) (Fin p) A) (G : J → is_polynomial_map N A), is_derivation_stable_fg_denominator_model T A' e D → A' ≤ A →
    e⁻¹ ∈ A → eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) G = G₀ → (∀ b (x : A), D b x = ∑ a, (M b a : E) * δ a x) →
      ∃ (q : ℕ) (y : Fin q → A) (B : ℝ), (∀ i, (y i : E) ∈ A') ∧ ∀ (φ : A →ₐ[k] ℂ) b,
        ‖θ (eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) G) (differentiable_on_fderiv_apply δ G φ fun a => φ (M b a))‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2

def intermediate_valuation_condition_5 : Prop := ∀ p : ℕ, ∃ C : ℝ, ∀ (v : (Fin p → ℂ) → ℝ) (w₀ : Fin p → ℂ) (r K B : ℝ) (Δ : MvPolynomial (Fin p) ℂ),
  0 < r → K * r ^ 2 ≤ 1 → eval w₀ Δ ≠ 0 → (∀ w ∈ Metric.ball w₀ r, eval w Δ ≠ 0 → ContinuousAt v w ∧ 0 < v w ∧ v w ≤ B ∧
    ∀ z, local_growth_condition (fun t => v (w + t • z)) 0 (-(K * ‖z‖ ^ 2))) →
    ENNReal.ofReal (v w₀ * r ^ (2 * p)) ≤
      ENNReal.ofReal C * ∫⁻ w in {w ∈ Metric.ball w₀ r | eval w Δ ≠ 0}, ENNReal.ofReal (v w)

def presentation_parameter_condition : Prop := ∀ (p : ℕ) (w₀ : Fin p → ℂ) (r : ℝ) (Δ : MvPolynomial (Fin p) ℂ),
  IsPreconnected {w ∈ Metric.ball w₀ r | eval w Δ ≠ 0}

def Bounded_1 : Prop := forall_compatible_differential_affine_models fun k E _ _ _ _ p _ A₀ τ _ _ y => ∀ c : ℕ, ∃ κ : ℕ, ∀ (Δ : MvPolynomial (Fin p) k)
  (A : Subalgebra k E) (h : A₀ ≤ A) (δ : Fin p → Derivation k A A) (σ : ValuativeRankOneBounds) (J J' : Type) [Fintype J] [Fintype J']
  u u' θ ϑ ν (G : J → is_polynomial_map σ.N A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A) (B₀ : ℝ), Δ ≠ 0 →
  A = Algebra.adjoin k (insert (aeval (fun i => (τ i : E)) Δ)⁻¹ (A₀ : Set E)) →
  (∀ (U) (Φ : _ → A →ₐ[k] ℂ), evaluation_chart_condition (fun i => Subalgebra.inclusion h (τ i)) U Φ → ∀ w ∈ U, ∀ x v,
    fderiv ℂ (fun w' => Φ w' x) w v = ∑ a, v a * Φ w (δ a x)) → WeightedCoordinateComparison k u u' θ ϑ ν G G' P →
  coordinate_model_compatibility k (fun i => Subalgebra.inclusion h (y i)) G G' P →
  coordinate_model_compatible k κ (fun i => Subalgebra.inclusion h (τ i)) (fun i => Subalgebra.inclusion h (y i)) G' P →
  (∀ (φ : A →ₐ[k] ℂ) (R : ℝ) v, 1 ≤ R → (∀ i, ‖φ (Subalgebra.inclusion h (y i))‖ ≤ R) →
    ‖coordinate_condition_iterate ϑ δ G' P φ ![v]‖ ≤ B₀ * R ^ c * ‖v‖ * ‖coordinate_condition_iterate ϑ δ G' P φ ![]‖) →
    ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ,
      ‖coordinate_condition_iterate ϑ δ G' P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (Subalgebra.inclusion h (τ i))‖ ^ 2) ≤ B

def subalgebra_derivation_family_condition (Q : ∀ (E : Type) [Field E] [Algebra ℂ E] (p m : ℕ) (A : Subalgebra ℂ E) (_ : Fin p → A)
    (_ : Fin p → Derivation ℂ E E) (_ : Fin p → Derivation ℂ A A) (_ : Fin m → A), Prop) : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℂ E] (p m : ℕ) (A : Subalgebra ℂ E) (τ : Fin p → A)
    (δ₀ : Fin p → Derivation ℂ E E) (δ : Fin p → Derivation ℂ A A) (y : Fin m → A), TrivialPolynomialReduction (fun i => (τ i : E)) δ₀ →
    DifferentialAffineModel (fun i => (τ i : E)) δ₀ (fun i => (y i : E)) A → (∀ i (x : A), (δ i x : E) = δ₀ i x) → Q E p m A τ δ₀ δ y

def valuation_extension_hypothesis_25 : Prop := subalgebra_derivation_family_condition fun E _ _ _ _ A τ _ _ y => ∀ (W : (A →ₐ[ℂ] ℂ) → ℝ) (π : (A →ₐ[ℂ] ℂ) → ℂ) (B : ℝ) (c : ℕ),
  (∃ φ, 0 < W φ) → (∀ φ R, 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → 0 ≤ W φ ∧ (1 + ‖π φ‖ ^ 2) * W φ ≤ B * R ^ c) →
  (∀ U Φ, evaluation_chart_condition τ U Φ → ∀ w ∈ U, ContinuousAt (fun w' => W (Φ w')) w ∧
    (W (Φ w) = 0 → ∃ C : ℝ, ∀ᶠ w' in 𝓝 w, W (Φ w') ≤ C * ‖w' - w‖) ∧ (0 < W (Φ w) →
      AnalyticAt ℂ (fun w' => π (Φ w')) w ∧ ∀ z, local_growth_condition (fun t => W (Φ (w + t • z))) 0 0)) →
    ∃ f g : A, g ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ π φ = φ f / φ g

def constant_of_chart_locally_constant : Prop := subalgebra_derivation_family_condition fun _ _ _ _ _ A τ _ _ _ => ∀ ν : (A →ₐ[ℂ] ℂ) → ℝ,
  (∀ U Φ, evaluation_chart_condition τ U Φ → ∀ w ∈ U, ∀ᶠ w' in 𝓝 w, ν (Φ w') = ν (Φ w)) → ∀ φ φ', ν φ = ν φ'

structure CoordinateDerivationData {A J' : Type} [CommRing A] [Algebra ℂ A] {σ : ValuativeRankOneBounds} {p j ρ : ℕ} (ϑ : indexed_valuation_space σ J')
    (δ : Fin p → Derivation ℂ A A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A) (W : (A →ₐ[ℂ] ℂ) → ℝ)
    (f : (Fin ρ × Fin j → Fin p) → A) (g : A) : Prop where
  pos : 0 < ρ ∧ g ≠ 0 ∧ ∃ I, f I = g
  last : ∀ φ (v : Fin (j + 1) → Fin p → ℂ), coordinate_condition_iterate ϑ δ G' P φ v = 0
  gram : ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ ∀ v : Fin ρ × Fin j → Fin p → ℂ,
    W φ * ‖sum_bilinear_columns_mul_transpose (fun I => φ (f I)) v‖ ^ 2 = vector_family_size fun a => coordinate_condition_iterate ϑ δ G' P φ fun i => v (a, i)

def discriminant_error_bound : Prop := subalgebra_derivation_family_condition fun _ _ _ p _ A _ _ δ y => ∀ (σ : ValuativeRankOneBounds) (J J' : Type) [Fintype J] [Fintype J'] u u' θ ϑ ν
  (G : J → is_polynomial_map σ.N A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A) (B : ℝ) (c : ℕ), WeightedCoordinateComparison ℂ u u' θ ϑ ν G G' P →
  (∀ (φ : A →ₐ[ℂ] ℂ) (R : ℝ) (j : ℕ) (I : Fin j → Fin p), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) →
    ‖coordinate_condition_iterate ϑ δ G' P φ fun i => Pi.single (I i) 1‖ ≤ (B * R ^ c) ^ (j + 1)) →
    ∃ (j ρ : ℕ) (W : _) (f : (Fin ρ × Fin j → Fin p) → A) (g : A), CoordinateDerivationData ϑ δ G' P W f g

def bounded_valuation_extension_condition : Prop := ∀ (A J J' : Type) [CommRing A] [Algebra ℂ A] [Fintype J] [Fintype J'] (σ : ValuativeRankOneBounds) (p j ρ : ℕ)
  u u' θ ϑ ν (τ : Fin p → A) (δ : Fin p → Derivation ℂ A A) (G : J → is_polynomial_map σ.N A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A) W
  (f : (Fin ρ × Fin j → Fin p) → A) (g : A), WeightedCoordinateComparison ℂ u u' θ ϑ ν G G' P → CoordinateDerivationData ϑ δ G' P W f g → IsUnit g →
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → derivation_weight_bound δ fun φ => W φ * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ^ ρ

def directional_valuation_estimate {k A J' κ : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Fintype κ] {σ : ValuativeRankOneBounds} {p : ℕ}
    (ϑ : indexed_valuation_space σ J') (ν : (J' → GeneratedDegreeBound σ.N') → CompatibleCoordinateModel σ ℂ → ℝ) (δ : Fin p → Derivation k A A) (G' : J' → is_polynomial_map σ.N' A)
    (P : CompatibleCoordinateModel σ A) (M : Matrix (Fin p) (Fin p) A) (a : κ → A) (b : A) : Prop := ∃ B : ℝ, ∀ (φ : A →ₐ[k] ℂ) (j : ℕ)
  (I : Fin j → Fin p), ‖coordinate_condition_iterate ϑ δ G' P φ fun i c => φ (M (I i) c)‖ ^ 2 * ‖φ b‖ ^ (2 * j) ≤
    (B * (1 + ν (eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ)) ^ 2) * ∑ β, ‖φ (a β)‖ ^ 2) ^ j * ‖coordinate_condition_iterate ϑ δ G' P φ ![]‖ ^ 2

def ScaledIntegralLift : Prop := forall_compatible_differential_affine_models fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (σ : ValuativeRankOneBounds) (J J' κ : Type) [Fintype J] [Fintype J']
  [Fintype κ] u u' θ ϑ ν (G : J → is_polynomial_map σ.N A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A) (M : Matrix (Fin p) (Fin p) A)
  (a : κ → A) (B : ℝ), WeightedCoordinateComparison k u u' θ ϑ ν G G' P → (∀ (φ : A →ₐ[k] ℂ) b,
    ‖θ (eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) G') (differentiable_on_fderiv_apply δ G' φ fun c => φ (M b c))‖ ^ 2 ≤ B * ∑ i, ‖φ (a i)‖ ^ 2) → directional_valuation_estimate ϑ ν δ G' P M a 1

def unit_ball_integral_sum_bound : Prop := forall_compatible_differential_affine_models fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (s N n d N' d' r q e' : ℕ) (l S) (J' : Type)
  [Fintype J'] u u' θ ϑ ν (e : IntegralPolynomialTests s N (N - (n + 1)) d) (F : matrix_coordinate_polynomial s N A) G' (P : CompatibleCoordinateModel ⟨N, n, d, N', d', r, q, e', l, S⟩ A)
  (g : GL (Fin N) A) (t : Fin e.t) (M : Matrix (Fin p) (Fin p) A), WeightedCoordinateComparison (J' := J') k u u' θ ϑ ν (exists_ratio_generators d F) G' P →
  matrix_polynomial_degree_bound d F → polynomial_family_bounds n d 0 0 (exists_ratio_generators d (matrix_action_on_polynomial g.val F)) → ∃ (m : ℕ) (a : Fin m → A),
    (∀ C : Subring A, (∀ α, (matrix_action_on_polynomial g.val F).coeff α ∈ C ∧ ∀ i, ∑ c, M i c * δ c ((matrix_action_on_polynomial g.val F).coeff α) ∈ C) →
      ∀ β, a β ∈ C) ∧ directional_valuation_estimate ϑ ν δ G' P M a (coefficient_eval_hom (matrix_action_on_polynomial g.val F) (e.φ t) ^ u')

def intermediate_valuation_compatibility_1 : Prop := ∀ (k k' A A' J J' : Type) [Field k] [Field k'] [Algebra k ℂ] [Algebra k' ℂ] [CommRing A]
  [CommRing A'] [Algebra k A] [Algebra k' A'] [Fintype J] [Fintype J'] (σ : ValuativeRankOneBounds) (p : ℕ) u u' θ ϑ ν (j : A →+* A')
  (δ : Fin p → Derivation k A A) (δ' : Fin p → Derivation k' A' A') (G : J → is_polynomial_map σ.N A) (G' : J' → is_polynomial_map σ.N' A)
  (P : CompatibleCoordinateModel σ A) (res : (A' →ₐ[k'] ℂ) → A →ₐ[k] ℂ), (∀ φ x, res φ x = φ (j x)) → (∀ a x, δ' a (j x) = j (δ a x)) →
  WeightedCoordinateComparison k u u' θ ϑ ν G G' P → WeightedCoordinateComparison k' u u' θ ϑ ν (eval_eq_zero_of_aeval_eq_zero_of_indep j G) (eval_eq_zero_of_aeval_eq_zero_of_indep j G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep j) ∧
    (∀ φ (i : ℕ) (v : Fin i → Fin p → ℂ), coordinate_condition_iterate ϑ δ' (eval_eq_zero_of_aeval_eq_zero_of_indep j G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep j) φ v = coordinate_condition_iterate ϑ δ G' P (res φ) v) ∧
    ∀ (κ : Type) [Fintype κ] (M : Matrix (Fin p) (Fin p) A) (a : κ → A) b, directional_valuation_estimate ϑ ν δ G' P M a b →
      directional_valuation_estimate ϑ ν δ' (eval_eq_zero_of_aeval_eq_zero_of_indep j G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep j) (M.map j) (j ∘ a) (j b)

def valued_tower_condition_1 : Prop := valued_matrix_condition_3 fun s N n d _ _ p E _ _ τ δ F => ∀ [Algebra Alg_100 ℂ], ∃ (N' d' r q e q' u u' : ℕ)
  (l : _) (S : _) (c : ℝ) (θ : reindexed_weighted_element N' (Fin q')) (ϑ : _) (ν : _) (G' : Fin q' → is_polynomial_map N' E),
  IntertwinerKernelBounds (r * n) d' 0 0 c θ ∧ polynomial_family_bounds (r * n) d' 0 0 G' ∧ ∀ T : Set E, T.Finite → ∃ (m : ℕ) (A : Subalgebra Alg_100 E)
    (τ₁ : Fin p → A) (y : Fin m → A) (δ₁ : Fin p → Derivation Alg_100 A A) (F₁ : matrix_coordinate_polynomial s N A) (G₁ : Fin q' → is_polynomial_map N' A)
    (P : CompatibleCoordinateModel ⟨N, n, d, N', d', r, q, e, l, S⟩ A) (B : ℝ), (fun i => (τ₁ i : E)) = τ ∧
    DifferentialAffineModel τ δ (fun i => (y i : E)) A ∧ T ⊆ A ∧ (∀ i (x : A), (δ₁ i x : E) = δ i x) ∧ map (A.val : A →+* E) F₁ = F ∧
    eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) G₁ = G' ∧ WeightedCoordinateComparison Alg_100 u u' θ ϑ ν (exists_ratio_generators d F₁) G₁ P ∧
      ∀ φ : A →ₐ[Alg_100] ℂ, ‖coordinate_condition_iterate ϑ δ₁ G₁ P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ₁ i)‖ ^ 2) ≤ B

def subalgebra_derivation_condition (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ) (A : Subalgebra k E) (τ : Fin p → A)
    (δ : Fin p → Derivation k A A) : Prop := ∀ (σ : ValuativeRankOneBounds) (J J' H : Type) [Fintype J] [Fintype J'] [Fintype H]
  (κ : H → Type) [∀ h, Fintype (κ h)] u u' θ ϑ ν (G : J → is_polynomial_map σ.N A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A)
  (M : H → Matrix (Fin p) (Fin p) A) (a : ∀ h, κ h → A) (b : H → A) (B : ℝ), 0 < p → WeightedCoordinateComparison k u u' θ ϑ ν G G' P →
  (∀ φ : A →ₐ[k] ℂ, ‖coordinate_condition_iterate ϑ δ G' P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ≤ B) →
  (∀ h, directional_valuation_estimate ϑ ν δ G' P (M h) (a h) (b h)) → (∃ h, M h = 1 ∧ IsUnit (b h)) →
    ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ h, (∀ β, (a h β : E) ∈ O) →
      O.valuation (b h : E) = 1 → ∀ i (I : Fin m → Fin p), (tendsto_of_flat_valuation_transfer τ i : A) * sum_bilinear_columns_mul_transpose π (fun t c => (M h (I t) c : E)) ∈ O

def subalgebra_derivation_criterion : Prop := subalgebra_derivation_family_condition fun E _ _ p _ A τ _ δ _ => subalgebra_derivation_condition ℂ E p A τ δ

def valuation_mem_of_independent_linear_combination : Prop := ∀ (k E : Type) [Field k] [IsAlgClosed k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ)
  (τ : Fin p → E) (δ : Fin p → Derivation k E E), TrivialPolynomialReduction τ δ → ∃ (E' : Type) (_ : Field E') (_ : Algebra ℂ E')
    (j : E →+* E') (δ' : Fin p → Derivation ℂ E' E'), TrivialPolynomialReduction (j ∘ τ) δ' ∧
    (∀ c, j (algebraMap k E c) = algebraMap ℂ E' (algebraMap k ℂ c)) ∧ (∀ a x, δ' a (j x) = j (δ a x)) ∧
    IntermediateField.adjoin ℂ (Set.range j) = ⊤ ∧
    (∀ x : E', (∀ O : ValuationSubring E', Over ℂ O → Set.range j ⊆ O → x ∈ O) → x ∈ Submodule.span ℂ (Set.range j)) ∧
    ∀ O : ValuationSubring E, Over k O → ∃ O' : ValuationSubring E', Over ℂ O' ∧ O'.comap j = O ∧
      ∀ (q : ℕ) (c : Fin q → ℂ) (x : Fin q → E), LinearIndependent k c → ∑ i, c i • j (x i) ∈ O' → ∀ i, x i ∈ O

def valuation_restriction_condition_7 : Prop := forall_compatible_differential_affine_models fun k E _ _ _ _ p _ A τ _ δ _ => IsAlgClosed k → subalgebra_derivation_condition k E p A τ δ

def log_derivative_unit_det_criterion : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (p : ℕ) (τ : Fin p → E) (T : Set E),
  (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k τ → T.Finite →
    ∃ (q : ℕ) (A : Fin q → Subalgebra k E) (e : Fin q → E) (D : Fin q → Fin p → Derivation k E E) (z : Fin q → Fin p → E),
      (∀ ν, is_derivation_stable_fg_denominator_model T (A ν) (e ν) (D ν)) ∧ ∀ O : ValuationSubring E, Over k O → ∃ ν, (∀ a ∈ A ν, a ∈ O) ∧
        (∀ b i, D ν b (z ν i) / z ν i ∈ O) ∧ O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1

def valuation_lift_condition : Prop := valued_matrix_condition_3 fun s N n d _ _ p E _ _ τ δ F => ∀ (J : Type) [Finite J] (h : J → GL (Fin N) E), 0 < p →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over Alg_100 O →
    (∃ (z : Fin p → E) (M' : Matrix (Fin p) (Fin p) E), M' * (Matrix.of fun a b => δ a (z b) / z b) = 1 ∧
      ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, iterated_derivative_bound (N - (n + 1)) d O (matrix_action_on_polynomial (h j).val F) → ∃ (α : Fin p → RelationTerm s N →₀ ℕ) (M' : Matrix (Fin p) (Fin p) E),
      M' * (Matrix.of fun a b => δ a ((matrix_action_on_polynomial (h j).val F).coeff (α b))) = 1 ∧
        ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O

def valuation_compatibility_condition : Prop := ∀ (s N n d a b p : ℕ) (L J : Type) [Field L] [CharZero L] [IsAlgClosed L] [Finite J]
  (τ : Fin p → L) (F : matrix_coordinate_polynomial s N L) (h : J → GL (Fin N) L), 0 < a → 0 < b → 0 < p → AlgebraicIndependent ℚ τ →
  cone_transform_condition n d a b F → (∀ (D : Derivation ℚ L L) Y, derive_matrix_polynomial D F = transform_matrix_polynomial Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation ℚ L L, (∀ a, D (τ a) = 0) → derive_matrix_polynomial D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over ℚ O →
    (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, iterated_derivative_bound (N - (n + 1)) d O (matrix_action_on_polynomial (h j).val F) → ∃ (α : Fin p → RelationTerm s N →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
      M' * Mᵀ = 1 ∧ (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (τ a) = D ((matrix_action_on_polynomial (h j).val F).coeff (α b))) ∧
        ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O

def valuation_extension_condition_100 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → AlgebraicClosure K), π ≠ 0 → ∃ (m' : ℕ) (π' : (Fin m' → Fin p) → K), π' ≠ 0 ∧
    ∀ (O : ValuationSubring K) (Z : Set K), (∀ O' : ValuationSubring (AlgebraicClosure K),
      O'.comap (algebraMap K _) = O → log_derivation_matrix_integrality k O' Z τ π) → valuation_subring_expansion_condition k O Z τ π'

def local_expansion_over_valuation_subrings : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : matrix_coordinate_polynomial s N K) (𝒯 : Set (Set K)), 0 < a →
  0 < b → cone_transform_condition n d a b F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over ℚ O → T ⊆ O → extension_height_condition (N - (n + 1)) d O F) →
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (g : GL (Fin N) (AlgebraicClosure K)),
      AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((matrix_action_on_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over ℚ O → valuation_subring_expansion_condition ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π

def intermediate_field_valuation_condition_64 : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (MvPolynomial (Fin N) K))
  (𝒯 : Set (Set K)), 0 < a → 0 < b → IntegralProjectiveFamily n d a b I → linear_form_gluing_mod_ideal I → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over ℚ O → T ⊆ O → GoodReduction_1 n d a b O I) →
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (h : GL (Fin N) (AlgebraicClosure K))
      (G : Set (MvPolynomial (Fin N) (AlgebraicClosure K))), AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧
      (∀ f ∈ G, ∀ α, IsAlgebraic
        (IntermediateField.adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a))) (f.coeff α)) ∧
      (∀ f, f ∈ move h (I.map (map (algebraMap K (AlgebraicClosure K)))) ↔ IsSaturated_1 (Ideal.span G) f) ∧
      ∀ O : ValuationSubring K, Over ℚ O → valuation_subring_expansion_condition ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π

end ProjectiveVarieties_1

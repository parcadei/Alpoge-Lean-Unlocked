module
public import P.FgAdjoinAndIsTranscendenceBasis_M03602
public import P.UniformIdealGrowth_M87805
public import P.ExistsNormalizedGenericPoint_M71067

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Height Module number_field_polynomial_2

section h_arg_7226

variable {𝒞 : Cone} {d₀ d' : ℕ}

variable (𝒞 d') in
abbrev bihomogeneous_relations (exists_finite_bihomogeneous_relations : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  Fin d' ⊕ ({G // G ∈ exists_finite_bihomogeneous_relations} × Fin d') ⊕ Fin d'

variable (𝒞 d') in
abbrev relation_family_1 (exists_finite_bihomogeneous_relations : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  (Bool × bihomogeneous_relations 𝒞 d' exists_finite_bihomogeneous_relations) ⊕ coefficient_index 𝒞 d' ⊕ Fin 3

def branch_coefficient_system (exists_finite_bihomogeneous_relations : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g : ℕ) (c : Bool) :
    bihomogeneous_relations 𝒞 d' exists_finite_bihomogeneous_relations → indexed_int_mv_polynomial 𝒞 d₀ d'
  | Sum.inl k => polynomial_coefficient_vector c ((bool_indexed_auxiliary_polynomial c).comp (branch_polynomial_1 c)) k
  | Sum.inr (Sum.inl (G, k)) => polynomial_coefficient_vector c (aeval (frame_rank_coordinates c) G.1) k
  | Sum.inr (Sum.inr k) => polynomial_coefficient_vector c
      (∑ f, extension_polynomial_1 c f * aeval (frame_rank_coordinates c) (𝒞.W f) ^ g - binary_choice_poly c ^ g) k

def auxiliary_relation_polynomial_1 (exists_finite_bihomogeneous_relations : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g e a a' : ℕ) :
    relation_family_1 𝒞 d' exists_finite_bihomogeneous_relations → indexed_int_mv_polynomial 𝒞 d₀ d'
  | Sum.inl (c, i) => transform_polynomial (branch_coefficient_system exists_finite_bihomogeneous_relations g c i)
  | Sum.inr (Sum.inl i) => transform_polynomial (indexed_coefficient_vector i)
  | Sum.inr (Sum.inr i) => coordinate_minor_polynomial g e a a' i

end h_arg_7226

def auxiliary_relation_vanishing_iff : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (exists_finite_bihomogeneous_relations : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    Ideal.span (exists_finite_bihomogeneous_relations : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I →
    (∀ ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ, ζ (den true) ≠ 0 → ζ (den false) ≠ 0 → ζ auxiliary_number_field_polynomial ≠ 0 →
      ((∀ i, eval ζ (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, eval ζ (auxiliary_relation_polynomial_1 (d₀ := d₀) (d' := d') exists_finite_bihomogeneous_relations g e a a' i) = 0)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
      (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S),
      IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      ((∀ i, aeval x (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, aeval x (auxiliary_relation_polynomial_1 (d₀ := d₀) (d' := d') exists_finite_bihomogeneous_relations g e a a' i) = 0)

def theta_parameter_polynomial_bounds (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (exists_finite_bihomogeneous_relations : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    exists_finite_bihomogeneous_relations.card ≤ N → (∀ G ∈ exists_finite_bihomogeneous_relations, G.totalDegree ≤ N ∧ ∀ m, |G.coeff m| ≤ N) →
    Fintype.card 𝒞.θ ≤ N → Fintype.card 𝒞.η ≤ N → Fintype.card 𝒞.Φ ≤ N → 𝒞.k₁ ≤ N →
    (∀ y, 𝒞.wt y ≤ N) → (∀ f, (𝒞.W f).totalDegree ≤ N ∧ ∀ m, |(𝒞.W f).coeff m| ≤ N) →
    (𝒞.Δ α).totalDegree ≤ N → (∀ m, |(𝒞.Δ α).coeff m| ≤ N) →
    d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N →
    polynomial_system_size_condition (auxiliary_relation_polynomial_1 (d₀ := d₀) (d' := d') exists_finite_bihomogeneous_relations g e a a') (F N a a') ∧
      (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).totalDegree ≤ F N a a' ∧
      ∀ m, |(theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).coeff m| ≤ F N a a'

def exists_computable_ternary_function : Prop :=
  ∃ F : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => F x.1 x.2.1 x.2.2) ∧
    theta_parameter_polynomial_bounds F

def skolem_prime_thresholds (a' p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N → b ≤ N →
    ∀ (p : ℕ) [Fact p.Prime], p₀ N a < p → a * b ≤ p →
    ∀ P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth, 𝒞.cone_polynomial_condition p g e b P →
      ∀ c : Bool, ∃ R, local_atlas_condition_1 (d₀ := d₀) (d' := d') p g a b (a' N a) a₀ c P R

def skolem_polynomial_condition : Prop :=
  ∃ a' p₀ : ℕ → ℕ → ℕ, Computable₂ a' ∧ Computable₂ p₀ ∧ skolem_prime_thresholds a' p₀

def skolem_sign_condition_3 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth), 𝒞.cone_polynomial_condition p g e b P →
    ∀ R R' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d'),
      local_atlas_condition_1 p g a b a' a₀ true P R → local_atlas_condition_1 p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S),
        (∀ i, aeval x (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 1)) * R) =
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 0)) * R')

def skolem_sequence_condition_1 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth), 𝒞.cone_polynomial_condition p g e b P →
    ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d'), local_atlas_condition_1 p g a b a' a₀ true P R →
    ∀ (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ : Fin d' → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)),
      (∀ i, aeval x (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (branch_polynomial true).map (witt_eval_hom x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (lift_witt_coordinates true x (ρ σ)) (P f) ≠ 0) →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x R ≠ 0

def auxiliary_relation_bound_condition (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d n : ℕ), 𝒞.jacobian_level_condition N → 0 < g → g ≤ N → e ≤ N → d ≤ N →
    ∀ a : ℕ, a₁ n ≤ a → ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A),
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates t y) G = 0) → aeval (𝒞.extend_coordinates t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + 1 / (n + 1 : ℝ)) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) +
          C N n a a' < g * (logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / d') →
      ∃ ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (exists_alg_closed_valuation_extension 2) ∧
        (∀ l, w_arith.derivation_finset_prod (ζ l) ≤ C N n a a' * (logHeight t / d₀ + 1)) ∧
        (∀ l, has_left_tag true l → w_arith.derivation_finset_prod (ζ l) ≤ w_arith.derivation_finset_prod (ζ (den true)) + C N n a a') ∧
        a' * w_arith.derivation_finset_prod (ζ (den true)) + a * (logHeight t / d₀) / (2 * (n + 1)) ≤
          Real.log ((ζ (exists_alg_closed_valuation_extension 2) : ℤ) : ℝ)

def skolem_positivity : Prop :=
  ∃ (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable a₁ ∧
    Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ auxiliary_relation_bound_condition a₁ C

section tower_bounds_for_polynomial_degree_and_size

open WeightedCoefficientTable

def skolem_bound_1 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.jacobian_level_condition N → g ≤ N → d ≤ N → K ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.cone_height_condition d K a₀ α t y →
      ∃ D : WeightedCoefficientTable 𝒞 L L', D.parameter_pair_specialization_condition g t y ∧ D.coordinate_height_condition (F N) t y ∧
        logHeight ![(1 : L'), D.extension_field] / finrank ℚ L' ≤ F N * (number_field_family_height t + 1) ∧
        logHeight ![(1 : L), D.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ F N * (number_field_family_height t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.exi_109 t y v] / finrank ℚ L' ≤ F N * (number_field_family_height t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ F N * (number_field_family_height t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ F N * (number_field_family_height t + 1)

def skolem_zero_bound (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.jacobian_level_condition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : WeightedCoefficientTable 𝒞 L L'), 𝒞.cone_height_condition d K a₀ α t y →
      D.parameter_pair_specialization_condition g t y → D.coordinate_height_condition C₀ t y →
      logHeight ![(1 : L'), D.extension_field] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), D.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      (∀ v, logHeight ![(1 : L'), D.exi_109 t y v] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      ∃ ζ : number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.Isw_100 _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ F N * (number_field_family_height t + 1) ∧
        ∀ l, has_left_tag true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp (F N)

def skolem_sign_bound (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.jacobian_level_condition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : WeightedCoefficientTable 𝒞 L L') (n : ℤ), 𝒞.cone_height_condition d K a₀ α t y →
      D.parameter_pair_specialization_condition g t y → D.coordinate_height_condition C₀ t y →
      logHeight ![(1 : L'), D.extension_field] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), D.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      (∀ v, logHeight ![(1 : L'), D.exi_109 t y v] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      0 < n → Real.log n ≤ C₀ * (number_field_family_height t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.uniform_mordell_bound_1 S n t y ∧
        ∑ q ∈ S, Real.log q ≤ F N * (number_field_family_height t + 1)

def relative_skolem_bound (c₀ F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.jacobian_level_condition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N → 0 < c₀ N ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : WeightedCoefficientTable 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.cone_height_condition d K a₀ α t y → D.parameter_pair_specialization_condition g t y → D.coordinate_height_condition C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.exi_109 t y v] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      (∀ q ∈ S, q.Prime) → D.uniform_mordell_bound_1 S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (number_field_family_height t + 1) →
      ∃ bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L', bounded_power_series_subring.parameter_pair_specialization_condition g t y ∧ bounded_power_series_subring.specialization_index_and_degree_conditions S (c₀ N) t y ∧
        logHeight ![(1 : L'), bounded_power_series_subring.extension_field] / finrank ℚ L' ≤ F N * (number_field_family_height t + 1) ∧
        logHeight ![(1 : L), bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ F N * (number_field_family_height t + 1) ∧
        logHeight ![(1 : L), bounded_power_series_subring.s / D.s] / finrank ℚ L ≤ F N * (number_field_family_height t + 1) ∧
        (∀ v, logHeight ![(1 : L'), bounded_power_series_subring.exi_109 t y v] / finrank ℚ L' ≤ F N * (number_field_family_height t + 1)) ∧
        logHeight ![(1 : L'), bounded_power_series_subring.G] / finrank ℚ L' ≤ F N * (number_field_family_height t + 1) ∧
        ∀ f, logHeight ![(1 : L'), bounded_power_series_subring.A f] / finrank ℚ L' ≤ F N * (number_field_family_height t + 1)

def cone_specialization_height_bounds (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.jacobian_level_condition N → g ≤ N → d ≤ N →
    K ≤ N → C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L') (S : Finset ℕ),
      (∀ q ∈ S, q.Prime) →
      𝒞.cone_height_condition d K a₀ α t y → bounded_power_series_subring.parameter_pair_specialization_condition g t y → bounded_power_series_subring.specialization_index_and_degree_conditions S c₀ t y →
      logHeight ![(1 : L'), bounded_power_series_subring.extension_field] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      (∀ v, logHeight ![(1 : L'), bounded_power_series_subring.exi_109 t y v] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      logHeight ![(1 : L'), bounded_power_series_subring.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      (∀ f, logHeight ![(1 : L'), bounded_power_series_subring.A f] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      ∃ ζ : number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, bounded_power_series_subring.Isw_100 _ _ false t y ζ ∧
        (∀ q ∈ S, padicValInt q (ζ (den false)) ≤ padicValNat q c₀) ∧
        Real.log (ζ (den false)) ≤ F N c₀ * (number_field_family_height t + 1) ∧
        ∀ l, has_left_tag false l → w_arith.derivation_finset_prod (ζ l) ≤ F N c₀ * (number_field_family_height t + 1)

def positivity_threshold_1 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.jacobian_level_condition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L'), 𝒞.cone_height_condition d K a₀ α t y →
      D.parameter_pair_specialization_condition g t y → bounded_power_series_subring.parameter_pair_specialization_condition g t y →
      logHeight ![(1 : L'), D.extension_field] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L'), bounded_power_series_subring.extension_field] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), D.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), bounded_power_series_subring.s / D.s] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      ∃ ζ : number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, weighted_table_relation _ _ D bounded_power_series_subring ζ ∧
        ∀ l : number_field_extension_data_2 (finrank ℚ L) (finrank ℚ L'), w_arith.derivation_finset_prod (ζ (Sum.inr (Sum.inl l))) ≤
          F N * (number_field_family_height t + 1)

def recurrence_bound (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.jacobian_level_condition N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L') (n scale_cutoff_1 : ℤ),
      𝒞.cone_height_condition d K a₀ α t y → D.parameter_pair_specialization_condition g t y → bounded_power_series_subring.parameter_pair_specialization_condition g t y →
      logHeight ![(1 : L), D.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L'), bounded_power_series_subring.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), bounded_power_series_subring.s / D.s] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      0 < n → 0 < scale_cutoff_1 → Real.log n ≤ C₀ * (number_field_family_height t + 1) →
      Real.log scale_cutoff_1 ≤ C₀ * (number_field_family_height t + 1) →
      weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a' ≠ 0 ∧
        logHeight₁ (weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a') ≤ F N * (a + a' + 1) * (number_field_family_height t + 1)

def binary_positivity_bound (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.jacobian_level_condition N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ, 0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L') (n scale_cutoff_1 : ℤ) (S : Finset ℕ),
      𝒞.cone_height_condition d K a₀ α t y → D.parameter_pair_specialization_condition g t y → D.coordinate_height_condition C₀ t y →
      (∀ q ∈ S, q.Prime) → D.uniform_mordell_bound_1 S n t y → 0 < n →
      bounded_power_series_subring.parameter_pair_specialization_condition g t y → bounded_power_series_subring.specialization_index_and_degree_conditions S c₀ t y → 0 < scale_cutoff_1 →
      (∀ q ∈ S, padicValInt q scale_cutoff_1 ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L') - e * number_field_family_height t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * number_field_family_height t -
          F N c₀ * (a + a' + 1) ≤
        Real.log (arithmetic_support_bound S (weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a').num)

def skolem_coefficient_condition : Prop := ∃ F : ℕ → ℕ, Computable F ∧ skolem_bound_1 F

def skolem_branch_condition : Prop := ∃ F : ℕ → ℕ, Computable F ∧ skolem_zero_bound F

def skolem_relation_condition : Prop := ∃ F : ℕ → ℕ, Computable F ∧ skolem_sign_bound F

def skolem_witness_condition : Prop :=
  ∃ c₀ F : ℕ → ℕ, Computable c₀ ∧ Computable F ∧ relative_skolem_bound c₀ F

def skolem_specialization_condition : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ cone_specialization_height_bounds F

def skolem_solution_condition : Prop := ∃ F : ℕ → ℕ, Computable F ∧ positivity_threshold_1 F

def skolem_sign_condition_2 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ recurrence_bound F

def skolem_positivity_criterion_2 : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ binary_positivity_bound F

def skolem_positivity_condition_4 : Prop :=
  computable_separated_generator_bounds → computable_balanced_integral_scaling → computable_archimedean_bezout_bounds → computable_cone_coordinate_bounds →
    computable_cone_discriminant_bound → skolem_coefficient_condition

def skolem_positivity_bound_1 : Prop :=
  computable_power_basis_valuation_bound → computable_uniform_norm_growth → skolem_branch_condition

def skolem_zero_condition : Prop := computable_uniform_norm_growth → skolem_relation_condition

def skolem_zero_bound_1 : Prop :=
  computable_generator_index_height_bounds → computable_primitive_scaling_at_primes → computable_local_bezout_height_bound → computable_cone_coordinate_bounds →
    computable_cone_discriminant_bound → skolem_witness_condition

def recurrence_positivity_condition : Prop := computable_power_basis_valuation_bound → computable_uniform_norm_growth → skolem_specialization_condition

def recurrence_positivity_bound : Prop := computable_uniform_norm_growth → skolem_solution_condition

def eventual_positivity_condition : Prop := computable_uniform_norm_growth → skolem_sign_condition_2

def eventual_positivity_bound : Prop :=
  computable_cone_log_height_bound → skolem_coefficient_condition → skolem_branch_condition → skolem_relation_condition →
    skolem_witness_condition → skolem_specialization_condition → skolem_solution_condition → exists_height_bounded_integer_sextuple → skolem_sign_condition_2 →
    skolem_positivity_criterion_2 → cone_vanishing_and_theta_nonvanishing → skolem_positivity

end tower_bounds_for_polynomial_degree_and_size

def skolem_positivity_bound_2 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b N : ℕ) (p₀ : ℕ → ℕ), 𝒞.jacobian_level_condition N → 0 < g → g ≤ N → e ≤ N → b ≤ N →
    𝒞.polynomial_degree_growth_condition g e b p₀ → ∀ d n : ℕ, p₀ d ≤ N →
      𝒞.arithmetic_error_bound g e d (1 / (n + 1 : ℝ)) fun D _ => g * D + C N d n

def skolem_positivity_1 : Prop :=
  ∃ C : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) ∧
    skolem_positivity_bound_2 C

def skolem_positivity_condition_7 : Prop :=
  multivariate_polynomial_condition_7 → auxiliary_relation_vanishing_iff → exists_computable_ternary_function →
    intermediate_field_condition_2 → skolem_polynomial_condition → skolem_sign_condition_3 → skolem_sequence_condition_1 →
    number_field_extension_condition_145 → skolem_positivity → arithmetic_error_of_dedekind_cone_bound → computable_cone_log_height_bound →
    skolem_positivity_1

def skolem_positivity_criterion : Prop :=
  exists_computable_polynomial_bound_parameters → skolem_positivity_1 → computable_theta_lift_degree_bound → relative_height_eq_of_proportional_embeddings →
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ uniform_matrix_estimate_on_multiples M₀ C

end w_arith.AbelianHeights_1

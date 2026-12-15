import P.WittCoordinateLift_M01368

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1
open Filter hiding map

namespace ProjectiveVarieties_1.E

structure ModularDivisibilityData where
  (s N n d a b e T : ℕ)
  G : Fin (s + 1) → is_polynomial_map N ℂ
  y : Fin T → ℂ
  g : Matrix (Fin N) (Fin N) ℂ

def ModularDivisibilityData.le (D : ModularDivisibilityData) (σ : ℕ) : Prop := D.s + D.N + D.n + D.d + D.a + D.b + D.e + D.T ≤ σ ∧ ∀ j, (D.G j).totalDegree ≤ σ

def MonotoneChainCompleteness (P : ModularDivisibilityData → ℕ → ℕ → Prop) : Prop := ∀ D, ∃ k, ∀ E, P D k E

def has_primitive_code (P : ModularDivisibilityData → ℕ → ℕ → Prop) : Prop := ∀ E : ℕ → ℕ → ℕ, Computable₂ E →
  val_166 fun σ c => ∀ D : ModularDivisibilityData, D.le σ → ∃ k ≤ c, P D k (E σ k)

def ModularDivisibilityData.TranslatedThresholdFamily (D : ModularDivisibilityData) (k : ℕ) : Prop := ∀ e ≤ k, WeightedFiberEstimate D.n D.d D.a D.b e D.G

def modular_divisibility_condition_1 (D : ModularDivisibilityData) (k h_arg_14822 : ℕ) : Prop := D.g.det ≠ 0 → (∀ Y, transform_matrix_polynomial Y (analytic_germ_comparison_1 D.G) = 0 → Y = 0) →
  (∀ α, (analytic_germ_comparison_1 D.G).coeff α ∈ exists_uniform_residue_bound D.y) → (∀ α, (matrix_action_on_polynomial D.g (analytic_germ_comparison_1 D.G)).coeff α ∈ exists_uniform_residue_bound D.y) → ∀ i j, NaturalScalarFamilyCondition k D.y (D.g i j)

def modular_divisibility_pair_condition (D : ModularDivisibilityData) (k h_arg_14822 : ℕ) : Prop := D.TranslatedThresholdFamily k → (∀ j, GeneratedFunctionAlgebra (exists_uniform_residue_bound D.y) D.d (D.G j)) → polynomial_map_bounds_at D.n D.a D.b k D.G D.y

def modular_divisibility_condition (D : ModularDivisibilityData) (k E : ℕ) : Prop := 0 < D.a ∧ D.b = 0 → D.TranslatedThresholdFamily k →
  coordinate_polynomial_bound (exists_uniform_residue_bound D.y) (D.N - (D.n + 1)) D.e (analytic_germ_comparison_1 D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, bounded_parameter_condition E k D.y τ ∧ TranslatedFrame k (analytic_germ_comparison_1 D.G) D.y τ

def modular_divisibility_bound_1 (D : ModularDivisibilityData) (k E : ℕ) : Prop := 0 < D.a ∧ 0 < D.b → D.TranslatedThresholdFamily k →
  coordinate_polynomial_bound (exists_uniform_residue_bound D.y) (D.N - (D.n + 1)) D.e (analytic_germ_comparison_1 D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, has_bounded_period_chart_presentation E k D.y τ ∧ TranslatedFrame k (analytic_germ_comparison_1 D.G) D.y τ

def number_field_ideal_hypothesis_1 : Prop := ∀ f : ℕ → ℕ, Computable f → ∃ g : ℕ → ℕ, Computable g ∧ Monotone g ∧ f ≤ g

def dedekind_prime_ideal_condition_1 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → valuation_subring_expansion_condition ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, has_bounded_period_chart_presentation E k y τ

def dedekind_divisibility_condition : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), has_bounded_period_chart_presentation E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ has_bounded_period_chart_presentation E k y τ

def number_field_integrality_condition_40 : Prop := val_166 fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K]
  (y : Fin T → K) (τ : Fin p → K) (z : Fin q → K) (t : Fin h → Fin q → Fin p → K) (π : (Fin m → Fin p) → K)
  (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (eta_100 : Fin m → Fin q → K) (o : Option (Fin p)), k + q + h + m ≤ σ →
  (∀ l, z l ≠ 0) → (∀ j i a, v i a = ∑ l, t j l a * eta_100 i l) →
  (AuxiliaryPolynomialBounds k (fun _ : Unit => (0 : K)) (fun j (u : Option (Fin p) × (Fin m → Fin q)) =>
      ordered_iso_mul_inv (u.1.elim 1 τ * sum_bilinear_columns_mul_transpose π (t j ∘ u.2))) (fun _ _ => 0) → ∀ Λ : ℝ, 1 ≤ Λ → (∀ i l, w (eta_100 i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * sum_bilinear_columns_mul_transpose π v) ≤ c * Λ ^ m) ∧
      (IsNonarchimedean w → w (c * (o.elim 1 τ * sum_bilinear_columns_mul_transpose π v)) ≤ Λ ^ m)) ∧
  (AuxiliaryPolynomialBounds k y (fun j => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => ordered_iso_mul_inv (u.1.elim 1 τ * sum_bilinear_columns_mul_transpose π (t j ∘ u.2)))
      fun l : Fin q ⊕ Fin q => tuple_eval (t j (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) (fun _ _ => 0) →
    IsNonarchimedean w → w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ i l, w (z l) = 1 → w (eta_100 i l) ≤ 1) →
      w (o.elim 1 τ * sum_bilinear_columns_mul_transpose π v) ≤ 1)

def log_height_bound_of_bounded_family_relation : Prop := val_166 fun σ c => ∀ (k T : ℕ) (K : Type) [Field K] [NumberField K] (y : Fin T → K) (x : K), k + T ≤ σ →
  bounded_family_relation k y x → Height.logHeight₁ x ≤ c * (finrank ℚ K + ∑ i, Height.logHeight₁ (y i))

def finite_ball_dedekind_arithmetic_condition : Prop := ∃ E : ℕ → ℕ, Computable E ∧ val_166 fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + T + finrank ℚ K ≤ σ → 0 < M → has_bounded_period_chart_presentation (E σ) k y τ →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ∀ i, y i ∈ O) → ∀ a, Height.logHeight₁ (τ a) ≤
    c * (1 + Real.log M + Real.log |(discr K : ℝ)|) + (∑ i, Height.logHeight₁ (y i)) / (σ + 1)

def uniform_matrix_condition (Q : ∀ (_σ _c s N _n _d _a _b : ℕ) (K : Type) [Field K] [NumberField K] (_ : matrix_coordinate_polynomial s N K), Prop) : Prop :=
  val_166 fun σ c => ∀ (s N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (F : matrix_coordinate_polynomial s N K), s + N + n + d + a + b ≤ σ →
    0 < a → cone_transform_condition n d a b F → Q σ c s N n d a b K F

def uniform_polynomial_criterion {K : Type} [Field K] (M : ℕ) (P : ValuationSubring K → Prop) : Prop := ∀ O : ValuationSubring K,
  O.valuation (M : K) = 1 → P O

def dedekind_valuation_hypothesis_1 : Prop := ∃ c, ∀ (K : Type) [Field K] [NumberField K] (D : ℕ), 0 < D →
  (∀ I : Ideal (𝓞 K), (D : 𝓞 K) ∈ I → ∃ (x : 𝓞 K) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) |(discr K : ℝ)| ∧
    arithmetic_point_condition (D * norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) |(discr K : ℝ)|) (x : K) ∧ ∀ y ∈ I, x ∣ t * y) ∧
  ∀ y : 𝓞 K, ∃ z : 𝓞 K, arithmetic_point_condition (D * norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) |(discr K : ℝ)|) ((y - D * z : 𝓞 K) : K)

def right_inverse_with_bounded_entries : Prop := val_166 fun σ c => ∀ (μ ν K : Type) [Fintype μ] [DecidableEq μ] [Fintype ν] [Field K] [NumberField K]
  (A : Matrix μ ν K) (M : ℕ) (H : ℝ), Fintype.card μ + Fintype.card ν ≤ σ → 0 < M → 1 ≤ H → (∀ i j, Pol_100 H (A i j)) →
  (uniform_polynomial_criterion M fun O => (∀ i j, A i j ∈ O) ∧ ∃ I : μ → ν, O.valuation (A.submatrix id I).det = 1) → ∃ B : Matrix ν μ K,
    A * B = 1 ∧ ∀ i j, Pol_100 (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (H * |(discr K : ℝ)|)) (B i j) ∧ uniform_polynomial_criterion M fun O => B i j ∈ O

def FiniteSetWithZeroAndFinset : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] (F : matrix_coordinate_polynomial s N k), (d.factorial : k) ≠ 0 → matrix_polynomial_degree_bound d F →
  ((∀ z : RelationTerm s N → Fin (d + 1), eval (fun q => ((z q : ℕ) : k)) F = 0) → F = 0) ∧ ∀ β, exists_ratio_generators d F β ∈
    Submodule.span k (Set.range fun z : RelationTerm s N → Fin (d + 1) => slice_intersection_dimension_bound F fun q => ((z q : ℕ) : k))

def dedekind_domain_condition : Prop := uniform_matrix_condition fun _ c _ N n d _ _ K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (∀ α, Pol_100 H (F.coeff α)) →
  (uniform_polynomial_criterion M fun O => iterated_derivative_bound (N - (n + 1)) d O F) → ∃ e ≤ c, ∃ y : Fin c → K, coordinate_polynomial_bound (exists_uniform_residue_bound y) (N - (n + 1)) e F ∧
    ∀ i, Pol_100 (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (H * |(discr K : ℝ)|)) (y i) ∧ uniform_polynomial_criterion (M * d.factorial) fun O => y i ∈ O

def matrix_polynomial_height_from_uniform_data : Prop := uniform_matrix_condition fun σ c _ _ _ _ _ _ K _ _ F => ∀ (k T p : ℕ) (φ : K →+* ℂ) (y : Fin T → K) (τ : Fin p → K)
  (H : ℝ), k ≤ σ → p ≤ σ → 1 ≤ H → TranslatedFrame k (map φ F) (φ ∘ y) (φ ∘ τ) → (∀ i, Pol_100 H (τ i)) →
    matrix_polynomial_height_bound (c * finrank ℚ K) (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) H) F

def ideal_arithmetic_condition : Prop := uniform_matrix_condition fun _ c _ N n d _ b K _ _ F => b = 0 → ∀ M : ℕ, 0 < M →
  (uniform_polynomial_criterion M fun O => iterated_derivative_bound (N - (n + 1)) d O F) → matrix_polynomial_height_bound (c * finrank ℚ K) (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

def matrix_height_bound_of_power_majorant : Prop := ∀ J : ℕ → ℕ, Computable J → uniform_matrix_condition fun σ c _ N n d _ b K _ _ F => 0 < b → finrank ℚ K ≤ σ →
  ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (uniform_polynomial_criterion M fun O => iterated_derivative_bound (N - (n + 1)) d O F) → (∀ α, Pol_100 H (F.coeff α)) →
    ∃ c₀ ≤ c, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ J c₀ →
      matrix_polynomial_height_bound (c₀ * finrank ℚ K) (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (M * |(discr K : ℝ)|) * H') F

def dedekind_extension_hypothesis_3 : Prop := val_166 fun σ c => 0 < c ∧ ∀ (s N n d a b : ℕ) (k : Type) [Field k] (F : matrix_coordinate_polynomial s N k), s + N + d ≤ σ →
  (c : k) ≠ 0 → 0 < a → 0 < d → matrix_polynomial_degree_bound d F → F ≠ 0 → IntegralProjectiveFamily n d a b (eval_eq_zero_of_mapped_theta_vanishing d F) → ∃ I, (weighted_partial_coeff_matrix I F).det ≠ 0

def arithmetic_extension_condition_7 : Prop := uniform_matrix_condition fun _ c _ N n d a b _ _ _ F => 0 < c ∧ uniform_polynomial_criterion c fun O => valuation_polynomial_bounds n d a b O F →
  iterated_derivative_bound (N - (n + 1)) d O F

def finite_ball_dedekind_extension_condition : Prop := uniform_matrix_condition fun _ c _ N _ _ _ _ K _ _ F => ∀ (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (∀ α, Pol_100 H (F.coeff α) ∧ Pol_100 H ((matrix_action_on_polynomial g.val F).coeff α)) → ∀ i j, Pol_100 (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) H) (g.val i j)

def local_extension_condition_3 : Prop := uniform_matrix_condition fun _ c s N n d a b K _ _ F => ∀ (φ : K →+* ℂ) (H : ℝ), 1 ≤ H → (∀ α, arithmetic_point_condition H (F.coeff α)) →
  ∃ (D k e' : ℕ) (G : Fin (s + 1) → is_polynomial_map N (𝓞 K)) (γ : map_111 N n a ℂ) (Z : Set ℂ), 0 < D ∧ (D : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) H ∧
    n + 1 ≤ N ∧ (∀ j, (G j).IsHomogeneous d) ∧ gen (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap (𝓞 K) K) G) = gen (exists_ratio_generators d F) ∧
    (∃ α, F.coeff α ≠ 0 ∧ IsIntegral ℤ (D / F.coeff α)) ∧ (∀ t ∈ Z, ∃ x : 𝓞 K, φ x = D * t) ∧
    witt_lift_polynomial_map_filtration_condition Z n a b k e' (eval_eq_zero_of_aeval_eq_zero_of_indep (φ.comp (algebraMap (𝓞 K) K)) G) γ ∧ has_right_inverse_common_zero_rows Z k (eval_eq_zero_of_aeval_eq_zero_of_indep (φ.comp (algebraMap (𝓞 K) K)) G)

def dedekind_norm_condition_2 : Prop := uniform_matrix_condition fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, arithmetic_point_condition H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) H ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    uniform_polynomial_criterion D fun O : ValuationSubring L => valuative_polynomial_bound_2 n d a b O (map (algebraMap K L) F)

def finite_ball_dedekind_ideal_condition : Prop := uniform_matrix_condition fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, arithmetic_point_condition H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) H ∧ ∀ O : ValuationSubring K, SquareCornerBounds n a b O (D : K) (eval_eq_zero_of_mapped_theta_vanishing d F)

def dedekind_integrality_condition_18 : Prop := uniform_matrix_condition fun _ c s N _ d _ _ K _ _ F => ∀ H : ℝ, 1 ≤ H →
  (∀ (g : Matrix (Fin N) (Fin N) K), (∀ α, arithmetic_point_condition H (F.coeff α)) → (∀ i j, arithmetic_point_condition H (g i j)) →
    ∀ α, arithmetic_point_condition (c * H ^ c) ((matrix_action_on_polynomial g F).coeff α)) ∧ ((∀ α, Pol_100 H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, arithmetic_point_condition (c * H ^ c) ((C ((t : K) ^ ((s + 1) * d)) * F).coeff α))

def dedekind_field_condition_107 : Prop := uniform_matrix_condition fun σ c _ N n d a b K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
  (uniform_polynomial_criterion M fun O => valuation_polynomial_bounds n d a b O F) → matrix_polynomial_height_bound (σ * finrank ℚ K) H F →
    ∃ g : GL (Fin N) K, ∀ α, arithmetic_point_condition (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((matrix_action_on_polynomial g.val F).coeff α)

def finite_ball_dedekind_field_condition : Prop := uniform_matrix_condition fun _ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (uniform_polynomial_criterion M fun O => valuation_polynomial_bounds n d a b O F) → (∀ α, arithmetic_point_condition H ((matrix_action_on_polynomial g.val F).coeff α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) H ∧ bounded_linear_change_condition M D g

def ideal_factorization_condition : Prop := val_166 fun σ c => ∀ N ≤ σ, ∀ (K : Type) [Field K] [NumberField K] (M D : ℕ) (g : GL (Fin N) K),
  0 < D → bounded_linear_change_condition M D g → ∃ (γ : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) |(discr K : ℝ)| ∧
    bounded_linear_change_condition (M * t) 1 (g * γ) ∧ ∀ i j, arithmetic_point_condition (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (D * |(discr K : ℝ)|)) ((D : K) * γ.val i j)

def ideal_norm_condition_5 : Prop := ∃ c₁ : ℕ → ℕ, Computable c₁ ∧ uniform_matrix_condition fun σ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (H : ℝ), 0 < M →
  1 ≤ H → (uniform_polynomial_criterion M fun O => valuation_polynomial_bounds n d a b O F) → matrix_polynomial_height_bound (σ * finrank ℚ K) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
    (t : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares (c₁ N) (finrank ℚ K) |(discr K : ℝ)| ∧ bounded_linear_change_condition (M * t) 1 g ∧
      ∀ α, Pol_100 (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((matrix_action_on_polynomial g.val F).coeff α)

def uniform_parameter_condition (ok : ℕ → ℕ → ℕ → Prop) : Prop := uniform_matrix_condition fun σ c _ N n d a b K _ _ F => ok b (finrank ℚ K) σ → ∀ M : ℕ, 0 < M →
  (uniform_polynomial_criterion M fun O => valuation_polynomial_bounds n d a b O F) →
    ∃ g : GL (Fin N) K, ∀ α, arithmetic_point_condition (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (M * |(discr K : ℝ)|)) ((matrix_action_on_polynomial g.val F).coeff α)

def dedekind_uniformity_condition_3 : Prop := uniform_matrix_condition fun _ c _ N n d a b K _ _ F => ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
  IntegralProjectiveFamily n d a b (eval_eq_zero_of_mapped_theta_vanishing d F) → (∀ v ∉ S, GoodReduction_1 n d a b (v.valuation K).valuationSubring (eval_eq_zero_of_mapped_theta_vanishing d F)) →
    ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) |(discr K : ℝ)| ∧
      uniform_polynomial_criterion (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => valuation_polynomial_bounds n d a b O (C (u : K) * matrix_action_on_polynomial g.val F)

def uniform_ternary_predicate_condition (ok : ℕ → ℕ → ℕ → Prop) : Prop := val_166 fun σ c => ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (is_polynomial_map N K)), N + d + a + b ≤ σ → 0 < a → ok b (finrank ℚ K) σ →
  IntegralProjectiveFamily n d a b I → linear_form_gluing_mod_ideal I → (∀ v ∉ S, GoodReduction_1 n d a b (v.valuation K).valuationSubring I) →
    ∃ (g : GL (Fin N) K) (G : Set (is_polynomial_map N K)), (∀ f, f ∈ move g I ↔ IsSaturated_1 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ (2 * finrank ℚ K) ^ c * SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S

def dedekind_arithmetic_condition_31 : Prop := ∀ (N d : ℕ) (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset (Ideal (is_polynomial_map N K)), (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * ((d + 1) ^ N) ^ 2 * B) ∧ ∀ J, J ∈ T ↔
    ∃ G : Set (is_polynomial_map N K), (∀ f, f ∈ J ↔ IsSaturated_1 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B

end ProjectiveVarieties_1.E

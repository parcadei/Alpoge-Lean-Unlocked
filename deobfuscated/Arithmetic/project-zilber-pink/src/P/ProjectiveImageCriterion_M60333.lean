module
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace w_arith.V.AffineRatioCover
open AbcStatement_1 NumberField Height Real Module MvPolynomial

def generic_point_compatibility (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure SeparatingFormFamily (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  compact_product_measure_estimate : ℕ
  valuation_monomial_lt_comparison : ℕ
  exists_chart_for_parameter_fiber : Fin compact_product_measure_estimate → Fin (P.M + 1)
  s : Fin compact_product_measure_estimate → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin compact_product_measure_estimate → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with exists_chart_for_parameter_fiber t = b, generic_point_compatibility P b (r t * s t) = den
  c : Fin compact_product_measure_estimate → Fin N → Fin valuation_monomial_lt_comparison → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin compact_product_measure_estimate → Fin valuation_monomial_lt_comparison → Fin m → Fin P.n → P.K
  expand : ∀ t i, generic_point_compatibility P (exists_chart_for_parameter_fiber t) (s t) * (f i / P.x (exists_chart_for_parameter_fiber t) ^ k) =
    ∑ a, generic_point_compatibility P (exists_chart_for_parameter_fiber t) (c t i a) * ∏ l, P.der_117 (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    generic_point_compatibility P (exists_chart_for_parameter_fiber t) (s t * P.g j ^ n) * u t a l i = generic_point_compatibility P (exists_chart_for_parameter_fiber t) p ∧
    generic_point_compatibility P (exists_chart_for_parameter_fiber t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = generic_point_compatibility P (exists_chart_for_parameter_fiber t) p'

def log_residue_norm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def finite_place_point_condition_1 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure PlacewiseCoordinateData {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ} (k R : ℕ) (y : κ → F) (x : μ → F)
    (J : B → F) (U : B → ι → F) (reduction_of_canonical_height_hypotheses : FinitePlace F → Prop) (local_derivative : Fin m → InfinitePlace F → B)
    (h_arg_5162 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i, w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (local_derivative l w))
  finite : ∀ (w : FinitePlace F) i, w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (h_arg_5162 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ reduction_of_canonical_height_hypotheses w → ∀ l i, w (U (h_arg_5162 l w) i) = 1

def pair_coordinate_condition (P : Pair) {F : Type} [Field F] [CharZero F] (y : Fin (P.M + 1) → F) : Prop :=
  ∀ (e : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), p.IsHomogeneous e → aeval P.x p = 0 → aeval y p = 0

def invariant_family_of_regular_differentials : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K),
  (∀ i, P.is_regular_differential m k (f i)) → Nonempty (SeparatingFormFamily P m k f)

def projective_image_arithmetic_polynomial_condition : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), f ≠ 0 → SeparatingFormFamily P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (G : Finset P.K), 0 < R ∧ (∀ a i, u a i ≠ 0) ∧
    (∀ a, P.der_117 (u a) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), (∀ g ∈ G, g ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.der_117 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (local_derivative : Fin m → InfinitePlace F → Fin n) (h_arg_5162 : Fin m → FinitePlace F → Fin n),
        PlacewiseCoordinateData k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.der_117 (u a)))
          (fun a i => z.val (u a i)) (finite_place_point_condition_1 P fun b => z.val (P.x b)) local_derivative h_arg_5162

def number_field_polynomial_bound_10 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B] [Fintype ι] [Fintype κ]
  [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (reduction_of_canonical_height_hypotheses : FinitePlace F → Prop)
  (local_derivative : Fin m → InfinitePlace F → B) (h_arg_5162 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 →
  (∀ a, J a ≠ 0) → (∀ a i, U a i ≠ 0) → {w | reduction_of_canonical_height_hypotheses w}.Finite → PlacewiseCoordinateData k R y x J U reduction_of_canonical_height_hypotheses local_derivative h_arg_5162 →
  logHeight y ≤ k * logHeight x + ∑ l, adelic_height J U (local_derivative l) (h_arg_5162 l) + m * (∑ᶠ (w) (_ : reduction_of_canonical_height_hypotheses w), log_residue_norm w) +
    (m + 2) * finrank ℚ F * log R

def arithmetic_mv_polynomial_condition_1 : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
  P.projective_height_1 y = (∑ᶠ (w) (_ : finite_place_point_condition_1 P y w), log_residue_norm w) / finrank ℚ F ∧ 0 ≤ P.projective_height_1 y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | finite_place_point_condition_1 P y w}.Finite)

def arithmetic_derivation_condition : Prop := ∀ (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ), admissible_error_bound 𝒟 err →
  ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.is_regular_differential m k (f i)) → f ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ U : P.CoordinateSubalgebra f, ∀ d ∈ 𝒟, ∃ C C' : ℝ, P.coordinate_approximation_condition_1 m k U d ε fun L => m * (err C L / d) + C'

def arithmetic_coefficient_condition_7 : Prop := invariant_family_of_regular_differentials → projective_image_arithmetic_polynomial_condition → number_field_polynomial_bound_10 → arithmetic_mv_polynomial_condition_1 → arithmetic_derivation_condition

def number_field_hypothesis_2 : Prop := arithmetic_mv_polynomial_condition_1 → arithmetic_derivation_condition → affine_ratio_cover_of_prime_independence ∧ absolute_height_condition_4

def number_field_moment_condition : Prop := ∃ (P : Pair) (f : Fin 2 → P.K), (∀ i, P.is_regular_differential 1 0 (f i)) ∧ ∀ U : P.CoordinateSubalgebra f, ∃ B : ℝ,
  ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.coordinate_approximation_condition_1 1 0 U d ε err →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ B ∨ (1 - ε) * ht x ≤ logarithmicRadical_1 x + err (log |(discr F : ℝ)|)

def arithmetic_specialization_condition_12 : Prop := number_field_moment_condition → archimedean_place_condition_1

def coordinate_height_condition_2 : Prop := ∀ (P : Pair) (A : Subalgebra ℚ P.K) (hx : ∀ b, P.x b ∈ A), A.FG →
  ∃ (e : ℕ) (G : MvPolynomial (Fin (P.M + 1)) ℤ), G.IsHomogeneous e ∧ aeval P.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] (y : Fin (P.M + 1) → F), y 0 = 1 → pair_coordinate_condition P y → aeval y G ≠ 0 →
      ∃ φ : A →ₐ[ℚ] F, ∀ b, φ ⟨P.x b, hx b⟩ = y b

def arithmetic_relation_condition_3 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → 0 < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) → Prime F

structure ProjectiveImageCriterion {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aeval_sum_eq_zero_iff_coeff : e 0 = 0
  coordinate_inl_eq_ratio : ∀ b, P.x b = ι (γ b) * z (e b)
  exists_theta_mem_mul_with_smul_identity : ∀ i, ∃ b, e b = i
  algebra_map_mem_of_abs_le_one : ∀ b c, ι c ∈ P.exists_chart_for_parameter_fiber b
  empty : ∀ j, P.g j = 1
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d → (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.aev_100 j (z i.succ.castSucc) = if i = j then 1 else 0

def polynomial_coordinate_condition_1 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin (n + 2)) K),
  2 ≤ N → F.IsHomogeneous N → Prime F → pderiv (Fin.last _) F ≠ 0 →
  ∃ (P : Pair) (h : n = P.n), Nonempty (ProjectiveImageCriterion P (rename (Fin.cast (congrArg (· + 2) h)) F))

def number_field_polynomial_hypothesis : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair) (N : ℕ)
  (F : MvPolynomial (Fin (P.n + 2)) K) (X : ProjectiveImageCriterion P F), P.n + 2 < N → F.IsHomogeneous N →
  (∀ x : Fin (P.n + 2) → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∀ i, P.is_regular_differential 1 0 (X.z i / eval₂ X.ι X.z (pderiv (Fin.last _) F))

def polynomial_descent_of_coordinate_heights : Prop := coordinate_height_condition_2 → arithmetic_relation_condition_3 → polynomial_coordinate_condition_1 → number_field_polynomial_hypothesis → number_field_polynomial_descent

theorem independence_and_absolute_value_bounds (cover : invariant_family_of_regular_differentials) (absolute_value_extension_estimate : projective_image_arithmetic_polynomial_condition) (sum : number_field_polynomial_bound_10) (count : arithmetic_mv_polynomial_condition_1)
    (filtered_piece_le_homogeneous_image : arithmetic_coefficient_condition_7) (complex_scale_estimate : number_field_hypothesis_2) : affine_ratio_cover_of_prime_independence ∧ absolute_height_condition_4 :=
  complex_scale_estimate count (filtered_piece_le_homogeneous_image cover absolute_value_extension_estimate sum count)

theorem archimedean_condition_of_pair_and_glue (pair : number_field_moment_condition) (glue : arithmetic_specialization_condition_12) : archimedean_place_condition_1 := glue pair

theorem number_field_bound_of_gluing (points : coordinate_height_condition_2) (prime : arithmetic_relation_condition_3) (model : polynomial_coordinate_condition_1)
    (residue : number_field_polynomial_hypothesis) (glue : polynomial_descent_of_coordinate_heights) : number_field_polynomial_descent := glue points prime model residue

end w_arith.V.AffineRatioCover

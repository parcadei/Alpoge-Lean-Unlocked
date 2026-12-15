module
public import P.Sized_M66245
public import P.ProjectiveImageCriterion_M11438

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1.Field w_arith.V.ValuationIntegralityCriterion w_arith.V.AffineRatioCover
open Fintype (card)
variable (G : ℕ → ℕ)

def multi_index_number_field_polynomial_condition : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded_1 g (ρ i)) → (∀ k, Bounded_1 g (p k) ∧ Bounded_1 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent_1 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional_1 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, coordinate_minor u v' (a w) ≠ 0) → (∀ w, coordinate_minor u v' (b w) ≠ 0) →
        adelic_height (coordinate_minor u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def number_field_polynomial_condition_1 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.valid_leading_assignment lead →
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v →
    S.leading_coordinate_condition_1 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.evaluate_indexed_coordinates lead x v (a w) ≠ 0) ∧ (∀ w, S.evaluate_indexed_coordinates lead x v (b w) ≠ 0) ∧
      logHeight (S.min_115 v) ≤ adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b +
        ∑ s, NumberFieldPolynomials_2.fib_104 S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def number_field_polynomial_hypothesis_2 : Prop := ∀ (S : System) (lead : S.B → S.σ) (g : ℕ), S.valid_leading_assignment lead → card S.σ ≤ g →
  ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.leading_coordinate_condition_1 lead x →
    (Exceptional_1 g fun t : S.IndependentTriple lead => x (.inl t)) → S.Exceptional_1 (G g) x

def has_local_solution : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.valid_leading_assignment lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, NumberFieldPolynomials_2.projective_point_field_condition S.β n (S.ρ i)) → S.leading_coordinate_height_bound lead (1 / (n + 1)) (G n) fun d => G (n + d)

def scalar_integrality_of_leading_height_bounds : Prop := ∀ (S : System) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ), 0 < ε → 1 ≤ e → (∀ d, 0 ≤ C d) →
  (∀ lead, S.valid_leading_assignment lead → S.leading_coordinate_height_bound lead ε e C) → S.derivation_scalar_integrality ε e C

def multiindex_polynomial_bound : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Bounded_1 g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
      ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ Bounded_1 (G g) (a i k)) ∧ ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def polynomial_integrality_condition_3 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Bounded_1 g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
      m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def admissible_multi_index (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.aev_100 j (P.x (T i)) = if i = j then 1 else 0

def arithmetic_mv_polynomial_condition_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), height_index_condition g P T → admissible_multi_index P T → card B ≤ g → (∀ β i, Quo_100 g P.x (u β i)) →
  (∀ β, P.der_117 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, subgroup_growth_condition (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional_1 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def algebraic_point_condition_1 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : AffineRatioCover.SeparatingFormFamily P m k f), f ≠ 0 → height_index_condition g P T → admissible_multi_index P T → invariant_family_height_bound g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ subgroup_growth_condition (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, Quo_100 g P.x (u a i)) ∧ (∀ a, P.der_117 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.der_117 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (local_derivative : Fin m → InfinitePlace F → Fin n) (h_arg_5162 : Fin m → FinitePlace F → Fin n),
        PlacewiseCoordinateData k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.der_117 (u a)))
          (fun a i => z.val (u a i)) (finite_place_point_condition_1 P fun b => z.val (P.x b)) local_derivative h_arg_5162

def multivariate_height_bound_1 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AffineRatioCover.SeparatingFormFamily P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), admissible_multi_index P T → height_index_condition g P T → invariant_family_height_bound g 𝒞 →
    (∀ i, Bounded_1 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y → Exceptional_1 (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.projective_height_1 y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def size_function_condition : Prop := has_negligible_height.height_approximation_condition_1 → ∀ G G', Lift G G' → quot_of_size_height_bound G → effective_growth_condition_2 G → exceptional_of_large_coset_height_sum G →
  uniform_arithmetic_bounds_1 G' (faltings_coset_bound G')
def polynomial_condition_of_lift_and_coset_bounds : Prop := ∀ G G', Lift G G' → quot_of_size_height_bound G → uniform_arithmetic_bounds_1 G (faltings_coset_bound G) → multi_index_number_field_polynomial_condition G'
def minor_log_height_bound_of_lift : Prop := ∀ G G', Lift G G' → number_field_polynomial_condition_1 G'
def exceptional_of_lift_independent_triples : Prop := ∀ G G', Lift G G' → number_field_polynomial_hypothesis_2 G'
def local_solution_of_lift_and_polynomial_data : Prop := projective_number_field_polynomial_condition → ∀ G G', Lift G G' → multi_index_number_field_polynomial_condition G → number_field_polynomial_condition_1 G →
  number_field_polynomial_hypothesis_2 G → has_local_solution G'
def degree_coeff_bounds_of_lift_local_solution : Prop := scalar_integrality_of_leading_height_bounds → ∀ G G', Lift G G' → has_local_solution G → NumberFieldPolynomials_2.degree_coefficient_bounds G' (faltings_coset_bound G')
def exponent_growth_of_polynomial_lift : Prop := ∀ G G', Lift G G' → multi_index_number_field_polynomial_condition G → exponent_growth_condition_1 G' (faltings_coset_bound G')
def height_bound_or_relation_of_lift : Prop := ∀ G G', Lift G G' → exponent_growth_condition_1 G (faltings_coset_bound G) → height_bound_or_relation G' G'
def arithmetic_bound_of_lift_radial_contraction : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → multiindex_polynomial_bound G'
def polynomial_integrality_of_lift_bound : Prop := ∀ G G', Lift G G' → multiindex_polynomial_bound G → polynomial_integrality_condition_3 G'
def lift_absolute_value_bounds : Prop := ∀ G G', Lift G G' → polynomial_integrality_condition_3 G → NumberFieldPolynomials_2.degree_coefficient_bounds G (faltings_coset_bound G) →
  bombieri_lang_height_bounds_1 G' (faltings_coset_bound G')
def lift_radial_polynomial_bound : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → sized_number_field_absolute_value_condition G → uniform_arithmetic_bounds_1 G (faltings_coset_bound G) →
  arithmetic_mv_polynomial_condition_2 G'
def algebraic_point_of_lift_radial_contraction : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → algebraic_point_condition_1 G'
def lift_equivariant_estimates : Prop := number_field_polynomial_bound_10 → arithmetic_mv_polynomial_condition_1 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → log_height_bound_of_nonvanishing G →
  algebraic_point_condition_1 G → arithmetic_mv_polynomial_condition_2 G → multivariate_height_bound_1 G'
def faltings_coset_height_reduction : Prop := number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → ∀ G, multivariate_height_bound_1 G → bombieri_lang_height_bound_4 G (faltings_coset_bound G)

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses

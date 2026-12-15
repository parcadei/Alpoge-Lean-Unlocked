module
public import P.ValuationExtensionBound_M61112
public import P.LocalPolynomialBound_M85934
public import P.AdmissibleMultiIndex_M34581
public import P.HeightTransfer_M95839

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open AbcStatement_1 NumberField Height MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses w_arith.V.AffineRatioCover
open Fintype (card)

def pair_index_condition (E : ℕ → ℕ) (q : ∀ P : Pair, (Fin P.n → Fin (P.M + 1)) → Prop) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AffineRatioCover.SeparatingFormFamily P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (z : P.K), q P T → height_index_condition g P T → invariant_family_height_bound g 𝒞 →
    (∀ i, Bounded_1 g (p i)) → (∀ i, z * f i = aeval P.x (p i)) → ∀ y : Fin (P.M + 1) → ℚ, Specialises_1 P.x y →
      Exceptional_1 (E g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) ≤ m * P.projective_height_1 y + (k + 1 / (g + 1) : ℝ) * logHeight y + E g

def arithmetic_polynomial_condition_31 : Prop :=
  pair_index_condition (fun g => tower_1 3 (10 ^ 23 * (g + 1) ^ 60)) fun P T => AlgebraicIndependent ℚ (P.x ∘ T)

def homogeneous_relation_or_log_height_bound : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → Bounded_1 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
        Bounded_1 (tower_1 3 (10 ^ 26 * (g + 1) ^ 30)) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ (tower_1 3 (10 ^ 26 * (g + 1) ^ 30) : ℕ)

variable (E : ℕ → ℕ)

def number_field_polynomial_condition_36 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded_1 (2 ^ 2 ^ g) (ρ i)) → (∀ k, Bounded_1 g (p k) ∧ Bounded_1 g (q k)) →
    ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (u : κ → ℚ) (v' : σ → κ → ℚ),
      Tangent_1 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional_1 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → κ) (b : FinitePlace ℚ → σ → κ),
        (∀ w, coordinate_minor u v' (a w) ≠ 0) → (∀ w, coordinate_minor u v' (b w) ≠ 0) →
        adelic_height (coordinate_minor u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def homogeneous_relation_or_gradient_height_bound : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  Bounded_1 g Φ → ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded_1 (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + E g

def field_point_condition_2 (e : ℕ) (P : Pair) {F : Type} [Field F] (z : FieldValuedPoint P.K F) : Prop :=
  ∀ f, Quo_100 e P.x f → f ∈ z.A

variable (a : ℕ) (G : ℕ → ℕ)

def exceptional_or_field_valued_lift : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), P.M + 1 ≤ a → height_index_condition g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y → Exceptional_1 (G g) (y ∘ T) ∨
    ∃ z : FieldValuedPoint P.K F, field_point_condition_2 g P z ∧ ∀ b, P.x b ∈ z.A ∧ z.val (P.x b) = y b

def quotient_size_bounds_deriv_and_jacobian : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), height_index_condition g P T →
  (∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, Bounded_1 ((g + 1) ^ 2) R ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0) ∧
  (admissible_multi_index P T → (∀ u j, Quo_100 g P.x u → Quo_100 (G g) P.x (P.aev_100 j u)) ∧
    ∀ u, (∀ i, Quo_100 g P.x (u i)) → Quo_100 (G g) P.x (P.der_117 u))

def invariant_family_placewise_coordinate_data : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : AffineRatioCover.SeparatingFormFamily P m k f), f ≠ 0 → height_index_condition g P T → admissible_multi_index P T → invariant_family_height_bound g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K), n ≤ g ^ 3 ∧ R ≤ 2 ^ G g ∧ (∀ i, Quo_100 (G g) P.x (f i)) ∧
    0 < R ∧ (∀ a i, Quo_100 g P.x (u a i)) ∧ (∀ a, P.der_117 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), field_point_condition_2 (G g) P z →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.der_117 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (local_derivative : Fin m → InfinitePlace F → Fin n) (h_arg_5162 : Fin m → FinitePlace F → Fin n),
        PlacewiseCoordinateData k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.der_117 (u a)))
          (fun a i => z.val (u a i)) (finite_place_point_condition_1 P fun b => z.val (P.x b)) local_derivative h_arg_5162

def arithmetic_coefficient_condition_5 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), height_index_condition g P T → admissible_multi_index P T → card B ≤ g ^ 3 → (∀ β i, Quo_100 g P.x (u β i)) →
  (∀ β, P.der_117 (u β) ≠ 0) → ∀ z : FieldValuedPoint P.K ℚ, field_point_condition_2 (G g) P z →
    (Exceptional_1 (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + E g

def number_field_substitution_condition : Prop := ∀ E, arithmetic_growth_condition_5 E → number_field_polynomial_condition_36 fun g => E ((g + 1) ^ 3) + 1
def polynomial_condition_of_monotone_bounds : Prop := ∀ E G, Monotone G → number_field_polynomial_condition_1 G → number_field_polynomial_condition_36 E →
  homogeneous_relation_or_gradient_height_bound fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def polynomial_integrality_of_integral_coordinates : Prop := IntegralPolynomialCoordinates.homogeneous_mem_span_of_common_zeros → polynomial_integrality_condition_3 fun g => 2 ^ (10 * (g + 2) ^ 3)
def arithmetic_evaluation_condition : Prop := siegel_generator_iteration_bounds → IntegralMatrixWitness number_field_polynomial_condition_1 → number_field_substitution_condition → polynomial_condition_of_monotone_bounds →
  (polynomial_integrality_condition_3 fun g => 2 ^ (10 * (g + 2) ^ 3)) → local_polynomial_bound_1 → homogeneous_relation_or_log_height_bound
def homogeneous_ratio_condition : Prop := ∀ a G G', SiegelGeneratorStep a G G' → quotient_size_bounds_deriv_and_jacobian G → valuation_extension_polynomial_estimate a G → exceptional_or_field_valued_lift a G'
def arithmetic_height_property : Prop := ∀ a G G', SiegelGeneratorStep a G G' → quotient_size_bounds_deriv_and_jacobian G → invariant_family_placewise_coordinate_data G'
def coefficient_condition_of_siegel_generator_step : Prop := ∀ E a G G', SiegelGeneratorStep a G G' → quotient_size_bounds_deriv_and_jacobian G → number_field_polynomial_condition_36 E →
  arithmetic_coefficient_condition_5 (fun g => E (2 * (g + 1) ^ 4)) G'
def arithmetic_relation_condition_1 : Prop := siegel_generator_iteration_bounds → number_field_polynomial_bound_10 → arithmetic_mv_polynomial_condition_1 → IntegralMatrixWitness quotient_size_bounds_deriv_and_jacobian → IntegralMatrixWitness bounded_kernel_vector →
  polynomial_estimate_of_step_and_bounded_kernel → homogeneous_ratio_condition → arithmetic_height_property → coefficient_condition_of_siegel_generator_step → number_field_substitution_condition → local_polynomial_bound_1 →
  pair_index_condition (fun g => tower_1 3 (10 ^ 23 * (g + 1) ^ 60)) admissible_multi_index
def arithmetic_polynomial_bound_49 : Prop := number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → ∀ E q, pair_index_condition E admissible_multi_index → pair_index_condition E q

end w_arith.V.CoprimeSumHypotheses

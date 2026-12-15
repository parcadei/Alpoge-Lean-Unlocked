import P.HomogeneousRelationOrGradientHeightBou_M28860
import P.IterateUpperBound_M49271
import P.UniformArithmeticBounds_M71333
import P.AbstractBoundCondition_M16978

noncomputable section
namespace w_arith.FieldPointFunctor
open MvPolynomial NumberField Module Height w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses w_arith.AllDegreesForm_1
open w_arith.AllDegreesForm_1.height_bound_with_error
open AbcStatement_1 (ht tower_1)
open Fintype (card)

variable (E : ℕ → ℕ)

def polynomial_log_height_bound : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded_1 (2 ^ 2 ^ g) (ρ i)) → (∀ k, Bounded_1 g (p k) ∧ Bounded_1 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent_1 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional_1 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, coordinate_minor u v' (a w) ≠ 0) → (∀ w, coordinate_minor u v' (b w) ≠ 0) →
        adelic_height (coordinate_minor u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * recursive_complexity_bound (E g) F

def homogeneous_relation_or_gradient_height_bound : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  Bounded_1 g Φ → ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
    aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded_1 (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + finrank ℚ F * recursive_complexity_bound (E g) F

def local_height_error_bound (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : AbcStatement_1.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), height_index_condition g P T → admissible_multi_index P T → card B ≤ g ^ 3 → (∀ β i, Quo_100 g P.x (u β i)) →
  (∀ β, P.der_117 (u β) ≠ 0) → ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F),
    field_point_condition_2 (G g) P z → (Exceptional_1 (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * recursive_complexity_bound (E g) F

def polynomial_log_height_of_uniform_bounds : Prop := number_field_extension_condition_5 → ∀ E, uniform_arithmetic_bounds_1 E → polynomial_log_height_bound fun g => E ((g + 1) ^ 3) + 1
def polynomial_condition_of_monotone_bounds : Prop := number_field_extension_condition_5 → ∀ E G, Monotone G → number_field_polynomial_condition_1 G → polynomial_log_height_bound E →
  homogeneous_relation_or_gradient_height_bound fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def number_field_polynomial_descent : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → IntegralMatrixWitness number_field_polynomial_condition_1 → polynomial_log_height_of_uniform_bounds → polynomial_condition_of_monotone_bounds →
  (polynomial_integrality_condition_3 fun g => 2 ^ (10 * (g + 2) ^ 3)) → dual_number_arithmetic_polynomial_condition →
  ExplicitInequalities_1.bombieri_lang_height_bounds_1 fun g => tower_1 3 (10 ^ 26 * (g + 1) ^ 30)
def log_height_number_field_polynomial_condition : Prop := ∀ E a G G', SiegelGeneratorStep a G G' → quotient_size_bounds_deriv_and_jacobian G → polynomial_log_height_bound E →
  local_height_error_bound (fun g => E (2 * (g + 1) ^ 4)) G'
def log_height_number_field_polynomial_condition_1 : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → AffineRatioCover.number_field_polynomial_bound_10 → AffineRatioCover.arithmetic_mv_polynomial_condition_1 → IntegralMatrixWitness quotient_size_bounds_deriv_and_jacobian →
  IntegralMatrixWitness bounded_kernel_vector → polynomial_estimate_of_step_and_bounded_kernel → homogeneous_ratio_condition → arithmetic_height_property → log_height_number_field_polynomial_condition → polynomial_log_height_of_uniform_bounds → dual_number_arithmetic_polynomial_condition →
  ExplicitInequalities_1.multivariate_height_bound_1 fun g => tower_1 3 (10 ^ 23 * (g + 1) ^ 60)
def uniform_growth_of_height_and_specialization : Prop := number_field_extension_condition_5 → polynomial_log_height_of_uniform_bounds → dual_number_arithmetic_polynomial_condition → ExplicitInequalities_1.exponent_growth_condition_1 fun g => tower_1 3 (10 ^ 26 * (g + 1) ^ 30)

end w_arith.FieldPointFunctor

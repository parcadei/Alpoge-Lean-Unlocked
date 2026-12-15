import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1 MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] (v : k → ℝ) {s r : ℕ} (b : Fin s → k)

def absolute_value_height_condition_1 : Prop := (∀ i, v (b i) = 1) ∧ ∀ i j, i ≠ j → v (b i - b j) = 1

def prime_factors_at_chart (p : MvPolynomial (Fin s) ℤ) (i : Fin s) : k := aeval b (pderiv i p)

variable (u : Fin r → Fin s → k)

structure ValuativeRankOneBounds (p : ℕ) : Prop where
  rank : ∃ (ρ : Fin r → k) (c : Fin s × Fin s → k), (∀ a, v (p * ρ a) ≤ 1) ∧ (∀ π, v (c π) ≤ 1) ∧
    ∀ a π, v (arithmetic_function_family_of_intertwining b (u a) π - c π * ρ a) ≤ 1
  coord : ∀ a i, v (p * u a i) ≤ v (b i)
  unit : ∀ a i, v (b i) = 1 → v (p * u a i) < 1
  ratio : ∀ a i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
    v (p * (arithmetic_function_family_of_intertwining b (u a) (i, j) - arithmetic_function_family_of_intertwining b (u a) (i, l))) < 1

def has_negligible_height (η : ℝ) : Prop := ∀ a, (∀ i, v (u a i / b i) ≤ Real.exp η) ∧ ∀ π, v (arithmetic_function_family_of_intertwining b (u a) π) ≤ Real.exp η

end

section

variable (F : Type) [Field F] [Algebra F base_field] {s r : ℕ} (b : Fin s → base_field)

structure FieldPointFunctor : Prop where
  inj : Function.Injective b
  ne : ∀ i, b i ≠ 0
  der_100 : ∀ (γ : base_field ≃ₐ[F] base_field) i, ∃ j, γ (b i) = b j

structure EquivariantHeightBounds (u : Fin r → Fin s → base_field) (η : ℝ) : Prop where
  modular_action_equivariance : ∀ (γ : base_field ≃ₐ[F] base_field) i j, γ (b i) = b j → ∀ a, γ (u a i) = u a j
  inf : ∀ σ : base_field →+* ℂ, has_negligible_height (fun a => ‖σ a‖) b u η
  fin : ∀ v : AbsoluteValue base_field ℝ, IsNonarchimedean v → ∀ p : ℕ, p.Prime → v p < 1 → ValuativeRankOneBounds v b u p

end

def MatrixSplittingConditions : Prop := ∀ d s : ℕ, ∃ D : ℕ, number_field_descent fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → base_field, FieldPointFunctor F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E base_field), finrank ℚ E ≤ D ∧ GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E ∧
    (∀ i, GeneratedFunctionAlgebra E (b i)) ∧ ∀ γ : base_field ≃ₐ[F] base_field, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)
def adjoint_spectral_of_integral_extension : Prop := AbsoluteValueExtensionLaws → MatrixSplittingConditions

def witt_growth_condition : Prop := ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  ∀ b : Fin n → base_field, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ prime_factors_at_chart b q' ≠ 0
def number_field_absolute_value_law : Prop := witt_growth_condition

def uniform_derivation_property : Prop := ∀ (k : Type) [Field k] (s : ℕ),
  (∀ (n : ℕ) (g : Fin n → Fin s → k), LinearIndependent k g → ∃ (r : ℕ) (T : Fin r → Fin s), Function.Injective T ∧
    n + r = s ∧ ∀ y : Fin s → k, y ≠ 0 → (∀ i ∉ Set.range T, y i = 0) →
      LinearIndependent k (Fin.cons y g : Fin (n + 1) → Fin s → k)) ∧
  ∀ (r r' : ℕ) (u : Fin r' → Fin s → k) (T : Fin r → Fin s), (LinearIndependent k fun t a => u a (T t)) →
    ∃ σ : Fin r → Fin r', LinearIndependent k fun a => u (σ a)
def local_norm_condition : Prop := uniform_derivation_property

def laurent_order_condition_2 : Prop := ∀ (v : AbsoluteValue base_field ℝ) (s r : ℕ) (b : Fin s → base_field) (u : Fin r → Fin s → base_field),
  (∀ η, 0 ≤ η → has_negligible_height v b u η → coordinate_pow_mem_of_homogeneous_system v b u r ≤ r * (r + η)) ∧
  (∀ η, 0 ≤ η → (∀ a π, v (arithmetic_function_family_of_intertwining b (u a) π) ≤ Real.exp η) → coordinate_pow_mem_of_homogeneous_system v b u 1 ≤ η) ∧
  (IsNonarchimedean v → ∀ p : ℕ, p ≠ 0 → ValuativeRankOneBounds v b u p →
    coordinate_pow_mem_of_homogeneous_system v b u r ≤ coordinate_pow_mem_of_homogeneous_system v b u 1 ∧ ∀ a π, v (p * arithmetic_function_family_of_intertwining b (u a) π) ≤ 1)
def rank_one_absolute_value_normalization : Prop := laurent_order_condition_2

def finite_place_frame_entry_bound : Prop := number_field_descent fun F _ _ _ => ∀ (P : FinitePlaceParameters F) (s r : ℕ) (b : Fin s → base_field)
  (u : Fin r → Fin s → base_field) (η : ℝ) (v : AbsoluteValue base_field ℝ) (l : FinitePlace F), FieldPointFunctor F b → EquivariantHeightBounds F b u η →
    UniformSectionFrameBounds v l → absolute_value_height_condition_1 v b → ∀ a i, v (u a i) ≤ v (up (P.π l / P.p l))
def global_norm_condition : Prop := AbsoluteValueExtensionLaws → finite_place_frame_entry_bound

def arithmetic_norm_condition_1 : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ number_field_descent fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → base_field,
  FieldPointFunctor F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, UniformSectionFrameBounds v l → absolute_value_height_condition_1 v b
def number_field_absolute_value_condition_7 : Prop := AbsoluteValueExtensionLaws → MatrixSplittingConditions → arithmetic_norm_condition_1

def place_norm_bound_1 : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ number_field_descent fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → base_field) (r : ℕ) (u : Fin r → Fin s → base_field) (η : ℝ), 0 ≤ η → FieldPointFunctor F b → EquivariantHeightBounds F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + algebraic_dependence_over_tower F + 1)
def norm_extension_condition : Prop := AbsoluteValueExtensionLaws → finite_place_frame_entry_bound → arithmetic_norm_condition_1 → place_norm_bound_1

structure SpectralCoordinateHypotheses : Prop where
  split : MatrixSplittingConditions
  frobenius_lift_approximation : witt_growth_condition
  coords : uniform_derivation_property
  pole : laurent_order_condition_2
  unit : finite_place_frame_entry_bound
  reduction_of_canonical_height_hypotheses : arithmetic_norm_condition_1
  height : place_norm_bound_1

end w_arith.ValuedFieldExtensions_5.valued_extension_condition

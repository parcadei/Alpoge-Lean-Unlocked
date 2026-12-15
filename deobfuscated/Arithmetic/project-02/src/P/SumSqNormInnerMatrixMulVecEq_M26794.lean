import P.GaloisEquivariantPlaneData_M89478

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

def number_field_descent (p : ∀ (F : Type) [Field F] [NumberField F] [Algebra F base_field], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F base_field], p F

section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

def sum_sq_norm_inner_matrix_mul_vec_eq (l : FinitePlace F) : ℝ := Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)

variable (F) in
def algebraic_dependence_over_tower : ℝ := Real.log |(discr F : ℝ)|

variable (F) in
structure FinitePlaceParameters where
  p : FinitePlace F → ℕ
  π : FinitePlace F → F
  prime : ∀ l, (p l).Prime
  lt : ∀ l : FinitePlace F, l (p l) < 1
  le : ∀ l, Real.log (p l) ≤ sum_sq_norm_inner_matrix_mul_vec_eq l
  size : ∀ l : FinitePlace F, l (π l) = Real.exp (-sum_sq_norm_inner_matrix_mul_vec_eq l)
  top : ∀ (l : FinitePlace F) (a : F), l a < 1 → l a ≤ l (π l)

def FinitePlaceParameters.exists_integral_tuple_nonvanishing (P : FinitePlaceParameters F) (l : FinitePlace F) : ℝ := Real.log (l (P.π l / P.p l))

variable [Algebra F base_field] [Algebra E base_field]

def UniformSectionFrameBounds (v : AbsoluteValue base_field ℝ) (l : FinitePlace F) : Prop :=
  IsNonarchimedean v ∧ ∃ t : ℝ, 0 < t ∧ ∀ a : F, v (up a) = l a ^ t

structure Std (T : Ext E) : Prop where
  inf : ∀ v, ∃ σ : base_field →+* ℂ, ∀ a, T.inf v a = ‖σ a‖
  fin : ∀ v, IsNonarchimedean (T.fin v)

variable (F) in
structure rooted_direction_relation (T : Ext E) where
  inf : InfinitePlace E → InfinitePlace F
  fin : FinitePlace E → FinitePlace F
  t : FinitePlace E → ℝ
  pos : ∀ v, 1 ≤ t v
  inf_eq : ∀ v (a : F), T.inf v (up a) = inf v a
  exists_finite_homogeneous_equations : ∀ v (a : F), T.fin v (up a) = fin v a ^ t v
  fibre : ∀ l, {v | fin v = l}.Finite
  infinite_place_test : ∀ φ : InfinitePlace F → ℝ,
    finrank ℚ F * ∑ v, v.mult * φ (inf v) = finrank ℚ E * ∑ l, l.mult * φ l
  finite_place_fiber_formula : ∀ φ : FinitePlace F → ℝ, (Function.support φ).Finite →
    finrank ℚ F * ∑ᶠ v, t v * φ (fin v) = finrank ℚ E * ∑ᶠ l, φ l

end

def place_estimate_condition : Prop := number_field_descent fun E _ _ _ => ∃ T : Ext E, Std T
def place_estimate_1 : Prop := place_estimate_condition

def absolute_value_valuation_compatibility : Prop := number_field_descent fun F _ _ _ => ∀ v : AbsoluteValue base_field ℝ, IsNonarchimedean v →
  (∃ n : ℕ, n ≠ 0 ∧ v n < 1) → ∃ l : FinitePlace F, UniformSectionFrameBounds v l
def absolute_value_valuation_agreement : Prop := absolute_value_valuation_compatibility

def LocalPeriodChart : Prop := number_field_descent fun F _ _ _ => ∀ v (l : FinitePlace F), UniformSectionFrameBounds v l →
  ∃ v' : AbsoluteValue base_field ℝ, (∀ a : F, v' (up a) = l a) ∧ ∀ a, v' a ≤ 1 ↔ v a ≤ 1
def compatible_ring_elements : Prop := LocalPeriodChart

def Int_103 : Prop := number_field_descent fun E _ _ _ =>
  (∀ (T : Ext E) (φ : InfinitePlace E → ℝ) (ψ : FinitePlace E → ℝ), ∃ y : AbsoluteValue base_field ℝ → ℝ,
    (∀ v, y (T.inf v) = φ v) ∧ ∀ v, y (T.fin v) = ψ v) ∧
  (∀ Z : Finset base_field, ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra E' base_field),
    GeneratedFunctionAlgebra E ≤ GeneratedFunctionAlgebra E' ∧ ∀ a ∈ Z, GeneratedFunctionAlgebra E' a) ∧
  (∀ a : base_field, (∀ γ : base_field ≃ₐ[E] base_field, γ a = a) → GeneratedFunctionAlgebra E a) ∧ 0 ≤ algebraic_dependence_over_tower E ∧
  ∀ n : ℕ, n ≠ 0 → (Function.support fun v : FinitePlace E => Real.log (v n)).Finite ∧
    ∑ᶠ v : FinitePlace E, Real.log (v n) = -(finrank ℚ E * Real.log n)
def absolute_height_comparison : Prop := Int_103

def absolute_value_condition_50 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (φ : InfinitePlace F → ℝ),
    ∑ v : InfinitePlace E, v.mult * φ (v.comap (algebraMap F E)) = finrank F E * ∑ l, l.mult * φ l
def factorial_number_field_height_bound : Prop := absolute_value_condition_50

def absolute_value_bound_26 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  ∃ (f : FinitePlace E → FinitePlace F) (t : FinitePlace E → ℕ), (∀ v, 0 < t v) ∧
    (∀ v (a : F), v (algebraMap F E a) = f v a ^ t v) ∧
    ∀ l, ∃ S : Finset (FinitePlace E), (∀ v, v ∈ S ↔ f v = l) ∧ ∑ v ∈ S, t v = finrank F E
def finite_place_restriction_1 : Prop := absolute_value_bound_26

def factorial_absolute_height_condition : Prop := number_field_descent fun F _ _ _ => number_field_descent fun E _ _ _ => ∀ T : Ext E, GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E →
  Nonempty (rooted_direction_relation F T)
def factorial_absolute_height_bound : Prop := absolute_value_condition_50 → absolute_value_bound_26 → factorial_absolute_height_condition

def log_height_finrank_scaling : Prop := number_field_descent fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E),
  Height.logHeight a = finrank ℚ E * height_1 fun i => up (a i)
def factorial_number_field_height_condition : Prop := absolute_value_condition_50 → absolute_value_bound_26 → log_height_finrank_scaling

def evaluation_log_height_sum : Prop := number_field_descent fun E _ _ _ => ∀ (T : Ext E) (ι : Type) [Finite ι] (a : ι → base_field),
  (∀ i, GeneratedFunctionAlgebra E (a i)) → (a ≠ 0 → (Function.support fun v => Real.log (⨆ i, T.fin v (a i))).Finite ∧
    T.lie_word_functional_of_graph_condition (fun v => Real.log (⨆ i, v (a i))) = finrank ℚ E * height_1 a) ∧
  (Function.support fun v => Real.log (max 1 (⨆ i, T.fin v (a i)))).Finite ∧
    T.lie_word_functional_of_graph_condition (fun v => Real.log (max 1 (⨆ i, v (a i)))) = finrank ℚ E * ht a
def factorial_absolute_height_hypothesis : Prop := log_height_finrank_scaling → evaluation_log_height_sum

def tuple_height_mono_and_coordinate_bound : Prop := (∀ (ι κ : Type) [Finite ι] [Finite κ] (a : ι → base_field) (a' : κ → base_field),
  (∀ j, a' j = 0 ∨ a' j = 1 ∨ ∃ i, a' j = a i) → 0 ≤ ht a' ∧ ht a' ≤ ht a) ∧
  number_field_descent fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E) (i : ι),
    Height.logHeight₁ (a i) ≤ finrank ℚ E * ht fun i => up (a i)
def factorial_local_absolute_value_bound : Prop := Int_103 → log_height_finrank_scaling → tuple_height_mono_and_coordinate_bound

def finite_place_parameters_nonempty : Prop := ∀ (F : Type) [Field F] [NumberField F], Nonempty (FinitePlaceParameters F)
def factorial_global_absolute_value_bound : Prop := finite_place_parameters_nonempty

def place_compatibility : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlaceParameters F),
  (Function.support P.exists_integral_tuple_nonvanishing).Finite ∧ ∑ᶠ l, P.exists_integral_tuple_nonvanishing l ≤ algebraic_dependence_over_tower F
def archimedean_height_bound_3 : Prop := place_compatibility

def finite_place_height_bound_1 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (algebraic_dependence_over_tower F + 1))
def product_formula_condition : Prop := finite_place_height_bound_1

def WeightedFiberEstimate : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (algebraic_dependence_over_tower F + 1))
def absolute_height_hypothesis_1 : Prop := finite_place_height_bound_1 → WeightedFiberEstimate

def CompatibleCoordinateModel : Prop := ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ number_field_descent fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + sum_sq_norm_inner_matrix_mul_vec_eq l) + algebraic_dependence_over_tower F + 1)
def arithmetic_norm_condition : Prop := Int_103 → log_height_finrank_scaling → finite_place_parameters_nonempty → WeightedFiberEstimate → CompatibleCoordinateModel

def Flat : Prop := number_field_descent fun F _ _ _ => ∀ v (l : FinitePlace F), UniformSectionFrameBounds v l → ∀ (ι : Type) [Finite ι]
  (x : ι → base_field), (∀ i, v (x i) ≤ 1) → ∃ (n : ℕ) (β : Fin n → base_field) (z : Fin n → ι → F), LinearIndependent F β ∧
    (∀ j, v (β j) ≤ 1 ∧ ∀ i, l (z j i) ≤ 1) ∧ ∀ i, x i = ∑ j, β j * up (z j i)
def factorial_height_growth_condition : Prop := Flat

structure AbsoluteValueExtensionLaws : Prop where
  ext : place_estimate_condition
  restrict : absolute_value_valuation_compatibility
  root : LocalPeriodChart
  plain : Int_103
  below : factorial_absolute_height_condition
  rel : log_height_finrank_scaling
  sum : evaluation_log_height_sum
  part : tuple_height_mono_and_coordinate_bound
  finite_place_sum_bound : finite_place_parameters_nonempty
  abelian_height_galois_bound : place_compatibility
  patch : CompatibleCoordinateModel
  flat : Flat

end w_arith.ValuedFieldExtensions_5.valued_extension_condition

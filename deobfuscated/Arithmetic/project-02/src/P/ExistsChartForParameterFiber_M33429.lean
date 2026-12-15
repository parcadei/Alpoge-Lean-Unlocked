module
public import P.Closed_M69270
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

structure PointedFieldExtension (k : Type) [Field k] [NumberField k] (r : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  [algebra : Algebra k K]
  ξ : Fin (r + 1) → K
  o : Fin (r + 1)
  one : ξ o = 1
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation ℚ K K)
attribute [instance] PointedFieldExtension.field PointedFieldExtension.charZero PointedFieldExtension.algebra

namespace PointedFieldExtension
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PointedFieldExtension k r)
def field_valued_point_coordinate_condition (G : Finset Z.K) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : w_arith.V.FieldValuedPoint Z.K F) : Prop :=
  z Z.o ≠ 0 ∧ (∀ g ∈ G, g ∈ φ.A) ∧ (∀ l, Z.ξ l ∈ φ.A ∧ φ.val (Z.ξ l) = z l / z Z.o) ∧
    ∀ c : k, algebraMap k Z.K c ∈ φ.A ∧ φ.val (algebraMap k Z.K c) = algebraMap k F c
def exists_chart_for_parameter_fiber (b : Fin (r + 1)) : Subalgebra k Z.K := Algebra.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b)
def prime_factors_at_chart (u : Z.K) : Fin Z.n → Z.K := fun i => Z.D i u
def exists_lift_of_reduction (b : Fin (r + 1)) : Submodule (Z.exists_chart_for_parameter_fiber b) (Fin Z.n → Z.K) := Submodule.span _ (Z.prime_factors_at_chart '' Z.exists_chart_for_parameter_fiber b)
def chart_coordinate_submodule (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Submodule (Z.exists_chart_for_parameter_fiber b) (Fin Z.n → Z.K) :=
  Z.exists_lift_of_reduction b ⊔ Submodule.span _ {(t / Z.ξ b ^ e)⁻¹ • Z.prime_factors_at_chart (t / Z.ξ b ^ e)}
def local_parameter_condition (t : Z.K) (e κ : ℕ) (f : Z.K) : Prop := ∀ b, Z.ξ b ≠ 0 → f / Z.ξ b ^ κ ∈ Submodule.span (Z.exists_chart_for_parameter_fiber b)
  {y | ∃ M : Matrix (Fin Z.n) (Fin Z.n) Z.K, (∀ i, M i ∈ Z.chart_coordinate_submodule t e b) ∧ y = M.det}
variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
def gram_form_eq_quadratic_of_sum (ω : HomogeneousMatrixFamily ρ) (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) : Z.K := ∑ l, aeval Z.ξ (ω.c a Z.o l) * δ (Z.ξ l)
def row_100 {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (I : Fin Z.n → Fin g) : Z.K := (Matrix.of fun i => w (I i)).det
end PointedFieldExtension

def relative_degree_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ)
  (P : ℝ → ∀ (F : Type) [Field F] [Algebra k F], (Fin (r + 1) → F) → Prop),
  (∀ C C' (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), C ≤ C' → P C F z → P C' F z) →
  (∀ Z : PointedFieldExtension k r, ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : w_arith.V.FieldValuedPoint Z.K F), Z.field_valued_point_coordinate_condition G z φ → P C F z) →
  ∃ C, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → P C F z
def relative_height_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : PointedFieldExtension k r)
  (s : MvPolynomial (Fin (r + 1)) k) (e κ : ℕ), s.IsHomogeneous e → aeval Z.ξ s ≠ 0 → ∀ (τ : Type) [Fintype τ] (f : τ → Z.K),
  (∀ i, Z.local_parameter_condition (aeval Z.ξ s) e κ (f i)) → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : Finset Z.K) (C : ℝ),
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ (z : Fin (r + 1) → F) (φ : w_arith.V.FieldValuedPoint Z.K F), Z.field_valued_point_coordinate_condition G z φ →
      logHeight (fun i => φ.val (f i)) ≤ tuple_height_weight z (aeval z s) e + (κ + ε) * logHeight z + C * (1 + Real.log |(discr F : ℝ)|)
def homogeneous_form_span_and_bracket : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : HomogeneousMatrixFamily ρ) (Z : PointedFieldExtension k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  (∀ a b, Z.ξ b ≠ 0 → (fun i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) ∈ Z.exists_lift_of_reduction b) ∧
  Submodule.span Z.K (Set.range fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) = ⊤ ∧
  (ω.Closed_1 → ∀ a δ δ', δ (Z.gram_form_eq_quadratic_of_sum ω a δ') - δ' (Z.gram_form_eq_quadratic_of_sum ω a δ) = Z.gram_form_eq_quadratic_of_sum ω a ⁅δ, δ'⁆)
def theta_matrix_log_height_comparison : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : PointedFieldExtension k r), 0 < Z.n →
  ∀ (g : ℕ) (w : Fin g → Fin Z.n → Z.K), (∀ a b, Z.ξ b ≠ 0 → w a ∈ Z.exists_lift_of_reduction b) → Submodule.span Z.K (Set.range w) = ⊤ →
  ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), 0 < e → s.IsHomogeneous e → aeval Z.ξ s ≠ 0 →
  ∃ (N : ℕ) (f : Fin N → Z.K) (G : Finset Z.K) (c C : ℝ), 0 < c ∧ (∀ i, Z.local_parameter_condition (aeval Z.ξ s) e 1 (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : w_arith.V.FieldValuedPoint Z.K F), Z.field_valued_point_coordinate_condition G z φ →
      (1 + c) * logHeight z ≤ logHeight (fun i => φ.val (f i)) + C * finrank ℚ F
def valuation_height_condition_1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : PointedFieldExtension k r) (τ : Type) [Fintype τ]
  (f : τ → Z.K) (i₀ : τ), f i₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i => f i / f i₀)) (Z.ξ l)) →
  ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : w_arith.V.FieldValuedPoint Z.K F), Z.field_valued_point_coordinate_condition G z φ →
    logHeight z ≤ C * (logHeight (fun i => φ.val (f i)) + finrank ℚ F)
def point_satisfies_system {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : HomogeneousMatrixFamily ρ) (Z : PointedFieldExtension k r) : Prop := ∃ E : IntermediateField k Z.K, 0 < finrank Z.K Ω[Z.K⁄E] ∧
  finrank E (Submodule.span E (Set.range fun a =>
    ∑ l, aeval Z.ξ (ω.c a Z.o l) • KaehlerDifferential.D E Z.K (Z.ξ l))) ≤ finrank Z.K Ω[Z.K⁄E]
def intermediate_field_condition_85 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : HomogeneousMatrixFamily ρ), ω.Closed_1 → ∀ Z : PointedFieldExtension k r,
  (∀ i, aeval Z.ξ (ρ i) = 0) → let f := Z.row_100 fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i); ∀ I₀, f I₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I => f I / f I₀)) (Z.ξ l)) ∨ point_satisfies_system ω Z
def number_field_comparison_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : HomogeneousMatrixFamily ρ) (Z : PointedFieldExtension k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  point_satisfies_system ω Z → ∃ G : Finset Z.K, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : w_arith.V.FieldValuedPoint Z.K F), Z.field_valued_point_coordinate_condition G z φ →
    ω.dyadic_derivation_condition fun l => algebraMap F (AlgebraicClosure F) (z l)
def intermediate_field_height_condition_11 : Prop := relative_degree_condition → relative_height_condition → homogeneous_form_span_and_bracket → theta_matrix_log_height_comparison → valuation_height_condition_1 → log_height_le_weight_discr_of_aeval_ne_zero
def intermediate_field_degree_condition_2 : Prop := relative_degree_condition → relative_height_condition → homogeneous_form_span_and_bracket → valuation_height_condition_1 → intermediate_field_condition_85 →
  number_field_comparison_condition → log_height_discr_bound_of_closed_family
end Corollaries_1.GeneratedCotangent_1

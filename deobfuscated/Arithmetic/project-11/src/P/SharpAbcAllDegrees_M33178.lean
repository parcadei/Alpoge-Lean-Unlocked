import P.HomogeneousOppositeMap_M17856
import P.Tower_M26075
import P.CoeffMonicCompletion_M64673
import P.LogHeightLeRankMulLog_M05812

section

open scoped BigOperators
noncomputable section

def AbcStatement_1.polynomial_specialization_condition_8 : Prop := ∀ d n : ℕ,
  SharpInequalityAt_1 d (1 / (n + 1)) (tower_1 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open MvPolynomial NumberField

def padic_coordinate_eval {X b s r d : ℕ} {a : Fin d → ℚ} (S : IntegralPolynomialModel.RationalShadowApproximation X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def has_algebraic_relation : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : IntegralPolynomialModel.RationalShadowApproximation X b s r a), 2 ≤ X →
    r ≤ b →
  ∃ S' : IntegralPolynomialModel.RationalShadowApproximation X ((b + 2) ^ 3) s r a, S'.exists_embedding_tensor_retraction = S.exists_embedding_tensor_retraction ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.exists_embedding_tensor_retraction).toRingHom (padic_coordinate_eval S' i) ≠ 0

def arithmetic_elimination_condition : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
    (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 → ∃ η : PowerSeries L, G.eval η = 0 ∧
        PowerSeries.constantCoeff η = y

def arithmetic_coefficient_bound : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ IntegralPolynomialModel.bounded_integral_polynomial X b (G i)) →
    IntegralPolynomialModel.projective_point_field_condition X b P → ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧
      IntegralPolynomialModel.bounded_integral_polynomial X ((b + 2) ^ 16 ^ (r + 1)) R ∧ ∀ (A : Type) [CommRing A] (t : Fin s → A)
        (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
            R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def has_polynomial_witness : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (P : MvPolynomial (Fin d) ℤ), Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e →
    ExplicitBounds_1.coefficient_height P ≤ X ^ b → Height.logHeight₁ (aeval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) P) ≤
        e * d ^ 2 * (AbcStatement_1.ht x₀ + 1) + b * Real.log X

def s_integer_polynomial_condition : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ)
  (V : Matrix σ ι' ℚ) (G G' : ℝ), G' ≤ G → matrix_coordinate_bound (x ∘ f) (V.submatrix id f) G →
      matrix_coordinate_bound x V G'

def shadow_coefficient {X b s r d : ℕ} {a : Fin d → ℚ} (S : IntegralPolynomialModel.RationalShadowApproximation X b s r a) (w : Fin s → Fin r
    → ℚ)
    (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def rational_shadow_condition {X b s r d : ℕ} {a : Fin d → ℚ} (S : IntegralPolynomialModel.RationalShadowApproximation X b s r a) (w : Fin s → Fin r → ℚ) :
    Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.exists_embedding_tensor_retraction).toRingHom (padic_coordinate_eval S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.exists_embedding_tensor_retraction).toRingHom (padic_coordinate_eval S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.exists_embedding_tensor_retraction (pderiv c P) * padic_coordinate_eval S i ^ k) = 0

def field_bound_condition : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : IntegralPolynomialModel.RationalShadowApproximation X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → rational_shadow_condition S w →
    (∀ i, IntegralPolynomialModel.projective_point_field_condition 2 c (ξ i)) → IntegralPolynomialModel.bounded_field_coordinates X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d +
        1)) S.exists_embedding_tensor_retraction ∨
        rational_direction_condition ξ a (Matrix.of (shadow_coefficient S w))

def bounded_polynomial_coordinates_and_derivatives : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : IntegralPolynomialModel.RationalShadowApproximation X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → rational_shadow_condition S w →
      (∀ i, IntegralPolynomialModel.projective_point_field_condition 2 c (ξ i)) →
  (∀ i, S.exists_embedding_tensor_retraction i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ)
      (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'),
        0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, IntegralPolynomialModel.projective_point_field_condition X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧
        aeval x (NumberFieldPolynomials_7.FiltrationBreakpoints.complement_jacobian ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    HomogeneousOppositeMap ρ x V ∧ (∀ i, x (.inl i) = S.exists_embedding_tensor_retraction i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l,
        aeval a (pderiv l (ξ i)) * shadow_coefficient S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ ExplicitBounds_1.coefficient_height P ≤ X ^ (c + 3 * b + 1) ∧
        x l = aeval a P

def adjusted_degree_complexity_bound (d n L : ℕ) : ℕ := polynomial_degree_bound_3 (degree_cutoff d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def SiegelGeneratorStep : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : IntegralPolynomialModel.RationalShadowApproximation X (2 ^ 2 ^ L) s r (IntegralPolynomialModel.projective_coefficient_polynomial d x₀)), Module.finrank ℚ F = d → x₀ ≠
      0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → AbcStatement_1.ht x₀ / (n + 2) ≤
      AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L : ℕ) * Real.log X ≤ AbcStatement_1.ht x₀ →
  IntegralPolynomialModel.tuple_height_bound_1 (2 ^ 2 ^ adjusted_degree_complexity_bound d n L) m (AbcStatement_1.ht x₀) S.exists_embedding_tensor_retraction

def arithmetic_polynomial_bound_24 : Prop := arithmetic_elimination_condition → arithmetic_coefficient_bound → field_bound_condition
def cone_tangent_specialization_condition : Prop := has_algebraic_relation → field_bound_condition → bounded_polynomial_coordinates_and_derivatives → has_polynomial_witness → s_integer_polynomial_condition → bounded_directional_polynomial_tests →
    arithmetic_polynomial_condition_107 → SiegelGeneratorStep

def recursive_complexity_bound (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => IntegralPolynomialModel.number_field_integrality_bound (2 ^ 2 ^ L)
  | s + 1, L => (4 * recursive_complexity_bound d n s (adjusted_degree_complexity_bound d n L + 6) + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L

def sharp_abc_all_degrees (d n : ℕ) : ℕ := recursive_complexity_bound d n d (d + n + 2)

def number_field_height_bound_condition : Prop := IntegralPolynomialModel.is_number_ring_bound IntegralPolynomialModel.is_number_ring_bound.integral_extension_bound_5 →
    IntegralPolynomialModel.growth_function_condition_1 IntegralPolynomialModel.number_field_integrality_bound →
  IntegralPolynomialModel.shadow_and_coordinate_bounds_mono → SiegelGeneratorStep → ∀ d n : ℕ, AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (sharp_abc_all_degrees d n)

def sharp_abc_number_field_polynomial_condition : Prop := ∀ d n : ℕ,
  sharp_abc_all_degrees d n ≤ AbcStatement_1.tower_1 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2

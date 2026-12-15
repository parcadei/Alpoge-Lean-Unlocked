import P.ValuationPowDegreeLeOfTotalDegreeLe_M93737

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical
open Polynomial

def CartierDivisor.divisor_degree_1 {k F : Type} [Field k] [Field F] [Algebra k F] (D : CartierDivisor k F) : ℤ :=
  D.sum fun _ n => max 0 (-n)

def SemilinearFieldEquiv.restrict_scalar_automorphism {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] (σ : E ≃ₐ[F] E) : SemilinearFieldEquiv k E E where
  σ := σ.toRingEquiv
  τ := RingEquiv.refl k
  comm c := by
    simp only [AlgEquiv.coe_ringEquiv, RingEquiv.refl_apply]
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]

def field_base_change_condition_1 (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F']
    [IsScalarTower k F F'] : Prop :=
  IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ ∧
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))

def intermediate_field_polynomial_condition_52 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place_1 k F) (a b : F), a ≠ 0 → b ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (a * b) = P.valuation_pow_degree_le_of_total_degree_le a + P.valuation_pow_degree_le_of_total_degree_le b

def place_level_closed_under_add : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place_1 k F) (n : ℤ) (a b : F), P.finrank_le_sum_local_contributions n a → P.finrank_le_sum_local_contributions n b → P.finrank_le_sum_local_contributions n (a + b)

def place_order_of_nonzero_constant_eq_zero : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place_1 k F) (c : k), c ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (algebraMap k F c) = 0

def intermediate_field_polynomial_principle : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place_1 k F) (a : F), a ∈ P.R ↔ P.finrank_le_sum_local_contributions 0 a

def polynomial_extension_condition_13 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place_1 k F), ∃ z : F, P.valuation_pow_degree_le_of_total_degree_le z = 1

def intermediate_polynomial_condition_4 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place_1 k F) (a : F), P.finrank_le_sum_local_contributions 0 a → P.finrank_le_sum_local_contributions 1 (a - algebraMap k F (P.val a))

def finite_place_support : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (a : F), a ≠ 0 → {P : Place_1 k F | P.valuation_pow_degree_le_of_total_degree_le a ≠ 0}.Finite

def principal_divisor_degree_eq_zero : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (a : F), a ≠ 0 → (hol_100 k a).finrank_adjoin_le_card_of_galois_labels = 0

def constant_of_place_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (a : F), (∀ P : Place_1 k F, P.finrank_le_sum_local_contributions 0 a) → ∃ c : k, a = algebraMap k F c

def curve_function_field_infinite_places : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F],
  Infinite (Place_1 k F)

def intermediate_field_polynomial_condition_13 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) →
    FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
    (hol_100 k x).divisor_degree_1 = (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def frame_nonempty_of_pos : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) → ∃ D : Derivation k F F, D x = 1

def interpolation_polynomial_extension_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (D D' : Derivation k F F) (x : F), D x = 1 → D' = D' x • D

def polynomial_extension_condition_10 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : CartierDivisor k F), FiniteDimensional k (galois_double_theta_translate k E)

def intermediate_field_polynomial_property : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : CartierDivisor k F) (f : F), f ∈ galois_double_theta_translate k E ↔ ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(E P)) f

def simple_extension_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (E : CartierDivisor k F),
    (Module.finrank k (galois_double_theta_translate k E) : ℤ) - Module.finrank k (galois_double_theta_translate k (Φ.K - E)) = E.finrank_adjoin_le_card_of_galois_labels + 1 - prime_matrix_condition_of_siegel_geometry k F

def polynomial_shift_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F), Φ.K.finrank_adjoin_le_card_of_galois_labels = 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2

def rat_func_curve_field_with_zero_invariant : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  IsCurveFunctionField k (RatFunc k) ∧ prime_matrix_condition_of_siegel_geometry k (RatFunc k) = 0

def field_polynomial_property_1 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  (∀ P : Place_1 k (RatFunc k),
    (∃ a : k, P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∨ P.valuation_pow_degree_le_of_total_degree_le RatFunc.X = -1) ∧
  (∀ a : k, ∃! P : Place_1 k (RatFunc k), P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∧
  (∃! P : Place_1 k (RatFunc k), P.valuation_pow_degree_le_of_total_degree_le RatFunc.X = -1)

def field_polynomial_condition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place_1 k F) (z : F), P.valuation_pow_degree_le_of_total_degree_le z = 1 →
    ∃ φ : F →ₐ[k] LaurentSeries k, (∀ f, φ f = P.exists_dual_tangent_expansion z f) ∧
      φ z = HahnSeries.single (1 : ℤ) (1 : k)

def interpolation_intermediate_polynomial_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place_1 k F) (z f : F), P.valuation_pow_degree_le_of_total_degree_le z = 1 → f ≠ 0 →
    (∀ i < P.valuation_pow_degree_le_of_total_degree_le f, P.exists_nonzero_coeff_expansion z i f = 0) ∧ P.exists_nonzero_coeff_expansion z (P.valuation_pow_degree_le_of_total_degree_le f) f ≠ 0

def polynomial_condition_over_intermediate_field : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place_1 k F) (z f g : F) (m N : ℤ) (c : ℤ → k), P.valuation_pow_degree_le_of_total_degree_le z = 1 → P.finrank_le_sum_local_contributions 0 g → m ≤ N →
    f = (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g →
    (∀ i < m, P.exists_nonzero_coeff_expansion z i f = 0) ∧ ∀ i ∈ Finset.Ico m N, P.exists_nonzero_coeff_expansion z i f = c i

def extension_polynomial_criterion : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place_1 k F) (z : F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    P.valuation_pow_degree_le_of_total_degree_le z = 1 → (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ((∀ f ∈ P.R, a f ∈ P.R) ↔ a z ∈ P.R) ∧
    ∀ (f : F) (i : ℤ), P.exists_nonzero_coeff_expansion z i (a f) = b (P.exists_nonzero_coeff_expansion z i f) +
      ∑ j ∈ Finset.Icc (P.valuation_pow_degree_le_of_total_degree_le (a z)) (i + 1 - P.valuation_pow_degree_le_of_total_degree_le f),
        P.exists_nonzero_coeff_expansion z j (a z) * ((i - j + 1 : ℤ) : k) * P.exists_nonzero_coeff_expansion z (i - j + 1) f

def residue_coeff_independent_of_uniformizer : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place_1 k F) (z z' f : F), P.valuation_pow_degree_le_of_total_degree_le z = 1 → P.valuation_pow_degree_le_of_total_degree_le z' = 1 →
    P.exists_nonzero_coeff_expansion z (-1) (f / Φ.D z) = P.exists_nonzero_coeff_expansion z' (-1) (f / Φ.D z')

def polynomial_extension_condition_31 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ Ψ : Frame k F) (P : Place_1 k F) (f : F), Φ.exists_residue_specialization P f = Ψ.exists_residue_specialization P (f * Ψ.D Φ.x)

def finite_support_and_sum_residues_eq_zero : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (f : F), ∃ S : Finset (Place_1 k F),
    (∀ P ∉ S, Φ.exists_residue_specialization P f = 0) ∧ ∑ P ∈ S, Φ.exists_residue_specialization P f = 0

def polynomial_generator_bound_1 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place_1 k F) (g : F), g ≠ 0 → Φ.exists_residue_specialization P (Φ.D g / g) = (P.valuation_pow_degree_le_of_total_degree_le g : k)

def dedekind_arithmetic_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (E : CartierDivisor k F) (S : Finset (Place_1 k F)) (h : Place_1 k F → F),
    (∃ f : F, (∀ P ∈ S, P.finrank_le_sum_local_contributions (-(E P)) (f - h P)) ∧ ∀ P ∉ S, P.finrank_le_sum_local_contributions (-(E P)) f) ↔
      ∀ q ∈ Φ.R 1 (-E), ∑ P ∈ S, Φ.exists_residue_specialization P (h P * q) = 0

def intermediate_polynomial_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (S : Finset (Place_1 k F)) (h : Place_1 k F → F) (n : Place_1 k F → ℤ),
    ∃ f : F, ∀ P ∈ S, P.finrank_le_sum_local_contributions (n P) (f - h P)

def strong_approximation_away_from_place : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (S : Finset (Place_1 k F)) (Q : Place_1 k F) (h : Place_1 k F → F) (n : Place_1 k F → ℤ), Q ∉ S →
    ∃ f : F, (∀ P ∈ S, P.finrank_le_sum_local_contributions (n P) (f - h P)) ∧ ∀ P ∉ S, P ≠ Q → P.finrank_le_sum_local_contributions 0 f

def interpolation_intermediate_field_poly_condition : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]
  (P : Place_1 k F), ∃ S : Finset (Place_1 k E), (∀ Q, Q.rank_preserving_evaluation_bound F = P ↔ Q ∈ S) ∧
    ∑ Q ∈ S, Q.exists_integral_tuple_nonvanishing F = Module.finrank F E

def valuation_scaling_in_finite_extensions : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]
  (Q : Place_1 k E) (f : F), f ≠ 0 → Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F E f) = Q.exists_integral_tuple_nonvanishing F * (Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le f

def analytic_regularity_condition_8 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E],
  ∃ S : Finset (Place_1 k E), (∀ Q ∉ S, Q.exists_integral_tuple_nonvanishing F = 1) ∧
    2 * (prime_matrix_condition_of_siegel_geometry k E : ℤ) - 2 = Module.finrank F E * (2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2) +
      ∑ Q ∈ S, ((Q.exists_integral_tuple_nonvanishing F : ℤ) - 1)

def order_norm_eq_sum_orders_above : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]
  (P : Place_1 k F) (f : E), f ≠ 0 → ∃ S : Finset (Place_1 k E), (∀ Q, Q.rank_preserving_evaluation_bound F = P ↔ Q ∈ S) ∧
    P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F f) = ∑ Q ∈ S, Q.valuation_pow_degree_le_of_total_degree_le f

def specialized_mul_charpoly_factorization : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F]
  [IsCurveFunctionField k E] (P : Place_1 k F) (f : E), (∀ Q : Place_1 k E, Q.rank_preserving_evaluation_bound F = P → Q.finrank_le_sum_local_contributions 0 f) →
    ∃ S : Finset (Place_1 k E), (∀ Q, Q.rank_preserving_evaluation_bound F = P ↔ Q ∈ S) ∧
      (∀ i, P.finrank_le_sum_local_contributions 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.exists_integral_tuple_nonvanishing F

def galois_transitive_on_places_above : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [IsCurveFunctionField k F] [IsCurveFunctionField k E] (Q Q' : Place_1 k E), Q.rank_preserving_evaluation_bound F = Q'.rank_preserving_evaluation_bound F →
    ∃ σ : E ≃ₐ[F] E, Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ) = Q'

def valuation_subfield_of_inertia_fixed : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [IsCurveFunctionField k F] [IsCurveFunctionField k E] (Q : Place_1 k E) (z : E), Q.valuation_pow_degree_le_of_total_degree_le z = 1 →
    Nat.card {σ : E ≃ₐ[F] E // Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ) = Q} = Q.exists_integral_tuple_nonvanishing F ∧
    ∀ σ τ : E ≃ₐ[F] E, Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ) = Q →
      Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism τ) = Q → Q.val (σ z / z) = Q.val (τ z / z) → σ = τ

def integral_closure_iff_place_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (f g : F), (∀ c : k, f ≠ algebraMap k F c) →
    (g ∈ integralClosure (Algebra.adjoin k {f}) F ↔ ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions 0 f → P.finrank_le_sum_local_contributions 0 g)

def BoundedCurveFrames : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (A B : CartierDivisor k F) (s t u v : F), s ∈ galois_double_theta_translate k A → t ∈ galois_double_theta_translate k A → s ≠ 0 → t ≠ 0 →
    (∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le s + A P = 0 ∨ P.valuation_pow_degree_le_of_total_degree_le t + A P = 0) →
    u ∈ galois_double_theta_translate k B → v ∈ galois_double_theta_translate k B → s * u + t * v = 0 →
    ∃ w ∈ galois_double_theta_translate k (B - A), u = t * w ∧ v = -(s * w)

def simple_extension_degree_bound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (n : ℤ), (n = 2 ∧ 3 ≤ prime_matrix_condition_of_siegel_geometry k F) ∨ (n = 3 ∧ 2 ≤ prime_matrix_condition_of_siegel_geometry k F) →
    IntermediateField.adjoin k {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'} = ⊤

def intermediate_field_polynomial_condition_53 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (k' : Type) [Field k'] [Algebra k k'] [IsAlgClosed k'],
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : Algebra k' F') (_ : Algebra F F')
    (_ : IsScalarTower k k' F') (_ : IsScalarTower k F F'), IsCurveFunctionField k' F' ∧ field_base_change_condition_1 k F k' F'

def curve_function_field_tensor_self_is_domain : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F],
  IsDomain (TensorProduct k F F)

def scalar_tower_principle (Stmt : ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'], Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'],
    IsCurveFunctionField k F → IsCurveFunctionField k' F' → field_base_change_condition_1 k F k' F' → Stmt k F k' F'

def intermediate_polynomial_descent : Prop := scalar_tower_principle fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  prime_matrix_condition_of_siegel_geometry k' F' = prime_matrix_condition_of_siegel_geometry k F

def field_extension_polynomial_condition_1 : Prop := scalar_tower_principle fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ P' : Place_1 k' F', (∃ P : Place_1 k F, P'.R.comap (algebraMap F F') = P.R ∧
      ∀ f : F, P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' f) = P.valuation_pow_degree_le_of_total_degree_le f) ∨
    ∀ f : F, P'.finrank_le_sum_local_contributions 0 (algebraMap F F' f)) ∧
  ∀ P : Place_1 k F, ∃! P' : Place_1 k' F', P'.R.comap (algebraMap F F') = P.R

def polynomial_descent_condition_15 : Prop := scalar_tower_principle fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  ∀ (E : CartierDivisor k F) (E' : CartierDivisor k' F'),
    (∀ (P : Place_1 k F) (P' : Place_1 k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P) →
    (∀ P' : Place_1 k' F', (∀ P : Place_1 k F, P'.R.comap (algebraMap F F') ≠ P.R) → E' P' = 0) →
    Module.finrank k' (galois_double_theta_translate k' E') = Module.finrank k (galois_double_theta_translate k E)

def bifiltered_polynomial_condition : Prop := scalar_tower_principle fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ D : Derivation k F F, ∃ D' : Derivation k' F' F',
      ∀ f, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
  ∀ (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    (∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) →
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c)

def polynomial_extension_condition_11 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [IsCurveFunctionField k F] (φ : SemilinearFieldEquiv k F F') (P : Place_1 k F) (f : F),
    (P.eventually_siegel_family_estimate φ).valuation_pow_degree_le_of_total_degree_le (φ.σ f) = P.valuation_pow_degree_le_of_total_degree_le f ∧ (P.eventually_siegel_family_estimate φ).val (φ.σ f) = φ.τ (P.val f)

def polynomial_basis_condition : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [IsCurveFunctionField k F], SemilinearFieldEquiv k F F' → IsCurveFunctionField k F' ∧ prime_matrix_condition_of_siegel_geometry k F' = prime_matrix_condition_of_siegel_geometry k F


def interpolation_polynomial_descent_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place_1 k F) (z : F), P.valuation_pow_degree_le_of_total_degree_le z = 1 → Φ.K P = -P.valuation_pow_degree_le_of_total_degree_le (Φ.D z)

def algebraic_generator_condition : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F],
  IsCurveFunctionField k E

def polynomial_lifting_condition_26 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (L : IntermediateField k F), L ≠ ⊥ → IsCurveFunctionField k L ∧ FiniteDimensional L F

def polynomial_descent_condition_1 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place_1 k F) (f g : F) (c : k),
    Φ.exists_residue_specialization P (f + g) = Φ.exists_residue_specialization P f + Φ.exists_residue_specialization P g ∧ Φ.exists_residue_specialization P (algebraMap k F c * f) = c * Φ.exists_residue_specialization P f

def polynomial_condition_over_intermediate_fields : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place_1 k F) (f : F), P.finrank_le_sum_local_contributions (-(Φ.K P)) f → Φ.exists_residue_specialization P f = 0

def polynomial_extension_condition_7 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place_1 k F) (z f : F), P.valuation_pow_degree_le_of_total_degree_le z = 1 → P.finrank_le_sum_local_contributions (-(Φ.K P) - 1) f →
    Φ.exists_residue_specialization P f = P.val (f * z / Φ.D z)

def divisor_space_eq_bot_of_neg : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : CartierDivisor k F), E.finrank_adjoin_le_card_of_galois_labels < 0 → galois_double_theta_translate k E = ⊥

def riemann_roch_large_degree_formula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : CartierDivisor k F), 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < E.finrank_adjoin_le_card_of_galois_labels →
    (Module.finrank k (galois_double_theta_translate k E) : ℤ) = E.finrank_adjoin_le_card_of_galois_labels + 1 - prime_matrix_condition_of_siegel_geometry k F

def riemann_roch_dim_drop_of_degree_ge_twice_genus : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : CartierDivisor k F) (P : Place_1 k F), 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels →
    Module.finrank k (galois_double_theta_translate k (E - Finsupp.single P 1)) + 1 = Module.finrank k (galois_double_theta_translate k E)

def intermediate_polynomial_condition_48 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : CartierDivisor k F), 0 ≤ E.finrank_adjoin_le_card_of_galois_labels → (Module.finrank k (galois_double_theta_translate k E) : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels + 1

def polynomial_trace_bound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P Q : Place_1 k F), prime_matrix_condition_of_siegel_geometry k F = 0 → P ≠ Q →
    ∃ x : F, P.valuation_pow_degree_le_of_total_degree_le x = 1 ∧ Q.valuation_pow_degree_le_of_total_degree_le x = -1 ∧ (∀ R : Place_1 k F, R ≠ P → R ≠ Q → R.valuation_pow_degree_le_of_total_degree_le x = 0) ∧
      IntermediateField.adjoin k {x} = ⊤

def polynomial_norm_condition_1 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (A B : CartierDivisor k F) (s t : F), s ∈ galois_double_theta_translate k A → t ∈ galois_double_theta_translate k A → s ≠ 0 → t ≠ 0 →
    (∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le s + A P = 0 ∨ P.valuation_pow_degree_le_of_total_degree_le t + A P = 0) →
    2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < (B - A).finrank_adjoin_le_card_of_galois_labels →
    ∀ f ∈ galois_double_theta_translate k (A + B), ∃ u ∈ galois_double_theta_translate k B, ∃ v ∈ galois_double_theta_translate k B, f = s * u + t * v

def divisor_membership_under_scalar_extension : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F]
  [IsCurveFunctionField k E] (D : CartierDivisor k F) (D' : CartierDivisor k E),
    (∀ Q : Place_1 k E, D' Q = (Q.exists_integral_tuple_nonvanishing F : ℤ) * D (Q.rank_preserving_evaluation_bound F)) →
    ∀ f : F, algebraMap F E f ∈ galois_double_theta_translate k D' ↔ f ∈ galois_double_theta_translate k D

def intermediate_polynomial_condition_1 : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L]
  [Algebra.IsAlgebraic K L] (a : Derivation ℤ K K),
    ∃! A : Derivation ℤ L L, ∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)

def subfield_polynomial_condition_2 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (x : L),
  Transcendental K x → IntermediateField.adjoin K {x} = ⊤ →
    ∀ (a : Derivation ℤ K K) (y : L), ∃ A : Derivation ℤ L L,
      (∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)) ∧ A x = y

structure Bou_101 : Prop where
  intermediate_field_polynomial_condition_holds_6 : intermediate_field_polynomial_condition_52
  to_add_valuation_1 : place_level_closed_under_add
  field_algebra_condition : place_order_of_nonzero_constant_eq_zero
  field_algebra_condition_4 : intermediate_field_polynomial_principle
  algebraic_extension_condition_3 : polynomial_extension_condition_13
  field_extension_condition_31 : intermediate_polynomial_condition_4
  algebraic_relation : finite_place_support
  algebra_condition_12 : principal_divisor_degree_eq_zero
  field_algebra_condition_20 : constant_of_place_condition
  algebraic_field_condition_1 : curve_function_field_infinite_places
  divisor_degree_1 : intermediate_field_polynomial_condition_13
  continuous_polynomial_eq : frame_nonempty_of_pos
  field_algebra_condition_10 : interpolation_polynomial_extension_condition
  field_algebra_condition_18 : polynomial_extension_condition_10
  algebraic_extension_condition_1 : intermediate_field_polynomial_property
  chart_compatibility : simple_extension_condition
  algebraic_extension_condition_2 : polynomial_shift_condition
  rational_field_condition_5 : rat_func_curve_field_with_zero_invariant
  rational_field_condition : field_polynomial_property_1
  extension_algebra_condition_1 : field_polynomial_condition_3
  field_algebra_condition_21 : interpolation_intermediate_polynomial_condition
  finite_field_data_2 : polynomial_condition_over_intermediate_field
  field_finset_condition : extension_polynomial_criterion
  residue_independent_of_uniformizer : residue_coeff_independent_of_uniformizer
  field_algebra_condition_6 : polynomial_extension_condition_31
  finite_field_subset_condition_1 : finite_support_and_sum_residues_eq_zero
  polynomial_algebra_condition_2 : polynomial_generator_bound_1
  dual_intermediate_field_bound : dedekind_arithmetic_condition
  weak_approximation : intermediate_polynomial_condition
  finite_field_condition_14 : strong_approximation_away_from_place
  finite_coefficient_condition : interpolation_intermediate_field_poly_condition
  algebra_extension_condition_1 : valuation_scaling_in_finite_extensions
  sum_place_terms_sub_one_le : analytic_regularity_condition_8
  valuation_norm_eq_sum : order_norm_eq_sum_orders_above
  finite_set_condition_8 : specialized_mul_charpoly_factorization
  galois_condition_1 : galois_transitive_on_places_above
  inertia : valuation_subfield_of_inertia_fixed
  algebra_compatibility_1 : integral_closure_iff_place_condition
  homogeneous_zero_of_linear_tests : BoundedCurveFrames
  integer_condition_1 : simple_extension_degree_bound
  extension_condition_5 : intermediate_field_polynomial_condition_53
  curve_function_field_tensor_square_is_domain : curve_function_field_tensor_self_is_domain
  genus_base_change : intermediate_polynomial_descent
  intermediate_polynomial_condition_22 : field_extension_polynomial_condition_1
  module_condition_3 : polynomial_descent_condition_15
  derivation_extension : bifiltered_polynomial_condition
  intermediate_algebra_condition : polynomial_extension_condition_11
  function_field_genus_eq : polynomial_basis_condition
  field_extension_condition_11 : interpolation_polynomial_descent_condition
  coefficient_algebra_condition : algebraic_generator_condition
  integer_intermediate_condition : polynomial_lifting_condition_26
  field_algebra_condition_23 : polynomial_descent_condition_1
  polynomial_algebra_condition_6 : polynomial_condition_over_intermediate_fields
  algebra_condition_2 : polynomial_extension_condition_7
  field_algebra_compatibility : divisor_space_eq_bot_of_neg
  field_algebra_condition_16 : riemann_roch_large_degree_formula
  finsupp_condition : riemann_roch_dim_drop_of_degree_ge_twice_genus
  field_algebra_condition_13 : intermediate_polynomial_condition_48
  exists_genus_zero_generator : polynomial_trace_bound
  algebra_condition_11 : polynomial_norm_condition_1
  field_algebra_compatibility_2 : divisor_membership_under_scalar_extension
  algebraic_field_condition_2 : intermediate_polynomial_condition_1
  integer_restriction : subfield_polynomial_condition_2

end w_arith.IntermediateFieldIndependence_2

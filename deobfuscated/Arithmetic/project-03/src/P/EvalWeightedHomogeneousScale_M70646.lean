module
public import P.EncardGeOfShortVector_M66300
public import P.ExponentialIntegrabilityBounds_M64703

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

def two_variable_power_term {F : Type} [Field F] (x u : F) (m n : ℕ) : F := x * u ^ m / u ^ n

def absolute_value_exponent_condition {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (u : F) (a : ι → F) (m n : ι → ι → ℕ) : Prop :=
  ∀ i j, i ≠ j → w (two_variable_power_term (a j - a i) u (m i j) (n i j)) ≤ 1 ∧
    w (u / two_variable_power_term (a j - a i) u (m i j) (n i j)) ≤ 1

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {ψ φ : Type}

open Classical in
def PivotPairData.eval_weighted_homogeneous_scale (c : PivotPairData s ψ φ) {R : Type} [CommRing R] (q computable_inv : R) (f : φ) : dimension_indexed_polynomial_indices s.σ.g → R
  | .inl i => if i = c.pivot_index then q ^ (8 * (8 * s.σ.g - 8) * c.ε f) else computable_inv ^ (c.A * c.ε f)
  | .inr true => 1
  | .inr false => 0

def WeightedBasisData.weighted_basis_size_1 (s : WeightedBasisData) : ℝ :=
  degree_constant_1 s.unimodular_tuple_pair_height_weight * 2 ^ (s.σ.eight_times_genus_sub_one * s.β.d) *
    (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.eight_times_genus_sub_one * s.β.d + Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * s.scaled_genus_degree_succ) + (s.β.r + 2)

namespace LocalPolynomialData

variable (C : LocalPolynomialData la X e)

structure LocalSeparationBounds (lam : chart_finite_index s.σ.g → ℝ) (B : ℝ) (R A U q : ℕ) : Prop where
  two_le_scale_1 : 2 ≤ U
  two_le_prime_pow_succ : 2 ≤ q
  small : ∀ l ∈ X.S, FinitePlace.mk l (U : X.F) < 1 ∧ ∀ i j, i ≠ j →
    |Real.log (FinitePlace.mk l (C.a j - C.a i))| ≤ R * |Real.log (FinitePlace.mk l (U : X.F))|
  fil_101 : ∀ (v : InfinitePlace X.F) i j, i ≠ j → |Real.log (v (C.a j - C.a i))| ≤ R * Real.log U
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  bounded_basis_of_large_gap : ∀ i, lam i ≤ (q : ℝ) ^ A
  local_exponent_sum_sub_correction : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U

structure PlaceAssignment (c : PivotPairData s ψ φ) (lam : chart_finite_index s.σ.g → ℝ) (B : ℝ) where
  U : ℕ
  q : ℕ
  index_map_eq_1 : HeightOneSpectrum (𝓞 X.F) → ψ ⊕ φ
  place_witness_eq : InfinitePlace X.F → φ
  two_le_scale_1 : 2 ≤ U
  two_le_prime_pow_succ : 2 ≤ q
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  bounded_basis_of_large_gap : ∀ i, lam i ≤ (q : ℝ) ^ c.A
  local_exponent_sum_sub_correction : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U
  coefficient_condition_3 : lam c.pivot_index ≤ Real.exp (-B)
  good : ∀ l ∉ X.S, ∃ p, index_map_eq_1 l = .inl p ∧ C.pair l = (c.first p, c.second p)
  used : ∀ p, ∃ l ∉ X.S, C.pair l = (c.first p, c.second p)
  reduction_of_canonical_height_hypotheses : ∀ l ∈ X.S, ∃ f, index_map_eq_1 l = .inr f ∧ c.ε f = 0 ∧ c.index_sets f = C.prime_support_indices l ∧
    absolute_value_exponent_condition (FinitePlace.mk l).1 (U : X.F) C.a (c.raise f) (c.lower f)
  infinite : ∀ v, c.ε (place_witness_eq v) = 1 ∧ c.index_sets (place_witness_eq v) = C.infinite_place_support v ∧
    absolute_value_exponent_condition v.1 (U : X.F)⁻¹ C.a (c.raise (place_witness_eq v)) (c.lower (place_witness_eq v))

structure PolynomialBaseCompatibility (c : PivotPairData s ψ φ) (f : chart_finite_index s.σ.g → X.K) (U q : ℕ) (t : WeightedBranchData s ψ φ X.F) : Prop where
  associated_ring_ideal_property : C.GaloisRestrictionWitness f t.base
  U_eq : t.base.U = U
  base_eq_inv : t.base.size_le_2 = (U : X.F)⁻¹
  quotient_mk_eq_of_eventually_eq : t.base.q = q
  base_value_eq_inv : t.base.computable_inv = (q : X.F)⁻¹
  canonical : ∀ i η, (t.classes.table i η).ExponentialIntegrabilityBounds (C.valuation_comparison_of_linear_forms η)
    fun j => c.eval_weighted_homogeneous_scale (q : X.F) (q : X.F)⁻¹ i j • C.transformed_coordinate_bound f η j
  abs_eq_of_prime_dvd : ∀ i j k, t.part i j k = two_variable_power_term (C.a k - C.a j) (t.small c i) (c.raise i j k) (c.lower i j k)
  quotient_eq_small_div_part : ∀ i j k, t.size_le_3 i j k = t.small c i / t.part i j k
  pair : ∀ p, ∀ l ∉ X.S, C.pair l = (c.first p, c.second p) → ∀ z ∈ t.relation_generator_set c (.inl p), FinitePlace.mk l z ≤ 1

end LocalPolynomialData

end w_arith.scalar_extension_condition_1

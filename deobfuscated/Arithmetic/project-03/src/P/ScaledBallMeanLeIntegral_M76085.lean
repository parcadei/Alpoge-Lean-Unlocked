module
public import P.EncardGeOfShortVector_M66300
public import P.LocalPolynomialReduction_M93453
public import P.AlgebraicRootBasisBound_M82448

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

def WeightedBasisData.weighted_basis_size (s : WeightedBasisData) : ℕ := 4 * s.σ.eight_times_genus_sub_one ^ 2

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e) (A B : s.σ.Γ)

def local_pair_coordinate (_C : LocalPolynomialData la X e) (A B : s.σ.Γ) (j : Fin 3) : X.K :=
  monomial_triple e (la B) j / monomial_triple e (la A) 0

def dedekind_field_element : X.K := C.local_pair_coordinate A B 0 ^ s.σ.eight_times_genus_sub_one * C.regular_away_from_pole_criterion B

abbrev scaled_ball_mean_le_integral : X.F[X] := outer_coeff s.σ.eight_times_genus_sub_one (C.G A)

abbrev base_binary_polynomial : X.F[X][Y] := (C.valuation_comparison_of_linear_forms (.inl A)).adjoin_relation_polynomial (C.dedekind_field_element A B)

abbrev distinguished_function : X.F := (((C.base_binary_polynomial A B).coeff 0).coeff (s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one))⁻¹

abbrev frame_polynomial : X.F[X] := Polynomial.C (C.distinguished_function A B) * (C.base_binary_polynomial A B).coeff 0

structure BoundedBivariateRepresentative (N : X.F[X][Y]) (u : X.K) : Prop where
  degree_lt : N.degree < s.σ.eight_times_genus_sub_one
  eq : aevalAeval (C.x_coord A) (C.affine_y A) N = u

structure PrimitiveFractionBounds (P : PrimitiveElementDerivationData X.F) : Prop where
  num : C.BoundedBivariateRepresentative A P.num (C.local_pair_coordinate A B 1 * C.regular_away_from_pole_criterion A)
  den : C.BoundedBivariateRepresentative A P.den (C.local_pair_coordinate A B 0 * C.regular_away_from_pole_criterion A)
  n_eq : P.n = C.scaled_ball_mean_le_integral A ^ s.weighted_basis_size
  nonzero : polynomial_degree_relation P.index_le P.solution_size_le P.n
  polar : C.BoundedBivariateRepresentative A P.size_le_4 (aeval (C.x_coord A) P.n / C.regular_away_from_pole_criterion A ^ s.σ.eight_times_genus_sub_one)
  eqn : P.χ = C.base_binary_polynomial A B
  lcInv : P.lcInv = C.distinguished_function A B
  wronskian : C.BoundedBivariateRepresentative A P.size_le_1 (aeval (C.x_coord A) (P.n * P.auxiliary_poly ^ s.weighted_basis_size) /
    aevalAeval (C.x_coord A) (C.affine_y A) (scalar_extension_ternary (C.G A) P.den P.num))
  degree_lt : P.a.degree < (P.auxiliary_poly ^ s.weighted_basis_size).degree
  exists_integer_of_power_basis_exists_root : P.auxiliary_poly ^ s.weighted_basis_size ∣ 1 - P.a * P.n

structure CoprimeReductionData {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : Prop where
  monic : coeff_eq_one_and_nat_degree_le (s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one) (C.frame_polynomial A B)
  coprime : ∃ m n : (X.place l hl).reduction.base_valuation_subring[X], m.Monic ∧ IsCoprime m n ∧
    m.map (algebraMap _ X.exists_seq_lift_with_algebraic_extension) = (C.frame_polynomial A B).map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension) ∧
    n.map (algebraMap _ X.exists_seq_lift_with_algebraic_extension) = (C.scaled_ball_mean_le_integral A).map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)
  integrality_of_power_relations : ∀ j, algebraMap X.K X.L (C.local_pair_coordinate A B j) ∈ (X.place l hl).reduction.W
  reduction_at_zero_eq_one : (X.place l hl).reduction.induced_real_valuation (algebraMap X.K X.L (C.local_pair_coordinate A B 0)) = 1
  valuation_derivation_red_eq_exp :
    (X.place l hl).reduction.induced_real_valuation (algebraMap X.K X.L (rat_func_derivation X.F (C.x_coord A) (C.x_coord B))) = 1

end LocalPolynomialData

end w_arith.scalar_extension_condition_1

module

public import P.IntegerScaleCutoff_M33881
public import P.ScaledMeasureBound_M81092
public import P.ExistsResidueSpecialization_M80458
public import P.DistLeOfRareResidueError_M97387
public import P.GenericPointDegreeComparison_M86723
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure ArithmeticEstimateData (β₀ A a : ℝ) (c : ℕ) (B : ℝ) where
  x : ℝ
  η : ℝ
  K : ℕ
  w : com_125.Field.Quantitative_1.FlatUltrafilterModel L
  sc : RationalUltrascale
  h : ℝ
  q : ℕ
  modulus_ne_zero : NeZero q
  N : ℕ
  I : ℕ
  eval_sum_elim_eq_algebra_map_mul : Fin N → Fin I
  start : Fin N → ℕ
  num : Fin N → ℕ
  ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  D : ℝ
  J : ∀ ν : Fin N, w.scaled_measure_family sc ((fun _ => q) ν) fun τ' =>
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 K (start ν) (ψ ν τ'))) h η
  log_bound_6 : x ^ (-a) ≤ η
  scale_eq_4 : η ≤ 1 / 50
  canonical_order_change_frame : (K : ℝ) * η = Real.log x
  exists_normal_closure_valuations : GaloisScaleEstimate w c B x sc h
  sq_le_log : x ^ 2 ≤ Real.log q
  log_modulus_le : Real.log q ≤ 2 * x ^ 2
  period_index_le_exp : (N : ℝ) ≤ x ^ a
  mem_section_of_mem_ideal : (I : ℝ) ≤ x ^ a
  fiber_card_le_1 : ∀ b, ((Finset.univ.filter fun ν => eval_sum_elim_eq_algebra_map_mul ν = b).card : ℝ) ≤ x
  psi_le_num : ∀ ν τ j, ψ ν τ j ≤ num ν
  num_le : ∀ ν, (num ν : ℝ) ≤ x
  ψ_zero : ∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0
  action_bound_le : ∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x
  exists_uniform_weight_relation : ∀ ν ν', ν ≠ ν' → eval_sum_elim_eq_algebra_map_mul ν = eval_sum_elim_eq_algebra_map_mul ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
    (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η
  power_family_bound : @scaled_measure_bound L _ _ _ w (Fin N) _ _ sc (fun _ => q) (fun _ => modulus_ne_zero) _ J (x ^ a) D (x ^ (-A))


def quantitative_exponential_bound (c₁ c : ℕ) : Prop :=
  ∀ (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.finite_ball_scale_bound c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], nonnegative_function_family_bound sc.n a → g.is_ball_bound a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.EquivariantApproximation sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def galois_uniform_bound (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (c₁ c : ℕ) : Prop :=
  ∀ (β : L ≃ₐ[ℚ] L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.finite_ball_scale_bound c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], nonnegative_function_family_bound sc.n a → g.is_ball_bound a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.EquivariantApproximation sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

theorem exists_exponential_bound_exponent (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) (c₁ : ℕ) : ∃ c, quantitative_exponential_bound L c₁ c := hH c₁

variable {L}

structure EquivariantResidueBounds (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (sc : RationalUltrascale) (B : ℝ) (nat_matrix_to_real : ℕ) (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) (Z : ℝ)
    (cp : LocallyPermutationInducedMap w.toExt) (p : PadicComplexValuation L) (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p) where
  five_le_of_matrix_bound : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  DifferentialGeneratingSystem : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (DifferentialGeneratingSystem • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : FiniteSetWithZeroAndFinset
  log_terms_le_fractional_powers : w.ball_scale_condition nat_matrix_to_real sc g
  scaled_weight_le_bound : g.β * sc.T ≤ B
  filtration_mono : (g.K : ℝ) ≤ Z
  exp_le_pow_mul_exp : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  preserves_product_and_polynomial : ℕ
  two_le_threshold : 2 ≤ N₁
  one_le_initial_index : 1 ≤ m₁
  first_index_le : m₁ ≤ preserves_product_and_polynomial
  mul_eta_le : (N₁ : ℝ) * g.η ≤ 1 / 50
  relation_term_weight : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  canonical_order_change_frame : g.K = N₁ * preserves_product_and_polynomial
  υ : ℕ
  lower_scale_sq_le_prime_pow : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  prime_pow_le : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  γ : ℝ
  gamma_pos_1 : 0 < γ
  indep : Indep S (finite_ball_pairs ℛ g) (g.β * Z).toNNReal sc.T γ

def EquivariantResidueBounds.arithmetic_scale_data {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {B : ℝ} {nat_matrix_to_real : ℕ} {ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B} {Z : ℝ}
    (number_field_measure_eq : 100 ≤ Z) (extension_set_le : w.extension_set_of_finset ^ 10 ≤ Z) (scale_identity : Z ≤ sc.n) (parameter_eq_2 : Real.log sc.lo ≤ Real.sqrt Z)
    (parameter_eq : Real.log sc.Y ≤ Real.sqrt Z) {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L} {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p}
    (E : EquivariantResidueBounds w sc B nat_matrix_to_real ℛ Z cp p S) : BlowupSequenceOpenCover L where
  w := w
  sc := sc
  B := B
  nat_matrix_to_real := nat_matrix_to_real
  ℛ := ℛ
  Z := Z
  number_field_measure_eq := number_field_measure_eq
  extension_set_le := extension_set_le
  scale_identity := scale_identity
  parameter_eq_2 := parameter_eq_2
  parameter_eq := parameter_eq
  p := p
  five_le_of_matrix_bound := E.five_le_of_matrix_bound
  pow_le := E.pow_le
  DifferentialGeneratingSystem := E.DifferentialGeneratingSystem
  frob := E.frob
  g := E.g
  log_terms_le_fractional_powers := E.log_terms_le_fractional_powers
  scaled_weight_le_bound := E.scaled_weight_le_bound
  filtration_mono := E.filtration_mono
  exp_le_pow_mul_exp := E.exp_le_pow_mul_exp
  N₁ := E.N₁
  m₁ := E.m₁
  preserves_product_and_polynomial := E.preserves_product_and_polynomial
  two_le_threshold := E.two_le_threshold
  one_le_initial_index := E.one_le_initial_index
  first_index_le := E.first_index_le
  mul_eta_le := E.mul_eta_le
  relation_term_weight := E.relation_term_weight
  canonical_order_change_frame := E.canonical_order_change_frame
  υ := E.υ
  lower_scale_sq_le_prime_pow := E.lower_scale_sq_le_prime_pow
  prime_pow_le := E.prime_pow_le
  cp := cp
  S := S
  γ := E.γ
  gamma_pos_1 := E.gamma_pos_1
  indep := E.indep


structure AuxiliaryParameterBounds {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ) where
  I_pos : 1 ≤ GeneratedFunctionAlgebra.I
  le_auxiliary_bound : 12 ≤ A
  parameter_nonneg : 0 ≤ a
  beta_initial_pos : 0 < β₀
  beta_le_one_tenth : β₀ ≤ 1 / 10
  q_le_initial_bound : Q ≤ K₀
  nat_abs_discr_le_of_generator : |NumberField.discr L| ≤ K₀
  not_dvd_discr : ¬ (Q : ℤ) ∣ NumberField.discr L
  exists_uniform_witt_lifts : galois_uniform_bound L GeneratedFunctionAlgebra.w 20 cH
  one_le_height_constant : 1 ≤ cH
  height_constant_le : cH ≤ c
  iterated_pow_le_scale : (GeneratedFunctionAlgebra.x ^ (a + 12)) ^ (cH + 1) ≤ GeneratedFunctionAlgebra.sc.T
  q_prime : Q.Prime
  five_le_q : 5 ≤ Q
  M₀ : ℕ
  initial_bound_pos_1 : 0 < M₀
  eta_mul_rpow_le_div : GeneratedFunctionAlgebra.η * GeneratedFunctionAlgebra.x ^ (-7 : ℝ) ≤ GeneratedFunctionAlgebra.η / M₀
  eta_div_le : GeneratedFunctionAlgebra.η / M₀ ≤ GeneratedFunctionAlgebra.η * GeneratedFunctionAlgebra.x ^ (-6 : ℝ)
  q₀ : ℕ
  base_prime : q₀.Prime
  ideal_factor_eq_one : galois_prime_weight L 1 q₀ = 1
  generator_pow_le_threshold : GeneratedFunctionAlgebra.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ q₀
  modulus_le_two_mul_pow : (q₀ : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ ((a + 12) * cH + 10 * (a + 8))
  Z : ℝ
  power_product_le_z : (q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ Z
  generated_space_le_of_mem : Z ≤ GeneratedFunctionAlgebra.x ^ (40 * Fintype.card (L ≃ₐ[ℚ] L) * ((a + 12) * cH + 11 * (a + 31)))
  number_field_measure_eq : 100 ≤ Z
  sc' : RationalUltrascale
  B' : ℝ
  nat_matrix_to_real : ℕ
  ℛ : EquivariantArithmeticFamily GeneratedFunctionAlgebra.w sc' nat_matrix_to_real B'
  scale_eq_pow : sc'.T = Z ^ eq_zero_of_forall_lie_eq_zero
  n'_eq : sc'.n = ⌈Z⌉₊
  omega_eq_1 : sc'.ω = GeneratedFunctionAlgebra.sc.ω
  lower_scale_eq : sc'.lo = GeneratedFunctionAlgebra.sc.lo
  Y'_eq : sc'.Y = GeneratedFunctionAlgebra.sc.Y
  extension_set_le : GeneratedFunctionAlgebra.w.extension_set_of_finset ^ 10 ≤ Z
  scale_identity : Z ≤ sc'.n
  parameter_eq_2 : Real.log sc'.lo ≤ Real.sqrt Z
  parameter_eq : Real.log sc'.Y ≤ Real.sqrt Z
  threshold_lt_initial_q : K₀ < q₀
  scale_pow_le_height : Z ^ (10 * (eq_zero_of_forall_lie_eq_zero + primitiveElementConstant_1) + 100) ≤ GeneratedFunctionAlgebra.h
  mul_le_family_bound : sc'.T ^ 20 ≤ GeneratedFunctionAlgebra.sc.T
  four_le_parameter : 4 ≤ nat_matrix_to_real
  e'_eq : sc'.e = (sc'.T ^ nat_matrix_to_real)⁻¹
  linear_count_le_log_cube : GeneratedFunctionAlgebra.sc.e ≤ sc'.e / sc'.T ^ 2
  finite_ball_data : FiniteSetWithZeroAndFinset
  initial_index : ℕ
  eta_eq_div : finite_ball_data.η = GeneratedFunctionAlgebra.η / M₀
  beta_eq_exp : finite_ball_data.β = GeneratedFunctionAlgebra.h * Real.exp (-(initial_index * (GeneratedFunctionAlgebra.η / M₀)))
  ratio_le_beta : GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ finite_ball_data.β
  beta_le : finite_ball_data.β ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / (q₀ : ℝ) ^ 2
  weight_condition_1 : GeneratedFunctionAlgebra.w.ball_scale_condition nat_matrix_to_real sc' finite_ball_data
  beta_mul_time_le : finite_ball_data.β * sc'.T ≤ B'
  scale_eq_add : finite_ball_data.K = initial_index + M₀ * GeneratedFunctionAlgebra.K
  cp : LocallyPermutationInducedMap GeneratedFunctionAlgebra.w.toExt
  equivariant_residue_model : ∀ p : PadicComplexValuation L, EquivariantResidueModel GeneratedFunctionAlgebra.w.toMaskedCoefficientBounds cp p
  supp : Finset (PadicComplexValuation L)
  mem_supp : ∀ p : PadicComplexValuation L, p ∈ supp ↔ (K₀ < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨ (p.1.P : ℕ) = Q
  β : ℝ
  β_eq : β = GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / (q₀ : ℝ) ^ 3
  γ : ℝ
  pl : ∀ p ∈ supp, EquivariantResidueBounds GeneratedFunctionAlgebra.w sc' B' nat_matrix_to_real ℛ Z cp p (equivariant_residue_model p)
  place_beta_eq : ∀ p hp, (pl p hp).g.β = β
  place_gamma_eq : ∀ p hp, (pl p hp).γ = γ
  local_parameter_eq_ceil_pow : ∀ p hp, (pl p hp).N₁ = ⌈GeneratedFunctionAlgebra.x ^ (2 * (a + 30))⌉₊
  prime_scale_eq_ceil : ∀ p hp, (pl p hp).m₁ = ⌈Real.log (p.1.P : ℕ) * GeneratedFunctionAlgebra.x ^ (a + 30)⌉₊
  height_mul_le_exp : ∀ p hp, GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ≤ β * Real.exp ((((pl p hp).preserves_product_and_polynomial : ℝ) - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η)
  prime_exp_bound : ∀ p hp, β * Real.exp ((((pl p hp).preserves_product_and_polynomial : ℝ) - 1 - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η) <
    GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x
  local_affine_relations : ∀ p hp, (EquivariantResidueBounds.arithmetic_scale_data number_field_measure_eq extension_set_le scale_identity parameter_eq_2 parameter_eq (pl p hp)).AffineRelationSystem h_arg_5990
  frobenius_scaled_sum_le : exists_aeval_compatible_specialization equivariant_residue_model supp ≤ Real.exp (Z ^ primitiveElementConstant_1)
  r' : ℕ
  scale_product_le : (Q : ℝ) ^ r' * (q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 ≤ GeneratedFunctionAlgebra.q
  q_lt_scale_product : GeneratedFunctionAlgebra.q < (Q : ℝ) ^ (r' + 1) * (q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3

namespace AuxiliaryParameterBounds

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
  (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)

def exists_column_choice_for_det_product (p : PadicComplexValuation L) (hp : p ∈ R.supp) : BlowupSequenceOpenCover L :=
  EquivariantResidueBounds.arithmetic_scale_data R.number_field_measure_eq R.extension_set_le R.scale_identity R.parameter_eq_2 R.parameter_eq (R.pl p hp)

def exists_integral_tuple_of_valuation_bound : ℝ := GeneratedFunctionAlgebra.η / R.M₀

end AuxiliaryParameterBounds

end ExtendedRiemannHypothesis_1

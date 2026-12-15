module
public import P.FiniteBallParameters_M52628
public import P.SiegelScaleBounds_M04396
public import P.CombineResidueFamilies_M10520
public import P.UltrascalePowerBounds_M06661

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

def nonnegative_scale_2 (h : ℝ) : ℝ≥0 := (2 / 5 * h).toNNReal

open Classical in
def root_enumeration_certificate_at_scale (η : ℝ) (m i : ℕ) : RootEnumerationCertificate := fun j k => if matrix_family_prime_weight_condition.admissible_scale_index η k then matrix_family_prime_weight_condition.exists_integral_adjoint_separator m i j k else 0

def scaled_root_enumeration_certificate (η : ℝ) (m i : ℕ) : RootEnumerationCertificate := fun j k => root_enumeration_certificate_at_scale η m i j k / 5

structure ModularScaleParameters (ce C c : ℕ) (B x : ℝ) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) : Prop where
  exists_normal_closure_valuations : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h
  hh : 0 < h
  hη : 0 < η
  complex_coordinates : η ≤ 1 / 50
  wide : AdmissibleScale c sc (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter) sc.T
  finite_family_bound_17 : ((finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).β * sc.T) ^ c ≤ sc.G
  exists_small_power_specialization : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc
  mem_log_set : (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).β⁻¹ ≤ sc.τ
  log_bound : 2 ≤ sc.n
  ε_pos : 0 < ε
  epsilon_le_one_div_hundred : ε ≤ 1 / 10
  kappa_eq_ceil_inv_sq : κ = ⌈ε⁻¹ ^ 2⌉₊
  m_pos : 1 ≤ m
  nat_abs_le_level_bound : m ≤ sc.n
  log_eq : (m : ℝ) ≤ Θ
  local_log_condition : (κ : ℝ) ≤ Θ
  scale_upper_bound_1 : ε⁻¹ ≤ Θ
  linear_estimate : Real.log sc.Y ≤ Θ
  hundred_le_theta : 100 ≤ Θ
  finite_family_condition_35 : Θ ^ c ≤ sc.T
  finite_weight_condition_5 : (C : ℝ) ≤ Θ
  log_bound_trans : sc.n * Real.log sc.Y ≤ Θ
  linear_relation : Real.log (h * sc.T) ≤ Θ
  log_radius_bound : η⁻¹ ≤ Θ
  steps_eq_ceil_log_two : linear_approximation_filter = ⌈Real.log 2 / η⌉₊
  reindex_apply_2 : kl = ⌈Real.log ε⁻¹ / η⌉₊
  eight_le_level : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N
  period_index_le_exp : Real.log N ≤ Θ
  five_mul_le_radius : (nonnegative_scale_2 h : ℝ) * Θ ^ C ≤ R

def ModularScaleParameters.eq_zero_of_grid_vanishing {ce C c : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h η ε Θ : ℝ} {m κ kl linear_approximation_filter N R : ℕ}
    (hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R) : FiniteSetWithZeroAndFinset :=
  finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates kl linear_approximation_filter

def weight_encoding_condition (C : ℕ) {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) : Prop :=
  𝓔.Nonempty ∧ Function.Injective (domain_weight_vector 𝓔 N) ∧
    ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C

def translate_weight_coordinates {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N Q : ℕ) (a : NormalizedWeightCoordinates κ m → ZMod Q) (x : EquivariantDomainMap 𝓔 N) :
    NormalizedWeightCoordinates κ m → ZMod Q :=
  fun α => a α + ((domain_weight_vector 𝓔 N x α : ℤ) : ZMod Q)

abbrev residue_configuration (κ N n : ℕ) : Type := (Fin κ × Fin N) × Fin (n + 1)

open Classical in
def root_enumeration_certificate {κ N : ℕ} (η : ℝ) (n : ℕ) (α : residue_configuration κ N n) : RootEnumerationCertificate := fun j k =>
  if matrix_family_prime_weight_condition.admissible_scale_index η k then matrix_family_prime_weight_condition.exists_integral_adjoint_separator n α.2 j k else 0

end ExtendedRiemannHypothesis_1.Base

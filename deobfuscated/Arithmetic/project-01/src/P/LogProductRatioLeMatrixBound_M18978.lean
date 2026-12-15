import Mathlib
import P.ArithmeticAction_M22590
import P.PolynomialAtlasHypotheses_M98368
import P.CoefficientBoundOfAlgebraicIndependenc_M37629
import P.NoetherianSetSystem_M14070
import P.WittCoordinateLift_M28223
import P.WeierstrassBoundOfCombinedConditions_M66642
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.ExistsMonicDivisionDegreeBound_M56924
import P.PeriodCurveEqMarkedCurve_M98554
import P.NumberFieldPolynomialPrinciple_M28823
import P.ExistsPeriodPairAdjoin_M96322
import P.AffineHeightNonneg_M01719
import P.ThetaDivisionTowerAdd_M50973
import P.WeierstrassDegreeLe_M60956
import P.WeierstrassMapAdditive_M72305
import P.BoundedEliminantAdd_M94408
import P.WeierstrassDedekindValuationCondition_M52144
import P.WeierstrassMarkedValueRelation_M70814
import P.WeierstrassArithmeticLaw_M59705
import P.WeierstrassFieldConditionHolds_M29465
import P.ExplicitGrowthBound_M86995
import P.IsAlgebraicOfAdjoinEqTop_M05613

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G

open WeierstrassCurve.Affine

noncomputable section

def map_of_real_mul (σ : ℂ →+* ℂ) (l : ℂ) :
    (residue_matrix_condition_6.MarkedLabel l).toAffine.Point →+ (residue_matrix_condition_6.MarkedLabel (σ l)).toAffine.Point :=
  Classical.choose (residue_matrix_condition_6.C.weierstrass_arithmetic_law ℂ ℂ σ l)

theorem map_of_real_mul_injective (σ : ℂ →+* ℂ) (l : ℂ) : Function.Injective (map_of_real_mul σ l) :=
  (Classical.choose_spec (residue_matrix_condition_6.C.weierstrass_arithmetic_law ℂ ℂ σ l)).1

theorem map_affine_some (σ : ℂ →+* ℂ) (l x y : ℂ) (h : (residue_matrix_condition_6.MarkedLabel l).toAffine.Nonsingular x y) :
    ∃ h' : (residue_matrix_condition_6.MarkedLabel (σ l)).toAffine.Nonsingular (σ x) (σ y),
      map_of_real_mul σ l (.some x y h) = .some (σ x) (σ y) h' :=
  (Classical.choose_spec (residue_matrix_condition_6.C.weierstrass_arithmetic_law ℂ ℂ σ l)).2 x y h

def marked_affine_point_map (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point) :
    (residue_matrix_condition_6.MarkedLabel l).toAffine.Point :=
  cast (congrArg (fun m : ℂ => (residue_matrix_condition_6.MarkedLabel m).toAffine.Point) h) (map_of_real_mul σ l P)

def period_point (L : PeriodPair) (l z : ℂ) : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point :=
  residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) (residue_matrix_condition_6.MarkedLabel l) z

def period_pair_compatibility_1 (L L' : PeriodPair) (w : ℂ) : Prop :=
  ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def char_zero_weierstrass_curve_condition {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) : Prop :=
  ∀ l' : AlgebraicClosure K, residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_point_condition_2 W l' →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair),
      residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq (ι l')) = residue_matrix_condition_6.f (ι l') →
        ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n

def exists_minor_with_bounded_coordinates_1 (A : ℝ) (B d : ℕ) : ℝ :=
  6 * residue_matrix_condition_6.approximation_constant ^ 2 * (2 * residue_matrix_condition_6.curve_height_constant * (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d) : ℝ) ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)) ^ (2 * residue_matrix_condition_6.curve_height_constant)

def log_product_ratio_le_matrix_bound (A : ℝ) (B d : ℕ) (C : ℝ) : ℝ :=
  (8 * (72 * (d : ℝ)) * (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + C) ^ 4

def weierstrass_arithmetic_condition_31 : Prop :=
  ∀ (σ : ℂ →+* ℂ) (l : ℂ) (L iterated_ratio_closure : PeriodPair),
    residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l → residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation iterated_ratio_closure (residue_matrix_condition_6.exists_adjoin_generator_smul_sq (σ l)) = residue_matrix_condition_6.f (σ l) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice →
    ∀ L' : PeriodPair, period_pair_compatibility_1 L L' w →
    ∀ w'' : ℂ, period_point iterated_ratio_closure (σ l) w'' = map_of_real_mul σ l (period_point L l w) →
    ∀ L'' : PeriodPair, period_pair_compatibility_1 iterated_ratio_closure L'' w'' →
      L''.g₂ = σ L'.g₂ ∧ L''.g₃ = σ L'.g₃

def intermediate_field_bound_predicate : Prop :=
  ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), complex_polynomial_relation N x y → complex_polynomial_relation N (σ x) (σ y)

def weierstrass_arithmetic_hypothesis : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), IsAlgebraic ℚ l → residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, period_pair_compatibility_1 L L' w →
      IsAlgebraic ℚ L'.g₂ ∧ IsAlgebraic ℚ L'.g₃

def extend_with_witnesses : Prop := weierstrass_arithmetic_condition_31 ∧ intermediate_field_bound_predicate ∧ weierstrass_arithmetic_hypothesis

def weierstrass_series_ideal : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F, (l : ℂ) ≠ 0 → (l : ℂ) ≠ 1 →
    ∀ (T : (residue_matrix_condition_6.MarkedLabel (l : ℂ)).toAffine.Point) (N : ℕ), 1 ≤ N → addOrderOf T = N →
      (∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          marked_affine_point_map σ (l : ℂ) (hF (l : ℂ) l.2) T ∈ AddSubgroup.zmultiples T) →
        residue_matrix_condition_6.curve_level_condition (residue_matrix_condition_6.MarkedLabel l) N

def exists_legendre_parameter_bounded_degree : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x ∈ F,
    ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (residue_matrix_condition_6.MarkedLabel l).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l).Δ = x ∧
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ l ∈ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 6 * Module.finrank ℚ F

def period_point_galois_stability : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l : ℂ) (hl : l ∈ F) (L : PeriodPair),
    residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l →
    (∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, period_pair_compatibility_1 L L' w →
      EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L' ∈ F →
        ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          marked_affine_point_map σ l (hF l hl) (period_point L l w) ∈ AddSubgroup.zmultiples (period_point L l w)

def legendre_invariant_eq_map_j : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l' : AlgebraicClosure K), residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_point_condition_2 W l' →
      (residue_matrix_condition_6.MarkedLabel l').c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l').Δ = algebraMap K (AlgebraicClosure K) W.j

def weierstrass_condition_of_non_cm : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F,
    ¬ IsCM_1 ((residue_matrix_condition_6.MarkedLabel (l : ℂ)).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel (l : ℂ)).Δ) → char_zero_weierstrass_curve_condition (residue_matrix_condition_6.MarkedLabel l)

def elliptic_level_power_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_point_condition_2 W l → char_zero_weierstrass_curve_condition W → residue_matrix_condition_6.curve_level_condition W N →
      N ≤ residue_matrix_condition_6.WeierstrassPolynomials_1.ceil_scaled_log_height_bound (Module.finrank ℚ K) (residue_matrix_condition_6.affineHeight_1 l) N ^ 90

def elliptic_model_condition_1 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      char_zero_weierstrass_curve_condition W → residue_matrix_condition_6.curve_level_condition W N →
        (N : ℝ) ≤ 6 * residue_matrix_condition_6.approximation_constant ^ 2 *
          (2 * residue_matrix_condition_6.curve_height_constant * (residue_matrix_condition_6.is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)) ^ (2 * residue_matrix_condition_6.curve_height_constant)

def assemble_complex_blocks : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      ∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCM_1 x → complex_polynomial_relation N x y →
        (N : ℝ) ≤ exists_minor_with_bounded_coordinates_1 A B (Module.finrank ℚ F)

def weierstrass_integral_model : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ (τ : ℂ) (a b c : ℤ), τ ∈ matrix_point_compatibility → 0 < a →
    (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 → complex_differential_factor τ ∈ F →
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 12 * Module.finrank ℚ F ∧ complex_differential_factor ((a : ℂ) * τ) ∈ F' ∧
          ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ)

def period_point_stability_of_lattice_relation : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l β : ℂ) (hl : l ∈ F), β ∈ F → β ≠ 0 →
    ∀ L : PeriodPair, residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∀ w : ℂ, (∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice) →
      ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
        marked_affine_point_map σ l (hF l hl) (period_point L l w) ∈ AddSubgroup.zmultiples (period_point L l w)

def weierstrass_coordinate_condition_4 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ fixed_subfield : IntermediateField ℚ ℂ, FiniteDimensional ℚ fixed_subfield → ∀ (h_lt_532 : ℂ) (b c : ℤ), h_lt_532 ∈ matrix_point_compatibility →
      h_lt_532 ^ 2 + (b : ℂ) * h_lt_532 + (c : ℂ) = 0 → complex_differential_factor h_lt_532 ∈ fixed_subfield →
      (∃ r ∈ fixed_subfield, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) →
        ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
          (8 * (6 * (Module.finrank ℚ fixed_subfield : ℝ)) *
            (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * Module.finrank ℚ fixed_subfield) : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + C) ^ 4

def level_subgroup : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : ℂ, x ∈ F → IsCM_1 x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ log_product_ratio_le_matrix_bound A B (Module.finrank ℚ F) C ∧ complex_polynomial_relation N x x

def modular_degree_bounds_of_two_cases : Prop := assemble_complex_blocks → level_subgroup → EllipticFunctionArithmetic.galois_integral_coordinate

def weierstrass_arithmetic_condition_7 : Prop :=
  extend_with_witnesses ∧ weierstrass_series_ideal ∧ exists_legendre_parameter_bounded_degree ∧ period_point_galois_stability ∧ legendre_invariant_eq_map_j ∧ weierstrass_condition_of_non_cm ∧ elliptic_level_power_bound ∧ elliptic_model_condition_1 ∧ assemble_complex_blocks ∧
    weierstrass_integral_model ∧ period_point_stability_of_lattice_relation ∧ weierstrass_coordinate_condition_4 ∧ level_subgroup ∧ modular_degree_bounds_of_two_cases

def weierstrass_number_field_condition_7 : Prop := EllipticFunctionArithmetic.C.period_function_space → EllipticFunctionArithmetic.P.complex_sequence_estimate → EllipticFunctionArithmetic.P.continuous_derivative_bound_3 → EllipticFunctionArithmetic.J.polynomial_matrix_identity_and_normalization → weierstrass_arithmetic_condition_7

theorem period_pair_self_zero (L : PeriodPair) : period_pair_compatibility_1 L L 0 := fun z =>
  ⟨fun h => ⟨0, by simpa using h⟩, fun ⟨k, hk⟩ => by simpa using hk⟩

theorem complex_polynomial_relation_id (N : ℕ) (x y : ℂ) (h : complex_polynomial_relation N x y) :
    complex_polynomial_relation N ((RingHom.id ℂ) x) ((RingHom.id ℂ) y) := h

theorem map_of_real_mul_zero (σ : ℂ →+* ℂ) (l : ℂ) : map_of_real_mul σ l 0 = 0 := map_zero _

theorem log_product_ratio_bound_nonneg (A : ℝ) (B d : ℕ) (C : ℝ) : 0 ≤ log_product_ratio_le_matrix_bound A B d C := by
  unfold log_product_ratio_le_matrix_bound
  positivity

end

end EllipticFunctionArithmetic.G

module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ConfigurationMapNormalization_M39691
public import P.ExistsThresholdBound_M60244
public import P.ExistsLargeGeneratedParameter_M64965
public import P.CardResidueFamilyBound_M41504
public import P.WeightBoundOfPointwiseLe_M11702
public import P.DistNormalizeLeOfZero_M88122
public import P.NormalizeEqSelfOfZero_M27767

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisFamily_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_sub_le_dist_mul_dist {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L} (S : EquivariantResidueModel h c p) (y y' : h.W.M.F) {n : S.X}
    (hn : S.compact_chart_density_gluing n = 0) : |S.b y n - S.b y' n| ≤ dist y y' * dist n ProjectiveKobayashiChain.o := by
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass
  have key := (S.exists_alg_closed_valuation_extension.filtration_projection_properties y y').2.2.2.2 n ProjectiveKobayashiChain.o hn S.exists_alg_closed_valuation_extension.map_origin_eq_zero
  rw [S.exists_alg_closed_valuation_extension.base_value_eq_zero, S.exists_alg_closed_valuation_extension.base_value_eq_zero, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (Ari_102.Mri_100.dist_normalize_le_of_zero h_loc_18941 y y') dist_nonneg)

theorem basepoint_dist_le_bound {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L} (S : EquivariantResidueModel h c p) (y : h.W.M.F) :
    dist (S.exists_fixed_tripotent_of_idempotent y) ProjectiveKobayashiChain.o ≤ isi_100 y := by
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass
  exact le_trans (le_of_eq (S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value y)) (Ari_102.Mri_100.size_le_of_bounded_filtration h_loc_18941 y)

theorem pow_le_rpow_of_nonneg {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ (120 : ℕ) ≤ x ^ (4 * (a + 30)) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)

theorem ceil_log_sq_bounds {x : ℝ} (hx : 16 ≤ x) :
    ⌈x⌉₊ ≤ ⌈x * Real.log x ^ 2⌉₊ ∧ ((⌈x * Real.log x ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have level_ne_one : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
    rwa [Real.log_exp] at h
  have h_le_2154 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hsq : 1 ≤ Real.log x ^ 2 := by nlinarith
  have h_le_1978 : Real.log x ^ 2 ≤ x ^ 2 := by nlinarith
  refine ⟨Nat.ceil_mono (by nlinarith), ?_⟩
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ x * Real.log x ^ 2)
  have hx3 : x * Real.log x ^ 2 ≤ x ^ 3 := by nlinarith
  have h1 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  linarith

theorem mul_error_le_eighth {x I d r s : ℝ} (hx : 16 ≤ x) (hI : 0 ≤ I) (hr0 : 0 ≤ r) (hs : 0 ≤ s)
    (has_deriv_at_linear_mul_difference : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hr : r ≤ s * Real.sqrt I * x ^ 2) :
    d * r ≤ I * s * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have hu : x ^ (-25 : ℝ) = (x ^ (-(25 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h0 : 0 ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by positivity
  have h_le_4336 : d ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hI, ← hu]; exact has_deriv_at_linear_mul_difference
    nlinarith
  have hlo_102 : x ^ (-(25 : ℝ) / 2) * x ^ 2 ≤ x ^ (-8 : ℝ) / 8 := by
    have h2 : x ^ 2 = x ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have has_independent_restrictions : 16 ≤ x ^ ((5 : ℝ) / 2) := by
      calc (16 : ℝ) ≤ x := hx
        _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h_loc_21054 : x ^ (-(25 : ℝ) / 2) * x ^ (2 : ℝ) = x ^ (-8 : ℝ) * (x ^ ((5 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; norm_num
    have hinv : (x ^ ((5 : ℝ) / 2))⁻¹ ≤ 1 / 8 := by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) has_independent_restrictions).trans (by norm_num)
    have h_loc_9582 : 0 ≤ x ^ (-8 : ℝ) := by positivity
    rw [h2, h_loc_21054]
    nlinarith
  have h_mem_2399 : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hI
  calc d * r ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) * (s * Real.sqrt I * x ^ 2) :=
        mul_le_mul h_le_4336 hr hr0 h0
    _ = (Real.sqrt I * Real.sqrt I) * s * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by ring
    _ = (I * s) * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by rw [h_mem_2399]
    _ ≤ (I * s) * (x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left hlo_102 (by positivity)
    _ = I * s * x ^ (-8 : ℝ) / 8 := by ring

theorem scaled_inv_sq_bound {x Z q₀ P I minpoly_eq_of_monic_irreducible h β : ℝ} (hx : 16 ≤ x) (int_109 : x ^ (120 : ℕ) ≤ Z) (hq₀ : 1 ≤ q₀)
    (hP : P ≤ q₀ ^ 2) (hP0 : 0 < P) (hI : 1 ≤ I) (parabolic_lie_automorphism_iff_real : 1 ≤ minpoly_eq_of_monic_irreducible) (hh : 0 < h) (hβ : β = h * x / q₀ ^ 3) :
    β * Z * (Z ^ 2)⁻¹ ≤ I * (minpoly_eq_of_monic_irreducible * (h * x) / P) * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have h_le_3716 : 0 < x ^ 8 := by positivity
  have h_le_5337 : 8 * x ^ 8 ≤ Z := by
    have hsplit : x ^ (120 : ℕ) = x ^ 8 * x ^ 112 := by rw [← pow_add]
    have h_le_6902 : 8 ≤ x ^ 112 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    nlinarith
  have h_diff : 0 < Z := by linarith
  have tan_101 : 0 < q₀ := by linarith
  have hneg : x ^ (-8 : ℝ) = (x ^ 8)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hq3 : q₀ ^ 2 ≤ q₀ ^ 3 := pow_le_pow_right₀ hq₀ (by norm_num)
  have hlhs : β * Z * (Z ^ 2)⁻¹ = h * x / (q₀ ^ 3 * Z) := by rw [hβ]; field_simp
  rw [hlhs, hneg]
  have hc : P * (8 * x ^ 8) ≤ q₀ ^ 3 * Z := mul_le_mul (hP.trans hq3) h_le_5337 (by positivity) (by positivity)
  calc h * x / (q₀ ^ 3 * Z) ≤ h * x / (P * (8 * x ^ 8)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hc
    _ ≤ (I * minpoly_eq_of_monic_irreducible) * (h * x / (P * (8 * x ^ 8))) := le_mul_of_one_le_left (by positivity) (by nlinarith)
    _ = I * (minpoly_eq_of_monic_irreducible * (h * x) / P) * (x ^ 8)⁻¹ / 8 := by field_simp

theorem parameter_scale_estimate {x Z T q₀ P I minpoly_eq_of_monic_irreducible h a : ℝ} (hx : 16 ≤ x) (ha : 0 ≤ a)
    (int_109 : q₀ ^ 3 * x ^ (4 * (a + 30)) ≤ Z) (hT : Z ≤ T) (hq₀ : 1 ≤ q₀) (hP : 1 ≤ P) (hI1 : 1 ≤ I)
    (hI : I ≤ x ^ a) (h_le_5363 : 0 ≤ minpoly_eq_of_monic_irreducible) (parabolic_lie_automorphism_iff_real : minpoly_eq_of_monic_irreducible ≤ 2 * x ^ 3) (hh : 0 < h) :
    minpoly_eq_of_monic_irreducible * (h * x) / P * Real.sqrt I * x ^ 2 ≤ h * x / q₀ ^ 3 * Z * T := by
  have hx0 : 0 < x := by linarith
  have tan_101 : 0 < q₀ := by linarith
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have hhx : 0 < h * x := by positivity
  have h_mem_2399 : Real.sqrt I ≤ I := by
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ I), Real.sqrt_nonneg I]
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have h_loc_15676 : x ^ (4 * (a + 30)) = x ^ a * x ^ (3 * a + 120) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have h120 : x ^ (120 : ℕ) ≤ x ^ (3 * a + 120) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h5 : 2 * x ^ 5 ≤ x ^ (120 : ℕ) := by
    have hsplit : x ^ (120 : ℕ) = x ^ 5 * x ^ 115 := by rw [← pow_add]
    have h_le_1423 : 2 ≤ x ^ 115 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    have : 0 < x ^ 5 := by positivity
    nlinarith
  have map_zeta_ratio : x ^ (4 * (a + 30)) ≤ Z / q₀ ^ 3 := by rw [le_div_iff₀ hq3]; linarith
  have pol_110 : 1 ≤ T := by
    have : 1 ≤ q₀ ^ 3 * x ^ (4 * (a + 30)) := by
      have h1 : 1 ≤ q₀ ^ 3 := one_le_pow₀ hq₀
      have h2 : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow (by linarith) (by linarith)
      nlinarith
    linarith
  have hs0 : 0 ≤ Real.sqrt I := Real.sqrt_nonneg I
  have h_le_3455 : 0 ≤ Z := (mul_nonneg hq3.le (Real.rpow_nonneg hx0.le _)).trans int_109
  calc minpoly_eq_of_monic_irreducible * (h * x) / P * Real.sqrt I * x ^ 2 ≤ minpoly_eq_of_monic_irreducible * (h * x) * I * x ^ 2 := by
        have : minpoly_eq_of_monic_irreducible * (h * x) / P ≤ minpoly_eq_of_monic_irreducible * (h * x) := div_le_self (by positivity) hP
        gcongr
    _ ≤ 2 * x ^ 3 * (h * x) * x ^ a * x ^ 2 := by gcongr
    _ = (h * x) * (x ^ a * (2 * x ^ 5)) := by ring
    _ ≤ (h * x) * (x ^ a * x ^ (3 * a + 120)) := by gcongr; linarith
    _ = (h * x) * x ^ (4 * (a + 30)) := by rw [h_loc_15676]
    _ ≤ (h * x) * (Z / q₀ ^ 3) := by gcongr
    _ ≤ (h * x) * (Z / q₀ ^ 3) * T :=
        le_mul_of_one_le_right (mul_nonneg hhx.le (div_nonneg h_le_3455 hq3.le)) pol_110
    _ = h * x / q₀ ^ 3 * Z * T := by ring

theorem exists_threshold_for_auxiliary_residue_bound (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p ∈ R.lie_102, ∀ v : Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L, (∀ b, (R.L' p).witt_root_prime_sum_condition GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) (v b)) →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      haveI := GeneratedFunctionAlgebra.modulus_ne_zero
      ∑ k, (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
          ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 v X SiegelGeometryCoreHypotheses)) - GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 4 ≤
        (R.equivariant_residue_model p.1).b (R.padic_family_element X) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 v X SiegelGeometryCoreHypotheses)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := ExtendedRiemannHypothesis_1.AdelicMeasure.coordinate_family_card_le (L := L) 1 2
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨continuous_dbar_norm_sq_sum, hD⟩ := ExtendedRiemannHypothesis_1.GaloisGrowth.exists_threshold_bound (L := L) β₀ A a K₀ Q cH
  obtain ⟨coordinate_field_const, hP⟩ := ExtendedRiemannHypothesis_1.ArchimedeanEstimates.eventually_arithmetic_estimate (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cS cF) (max (max continuous_dbar_norm_sq_sum coordinate_field_const) 1), fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  have h_mem_2040 : cS ≤ h_arg_5990 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_arg_5637
  have h_loc_22875 : cF ≤ h_arg_5990 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_arg_5637
  have derivation_mem_2 : continuous_dbar_norm_sq_sum ≤ h_arg_5990 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) h_arg_5637
  have h_loc_11310 : coordinate_field_const ≤ h_arg_5990 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) h_arg_5637
  have h_le_575 : 1 ≤ h_arg_5990 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_arg_5637
  obtain ⟨modular_invariant_identity, hxF⟩ := hF h_arg_5990 h_loc_22875 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨witt_polynomial_substitution, hxD⟩ := hD h_arg_5990 derivation_mem_2 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨coordinate_field_variable, hxP⟩ := hP h_arg_5990 h_loc_11310 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max modular_invariant_identity witt_polynomial_substitution) (max coordinate_field_variable 16), ?_⟩
  intro GeneratedFunctionAlgebra R hx p hp v wed_100 X SiegelGeometryCoreHypotheses h_le_664
  have := GeneratedFunctionAlgebra.modulus_ne_zero
  have h_le_1419 : modular_invariant_identity ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_mem_1651 : witt_polynomial_substitution ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_lt_1102 : coordinate_field_variable ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_loc_22074 : 16 ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  obtain ⟨exists_chain_preimage, -, -, -, h_loc_5708, -, -, -, -, -, hcard, -⟩ := hxF GeneratedFunctionAlgebra R h_le_1419
  have hp' := hp
  simp only [AuxiliaryParameterBounds.lie_102, Finset.mem_filter, Finset.mem_attach, true_and] at hp'
  have h_loc_3991 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact_mod_cast h.2
    · exfalso; have := R.q_le_initial_bound; omega
  have h5 : 5 ≤ (p.1.1.P : ℕ) := (R.L' p).five_le_of_matrix_bound
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have h_le_4740 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have hI1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  have h_diff : (0 : ℝ) < R.Z := by linarith [R.number_field_measure_eq]
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (pow_pos h_diff _) R.scale_pow_le_height
  have h_le_2458 : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_loc_23255 : (R.q₀ : ℝ) ^ 3 * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      pow_le_pow_right₀ h_le_4740 (by omega)
    have h2 : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by positivity
    exact (mul_le_mul_of_nonneg_right h1 h2).trans R.power_product_le_z
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ h_le_4740
  have h_loc_23508 : GeneratedFunctionAlgebra.x ^ (120 : ℕ) ≤ R.Z := by
    have h1 := pow_le_rpow_of_nonneg (by linarith : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x) R.parameter_nonneg
    exact h1.trans ((le_mul_of_one_le_left (by positivity) hq3).trans h_loc_23255)
  obtain ⟨h_le_2224, h_arg_9911⟩ := ceil_log_sq_bounds h_loc_22074
  have h_le_4403 : ⌈GeneratedFunctionAlgebra.x⌉₊ ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := h_le_2224
  have h_loc_20731 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ 3 := h_arg_9911
  have h_le_2206 : 1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := lt_of_lt_of_le (Nat.ceil_pos.2 hx0) h_le_4403
  have h3 : 2 * GeneratedFunctionAlgebra.x ^ 3 ≤ GeneratedFunctionAlgebra.x ^ (120 : ℕ) := by
    have hsplit : GeneratedFunctionAlgebra.x ^ (120 : ℕ) = GeneratedFunctionAlgebra.x ^ 3 * GeneratedFunctionAlgebra.x ^ 117 := by rw [← pow_add]
    have h_le_6883 : 2 ≤ GeneratedFunctionAlgebra.x ^ 117 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x) (by norm_num))
    have : 0 < GeneratedFunctionAlgebra.x ^ 3 := by positivity
    nlinarith
  have h_loc_4474 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ R.Z := (h_loc_20731.trans h3).trans h_loc_23508
  have h_loc_9256 : ∀ k, (R.L' p).EncodingSizeBounds GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q := by
    intro k
    unfold BlowupSequenceOpenCover.EncodingSizeBounds
    refine ⟨h_le_2206, ?_, h_loc_4474, ?_, h_loc_5708⟩
    · have : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ (R.sc'.n : ℝ) := h_loc_4474.trans R.scale_identity
      exact_mod_cast this
    · refine ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10.weight_bound_of_pointwise_le _ (fun τ j => ?_)
      have h := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.normalized_action_compare (exists_chain_preimage p (R.differential_coordinate_index k)) ⟨k, rfl⟩ τ j
      have hn : GeneratedFunctionAlgebra.sc.n ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by rw [GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq]; exact h_le_4403
      exact h.trans hn
  have h_loc_16045 := h_le_664
  unfold AuxiliaryParameterBounds.padic_coordinate_compatibility at h_loc_16045
  have h_loc_17488 : (R.L' p).coordinate_extension_condition (q := fun _ => GeneratedFunctionAlgebra.q) X := by
    unfold BlowupSequenceOpenCover.coordinate_extension_condition
    first
      | exact Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_16045
      | exact Ari_102.PrimeLocalAnalysis.siegel_uniformization_fst_of_prod_1 h_loc_16045
      | exact Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.exists_level_three_translate h_loc_16045
  have h_loc_852 : (R.L' p).AffineRelationSystem cS := BlowupSequenceOpenCover.AffineRelationSystem.mono h_mem_2040 (R.local_affine_relations p.1 p.2)
  have h_loc_19068 : (Fintype.card R.FinitePadicDifferentialData : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have hvol : (R.equivariant_residue_model p.1).compact_chart_density_gluing ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 v X SiegelGeometryCoreHypotheses)) = 0 :=
    ((R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.filtration_projection_properties (R.local_differential_average p.1 p.2 v X SiegelGeometryCoreHypotheses) 0).2.1
  have hr : dist ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 v X SiegelGeometryCoreHypotheses)) ProjectiveKobayashiChain.o ≤
      GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 2 :=
    (basepoint_dist_le_bound _ _).trans (hxP GeneratedFunctionAlgebra R h_lt_1102 p hp v wed_100 X SiegelGeometryCoreHypotheses h_le_664)
  have h_lt_1188 : 0 < R.β := by
    rw [R.β_eq]; exact div_pos (mul_pos hh hx0) (pow_pos (by linarith) 3)
  have h_mem_1180 : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold BlowupSequenceOpenCover.A
    have hg : (R.L' p).g.β = R.β := R.place_beta_eq p.1 p.2
    rw [hg]
    exact Real.coe_toNNReal _ (mul_pos h_lt_1188 h_diff).le
  have h_le_5885 : R.Z ≤ R.sc'.T := by
    have h_le_6816 : h_arg_5990 ≤ (R.L' p).nat_matrix_to_real ∧ R.Z ^ h_arg_5990 ≤ R.sc'.T ∧ _ := R.local_affine_relations p.1 p.2
    exact (le_self_pow₀ (by linarith [R.number_field_measure_eq]) (by omega)).trans h_le_6816.2.1
  have h_loc_12586 : GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 = GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x) / ((p.1.1.P : ℕ) : ℝ) := rfl
  have hT : dist ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 v X SiegelGeometryCoreHypotheses)) ProjectiveKobayashiChain.o ≤
      ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [h_mem_1180]
    refine hr.trans ?_
    rw [h_loc_12586, R.β_eq]
    exact parameter_scale_estimate h_loc_22074 R.parameter_nonneg h_loc_23255 h_le_5885 h_le_4740 hP1 hI1 GeneratedFunctionAlgebra.mem_section_of_mem_ideal (Nat.cast_nonneg _) h_loc_20731 hh
  have h1 : ∑ k, (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
        ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 v X SiegelGeometryCoreHypotheses)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
      (R.equivariant_residue_model p.1).b (prime_power_fiber_scaling_finset_sum Finset.univ fun k =>
          R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
        ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 v X SiegelGeometryCoreHypotheses)) :=
    hS (R.L' p) h_loc_852 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (fun k => (R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) (fun _ => GeneratedFunctionAlgebra.q) X
      h_loc_19068 h_loc_9256 h_loc_17488 _ hvol hT
  have h2 := pairing_sub_le_dist_mul_dist (R.equivariant_residue_model p.1) (R.padic_family_element X) (prime_power_fiber_scaling_finset_sum Finset.univ fun k =>
      R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k)) hvol
  have h2' := (abs_le.1 h2).1
  have has_deriv_at_linear_mul_difference := hxD GeneratedFunctionAlgebra R h_mem_1651 p X SiegelGeometryCoreHypotheses h_le_664
  have h_le_2190 : 0 ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 := by
    rw [h_loc_12586]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_pos hh hx0).le) (Nat.cast_nonneg _)
  have height_bound_prod := mul_error_le_eighth h_loc_22074 (by linarith) dist_nonneg h_le_2190 has_deriv_at_linear_mul_difference hr
  have hbase : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 8 := by
    rw [h_mem_1180]
    exact scaled_inv_sq_bound h_loc_22074 h_loc_23508 h_le_4740 h_loc_3991 (by linarith) hI1 (by exact_mod_cast h_le_2206) hh R.β_eq
  linarith

end ExtendedRiemannHypothesis_1.GaloisFamily_1

end

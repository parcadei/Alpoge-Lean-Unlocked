module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.PairedCoordinateValue_M45825
public import P.ConfigurationMapNormalization_M39691

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisFamily_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem valuation_comparison_of_linear_forms :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p : R.supp,
      haveI := GeneratedFunctionAlgebra.modulus_ne_zero
      (∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
        (R.L' p).galois_coordinate_compatibility_1 3 R.differential_coordinate_index GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q R.q' X SiegelGeometryCoreHypotheses) ∧
      (R.L' p).RelativeDifferentialPointData GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) GeneratedFunctionAlgebra.q ∧ (R.L' p).RelativeDifferentialPointData GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) R.q' ∧
      ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 ∧ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 ∧
      (Fintype.card R.FinitePadicDifferentialData : ℝ) * ((R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹) ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 2 ∧
      0 ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₀, h_ne_zero_818⟩ := hF h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max x₀ 3, fun GeneratedFunctionAlgebra R hx p => ?_⟩
  have hx0 : x₀ ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, h_le_5948, h_arg_13441, hSd, -, -, hdi_100, hcard, h_loc_12374⟩ := h_ne_zero_818 GeneratedFunctionAlgebra R hx0
  obtain ⟨h4, hS', h_le_4702, h_le_6923⟩ := hSd p
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have map_zeta_ratio : (1 : ℝ) ≤ R.Z := by linarith [R.number_field_measure_eq]
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_loc_14989 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.two_le
  have ha := R.parameter_nonneg
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have hxpos : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
  have h_loc_15422 : GeneratedFunctionAlgebra.x ^ (120 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_le_2617 : GeneratedFunctionAlgebra.x ^ a ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_loc_19084 : GeneratedFunctionAlgebra.x ^ (120 : ℝ) = GeneratedFunctionAlgebra.x ^ (120 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have h_ne_zero_646 : (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h_loc_1367 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := one_le_pow₀ (by linarith)
  have h_loc_23255 : (R.q₀ : ℝ) ^ 10 * GeneratedFunctionAlgebra.x ^ (120 : ℕ) ≤ R.Z := by
    calc (R.q₀ : ℝ) ^ 10 * GeneratedFunctionAlgebra.x ^ (120 : ℕ)
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
          rw [← h_loc_19084]; exact mul_le_mul h_ne_zero_646 h_loc_15422 (by positivity) (by positivity)
      _ ≤ R.Z := R.power_product_le_z
  have h_le_7687 : GeneratedFunctionAlgebra.x ^ a ≤ R.Z := by
    calc GeneratedFunctionAlgebra.x ^ a ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := h_le_2617
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) (h_loc_1367.trans h_ne_zero_646)
      _ ≤ R.Z := R.power_product_le_z
  have hle_124 : 0 < Real.log GeneratedFunctionAlgebra.x := Real.log_pos (by linarith)
  have exh_100 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_le_2206 : 1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := Nat.one_le_ceil_iff.2 (by positivity)
  have h_loc_18925 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ 3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 by positivity)
    have exc_100 : Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 2 := pow_le_pow_left₀ hle_124.le exh_100 2
    have hm : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) = (⌈GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2⌉₊ : ℝ) := rfl
    have h_loc_11703 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 3 := one_le_pow₀ hx1
    nlinarith
  have h_le_6010 : GeneratedFunctionAlgebra.x ^ 3 ≤ GeneratedFunctionAlgebra.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have h_le_1715 : GeneratedFunctionAlgebra.x ^ 8 ≤ GeneratedFunctionAlgebra.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have h_loc_24575 : (R.q₀ : ℝ) ^ 3 * 2 ≤ (R.q₀ : ℝ) ^ 10 := by
    have h7 : (2 : ℝ) ^ 7 ≤ (R.q₀ : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) h_loc_14989 7
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    rw [show (10 : ℕ) = 3 + 7 from rfl, pow_add]; nlinarith
  have h_loc_17639 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    have h_loc_24277 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_loc_24575 h_loc_24277]
  have h_le_3514 : 2 * GeneratedFunctionAlgebra.x ^ 8 ≤ R.Z := by
    have h_loc_24277 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_loc_24575 h_loc_24277, one_le_pow₀ (M₀ := ℝ) (show (1:ℝ) ≤ R.q₀ by linarith) (n := 3)]
  have h_loc_4474 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ R.Z := by
    have : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h_loc_23581 : R.Z ≤ R.Z ^ 3 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have h_loc_11658 := (R.pl p.1 p.2).five_le_of_matrix_bound
  have h_loc_3991 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ R.q₀ := by linarith
    rcases (R.mem_supp p.1).1 p.2 with ⟨-, h⟩ | h
    · have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h
      exact this.trans (pow_le_pow_right₀ tangent_size_one_of_height_axioms (by norm_num))
    · have hQ : ((p.1.1.P : ℕ) : ℝ) ≤ R.q₀ := by
        have h1 : (p.1.1.P : ℕ) ≤ R.q₀ := by
          rw [h]; exact le_of_lt (lt_of_le_of_lt R.q_le_initial_bound R.threshold_lt_initial_q)
        exact_mod_cast h1
      exact hQ.trans (le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num))
  have h_lt_117 : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (p.1.1.P : ℕ))
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (pow_pos (by linarith) _) R.scale_pow_le_height
  have ha₀ : 0 < GeneratedFunctionAlgebra.a₀ := mul_pos hh hxpos
  have hβ : (R.L' p).g.β = GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show (R.L' p).g.β = R.β from R.place_beta_eq p.1 p.2, R.β_eq]; rfl
  have h_loc_12586 : GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 = GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have h_le_2190 : 0 ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 := by rw [h_loc_12586]; positivity
  have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have h_le_3597 : (R.L' p).g.β ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 := by
    rw [hβ, h_loc_12586]
    calc GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3 ≤ GeneratedFunctionAlgebra.a₀ / ((p.1.1.P : ℕ) : ℝ) := div_le_div_of_nonneg_left ha₀.le h_lt_117 h_loc_3991
      _ ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ / ((p.1.1.P : ℕ) : ℝ) := by
          gcongr; exact le_mul_of_one_le_left ha₀.le (by exact_mod_cast h_le_2206)
  have h_le_4341 : GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 ≤ ((R.L' p).A : ℝ) := by
    have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z := by
      show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
      rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]; rfl
    rw [hA, hβ, h_loc_12586]
    calc GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ / ((p.1.1.P : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ := div_le_self (by positivity) hP1
      _ = (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * (R.q₀ : ℝ) ^ 3) * (GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3) := by field_simp
      _ ≤ R.Z * (GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h_loc_17639 (by positivity)
      _ = GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z := by ring
  refine ⟨fun X SiegelGeometryCoreHypotheses h_le_664 => ?_, ?_, hS', ?_, h_le_4341, h_le_3597, ?_, h_le_2190⟩
  · have exists_normalized_moment_derivative : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) ≤ R.Z := by
      have hP := (R.pl p.1 p.2).pow_le
      have h5 : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) < (5 : ℝ) ^ Fintype.card GeneratedFunctionAlgebra.w.D := by
        exact_mod_cast Nat.lt_pow_self (by norm_num)
      have h_le_825 : (5 : ℝ) ^ Fintype.card GeneratedFunctionAlgebra.w.D ≤ ((p.1.1.P : ℕ) : ℝ) ^ Fintype.card GeneratedFunctionAlgebra.w.D :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h_loc_11658) _
      linarith
    have tan_101 : (0 : ℝ) < GeneratedFunctionAlgebra.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne GeneratedFunctionAlgebra.q)
    have h_ne_zero_1227 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
    have hlq : 0 ≤ Real.log GeneratedFunctionAlgebra.q := by linarith [GeneratedFunctionAlgebra.sq_le_log, sq_nonneg GeneratedFunctionAlgebra.x]
    have h_le_2228 : Real.log GeneratedFunctionAlgebra.q ≤ R.Z := by
      have h2 : GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
      have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have rat_norm_inv_two_le_one : (2 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := by linarith
      have h3 : 2 * GeneratedFunctionAlgebra.x ^ (120 : ℕ) ≤ (R.q₀ : ℝ) ^ 10 * GeneratedFunctionAlgebra.x ^ (120 : ℕ) :=
        mul_le_mul_of_nonneg_right rat_norm_inv_two_le_one (by positivity)
      linarith [GeneratedFunctionAlgebra.log_modulus_le]
    have h_loc_2342 : (GeneratedFunctionAlgebra.I : ℝ) ≤ R.Z := GeneratedFunctionAlgebra.mem_section_of_mem_ideal.trans h_le_7687
    have hτ1 : R.sc'.τ ≤ 1 := by
      have h1 := R.sc'.tau_eq_1
      have he := R.sc'.linear_count_le_log_cube
      have hT := R.sc'.hundred_le_thirtieth_power
      have he0 := R.sc'.ramification_index_pos
      have h2 : R.sc'.e / R.sc'.T ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : 1 / R.sc'.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have h3 : (R.sc'.e / R.sc'.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h2
      linarith
    have h_loc_5769 : Real.log R.q' ≤ Real.log GeneratedFunctionAlgebra.q ∨ Fintype.card GeneratedFunctionAlgebra.w.D = 0 := by
      rcases Nat.eq_zero_or_pos (Fintype.card GeneratedFunctionAlgebra.w.D) with h0 | h0
      · exact Or.inr h0
      · left
        apply Real.log_le_log h_ne_zero_1227
        have h_diff_75 : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * R.q' ≤ GeneratedFunctionAlgebra.q := by
          have h1 : R.sc'.τ * GeneratedFunctionAlgebra.q / 32 ≤ GeneratedFunctionAlgebra.q := by
            have := mul_le_mul_of_nonneg_right hτ1 tan_101.le
            linarith
          exact hdi_100.trans h1
        have : (1 : ℝ) ≤ Fintype.card GeneratedFunctionAlgebra.w.D := by exact_mod_cast h0
        exact (le_mul_of_one_le_left h_ne_zero_1227.le this).trans h_diff_75
    have htop : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      unfold BlowupSequenceOpenCover.top
      push_cast
      have h_le_6563 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ map_zeta_ratio (by norm_num)).trans (Nat.le_ceil _)
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 h_le_6563
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ (((R.L' p).P : ℕ) : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
          apply pow_le_pow_left₀ (Real.exp_pos 1).le
          have he := Real.exp_one_lt_d9
          have : (5 : ℝ) ≤ (((R.L' p).P : ℕ) : ℝ) := by exact_mod_cast h_loc_11658
          linarith
    refine ⟨h_le_2206, h_loc_4474, h_le_664, ?_, ?_, ?_, ?_, h_le_5948, h_arg_13441, hdi_100, ?_, h_le_4702⟩
    · show ((Fintype.card (Fin GeneratedFunctionAlgebra.I) : ℕ) : ℝ) ≤ R.Z ^ 3
      rw [Fintype.card_fin]; linarith
    · exact hcard.trans h_loc_23581
    · exact h_loc_12374.trans h_loc_23581
    · show (Fintype.card (Fin GeneratedFunctionAlgebra.I) : ℝ) * Fintype.card GeneratedFunctionAlgebra.w.D * Real.log R.q' ≤ R.Z ^ 3
      simp only [Fintype.card_fin]
      rcases h_loc_5769 with h | h
      · have key : ∀ i exists_continuous_polynomial_divided_difference l l' z : ℝ, 0 ≤ i → 0 ≤ exists_continuous_polynomial_divided_difference → 0 ≤ l → l' ≤ l → i ≤ z → exists_continuous_polynomial_divided_difference ≤ z → l ≤ z →
            i * exists_continuous_polynomial_divided_difference * l' ≤ z ^ 3 := by
          intro i exists_continuous_polynomial_divided_difference l l' z hi h_diff_20 hl hll h_loc_19008 h_lt_573 h_loc_12021
          have hz : 0 ≤ z := le_trans hi h_loc_19008
          have h1 : i * exists_continuous_polynomial_divided_difference * l' ≤ i * exists_continuous_polynomial_divided_difference * l := mul_le_mul_of_nonneg_left hll (mul_nonneg hi h_diff_20)
          have h2 : i * exists_continuous_polynomial_divided_difference ≤ z * z := mul_le_mul h_loc_19008 h_lt_573 h_diff_20 hz
          have h3 : i * exists_continuous_polynomial_divided_difference * l ≤ z * z * z := mul_le_mul h2 h_loc_12021 hl (mul_nonneg hz hz)
          calc i * exists_continuous_polynomial_divided_difference * l' ≤ z * z * z := h1.trans h3
            _ = z ^ 3 := by ring
        exact key _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlq h h_loc_2342 exists_normalized_moment_derivative h_le_2228
      · have h0 : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) = 0 := Nat.cast_eq_zero.2 h
        calc (GeneratedFunctionAlgebra.I : ℝ) * Fintype.card GeneratedFunctionAlgebra.w.D * Real.log R.q' = 0 := by rw [h0]; ring
          _ ≤ R.Z ^ 3 := pow_nonneg (zero_le_one.trans map_zeta_ratio) 3
    · have h1 : ((GeneratedFunctionAlgebra.q * (R.L' p).Υ : ℕ) : ℝ) ≤ ((R.L' p).top : ℝ) := by
        push_cast; exact h_le_6923.trans htop
      exact_mod_cast h1
  · obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := h4
    have h_le_5649 : 5 ≤ (R.L' p).P := h_loc_11658
    have h_le_468 : 1 ≤ (R.L' p).Υ := Nat.one_le_pow _ _ (by omega)
    refine ⟨?_, ?_, mul_vec_eq_zero_of_det_ne_zero⟩
    · have h_loc_19922 : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast h_le_468
      have tan_101 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.q := Nat.cast_nonneg _
      rcases le_or_gt 0 ((R.L' p).sc.Y ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible) with hY | hY
      · have : ((R.L' p).Υ : ℝ) ^ 2 ≤ ((R.L' p).Υ :    ℝ) ^ 4 := pow_le_pow_right₀ h_loc_19922 (by norm_num)
        nlinarith
      · nlinarith [sq_nonneg ((R.L' p).Υ : ℝ)]
    · have hP1 : 1 ≤ (R.L' p).P := by omega
      calc (R.L' p).P ^ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) * (R.L' p).Υ ^ 2 ≤ (R.L' p).P ^ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * (R.L' p).Υ ^ 4 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (Nat.div_le_self _ _)) (Nat.pow_le_pow_right h_le_468 (by norm_num))
        _ ≤ GeneratedFunctionAlgebra.q := s2
  · have : (((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by exact_mod_cast Nat.div_le_self _ _
    change (((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℕ) : ℝ) ≤ R.Z ^ 3
    linarith
  · have h_le_3716 : GeneratedFunctionAlgebra.x ^ (-8 : ℝ) = (GeneratedFunctionAlgebra.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hxpos.le]; norm_cast
    have h_lt_305 : 0 < R.Z := by linarith
    change (Fintype.card R.FinitePadicDifferentialData : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹) ≤ _
    rw [h_le_3716]
    calc (Fintype.card R.FinitePadicDifferentialData : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹)
        ≤ R.Z * (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * (R.Z ^ 2)⁻¹) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right h_le_3597 (by positivity)) (by rw [hβ]; positivity)
            (by linarith)
      _ = GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 / R.Z := by field_simp
      _ ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 / (2 * GeneratedFunctionAlgebra.x ^ 8) := div_le_div_of_nonneg_left h_le_2190 (by positivity) h_le_3514
      _ = GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * (GeneratedFunctionAlgebra.x ^ 8)⁻¹ / 2 := by field_simp

end ExtendedRiemannHypothesis_1.GaloisFamily_1

end

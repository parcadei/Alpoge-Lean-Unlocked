module
public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ConfigurationMapNormalization_M39691
public import P.GaloisCountingBounds_M46463
public import P.FlatSumLe_M33625
public import P.WeightBoundOfPointwiseLe_M11702
public import P.BilinearFormLowerBound_M42036
public import P.PolarFamilyComparison_M02951

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisGrowth

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem preserves_local_polynomial_products : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c : ℕ) (B : ℝ)
    (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p : R.supp,
      (R.L' p).preserves_product_and_polynomial * (R.L' p).g.η + (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).arithmetic_measure_constant + 2 * (R.L' p).g.η) ≤
        8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have exi_115 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp exi_115
  refine ⟨x₀, ?_⟩
  intro eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B GeneratedFunctionAlgebra R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ GeneratedFunctionAlgebra.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  have hxpos : 0 < GeneratedFunctionAlgebra.x := by linarith
  have h_loc_23286 : 2 ≤ Real.log GeneratedFunctionAlgebra.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.parameter_nonneg
  have h_mem_1800 : (1 : ℝ) ≤ cH := by exact_mod_cast R.one_le_height_constant
  set CartierOperator : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with h_le_745
  set ReductionBounds : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have h_le_3633 : 0 ≤ |ReductionBounds| * Real.log GeneratedFunctionAlgebra.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_le_5703 : 0 ≤ |CartierOperator| * Real.log GeneratedFunctionAlgebra.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_le_588 : 3 * (|CartierOperator| * Real.log GeneratedFunctionAlgebra.x) + |ReductionBounds| * Real.log GeneratedFunctionAlgebra.x + 3 ≤ GeneratedFunctionAlgebra.x := by
    have e : (3 * |CartierOperator| + |ReductionBounds|) * Real.log GeneratedFunctionAlgebra.x = 3 * (|CartierOperator| * Real.log GeneratedFunctionAlgebra.x) + |ReductionBounds| * Real.log GeneratedFunctionAlgebra.x := by ring
    linarith
  intro p
  have h_loc_7020 : (R.L' p).N₁ = ⌈GeneratedFunctionAlgebra.x ^ (2 * (a + 30))⌉₊ := R.local_parameter_eq_ceil_pow p.1 p.2
  have h_loc_2344 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * GeneratedFunctionAlgebra.x ^ (a + 30)⌉₊ := R.prime_scale_eq_ceil p.1 p.2
  have h_loc_2841 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).relation_term_weight
  have h_loc_5 : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).preserves_product_and_polynomial := (R.L' p).canonical_order_change_frame
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).exp_le_pow_mul_exp
  have h_loc_20 : (R.L' p).arithmetic_measure_constant = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have h_le_2848 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).two_le_threshold
  have h_loc_6556 : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).one_le_initial_index
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set valuation_specialization_of_integral_generator : ℝ := ((R.L' p).preserves_product_and_polynomial : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with h_arg_14563
  set t : ℝ := GeneratedFunctionAlgebra.x ^ (a + 30) with ht
  have h_lt_11 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have h_lt_154 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := h_loc_2841 ▸ h_lt_11
    exact pos_of_mul_pos_right h0 (by positivity)
  have h_le_674 : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, h_loc_2344]; exact Nat.le_ceil _
  have h_le_2087 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h_le_674 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← h_loc_2841]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h h_lt_11
  have h_loc_16117 : GeneratedFunctionAlgebra.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : GeneratedFunctionAlgebra.x ^ ((60 : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, h_loc_7020]
    exact h1.trans (Nat.le_ceil _)
  have h_loc_12435 : valuation_specialization_of_integral_generator * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * valuation_specialization_of_integral_generator := by rw [h_loc_5]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) parabolic_lie_automorphism_exp_of_nilpotent_ad
    rw [Real.log_exp, hK] at h
    linarith
  have h_lt_305 : 0 < R.Z := by linarith [R.number_field_measure_eq]
  have h_loc_24871 : Real.log R.Z ≤ |ReductionBounds| * Real.log GeneratedFunctionAlgebra.x := by
    have h := Real.log_le_log h_lt_305 R.generated_space_le_of_mem
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have h_loc_7164 : (0 : ℝ) < GeneratedFunctionAlgebra.x ^ (27 : ℕ) := by positivity
  have h_lt_1056 : 0 < n1 := by linarith
  have ten_101 : GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ (27 : ℕ) ≤ GeneratedFunctionAlgebra.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : valuation_specialization_of_integral_generator * η * GeneratedFunctionAlgebra.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : valuation_specialization_of_integral_generator * η * n1 ≤ GeneratedFunctionAlgebra.x := by linarith
    have h2 : valuation_specialization_of_integral_generator * η * n1 * GeneratedFunctionAlgebra.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 h_loc_7164.le]
    have h3 : valuation_specialization_of_integral_generator * η * GeneratedFunctionAlgebra.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 h_lt_1056
  have hu1 : 1 ≤ GeneratedFunctionAlgebra.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have blo_104 : (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (a + 3))
    linarith
  have hut : GeneratedFunctionAlgebra.x ^ (a + 3) * GeneratedFunctionAlgebra.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).arithmetic_measure_constant + 2 * η ≤ 2 * (n1 * η) := by
    rw [h_loc_20]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left h_lt_154.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).arithmetic_measure_constant + 2 * η) * GeneratedFunctionAlgebra.x ^ (27 : ℕ) ≤ 4 := by
    have hlo_200 : 0 ≤ (R.L' p).arithmetic_measure_constant + 2 * η := by
      rw [h_loc_20]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) h_lt_154.le
      linarith
    calc (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).arithmetic_measure_constant + 2 * η) * GeneratedFunctionAlgebra.x ^ (27 : ℕ)
        ≤ (2 * GeneratedFunctionAlgebra.x ^ (a + 3)) * (2 * (n1 * η)) * GeneratedFunctionAlgebra.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (GeneratedFunctionAlgebra.x ^ (a + 3) * GeneratedFunctionAlgebra.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ) = 8 / GeneratedFunctionAlgebra.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ h_loc_7164]
  have e : (valuation_specialization_of_integral_generator * η + (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).arithmetic_measure_constant + 2 * η)) * GeneratedFunctionAlgebra.x ^ (27 : ℕ) =
      valuation_specialization_of_integral_generator * η * GeneratedFunctionAlgebra.x ^ (27 : ℕ) + (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).arithmetic_measure_constant + 2 * η) * GeneratedFunctionAlgebra.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith


set_option maxHeartbeats 800000 in
theorem exists_threshold_bound :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p : R.supp, ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      haveI := GeneratedFunctionAlgebra.modulus_ne_zero
      dist (R.padic_family_element X)
          (prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k)) ^ 2 ≤
        (GeneratedFunctionAlgebra.I : ℝ) * GeneratedFunctionAlgebra.x ^ (-25 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_mem_1595, hB⟩ := preserves_local_polynomial_products (L := L) β₀ A a K₀ Q cH
  refine ⟨max cF 8, fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  have hcF : cF ≤ h_arg_5990 := le_trans (le_max_left _ _) hc
  have h_le_1215 : 8 ≤ h_arg_5990 := le_trans (le_max_right _ _) hc
  obtain ⟨modular_invariant_identity, hxF⟩ := hF h_arg_5990 hcF eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max modular_invariant_identity h_mem_1595) (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1)), fun GeneratedFunctionAlgebra R hx p X SiegelGeometryCoreHypotheses h_le_664 => ?_⟩
  have h_le_1419 : modular_invariant_identity ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_le_4918 : h_mem_1595 ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_loc_2944 : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have h_loc_15761 : 100 ≤ GeneratedFunctionAlgebra.x := by nlinarith
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  obtain ⟨h_loc_8418, h_loc_12139, -, h_loc_14658, h_arg_13196, -, -, -, -, -, h_le_5228, -⟩ := hxF GeneratedFunctionAlgebra R h_le_1419
  have hX1 := hB eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B GeneratedFunctionAlgebra R h_le_4918 p
  set E : BlowupSequenceOpenCover L := R.L' p with hE
  have h_loc_852 : E.AffineRelationSystem h_arg_5990 := R.local_affine_relations p.1 p.2
  set f : R.FinitePadicDifferentialData → BlowupSequenceOpenCover.PolynomialListBounds L := fun k => E.flat GeneratedFunctionAlgebra.a₀ (R.S k) with h_arg_849
  have h_loc_3333 : ∀ (b : Fin GeneratedFunctionAlgebra.I) τ u, ∑ i ∈ Finset.range (E.preserves_product_and_polynomial + 1), ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b},
      R.S k.1 (E.DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log E.P) ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 := by
    intro b τ u
    have := h_loc_12139 p b τ u
    simpa only [GaloisExtension_3.sum_filter_eq_sum_fiber R.differential_coordinate_index b] using this
  have h_le_5363 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 := by positivity
  have h_le_7658 : ∀ k τ j, f k τ j ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 :=
      GaloisExtension_3.flat_weight_le (h_loc_8418 p (R.differential_coordinate_index k)) h_le_5363 (h_loc_3333 (R.differential_coordinate_index k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by linarith [show (0 : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible from Nat.cast_nonneg _]
    exact_mod_cast h2
  have ha := R.parameter_nonneg
  have map_zeta_ratio : (1 : ℝ) ≤ R.Z := by linarith [R.number_field_measure_eq]
  have h_le_4740 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have h_le_7687 : GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_le_4740
    have h3 : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.power_product_le_z]
  have h_loc_21712 : GeneratedFunctionAlgebra.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ h_le_7687
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hnx : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x := by
    have hn := GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq
    have hce := Nat.ceil_lt_add_one hx0.le
    rw [hn]
    linarith
  have h_diff : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.nat_matrix_to_real := le_trans h_le_1215 h_loc_852.1
  have hU : siegel_uniformization_1 (fun o (k : R.FinitePadicDifferentialData) => X k o) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun o (k : R.FinitePadicDifferentialData) => X k o) (E' := fun o (b : Fin GeneratedFunctionAlgebra.I) => SiegelGeometryCoreHypotheses b o) h_le_664
  have h_loc_10156 : ∀ k, siegel_uniformization_1 (X k) := fun k => (joint_iff_marginals_and_independence.mp hU).1 k
  have hme_102 : ∀ k, SublatticeShiftAndTailConditions GeneratedFunctionAlgebra.w R.sc' R.nat_matrix_to_real R.B' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (E.exists_multiple_of_eigenvalue_mem (f k)) := fun k =>
    ⟨(h_loc_14658 k).1, (h_loc_14658 k).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, BlowupSequenceOpenCover.NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => h_le_7658 k τ j)⟩
  set pair_condition_1 : R.FinitePadicDifferentialData → GeneratedFunctionAlgebra.w.W.M.F := fun k => R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) GeneratedFunctionAlgebra.q (X k) with h_loc_99
  set derivation_expansion_with_integral_remainder : R.FinitePadicDifferentialData → GeneratedFunctionAlgebra.w.W.M.F := fun k => R.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k)) GeneratedFunctionAlgebra.q (X k) with hyc
  have h_loc_16162 : R.padic_family_element X = prime_power_fiber_scaling_finset_sum Finset.univ pair_condition_1 := rfl
  show dist (R.padic_family_element X) (prime_power_fiber_scaling_finset_sum Finset.univ derivation_expansion_with_integral_remainder) ^ 2 ≤ (GeneratedFunctionAlgebra.I : ℝ) * GeneratedFunctionAlgebra.x ^ (-25 : ℝ)
  have h_loc_12723 : dist (R.padic_family_element X) (prime_power_fiber_scaling_finset_sum Finset.univ derivation_expansion_with_integral_remainder) ^ 2 = ∑ k, dist (pair_condition_1 k) (derivation_expansion_with_integral_remainder k) ^ 2 := by
    rw [h_loc_16162]
    exact EquivariantArithmeticFamily.polar_cone_family_comparison_1 (w := GeneratedFunctionAlgebra.w) hU pair_condition_1 derivation_expansion_with_integral_remainder
      (fun k => R.ℛ.preserved_under_nonneg_shift (X k) (h_loc_14658 k) h_arg_13196 (h_loc_10156 k)) (fun k => R.ℛ.preserved_under_nonneg_shift (X k) (hme_102 k) h_arg_13196 (h_loc_10156 k))
      (fun k => R.ℛ.fix (X k) (h_loc_14658 k) h_arg_13196 (h_loc_10156 k)) (fun k => R.ℛ.fix (X k) (hme_102 k) h_arg_13196 (h_loc_10156 k))
  have hk : ∀ k, dist (pair_condition_1 k) (derivation_expansion_with_integral_remainder k) ^ 2 ≤
      galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) (E.exists_multiple_of_eigenvalue_mem (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.constant_radius_family_estimate (by omega) (by omega) (h_loc_14658 k) (hme_102 k) h_arg_13196 (h_loc_10156 k)
  have h_loc_11788 : ∀ b : Fin GeneratedFunctionAlgebra.I, ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b},
      galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k.1)) (E.exists_multiple_of_eigenvalue_mem (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * GeneratedFunctionAlgebra.sc.n * (8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (BlowupSequenceOpenCover.galois_step_sum_bound (h_loc_8418 p b) GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible) ?_
    exact mul_le_mul_of_nonneg_left hX1 (by positivity)
  have h_loc_4651 : ∑ k, galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) (E.exists_multiple_of_eigenvalue_mem (f k)) ≤
      GeneratedFunctionAlgebra.I * (Fintype.card (L ≃ₐ[ℚ] L) * GeneratedFunctionAlgebra.sc.n * (8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.differential_coordinate_index (fun k => galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) (E.exists_multiple_of_eigenvalue_mem (f k)))]
    calc _ ≤ ∑ _b : Fin GeneratedFunctionAlgebra.I, (Fintype.card (L ≃ₐ[ℚ] L) * GeneratedFunctionAlgebra.sc.n * (8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => h_loc_11788 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have pol_110 : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.hundred_le_thirtieth_power
  have adj_101 : 0 < R.sc'.T := by linarith
  have h_loc_6344 : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have h_loc_20097 : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.nat_matrix_to_real := pow_le_pow_right₀ pol_110 hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ map_zeta_ratio h_le_1215) h_loc_852.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos adj_101 8) h_loc_20097)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 adj_101.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ adj_101 (le_self_pow₀ pol_110 (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos h_diff 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos h_diff 2) (pow_le_pow_right₀ map_zeta_ratio (by norm_num))
  have h_loc_22568 : (Fintype.card R.FinitePadicDifferentialData : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.FinitePadicDifferentialData : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul h_le_5228 h_loc_6344 (mul_nonneg R.sc'.ramification_index_pos.le (sq_nonneg _)) h_diff.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_diff.ne', one_mul]
  have hs1 : ∑ k, dist (pair_condition_1 k) (derivation_expansion_with_integral_remainder k) ^ 2 ≤ ∑ k, galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) (E.exists_multiple_of_eigenvalue_mem (f k)) +
      Fintype.card R.FinitePadicDifferentialData * (R.sc'.e * R.sc'.T ^ 2) := by
    calc _ ≤ ∑ k, (galois_weight_pairing_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) (E.exists_multiple_of_eigenvalue_mem (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_8971 : GeneratedFunctionAlgebra.x ^ (-27 : ℝ) = (GeneratedFunctionAlgebra.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_loc_10886 : GeneratedFunctionAlgebra.x ^ (-25 : ℝ) = (GeneratedFunctionAlgebra.x ^ 25)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  set u : ℝ := (GeneratedFunctionAlgebra.x ^ 25)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hx2 : (0 : ℝ) < GeneratedFunctionAlgebra.x ^ 2 := by positivity
  have h_loc_24052 : (GeneratedFunctionAlgebra.x ^ 27)⁻¹ = u * (GeneratedFunctionAlgebra.x ^ 2)⁻¹ := by
    rw [hu, show GeneratedFunctionAlgebra.x ^ 27 = GeneratedFunctionAlgebra.x ^ 25 * GeneratedFunctionAlgebra.x ^ 2 by ring, mul_inv]
  have hdx : 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * GeneratedFunctionAlgebra.sc.n * 8 ≤ (16 / 100) * GeneratedFunctionAlgebra.x ^ 2 := by
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hnx has_matrix_derivative_at_ratio
    have h2 := mul_le_mul_of_nonneg_right hdx hx0.le
    nlinarith
  have hB1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * GeneratedFunctionAlgebra.sc.n * (8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ)) ≤ (16 / 100) * u := by
    rw [h_loc_8971, h_loc_24052]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * GeneratedFunctionAlgebra.sc.n * (8 * (u * (GeneratedFunctionAlgebra.x ^ 2)⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * GeneratedFunctionAlgebra.sc.n * 8) * (GeneratedFunctionAlgebra.x ^ 2)⁻¹ * u := by ring
      _ ≤ ((16 / 100) * GeneratedFunctionAlgebra.x ^ 2) * (GeneratedFunctionAlgebra.x ^ 2)⁻¹ * u := by gcongr
      _ = (16 / 100) * u := by field_simp
  have h_loc_8499 : R.Z⁻¹ ≤ u / 100 := by
    have h1 : 100 * GeneratedFunctionAlgebra.x ^ 25 ≤ R.Z := by
      have h2 : 100 * GeneratedFunctionAlgebra.x ^ 25 ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ 25 := mul_le_mul_of_nonneg_right h_loc_15761 (by positivity)
      have h3 : GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ 25 ≤ GeneratedFunctionAlgebra.x ^ (120 : ℕ) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
      linarith
    calc R.Z⁻¹ ≤ (100 * GeneratedFunctionAlgebra.x ^ 25)⁻¹ := inv_anti₀ (by positivity) h1
      _ = u / 100 := by rw [hu, mul_inv]; ring
  have hI1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  have hI0 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.I := by linarith
  have h_loc_3471 : (GeneratedFunctionAlgebra.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * GeneratedFunctionAlgebra.sc.n * (8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ))) ≤
      GeneratedFunctionAlgebra.I * ((16 / 100) * u) := mul_le_mul_of_nonneg_left hB1 hI0
  rw [h_loc_12723, h_loc_10886]
  have h_loc_15040 : u / 100 ≤ GeneratedFunctionAlgebra.I * u / 100 := by
    have := mul_le_mul_of_nonneg_right hI1 hu0.le
    linarith
  nlinarith [hs1, h_loc_4651, h_loc_22568, h_loc_3471, h_loc_8499, h_loc_15040]

end ExtendedRiemannHypothesis_1.GaloisGrowth

end

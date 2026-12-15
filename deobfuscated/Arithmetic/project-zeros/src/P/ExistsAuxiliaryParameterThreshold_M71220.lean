module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ConfigurationMapNormalization_M39691
public import P.ExistsEventualAlgebraThreshold_M90750
public import P.CardResidueFamilyBound_M41504
public import P.WeightBoundOfPointwiseLe_M11702

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis.GaloisCorrespondence

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem exists_auxiliary_parameter_threshold (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p ∈ R.selected_support, ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      haveI := GeneratedFunctionAlgebra.modulus_ne_zero
      ∑ k, (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
          ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) - GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 4 ≤
        (R.equivariant_residue_model p.1).b (prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
          ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨coordinate_field_const, hP⟩ := exists_eventual_algebra_threshold (L := L) β₀ A a K₀ Q cH
  obtain ⟨coordinate_transform, hB⟩ := ExtendedRiemannHypothesis_1.AdelicMeasure.coordinate_family_card_le (L := L) 1 2
  refine ⟨max (max cF 0) (max coordinate_field_const coordinate_transform), ?_⟩
  intro h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨modular_invariant_identity, hxF⟩ := hF h_arg_5990 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_arg_5637) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨coordinate_field_variable, hxP⟩ := hP h_arg_5990 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_arg_5637) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  have h_loc_13642 : coordinate_transform ≤ h_arg_5990 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_arg_5637
  refine ⟨max (max modular_invariant_identity 3) (max coordinate_field_variable 3), ?_⟩
  intro GeneratedFunctionAlgebra R hx p hp X SiegelGeometryCoreHypotheses h_le_664
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have h_le_1419 : modular_invariant_identity ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_lt_1102 : coordinate_field_variable ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have hx0 : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  obtain ⟨h_loc_8418, h_loc_12139, -, -, h_loc_5708, -, -, -, -, -, hcard, -⟩ := hxF GeneratedFunctionAlgebra R h_le_1419
  have exists_ad_nilpotent_eigenvector_of_row_pairings := hxP GeneratedFunctionAlgebra R h_lt_1102 p hp X SiegelGeometryCoreHypotheses h_le_664
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (h_loc_8418 p (R.differential_coordinate_index k)).nonneg ⟨k, rfl⟩ τ u
  have h_le_7875 : ∀ k τ u, R.S k τ u ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 := by
    intro k τ u
    have h := h_loc_12139 p (R.differential_coordinate_index k) τ u
    have h0 : ∑ k' ∈ Finset.univ.filter (fun k' => R.differential_coordinate_index k' = R.differential_coordinate_index k),
          R.S k' ((R.L' p).DifferentialGeneratingSystem ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) ≤
        ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1), ∑ k' ∈ Finset.univ.filter (fun k' => R.differential_coordinate_index k' = R.differential_coordinate_index k),
          R.S k' ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log (R.L' p).P) :=
      Finset.single_le_sum (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.differential_coordinate_index k' = R.differential_coordinate_index k),
          R.S k' ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + (i : ℝ) * Real.log (R.L' p).P))
        (fun i _ => Finset.sum_nonneg fun k' _ => hS0 _ _ _) (Finset.mem_range.2 (Nat.succ_pos _))
    have h1 : R.S k τ u ≤ ∑ k' ∈ Finset.univ.filter (fun k' => R.differential_coordinate_index k' = R.differential_coordinate_index k),
          R.S k' ((R.L' p).DifferentialGeneratingSystem ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) := by
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact Finset.single_le_sum (f := fun k' => R.S k' τ u) (fun k' _ => hS0 _ _ _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    linarith
  have exists_chain_preimage : ∀ k τ j, (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k) τ j ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by
    intro k τ j
    show ⌊sInf ((fun μ => R.S k τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ))) '' (R.L' p).real_slice j)⌋₊ ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible
    have hs : sInf ((fun μ => R.S k τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ))) '' (R.L' p).real_slice j) ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) := by
      rcases Set.eq_empty_or_nonempty ((fun μ => R.S k τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ))) '' (R.L' p).real_slice j)
        with he | ⟨y, hy⟩
      · rw [he, Real.sInf_empty]
        exact Nat.cast_nonneg _
      · have hb : BddBelow ((fun μ => R.S k τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ))) '' (R.L' p).real_slice j) :=
          ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact hS0 _ _ _⟩
        refine (csInf_le hb hy).trans ?_
        obtain ⟨μ, -, rfl⟩ := hy
        have h1 := h_le_7875 k τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ))
        have h2 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := Nat.cast_nonneg _
        linarith
    exact (Nat.floor_mono hs).trans (Nat.floor_natCast _).le
  have h_le_5451 : (100 : ℝ) ≤ R.Z := R.number_field_measure_eq
  have h_diff : (0 : ℝ) < R.Z := by linarith
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (pow_pos h_diff _) R.scale_pow_le_height
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have h_loc_12561 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have ha0 : GeneratedFunctionAlgebra.a₀ = GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := rfl
  have hβ : R.β = GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3 := by rw [R.β_eq, ha0]
  have h_lt_1173 : 0 < GeneratedFunctionAlgebra.a₀ := by rw [ha0]; exact mul_pos hh hx0
  have h_ne_zero_1056 : 0 ≤ R.β := by rw [hβ]; positivity
  have h_loc_1360 : R.β ≤ GeneratedFunctionAlgebra.a₀ := by rw [hβ]; exact div_le_self h_lt_1173.le (one_le_pow₀ tangent_size_one_of_height_axioms)
  have h_lt_389 : (R.L' p).g.β = R.β := R.place_beta_eq p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold BlowupSequenceOpenCover.A
    rw [h_lt_389]
    show ((R.β * R.Z).toNNReal : ℝ) = R.β * R.Z
    rw [Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056 h_diff.le)]
  have h_loc_6340 : 1 ≤ eq_zero_of_forall_lie_eq_zero := by
    have hT : (100 : ℝ) ≤ R.Z ^ eq_zero_of_forall_lie_eq_zero := R.scale_eq_pow ▸ R.sc'.hundred_le_thirtieth_power
    have hgen : ∀ n : ℕ, (100 : ℝ) ≤ R.Z ^ n → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        norm_num at hn
      · exact h
    exact hgen eq_zero_of_forall_lie_eq_zero hT
  have h_le_2458 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨1⟩
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ tangent_size_one_of_height_axioms (by omega)
  have hI1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  have h_mem_2399 : Real.sqrt GeneratedFunctionAlgebra.I ≤ GeneratedFunctionAlgebra.I := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ GeneratedFunctionAlgebra.I by linarith), Real.sqrt_nonneg (GeneratedFunctionAlgebra.I : ℝ)]
  have hxa : (GeneratedFunctionAlgebra.I : ℝ) * GeneratedFunctionAlgebra.x ^ 4 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
    have h1 : (GeneratedFunctionAlgebra.I : ℝ) * GeneratedFunctionAlgebra.x ^ 4 ≤ GeneratedFunctionAlgebra.x ^ a * GeneratedFunctionAlgebra.x ^ 4 :=
      mul_le_mul_of_nonneg_right GeneratedFunctionAlgebra.mem_section_of_mem_ideal (by positivity)
    have h2 : GeneratedFunctionAlgebra.x ^ a * GeneratedFunctionAlgebra.x ^ 4 = GeneratedFunctionAlgebra.x ^ (a + 4) := by
      rw [Real.rpow_add hx0, ← Real.rpow_natCast]
      norm_num
    have h3 : GeneratedFunctionAlgebra.x ^ (a + 4) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.parameter_nonneg])
    linarith
  have hlo_102 : Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 * (R.q₀ : ℝ) ^ 3 := by gcongr
      _ ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        mul_le_mul hxa hq3 (by positivity) (by positivity)
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.power_product_le_z
  have h_le_7690 : GeneratedFunctionAlgebra.x ^ 120 ≤ R.Z := by
    have h_loc_23508 : GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ tangent_size_one_of_height_axioms)) R.power_product_le_z
    have h_loc_19084 : GeneratedFunctionAlgebra.x ^ ((120 : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.parameter_nonneg])
    rw [Real.rpow_natCast] at h_loc_19084
    linarith
  have parabolic_lie_automorphism_iff_real : GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible = ⌈GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2⌉₊ := rfl
  have hle_124 : 0 < Real.log GeneratedFunctionAlgebra.x := Real.log_pos (by linarith)
  have h_loc_23286 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h_loc_10182 : 1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by
    rw [parabolic_lie_automorphism_iff_real]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have h_loc_17113 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ (R.L' p).Z := by
    show (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ R.Z
    rw [parabolic_lie_automorphism_iff_real]
    have hy0 : 0 ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 := by positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 3 := by
      have : Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 2 := pow_le_pow_left₀ hle_124.le h_loc_23286 2
      nlinarith
    have h_le_6883 : (2 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 117 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 117)
    have h_loc_9613 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 3 := one_le_pow₀ hx1
    have h120 : GeneratedFunctionAlgebra.x ^ 3 + 1 ≤ GeneratedFunctionAlgebra.x ^ 120 := by
      rw [show GeneratedFunctionAlgebra.x ^ 120 = GeneratedFunctionAlgebra.x ^ 3 * GeneratedFunctionAlgebra.x ^ 117 by ring]
      nlinarith
    linarith
  have h_loc_15316 : ∀ k, (R.L' p).EncodingSizeBounds GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q := by
    intro k
    refine ⟨h_loc_10182, ?_, h_loc_17113, ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10.weight_bound_of_pointwise_le (R.L' p) (exists_chain_preimage k), h_loc_5708⟩
    have h := h_loc_17113.trans R.scale_identity
    exact_mod_cast h
  have hU : siegel_uniformization_1 (fun o => ((fun k => X k o), fun b => SiegelGeometryCoreHypotheses b o)) := h_le_664
  have h_loc_21321 : (R.L' p).coordinate_extension_condition (q := fun _ : R.FinitePadicDifferentialData => GeneratedFunctionAlgebra.q) X :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun o k => X k o) (E' := fun o b => SiegelGeometryCoreHypotheses b o) hU
  have hdist : dist ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) ProjectiveKobayashiChain.o ≤ ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [hA]
    show _ ≤ R.β * R.Z * R.sc'.T
    rw [R.scale_eq_pow]
    have e1 : GeneratedFunctionAlgebra.a₀ * Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 =
        R.β * (Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 * (R.q₀ : ℝ) ^ 3) := by
      rw [hβ, div_mul_eq_mul_div, eq_div_iff h_loc_12561.ne']
      ring
    calc dist ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) ProjectiveKobayashiChain.o ≤ GeneratedFunctionAlgebra.a₀ * Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 := exists_ad_nilpotent_eigenvector_of_row_pairings.2
      _ = R.β * (Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 * (R.q₀ : ℝ) ^ 3) := e1
      _ ≤ R.β * R.Z := mul_le_mul_of_nonneg_left hlo_102 h_ne_zero_1056
      _ ≤ R.β * R.Z * R.Z ^ eq_zero_of_forall_lie_eq_zero := le_mul_of_one_le_right (mul_nonneg h_ne_zero_1056 h_diff.le) (one_le_pow₀ (by linarith))
  have hlo_101 : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 4 := by
    rw [hA]
    show R.β * R.Z * (R.Z ^ 2)⁻¹ ≤ _
    have e2 : R.β * R.Z * (R.Z ^ 2)⁻¹ = R.β / R.Z := by
      field_simp <;> ring
    rw [e2, Real.rpow_neg hx0.le, show ((8 : ℝ)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_le_6902 : (4 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 112 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 112)
    have h_loc_9582 : 4 * GeneratedFunctionAlgebra.x ^ 8 ≤ GeneratedFunctionAlgebra.x ^ 120 := by
      rw [show GeneratedFunctionAlgebra.x ^ 120 = GeneratedFunctionAlgebra.x ^ 8 * GeneratedFunctionAlgebra.x ^ 112 by ring]
      nlinarith [pow_pos hx0 8]
    have h4 : 4 * GeneratedFunctionAlgebra.x ^ 8 ≤ GeneratedFunctionAlgebra.I * R.Z := h_loc_9582.trans (h_le_7690.trans (le_mul_of_one_le_left h_diff.le hI1))
    have h_le_3716 : GeneratedFunctionAlgebra.x ^ 8 ≠ 0 := (pow_pos hx0 8).ne'
    have hy0 : 0 ≤ (GeneratedFunctionAlgebra.x ^ 8)⁻¹ := inv_nonneg.2 (pow_pos hx0 8).le
    have h_loc_7969 : GeneratedFunctionAlgebra.a₀ * (GeneratedFunctionAlgebra.x ^ 8 * (GeneratedFunctionAlgebra.x ^ 8)⁻¹) = GeneratedFunctionAlgebra.a₀ := by rw [mul_inv_cancel₀ h_le_3716, mul_one]
    have hint := mul_le_mul_of_nonneg_left h4 (show 0 ≤ GeneratedFunctionAlgebra.a₀ * (GeneratedFunctionAlgebra.x ^ 8)⁻¹ / 4 by positivity)
    have hbz : R.β / R.Z ≤ GeneratedFunctionAlgebra.a₀ / R.Z := div_le_div_of_nonneg_right h_loc_1360 h_diff.le
    refine hbz.trans ?_
    rw [div_le_iff₀ h_diff]
    linarith [hint, h_loc_7969]
  have h_loc_852 : (R.L' p).AffineRelationSystem coordinate_transform := (R.local_affine_relations p.1 p.2).mono h_loc_13642
  have h_le_5071 : (Fintype.card R.FinitePadicDifferentialData : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have key := hB (R.L' p) h_loc_852 (ν := R.FinitePadicDifferentialData) GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (fun k => (R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k)))
    (fun _ => GeneratedFunctionAlgebra.q) X h_le_5071 h_loc_15316 h_loc_21321 ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) exists_ad_nilpotent_eigenvector_of_row_pairings.1 hdist
  have commutator_of_weight_vector : ∑ k, (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
          ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.equivariant_residue_model p.1).b (prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
          ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) := key
  linarith

end ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis.GaloisCorrespondence

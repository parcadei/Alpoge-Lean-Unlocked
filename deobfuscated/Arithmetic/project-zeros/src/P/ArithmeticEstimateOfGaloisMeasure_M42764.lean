module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.NumField_Measure_M79877
public import P.WeightBoundOfPointwiseLe_M11702
public import P.ConfigurationMapNormalization_M39691
public import P.FlatSumLe_M33625
public import P.QuarticLeMajorant_M56903
public import P.ArithmeticNonneg_M23573
public import P.NormScaledCoordinateMeasure_M91426
public import P.DisjointSupportCountBound_M06734
public import P.LogPolynomialErrorBound_M92397
public import P.LogModulusLe_M08870

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisPlaceAction

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem arithmetic_estimate_of_galois_measure (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ (p : R.supp) (b : Fin GeneratedFunctionAlgebra.I) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ), (∀ V j, 0 ≤ σ V j) →
      (∀ V j, σ V j ≤ ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * (2 * GeneratedFunctionAlgebra.a₀) / (R.L' p).P) →
    haveI := GeneratedFunctionAlgebra.modulus_ne_zero
    ∀ X : characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q, siegel_uniformization_1 X →
      (Real.sqrt (R.L' p).N₁)⁻¹ * ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, ∑ τ, ∑ j ∈ Finset.range (R.L' p).preserves_product_and_polynomial,
          isi_100 ((R.L' p).ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j))) GeneratedFunctionAlgebra.q X) *
            isi_100 ((R.L' p).scaled_coordinate_measure (σ ((R.L' p).galois_index_step (τ, j))) (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) X) +
        (R.L' p).g.β * ((R.L' p).Z ^ k')⁻¹ ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 2 := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨nat_matrix_to_real, hR⟩ := NumberFieldMeasureBounds_1.exists_uniform_different_bound (L := L)
  obtain ⟨c₁, h₁⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := eventual_algebra_threshold (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max nat_matrix_to_real 3) (max c₁ c₂), fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_arg_5990 (le_trans (by omega) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_arg_5990 (le_trans (by omega) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  by_cases ha : 0 ≤ a
  swap
  · exact ⟨0, fun GeneratedFunctionAlgebra R => absurd R.parameter_nonneg ha⟩
  obtain ⟨x₃, h_arg_12338, hx₃⟩ := GaloisExtension_7.log_polynomial_error_bound a ((a + 12) * cH + 10 * (a + 8))
    (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ha
    (by positivity) (by positivity) (by positivity)
  refine ⟨max (max x₁ x₂) x₃, fun GeneratedFunctionAlgebra R hx p b σ h_le_6533 hσ X hX => ?_⟩
  have hx1 : x₁ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have h_loc_15761 : (2 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans h_arg_12338 hx3
  obtain ⟨h_loc_8418, h_loc_12139, -, -, h_loc_5708, -, -, -, -, -, h_arg_10989, -⟩ := hx₁ GeneratedFunctionAlgebra R hx1
  obtain ⟨hm1, h_loc_17113, -, -, hpc⟩ := hx₂ GeneratedFunctionAlgebra R hx2 p
  obtain ⟨hA1, hA2, complex_derivative_eq⟩ := hx₃ GeneratedFunctionAlgebra.x hx3
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  set E := R.L' p with hE
  have h_loc_852 : E.AffineRelationSystem nat_matrix_to_real := BlowupSequenceOpenCover.AffineRelationSystem.mono (le_trans (by omega) hc) (R.local_affine_relations p.1 p.2)
  have h_loc_4157 : E.AffineRelationSystem 3 := BlowupSequenceOpenCover.AffineRelationSystem.mono (le_trans (by omega) hc) (R.local_affine_relations p.1 p.2)
  have hmn : GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ≤ E.sc.n := by exact_mod_cast h_loc_17113.trans E.scale_identity
  have h_le_2578 : 1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range (E.preserves_product_and_polynomial + 1),
      ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, R.S k.1 (E.DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log E.P) ≤
        (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 := by
    intro τ u
    calc _ = ∑ i ∈ Finset.range (E.preserves_product_and_polynomial + 1), ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b),
          R.S k (E.DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log E.P) :=
          Finset.sum_congr rfl fun i _ => (GaloisExtension_3.sum_filter_eq_sum_fiber R.differential_coordinate_index b
            (fun k => R.S k (E.DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log E.P))).symm
      _ ≤ _ := h_loc_12139 p b τ u
  have first_period_eq : (0 : ℝ) ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 := by positivity
  have h_le_7658 : ∀ (k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 := by
    intro k τ j
    have h : (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j : ℝ) ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 :=
      GaloisExtension_3.flat_weight_le (h_loc_8418 p b) first_period_eq hM k τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j : ℝ) * 2 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible)
  have hdisj : ∀ k k' : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, k ≠ k' → ∀ τ j,
      E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j = 0 ∨ E.flat GeneratedFunctionAlgebra.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' h_le_515 τ j
    by_cases h : E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (GaloisExtension_3.flat_eq_zero_of_disjoint (h_loc_8418 p b) h_le_515 τ j h)
  have hx0 : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
  have h_loc_3325 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (pow_pos (by linarith [R.number_field_measure_eq]) _) R.scale_pow_le_height
  have ha₀ : 0 < GeneratedFunctionAlgebra.a₀ := by
    show 0 < GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x
    positivity
  have h_loc_11658 : 5 ≤ E.P := E.five_le_of_matrix_bound
  have h_lt_117 : (0 : ℝ) < E.P := by exact_mod_cast (by omega : 0 < E.P)
  have h_le_110 : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le h_lt_117]
    have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast h_loc_11658
    linarith [Real.exp_one_lt_d9]
  have h_le_4740 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have hβ : E.g.β = GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show E.g.β = R.β from R.place_beta_eq p.1 p.2, R.β_eq]
    rfl
  have h_loc_3991 : (E.P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    have hmem := (R.mem_supp p.1).1 p.2
    have hP : (E.P : ℕ) ≤ R.q₀ ^ 2 := by
      rcases hmem with h | h
      · exact h.2
      · have h1 := R.q_le_initial_bound
        have h2 := R.threshold_lt_initial_q
        have h3 : R.q₀ ≤ R.q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
        show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
        omega
    exact_mod_cast hP
  have hη : 0 < E.g.η := E.g.inv_sq_pos
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
  have h_le_4828 : 0 < (E.N₁ : ℝ) * E.g.η := by positivity
  have h_le_6489 : GeneratedFunctionAlgebra.x ^ (2 * (a + 30)) ≤ E.N₁ := by
    rw [show E.N₁ = ⌈GeneratedFunctionAlgebra.x ^ (2 * (a + 30))⌉₊ from R.local_parameter_eq_ceil_pow p.1 p.2]
    exact Nat.le_ceil _
  have hm₁ : (E.m₁ : ℝ) ≤ Real.log E.P * GeneratedFunctionAlgebra.x ^ (a + 30) + 1 := by
    rw [show E.m₁ = ⌈Real.log (p.1.1.P : ℕ) * GeneratedFunctionAlgebra.x ^ (a + 30)⌉₊ from R.prime_scale_eq_ceil p.1 p.2]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨h_loc_3705, h_arg_13847⟩ := GaloisNumberFields.inverse_sqrt_product_bound h_loc_3325 ha h_le_6489 hm₁ h_le_110 E.relation_term_weight
  have h_lt_952 : Real.log (2 * (R.q₀ : ℝ) ^ 3) ≤ 3 + 3 * ((a + 12) * cH + 10 * (a + 8)) * Real.log GeneratedFunctionAlgebra.x :=
    GaloisNumberFields.log_modulus_le h_loc_3325 h_le_4740 R.modulus_le_two_mul_pow
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_lt_305 : (0 : ℝ) < E.Z := by linarith
  have h_loc_3524 : GeneratedFunctionAlgebra.x ^ (120 : ℝ) ≤ E.Z := by
    have h1 : GeneratedFunctionAlgebra.x ^ (120 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le h_loc_3325 (by linarith)
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_le_4740
    have h3 := R.power_product_le_z
    have h4 : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by positivity
    show GeneratedFunctionAlgebra.x ^ (120 : ℝ) ≤ R.Z
    nlinarith
  have h_loc_24871 : Real.log E.Z ≤
      40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log GeneratedFunctionAlgebra.x := by
    have h := Real.log_le_log h_lt_305 R.generated_space_le_of_mem
    rwa [Real.log_rpow hx0] at h
  have h_loc_23286 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := Real.log_nonneg h_loc_3325
  have h_ne_zero_248 : (Fintype.card E.w.D : ℝ) * Real.log GeneratedFunctionAlgebra.q ≤
      2 * (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * GeneratedFunctionAlgebra.x ^ 2 *
        Real.log GeneratedFunctionAlgebra.x := by
    have hD : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      have h := Real.log_le_log (by positivity) E.pow_le
      rwa [Real.log_pow] at h
    have hD1 : (Fintype.card E.w.D : ℝ) ≤ Real.log E.Z := by
      have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
      exact le_trans (le_mul_of_one_le_right h0 h_le_110) hD
    have tangent_size_one_of_height_axioms := GeneratedFunctionAlgebra.log_modulus_le
    have tan_101 : 0 ≤ Real.log GeneratedFunctionAlgebra.q := le_trans (by positivity) GeneratedFunctionAlgebra.sq_le_log
    have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
    calc (Fintype.card E.w.D : ℝ) * Real.log GeneratedFunctionAlgebra.q ≤ Fintype.card E.w.D * (2 * GeneratedFunctionAlgebra.x ^ 2) :=
          mul_le_mul_of_nonneg_left tangent_size_one_of_height_axioms h0
      _ ≤ (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log GeneratedFunctionAlgebra.x) *
            (2 * GeneratedFunctionAlgebra.x ^ 2) := mul_le_mul_of_nonneg_right (hD1.trans h_loc_24871) (by positivity)
      _ = _ := by ring
  have dimension_eq : (1 : ℝ) ≤ ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
  have h_le_3971 : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 + 1 := by
    have h1 : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by exact_mod_cast Nat.div_le_self _ _
    have h2 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hs : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * (2 * GeneratedFunctionAlgebra.a₀) / E.P ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 := by
    have h2 : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * 2 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by exact_mod_cast Nat.div_mul_le_self GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible 2
    show _ ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * GeneratedFunctionAlgebra.a₀ / E.P
    rw [div_le_div_iff_of_pos_right h_lt_117, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 ha₀.le
  have h_le_2190 : 0 ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 := by
    show 0 ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * GeneratedFunctionAlgebra.a₀ / E.P
    positivity
  have combined_bound_eq : E.Z ^ 3 ≤ E.sc.T := h_loc_4157.2.1
  have h_loc_18580 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) combined_bound_eq
  obtain ⟨Pm, h_loc_542⟩ : ∃ Pm : ℝ, Pm = ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * (((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * (2 * GeneratedFunctionAlgebra.a₀) / E.P) *
      Real.sqrt (Fintype.card E.w.D * Real.log GeneratedFunctionAlgebra.q) := ⟨_, rfl⟩
  have hπ : ∀ (τ : L ≃ₐ[ℚ] L) (j : ℕ), isi_100 (E.scaled_coordinate_measure (σ (E.galois_index_step (τ, j))) (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) X) ≤ Pm := fun τ j =>
    h_loc_542 ▸ GaloisArithmetic.norm_scaled_coordinate_measure E _ (h_le_6533 _) (hσ _) X hX
  have hP0 : 0 ≤ Pm := le_trans (matrix_norm_nonneg _) (hπ 1 0)
  have hy : ∀ (k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      isi_100 (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j))) GeneratedFunctionAlgebra.q X) ≤
        Real.sqrt (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹ := by
    intro k τ j
    have h_loc_15316 : E.EncodingSizeBounds GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j))) GeneratedFunctionAlgebra.q := by
      refine ⟨h_le_2578, hmn, h_loc_17113, BlowupSequenceOpenCover.NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ' j' => ?_), h_loc_5708⟩
      unfold BlowupSequenceOpenCover.galois_polynomial_bounds
      split_ifs
      · exact (h_le_7658 k τ j).trans (Nat.div_le_self _ _)
      · exact Nat.zero_le _
    have h := hR E h_loc_852 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q τ j _ X h_loc_15316 hX
    have hu : (Real.sqrt (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η)) ^ 2 =
        (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j : ℝ) * (E.N₁ * E.g.η) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h_le_4828.le]
    have wed_100 : ((E.sc.T)⁻¹) ^ 2 = (E.sc.T ^ 2)⁻¹ := inv_pow _ _
    have hu0 : 0 ≤ Real.sqrt (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) := by positivity
    have height_cons_one_le_sum : 0 ≤ (E.sc.T)⁻¹ := inv_nonneg.2 h_loc_18580.le
    have hy0 := matrix_norm_nonneg (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j))) GeneratedFunctionAlgebra.q X)
    calc _ = Real.sqrt (isi_100 (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j))) GeneratedFunctionAlgebra.q X) ^ 2) :=
          (Real.sqrt_sq hy0).symm
      _ ≤ Real.sqrt ((Real.sqrt (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [add_sq, hu, wed_100]
          linarith [mul_nonneg hu0 height_cons_one_le_sum]
      _ = _ := Real.sqrt_sq (add_nonneg hu0 height_cons_one_le_sum)
  have hsum : ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, ∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
      isi_100 (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j))) GeneratedFunctionAlgebra.q X) *
        isi_100 (E.scaled_coordinate_measure (σ (E.galois_index_step (τ, j))) (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) X) ≤
      (∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
          Real.sqrt (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j)) * (Real.sqrt (E.N₁ * E.g.η) * Pm) +
        (Fintype.card {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b} : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ((E.preserves_product_and_polynomial : ℝ) * ((E.sc.T)⁻¹ * Pm))) := by
    calc _ ≤ ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
          (Real.sqrt (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j) * (Real.sqrt (E.N₁ * E.g.η) * Pm) + (E.sc.T)⁻¹ * Pm) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => ?_
          have h := mul_le_mul (hy k τ j) (hπ τ j) (matrix_norm_nonneg _)
            (add_nonneg (by positivity) (inv_nonneg.2 h_loc_18580.le))
          exact h.trans (le_of_eq (by ring))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range,
          Finset.card_univ, nsmul_eq_mul]
  have hq3 : (1 : ℝ) ≤ 2 * (R.q₀ : ℝ) ^ 3 := by
    have := one_le_pow₀ (n := 3) h_le_4740
    linarith
  have h_loc_16021 : 0 ≤ Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η) :=
    div_nonneg (Real.log_nonneg hq3) h_le_4828.le
  have h_loc_18314 := GaloisCounting.disjoint_support_count_bound (G := L ≃ₐ[ℚ] L) E.preserves_product_and_polynomial (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2)
    (fun (k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}) τ j => E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j) _ h_le_7658 hdisj
    (fun k τ j h => GaloisNumberFields.succ_le_log_of_scale_le E hβ ha₀ (by linarith) (hpc k.1 τ j h).2) h_loc_16021
  have hcard : (Fintype.card {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b} : ℝ) ≤ E.Z :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) h_arg_10989
  have h_loc_8746 : (E.preserves_product_and_polynomial : ℝ) ≤ E.Z := by
    have h1 : (E.g.K : ℝ) ≤ E.Z := E.filtration_mono
    have h2 : (E.g.K : ℝ) = E.N₁ * E.preserves_product_and_polynomial := by exact_mod_cast E.canonical_order_change_frame
    have h3 : (0 : ℝ) ≤ E.preserves_product_and_polynomial := Nat.cast_nonneg _
    rw [h2] at h1
    exact le_trans (le_mul_of_one_le_left h3 (by linarith)) h1
  have h_le_6831 : 0 ≤ (Real.sqrt E.N₁)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hle_103 : 0 < Real.sqrt (E.N₁ * E.g.η) := Real.sqrt_pos.2 h_le_4828
  have hs0 : 0 ≤ ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * (2 * GeneratedFunctionAlgebra.a₀) / E.P :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) h_lt_117.le
  have hsF : Real.sqrt ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) ≤ ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) ≤ ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  have h_loc_15972 := Real.sqrt_le_sqrt h_ne_zero_248
  have pol_110 := GaloisNumberFields.galois_displacement_estimate (iN := (Real.sqrt E.N₁)⁻¹) (cN := Real.sqrt (E.N₁ * E.g.η)) (Pm := Pm)
    (Sf := ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
      Real.sqrt (E.flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j))
    (J := Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η)) (L₀ := Real.log (2 * (R.q₀ : ℝ) ^ 3))
    h_le_6831 hle_103 h_loc_18314 (by rw [Real.mul_self_sqrt h_le_4828.le]) h_loc_3705 (Nat.cast_nonneg _) (Real.log_nonneg hq3) h_lt_952
    (Real.sqrt_nonneg _) hsF h_le_3971 h_loc_542 hs0 hs (Real.sqrt_nonneg _) h_loc_15972 hA1
  have h_le_744 : E.Z⁻¹ ≤ GeneratedFunctionAlgebra.x ^ (-120 : ℝ) := by
    rw [Real.rpow_neg hx0.le]
    exact inv_anti₀ (by positivity) h_loc_3524
  have polynomial_relation_iff := GaloisNumberFields.weighted_degree_bound (iN := (Real.sqrt E.N₁)⁻¹)
    (pre_100 := (Fintype.card {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b} : ℝ)) (preserves_product_and_polynomial := (E.preserves_product_and_polynomial : ℝ)) (Pm := Pm)
    h_le_6831 h_arg_13847 (Nat.cast_nonneg _) hcard (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_loc_8746 map_zeta_ratio combined_bound_eq h_le_744 h_loc_542
      (by linarith) h_le_3971 hs0 hs (Real.sqrt_nonneg _) h_loc_15972 hA2
  have h_loc_15197 : E.g.β * (E.Z ^ k')⁻¹ ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * (GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 8) := by
    have hz : (E.Z ^ k')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ map_zeta_ratio)
    have h_ne_zero_1056 : 0 ≤ E.g.β := E.g.beta_condition.le
    have h_lt_1326 : (0 : ℝ) < R.q₀ := by linarith
    have h80 : ((R.q₀ : ℝ))⁻¹ ≤ GeneratedFunctionAlgebra.x ^ (-80 : ℝ) := by
      rw [Real.rpow_neg hx0.le]
      apply inv_anti₀ (by positivity)
      have hc0 : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
      have h1 : GeneratedFunctionAlgebra.x ^ (80 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ ((a + 12) * cH + 10 * (a + 8)) :=
        Real.rpow_le_rpow_of_exponent_le h_loc_3325 (by linarith)
      exact h1.trans R.generator_pow_le_threshold
    have h_loc_3618 : GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 2 ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 := by
      show _ ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * GeneratedFunctionAlgebra.a₀ / E.P
      have hm : (1 : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by exact_mod_cast h_le_2578
      calc GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 2 ≤ GeneratedFunctionAlgebra.a₀ / E.P := div_le_div_of_nonneg_left ha₀.le h_lt_117 h_loc_3991
        _ ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * GeneratedFunctionAlgebra.a₀ / E.P := by
          rw [mul_div_assoc]
          exact le_mul_of_one_le_left (div_nonneg ha₀.le h_lt_117.le) hm
    have heq : E.g.β = GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by
      rw [hβ]
      field_simp
      try ring
    calc E.g.β * (E.Z ^ k')⁻¹ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left hz h_ne_zero_1056
      _ = GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by rw [mul_one, heq]
      _ ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-80 : ℝ) := mul_le_mul h_loc_3618 h80 (inv_nonneg.2 h_lt_1326.le) h_le_2190
      _ ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * (GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left complex_derivative_eq h_le_2190
  have h_lt_862 : 0 ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) := mul_nonneg h_le_2190 (Real.rpow_nonneg hx0.le _)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum h_le_6831) le_rfl) ?_
  rw [mul_add]
  linarith

end ExtendedRiemannHypothesis_1.GaloisPlaceAction

end

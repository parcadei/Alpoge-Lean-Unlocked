module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ConfigurationMapNormalization_M39691
public import P.GaloisCountingBounds_M46463
public import P.FlatSumLe_M33625
public import P.NumField_Measure_M79877
public import P.WeightBoundOfPointwiseLe_M11702
public import P.IntervalIndexUnique_M43692
public import P.ExistsComputableThetaLevel_M74081
public import P.QuarticLeMajorant_M56903
public import P.ArithmeticEstimateOfGaloisMeasure_M42764

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisPlaceAction

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem witt_root_weight_estimate (E : BlowupSequenceOpenCover L) {m : ℕ} {s Λ : ℝ} (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ)
    (hA : 0 < (E.A : ℝ)) (h_le_6533 : ∀ V j, 0 ≤ σ V j) (hσ : ∀ V j, σ V j ≤ ((m / 2 : ℕ) : ℝ) * Λ / E.P)
    (h_ne_zero_1014 : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ E.A) (hs : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ s)
    (h_mem_1067 : galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ (m / 2)))) :
    E.witt_root_prime_sum_condition m s (E.prime_data_of_galois_weights σ (m / 2)) := by
  classical
  have wed_100 : ∀ τ j d, ((E.prime_data_of_galois_weights σ (m / 2) τ j d : ℝ≥0) : ℝ) =
      if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) ∧ d < m / 2 then σ (τ, j) d / (E.A : ℝ) else 0 := by
    intro τ j d
    unfold BlowupSequenceOpenCover.prime_data_of_galois_weights
    split_ifs with h
    · exact Real.coe_toNNReal _ (div_nonneg (h_le_6533 _ _) hA.le)
    · rfl
  refine ⟨fun τ j d => ?_, fun τ j d hd => ?_, fun τ j d => ?_, h_mem_1067, ?_⟩
  · rw [← NNReal.coe_le_coe, wed_100, NNReal.coe_one]
    split_ifs
    · rw [div_le_one hA]
      exact (hσ _ _).trans h_ne_zero_1014
    · norm_num
  · unfold BlowupSequenceOpenCover.prime_data_of_galois_weights
    rw [if_neg]
    rintro ⟨-, -, h⟩
    have := Nat.div_le_self m 2
    omega
  · rw [wed_100]
    split_ifs
    · rw [mul_div_cancel₀ _ hA.ne']
      exact (hσ _ _).trans hs
    · rw [mul_zero]
      exact ((h_le_6533 (τ, j) d).trans (hσ _ _)).trans hs
  · refine ⟨fun τ j => if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) then m / 2 else 0, fun τ j => ?_,
      fun τ k μ => ?_, fun V => ?_⟩
    · dsimp only
      split_ifs
      · exact Nat.div_le_self m 2
      · exact Nat.zero_le _
    · unfold BlowupSequenceOpenCover.frame_vanishing_and_independence BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem
      dsimp only
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) ∧ k < m / 2
      · rw [if_pos (show k < (if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) then m / 2 else 0) by
          rw [if_pos ⟨hj.1, hj.2.1⟩]; exact hj.2.2)]
        have h1 : E.prime_data_of_galois_weights σ (m / 2) τ j k ≤ 1 := by
          rw [← NNReal.coe_le_coe, wed_100, if_pos hj, NNReal.coe_one, div_le_one hA]
          exact (hσ _ _).trans h_ne_zero_1014
        calc E.prime_data_of_galois_weights σ (m / 2) τ j k * (E.real_slice j).indicator 1 μ
            ≤ 1 * (E.real_slice j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 bot_le
          _ = _ := one_mul _
      · have h0 : E.prime_data_of_galois_weights σ (m / 2) τ j k = 0 := by rw [← NNReal.coe_eq_zero, wed_100, if_neg hj]
        rw [h0, zero_mul]
        exact bot_le
    · unfold BlowupSequenceOpenCover.conjugate_index_1
      dsimp only
      calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = V),
            (if x.2 < E.preserves_product_and_polynomial ∧ E.galois_index_step (x.1, x.2) = (x.1, x.2) then m / 2 else 0)
          ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = V),
              (if x = V then m / 2 else 0) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxV := (Finset.mem_filter.1 hx).2
            split_ifs with h1 h2
            · exact le_refl _
            · exact absurd (by rw [← hxV]; exact h1.2.symm) h2
            · exact Nat.zero_le _
            · exact le_refl _
        _ ≤ m / 2 := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_refl _
            · exact Nat.zero_le _

theorem witt_frame_weight_le (E : BlowupSequenceOpenCover L) {s : ℝ} {v : BlowupSequenceOpenCover.PrimeSumParameters_1 L} (hs : 0 ≤ s)
    (wed_100 : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.frame_vanishing_and_independence v τ k μ : ℝ) ≤ s := by
  classical
  by_cases h : ∃ j ∈ Finset.range E.preserves_product_and_polynomial, μ ∈ E.real_slice j
  · obtain ⟨j, hj, hμ⟩ := h
    have he : E.frame_vanishing_and_independence v τ k μ = v τ j k := by
      unfold BlowupSequenceOpenCover.frame_vanishing_and_independence
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      · intro j' _ eva_108
        have hn : μ ∉ E.real_slice j' := fun h' => eva_108 (BlowupSequenceOpenCover.NumberFieldDistributions.NumberFieldMeasures_1.real_slice_index_unique_1 E h' hμ)
        rw [Set.indicator_of_notMem hn, mul_zero]
    rw [he]
    exact wed_100 τ j k
  · push_neg at h
    have he : E.frame_vanishing_and_independence v τ k μ = 0 := by
      unfold BlowupSequenceOpenCover.frame_vanishing_and_independence
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Set.indicator_of_notMem (h j hj), mul_zero]
    rw [he, NNReal.coe_zero, mul_zero]
    exact hs

end ExtendedRiemannHypothesis_1.GaloisPlaceAction

end

namespace ExtendedRiemannHypothesis_1.GaloisFamily_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_aeval_compatible_specialization (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p : R.supp, (∀ k, (R.L' p).EncodingSizeBounds GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q) ∧
    ∀ b : Fin GeneratedFunctionAlgebra.I, ∃ v : BlowupSequenceOpenCover.PrimeSumParameters_1 L,
      (R.L' p).witt_root_prime_sum_condition GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) v ∧
      (R.L' p).galois_weight_bound_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).frame_vanishing_and_independence v) ∧
      (∀ τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).frame_vanishing_and_independence v τ j μ : ℝ) ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) ∧
      ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
        haveI := GeneratedFunctionAlgebra.modulus_ne_zero
        ((R.L' p).A : ℝ) * galois_weight_bound_2 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence v) + (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b) -
            GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 2 ≤
          ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b),
            (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
              ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent ((R.L' p).A • R.ℛ.pow_100 ((R.L' p).frame_vanishing_and_independence v) GeneratedFunctionAlgebra.q (X k))) := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨pre_100, hI⟩ := BlowupSequenceOpenCover.index hH 1 k'
  obtain ⟨c₁, h₁⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := GaloisPlaceAction.eventual_algebra_threshold (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := GaloisPlaceAction.arithmetic_estimate_of_galois_measure hH k' β₀ A a K₀ Q cH
  refine ⟨max (max pre_100 c₁) (max c₂ c₃), fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_arg_5990 (le_trans (by omega) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_arg_5990 (le_trans (by omega) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₃, hx₃⟩ := h₃ h_arg_5990 (le_trans (by omega) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun GeneratedFunctionAlgebra R hx p => ?_⟩
  have hx1 : x₁ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_le_4468 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨h_loc_8418, h_loc_12139, -, -, h_loc_5708, -, h_loc_23479, -, -, -, h_arg_10989, -⟩ := hx₁ GeneratedFunctionAlgebra R hx1
  obtain ⟨hm1, h_loc_17113, h_ne_zero_861, h_arg_12920, hpc⟩ := hx₂ GeneratedFunctionAlgebra R hx2 p
  have h_loc_852 : (R.L' p).AffineRelationSystem pre_100 := BlowupSequenceOpenCover.AffineRelationSystem.mono (le_trans (by omega) hc) (R.local_affine_relations p.1 p.2)
  have hmn : GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ≤ (R.L' p).sc.n := by exact_mod_cast h_loc_17113.trans (R.L' p).scale_identity
  have h_le_2578 : 1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1),
      ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, R.S k.1 ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log (R.L' p).P) ≤
        (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 := by
    intro b τ u
    calc _ = ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1), ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b),
          R.S k ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log (R.L' p).P) :=
          Finset.sum_congr rfl fun i _ => (GaloisExtension_3.sum_filter_eq_sum_fiber R.differential_coordinate_index b
            (fun k => R.S k ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log (R.L' p).P))).symm
      _ ≤ _ := h_loc_12139 p b τ u
  have first_period_eq : (0 : ℝ) ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 := by positivity
  have h_le_7658 : ∀ (k : R.FinitePadicDifferentialData) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k) τ j ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 := by
    intro k τ j
    have h : ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k) τ j : ℝ) ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 :=
      GaloisExtension_3.flat_weight_le (h_loc_8418 p (R.differential_coordinate_index k)) first_period_eq (hM (R.differential_coordinate_index k)) ⟨k, rfl⟩ τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k) τ j : ℝ) * 2 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible)
  have h_loc_15316 : ∀ k, (R.L' p).EncodingSizeBounds GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q := fun k =>
    ⟨h_le_2578, hmn, h_loc_17113, BlowupSequenceOpenCover.NumberFieldMeasure_10.weight_bound_of_pointwise_le (R.L' p) (fun τ j => (h_le_7658 k τ j).trans (Nat.div_le_self _ _)), h_loc_5708⟩
  refine ⟨h_loc_15316, fun b => ?_⟩
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (pow_pos (by linarith [R.number_field_measure_eq]) _) R.scale_pow_le_height
  have ha₀ : 0 ≤ GeneratedFunctionAlgebra.a₀ := by
    show 0 ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x
    exact mul_nonneg hh.le (by linarith)
  have h_le_3902 : 0 ≤ 2 * GeneratedFunctionAlgebra.a₀ := by linarith
  have hcard : (Fintype.card {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b} : ℝ) ≤ (R.L' p).Z ^ 1 := by
    rw [pow_one]
    exact le_trans (by exact_mod_cast Fintype.card_subtype_le _) h_arg_10989
  have hdisj : ∀ k k' : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, k ≠ k' → ∀ τ j,
      (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j = 0 ∨ (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' h_le_515 τ j
    by_cases h : (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (GaloisExtension_3.flat_eq_zero_of_disjoint (h_loc_8418 p b) h_le_515 τ j h)
  have h_loc_18428 : ∀ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ,
      (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1) x.1 x.2 ≠ 0 → (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1) y.1 y.2 ≠ 0 →
        (R.L' p).galois_index_step x = (R.L' p).galois_index_step y → x = y :=
    fun k x y hx hy ht => BlowupSequenceOpenCover.galois_index_step_inj_on_support (h_loc_8418 p b) k hx hy ht
  have h_loc_489 : ∀ V, (R.L' p).conjugate_index_1
      (BlowupSequenceOpenCover.combine_polynomial_list_bounds fun k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b} => (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1)) V ≤
        GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 := by
    intro V
    have h : ((R.L' p).conjugate_index_1
        (BlowupSequenceOpenCover.combine_polynomial_list_bounds fun k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b} => (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1)) V : ℝ) ≤
          (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 := GaloisExtension_3.flat_sum_le (h_loc_8418 p b) (hM b) V
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).conjugate_index_1
      (BlowupSequenceOpenCover.combine_polynomial_list_bounds  fun k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b} => (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1)) V : ℝ) * 2 ≤
        GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible)
  obtain ⟨σ, h_le_6533, h_iff_5, h_mem_1067, h_loc_23210, h_loc_3471⟩ := hI (R.L' p) h_loc_852 (ι := {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b})
    (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) (fun k => (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1)) (2 * GeneratedFunctionAlgebra.a₀) hcard hm1
    (Nat.div_le_self _ _) (Nat.div_le_self _ _) h_loc_17113 hmn (fun k τ j => h_le_7658 k.1 τ j)
    (fun k τ j h => (hpc k.1 τ j h).1) hdisj h_loc_18428 h_loc_489 (fun k τ j h => (hpc k.1 τ j h).2) h_arg_12920 h_le_3902
  have hP : (0 : ℝ) < (R.L' p).P := by
    have h5 : 5 ≤ (R.L' p).P := (R.L' p).five_le_of_matrix_bound
    exact_mod_cast (by omega : 0 < (R.L' p).P)
  have hs : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * (2 * GeneratedFunctionAlgebra.a₀) / (R.L' p).P ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 := by
    have h2 : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * 2 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by exact_mod_cast Nat.div_mul_le_self GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible 2
    show _ ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * GeneratedFunctionAlgebra.a₀ / (R.L' p).P
    rw [div_le_div_iff_of_pos_right hP]
    nlinarith
  have h_loc_2229 := GaloisPlaceAction.witt_root_weight_estimate (R.L' p) σ h_ne_zero_861 h_le_6533 h_iff_5 h_arg_12920 hs h_mem_1067
  refine ⟨(R.L' p).prime_data_of_galois_weights σ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2), h_loc_2229, h_loc_23210,
    GaloisPlaceAction.witt_frame_weight_le (R.L' p) (le_trans (le_trans (h_le_6533 (1, 0) 0) (h_iff_5 _ _)) hs) h_loc_2229.2.2.1,
    fun X SiegelGeometryCoreHypotheses h_le_664 => ?_⟩
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have h_loc_3096 : ∀ k, siegel_uniformization_1 (X k) := by
    have h1 : siegel_uniformization_1 fun o k => X k o := (uniform_pair_iff.1 h_le_664).1
    exact ((joint_iff_marginals_and_independence (E := X)).1 h1).1
  obtain ⟨first_variable_not_mem_ideal, h_loc_24386, -⟩ := exists_independent_subset_rank_bound (mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (ResidueSums.loc_const ())
  have h_loc_1069 : (R.L' p).EncodingSizeBounds GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence ((R.L' p).prime_data_of_galois_weights σ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2))) GeneratedFunctionAlgebra.q :=
    ⟨h_le_2578, hmn, h_loc_17113, h_mem_1067, h_loc_5708⟩
  have h_loc_13158 : (R.L' p).arithmetic_parameter_condition_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (2 * (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2)) GeneratedFunctionAlgebra.q := by
    have h := ((h_loc_23479 p).1)
    refine ⟨h.1, le_trans ?_ h.2.1, h.2.2⟩
    gcongr
    · have h5 : 5 ≤ (R.L' p).P := (R.L' p).five_le_of_matrix_bound
      exact_mod_cast (by omega : 1 ≤ (R.L' p).P)
    · exact Nat.mul_div_le GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible 2
  have hm := h_loc_3471 GeneratedFunctionAlgebra.q first_variable_not_mem_ideal h_loc_5708 h_loc_13158 (h_loc_23479 p).2.2.2 h_loc_24386
  have hl := hx₃ GeneratedFunctionAlgebra R hx3 p b σ h_le_6533 h_iff_5 first_variable_not_mem_ideal h_loc_24386
  have hsum : (∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b),
      (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
        ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent ((R.L' p).A • R.ℛ.pow_100 ((R.L' p).frame_vanishing_and_independence ((R.L' p).prime_data_of_galois_weights σ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2))) GeneratedFunctionAlgebra.q (X k)))) =
      ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b},
        (R.L' p).S.b ((R.L' p).ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1))) GeneratedFunctionAlgebra.q first_variable_not_mem_ideal)
          ((R.L' p).S.exists_fixed_tripotent_of_idempotent ((R.L' p).A • (R.L' p).ℛ.pow_100 ((R.L' p).frame_vanishing_and_independence ((R.L' p).prime_data_of_galois_weights σ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2))) GeneratedFunctionAlgebra.q first_variable_not_mem_ideal)) := by
    rw [GaloisExtension_3.sum_filter_eq_sum_fiber R.differential_coordinate_index b]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact exists_computable_theta_level (R.L' p) (h_loc_15316 k.1) h_loc_1069 (R.L' p).A h_loc_24386 (h_loc_3096 k.1)
  have hidx : (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b) = (R.L' p).PairedCoordinateIndices
      (BlowupSequenceOpenCover.combine_polynomial_list_bounds fun k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b} => (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1)) := by
    congr 1
    funext τ j
    exact GaloisExtension_3.sum_filter_eq_sum_fiber R.differential_coordinate_index b _
  rw [hidx, hsum]
  refine le_trans ?_ hm
  linarith [hl]

end ExtendedRiemannHypothesis_1.GaloisFamily_1

module

public import P.CoordinateAverage_M21289
public import P.GaloisFieldMeasureCondition_M09036
public import P.ExistsCommonSupport_M25875
public import P.WeightBoundOfPointwiseLe_M11702
public import P.ResidueReindexOfCoordinateAgreement_M27845
public import P.BoundedParameterSetAtZero_M21725
public import P.SumCharacterMap_M52599
public import P.FiltrationEstimateOfIndep_M32113
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsLipschitzRemainder_M12605

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisMeasure.ArithmeticIndexSets

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125 com_125.Field

theorem bounded_family_comparison {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem bounded_parameter_set_family {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ σ : Type} {Z : characteristic_locus → Γ} (s : Finset σ)
    {u : σ → W.M.F} (hu : ∀ i, bou_100 Z (u i)) : bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => intro g _; exact pri_109 g
  | cons i l ih =>
    intro g hg
    simp only [List.map_cons, List.foldr_cons]
    rw [smul_box_add, hu i g hg, ih g hg]

def complement_index_equiv {ι κ : Type} (eval_sum_elim_eq_algebra_map_mul : κ → ι) (Γ Δ : Type) :
    (κ → Γ) × (ι → Δ) ≃ ∀ b : ι, Δ × ({k // eval_sum_elim_eq_algebra_map_mul k = b} → Γ) where
  toFun p b := (p.2 b, fun k => p.1 k.1)
  invFun g := (fun k => (g (eval_sum_elim_eq_algebra_map_mul k)).2 ⟨k, rfl⟩, fun b => (g b).1)
  left_inv _ := rfl
  right_inv g := by
    funext b
    refine Prod.ext rfl ?_
    funext ⟨k, hk⟩
    subst hk
    rfl

def ideal_norm_fiber_equiv {ι κ : Type} (eval_sum_elim_eq_algebra_map_mul : κ → ι) (Γ : Type) : (∀ b : ι, {k // eval_sum_elim_eq_algebra_map_mul k = b} → Γ) ≃ (κ → Γ) where
  toFun g k := g (eval_sum_elim_eq_algebra_map_mul k) ⟨k, rfl⟩
  invFun h _ k := h k.1
  left_inv g := by
    funext b ⟨k, hk⟩
    subst hk
    rfl
  right_inv _ := rfl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_mem_polar_cone_1 (w : Quantitative_1.FlatUltrafilterModel L) {x y : w.W.M.F} (hx : mem_polar_cone_1 x) (hy : mem_polar_cone_1 y) : mem_polar_cone_1 (x ⊞₂ y) := by
  have := Quantitative_1.PlaceMass.polar_cone_of_bounded_parameters w Finset.univ ![x, y] (fun i => by fin_cases i <;> simpa)
  simpa [sum_univ_fin_two] using this

variable (E : BlowupSequenceOpenCover L)

theorem eigenvalue_indicator_zero_or_one (f : BlowupSequenceOpenCover.PolynomialListBounds L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) :
    E.exists_multiple_of_eigenvalue_mem f τ i μ = 0 ∨ E.exists_multiple_of_eigenvalue_mem f τ i μ = 1 := by
  by_cases h : ∃ j < E.preserves_product_and_polynomial, μ ∈ E.real_slice j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [BlowupSequenceOpenCover.NumberFieldMeasure_3.root_indicator_eq_ite E f hj hμ]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    exact Or.inl (BlowupSequenceOpenCover.NumberFieldMeasure_3.eigenvalue_term_eq_zero_off_slice E f h)

theorem disjoint_indicator_mul_eq_zero {f f' : BlowupSequenceOpenCover.PolynomialListBounds L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0)
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) : (E.exists_multiple_of_eigenvalue_mem f τ i μ : ℝ) * E.exists_multiple_of_eigenvalue_mem f' τ i μ = 0 := by
  by_cases h : ∃ j < E.preserves_product_and_polynomial, μ ∈ E.real_slice j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [BlowupSequenceOpenCover.NumberFieldMeasure_3.root_indicator_eq_ite E f hj hμ, BlowupSequenceOpenCover.NumberFieldMeasure_3.root_indicator_eq_ite E f' hj hμ]
    by_cases hf : f τ j = 0
    · simp [hf]
    · simp [hd τ j hf]
  · push_neg at h
    simp [BlowupSequenceOpenCover.NumberFieldMeasure_3.eigenvalue_term_eq_zero_off_slice E f h]

theorem disjoint_indicator_pairing_eq_zero (m : ℕ) {f f' : BlowupSequenceOpenCover.PolynomialListBounds L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0) :
    galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem f) (E.exists_multiple_of_eigenvalue_mem f') = 0 := by
  unfold galois_weight_pairing_2
  refine Finset.sum_eq_zero fun τ _ => ?_
  unfold profile_comparison
  simp [disjoint_indicator_mul_eq_zero E hd τ]

theorem support_empty_or_singleton {κ : Type} (s : Finset κ) (f : κ → BlowupSequenceOpenCover.PolynomialListBounds L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    (∀ k ∈ s, f k τ j = 0) ∨ ∃ k₀ ∈ s, ∀ k ∈ s, k ≠ k₀ → f k τ j = 0 := by
  by_cases h : ∃ k₀ ∈ s, f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, eva_108⟩ := h
    exact Or.inr ⟨k₀, hk₀, fun k hk h_le_515 => hd k₀ hk₀ k hk (Ne.symm h_le_515) τ j eva_108⟩
  · push_neg at h
    exact Or.inl h

theorem sum_conjugate_indices_le {κ : Type} (s : Finset κ) (f : κ → BlowupSequenceOpenCover.PolynomialListBounds L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) {m : ℕ}
    (hf : ∀ k τ j, f k τ j ≤ m) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : ∑ k ∈ s, f k τ j ≤ m := by
  rcases support_empty_or_singleton s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
  · rw [Finset.sum_eq_zero h0]
    exact Nat.zero_le _
  · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h)]
    exact hf _ _ _

theorem eigenvalue_indicator_finset_sum {κ : Type} (s : Finset κ) (f : κ → BlowupSequenceOpenCover.PolynomialListBounds L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) :
    E.exists_multiple_of_eigenvalue_mem (fun τ j => ∑ k ∈ s, f k τ j) = ∑ k ∈ s, E.exists_multiple_of_eigenvalue_mem (f k) := by
  funext τ i μ
  simp only [Finset.sum_apply]
  by_cases h : ∃ j < E.preserves_product_and_polynomial, μ ∈ E.real_slice j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [BlowupSequenceOpenCover.NumberFieldMeasure_3.root_indicator_eq_ite E _ hj hμ,
      Finset.sum_congr rfl fun k _ => BlowupSequenceOpenCover.NumberFieldMeasure_3.root_indicator_eq_ite E (f k) hj hμ]
    rcases support_empty_or_singleton s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
    · rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun k hk => by simp [h0 k hk]]
      simp
    · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h),
        Finset.sum_eq_single k₀ (fun k hk h_le_515 => by simp [h0 k hk h_le_515]) (fun h => absurd hk₀ h)]
  · push_neg at h
    rw [BlowupSequenceOpenCover.NumberFieldMeasure_3.eigenvalue_term_eq_zero_off_slice E _ h]
    exact (Finset.sum_eq_zero fun k _ => BlowupSequenceOpenCover.NumberFieldMeasure_3.eigenvalue_term_eq_zero_off_slice E (f k) h).symm

end ExtendedRiemannHypothesis_1.GaloisMeasure.ArithmeticIndexSets

namespace ExtendedRiemannHypothesis_1.GaloisMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125 com_125.Field ArithmeticIndexSets

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_common_support (hH : Quantitative_1.galois_field_measure_condition L) : ∀ infinite_place_bounds_1 k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ f : κ → BlowupSequenceOpenCover.PolynomialListBounds L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → eval_sum_elim_eq_algebra_map_mul k = eval_sum_elim_eq_algebra_map_mul k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      dist (prime_power_fiber_scaling_finset_sum Finset.univ (fun k₁ => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k₁)) q (X k₁)) ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)
        (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ (E.Z ^ k)⁻¹ := by
  intro infinite_place_bounds_1 k
  refine ⟨4 * infinite_place_bounds_1 + k + 4, ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF f hf hd
  obtain ⟨hm1, h_loc_17113, hU, -, h_mem_738, -, -, hq, hq', hlo_172, -, -⟩ := hF
  haveI : E.w.W.IsDense := E.w.toExt.is_dense_of_hypotheses
  have hcR : 4 * infinite_place_bounds_1 + k + 4 ≤ E.nat_matrix_to_real := hE.1
  have hZT : E.Z ^ (4 * infinite_place_bounds_1 + k + 4) ≤ E.sc.T := hE.2.1
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_loc_17113.trans E.scale_identity
  have h_loc_3113 : ∀ g : BlowupSequenceOpenCover.PolynomialListBounds L, (∀ τ j, g τ j ≤ m) → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (E.exists_multiple_of_eigenvalue_mem g) :=
    fun g hg => ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, BlowupSequenceOpenCover.NumberFieldMeasure_10.weight_bound_of_pointwise_le E hg⟩
  have hdb : ∀ b, ∀ k ∈ Finset.univ.filter (fun k => eval_sum_elim_eq_algebra_map_mul k = b),
      ∀ k' ∈ Finset.univ.filter (fun k => eval_sum_elim_eq_algebra_map_mul k = b), k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 := by
    intro b k hk k' hk' eva_108
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    exact hd k k' eva_108 (hk.trans hk'.symm)
  have hsum : ∀ b, (∑ k : {k // eval_sum_elim_eq_algebra_map_mul k = b}, E.exists_multiple_of_eigenvalue_mem (f k.1)) = E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b) := by
    intro b
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => eval_sum_elim_eq_algebra_map_mul k = b) (fun k => by simp) (fun k => E.exists_multiple_of_eigenvalue_mem (f k))]
    exact (eigenvalue_indicator_finset_sum E _ f (hdb b)).symm
  have h_loc_14135 : ∀ b, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (∑ k : {k // eval_sum_elim_eq_algebra_map_mul k = b}, E.exists_multiple_of_eigenvalue_mem (f k.1)) := by
    intro b
    rw [hsum b]
    exact h_loc_3113 _ fun τ j => sum_conjugate_indices_le _ f (hdb b) hf τ j
  have h_le_1571 : E.Z ^ infinite_place_bounds_1 ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h0 : (0 : ℝ) ≤ E.Z ^ infinite_place_bounds_1 := by positivity
    have h4 : (E.Z ^ infinite_place_bounds_1) ^ 4 ≤ E.sc.T := by
      calc (E.Z ^ infinite_place_bounds_1) ^ 4 = E.Z ^ (4 * infinite_place_bounds_1) := by rw [← pow_mul, mul_comm]
        _ ≤ E.Z ^ (4 * infinite_place_bounds_1 + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ E.sc.T := hZT
    have finite_prime_condition_of_max_valuation_diff : ((E.Z ^ infinite_place_bounds_1) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ = E.Z ^ infinite_place_bounds_1 := Real.pow_rpow_inv_natCast h0 (by norm_num)
    calc E.Z ^ infinite_place_bounds_1 = ((E.Z ^ infinite_place_bounds_1) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ := finite_prime_condition_of_max_valuation_diff.symm
      _ ≤ E.sc.T ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      _ = E.sc.T ^ (1 / 4 : ℝ) := by norm_num
  have hcard : ∀ b, (Fintype.card {k // eval_sum_elim_eq_algebra_map_mul k = b} : ℝ) ≤ E.sc.T ^ (1 / 4 : ℝ) := fun b =>
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) (h_mem_738.trans h_le_1571)
  have h_loc_8888 : (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 8 := by
    have : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) * q' := by positivity
    linarith
  have hY : siegel_uniformization_1 fun o (b : ι) => ((SiegelGeometryCoreHypotheses b o, fun k : {k // eval_sum_elim_eq_algebra_map_mul k = b} => X k.1 o) :
      mem_of_coordinate_extension E.w.D q' × ({k // eval_sum_elim_eq_algebra_map_mul k = b} → mem_of_coordinate_extension E.w.D q)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hU (complement_index_equiv eval_sum_elim_eq_algebra_map_mul _ _)
  obtain ⟨h_mem_1589, h_le_3682⟩ := joint_iff_marginals_and_independence.mp hY
  have h_loc_9825 : joint_observable_condition X := (joint_iff_marginals_and_independence.mp (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hU)).2
  have h_loc_3096 : ∀ k, siegel_uniformization_1 (X k) := (joint_iff_marginals_and_independence.mp (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hU)).1
  have h_le_6741 : ∀ b, siegel_uniformization_1 (SiegelGeometryCoreHypotheses b) := fun b => FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (h_mem_1589 b)
  have h_loc_22638 := fun b => E.ℛ.exists_common_support (κ := {k // eval_sum_elim_eq_algebra_map_mul k = b}) (m := m) (q := q) (q' := q')
    (fun k => E.exists_multiple_of_eigenvalue_mem (f k.1)) (by omega) (by omega) (fun k => h_loc_3113 _ (hf k.1)) (h_loc_14135 b)
    (fun k l exists_compatible_local_transform => disjoint_indicator_pairing_eq_zero E m fun τ j eva_108 =>
      hd k.1 l.1 (fun h => exists_compatible_local_transform (Subtype.ext h)) (k.2.trans l.2.symm) τ j eva_108)
    (fun k τ j μ => eigenvalue_indicator_zero_or_one E (f k.1) τ j μ) (hcard b) hq hq' h_loc_8888 (SiegelGeometryCoreHypotheses b) (fun k => X k.1) (h_mem_1589 b)
  set u : ι → E.w.W.M.F := fun b =>
    prime_power_fiber_scaling_finset_sum Finset.univ fun k : {k // eval_sum_elim_eq_algebra_map_mul k = b} => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k.1)) q (X k.1) with hu
  set v : ι → E.w.W.M.F := fun b =>
    witt_lift_matrix_condition E.w.W fun o (k : {k // eval_sum_elim_eq_algebra_map_mul k = b}) => E.w.galois_translate 1 (X k.1) (fun o' => -E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o') o with wed_100
  set r : ι → E.w.W.M.F := fun b =>
    E.ℛ.pow_100 (∑ k : {k // eval_sum_elim_eq_algebra_map_mul k = b}, E.exists_multiple_of_eigenvalue_mem (f k.1)) q' (SiegelGeometryCoreHypotheses b) with hr
  have hMb : ∀ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) ≤ E.sc.e * E.sc.T ^ 2 * Fintype.card {k // eval_sum_elim_eq_algebra_map_mul k = b} :=
    fun b => (h_loc_22638 b).2.1
  have hA : ∀ b, siegel_uniformization_1 fun o (k : {k // eval_sum_elim_eq_algebra_map_mul k = b}) => E.w.galois_translate 1 (X k.1) (fun o' => -E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o') o :=
    fun b => FiniteMeasureModels.uniformization_right (h_loc_22638 b).1
  have h_loc_19015 : joint_observable_condition fun b o (k : {k // eval_sum_elim_eq_algebra_map_mul k = b}) =>
      E.w.galois_translate 1 (X k.1) (fun o' => -E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o') o :=
    com_125.characteristic_family_postcomp h_le_3682 fun b p k => translate_coordinates (E.w.is_transcendence_basis_sum_elim 1) (p.2 k) (-exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) p.1)
  have h_loc_504 : siegel_uniformization_1 fun o (b : ι) (k : {k // eval_sum_elim_eq_algebra_map_mul k = b}) =>
      E.w.galois_translate 1 (X k.1) (fun o' => -E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o') o :=
    (joint_iff_marginals_and_independence (E := fun b o (k : {k // eval_sum_elim_eq_algebra_map_mul k = b}) =>
      E.w.galois_translate 1 (X k.1) (fun o' => -E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o') o)).mpr ⟨hA, h_loc_19015⟩
  have h_mem_2343 : siegel_uniformization_1 fun o k₁ => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁ o := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_504 (ideal_norm_fiber_equiv eval_sum_elim_eq_algebra_map_mul _)
  obtain ⟨h_loc_2316, h_arg_9816⟩ := joint_iff_marginals_and_independence.mp h_mem_2343
  have h_loc_7516 : ∀ k₁, mem_polar_cone_1 (witt_lift_matrix_condition E.w.W (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁)) ∧
      bou_100 (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) (witt_lift_matrix_condition E.w.W (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁)) :=
    fun k₁ => ⟨mem_polar_cone_of_local (h_loc_2316 k₁).1, bounded_parameter_set_of_loc (h_loc_2316 k₁).1⟩
  obtain ⟨h_arg_10305, hK₂, h_arg_14301, -⟩ := exists_pairing_cone_subset_polar h_arg_9816 h_loc_7516
  have hvb : ∀ b, v b = prime_power_fiber_scaling_finset_sum Finset.univ fun k₁ : {k // eval_sum_elim_eq_algebra_map_mul k = b} => witt_lift_matrix_condition E.w.W (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁.1) := by
    intro b
    refine (valuation_condition_joint_eq_sum (hA b) Finset.univ fun o o' => ?_).trans (finset_sum_character_congr_1 fun k₁ _ => ?_)
    · simp [funext_iff]
    · obtain ⟨k₁, rfl⟩ := k₁
      rfl
  have h_ne_zero_1014 : E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses = prime_power_fiber_scaling_finset_sum Finset.univ v := by
    have h0 : E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses = prime_power_fiber_scaling_finset_sum Finset.univ fun k₁ => witt_lift_matrix_condition E.w.W (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) :=
      valuation_condition_joint_eq_sum h_mem_2343 Finset.univ fun o o' => by simp [funext_iff]
    rw [h0]
    refine hK₂.sum_character_congr (fun k₁ _ => h_arg_14301 k₁) (fun b _ => ?_) fun z hz => ?_
    · rw [hvb b]
      exact hK₂.finset_sum_mem_cone fun k₁ _ => h_arg_14301 k₁.1
    · rw [← Fintype.sum_fiberwise eval_sum_elim_eq_algebra_map_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hvb b]
      exact (hK₂.sum_bilinear_form_le hz fun k₁ _ => h_arg_14301 k₁.1).symm
  have h_loc_9274 : ∀ k₁, mem_polar_cone_1 (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k₁)) q (X k₁)) ∧ bou_100 (X k₁) (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k₁)) q (X k₁)) :=
    fun k₁ => ⟨E.ℛ.preserved_under_nonneg_shift (X k₁) (h_loc_3113 _ (hf k₁)) hq (h_loc_3096 k₁), E.ℛ.fix (X k₁) (h_loc_3113 _ (hf k₁)) hq (h_loc_3096 k₁)⟩
  obtain ⟨𝒦, hK, hmem, -⟩ := exists_pairing_cone_subset_polar h_loc_9825 h_loc_9274
  have hreg : prime_power_fiber_scaling_finset_sum Finset.univ (fun k₁ => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k₁)) q (X k₁)) = prime_power_fiber_scaling_finset_sum Finset.univ u := by
    refine hK.sum_character_congr (fun k₁ _ => hmem k₁) (fun b _ => hK.finset_sum_mem_cone fun k₁ _ => hmem k₁.1) fun z hz => ?_
    rw [← Fintype.sum_fiberwise eval_sum_elim_eq_algebra_map_mul]
    exact Finset.sum_congr rfl fun b _ => (hK.sum_bilinear_form_le hz fun k₁ _ => hmem k₁.1).symm
  have h_loc_12846 : ∀ b, mem_polar_cone_1 (u b) ∧ bou_100 (fun o => (SiegelGeometryCoreHypotheses b o, fun k : {k // eval_sum_elim_eq_algebra_map_mul k = b} => X k.1 o)) (u b) := fun b =>
    ⟨Quantitative_1.PlaceMass.polar_cone_of_bounded_parameters E.w _ _ fun k₁ => (h_loc_9274 k₁.1).1,
      bounded_parameter_set_family _ fun k₁ => (h_loc_9274 k₁.1).2.mono fun o o' h => congrFun (congrArg Prod.snd h) k₁⟩
  have h_le_8635 : ∀ b, mem_polar_cone_1 (v b) ∧ bou_100 (fun o => (SiegelGeometryCoreHypotheses b o, fun k : {k // eval_sum_elim_eq_algebra_map_mul k = b} => X k.1 o)) (v b) := by
    intro b
    refine ⟨mem_polar_cone_of_local (hA b).1, (bounded_parameter_set_of_loc (hA b).1).mono fun o o' h => ?_⟩
    have h1 : SiegelGeometryCoreHypotheses b o = SiegelGeometryCoreHypotheses b o' := congrArg Prod.fst h
    have h2 : ∀ k₁ : {k // eval_sum_elim_eq_algebra_map_mul k = b}, X k₁.1 o = X k₁.1 o' := fun k₁ => congrFun (congrArg Prod.snd h) k₁
    funext k₁
    simp only [Quantitative_1.FlatUltrafilterModel.galois_translate, Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, h1, h2 k₁]
  have hrN : ∀ b, mem_polar_cone_1 (r b) ∧ bou_100 (fun o => (SiegelGeometryCoreHypotheses b o, fun k : {k // eval_sum_elim_eq_algebra_map_mul k = b} => X k.1 o)) (r b) := fun b =>
    ⟨E.ℛ.preserved_under_nonneg_shift (SiegelGeometryCoreHypotheses b) (h_loc_14135 b) hq' (h_le_6741 b),
      (E.ℛ.fix (SiegelGeometryCoreHypotheses b) (h_loc_14135 b) hq' (h_le_6741 b)).mono fun o o' h => congrArg Prod.fst h⟩
  have hL : prime_power_fiber_scaling_finset_sum Finset.univ (fun k₁ => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k₁)) q (X k₁)) ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses =
      prime_power_fiber_scaling_finset_sum Finset.univ fun b => u b ⊞₂ v b := by
    rw [hreg, h_ne_zero_1014]
    have := sum_character_add_smul h_le_3682 h_loc_12846 h_le_8635 (fun b => sum_mem_polar_cone_1 E.w (h_loc_12846 b).1 (h_le_8635 b).1) 1
    simpa only [one_smul] using this
  have h_le_854 : E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses = prime_power_fiber_scaling_finset_sum Finset.univ r := by
    unfold BlowupSequenceOpenCover.coordinate_average
    exact finset_sum_character_congr_1 fun b _ => (congrArg (fun a => E.ℛ.pow_100 a q' (SiegelGeometryCoreHypotheses b)) (hsum b)).symm
  have hR : E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses = prime_power_fiber_scaling_finset_sum Finset.univ fun b => r b ⊞₂ v b := by
    rw [h_le_854, h_ne_zero_1014]
    have := sum_character_add_smul h_le_3682 hrN h_le_8635 (fun b => sum_mem_polar_cone_1 E.w (hrN b).1 (h_le_8635 b).1) 1
    simpa only [one_smul] using this
  have hcs : (∑ b, (Fintype.card {k // eval_sum_elim_eq_algebra_map_mul k = b} : ℝ)) = Fintype.card κ := by
    have : ∑ b, Fintype.card {k // eval_sum_elim_eq_algebra_map_mul k = b} = Fintype.card κ := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv eval_sum_elim_eq_algebra_map_mul)
    exact_mod_cast this
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have he0 : 0 < E.sc.e := E.sc.ramification_index_pos
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have integral_linear_independence : 0 < E.Z ^ k := by positivity
  have h_ne_zero_861 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0.le (by positivity)
  have h1 : (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.sc.T :=
    calc (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.Z ^ infinite_place_bounds_1 * E.Z ^ k := mul_le_mul_of_nonneg_right h_mem_738 integral_linear_independence.le
      _ = E.Z ^ (infinite_place_bounds_1 + k) := (pow_add _ _ _).symm
      _ ≤ E.Z ^ (4 * infinite_place_bounds_1 + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ E.sc.T := hZT
  have h2 : E.sc.e * E.sc.T ^ 2 * E.sc.T ≤ 1 := by
    have hpos : 0 < E.sc.T ^ E.nat_matrix_to_real := by positivity
    calc E.sc.e * E.sc.T ^ 2 * E.sc.T = E.sc.e * E.sc.T ^ 3 := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.nat_matrix_to_real := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) he0.le
      _ ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real := mul_le_mul_of_nonneg_right he hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  rw [hL, hR]
  calc dist (prime_power_fiber_scaling_finset_sum Finset.univ fun b => u b ⊞₂ v b) (prime_power_fiber_scaling_finset_sum Finset.univ fun b => r b ⊞₂ v b)
      ≤ ∑ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) := bounded_family_comparison _ _ _
    _ ≤ ∑ b, E.sc.e * E.sc.T ^ 2 * (Fintype.card {k // eval_sum_elim_eq_algebra_map_mul k = b} : ℝ) :=
        Finset.sum_le_sum fun b _ => hMb b
    _ = E.sc.e * E.sc.T ^ 2 * Fintype.card κ := by rw [← Finset.mul_sum, hcs]
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ integral_linear_independence]
        calc E.sc.e * E.sc.T ^ 2 * Fintype.card κ * E.Z ^ k
            = E.sc.e * E.sc.T ^ 2 * (Fintype.card κ * E.Z ^ k) := by ring
          _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T := mul_le_mul_of_nonneg_left h1 h_ne_zero_861
          _ ≤ 1 := h2

end ExtendedRiemannHypothesis_1.GaloisMeasure

end

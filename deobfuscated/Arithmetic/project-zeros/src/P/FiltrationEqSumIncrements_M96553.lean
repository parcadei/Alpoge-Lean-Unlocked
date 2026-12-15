module
public import P.ResidueDigitFamily_M61790
public import P.IndepProjectiveWeightBound_M73815
public import P.PairingResidueWeights_M05742
public import P.MatrixFactorZero_M50049
public import P.FinsetSumMemCone_M67075
public import P.BoundedParameterSetFamily_M14013
public import P.UniformizationPairOfNe_M38963

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ResidueAverages
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {r n : ℕ}

private theorem initial_residue_eq_cast (x : ZMod (p ^ 1)) :
    admissible_ray_of_local_bounds p 0 x = ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold admissible_ray_of_local_bounds
  rw [ZMod.castHom_apply, pow_zero, Nat.div_one, ZMod.cast_eq_val]

private theorem cast_linear_combination_mod_prime (a : Fin (r + 1) → ZMod (p ^ 1)) (e : characteristic_locus → Fin (r + 1) → ZMod p) :
    linear_combination_digit 0 a (fun α ω => ((e ω α).cast : ZMod (p ^ 1))) =
      fun ω => ∑ α, ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) (a α) * e ω α := by
  funext ω
  simp only [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Function.comp_apply, com_125.Cone.ResidueMeasure_2.initial_residue_cast le_rfl]
  simp only [initial_residue_eq_cast]

private theorem uniform_cast_prime_pow_one {e : characteristic_locus → Fin (r + 1) → ZMod p} (he : siegel_uniformization_1 e) :
    siegel_uniformization_1 fun ω α => ((e ω α).cast : ZMod (p ^ 1)) := by
  have h : p ^ 1 ∣ p := by rw [pow_one]
  have eva_108 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine he.comp (prime_condition_of_surjective ((ZMod.castHom h (ZMod (p ^ 1))).toAddMonoidHom.compLeft (Fin (r + 1))) ?_)
  intro q
  refine ⟨fun α => ((q α).val : ZMod p), ?_⟩
  funext α
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ZMod.castHom h (ZMod (p ^ 1)) (((q α).val : ZMod p)) = q α
  rw [map_natCast, ZMod.natCast_zmod_val]

omit [Fact p.Prime] in
private theorem local_mean_square_idempotent (f : ℝ → ℝ≥0) : com_125.mat_100 p (com_125.mat_100 p f) = com_125.mat_100 p f := by
  unfold com_125.mat_100
  rw [Set.indicator_indicator, Set.inter_self]

omit [W.IsDense] in
private theorem filtration_eq_sum_increments (S : DerivationEmbeddingInvariance D) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : characteristic_locus → ZMod (p ^ n)) :
    com_125.sum_filtration_increments S n (fun m => com_125.mat_100 p (a m)) E = com_125.sum_filtration_increments S n a E := by
  unfold com_125.sum_filtration_increments
  congr 1
  funext m
  congr 1
  funext μ
  unfold com_125.mat_100
  by_cases h : μ ∈ Ari_102.Pri_101.ima_100 p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]
private theorem unit_matrix_weighted_residues (S : DerivationEmbeddingInvariance D) {E : Fin (r + 1) → characteristic_locus → ZMod (p ^ (0 + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (0 + 1)))) (hg : IsUnit g)
    (γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hγ : ∀ α, com_125.nonnegative_function_family_bound 1 (γ α)) :
    PrimeLocalAnalysis.SquareCornerBounds (observable_family_value W (0 + 1) E) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => com_125.sum_filtration_increments S 1 (γ α) (polynomial_expression_bound_map_of_monomials (g α) E))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (com_125.mat_100 p (γ α 0)) (linear_combination_digit 0 (g α) E)) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.meromorphic_data
  have hl : ∀ α, siegel_uniformization_1 (polynomial_expression_bound_map_of_monomials (g α) E) := by
    intro α
    exact ((joint_iff_marginals_and_independence (E := fun α ω => polynomial_expression_bound_map_of_monomials (g α) E ω)).1 (ResidueLinearAlgebra.siegel_uniformization_linear_combination hE hg)).1 α
  have hx : ∀ α, PrimeLocalAnalysis.bou_100 (polynomial_expression_bound_map_of_monomials (g α) E) (com_125.sum_filtration_increments S 1 (γ α) (polynomial_expression_bound_map_of_monomials (g α) E)) := fun α =>
    com_125.Cone.ResidueMeasure_2.bounded_sum_filtration_increments_1 S (hγ α) (hl α)
  have h_loc_19040 : ∀ α, PrimeLocalAnalysis.SquareCornerBounds (invariant_form_matrix W (0 + 1) (polynomial_expression_bound_map_of_monomials (g α) E)) (com_125.sum_filtration_increments S 1 (γ α) (polynomial_expression_bound_map_of_monomials (g α) E))
      (residue_profile_mem D (0 + 1) (fun i => com_125.mat_100 p (γ α i)) (polynomial_expression_bound_map_of_monomials (g α) E)) := fun α =>
    com_125.Cone.local_mean_square_bound S (hγ α) (hl α)
  have key := exists_chart_for_parameter_fiber hE g hg (fun α i => com_125.mat_100 p (γ α i)) (fun α i => com_125.Cone.ResidueMeasure_2.measurable_bounded_of_family_bound (hγ α) i)
    (fun α => com_125.sum_filtration_increments S 1 (γ α) (polynomial_expression_bound_map_of_monomials (g α) E)) hx h_loc_19040 hp
  simpa only [zero_add, Finset.range_one, finset_sum_character_singleton] using key

private theorem initial_observable_square_bounds (S : DerivationEmbeddingInvariance D) {e : characteristic_locus → Fin (r + 1) → ZMod p} (he : siegel_uniformization_1 e) (a : SignOrderData r)
    (ha : ∀ α, com_125.nonnegative_function_family_bound 1 (a α)) (w : marked_geometric_fiber) :
    PrimeLocalAnalysis.SquareCornerBounds (observable_family_value W (0 + 1) fun α ω => ((e ω α).cast : ZMod (p ^ (0 + 1))))
      (optional_residue_weight S 1 a (fun ω α => ((e ω α).cast : ZMod (p ^ 1))) w) (marked_fiber_transform D (fun i => a i 0) e w) := by
  have hE := uniform_cast_prime_pow_one (r := r) he
  cases w with
  | none =>
    have key := unit_matrix_weighted_residues S hE 1 isUnit_one (a ∘ Fin.rev) (fun α => ha _)
    convert key using 2
    · simp only [optional_residue_weight, signed_theta_value, com_125.Cone.homogeneous_mem_span_of_degree_gt]
      congr 1
      funext α
      congr 1
      funext ω
      simp [polynomial_expression_bound_map_of_monomials, Matrix.one_apply]
    · simp only [marked_fiber_transform]
      congr 1
      funext α
      congr 1
      rw [cast_linear_combination_mod_prime]
      funext ω
      simp [Matrix.one_apply]
  | some u =>
    have hg : IsUnit (scalar_step_matrix r ((u : ZMod (p ^ (0 + 1))))) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_elementary_matrix_1]; exact isUnit_one)
    have key := unit_matrix_weighted_residues S hE _ hg a ha
    convert key using 2
    · simp only [optional_residue_weight, theta_signed_value, com_125.Cone.homogeneous_mem_span_of_degree_gt]
      congr 1
    · simp only [marked_fiber_transform]
      congr 1
      funext α
      congr 1
      rw [cast_linear_combination_mod_prime]
      funext ω
      simp only [exists_unique_power_series_lift, Matrix.mulVec, dotProduct, scalar_step_matrix, map_mul, map_pow, map_natCast, map_intCast]

private def prime_sign_order (p r : ℕ) (ω c : ℝ → ℝ≥0) : SignOrderData r :=
  fun i m => com_125.mat_100 p (sign_order_of_weights_1 r (com_125.Cone.pri_103 1 ω) (com_125.Cone.pri_103 1 c) i m)

private theorem independent_residue_weight_estimate (S : DerivationEmbeddingInvariance D) (hW : com_125.pri_102) {e : characteristic_locus → Fin (r + 1) → ZMod p}
    (he : siegel_uniformization_1 e) {Δ : Type} {Z' : characteristic_locus → Δ} (h_loc_13163 : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, measurable_bounded_on_fundamental_interval p (ω v)) (hc : ∀ v, measurable_bounded_on_fundamental_interval p (c v))
    (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z' (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => marked_fiber_transform D (indexed_majorant r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      projective_family_weight_1 p r N (fun v => com_125.Cone.pri_103 1 (ω v)) (fun v => com_125.Cone.pri_103 1 (c v)) 0 +
        isi_100 (real_place_factor p N y s) ^ 2 := by
  set Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ 1) := fun ω α => ((e ω α).cast : ZMod (p ^ 1)) with h_arg_7554
  have int_109 : siegel_uniformization_1 Z := uniform_cast_prime_pow_one he
  have h_loc_13288 : ∀ ω α, admissible_ray_of_local_bounds p 0 (Z ω α) = e ω α := fun ω α => com_125.Cone.ResidueMeasure_2.initial_residue_cast le_rfl _
  have h_loc_13196 : Indep Z Z' := h_loc_13163.mono (fun ω ω' h => by simp only [h_arg_7554, h]) (fun _ _ h => h)
  have h_loc_18809 : MeasurableSet (Ari_102.Pri_101.ima_100 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have hT : ∀ v, sign_order_condition_1 1 (prime_sign_order p r (ω v) (c v)) := by
    intro v i
    obtain ⟨h_arg_4947, h_arg_5219, h_le_4376⟩ := hω v
    obtain ⟨parabolic_automorphism_and_mul_inv, Int_101, hBc⟩ := hc v
    refine ⟨fun m => ?_, ⟨r * h_arg_5219 + Int_101, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · refine Measurable.indicator ?_ h_loc_18809
      unfold sign_order_of_weights_1 com_125.Cone.pri_103
      split_ifs
      · exact (h_arg_4947.const_smul _).add parabolic_automorphism_and_mul_inv
      · exact (measurable_const.const_smul _).add measurable_const
    · unfold prime_sign_order com_125.mat_100
      by_cases h : μ ∈ Ari_102.Pri_101.ima_100 p
      · rw [Set.indicator_of_mem h]
        have hμ : μ ∈ Set.Ico 1 (p : ℝ) := by
          rw [hW.1 p] at h
          exact ⟨h.1.le, h.2⟩
        have h1 : ω v μ ≤ h_arg_5219 := h_le_4376 ⟨μ, hμ, rfl⟩
        have h2 : c v μ ≤ Int_101 := hBc ⟨μ, hμ, rfl⟩
        unfold sign_order_of_weights_1 com_125.Cone.pri_103
        split_ifs
        · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
          have hri : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
          exact add_le_add (mul_le_mul hri h1 (by positivity) (by positivity)) h2
        · simp
      · rw [Set.indicator_of_notMem h]
        positivity
    · unfold prime_sign_order com_125.mat_100 sign_order_of_weights_1 com_125.Cone.pri_103
      simp
    · unfold prime_sign_order com_125.mat_100 sign_order_of_weights_1 com_125.Cone.pri_103
      have : ¬ m < 1 := by omega
      simp [this]
  have h_loc_11017 : ∀ v, optional_residue_weight S 1 (sign_order_of_weights_1 r (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (c v))) Z (ℓ v) =
      optional_residue_weight S 1 (prime_sign_order p r (ω v) (c v)) Z (ℓ v) := by
    intro v
    cases ℓ v with
    | none =>
      simp only [optional_residue_weight, signed_theta_value, com_125.Cone.homogeneous_mem_span_of_degree_gt, Function.comp_apply]
      congr 1
      funext α
      exact (filtration_eq_sum_increments S 1 _ _).symm
    | some u =>
      simp only [optional_residue_weight, theta_signed_value, com_125.Cone.homogeneous_mem_span_of_degree_gt]
      congr 1
      funext α
      exact (filtration_eq_sum_increments S 1 _ _).symm
  have h_loc_19966 : ∀ v, marked_fiber_transform D (indexed_majorant r (ω v) (c v)) e (ℓ v) =
      marked_fiber_transform D (fun i => prime_sign_order p r (ω v) (c v) i 0) e (ℓ v) := by
    intro v
    have height_bihomogeneous_le : ∀ i, prime_sign_order p r (ω v) (c v) i 0 = com_125.mat_100 p (indexed_majorant r (ω v) (c v) i) := by
      intro i
      simp [prime_sign_order, sign_order_of_weights_1, indexed_majorant, com_125.Cone.pri_103]
    cases ℓ v with
    | none => simp only [marked_fiber_transform, height_bihomogeneous_le, local_mean_square_idempotent]
    | some u => simp only [marked_fiber_transform, height_bihomogeneous_le, local_mean_square_idempotent]
  have h_loc_24243 : siegel_uniformization_1 fun ω (α : Fin (r + 1)) => (fun α ω => Z ω α) α ω := int_109
  obtain ⟨B, hB, h_mem_481⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_loc_24243 h_loc_13196
  obtain ⟨h_arg_3910, h_loc_8599, -, -, hoff, h_loc_10909⟩ := observable_family_polar_bounds (W := W) h_loc_24243 hB
  have hfd : ∀ x : W.M.F, bou_100 e x → Mri_100.weighted_witt_matrix_condition (observable_family_value W 1 fun α ω => Z ω α) h_arg_3910 x := by
    intro x hx
    refine h_loc_10909 0 Nat.one_pos _ (hx.mono ?_)
    intro ω ω' h
    funext α
    have := congrFun h α
    simpa only [h_loc_13288] using this
  have h_loc_3997 : ∀ v, Mri_100.weighted_witt_matrix_condition (observable_family_value W 1 fun α ω => Z ω α) h_arg_3910 (optional_residue_weight S 1 (prime_sign_order p r (ω v) (c v)) Z (ℓ v)) := by
    intro v
    refine hfd _ ((bounded_optional_residue_weight S (hT v) int_109 (ℓ v)).mono ?_)
    intro ω ω' h
    simp only [h_arg_7554, h]
  have h_le_267 : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition (observable_family_value W 1 fun α ω => Z ω α) h_arg_3910
      (optional_residue_weight S 1 (prime_sign_order p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := fun v wed_100 =>
    h_loc_8599.weighted_matrix_condition_add_2 (h_loc_3997 v) (hoff _ ((hy v wed_100).exists_common_exceptional_integer h_mem_481))
  have h_loc_19040 : ∀ v ∈ N, PrimeLocalAnalysis.SquareCornerBounds (observable_family_value W 1 fun α ω => Z ω α)
      (marked_fiber_transform D (fun i => prime_sign_order p r (ω v) (c v) i 0) e (ℓ v) ⊞₂ y v)
      (optional_residue_weight S 1 (prime_sign_order p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := by
    intro v wed_100
    have hfb := marked_fiber_transform_bounded (D := D) he (γ := fun i => prime_sign_order p r (ω v) (c v) i 0)
      (fun i => by
        obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hT v i
        exact ⟨hm 0, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB 0 μ⟩⟩) (ℓ v)
    refine (bilinear_le_of_corner_bounds h_loc_8599 (h_loc_3997 v) (hoff _ ((hy v wed_100).exists_common_exceptional_integer h_mem_481))
      (PrimeIndexedMeasures.square_corner_bounds_symm_1 (initial_observable_square_bounds S he _ (hT v) (ℓ v))) (PrimeIndexedMeasures.square_corner_refl _ _)).2 ?_
    rw [bilinear_form_eq_zero_of_indep h_loc_13196 (residue_weight_mem_polar_cone S (hT v) int_109 (ℓ v)) (bounded_optional_residue_weight S (hT v) int_109 (ℓ v)) (hy v wed_100),
      bilinear_form_eq_zero_of_indep h_loc_13163 hfb.1 hfb.2 (hy v wed_100)]
  have h1 := (square_corner_family_bound h_loc_8599 N h_le_267 h_loc_19040 s).1
  have h2 := indep_projective_weight_bound S hW int_109 h_loc_13196 N ω c hω hc ℓ hℓ hy s
  simp only [← h_loc_11017] at h1
  simp only [h_loc_19966]
  exact (pow_le_pow_left₀ (matrix_norm_nonneg _) h1 2).trans h2


theorem projective_subset_weight_bound (hW : com_125.pri_102) (S : DerivationEmbeddingInvariance D) {e : characteristic_locus → Fin (r + 1) → ZMod p} (he : siegel_uniformization_1 e)
    {Δ : Type} {Z' : characteristic_locus → Δ} (h_loc_13163 : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, measurable_bounded_on_fundamental_interval p (ω v)) (hc : ∀ v, measurable_bounded_on_fundamental_interval p (c v))
    (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z' (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => marked_fiber_transform D (indexed_majorant r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      projective_family_weight_1 p r N (fun v => com_125.Cone.pri_103 1 (ω v)) (fun v => com_125.Cone.pri_103 1 (c v)) 0 +
        isi_100 (real_place_factor p N y s) ^ 2 :=
  independent_residue_weight_estimate S hW he h_loc_13163 N ω c hω hc ℓ hℓ hy s

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ResidueAverages

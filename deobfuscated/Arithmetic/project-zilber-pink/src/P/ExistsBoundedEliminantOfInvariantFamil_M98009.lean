module

public import P.PowMulMemOfSpanMulLe_M06631

public import P.ExistsValuationAdaptedCoordinates_M82173

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

private theorem measurable_bounded_zero : measurable_bounded_on_fundamental_interval p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact le_rfl⟩⟩

private theorem measurable_bounded_smul {γ : ℝ → NNReal} (c : NNReal) (hγ : measurable_bounded_on_fundamental_interval p γ) :
    measurable_bounded_on_fundamental_interval p (c • γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  exact ⟨hγ.1.const_smul c, ⟨c * C, by
    rintro _ ⟨μ, hμ, rfl⟩
    exact mul_le_mul' le_rfl (hC ⟨μ, hμ, rfl⟩)⟩⟩

private theorem measurable_bounded_add {γ γ' : ℝ → NNReal} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    measurable_bounded_on_fundamental_interval p (γ + γ') := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact ⟨hγ.1.add hγ'.1, ⟨C + C', by
    rintro _ ⟨μ, hμ, rfl⟩
    exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)⟩⟩

private theorem conjugate_correspondence_ne_self (t : OnePoint (ZMod p)) : exists_conjugate_correspondence t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem basis_add_smul_ne_zero (s : OnePoint (ZMod p)) : projective_line_vector_1 s ≠ 0 := by
  simpa using (linear_independent_projective_vectors (conjugate_correspondence_ne_self s).symm).ne_zero 0

private theorem generators_add_eq_box (B : NormalizedActionData p M) {γ γ' : ℝ → NNReal} (hγ : measurable_bounded_on_fundamental_interval p γ)
    (hγ' : measurable_bounded_on_fundamental_interval p γ') (t : OnePoint (ZMod p)) :
    polynomial_expression_bound_map_of_monomials B (γ + γ') t = Ari_102.MetricCone.box (polynomial_expression_bound_map_of_monomials B γ t) (polynomial_expression_bound_map_of_monomials B γ' t) :=
  NormalizedActionData.configuration_add_eq_union B hγ hγ' (basis_add_smul_ne_zero t)

private theorem linear_fraction_generators_smul (B : NormalizedActionData p M) {γ : ℝ → NNReal} (hγ : measurable_bounded_on_fundamental_interval p γ) (c : NNReal)
    (t : OnePoint (ZMod p)) : polynomial_expression_bound_map_of_monomials B (c • γ) t = c • polynomial_expression_bound_map_of_monomials B γ t :=
  NormalizedActionData.map_smul_of_ne_zero B hγ c (basis_add_smul_ne_zero t)

private theorem dist_real_place_factor_le_sum (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : dist (real_place_factor p N z s) (real_place_factor p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have h := dist_finite_modification_le p (Finset.map (exists_intermediate_field_with_indep_generators p) N) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
    (fun v => z' (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s)
  simp only [Finset.sum_map, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective _] at h
  exact h

private theorem homogeneous_bounds_reindex (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : Ari_102.Mri_100.compatible_ring_filtrations n n')
    (hz : ∀ v ∈ N, Ari_102.MetricCone.HomogeneousEliminationData n n' (z v)) : Ari_102.MetricCone.HomogeneousEliminationData n n' (real_place_factor p N z s) := by
  refine (hn.weighted_condition_iff_elimination).mp (weighted_condition_finite_modification p _ _ _ hn fun v wed_100 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp wed_100
  rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective u]
  exact (hn.weighted_condition_iff_elimination).mpr (hz u hu)

private theorem real_place_factor_smul (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : Ari_102.Mri_100.compatible_ring_filtrations n n')
    (hz : ∀ v ∈ N, Ari_102.MetricCone.HomogeneousEliminationData n n' (z v)) (c : NNReal) :
    real_place_factor p N (fun v => Ari_102.MetricCone.box (z v) (c • n)) s =
      Ari_102.MetricCone.box (real_place_factor p N z s) (((N.card : NNReal) * c) • n) := by
  have h := finite_modification_add_smul p (Finset.map (exists_intermediate_field_with_indep_generators p) N) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
    (exists_intermediate_field_with_indep_generators p s) hn (fun v wed_100 => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp wed_100
      rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective u]
      exact (hn.weighted_condition_iff_elimination).mpr (hz u hu)) (fun _ => c)
  simpa [real_place_factor, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using h

private theorem box_modulus_reindex {B : NormalizedActionData p M} {γ : ℝ → NNReal}
    (hγ : measurable_bounded_on_fundamental_interval p γ) {y : M.F} (hy : ContinuousMeasureTheory_1.AlgebraicCoordinateData B γ y) :
    filtration_family_condition (fun v => ContinuousMeasureTheory_1.change_box_modulus B γ (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) y := by
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators p u) = u :=
    Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective
  have h0 : Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
      ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((0 : ZMod p) : OnePoint (ZMod p))]; congr 1
    exact congrArg Option.some (map_zero (algebraMap (ZMod p) (padic_matrix_set_transform p))).symm
  have h1 : Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
      ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((1 : ZMod p) : OnePoint (ZMod p))]; congr 1
  have hi : Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (OnePoint.infty : OnePoint (padic_matrix_set_transform p)) =
      OnePoint.infty := by
    rw [← hinv OnePoint.infty]; congr 1
  have hei_103 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    simp
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1, hi]
  · exact AlgebraicCoordinateData.change_modulus_compatibility hγ hy hei_103
  · exact AlgebraicCoordinateData.change_modulus_compatibility hγ hy (OnePoint.coe_ne_infty _)
  · exact AlgebraicCoordinateData.change_modulus_compatibility hγ hy (OnePoint.coe_ne_infty _)

private theorem coordinate_family_box_bound {B : NormalizedActionData p M} {γ : ℝ → NNReal} (hγ : measurable_bounded_on_fundamental_interval p γ)
    {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : NNReal) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ContinuousMeasureTheory_1.AlgebraicCoordinateData B γ (y v))
    (s : OnePoint (ZMod p)) :
    real_place_factor p N (fun v => Ari_102.MetricCone.box (ω • ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ v) (y v)) s =
      Ari_102.MetricCone.box
        (Ari_102.MetricCone.box ((((N.card : NNReal) * ω - projective_set_weight N ω) / 2) • ContinuousMeasureTheory_1.V B γ)
          (projective_set_weight N ω • ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ (exists_scaled_comparison_maps N ω s)))
        (real_place_factor p N y s) := by
  have h_loc_17663 : Ari_102.Mri_100.compatible_ring_filtrations (ContinuousMeasureTheory_1.V B γ) (ContinuousMeasureTheory_1.V' B γ) :=
    compatible_vector_covector_pair B hγ
  have h_loc_1720 : ∀ v, Ari_102.MetricCone.HomogeneousEliminationData (ContinuousMeasureTheory_1.V B γ) (ContinuousMeasureTheory_1.V' B γ)
      (ContinuousMeasureTheory_1.change_box_modulus B γ v) := fun v => (homogeneous_elimination_transforms B hγ hγ v).1
  have to_homogeneous_elimination_data : ∀ v ∈ N, Ari_102.MetricCone.HomogeneousEliminationData (ContinuousMeasureTheory_1.V B γ) (ContinuousMeasureTheory_1.V' B γ) (y v) :=
    fun v wed_100 => AlgebraicCoordinateData.homogeneous_elimination_transforms hγ (hy v wed_100)
  have coefficient_linear_map_3 : ∀ (c : NNReal) v, c • ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ v =
      Ari_102.MetricCone.box (c • ContinuousMeasureTheory_1.change_box_modulus B γ v) ((c * (1 / 2)) • ContinuousMeasureTheory_1.V B γ) := by
    intro c v
    rw [← (change_box_add_half B hγ v).1, Ari_102.MetricCone.smul_metric_cone_box, smul_smul]
  have hz : ∀ v ∈ N, Ari_102.MetricCone.HomogeneousEliminationData (ContinuousMeasureTheory_1.V B γ) (ContinuousMeasureTheory_1.V' B γ)
      (Ari_102.MetricCone.box (ω • ContinuousMeasureTheory_1.change_box_modulus B γ v) (y v)) :=
    fun v wed_100 => Ari_102.MetricCone.HomogeneousEliminationData.box h_loc_17663 ((h_loc_1720 v).smul ω) (to_homogeneous_elimination_data v wed_100)
  have outside_exceptional_primes : ∀ v ∈ N, Ari_102.MetricCone.box (ω • ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ v) (y v) =
      Ari_102.MetricCone.box (Ari_102.MetricCone.box (ω • ContinuousMeasureTheory_1.change_box_modulus B γ v) (y v))
        ((ω * (1 / 2)) • ContinuousMeasureTheory_1.V B γ) := fun v wed_100 => by
    rw [coefficient_linear_map_3]
    exact add_smul_right_comm h_loc_17663 ((h_loc_1720 v).smul ω) (to_homogeneous_elimination_data v wed_100) _
  rw [real_place_factor_congr_1 N s outside_exceptional_primes, real_place_factor_smul N s h_loc_17663 hz]
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators p u) = u :=
    Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective
  have h_loc_16003 := projective_filtration_weight_bound p (pairing_singleton_eq_integral B)
    (measure_structure_of_indicator hγ hI) N
    (fun v => y (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
    (fun v wed_100 => by simpa only [hinv] using box_modulus_reindex hγ (hy v wed_100))
    (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
  simp only [hinv] at h_loc_16003
  change real_place_factor p N (fun v => Ari_102.MetricCone.box (ω • ContinuousMeasureTheory_1.change_box_modulus B γ v) (y v)) s =
    Ari_102.MetricCone.box (projective_set_weight N ω • ContinuousMeasureTheory_1.change_box_modulus B γ (exists_scaled_comparison_maps N ω s)) (real_place_factor p N y s) at h_loc_16003
  have hA := (h_loc_1720 (exists_scaled_comparison_maps N ω s)).smul (projective_set_weight N ω)
  have hY := homogeneous_bounds_reindex N s h_loc_17663 to_homogeneous_elimination_data
  rw [h_loc_16003, coefficient_linear_map_3, Ari_102.MetricCone.binary_sum_comm (_ • ContinuousMeasureTheory_1.V B γ),
    (Ari_102.MetricCone.HomogeneousEliminationData.opposite_translations_cancel h_loc_17663 hA _ _).1,
    ← add_smul_right_comm h_loc_17663 hA hY]
  have hle : projective_set_weight N ω ≤ (N.card : NNReal) * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using projective_weight_sum_le_sum_1 N fun _ => ω
  congr 3
  rw [← NNReal.coe_inj]
  push_cast [NNReal.coe_sub hle]
  ring

private theorem value_zero_1 (B : NormalizedActionData p M) : ContinuousMeasureTheory_1.V B 0 = 0 := by
  have h := smul_vector B (measurable_bounded_zero (p := p)) 0
  rwa [zero_smul, Ari_102.MetricCone.nnreal_zero_smul] at h

private theorem constant_residue_compatible (B : NormalizedActionData p M) {γ : ℝ → NNReal} (hγ : measurable_bounded_on_fundamental_interval p γ)
    (v : OnePoint (ZMod p)) :
    ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ v ∈ Ari_102.MetricCone.valuation_tuple_compatibility (projective_parameter_pairs B fun _ => v) := by
  classical
  have h_loc_15316 : AuxiliarySizeBounds (fun _ : ℝ => v) 0 (fun t => if t = v then γ else 0) := by
    refine ⟨measurable_bounded_zero, fun t => ?_, fun t μ hμ => ?_⟩
    · split_ifs
      exacts [hγ, measurable_bounded_zero]
    · split_ifs at hμ with h
      · exact h.symm
      · exact absurd rfl hμ
  have h := AuxiliarySizeBounds.pow_mul_mem_of_span_mul_le B h_loc_15316
  rw [AuxiliarySizeBounds.valuation_add_single_coordinate B h_loc_15316 (s := v)
    fun u hu μ _ => by simp [hu]] at h
  simpa [value_zero_1, Ari_102.MetricCone.zero_box_add_1] using h

private theorem measurable_bounded_fiber_indicator {q : ℕ} {κ : ℝ → ℕ} (hκ : Measurable κ) (n : ℕ) :
    measurable_bounded_on_fundamental_interval q ((κ ⁻¹' {n}).indicator Real.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator (hκ (measurableSet_singleton n)), ⟨(q : NNReal), ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ κ ⁻¹' {n}
  · simpa [h, Real.toNNReal_le_iff_le_coe] using hμ.2.le
  · simp [h]

private noncomputable def transform_normalized_action (B : NormalizedActionData p M) (g : residue_linear_subgroup p) : NormalizedActionData p M :=
  { B with
    φ := B.φ.comp (B.a.hom g)
    eta_100 := fun ι _ S => (B.eta_100 ι _).trans (B.a.eta_100 g ι S) }

private theorem linear_action_apply (B : NormalizedActionData p M) (g : residue_linear_subgroup p) (γ : ℝ → NNReal) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    (transform_normalized_action B g).F γ d = B.F γ ((g : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p) d) := by
  unfold NormalizedActionData.F
  split_ifs with h
  · exact congrArg (Ari_102.Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit)) ((B.B.frame_vanishing_and_independence ⟨γ, h⟩).equivariant_on_nonzero g d hd)
  · rfl

private theorem normalized_action_chart_change (B : NormalizedActionData p M) (g : residue_linear_subgroup p) (γ : ℝ → NNReal) {φ : CommonFormallyEtaleHypersurfaceChart p}
    (hφ : etale_chart_condition p φ) :
    (transform_normalized_action B g).H γ φ =
      B.H γ (φ ∘ₗ ((g : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p).symm : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p)) := by
  unfold NormalizedActionData.H
  split_ifs with h
  · exact congrArg (Ari_102.Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit)) ((B.B.frame_vanishing_and_independence ⟨γ, h⟩).dual_equivariant g φ hφ)
  · rfl

private theorem chart_condition_comp_inverse (g : residue_linear_subgroup p) {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) :
    etale_chart_condition p (φ ∘ₗ ((g : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p).symm : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p)) := by
  refine ⟨fun h0 => hφ.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have h1 := LinearMap.congr_fun h0 ((g : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p) v)
    simpa using h1
  · filter_upwards [hφ.2, (g⁻¹).2] with n hn hg
    have hg' : (g : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p).symm (e p n) = e p n := hg
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hg', hn]

private theorem eventually_zero (v : finite_coordinate_space p) : ∀ᶠ n in atTop, v n = 0 := by
  rw [← Nat.cofinite_eq_atTop]
  exact v.support.finite_toSet.eventually_cofinite_notMem.mono fun n hn => by simpa using hn

private theorem delta_apply_1 (i j : ℕ) : e p i j = if i = j then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private def transvection_equiv (ψ : CommonFormallyEtaleHypersurfaceChart p) (w : finite_coordinate_space p) (hw : ψ w = 0) : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p where
  toFun v := v + ψ v • w
  invFun v := v - ψ v • w
  map_add' u v := by simp only [map_add, add_smul]; abel
  map_smul' c v := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  left_inv v := by simp only [map_add, map_smul, hw, smul_eq_mul, mul_zero, add_zero, add_sub_cancel_right]
  right_inv v := by simp only [map_sub, map_smul, hw, smul_eq_mul, mul_zero, sub_zero, sub_add_cancel]

private def residue_subgroup_of_eventual_vanishing (ψ : CommonFormallyEtaleHypersurfaceChart p) (w : finite_coordinate_space p) (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0) : residue_linear_subgroup p :=
  ⟨transvection_equiv ψ w hw, by
    change ∀ᶠ n in atTop, e p n + ψ (e p n) • w = e p n
    filter_upwards [hψ] with n hn
    rw [hn, zero_smul, add_zero]⟩

private theorem transvection_apply {ψ : CommonFormallyEtaleHypersurfaceChart p} {w : finite_coordinate_space p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    (v : finite_coordinate_space p) : (residue_subgroup_of_eventual_vanishing ψ w hw hψ).1 v = v + ψ v • w := rfl

private theorem chart_reindex_coordinate_functional {ψ : CommonFormallyEtaleHypersurfaceChart p} {w : finite_coordinate_space p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    {m : ℕ} (hm : w m = 0) : chart_action_reindex (residue_subgroup_of_eventual_vanishing ψ w hw hψ) (indexed_coordinate_functional p m) = indexed_coordinate_functional p m := by
  refine LinearMap.ext fun v => ?_
  change (v - ψ v • w) m = v m
  simp [hm]

private theorem contracting_expansion_estimate (i : ℕ) {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : ∀ᶠ n in atTop, φ (e p n) = 0)
    (hd : φ d = 1) :
    ∃ g : residue_linear_subgroup p, g.1 (e p i) = d ∧ chart_action_reindex g (indexed_coordinate_functional p i) = φ ∧
      (∀ j < i, φ (e p j) = 0 → g.1 (e p j) = e p j) ∧
      (∀ᶠ m in atTop, g.1 (e p m) = e p m) ∧ ∀ᶠ m in atTop, chart_action_reindex g (indexed_coordinate_functional p m) = indexed_coordinate_functional p m := by
  obtain ⟨k, hik, hdk, h_loc_3979⟩ :=
    ((eventually_gt_atTop i).and ((eventually_zero d).and hφ)).exists
  have hik' : i ≠ k := hik.ne
  have h1 : indexed_coordinate_functional p i (e p k) = 0 := by simp [coordinate_functional_apply_basis, hik']
  have h_loc_22162 : ∀ᶠ n in atTop, indexed_coordinate_functional p i (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [coordinate_functional_apply_basis, hn.ne]
  let t₁ := residue_subgroup_of_eventual_vanishing (indexed_coordinate_functional p i) (e p k) h1 h_loc_22162
  let ψ : CommonFormallyEtaleHypersurfaceChart p := φ + (1 - φ (e p i)) • indexed_coordinate_functional p k
  have hψ : ∀ v, ψ v = φ v + (1 - φ (e p i)) * v k := fun v => rfl
  have h2 : ψ (d - (e p i + e p k)) = 0 := by
    rw [hψ]
    simp only [map_sub, map_add, hd, h_loc_3979, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      hdk, delta_apply_1, hik', ↓reduceIte]
    ring
  have h_loc_13181 : ∀ᶠ n in atTop, ψ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn analytic_bound_of_normalizer_reduction
    simp [hψ, hn, delta_apply_1, analytic_bound_of_normalizer_reduction.ne']
  let t₂ := residue_subgroup_of_eventual_vanishing ψ (d - (e p i + e p k)) h2 h_loc_13181
  have h_loc_10762 : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁).1 (e p j) = e p j := by
    intro j hji hjk h_ne_zero_746
    change t₂.1 (t₁.1 (e p j)) = e p j
    rw [transvection_apply, transvection_apply]
    simp [coordinate_functional_apply_basis, Ne.symm hji, hψ, h_ne_zero_746, delta_apply_1, hjk]
  have hg₁ : (t₂ * t₁).1 (e p i) = d := by
    change t₂.1 (t₁.1 (e p i)) = d
    have hs : indexed_coordinate_functional p i (e p i) = 1 := by simp [coordinate_functional_apply_basis]
    have hc : ψ (e p i + e p k) = 1 := by
      rw [hψ]
      simp only [map_add, h_loc_3979, Finsupp.coe_add, Pi.add_apply, delta_apply_1, hik', ↓reduceIte]
      ring
    rw [transvection_apply, transvection_apply, hs, one_smul, hc, one_smul, add_sub_cancel]
  let χ : CommonFormallyEtaleHypersurfaceChart p := indexed_coordinate_functional p i - φ ∘ₗ (t₂ * t₁).1.toLinearMap
  have h3 : χ (e p i) = 0 := by
    change indexed_coordinate_functional p i (e p i) - φ ((t₂ * t₁).1 (e p i)) = 0
    rw [hg₁, hd]
    simp [coordinate_functional_apply_basis]
  have h_loc_15506 : ∀ᶠ n in atTop, χ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn analytic_bound_of_normalizer_reduction
    change indexed_coordinate_functional p i (e p n) - φ ((t₂ * t₁).1 (e p n)) = 0
    rw [h_loc_10762 n (hik.trans analytic_bound_of_normalizer_reduction).ne' analytic_bound_of_normalizer_reduction.ne' hn, hn]
    simp [coordinate_functional_apply_basis, (hik.trans analytic_bound_of_normalizer_reduction).ne]
  let t₃ := residue_subgroup_of_eventual_vanishing χ (e p i) h3 h_loc_15506
  have hfix : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁ * t₃).1 (e p j) = e p j := by
    intro j hji hjk h_ne_zero_746
    change (t₂ * t₁).1 (t₃.1 (e p j)) = e p j
    have : χ (e p j) = 0 := by
      change indexed_coordinate_functional p i (e p j) - φ ((t₂ * t₁).1 (e p j)) = 0
      rw [h_loc_10762 j hji hjk h_ne_zero_746, h_ne_zero_746]
      simp [coordinate_functional_apply_basis, Ne.symm hji]
    rw [transvection_apply, this, zero_smul, add_zero, h_loc_10762 j hji hjk h_ne_zero_746]
  refine ⟨t₂ * t₁ * t₃, ?_, ?_, ?_, ?_, ?_⟩
  · change (t₂ * t₁).1 (t₃.1 (e p i)) = d
    rw [transvection_apply, h3, zero_smul, add_zero, hg₁]
  · refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (t₂ * t₁ * t₃).1.surjective v
    change indexed_coordinate_functional p i ((t₂ * t₁ * t₃).1.symm ((t₂ * t₁ * t₃).1 w)) = φ ((t₂ * t₁).1 (t₃.1 w))
    rw [LinearEquiv.symm_apply_apply, transvection_apply, map_add, map_smul, hg₁, map_add, map_smul, hd]
    change indexed_coordinate_functional p i w = φ ((t₂ * t₁).1 w) + (indexed_coordinate_functional p i w - φ ((t₂ * t₁).1 w)) • 1
    rw [smul_eq_mul, mul_one, add_sub_cancel]
  · intro j hj h_ne_zero_746
    exact hfix j hj.ne (hj.trans hik).ne h_ne_zero_746
  · filter_upwards [hφ, eventually_gt_atTop k] with m hm global_bound_of_local_estimates_1
    exact hfix m (hik.trans global_bound_of_local_estimates_1).ne' global_bound_of_local_estimates_1.ne' hm
  · filter_upwards [eventually_zero d, eventually_gt_atTop k] with m hdm global_bound_of_local_estimates_1
    have hmi : i ≠ m := (hik.trans global_bound_of_local_estimates_1).ne
    change chart_action_reindex t₂ (chart_action_reindex t₁ (chart_action_reindex t₃ (indexed_coordinate_functional p m))) = indexed_coordinate_functional p m
    rw [chart_reindex_coordinate_functional _ _ (by simp [delta_apply_1, hmi]), chart_reindex_coordinate_functional _ _ (by simp [delta_apply_1, global_bound_of_local_estimates_1.ne]),
      chart_reindex_coordinate_functional _ _ (by simp [hdm, delta_apply_1, hmi, global_bound_of_local_estimates_1.ne])]

private theorem exists_residue_map_of_independent_pair {d d' : finite_coordinate_space p} (coefficient_linear_map_3 : LinearIndependent (ZMod p) ![d, d']) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = d ∧ g.1 (e p 1) = d' := by
  rw [LinearIndependent.pair_iff] at coefficient_linear_map_3
  obtain ⟨l, hl⟩ : ∃ l, d l ≠ 0 := by
    by_contra h
    push Not at h
    have has_matrix_derivative_at_ratio : d = 0 := Finsupp.ext fun l => by simpa using h l
    exact one_ne_zero (coefficient_linear_map_3 1 0 (by simp [has_matrix_derivative_at_ratio])).1
  have hφ : ((d l)⁻¹ • indexed_coordinate_functional p l) d = 1 := inv_mul_cancel₀ hl
  have h_loc_19537 : ∀ᶠ n in atTop, ((d l)⁻¹ • indexed_coordinate_functional p l) (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l] with n hn
    simp [coordinate_functional_apply_basis, hn.ne]
  obtain ⟨g₂, hg₂, -, -, -, -⟩ := contracting_expansion_estimate 0 h_loc_19537 hφ
  obtain ⟨u, rfl⟩ := g₂.1.surjective d'
  have eva_108 : u - u 0 • e p 0 ≠ 0 := by
    intro h
    have hu : u 0 • e p 0 = u := (sub_eq_zero.1 h).symm
    have := (coefficient_linear_map_3 (u 0) (-1) (by rw [← hg₂, ← map_smul, hu, neg_one_smul, add_neg_cancel])).2
    exact one_ne_zero (neg_eq_zero.1 this)
  obtain ⟨l', hl'⟩ : ∃ l', (u - u 0 • e p 0) l' ≠ 0 := by
    by_contra h
    push Not at h
    exact eva_108 (Finsupp.ext fun l => by simpa using h l)
  have h_ne_89 : l' ≠ 0 := by
    rintro rfl
    simp [delta_apply_1] at hl'
  have hχ : (((u - u 0 • e p 0) l')⁻¹ • indexed_coordinate_functional p l') (u - u 0 • e p 0) = 1 := inv_mul_cancel₀ hl'
  have h_diff_32 : ∀ᶠ n in atTop, (((u - u 0 • e p 0) l')⁻¹ • indexed_coordinate_functional p l') (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l'] with n hn
    simp [coordinate_functional_apply_basis, hn.ne]
  obtain ⟨h, hh₁, -, hfix, -, -⟩ := contracting_expansion_estimate 1 h_diff_32 hχ
  have hh₀ : h.1 (e p 0) = e p 0 := hfix 0 one_pos (by simp [coordinate_functional_apply_basis, h_ne_89])
  have ht : indexed_coordinate_functional p 1 (u 0 • e p 0) = 0 := by simp [coordinate_functional_apply_basis]
  have h_loc_3833 : ∀ᶠ n in atTop, indexed_coordinate_functional p 1 (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp [coordinate_functional_apply_basis, hn.ne]
  refine ⟨g₂ * h * residue_subgroup_of_eventual_vanishing (indexed_coordinate_functional p 1) (u 0 • e p 0) ht h_loc_3833, ?_, ?_⟩
  · change g₂.1 (h.1 (e p 0 + indexed_coordinate_functional p 1 (e p 0) • (u 0 • e p 0))) = d
    simp [coordinate_functional_apply_basis, hh₀, hg₂]
  · change g₂.1 (h.1 (e p 1 + indexed_coordinate_functional p 1 (e p 1) • (u 0 • e p 0))) = g₂.1 u
    have hs : indexed_coordinate_functional p 1 (e p 1) = 1 := by simp [coordinate_functional_apply_basis]
    rw [hs, one_smul, map_add, hh₁, map_smul, hh₀, sub_add_cancel]


def exists_bounded_eliminant_of_invariant_family (γ : ℝ → ℝ≥0) : M.F := field B (hom (exists_valuation_adapted_coordinates N) γ) fun t => hom (field_tower_derivation_property_of_uniformity N s t) γ

def differentiable_on_fderiv_apply (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := exists_scaled_comparison_maps N (γ μ / μ.toNNReal) s

theorem exists_equivariant_coordinate_lift_1 (hγ : measurable_bounded_on_fundamental_interval p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    AuxiliarySizeBounds (differentiable_on_fderiv_apply N s γ') (hom (exists_valuation_adapted_coordinates N) γ) fun t => hom (field_tower_derivation_property_of_uniformity N s t) γ := by
  refine ⟨ZeroPreservingLipschitz.measurable_bounded_hom (adapted_coordinates_spec N) hγ,
    fun t => ZeroPreservingLipschitz.measurable_bounded_hom (two_torsion_cardinality_spec N s t) hγ, fun t μ hμ => ?_⟩
  obtain ⟨h0, ht⟩ := scaled_comparison_of_nonzero_coefficient N s t hμ
  simp only [differentiable_on_fderiv_apply]
  rw [← h μ h0]
  exact ht

theorem val_111 (hγ : measurable_bounded_on_fundamental_interval p γ) : AuxiliarySizeBounds (differentiable_on_fderiv_apply N s γ) (hom (exists_valuation_adapted_coordinates N) γ) fun t => hom (field_tower_derivation_property_of_uniformity N s t) γ := by
  exact exists_equivariant_coordinate_lift_1 N s hγ fun _ _ => rfl

theorem hom_add_factorization (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    AuxiliarySizeBounds (differentiable_on_fderiv_apply N s (γ + γ')) (hom (exists_valuation_adapted_coordinates N) γ) (fun t => hom (field_tower_derivation_property_of_uniformity N s t) γ) ∧
      AuxiliarySizeBounds (differentiable_on_fderiv_apply N s (γ + γ')) (hom (exists_valuation_adapted_coordinates N) γ') fun t => hom (field_tower_derivation_property_of_uniformity N s t) γ' := by
  refine ⟨exists_equivariant_coordinate_lift_1 N s hγ fun μ hμ => ?_, exists_equivariant_coordinate_lift_1 N s hγ' fun μ hμ => ?_⟩
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_left hμ]
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_right hμ]

theorem bounded_eliminant_add (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    exists_bounded_eliminant_of_invariant_family B N s (γ + γ') = exists_bounded_eliminant_of_invariant_family B N s γ ⊞₂ exists_bounded_eliminant_of_invariant_family B N s γ' := by
  obtain ⟨h1, h2⟩ := hom_add_factorization N s hγ hγ' h0
  rw [exists_bounded_eliminant_of_invariant_family, exists_bounded_eliminant_of_invariant_family, exists_bounded_eliminant_of_invariant_family, ← AuxiliarySizeBounds.field_add B h1 h2,
    ZeroPreservingLipschitz.hom_add_1 (adapted_coordinates_spec N) h0]
  congr 1
  funext t
  exact ZeroPreservingLipschitz.hom_add_1
    (two_torsion_cardinality_spec N s t) h0

theorem weighted_linear_fraction_add {I : Set ℝ} (hγ : measurable_bounded_on_fundamental_interval p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    exists_bounded_eliminant_of_invariant_family B N s (ω • γ) = exists_valuation_adapted_coordinates N ω • V B γ ⊞₂ projective_set_weight N ω • polynomial_expression_bound_map_of_monomials B γ (exists_scaled_comparison_maps N ω s) := by
  have h_loc_15316 := exists_equivariant_coordinate_lift_1 N s (measurable_bounded_smul ω hγ) (γ' := ω • γ) fun _ _ => rfl
  have hhom : ∀ f : NNReal → NNReal, f 0 = 0 → hom f (ω • γ) = f ω • γ := fun f hf => by
    subst hI
    exact hom_smul_indicator f hf ω I
  have weight_difference_bound : ∀ t, hom (field_tower_derivation_property_of_uniformity N s t) (ω • γ) = field_tower_derivation_property_of_uniformity N s t ω • γ := fun t =>
    hhom _ (two_torsion_cardinality_spec N s t).zero
  rw [exists_bounded_eliminant_of_invariant_family, AuxiliarySizeBounds.valuation_add_single_coordinate B h_loc_15316 (s := exists_scaled_comparison_maps N ω s)
    fun u hu μ _ => ?_]
  · rw [hhom _ (adapted_coordinates_spec N).zero, weight_difference_bound,
      smul_vector B hγ, linear_fraction_generators_smul B hγ]
    simp [field_tower_derivation_property_of_uniformity]
  · rw [weight_difference_bound]
    simp [field_tower_derivation_property_of_uniformity, Ne.symm hu]

private theorem eliminant_zero (B : NormalizedActionData p M) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    exists_bounded_eliminant_of_invariant_family B N s 0 = 0 := by
  have h := weighted_linear_fraction_add B N s measurable_bounded_zero (Set.indicator_empty _).symm (0 : NNReal)
  rw [zero_smul, (adapted_coordinates_spec N).zero,
    projective_set_weight_zero N, Ari_102.MetricCone.nnreal_zero_smul, Ari_102.MetricCone.nnreal_zero_smul,
    Ari_102.MetricCone.box_zero_eq_top] at h
  exact h

theorem profile_difference_bound (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (exists_bounded_eliminant_of_invariant_family B N s γ) (exists_bounded_eliminant_of_invariant_family B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have key : ∀ f : NNReal → NNReal, ZeroPreservingLipschitz (N.card : NNReal) f → ∀ μ ∈ Set.Ico 1 (p : ℝ),
      |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε := fun f hf μ hμ => by
    have h1 := ZeroPreservingLipschitz.hom_pointwise_lipschitz (γ := γ) (γ' := γ') hf
      (by linarith [hμ.1] : (0 : ℝ) < μ)
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact AuxiliarySizeBounds.field_dist_le_of_close_coordinates B (exists_equivariant_coordinate_lift_1 N s hγ fun _ _ => rfl)
    (exists_equivariant_coordinate_lift_1 N s hγ' fun _ _ => rfl) (by positivity)
    (key _ (adapted_coordinates_spec N))
    fun t => key _ (two_torsion_cardinality_spec N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.independence_condition (y v))

def projective_family_bound (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  real_place_factor p N (fun v => polynomial_expression_bound_map_of_monomials B γ v ⊞₂ y v) s = exists_bounded_eliminant_of_invariant_family B N s γ ⊞₂ real_place_factor p N y s

theorem projective_bound_zero : projective_family_bound B N s y 0 := by
  have hl : ∀ v, B.F 0 (projective_line_vector_1 v) = 0 := fun v =>
    integral_transform_eq_zero B measurable_bounded_zero (basis_add_smul_ne_zero v) fun _ _ => rfl
  simp only [projective_family_bound, ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials, hl, Ari_102.MetricCone.zero_box_add_1, eliminant_zero]

include hy

theorem projective_family_bound.projective_bound_smul_add {I : Set ℝ} (hγ : measurable_bounded_on_fundamental_interval p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : measurable_bounded_on_fundamental_interval p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : projective_family_bound B N s y γ') : projective_family_bound B N s y (ω • γ + γ') := by
  have h_loc_21235 := measurable_bounded_smul ω hγ
  have h_loc_23187 : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (γ μ), h0 μ, mul_zero]
  have outside_exceptional_primes : ∀ v ∈ N, Ari_102.MetricCone.box (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B (ω • γ + γ') v) (y v) =
      Ari_102.MetricCone.box (ω • ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ v)
        (Ari_102.MetricCone.box (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ' v) (y v)) := fun v wed_100 => by
    rw [generators_add_eq_box B h_loc_21235 hγ' v, ← linear_fraction_generators_smul B hγ ω v]
    exact Ari_102.MetricCone.valuation_tuple_compatibility.indep_pair_reassoc (constant_residue_compatible B h_loc_21235 v)
      (Ari_102.MetricCone.valuation_tuple_compatibility.local_derivation_defect_le (constant_residue_compatible B hγ' v))
      (equivariant_expansion_of_congruence (hy v wed_100) _)
  have hpos : ∀ v ∈ N, AlgebraicCoordinateData B γ (Ari_102.MetricCone.box (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ' v) (y v)) := fun v wed_100 =>
    AlgebraicCoordinateData.box (algebraic_coordinates_of_disjoint hγ' hγ h0 v)
      (algebraic_coordinates_of_independence hγ (hy v wed_100))
  have hX : Ari_102.MetricCone.box ((((N.card : NNReal) * ω - projective_set_weight N ω) / 2) • V B γ)
      (projective_set_weight N ω • ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ (exists_scaled_comparison_maps N ω s)) = exists_bounded_eliminant_of_invariant_family B N s (ω • γ) :=
    (weighted_linear_fraction_add B N s hγ hI ω).symm
  have hY : real_place_factor p N (fun v => Ari_102.MetricCone.box (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ' v) (y v)) s =
      Ari_102.MetricCone.box (exists_bounded_eliminant_of_invariant_family B N s γ') (real_place_factor p N y s) := h
  obtain ⟨h1, h2⟩ := hom_add_factorization N s h_loc_21235 hγ' h_loc_23187
  unfold projective_family_bound
  rw [real_place_factor_congr_1 N s outside_exceptional_primes, coordinate_family_box_bound hγ hI ω N hpos s, hX,
    hY, bounded_eliminant_add B N s h_loc_21235 hγ' h_loc_23187]
  exact (Ari_102.MetricCone.valuation_tuple_compatibility.indep_pair_reassoc (AuxiliarySizeBounds.pow_mul_mem_of_span_mul_le B h1)
    (Ari_102.MetricCone.valuation_tuple_compatibility.local_derivation_defect_le (AuxiliarySizeBounds.pow_mul_mem_of_span_mul_le B h2))
    (equivariant_expansion_of_congruence
      ((NormalizedActionData.admissible_locus_structure B).fib N y s hy) _)).symm

theorem exists_truncated_projective_bound {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    measurable_bounded_on_fundamental_interval p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      projective_family_bound B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero =>
    have h : (fun μ => if κ μ < 0 then c (κ μ) * μ.toNNReal else 0) = (0 : ℝ → NNReal) := by
      funext μ
      simp
    rw [h]
    exact ⟨measurable_bounded_zero, projective_bound_zero B N s⟩
  | succ n ih =>
    have h : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal +
          fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with hl | he | hg
      · simp [hl, Nat.lt_succ_of_lt hl, hl.ne]
      · simp [he]
      · simp [show ¬ κ μ < n + 1 by omega, show κ μ ≠ n by omega, show ¬ κ μ < n by omega]
    rw [h]
    have hb := measurable_bounded_fiber_indicator (q := p) hκ n
    refine ⟨measurable_bounded_add (measurable_bounded_smul _ hb) ih.1,
      projective_family_bound.projective_bound_smul_add B N s hy hb rfl (c n) ih.1 (fun μ => ?_) ih.2⟩
    by_cases hμ : κ μ = n <;> simp [hμ]

omit hy [Fact p.Prime] in
theorem exists_measurable_bounded_approximation (hγ : measurable_bounded_on_fundamental_interval p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨fun μ => ⌊(γ μ : ℝ) / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1, ?_, fun μ hμ => ?_⟩
  · exact Nat.measurable_floor.comp
      (hγ.1.coe_nnreal_real.div (measurable_const.mul measurable_id))
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have prime_measure_eq_3 : (0 : ℝ) < δ := hδ
  have h_loc_511 : 0 < (δ : ℝ) * μ := mul_pos prime_measure_eq_3 hμ0
  have hx0 : 0 ≤ (γ μ : ℝ) / (δ * μ) := div_nonneg (NNReal.coe_nonneg _) h_loc_511.le
  have h_loc_2419 : (γ μ : ℝ) ≤ C := NNReal.coe_le_coe.mpr (hC ⟨μ, hμ, rfl⟩)
  have analytic_geometry : (0 : ℝ) ≤ C := C.2
  refine ⟨Nat.lt_succ_of_le (Nat.floor_le_floor ?_), ?_⟩
  · rw [div_le_div_iff₀ h_loc_511 prime_measure_eq_3]
    have h1 : (γ μ : ℝ) * δ ≤ C * δ := mul_le_mul_of_nonneg_right h_loc_2419 prime_measure_eq_3.le
    have h2 : (C : ℝ) * δ ≤ C * (δ * μ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right prime_measure_eq_3.le hμ.1) analytic_geometry
    linarith
  · have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ))
    rw [le_div_iff₀ h_loc_511] at h1
    rw [div_lt_iff₀ h_loc_511] at h2
    rw [abs_of_nonneg (by linarith)]
    nlinarith [hμ.2]

theorem projective_bound_of_measurable (hγ : measurable_bounded_on_fundamental_interval p γ) : projective_family_bound B N s y γ := by
  set R := √(B.m.real Set.univ)
  set k : ℝ := (Fintype.card (OnePoint (ZMod p)) : ℝ)
  set K : ℝ := (p : ℝ) * (N.card * R) + (2 + k) * (N.card * p * R) with h_loc_10744
  have hK : 0 ≤ K := by positivity
  have key : ∀ δ : NNReal, 0 < δ →
      dist (real_place_factor p N (fun v => Ari_102.MetricCone.box (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ v) (y v)) s)
        (Ari_102.MetricCone.box (exists_bounded_eliminant_of_invariant_family B N s γ) (real_place_factor p N y s)) ≤ δ * K := by
    intro δ hδ
    obtain ⟨κ, n, hκ, hk⟩ := exists_measurable_bounded_approximation hγ hδ
    set γ' : ℝ → NNReal := fun μ => if κ μ < n then (κ μ : NNReal) * δ * μ.toNNReal else 0
      with h_arg_3774
    have h_loc_14836 : measurable_bounded_on_fundamental_interval p γ' ∧ projective_family_bound B N s y γ' :=
      exists_truncated_projective_bound B N s hy hκ (fun j => (j : NNReal) * δ) n
    obtain ⟨hγ', hf'⟩ := h_loc_14836
    have hd : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      obtain ⟨hlt, hb⟩ := hk μ hμ
      simp only [h_arg_3774, hlt, ↓reduceIte, NNReal.coe_mul, NNReal.coe_natCast,
        Real.coe_toNNReal _ (by linarith [hμ.1] : (0 : ℝ) ≤ μ)]
      exact hb
    have hε : (0 : ℝ) ≤ δ * p := by positivity
    have hL : dist (real_place_factor p N (fun v => Ari_102.MetricCone.box (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ v) (y v)) s)
        (real_place_factor p N (fun v => Ari_102.MetricCone.box (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ' v) (y v)) s) ≤
          N.card * (δ * p * R) := by
      refine (dist_real_place_factor_le_sum N _ _ s).trans ?_
      calc ∑ v ∈ N, dist (Ari_102.MetricCone.box (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ v) (y v))
            (Ari_102.MetricCone.box (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ' v) (y v))
          ≤ ∑ _v ∈ N, δ * p * R := Finset.sum_le_sum fun v _ => by
            refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
            rw [dist_self, add_zero]
            exact dist_le_sqrt_inf_gaps B hγ hγ' (basis_add_smul_ne_zero v) hε hd
        _ = N.card * (δ * p * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h_loc_7742 : dist (Ari_102.MetricCone.box (exists_bounded_eliminant_of_invariant_family B N s γ') (real_place_factor p N y s))
        (Ari_102.MetricCone.box (exists_bounded_eliminant_of_invariant_family B N s γ) (real_place_factor p N y s)) ≤ (2 + k) * (N.card * (δ * p) * R) := by
      refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, add_zero, dist_comm]
      exact profile_difference_bound B N s hγ hγ' hε hd
    have hf'' : real_place_factor p N (fun v => Ari_102.MetricCone.box (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ' v) (y v)) s =
        Ari_102.MetricCone.box (exists_bounded_eliminant_of_invariant_family B N s γ') (real_place_factor p N y s) := hf'
    calc _ ≤ _ := dist_triangle _ (Ari_102.MetricCone.box (exists_bounded_eliminant_of_invariant_family B N s γ') (real_place_factor p N y s)) _
      _ ≤ N.card * (δ * p * R) + (2 + k) * (N.card * (δ * p) * R) :=
          add_le_add (by rw [← hf'']; exact hL) h_loc_7742
      _ = δ * K := by rw [h_loc_10744]; ring
  unfold projective_family_bound
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  have hδ : 0 < (ε / (K + 1)).toNNReal := Real.toNNReal_pos.mpr (by positivity)
  refine (key _ hδ).trans ?_
  rw [Real.coe_toNNReal _ (by positivity), zero_add, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith

omit hy in
theorem real_place_factor_eq_1 (hγ : measurable_bounded_on_fundamental_interval p γ) : real_place_factor p N (polynomial_expression_bound_map_of_monomials B γ) s = exists_bounded_eliminant_of_invariant_family B N s γ := by
  have h := projective_bound_of_measurable B N s (y := fun _ => 0)
    (fun _ _ => (NormalizedActionData.admissible_locus_structure B).cone.zero) hγ
  have h0 : real_place_factor p N (fun _ => (0 : M.F)) s = 0 := finite_point_modification_zero p _ _
  unfold projective_family_bound at h
  simpa only [Ari_102.MetricCone.box_zero_eq_top, h0] using h

omit hy in
theorem exists_common_pairing_cone {d d' : finite_coordinate_space p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : NormalizedActionData p M, B'.m = B.m ∧
    (∀ y, B.independence_condition y → B'.independence_condition y) ∧ ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ v, B.F γ (projective_linear_combination_1 p d d' v) = polynomial_expression_bound_map_of_monomials B' γ v := by
  obtain ⟨g, hg0, hg1⟩ := exists_residue_map_of_independent_pair hd
  refine ⟨transform_normalized_action B g, rfl, fun y hy d₁ φ hφ h_diff_31 => ?_, fun γ _ v => ?_⟩
  · have hd₁ : d₁ ≠ 0 := fun h => h_diff_31 (by rw [h, map_zero])
    rw [linear_action_apply B g 1 hd₁, normalized_action_chart_change B g 1 hφ]
    exact hy _ _ (chart_condition_comp_inverse g hφ) (by simpa using h_diff_31)
  · change B.F γ (projective_linear_combination_1 p d d' v) = (transform_normalized_action B g).F γ (projective_line_vector_1 v)
    rw [linear_action_apply B g γ (basis_add_smul_ne_zero v)]
    congr 1
    rcases v with _ | t
    · simp [projective_line_vector_1, projective_linear_combination_1, hg1]
    · simp [projective_line_vector_1, projective_linear_combination_1, hg0, hg1]

end Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

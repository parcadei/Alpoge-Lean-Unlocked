module

public import P.PairedCoordinateValue_M45825
public import P.LiftChangeIndex_M20150
public import P.JointParameterComparison_M07352
public import P.IndependentPairApproximation_M55734
public import P.UniformizedPolarFamilyBound_M00967
public import P.FinsetSumMemCone_M52545
public import P.PolarConeSmulAdd_M19620
public import P.MatrixFamilyPairingComm_M10674
public import P.TendstoOfFlatValuationTransfer_M30314
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.NumberFieldGaloisActions

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisCorrespondence_1

theorem bounded_parameter_set_of_relation (w : Quantitative_1.FlatUltrafilterModel L) {Γ Δ : Type} {Y : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : observable_relation Y Z)
    {y : w.W.M.F} (hy : bou_100 Y y) : bou_100 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem zero_mem_polar_1 (w : Quantitative_1.FlatUltrafilterModel L) : mem_polar_cone_1 (0 : w.W.M.F) := by
  have h0 : mem_polar_cone_1 (witt_lift_matrix_condition w.W (fun _ : characteristic_locus => ())) := mem_polar_cone_of_local ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.polar_cone_smul_add).2.2 0 _ h0
  rwa [MetricCone.nnreal_zero_smul] at this

theorem polar_cone_finset_sum_2 (w : Quantitative_1.FlatUltrafilterModel L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, mem_polar_cone_1 (u i)) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => exact zero_mem_polar_1 w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.polar_cone_smul_add).2.1 _ _ (hu a) ih

theorem uniform_pair_bounded_comparison (w : Quantitative_1.FlatUltrafilterModel L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : characteristic_locus → Γ} {T' : characteristic_locus → Δ}
    (hT : siegel_uniformization_1 (exi_114 T T')) {a b r : w.W.M.F} (ha : bou_100 T a) (hb : bou_100 T b) (hr : bou_100 T' r) (haN : mem_polar_cone_1 a)
    (h_le_3292 : mem_polar_cone_1 b) (hrN : mem_polar_cone_1 r) : dist (a ⊞₂ r) (b ⊞₂ r) = dist a b := by
  have h1 := (joint_parameter_comparison w hT ha hb hr hr haN h_le_3292 hrN hrN).2
  have h2 := (joint_parameter_comparison w hT ha ha hr hr haN haN hrN hrN).2
  have h3 := (joint_parameter_comparison w hT hb hb hr hr h_le_3292 h_le_3292 hrN hrN).2
  have e1 := MetricCone.dist_sq_eq_symm_integral (a ⊞₂ r) (b ⊞₂ r)
  have e2 := MetricCone.dist_sq_eq_symm_integral a b
  have ist_101 := MetricCone.pairing_self_eq_norm_sq (a ⊞₂ r)
  have ite_101 := MetricCone.pairing_self_eq_norm_sq (b ⊞₂ r)
  have ite_102 := MetricCone.pairing_self_eq_norm_sq a
  have fou_104 := MetricCone.pairing_self_eq_norm_sq b
  have hsq : dist (a ⊞₂ r) (b ⊞₂ r) ^ 2 = dist a b ^ 2 := by linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq

end GaloisCorrespondence_1

open GaloisCorrespondence_1

theorem move : ∀ infinite_place_bounds_1 : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ (Θ : ι → galois_weight_type L) (s : ℝ), (∀ b, galois_weight_type.power_series_evaluation_condition E.g m (Θ b)) → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      dist (E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses)
        (E.A • (E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁) ⊞₂
          (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
            (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses))) ≤ 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
  intro infinite_place_bounds_1
  refine ⟨infinite_place_bounds_1 + 1, ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF Θ s h_mem_1067 hΘ hsA h_loc_19268 k₁
  obtain ⟨hU, h_loc_19596⟩ := lift_change_index E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF
  obtain ⟨h_loc_24849, hpr, -⟩ := h_loc_19596 k₁
  obtain ⟨hm1, h_loc_17113, h_mem_114, -, -, h_loc_2998, -, h_loc_5708, h_loc_21404, -, -, -⟩ := hF
  set b₀ := eval_sum_elim_eq_algebra_map_mul k₁ with hb₀
  set ideal_measure_space : characteristic_locus → κ → mem_of_coordinate_extension E.w.D q := fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o with h_mem_405
  set T : characteristic_locus → mem_of_coordinate_extension E.w.D q' × (κ → mem_of_coordinate_extension E.w.D q) := exi_114 (SiegelGeometryCoreHypotheses b₀) ideal_measure_space with hT
  set T' : characteristic_locus → {b // b ≠ b₀} → mem_of_coordinate_extension E.w.D q' := fun o b => SiegelGeometryCoreHypotheses b.1 o with hT'
  have h_loc_20257 : siegel_uniformization_1 (exi_114 T T') := by
    let e : (ι → mem_of_coordinate_extension E.w.D q') × (κ → mem_of_coordinate_extension E.w.D q) ≃
        (mem_of_coordinate_extension E.w.D q' × (κ → mem_of_coordinate_extension E.w.D q)) × ({b // b ≠ b₀} → mem_of_coordinate_extension E.w.D q') :=
      { toFun := fun p => ((p.1 b₀, p.2), fun b => p.1 b.1)
        invFun := fun r => (fun b => if h : b = b₀ then r.1.1 else r.2 ⟨b, h⟩, r.1.2)
        left_inv := fun p => by
          refine Prod.ext (funext fun b => ?_) rfl
          by_cases h : b = b₀
          · subst h; simp
          · simp [h]
        right_inv := fun r => by
          refine Prod.ext (Prod.ext (by simp) rfl) (funext fun b => ?_)
          simp [b.2] }
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv hU e
  have hUT : siegel_uniformization_1 T := siegel_uniformization_1.exists_level_three_translate h_loc_20257
  have hUT' : siegel_uniformization_1 T' := siegel_uniformization_1.snd h_loc_20257
  have h_loc_2038 : siegel_uniformization_1 (SiegelGeometryCoreHypotheses b₀) := siegel_uniformization_1.exists_level_three_translate hUT
  have h_le_1128 : siegel_uniformization_1 ideal_measure_space := siegel_uniformization_1.snd hUT
  have h_loc_8872 : siegel_uniformization_1 (fun o b => SiegelGeometryCoreHypotheses b o) := siegel_uniformization_1.exists_level_three_translate hU
  have h_mem_1589 : ∀ b, siegel_uniformization_1 (SiegelGeometryCoreHypotheses b) := fun b => siegel_uniformization_1.tendsto_of_flat_valuation_transfer h_loc_8872 b
  have h_loc_6005 : siegel_uniformization_1 (fun o k => X k o) := siegel_uniformization_1.exists_level_three_translate h_mem_114
  have h_loc_24684 : siegel_uniformization_1 (X k₁) := (joint_iff_marginals_and_independence.1 h_loc_6005).1 k₁
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_loc_17113.trans E.scale_identity
  have h_loc_14658 : ∀ b, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_mem_1067 b⟩
  have hfB : observable_relation (SiegelGeometryCoreHypotheses b₀) T := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    exact h1
  have h_linIndep_9 : observable_relation ideal_measure_space T := by
    intro ω ω' h
    have h1 := congrArg Prod.snd h
    exact h1
  have hfK : observable_relation (X k₁) T := by
    intro ω ω' h
    apply h_loc_24849 ω ω'
    exact Prod.ext (hfB ω ω' h) (congrFun (h_linIndep_9 ω ω' h) k₁)
  have hfR : ∀ b, b ≠ b₀ → observable_relation (SiegelGeometryCoreHypotheses b) T' := fun b hb ω ω' h => congrFun h ⟨b, hb⟩
  set x := E.ℛ.pow_100 (Θ b₀) q' (SiegelGeometryCoreHypotheses b₀) with hx
  set y := E.ℛ.pow_100 (Θ b₀) q (X k₁) with hy
  set t := (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses with ht
  set com_108 := prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ b₀) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) with h_mem_588
  have hxF : bou_100 T x := bounded_parameter_set_of_relation E.w hfB (E.ℛ.fix (SiegelGeometryCoreHypotheses b₀) (h_loc_14658 b₀) h_loc_21404 h_loc_2038)
  have definable_irreducible_chart_criterion : bou_100 T y := bounded_parameter_set_of_relation E.w hfK (E.ℛ.fix (X k₁) (h_loc_14658 b₀) h_loc_5708 h_loc_24684)
  have h_ne_zero_1014 : bou_100 T (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := bounded_parameter_set_of_relation E.w h_linIndep_9 (bounded_parameter_set_of_loc h_le_1128.1)
  have htF : bou_100 T t := (box_cone_and_is_closed_of_bounded_parameters T).1.smul _ _ h_ne_zero_1014
  have h_loc_11683 : bou_100 T' com_108 := (box_cone_and_is_closed_of_bounded_parameters T').1.prime_power_fiber_scaling_finset_sum fun b hb =>
    bounded_parameter_set_of_relation E.w (hfR b (Finset.mem_filter.1 hb).2) (E.ℛ.fix (SiegelGeometryCoreHypotheses b) (h_loc_14658 b) h_loc_21404 (h_mem_1589 b))
  have h_loc_20301 : bou_100 T' (0 : E.w.W.M.F) := (box_cone_and_is_closed_of_bounded_parameters T').1.zero
  have h_loc_6434 : mem_polar_cone_1 x := E.ℛ.preserved_under_nonneg_shift (SiegelGeometryCoreHypotheses b₀) (h_loc_14658 b₀) h_loc_21404 h_loc_2038
  have h_le_2894 : mem_polar_cone_1 y := E.ℛ.preserved_under_nonneg_shift (X k₁) (h_loc_14658 b₀) h_loc_5708 h_loc_24684
  have h_loc_4764 : mem_polar_cone_1 t := (mem_polar_cone_of_local h_le_1128.1 : mem_polar_cone_1 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)).smul _
  have hrN : mem_polar_cone_1 com_108 := polar_cone_finset_sum_2 E.w _ _ fun b => E.ℛ.preserved_under_nonneg_shift (SiegelGeometryCoreHypotheses b) (h_loc_14658 b) h_loc_21404 (h_mem_1589 b)
  have h_le_4111 : mem_polar_cone_1 (0 : E.w.W.M.F) := zero_mem_polar_1 E.w
  have hP : (x ⊞₂ com_108) ⊞₂ t = (x ⊞₂ t) ⊞₂ com_108 := by
    have h := (joint_parameter_comparison E.w h_loc_20257 hxF htF h_loc_11683 h_loc_20301 h_loc_6434 h_loc_4764 hrN h_le_4111).1
    rwa [box_zero_eq_top, box_zero_eq_top] at h
  have hQ : y ⊞₂ (com_108 ⊞₂ t) = (y ⊞₂ t) ⊞₂ com_108 := by
    have h := (joint_parameter_comparison E.w h_loc_20257 definable_irreducible_chart_criterion htF h_loc_20301 h_loc_11683 h_le_2894 h_loc_4764 h_le_4111 hrN).1
    rwa [box_zero_eq_top, zero_box_add_1, binary_sum_comm t com_108] at h
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [BlowupSequenceOpenCover.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le h_diff.le)]
  have h_ne_zero_861 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := h_ne_zero_1056.le.trans h_loc_19268
  have aev_102 : s.toNNReal = E.A * (s / E.A).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ (div_nonneg hs0 h_ne_zero_861.le)]
    field_simp
  have hu : E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses = E.A • ((x ⊞₂ com_108) ⊞₂ t) := by
    have h_mem_1598 : (Finset.univ : Finset ι) = insert b₀ (Finset.univ.filter fun b => b ≠ b₀) := by
      ext b; by_cases h : b = b₀ <;> simp [h]
    have hnot : b₀ ∉ Finset.univ.filter fun b => b ≠ b₀ := by simp
    have hsplit : prime_power_fiber_scaling_finset_sum Finset.univ (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) = x ⊞₂ com_108 := by
      rw [h_mem_1598]
      exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.uniformized_polar_family_bound h_loc_8872 _ (fun b => E.ℛ.preserved_under_nonneg_shift (SiegelGeometryCoreHypotheses b) (h_loc_14658 b) h_loc_21404 (h_mem_1589 b))
        (fun b => E.ℛ.fix (SiegelGeometryCoreHypotheses b) (h_loc_14658 b) h_loc_21404 (h_mem_1589 b)) hnot
    rw [BlowupSequenceOpenCover.coordinate_correlation, show prime_power_fiber_scaling_finset_sum Finset.univ (fun b => E.A • E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) =
        E.A • prime_power_fiber_scaling_finset_sum Finset.univ (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) from (com_125.smul_finset_sum_character _ _ _).symm,
      hsplit, aev_102, ← smul_smul, smul_metric_cone_box E.A (x ⊞₂ com_108) t, ht]
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have hH : H ideal_measure_space ≤ E.sc.T ^ 2 := by
    have h_mem_1333 : H ideal_measure_space = E.galois_weight_bound_3 κ q := by
      rw [siegel_uniformization_1.H h_le_1128, BlowupSequenceOpenCover.galois_weight_bound_3, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    rw [h_mem_1333]
    calc E.galois_weight_bound_3 κ q ≤ E.Z ^ infinite_place_bounds_1 := h_loc_2998
      _ ≤ E.Z ^ (infinite_place_bounds_1 + 1) := pow_le_pow_right₀ map_zeta_ratio (by omega)
      _ ≤ E.sc.T := hE.2.1
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have h_loc_10457 : ∀ τ j μ, Θ b₀ τ j μ ≤ (s / E.A).toNNReal := by
    intro τ j μ
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg hs0 h_ne_zero_861.le), le_div_iff₀ h_ne_zero_861]
    linarith [hΘ b₀ τ j μ]
  have hs1 : (s / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]
    exact (div_le_one h_ne_zero_861).2 hsA
  have h_loc_18042 : thi_100 (fun o => E.w.conjugate_integer_family 1 (X k₁) o ≠
      1 * E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b₀) o + (fun z : κ → mem_of_coordinate_extension E.w.D q => exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (z k₁)) (ideal_measure_space o)) ≤
      E.sc.τ / 8 := by
    have he : (fun o => E.w.conjugate_integer_family 1 (X k₁) o ≠
        1 * E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b₀) o + (fun z : κ → mem_of_coordinate_extension E.w.D q => exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (z k₁)) (ideal_measure_space o)) =
        (fun o => E.w.conjugate_integer_family 1 (X k₁) o ≠ E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b₀) o + E.w.conjugate_integer_family 1 (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) o) := by
      funext o
      rw [one_mul]
    rw [he]
    linarith [E.sc.tau_pos]
  have h_loc_20222 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.galois_coordinate_transfer E.ℛ hc1 (h_loc_14658 b₀) h_loc_21404 h_loc_5708 hUT h_loc_24684 hH h_loc_10457 hs1 1
    (Or.inl rfl) (fun z : κ → mem_of_coordinate_extension E.w.D q => exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (z k₁)) h_loc_18042
  have h_loc_23856 : bou_100 T (x ⊞₂ t) := (box_cone_and_is_closed_of_bounded_parameters T).1.box _ hxF _ htF
  have h_loc_8723 : bou_100 T (y ⊞₂ t) := (box_cone_and_is_closed_of_bounded_parameters T).1.box _ definable_irreducible_chart_criterion _ htF
  have h_loc_2369 : mem_polar_cone_1 (x ⊞₂ t) := (E.w.toExt.polar_cone_smul_add).2.1 _ _ h_loc_6434 h_loc_4764
  have h_loc_24681 : mem_polar_cone_1 (y ⊞₂ t) := (E.w.toExt.polar_cone_smul_add).2.1 _ _ h_le_2894 h_loc_4764
  have hd : dist ((x ⊞₂ t) ⊞₂ com_108) ((y ⊞₂ t) ⊞₂ com_108) = dist (x ⊞₂ t) (y ⊞₂ t) :=
    uniform_pair_bounded_comparison E.w h_loc_20257 h_loc_23856 h_loc_8723 h_loc_11683 h_loc_2369 h_loc_24681 hrN
  have key : dist (E.A • ((x ⊞₂ com_108) ⊞₂ t)) (E.A • (y ⊞₂ (com_108 ⊞₂ t))) ≤
      3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
    rw [MetricCone.dist_smul_smul_1, hP, hQ, hd, dist_comm]
    calc (E.A : ℝ) * dist (y ⊞₂ t) (x ⊞₂ t) ≤ E.A * (3 * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul_of_nonneg_left h_loc_20222 E.A.coe_nonneg
      _ = 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by ring
  rw [hu]
  exact key

end ExtendedRiemannHypothesis_1.NumberFieldGaloisActions

end

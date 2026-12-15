module

public import P.SumLogBlockBoundsLe_M10802
public import P.MatrixBoundsOfEntrywiseApprox_M56830
import P.MaskedCoefficientBot_M86432
import P.ContinuousAtMatrixScale_M47454
import P.EventuallyOneLeScale_M11041
import P.SmulStepBounds_M47387

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone Con_101

namespace ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.IteratedIdealBounds}
variable {V V' : S.coordinate_neighborhood} {w : S.local_approximation_bound}

private theorem exists_residue_error_multiple (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := by
  simpa only [Fin_101.val_eq_ratio_multiplier] using S.A.eventually_exists_bounded_ratio_multiplier_1 P U

private theorem reduction_sup_gap_le_discrepancy (P : Nat.Primes) {U U' : S.A.M.Sub Unit}
    (h : S.A.GeneratedSublattice U) (h' : S.A.GeneratedSublattice U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.prime_local_discrepancy P U U' := by
  have key := Ari_102.DenseRationalPlaceSystem.average_distance_bound_finset_sup (A := S.A) P {true, false} fun b => cond b U U'
  simp only [Finset.sup_insert, Finset.sup_singleton, Bool.cond_true, Bool.cond_false] at key
  rw [Fin_101.rel_eq_of_real, Con_101.rel_eq_val_sup_sub,
    sup_eq_left.mpr ((S.A.red P).mono.le_map_sup U U')] at key
  refine (ENNReal.ofReal_le_iff_le_toReal ?_).mp key
  rw [← Ari_102.DenseRationalPlaceSystem.average_bounds_sup]
  exact Ari_102.DenseRationalPlaceSystem.prime_bound_sum_ne_top P (S.d.summable _ _ (int_102.GeneratedSublattice.sum_index_submodule h h'))

theorem reduction_inf_compatibility (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.GeneratedSublattice U) (h' : S.A.GeneratedSublattice U') :
    is_term_conditional_prod (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.prime_local_discrepancy P U U' ∧
    is_term_conditional_prod (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.prime_local_discrepancy P U U' := by
  constructor
  · rw [controlled_product_with_indicator_comm, relative_value_eq_sub_of_le ((S.A.red P).mono.le_map_sup U U')]
    exact reduction_sup_gap_le_discrepancy P h h'
  · rw [relative_value_eq_sub_of_le ((S.A.red P).mono.map_inf_le U U')]
    linarith [Con_101.sym_101 (S.A.red P U) (S.A.red P U'), Con_101.sym_101 U U',
      exists_residue_error_multiple P (U ⊓ U'), exists_residue_error_multiple P (U ⊔ U'), exists_residue_error_multiple P U, exists_residue_error_multiple P U',
      reduction_sup_gap_le_discrepancy P h h']

private theorem IsTerm.eventually_sum_prime_discrepancy_le (h : S.IsTerm T) (h' : S.IsTerm T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.prime_local_discrepancy P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendsto_prime_pair_sum h').eventually_lt_const (lt_add_one _), R.hU S.bounded_basis_of_large_gap,
    RealScaleEstimates.eventually_one_le_scale R, RealScaleEstimates.eventually_one_le_scale_1 S,
    R.index_tendsto_at_top.eventually_ge_atTop (S.exists_padic_embedding T T' + 1)] with i hi hl blo_104 h1 hι s
  rw [div_lt_iff₀ (by positivity)] at hi
  have h_loc_1392 := hl.trans (Real.rpow_le_self_of_one_le blo_104 (by norm_num))
  have := mul_le_mul hι (mul_le_mul_of_nonneg_right h_loc_1392 (by linarith : (0 : ℝ) ≤ R.J i))
    (by positivity) (by linarith)
  simp only [mul_comm (S.A.prime_local_discrepancy _ _ _)]
  linarith [prime_discrepancy_le_tsum (h.word i) (h'.word i) s,
    pow_le_pow_right₀ blo_104 (show 3 ≤ 4 by norm_num)]

private theorem IsTerm.prime_local_discrepancy_tendsto_zero (h : S.IsTerm T) (h' : S.IsTerm T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.prime_local_discrepancy p.2 (T p.1) (T' p.1)) R.prime_scale_filter (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ => ENNReal.toReal_nonneg)
    (R.eventually_le_inv_scale_sq _ (.of_forall fun _ _ => ENNReal.toReal_nonneg) (h.eventually_sum_prime_discrepancy_le h'))
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop two_ne_zero).comp (R.index_tendsto_at_top.comp R.tendsto_fst_ultrafilter))

private theorem controlled_product_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    is_term_conditional_prod (a ⊔ a') (b ⊔ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  refine (symm_rel_triangle _ (b ⊔ a') _).trans (add_le_add (join_contraction a b a') ?_)
  rw [sup_comm b a', sup_comm b b']
  exact join_contraction a' b' b

private theorem lattice_inf_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  refine (symm_rel_triangle _ (b ⊓ a') _).trans (add_le_add (controlled_product_inf_le_1 a b a') ?_)
  rw [inf_comm b a', inf_comm b b']
  exact controlled_product_inf_le_1 a' b' b

theorem IdealTermConvergence.ana_100 (h : S.IdealTermConvergence T V) (h' : S.IdealTermConvergence T' V') : S.IdealTermConvergence (T ⊔ T') (V ⊔ V') := by
  exact ⟨h.tm.ana_100 h'.tm, squeeze_zero (fun _ => controlled_product_nonneg_1 _ _) (fun p => (symm_rel_triangle _ _ _).trans
    (add_le_add (reduction_inf_compatibility p.2 (h.tm.word _) (h'.tm.word _)).1 (controlled_product_bound _ _ _ _)))
    (by simpa using (h.tm.prime_local_discrepancy_tendsto_zero h'.tm).add (h.mab_100.add h'.mab_100))⟩

theorem IdealTermConvergence.log_quadratic_bound (h : S.IdealTermConvergence T V) (h' : S.IdealTermConvergence T' V') : S.IdealTermConvergence (T ⊓ T') (V ⊓ V') := by
  exact ⟨h.tm.log_quadratic_bound h'.tm, squeeze_zero (fun _ => controlled_product_nonneg_1 _ _) (fun p => (symm_rel_triangle _ _ _).trans
    (add_le_add (reduction_inf_compatibility p.2 (h.tm.word _) (h'.tm.word _)).2 (lattice_inf_bound _ _ _ _)))
    (by simpa using (h.tm.prime_local_discrepancy_tendsto_zero h'.tm).add (h.mab_100.add h'.mab_100))⟩

private theorem ideal_weight_tendsto (T : S.IteratedIdealBounds) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.prime_scale_filter (𝓝 (val (S.exists_multiple_of_eigenvalue_mem T))) := by
  exact ((S.exists_adic_ultraproduct_field.tendsto_val_of_error_tendsto_zero T).comp R.tendsto_fst_ultrafilter).congr fun p => (exists_residue_error_multiple p.2 (T p.1)).symm

private theorem IdealTermConvergence.tendsto_val_of_error_tendsto_zero (h : S.IdealTermConvergence T V) :
    Tendsto (fun p => val (V p)) R.prime_scale_filter (𝓝 (val (S.exists_multiple_of_eigenvalue_mem T))) := by
  exact (ideal_weight_tendsto T).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_sub_le_controlled_product _ _) h.mab_100)

theorem IdealTermConvergence.tendsto_rel_zero_of_map (h : S.IdealTermConvergence T V) (h' : S.IdealTermConvergence T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.prime_scale_filter (𝓝 (rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T'))) := by
  have := h.tendsto_val_of_error_tendsto_zero.sub (h.log_quadratic_bound h').tendsto_val_of_error_tendsto_zero
  rw [S.class_inf] at this
  exact this

private theorem eventually_lambda_pos : ∀ᶠ p in R.prime_scale_filter, (0 : ℝ) < S.lam p.1 := by
  exact R.tendsto_fst_ultrafilter.eventually ((RealScaleEstimates.eventually_one_le_scale_1 S).mono fun _ => zero_lt_one.trans_le)

private theorem tendsto_normalized_shift (c : ℝ) :
    Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) := by
  refine tendsto_const_nhds.congr' ((RealScaleEstimates.eventually_one_le_scale_1 S).mono fun i h => ?_)
  exact (mul_div_cancel_right₀ c (zero_lt_one.trans_le h).ne').symm

private theorem SquareCornerBounds.tendsto_scaled_combination {w' : S.local_approximation_bound} (e : S.SquareCornerBounds w w') {a b : ℕ × Nat.Primes → ℝ}
    {α β : ℝ} (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.prime_scale_filter (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.prime_scale_filter (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.prime_scale_filter (𝓝 0) := by
  have hq := (e.tendsto_div_nhds_zero.pow 2).div_const (((α - β) / 2) ^ 2)
  rw [zero_pow two_ne_zero, zero_div] at hq
  refine squeeze_zero' (.of_forall fun _ => rel_nonneg _ _) ?_ hq
  filter_upwards [(ha.sub hb).eventually (lt_mem_nhds (by linarith : (α - β) / 2 < α - β)),
    eventually_lambda_pos] with p hp hl
  rw [← sub_div, lt_div_iff₀ hl] at hp
  have hr : 0 < (S.lam p.1 : ℝ) * ((α - β) / 2) := mul_pos hl (by linarith)
  calc _ ≤ rel ((w p).step (a p)) ((w' p).step (a p - S.lam p.1 * ((α - β) / 2))) :=
        rel_antitone_right_1 _ ((w' p).anti (by linarith))
    _ ≤ _ := by
      rw [div_pow, div_div, ← mul_pow, le_div_iff₀ (pow_pos hr 2)]
      linarith [Mri_100.rel_map_le_of_subgroup_bound (w p) (w' p) (a p) hr]

private theorem eventually_reduction_error_lt {ε : ℝ} (h : rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') < ε)
    {e : ℕ × Nat.Primes → ℝ} (he : Tendsto e R.prime_scale_filter (𝓝 0)) :
    ∀ᶠ p in R.prime_scale_filter, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have hT := ((ideal_weight_tendsto T).sub (ideal_weight_tendsto (T ⊓ T'))).add he
  filter_upwards [hT.eventually (gt_mem_nhds (by simpa [rel] using h))] with p hp
  have : val (S.A.red p.2 ((T ⊓ T') p.1)) ≤ _ :=
    Con_101.strict.monotone ((S.A.red p.2).monotone.map_inf_le (T p.1) (T' p.1))
  unfold rel; linarith

section PrimeIntegration_1
variable (h : S.CompatibleValuationFamily x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.prime_scale_filter (𝓝 β))
include h hb

private theorem CompatibleValuationFamily.reduction_step_tendsto_zero (lt : β < γ) (hT : S.exists_multiple_of_eigenvalue_mem T ≤ (S.exists_map_of_aeval_eq_zero_iff x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.prime_scale_filter (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (tendsto_normalized_shift (S := S) ((β + γ) / 2)).comp R.tendsto_fst_ultrafilter
  have hle := hT.trans (SubmoduleLimitModel.filtration_step_le_component_sum (S := S) hy (tendsto_normalized_shift ((β + γ) / 2)) (by linarith))
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (rel_nonneg _ _),
    fun ε hε => ?_⟩
  refine (eventually_reduction_error_lt ((ree_100 hle).trans_lt hε)
    (SquareCornerBounds.tendsto_scaled_combination (a := fun p => (β + γ) / 2 * S.lam p.1) hn hc hb
      (by linarith))).mono
    fun p hp => (rel_triangle_1 _ _ _).trans_lt hp

private theorem CompatibleValuationFamily.step_reduction_tendsto_zero (lt : γ < β) (hT : (S.exists_map_of_aeval_eq_zero_iff x).step γ ≤ S.exists_multiple_of_eigenvalue_mem T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.prime_scale_filter (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (tendsto_normalized_shift (S := S) ((β + γ) / 2)).comp R.tendsto_fst_ultrafilter
  have hle := (SubmoduleLimitModel.step_le_initial_term (S := S) hy (tendsto_normalized_shift ((β + γ) / 2)) (by linarith)).trans hT
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (rel_nonneg _ _),
    fun ε hε => ?_⟩
  refine (eventually_reduction_error_lt ((ree_100 hle).trans_lt hε)
    (SquareCornerBounds.tendsto_scaled_combination (b := fun p => (β + γ) / 2 * S.lam p.1) (SquareCornerBounds.symm hn) hb hc
      (by linarith))).mono fun p hp => ?_
  exact (rel_triangle_1 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem CompatibleValuationFamily.step_val_le_limit (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.prime_scale_filter (𝓝 G)) :
    val ((S.exists_map_of_aeval_eq_zero_iff x).step γ) ≤ G := by
  have e := h.reduction_step_tendsto_zero hb lt (S.eigenvalue_multiple_right_inverse ((S.exists_map_of_aeval_eq_zero_iff x).step γ)).le
  have := le_of_tendsto_of_tendsto ((ideal_weight_tendsto (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x).step γ))).sub e)
    hG (.of_forall fun p => by simp only [rel, sub_sub_cancel]; exact val_mono inf_le_right)
  rwa [sub_zero, S.eigenvalue_multiple_right_inverse] at this

private theorem CompatibleValuationFamily.limit_le_step_val (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.prime_scale_filter (𝓝 G)) :
    G ≤ val ((S.exists_map_of_aeval_eq_zero_iff x).step γ) := by
  have e := h.step_reduction_tendsto_zero hb lt (S.eigenvalue_multiple_right_inverse ((S.exists_map_of_aeval_eq_zero_iff x).step γ)).ge
  have := le_of_tendsto_of_tendsto hG ((ideal_weight_tendsto (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x).step γ))).add e)
    (.of_forall fun p => by
      dsimp only [rel]; rw [add_sub_left_comm]
      exact le_add_of_nonneg_right (sub_nonneg.2 (val_mono inf_le_right)))
  rwa [add_zero, S.eigenvalue_multiple_right_inverse] at this

end PrimeIntegration_1

theorem CompatibleValuationFamily.valuation_family_asymptotic_bound (h : S.CompatibleValuationFamily x w) {β : ℝ}
    (hc : ContinuousAt (fun c => val ((S.exists_map_of_aeval_eq_zero_iff x).step c)) β) (hT : S.IsTerm T)
    (e : S.exists_multiple_of_eigenvalue_mem T = (S.exists_map_of_aeval_eq_zero_iff x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.prime_scale_filter (𝓝 β)) :
    S.IdealTermConvergence T fun p => (w p).step (b p) := by
  refine ⟨hT, tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le
    (controlled_product_nonneg_1 _ _), fun ε hε => ?_⟩⟩
  have wed_100 := hc.eventually_mem (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨γ, lt, hγ⟩ := wed_100.exists_gt
  obtain ⟨γ', lt_one_of_mul_lt_1, hγ'⟩ := wed_100.exists_lt
  simp only [Metric.mem_ball, Real.dist_eq] at hγ hγ'
  filter_upwards [eventually_reduction_error_lt (T' := S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x).step γ)) (ε := ε / 2) (by
      rw [e, S.eigenvalue_multiple_right_inverse, rel_eq_val_sup_sub, sup_eq_left.2 ((S.exists_map_of_aeval_eq_zero_iff x).anti lt.le)]
      linarith [(abs_lt.1 hγ).1]) (h.reduction_step_tendsto_zero hb lt (S.eigenvalue_multiple_right_inverse _).le),
    eventually_reduction_error_lt (T := S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x).step γ')) (T' := T) (ε := ε / 2) (by
      rw [e, S.eigenvalue_multiple_right_inverse, rel_eq_val_sup_sub, sup_eq_left.2 ((S.exists_map_of_aeval_eq_zero_iff x).anti lt_one_of_mul_lt_1.le)]
      linarith [(abs_lt.1 hγ').2]) (h.step_reduction_tendsto_zero hb lt_one_of_mul_lt_1 (S.eigenvalue_multiple_right_inverse _).ge)] with p p1 p2
  rw [derivation_correction_formula, ← add_halves ε]
  exact add_lt_add ((rel_triangle_1 _ _ _).trans_lt p1)
    ((rel_triangle_1 _ _ _).trans_lt ((add_comm _ _).trans_lt p2))

private theorem gaussian_step_scale {L : Type*} [CompleteValuedLattice L] {y : Mri_100 L} {d t : ℝ} (pos : 0 < t)
    (law : y.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = matrix_scale_bound (d / t) c := by
  have hg : ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal =
      (ProbabilityTheory.gaussianReal 0 1).map (d * ·) := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [sq_nonneg]
  rw [← Mri_100.measure_ici_eq_step, law, hg, map_measureReal_apply (measurable_const_mul d) measurableSet_Ici,
    matrix_scale_bound]
  congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div,
    le_div_iff₀ pos]

theorem CompatibleValuationFamily.continuous_step_valuation (h : S.CompatibleValuationFamily x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.prime_scale_filter,
      (w p).exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 (MetricCone.isi_100 (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.exists_map_of_aeval_eq_zero_iff x).step c) := by
  have hN : Continuous fun c => matrix_scale_bound (isi_100 x) c := continuous_iff_continuousAt.2 fun c =>
    (MatrixMeasure.continuous_at_matrix_scale (dist_ne_zero.2 hx) c).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hG (c : ℝ) : Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.prime_scale_filter
      (𝓝 (matrix_scale_bound (isi_100 x) c)) :=
    ((MatrixMeasure.continuous_at_matrix_scale (dist_ne_zero.2 hx) c).tendsto.comp
      (h.tendsto_scaled_values_of_submodule_limit.prodMk_nhds tendsto_const_nhds)).congr'
      (by filter_upwards [hw, eventually_lambda_pos] with p hp hl using (gaussian_step_scale hl hp c).symm)
  convert hN using 1
  funext γ
  exact le_antisymm
    (ge_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.step_val_le_limit ((tendsto_normalized_shift c).comp R.tendsto_fst_ultrafilter) hc (hG c)))
    (le_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.limit_le_step_val ((tendsto_normalized_shift c).comp R.tendsto_fst_ultrafilter) hc (hG c)))

end ResidueDerivationData
end Ari_102.number_field_zeta_condition

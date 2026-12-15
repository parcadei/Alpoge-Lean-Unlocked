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

private theorem exists_residue_error_multiple (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.eventually_exists_bounded_ratio_multiplier_1 P U

private theorem reduction_sup_gap_le_discrepancy (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.GeneratedSublattice U) (h' : S.A.GeneratedSublattice U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.prime_local_discrepancy P U U' := by
  have fin := DenseRationalPlaceSystem.prime_bound_sum_ne_top P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (DenseRationalPlaceSystem.generated_sublattice_combine h h'))
  have cast : ∀ (K : Type) [CommRing K],
      cast_int_matrix K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.relation_bound_map_int_matrix P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (DenseRationalPlaceSystem.is_big_o_finset_sum U U')
  have bound := ENNReal.toReal_mono fin index
  rw [Fin_101.relative_rank_eq_sub le, ← DenseRationalPlaceSystem.matrix_weight_eq_to_real, ← DenseRationalPlaceSystem.discrepancy_eq_block_weight] at bound
  simpa only [DenseRationalPlaceSystem.is_big_o_finset_sum, cast, S.A.scalar_extension_subspace_comparison, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1, Fin_101.val_eq_ratio_multiplier] using bound

theorem reduction_inf_compatibility (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.GeneratedSublattice U) (h' : S.A.GeneratedSublattice U') :
    is_term_conditional_prod (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.prime_local_discrepancy P U U' ∧
    is_term_conditional_prod (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.prime_local_discrepancy P U U' := by
  have bound := reduction_sup_gap_le_discrepancy P h h'
  rw [controlled_product_with_indicator_comm, relative_value_eq_sub_of_le ((S.A.red P).mono.le_map_sup U U'), relative_value_eq_sub_of_le ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := sym_101 U U'
  have below := sym_101 (S.A.red P U) (S.A.red P U')
  simp only [exists_residue_error_multiple] at bound below ⊢
  linarith

private theorem IsTerm.eventually_sum_prime_discrepancy_le (h : S.IsTerm T) (h' : S.IsTerm T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.prime_local_discrepancy P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendsto_prime_pair_sum h').eventually_le_const (lt_add_one _), RealScaleEstimates.eventually_one_le_scale_1 S, RealScaleEstimates.eventually_one_le_scale R,
    R.hU S.bounded_basis_of_large_gap, (R.blo_104.mono_left R.hU).eventually_ge_atTop (S.exists_padic_embedding T T' + 1)] with i hi one blo_104 range exi_138 s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le blo_104 (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.prime_local_discrepancy P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.prime_local_discrepancy P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.exists_padic_embedding T T' + 1) * (S.lam i * R.J i) := (prime_discrepancy_le_tsum (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ blo_104 (by norm_num)

private theorem IsTerm.prime_local_discrepancy_tendsto_zero (h : S.IsTerm T) (h' : S.IsTerm T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.prime_local_discrepancy p.2 (T p.1) (T' p.1)) R.prime_scale_filter (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.prime_local_discrepancy P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.blo_104.mono_left R.hU).comp R.tendsto_fst_ultrafilter)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.eventually_le_inv_scale_sq _ (.of_forall nonneg) (h.eventually_sum_prime_discrepancy_le h')) (tendsto_const_nhds.div_atTop top)

private theorem controlled_product_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    is_term_conditional_prod (a ⊔ a') (b ⊔ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  have right := join_contraction a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [symm_rel_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), join_contraction a b a']

private theorem lattice_inf_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  have right := controlled_product_inf_le_1 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [symm_rel_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), controlled_product_inf_le_1 a b a']

theorem IdealTermConvergence.ana_100 (h : S.IdealTermConvergence T V) (h' : S.IdealTermConvergence T' V') : S.IdealTermConvergence (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.ana_100 h'.tm, squeeze_zero (fun _ => controlled_product_nonneg_1 _ _) (fun p => ?_)
    (by simpa using (h.tm.prime_local_discrepancy_tendsto_zero h'.tm).add (h.mab_100.add h'.mab_100))⟩
  exact (symm_rel_triangle _ _ _).trans
    (add_le_add (reduction_inf_compatibility p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (controlled_product_bound _ _ _ _))

theorem IdealTermConvergence.log_quadratic_bound (h : S.IdealTermConvergence T V) (h' : S.IdealTermConvergence T' V') : S.IdealTermConvergence (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.log_quadratic_bound h'.tm, squeeze_zero (fun _ => controlled_product_nonneg_1 _ _) (fun p => ?_)
    (by simpa using (h.tm.prime_local_discrepancy_tendsto_zero h'.tm).add (h.mab_100.add h'.mab_100))⟩
  exact (symm_rel_triangle _ _ _).trans
    (add_le_add (reduction_inf_compatibility p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (lattice_inf_bound _ _ _ _))

private theorem ideal_weight_tendsto (T : S.IteratedIdealBounds) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.prime_scale_filter (𝓝 (val (S.exists_multiple_of_eigenvalue_mem T))) :=
  ((S.exists_adic_ultraproduct_field.tendsto_val_of_error_tendsto_zero T).comp R.tendsto_fst_ultrafilter).congr fun p => (exists_residue_error_multiple p.2 _).symm

private theorem IdealTermConvergence.tendsto_val_of_error_tendsto_zero (h : S.IdealTermConvergence T V) : Tendsto (fun p => val (V p)) R.prime_scale_filter (𝓝 (val (S.exists_multiple_of_eigenvalue_mem T))) :=
  (ideal_weight_tendsto T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_sub_le_controlled_product _ _) h.mab_100)

theorem IdealTermConvergence.tendsto_rel_zero_of_map (h : S.IdealTermConvergence T V) (h' : S.IdealTermConvergence T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.prime_scale_filter (𝓝 (rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T'))) := by
  simp only [rel_eq_val_sup_sub, ← submodule_transfer_sup]
  exact (h.ana_100 h').tendsto_val_of_error_tendsto_zero.sub h'.tendsto_val_of_error_tendsto_zero

private theorem eventually_lambda_pos : ∀ᶠ p in R.prime_scale_filter, (0 : ℝ) < S.lam p.1 :=
  R.tendsto_fst_ultrafilter.eventually ((RealScaleEstimates.tendsto_lambda_at_top_1 S).eventually_gt_atTop 0)

private theorem tendsto_normalized_shift (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((RealScaleEstimates.tendsto_lambda_at_top_1 S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)

private theorem SquareCornerBounds.tendsto_scaled_combination {w' : S.local_approximation_bound} (e : S.SquareCornerBounds w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.prime_scale_filter (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.prime_scale_filter (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.prime_scale_filter (𝓝 0) := by
  have field_tower_derivation_property_of_uniformity := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div field_tower_derivation_property_of_uniformity (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => rel_nonneg _ _) ?_ lim
  filter_upwards [field_tower_derivation_property_of_uniformity.eventually_const_lt (sub_pos.2 lt), eventually_lambda_pos (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have trace_chebyshev_inequality := Mri_100.rel_map_le_of_subgroup_bound (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at trace_chebyshev_inequality
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']

section PrimeIntegration_1
variable (h : S.CompatibleValuationFamily x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.prime_scale_filter (𝓝 β))
include h hb

private theorem CompatibleValuationFamily.reduction_step_tendsto_zero (lt : β < γ) (hT : S.exists_multiple_of_eigenvalue_mem T ≤ (S.exists_map_of_aeval_eq_zero_iff x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.prime_scale_filter (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.exists_adic_ultraproduct_field.class_le_iff_rel_tendsto_zero.1 (hT.trans (SubmoduleLimitModel.filtration_step_le_component_sum hy (tendsto_normalized_shift c) high))).comp R.tendsto_fst_ultrafilter
  have second := SquareCornerBounds.tendsto_scaled_combination e ((tendsto_normalized_shift c).comp R.tendsto_fst_ultrafilter) hb low
  refine squeeze_zero (fun _ => rel_nonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (rel_triangle_1 _ _ _).trans (add_le_add (rel_map_le (S.A.red p.2).mono (exists_residue_error_multiple p.2) _ _) le_rfl)

private theorem CompatibleValuationFamily.step_reduction_tendsto_zero (lt : γ < β) (hT : (S.exists_map_of_aeval_eq_zero_iff x).step γ ≤ S.exists_multiple_of_eigenvalue_mem T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.prime_scale_filter (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := SquareCornerBounds.tendsto_scaled_combination (SquareCornerBounds.symm e) hb ((tendsto_normalized_shift γ).comp R.tendsto_fst_ultrafilter) lt
  have second := (S.exists_adic_ultraproduct_field.class_le_iff_rel_tendsto_zero.1 ((SubmoduleLimitModel.step_le_initial_term hy (tendsto_normalized_shift γ) le_rfl).trans hT)).comp R.tendsto_fst_ultrafilter
  refine squeeze_zero (fun _ => rel_nonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (rel_triangle_1 _ _ _).trans (add_le_add le_rfl (rel_map_le (S.A.red p.2).mono (exists_residue_error_multiple p.2) _ _))

private theorem CompatibleValuationFamily.step_val_le_limit (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.prime_scale_filter (𝓝 G)) : val ((S.exists_map_of_aeval_eq_zero_iff x).step γ) ≤ G := by
  have lim := hG.add (h.reduction_step_tendsto_zero hb lt (S.eigenvalue_multiple_right_inverse _).le)
  rw [add_zero] at lim
  rw [← S.eigenvalue_multiple_right_inverse ((S.exists_map_of_aeval_eq_zero_iff x).step γ)]
  refine le_of_tendsto_of_tendsto' (ideal_weight_tendsto _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((valuation_sub_eq_relative_difference _ _).trans_le (sub_le_self _ (rel_nonneg _ _)))

private theorem CompatibleValuationFamily.limit_le_step_val (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.prime_scale_filter (𝓝 G)) : G ≤ val ((S.exists_map_of_aeval_eq_zero_iff x).step γ) := by
  have lim := (ideal_weight_tendsto (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x).step γ))).add (h.step_reduction_tendsto_zero hb lt (S.eigenvalue_multiple_right_inverse _).ge)
  rw [add_zero, S.eigenvalue_multiple_right_inverse] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((valuation_sub_eq_relative_difference _ _).trans_le (sub_le_self _ (rel_nonneg _ _)))

end PrimeIntegration_1

private theorem eventually_reduction_error_lt {ε : ℝ} (h : rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.prime_scale_filter (𝓝 0)) :
    ∀ᶠ p in R.prime_scale_filter, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.exists_adic_ultraproduct_field.tendsto_rel_zero_of_map T T').comp R.tendsto_fst_ultrafilter).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (rel_map_le (S.A.red p.2).mono (exists_residue_error_multiple p.2) _ _) le_rfl).trans_lt hp

theorem CompatibleValuationFamily.valuation_family_asymptotic_bound (h : S.CompatibleValuationFamily x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.exists_map_of_aeval_eq_zero_iff x).step c)) β) (hT : S.IsTerm T)
    (e : S.exists_multiple_of_eigenvalue_mem T = (S.exists_map_of_aeval_eq_zero_iff x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.prime_scale_filter (𝓝 β)) :
    S.IdealTermConvergence T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.exists_map_of_aeval_eq_zero_iff x).step c) ((S.exists_map_of_aeval_eq_zero_iff x).step a) =
      val ((S.exists_map_of_aeval_eq_zero_iff x).step c) - val ((S.exists_map_of_aeval_eq_zero_iff x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.exists_map_of_aeval_eq_zero_iff x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [derivation_correction_formula]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (rel_nonneg _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (rel_nonneg _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, mab_100, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x).step γ))) < ε := by
      rw [e, S.eigenvalue_multiple_right_inverse, drop (le_of_lt lt)]
      linarith
    filter_upwards [eventually_reduction_error_lt small (h.reduction_step_tendsto_zero hb lt (S.eigenvalue_multiple_right_inverse _).le)] with p hp
    exact (rel_triangle_1 _ _ _).trans_lt hp
  ·
    obtain ⟨γ, mab_100, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.exists_multiple_of_eigenvalue_mem (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x).step γ))) (S.exists_multiple_of_eigenvalue_mem T) < ε := by
      rw [e, S.eigenvalue_multiple_right_inverse, drop (le_of_lt lt)]
      linarith
    filter_upwards [eventually_reduction_error_lt small (h.step_reduction_tendsto_zero hb lt (S.eigenvalue_multiple_right_inverse _).ge)] with p hp
    exact (rel_triangle_1 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem gaussian_step_scale {L : Type*} [CompleteValuedLattice L] {y : Mri_100 L} {d t : ℝ} (pos : 0 < t)
    (law : y.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = matrix_scale_bound (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← Mri_100.measure_ici_eq_step, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, matrix_scale_bound]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

theorem CompatibleValuationFamily.continuous_step_valuation (h : S.CompatibleValuationFamily x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.prime_scale_filter, (w p).exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 (MetricCone.isi_100 (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.exists_map_of_aeval_eq_zero_iff x).step c) := by
  have ne : isi_100 x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (matrix_scale_bound (isi_100 x)) := continuous_iff_continuousAt.2 fun c =>
    (MatrixMeasure.continuous_at_matrix_scale ne c).comp (f := fun c => (isi_100 x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.prime_scale_filter (𝓝 c) :=
    fun c => (tendsto_normalized_shift c).comp R.tendsto_fst_ultrafilter
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.prime_scale_filter (𝓝 (matrix_scale_bound (isi_100 x) c)) := fun c => by
    refine ((MatrixMeasure.continuous_at_matrix_scale ne c).tendsto.comp (h.tendsto_scaled_values_of_submodule_limit.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, eventually_lambda_pos (S := S)] with p law pos
    exact (gaussian_step_scale pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.limit_le_step_val (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.step_val_le_limit (level c) hc (lim c)

end ResidueDerivationData
end Ari_102.number_field_zeta_condition

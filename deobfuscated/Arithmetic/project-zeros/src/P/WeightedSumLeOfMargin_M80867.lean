module

public import P.RationalMatrixAlgebraConditions_M09698
import P.DomainWeightFiberBound_M34272
import P.UniformDomainMapEstimate_M21736
import P.ValuationMatrixSqLeLogCard_M35476
import P.LocalizedIndicatorWeightSubEq_M07097
import P.MatrixFamilyPairingComm_M10674
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.BoundedParameterSetOfLoc_M68071
import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ModularPushforward

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem scale_bound_smul {w : com_125.FlatUltrafilterModel} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : filtration_level_condition u (R / t)) : (t • u).prime_weight_bound_of_uniform_estimate (R : ℝ≥0) = t • u := by
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply Mri_100.ext
  funext a
  rw [Mri_100.truncated_filtration_step, Mri_100.smul_step_bounds (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ exc_101, neg_mul, div_mul_cancel₀ _ exc_101.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) exc_101

private theorem scaled_filtration_bound {w : com_125.FlatUltrafilterModel} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : filtration_level_condition u (R / t)) (hud : dist u x ≤ o) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [Ari_102.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have projection_relations_vanish : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [scale_bound_smul ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem domain_weight_vector_injective {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) :
    Function.Injective (domain_weight_vector 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

private theorem abs_domain_weight_vector_le {κ m N : ℕ} [NeZero N] {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {b : ℝ}
    (noe_100 : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ b) (x : EquivariantDomainMap (normalized_weight_forms E) N) (α : NormalizedWeightCoordinates κ m) :
    |((domain_weight_vector (normalized_weight_forms E) N x α : ℤ) : ℝ)| ≤ N * (b + 1) := by
  have hz : |((x.1.1 α : ℤ) : ℝ)| ≤ b := by
    have hx := x.1.2
    simp only [normalized_weight_forms, Finset.mem_map] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    rw [← hxa]
    exact noe_100 a ha α.1 α.2
  have height_cons_one_le_sum : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := Nat.cast_nonneg _
  have wed_100 : ((x.2 α).val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt (x.2 α)).le
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold domain_weight_vector
  push_cast
  calc |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ) + ((x.2 α).val : ℝ)|
      ≤ |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
    _ = N * |((x.1.1 α : ℤ) : ℝ)| + (x.2 α).val := by rw [abs_mul, abs_of_nonneg lie_103, abs_of_nonneg height_cons_one_le_sum]
    _ ≤ N * b + N := add_le_add (mul_le_mul_of_nonneg_left hz lie_103) wed_100
    _ = N * (b + 1) := by ring

private theorem weighted_sum_le_of_margin {Θ m c ϖ R : ℝ} (hΘ : 100 ≤ Θ) (hm0 : 0 ≤ m) (h_loc_10017 : m ≤ Θ) (hc : c ≤ 4)
    (hϖ : 0 < ϖ) (hR : ϖ * Θ ^ 10 ≤ R) :
    c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log ((2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)))))) ≤ R / ϖ := by
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have module_condition_of_valuation_and_aut : (2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)) = 64 * Θ ^ 4 := by field_simp; ring
  rw [module_condition_of_valuation_and_aut]
  have h_le_83 : (1 : ℝ) ≤ 64 * Θ ^ 4 := by
    have : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have exh_100 : 1 + Real.log (64 * Θ ^ 4) ≤ 64 * Θ ^ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 * Θ ^ 4 by positivity)
    linarith
  have h_ne_zero_861 : 0 ≤ 1 + Real.log (64 * Θ ^ 4) := by
    have := Real.log_nonneg h_le_83
    linarith
  have shifted_commutator_sandwich_eq_zero : 20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)) ≤ 20 * (2 * Θ ^ 2) * (64 * Θ ^ 4) :=
    mul_le_mul_of_nonneg_left exh_100 (by positivity)
  have mul_106 : m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4))) ≤ Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4)) :=
    mul_le_mul h_loc_10017 shifted_commutator_sandwich_eq_zero (by positivity) (by positivity)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)))) ≤
      4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) :=
    mul_le_mul hc mul_106 (by positivity) (by norm_num)
  have scaled_product_le_scaled_sq : 4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) = 10240 * Θ ^ 7 := by ring
  have h3 : (10240 : ℝ) ≤ Θ ^ 3 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 100 by norm_num) hΘ 3
    norm_num at h
    linarith
  have connected_invariant_open_comparison : 10240 * Θ ^ 7 ≤ Θ ^ 10 := by
    have h7 : (0 : ℝ) ≤ Θ ^ 7 := by positivity
    calc 10240 * Θ ^ 7 ≤ Θ ^ 3 * Θ ^ 7 := mul_le_mul_of_nonneg_right h3 h7
      _ = Θ ^ 10 := by ring
  have card_orthogonal_set_le : Θ ^ 10 ≤ R / ϖ := by
    rw [le_div_iff₀ hϖ, mul_comm]
    exact hR
  linarith

private theorem sum_sq_window_le {Θ m ϖ n d : ℝ} (hΘ : 100 ≤ Θ) (hm : 1 ≤ m) (hϖ : 40 * Θ ^ 2 ≤ ϖ)
    (hn : n ≤ 2 * Θ ^ 2) (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ ϖ * m / (4 * Θ ^ 2) + 1) : n * d ≤ ϖ * m := by
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have s1 : n * d ≤ 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) := mul_le_mul hn hd has_matrix_derivative_at_ratio (by positivity)
  have s2 : 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) = ϖ * m / 2 + 2 * Θ ^ 2 := by field_simp; ring
  have mul_vec_eq_zero_of_det_ne_zero : 2 * Θ ^ 2 ≤ ϖ * m / 2 := by
    have : ϖ ≤ ϖ * m := le_mul_of_one_le_right (by nlinarith [sq_nonneg Θ]) hm
    nlinarith [sq_nonneg Θ]
  linarith

set_option maxHeartbeats 800000 in
theorem modulus_approximation_finset : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : characteristic_locus → EquivariantDomainMap (normalized_weight_forms E) N, siegel_uniformization_1 X → ∀ B : FilteredNilpotentGenerators, B.Is X → ∀ i : Fin 3,
      (ϖ : ℝ) * matrix_family_bilinear_form ((Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector (normalized_weight_forms E) N))).Y X)
          (FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction B) - ϖ * (m + prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 3) ≤
        matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i)
          (domain_weight_vector (normalized_weight_forms E) N))).Y X)) (FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction B) := by
  refine ⟨10, 3, ?_⟩
  intro w sc g h_le_4956 ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS E hE R hR₁ _ X hX B hB i
  set v : marked_geometric_fiber := marked_fiber_triple i with wed_100
  set Y : w.A.M.F := (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector (normalized_weight_forms E) N))).Y X with h_loc_21456
  set power_bounds_of_rank_le : w.A.M.F := FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction B with hnB
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.one_le_m
  have h_loc_10017 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
  have h_loc_6687 : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
  have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_le_5243 : Real.log N ≤ Θ := hS.log_le_theta
  set valuation_range : ℝ := N * (Real.exp (Θ ^ 2) + 1) with h_arg_8852
  have h_loc_6085 : (1 : ℝ) ≤ Real.exp (Θ ^ 2) := Real.one_le_exp (by positivity)
  have h1 : 1 ≤ valuation_range := by rw [h_arg_8852]; nlinarith
  have h_loc_7091 : ∀ x α, |(domain_weight_vector (normalized_weight_forms E) N x α : ℝ)| ≤ valuation_range := fun x α => abs_domain_weight_vector_le hE x α
  have hinj : Function.Injective (domain_weight_vector (normalized_weight_forms E) N) := domain_weight_vector_injective _
  have h_loc_12444 : Real.log (3 * valuation_range) ≤ Θ ^ 2 + Θ + 3 := by
    have hpos : (0 : ℝ) < Real.exp (Θ ^ 2) + 1 := by positivity
    rw [h_arg_8852, ← mul_assoc, Real.log_mul (by positivity) hpos.ne',
      Real.log_mul (by norm_num) (by linarith)]
    have spe_100 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have eval_product_coeff_relation : Real.exp (Θ ^ 2) + 1 ≤ Real.exp (Θ ^ 2 + 1) := by
      rw [Real.exp_add]
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have finite_prime_condition_of_max_valuation_diff : Real.log (Real.exp (Θ ^ 2) + 1) ≤ Θ ^ 2 + 1 := by
      calc Real.log (Real.exp (Θ ^ 2) + 1) ≤ Real.log (Real.exp (Θ ^ 2 + 1)) := Real.log_le_log hpos eval_product_coeff_relation
        _ = Θ ^ 2 + 1 := Real.log_exp _
    linarith
  set σ : ℝ := 2 * Θ ^ 2 with h_arg_14565
  have hσ : 1 ≤ σ := by nlinarith
  have h_lt_1193 : (κ : ℝ) * (m + 1) * Real.log (3 * valuation_range) ≤ σ ^ 2 := by
    have hlo_200 : 0 ≤ Real.log (3 * valuation_range) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_loc_6687 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * valuation_range) ≤ Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) :=
      mul_le_mul e1 h_loc_12444 hlo_200 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + Θ + 3 ≤ 2 * Θ ^ 2 := by nlinarith
    have spe_100 : Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have finite_prime_condition_of_max_valuation_diff : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [h_arg_14565]; ring
    linarith
  have h_cont_93 : H X ≤ σ ^ 2 := (ExtendedRiemannHypothesis_1.Filter.FiniteSetMeasure_2.uniform_domain_map_estimate hinj h1 h_loc_7091 X hX).trans h_lt_1193
  have h_loc_6445 : isi_100 power_bounds_of_rank_le = isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := by
    have hB' : Setoid.ker X = B.exists_complex_lattice_realization := hB
    rw [hnB, ExtendedRiemannHypothesis_1.BlockNormalForm.LocalIntegration_1.top_integral_eq]
    simp only [FilteredNilpotentGenerators.top, witt_lift_matrix_condition, hB']
  have form_nonneg_of_mem : 0 ≤ isi_100 power_bounds_of_rank_le := matrix_norm_nonneg _
  have hn : isi_100 power_bounds_of_rank_le ≤ σ := by
    have hsq : isi_100 power_bounds_of_rank_le ^ 2 ≤ σ ^ 2 := by rw [h_loc_6445, local_value_sq_eq hX.1]; exact h_cont_93
    nlinarith
  have combined_bound_eq : Θ ^ 3 ≤ sc.T := hS.theta_pow_le_scale
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by linarith)) combined_bound_eq
  have h_mem_2083 : sc.T ^ 3 ≤ g.β := h_le_4956.log_terms_le_fractional_powers.2.2.2.1
  have h_loc_10516 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ pol_110 (by norm_num)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.inv_sq_pos.le; positivity)
  have h_loc_6679 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hS.radius_eq_scaled_exp]
    have := g.beta_condition
    nlinarith
  have h_loc_3391 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    calc 100 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right hΘ this
      _ = Θ ^ 3 := by ring
  have h_le_6959 : 20 * σ ≤ (ϖ : ℝ) := by rw [h_arg_14565]; linarith
  have h_lt_46 : (0 : ℝ) < ϖ := by nlinarith
  have h_ne_zero_1094 : 0 < ϖ := by exact_mod_cast h_lt_46
  set δ : ℝ := 1 / (32 * Θ ^ 2) with h_arg_13908
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_arg_13908, div_le_one (by positivity)]; nlinarith
  have h_loc_8932 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [bounded_weighted_family_estimate]
  have h_loc_24998 : (0 : ℝ) ≤ ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) := (bounded_weighted_family_estimate v).2
  have combine_arithmetic_bounds := ExtendedRiemannHypothesis_1.rooted_direction_relation.domain_weight_fiber_bound (w := w) hinj h1 h_loc_7091 v (bounded_weighted_family_estimate v) hσ h_lt_1193 hδ hδ₁ X hX
  obtain ⟨u, hu, hud⟩ := combine_arithmetic_bounds
  have hrange : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ :=
    weighted_sum_le_of_margin hΘ (by positivity) h_loc_10017 h_loc_8932 h_lt_46 (by exact_mod_cast hR₁)
  have hu' : filtration_level_condition u ((R : ℝ) / ϖ) := filtration_level_condition.mono hu hrange
  have hdist := scaled_filtration_bound h_ne_zero_1094 hu' hud
  have h_loc_7454 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * δ) ≤ m / (8 * Θ ^ 2) := by
    have : (m : ℝ) * δ = m / (32 * Θ ^ 2) := by rw [h_arg_13908]; ring
    rw [this]
    have e : (m : ℝ) / (8 * Θ ^ 2) = 4 * (m / (32 * Θ ^ 2)) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h_loc_8932 (by positivity)
  have hD : dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • Y)) (ϖ • Y) ≤ ϖ * m / (4 * Θ ^ 2) + 1 := by
    have : 2 * ((ϖ : ℝ) * (((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * δ))) ≤ 2 * (ϖ * (m / (8 * Θ ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_7454 h_lt_46.le) (by norm_num)
    have e : 2 * ((ϖ : ℝ) * (m / (8 * Θ ^ 2))) = ϖ * m / (4 * Θ ^ 2) := by field_simp; ring
    linarith
  have hD0 : 0 ≤ dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • Y)) (ϖ • Y) := dist_nonneg
  have h_loc_3226 : isi_100 power_bounds_of_rank_le * dist (ϖ • Y) (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • Y)) ≤ ϖ * m := by
    rw [dist_comm]
    exact sum_sq_window_le hΘ hm1 (by rw [h_arg_14565] at h_le_6959; linarith) hn hD0 hD
  have key := pairing_sub_le_dist_mul_norm power_bounds_of_rank_le (ϖ • Y) (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • Y))
  rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm power_bounds_of_rank_le Y, matrix_family_pairing_comm power_bounds_of_rank_le] at key
  have hlo_101 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  nlinarith

end ExtendedRiemannHypothesis_1.Filter.ModularPushforward

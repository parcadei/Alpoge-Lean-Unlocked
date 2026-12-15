module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ProjectiveResidueClass_M50558
import P.BoxBoundOfPairwiseSeparation_M07136
import P.HeightScalarAction_M67432
import P.ExistsWeightApproximation_M67128
import P.LocalizedIndicatorWeightSubEq_M07097
import P.FinitePointModificationCongr_M12300
import P.DistNormalizeLeOfZero_M88122
import P.IndependentSumMatrixEstimate_M99878
import P.MatrixFamilyPairingComm_M10674
import P.ExistsRelationWithNonzeroConstant_M07851
import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PrimeMeasureBound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

namespace PrimeEvent

theorem six_div_scale_le_error (sc : RationalUltrascale) {t : ℝ} (ht : sc.T ≤ t) : 6 / t ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ ((1 : ℝ) / 9) with h_arg_579
  have hs0 : 0 < s := Real.rpow_pos_of_pos adj_101 _
  have h_loc_24692 : s ^ (9 : ℕ) = sc.T := by
    rw [h_arg_579, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 = s⁻¹ := by
    rw [prime_power_residue_family_condition.neg_mul_error_bound, Real.rpow_neg adj_101.le, h_arg_579]
    norm_num
  have h_le_3993 : (3 / 2 : ℝ) ≤ s := by
    by_contra h
    push_neg at h
    have h_loc_102 : s ^ (9 : ℕ) < (3 / 2 : ℝ) ^ (9 : ℕ) := pow_lt_pow_left₀ h hs0.le (by norm_num)
    rw [h_loc_24692] at h_loc_102
    norm_num at h_loc_102
    linarith
  have h_le_6555 : (6 : ℝ) ≤ s ^ (8 : ℕ) := by
    have h_loc_9582 : (3 / 2 : ℝ) ^ (8 : ℕ) ≤ s ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) h_le_3993 8
    norm_num at h_loc_9582
    linarith
  have exc_101 : 0 < t := by linarith
  rw [hlo_101, div_le_iff₀ exc_101]
  have h1 : s ^ (8 : ℕ) = s⁻¹ * s ^ (9 : ℕ) := by
    field_simp
  have h2 : s⁻¹ * s ^ (9 : ℕ) ≤ s⁻¹ * t := mul_le_mul_of_nonneg_left (by rw [h_loc_24692]; exact ht) (inv_nonneg.2 hs0.le)
  linarith

theorem scale_bound_smul {A : DenseRationalPlaceSystem} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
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

theorem int_cast_injective_of_small {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {a b : ℤ} (ha0 : 0 ≤ a) (polynomial_differentiation : a ≤ 2)
    (analytic_polynomial_condition_of_special_linear : 0 ≤ b) (hb2 : b ≤ 2) (h : ((a : ℤ) : prime_field_alg_closure P) = ((b : ℤ) : prime_field_alg_closure P)) : a = b := by
  have e : ∀ c : ℤ, ((c : ℤ) : prime_field_alg_closure P) = algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P) (c : ZMod (P : ℕ)) :=
    fun c => (map_intCast _ c).symm
  rw [e a, e b] at h
  have h' := (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)).injective h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (P : ℕ)).1 h'
  have hz : b - a = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hd ?_
    have : |b - a| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h_loc_9734 : (7 : ℤ) ≤ (P : ℕ) := by exact_mod_cast h7
    linarith
  linarith

end PrimeEvent

open PrimeEvent

open Classical in
theorem exists_triple_scale_exponent : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (t : ℝ≥0) (R : ℕ), sc.T ≤ t → (t : ℝ) ≤ g.β * sc.T → (t : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ {Γ : Type} [Fintype Γ] (z : Fin 3 → Inv_100 w Γ) {o : ℝ}, 0 ≤ o → o ≤ 1 → (∀ i, FiniteIndexData.wit_102 (z i) (R / t) o) →
    ∀ {D : ℝ}, (∀ i, FiniteIndexData.cartier_image_condition (z i) (R / t) D o) → D ≤ sc.G ^ 20 →
    ∀ X : characteristic_locus → Γ, siegel_uniformization_1 X → sc.ω.hol_101 (1 / 16) fun P => 7 ≤ (P : ℕ) →
      ∀ (y : Fin 3 → (w.core P).W'.M.F) (z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F),
        (∀ i, (y i).mul_volume_ball_le_lintegral_of_circle_average = 0) →
        z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 0 → z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 1 →
        z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 2 →
        dist (w.A.map_105 P ((FiniteIndexData.has_100 zero_one_two_injective (1, 0) t R z).Y X))
          ((w.core P).exi_102 ((3 * t)⁻¹ • real_place_factor (P : ℕ) {((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))),
            ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ))))} z' OnePoint.infty)) ≤
          ∑ i, dist (w.A.map_105 P ((z i).Y X)) ((w.core P).exi_102 (y i)) + 2 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
  classical
  refine ⟨460, ?_⟩
  intro w sc g hE t R h_loc_10696 h_loc_24212 h_le_6537 h_loc_22470 Γ _ z o h_le_1001 h_le_1058 h_mem_1236 D h_loc_5154 h_le_4780 X hX
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have hne_106 : (0 : ℝ) < sc.G := by linarith
  have exc_101 : (0 : ℝ) < t := by linarith
  have h_lt_269 : (0 : ℝ≥0) < t := by exact_mod_cast exc_101
  have h_loc_12791 : (t : ℝ) ≤ sc.G ^ 2 := by
    have h1 : (t : ℝ) * sc.G ^ 2 ≤ sc.G ^ 2 * sc.G ^ 2 := by
      have := h_le_6537.trans h_loc_22470
      nlinarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hz : ∀ i, w.WeightedFiberEstimate ((z i).Y X) (R / t) D o := fun i => h_loc_5154 i X hX
  choose u hu hud using hz
  have hr : ∀ i, ∃ y' : w.A.M.F, w.A.type_a_weight_parity_condition y' ∧ scale_radius_condition_1 y' 1 (t * (R / t) + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u i) ≤ 2 * 1 := by
    intro i
    obtain ⟨y', h1, h2, h3, h4, -, -, -⟩ :=
      PrimeMeasure_9.exists_parity_approximation_1 w.exists_bihomogeneous_coordinates ((hu i).smul w.exists_bihomogeneous_coordinates t) one_pos
    exact ⟨y', h1, h2, h3, h4⟩
  choose dou_100 hfin h_loc_2841 hD hdu using hr
  have h_loc_16851 : (t : ℝ) * (R / t) = R := by field_simp
  have outside_exceptional_primes : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (dou_100 i) (R + 2) := by
    intro i
    obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := h_loc_2841 i
    rw [h_loc_16851] at dot_product_singleton_words ad_cube_apply_eq_ad_apply
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · convert dot_product_singleton_words using 2
      push_cast
      ring
    · apply ad_cube_apply_eq_ad_apply
      push_cast
      linarith
  have h_lt_573 : ∀ i, dist (dou_100 i) (t • (z i).Y X) ≤ t * o + 2 := by
    intro i
    calc dist (dou_100 i) (t • (z i).Y X) ≤ dist (dou_100 i) (t • u i) + dist (t • u i) (t • (z i).Y X) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [Ari_102.MetricCone.dist_smul_smul]
          exact add_le_add (hdu i) (mul_le_mul_of_nonneg_left (hud i) t.2)
      _ = t * o + 2 := by ring
  have h_le_2 : ∀ i, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z i).Y X)) (dou_100 i) ≤ t * o + 3 := by
    intro i
    set x := t • (z i).Y X with hx
    have e1 : dist (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R x) ≤ 1 := by
      have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have nonvanishing_on_closed_ball_of_frequently : (t • u i).prime_weight_bound_of_uniform_estimate (R : ℝ≥0) = t • u i := scale_bound_smul h_lt_269 (hu i).range
    have e2 : dist (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u i) ≤ t * o := by
      calc dist (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u i) = dist (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ((t • u i).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) := by
            rw [nonvanishing_on_closed_ball_of_frequently]
        _ ≤ dist x (t • u i) := by simpa using (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul x (t • u i)
        _ = t * dist ((z i).Y X) (u i) := by rw [hx, Ari_102.MetricCone.dist_smul_smul]
        _ ≤ t * o := by rw [dist_comm]; exact mul_le_mul_of_nonneg_left (hud i) t.2
    have h_loc_19995 : dist (weighted_atlas_transform.filtration_eq_self_of_bounded R x) (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ≤ 1 := by rw [dist_comm]; exact e1
    have spe_100 : dist (t • u i) (dou_100 i) ≤ 2 * 1 := by rw [dist_comm]; exact hdu i
    have finite_prime_condition_of_max_valuation_diff := dist_triangle4 (weighted_atlas_transform.filtration_eq_self_of_bounded R x) (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u i) (dou_100 i)
    linarith
  have hcop : IsCoprime (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 := isCoprime_one_left
  have h_loc_8203 : ∀ v, FiniteIndexData.projective_point_matrix ((![0, 1, 2] : Fin 3 → ℤ) v) 0 0 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 +
      FiniteIndexData.projective_point_matrix ((![0, 1, 2] : Fin 3 → ℤ) v) 0 1 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 ≠ 0 := by
    intro v
    simp [FiniteIndexData.projective_point_matrix]
  set E := unimodular_family_construction (fun v => FiniteIndexData.projective_point_matrix ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => FiniteIndexData.projective_point_det_ne_zero _)
    (FiniteIndexData.pairwise_projective_cross_products_ne_1 zero_one_two_injective) dou_100 (R + 2) outside_exceptional_primes with h_loc_18443
  have h_ne_29 : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ))) :=
    coprime_pair_unimodular_family (fun v => FiniteIndexData.projective_point_det_ne_zero _) (FiniteIndexData.pairwise_projective_cross_products_ne_1 zero_one_two_injective) hcop h_loc_8203 dou_100 (R + 2) outside_exceptional_primes
  have tan_101 : eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ)) ≠ 0 := h_ne_29.1
  have hF : E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ))) = E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ))) := weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E h_ne_29
  set inverse_matrix_relations := FiniteIndexData.wei_102 zero_one_two_injective t R z X with h_loc_1940
  have exists_normalized_moment_derivative := weighted_atlas_transform.dist_eval_le_sum_dist inverse_matrix_relations E rfl (eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ))) tan_101
  have has_deriv_at_linear_mul_difference : ∑ v, dist (inverse_matrix_relations.z v) (E.z v) ≤ 3 * (t * o + 3) := by
    calc ∑ v, dist (inverse_matrix_relations.z v) (E.z v) ≤ ∑ _v : Fin 3, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => h_le_2 v
      _ = 3 * (t * o + 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  set S : ℝ := sc.G ^ 23 with hS
  have h_le_50 : (100 : ℝ) ≤ sc.G := by linarith
  have h_le_6322 : sc.G ≤ S := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_le_3888 : sc.G ^ 5 ≤ S := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_le_1725 : 3 * sc.G ^ 22 ≤ S := by
    have : sc.G ^ 23 = sc.G * sc.G ^ 22 := by ring
    rw [hS, this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_loc_2220 : (100 : ℝ) ≤ S := h_le_50.trans h_le_6322
  have h_le_3439 : 1 / S ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hH : ∀ v, valued_linear_size (FiniteIndexData.projective_point_matrix ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold valued_linear_size
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨i, j⟩
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [FiniteIndexData.projective_point_matrix]
  have exh_100 : Real.log ((2 : ℕ) : ℝ) ≤ S := by
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    linarith
  have hρ : ((3 : ℕ) : ℝ) * ((R + 2 : ℕ) : ℝ) ≤ S := by
    push_cast
    have integral_extension_eq : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ continuous_matrix_eq
    have h_loc_102 : 9 * sc.G ^ 4 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hB : ∑ v, w.d.D (dou_100 v) ≤ S := by
    have bounded_field_representation_one : ∀ v, w.d.D (dou_100 v) ≤ sc.G ^ 22 := by
      intro v
      refine (hD v).trans ?_
      rcases le_total D 0 with hD0 | hD0
      · have : (t : ℝ) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2 hD0
        have : (0 : ℝ) ≤ sc.G ^ 22 := by positivity
        linarith
      · have : sc.G ^ 22 = sc.G ^ 2 * sc.G ^ 20 := by ring
        rw [this]
        exact mul_le_mul h_loc_12791 h_le_4780 hD0 (by positivity)
    calc ∑ v, w.d.D (dou_100 v) ≤ ∑ _v : Fin 3, sc.G ^ 22 := Finset.sum_le_sum fun v _ => bounded_field_representation_one v
      _ = 3 * sc.G ^ 22 := by simp
      _ ≤ S := h_le_1725
  have hΛ : S ^ 20 ≤ sc.ω.Λ := by
    have : S ^ 20 = sc.G ^ 460 := by rw [hS, ← pow_mul]
    rw [this]
    exact hE.bound_trans_eq
  have h_loc_22551 := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration.box_bound_of_pairwise_separation w.exists_bihomogeneous_coordinates sc.ω h_loc_2220 h_le_3439
    (fun v => FiniteIndexData.projective_point_matrix ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => FiniteIndexData.projective_point_det_ne_zero _) (FiniteIndexData.pairwise_projective_cross_products_ne_1 zero_one_two_injective) hH hcop
    (by norm_num) exh_100 dou_100 outside_exceptional_primes hfin hρ hB hΛ
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω h_loc_22551 le_rfl ?_
  intro P _ hQ h7 y z' hy0 h_loc_8439 coordinate_height_bound_one hz2
  set nd : Fin 3 → OnePoint (prime_field_alg_closure P) := fun v => ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))
    with hnd
  have h_inj_170 : Function.Injective nd := by
    intro a b hab
    have h := OnePoint.coe_injective hab
    have hν : ∀ v : Fin 3, 0 ≤ (![0, 1, 2] : Fin 3 → ℤ) v ∧ (![0, 1, 2] : Fin 3 → ℤ) v ≤ 2 := by
      intro v; fin_cases v <;> simp
    exact zero_one_two_injective (int_cast_injective_of_small h7 (hν a).1 (hν a).2 (hν b).1 (hν b).2 h)
  have height_bihomogeneous_le : ∀ v, homogeneous_polynomial_of_coeffs (FiniteIndexData.projective_point_matrix ((![0, 1, 2] : Fin 3 → ℤ) v)) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := by
    intro v
    simp [homogeneous_polynomial_of_coeffs, FiniteIndexData.projective_point_matrix, weighted_atlas_transform.field_range_le_of_ratios_generate, nd]
  have hs' : (OnePoint.infty : OnePoint (prime_field_alg_closure P)) ∉ Set.range nd := by
    rintro ⟨v, wed_100⟩
    exact OnePoint.coe_ne_infty _ wed_100
  have h_loc_17868 : (weighted_atlas_transform.field_range_le_of_ratios_generate (OnePoint.infty : OnePoint (prime_field_alg_closure P))).1 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 : ℤ) : prime_field_alg_closure P) =
      (weighted_atlas_transform.field_range_le_of_ratios_generate (OnePoint.infty : OnePoint (prime_field_alg_closure P))).2 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 : ℤ) : prime_field_alg_closure P) := by
    simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
  have key := hQ nd h_inj_170 height_bihomogeneous_le OnePoint.infty hs' h_loc_17868
    (fun s => (w.core P).exi_102 (z' (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s)))
  have h_loc_22561 : ∀ v, nd v = Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)
      ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := by
    intro v
    simp [Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators, nd]
  have int_109 : ∀ v, (w.core P).exi_102 (z' (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) (nd v))) =
      t • (w.core P).exi_102 (y v) := by
    intro v
    rw [h_loc_22561 v, Function.leftInverse_invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective, ← Core.map_nnreal_smul]
    congr 1
    fin_cases v
    · simpa using h_loc_8439
    · simpa using coordinate_height_bound_one
    · simpa using hz2
  have hC : (({((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
      ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} : Finset (OnePoint (ZMod (P : ℕ)))).map
        (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ))) = Finset.univ.image nd := by
    ext x
    simp only [Finset.map_insert, Finset.map_singleton, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero]
    have e0 : Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) ((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 0 := by
      rw [h_loc_22561 0]
      have h0 : ((![0, 1, 2] : Fin 3 → ℤ) 0) = 0 := rfl
      rw [h0, Int.cast_zero]
    have e1 : Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 1 := by
      rw [h_loc_22561 1]
      have h1 : ((![0, 1, 2] : Fin 3 → ℤ) 1) = 1 := rfl
      rw [h1, Int.cast_one]
    have e2 : Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 2 := by
      rw [h_loc_22561 2]
      have h2 : ((![0, 1, 2] : Fin 3 → ℤ) 2) = 2 := rfl
      rw [h2, Int.cast_ofNat]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [e0, e1, e2]
    tauto
  have h_loc_1503 : (w.core P).exi_102 (real_place_factor (P : ℕ) {((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
        ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} z'
        OnePoint.infty) =
      finite_point_modification (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).exi_102 (z' (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s))) OnePoint.infty := by
    rw [← hC]
    unfold real_place_factor Core.exi_102
    rw [measure_hom_of_singleton_bounds]
    rfl
  have hY : (FiniteIndexData.has_100 zero_one_two_injective (1, 0) t R z).Y X = (3 * t)⁻¹ • (inverse_matrix_relations.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ)))).exists_maximal_ideal_of_valuation := by
    show (((3 : ℕ) : ℝ≥0) * t)⁻¹ • _ = _
    rw [Nat.cast_ofNat]
    rfl
  rw [hY, DenseRationalPlaceSystem.map_to_residue_field_smul_2, Core.map_nnreal_smul, Ari_102.MetricCone.dist_smul_smul, h_loc_1503]
  have hA1 : dist (w.A.map_105 P (inverse_matrix_relations.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ)))).exists_maximal_ideal_of_valuation) (w.A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ)))).exists_maximal_ideal_of_valuation)
      ≤ 3 * (t * o + 3) := by
    refine (dist_map_to_residue_field_le P _ _).trans ((Mri_100.dist_normalize_le_of_zero hm _ _).trans ?_)
    rw [← hF]
    exact exists_normalized_moment_derivative.trans has_deriv_at_linear_mul_difference
  have h_mem_2520 : ∑ v, dist (w.A.map_105 P (dou_100 v))
      ((w.core P).exi_102 (z' (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) (nd v)))) ≤
      ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.map_105 P ((z v).Y X)) ((w.core P).exi_102 (y v))) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [int_109 v]
    calc dist (w.A.map_105 P (dou_100 v)) (t • (w.core P).exi_102 (y v))
        ≤ dist (w.A.map_105 P (dou_100 v)) (w.A.map_105 P (t • (z v).Y X)) +
          dist (w.A.map_105 P (t • (z v).Y X)) (t • (w.core P).exi_102 (y v)) := dist_triangle _ _ _
      _ ≤ (t * o + 2) + t * dist (w.A.map_105 P ((z v).Y X)) ((w.core P).exi_102 (y v)) := by
          refine add_le_add ((dist_map_to_residue_field_le P _ _).trans (h_lt_573 v)) (le_of_eq ?_)
          rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, Ari_102.MetricCone.dist_smul_smul]
  have h_loc_21451 : ∑ v, ((w.core P).exi_102 (z' (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) (nd v)))).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [int_109 v, Mri_100.residue_weight_eq_succ, ((w.core P).transfer_preserves_invariants (y v)).2, hy0 v, mul_zero]
  rw [h_loc_21451, abs_zero, add_zero] at key
  have hK := hA1
  set A₀ := ∑ i, dist (w.A.map_105 P ((z i).Y X)) ((w.core P).exi_102 (y i)) with hA₀
  have h_ne_zero_861 : 0 ≤ A₀ := Finset.sum_nonneg fun i _ => dist_nonneg
  have det_eq_weight_two_minor : ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.map_105 P ((z v).Y X)) ((w.core P).exi_102 (y v))) =
      3 * (t * o + 2) + t * A₀ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have h_le_3987 : dist (w.A.map_105 P (inverse_matrix_relations.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ)))).exists_maximal_ideal_of_valuation)
      (finite_point_modification (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).exi_102 (z' (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s))) OnePoint.infty) ≤
      3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16 := by
    have := dist_triangle (w.A.map_105 P (inverse_matrix_relations.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ)))).exists_maximal_ideal_of_valuation)
      (w.A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ)))).exists_maximal_ideal_of_valuation)
      (finite_point_modification (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).exi_102 (z' (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s))) OnePoint.infty)
    linarith
  have hlo_101 := six_div_scale_le_error sc h_loc_10696
  have hcoe : (((3 * t)⁻¹ : ℝ≥0) : ℝ) = (3 * (t : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe]
  have e : (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) =
      2 * o + A₀ / 3 + (5 + 1 / 48) / t := by
    field_simp
    ring
  have abv_100 : (5 + 1 / 48 : ℝ) / t ≤ 6 / t := div_le_div_of_nonneg_right (by norm_num) exc_101.le
  calc (3 * (t : ℝ))⁻¹ * dist _ _ ≤ (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) :=
        mul_le_mul_of_nonneg_left h_le_3987 (by positivity)
    _ = 2 * o + A₀ / 3 + (5 + 1 / 48) / t := e
    _ ≤ A₀ + 2 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by linarith

end ExtendedRiemannHypothesis_1.Filter.PrimeMeasureBound

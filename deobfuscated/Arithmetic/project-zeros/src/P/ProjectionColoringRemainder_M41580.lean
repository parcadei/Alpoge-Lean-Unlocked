module
public import P.WeightedIncidenceOperator_M91876
public import P.ExistsFiniteFiberOffExceptionalSet_M96835
public import P.FieldRangeLeOfRatiosGenerate_M75980
import P.InitialTermExpansion_M08822
import P.ValuationBoundOfCurveExpansion_M07794
import P.OpLeftInverse_M44294
import P.ImageTopEqPower_M85652
import P.OnePointFactorNeZero_M86677
import P.RankGluedEqMul_M16932
import P.LogQuadraticBound_M64423
import P.RelTriangle_M51352
import P.ExistsBoundAfterMatrixMap_M80787
import P.PowUnit_M38715
import P.MapAddLeSup_M69789
import P.RankMapEvalEq_M72865

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform Polynomial

namespace PrimeIdealModel
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓)

theorem finite_range_step_of_bounded {K : Type} [Field K] {M : Fin_101.{0} K} {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) :
    (Set.range z.step).Finite := by
  classical
  refine ((Finset.Icc (-(R : ℤ)) (R + 1)).image fun i : ℤ => z.step (i : ℝ)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  rw [hz.1 a]
  by_cases h1 : ⌈a⌉ ≤ -(R : ℤ)
  · refine ⟨-(R : ℤ), ⟨le_rfl, by omega⟩, ?_⟩
    have hle : ((⌈a⌉ : ℤ) : ℝ) ≤ ((-(R : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have e1 : z.step (((-(R : ℤ)) : ℤ) : ℝ) = ⊤ := by simpa using hz.2.1
    rw [e1]
    exact (top_le_iff.1 (e1 ▸ z.anti hle)).symm
  by_cases h2 : (R : ℤ) + 1 ≤ ⌈a⌉
  · refine ⟨(R : ℤ) + 1, ⟨by omega, le_rfl⟩, ?_⟩
    have hle : (((R : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
    have e1 : z.step ((((R : ℤ) + 1 : ℤ)) : ℝ) = ⊥ := by simpa using hz.2.2
    rw [e1]
    exact (le_bot_iff.1 (e1 ▸ z.anti hle)).symm
  · exact ⟨⌈a⌉, ⟨by omega, by omega⟩, rfl⟩

theorem projection_coloring_remainder {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) {s u : O} (finite_family_of_valuation_bound : s ≠ u) (hP : s - u ∈ 𝔓)
    {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) :
    (B.val (s - u) : ℝ) * (𝔟.matrix_action_weight (toF (weighted_incidence_operator u)) z R - z.mul_volume_ball_le_lintegral_of_circle_average * 𝔟.exi_111 - B.model_level_integral 𝔟 s (2 * R)) ≤
      B.T.relative_subobject_weight (B.disjoint_average_norm_dist_bounds (𝔟.exi_113 (algebraMap O 𝔽 s, 1))) (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent ((B.val (s - u) : ℝ≥0) • z)).pt.1 := by
  classical
  set T := B.T with hT
  set n := 2 * R with hn
  set w : ℕ := B.val (s - u) with h_arg_5646
  set padic_valuation_scale : ℝ≥0 := (w : ℝ≥0) with module_condition_of_extension
  have h_loc_15586 : s - u ≠ 0 := sub_ne_zero.2 finite_family_of_valuation_bound
  have hw1 : 1 ≤ w := by
    have h := (B.sub_residue_mem_next (s - u) h_loc_15586 1).1 (by rw [pow_one]; exact hP)
    exact h
  set I := B.disjoint_average_norm_dist_bounds (𝔟.exi_113 (algebraMap O 𝔽 s, 1)) with hI
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.prime_congruence_1 (𝔟.exi_113 (algebraMap O 𝔽 s, 1))
  have hrk : T.exi_111 I = 𝔟.exi_111 := by rw [hpure.2, SaturatedSiegelFamilyData.fiber_rank_eq 𝔟 hp]
  have h_loc_4259 : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (toF (weighted_incidence_operator u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [weighted_incidence_operator, Matrix.det_fin_two]
  set h_loc_20801 : M.Sub (Fin n) := 𝔟.exists_glued_residue_data (toF (weighted_incidence_operator u)) n with h_loc_17281
  have hN : h_loc_20801.map (weighted_atlas_transform.rectangular_polynomial_matrix (Polynomial.X : 𝔽[X]) n n) ≤ h_loc_20801 := SaturatedSiegelFamilyData.analytic_expansion_mul 𝔟 hg Polynomial.X n
  have h_loc_12313 : Fin_101.eta_100 h_loc_20801 = n * 𝔟.exi_111 := SaturatedSiegelFamilyData.rank_glued_eq_mul 𝔟 hg n
  have hfin : (Set.range z.step).Finite := finite_range_step_of_bounded hz
  let U : ℕ → M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((padic_valuation_scale : ℝ≥0) : ℝ) = (w : ℝ) := by simp [module_condition_of_extension]
  set N := T.exists_uniform_valuation_bound_of_is_algebraic ((R : ℝ) * (padic_valuation_scale : ℝ)) (B.exists_alg_closed_valuation_extension.filtration_point (padic_valuation_scale • z)).pt.1 with h_loc_22791
  have hnq : ∀ i : ℕ, T.exists_uniform_valuation_bound_of_is_algebraic ((i * w : ℕ) : ℝ) (B.disjoint_average_norm_dist_bounds (U i)) ≤ N := by
    intro i
    have h' := PolynomialMatrixMethods.scaled_step_le_filtration_point B.exists_alg_closed_valuation_extension hfin padic_valuation_scale (R : ℝ) (i : ℝ)
    have e : ((i * w : ℕ) : ℝ) = (i : ℝ) * (padic_valuation_scale : ℝ) := by rw [hqr]; push_cast; ring
    rw [e]
    exact h'
  set Y := T.exists_uniform_valuation_bound_of_is_algebraic ((n * w : ℕ) : ℝ) (T.o.pow Unit) with h_loc_21456
  have h_loc_5409 : Y ≤ N := by
    have h' := hnq n
    rwa [top, B.image_top_eq_power] at h'
  have abv_100 := B.monotone_submodule_family_bound h_loc_15586 mono top hnq hN
  set weighted_pair_height := B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (s - u, 1) n) (B.disjoint_average_norm_dist_bounds h_loc_20801) with h_loc_10002
  have key : ∀ e : ℕ, T.rel I N ≤ (w : ENNReal) *
      T.rel I (B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (s, 1) e) (B.disjoint_average_norm_dist_bounds (𝔟.b e)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (2 * R) I) + T.rel weighted_pair_height N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) O := weighted_atlas_transform.symmetric_power_matrix !![1, u; 0, 1] e with hF'
    set G' : M.Sub (Fin e) := (𝔟.b e).map (toF F') with hG'
    have h_loc_24829 : toF F' = weighted_atlas_transform.symmetric_power_matrix ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) e :=
      weighted_atlas_transform.map_symmetric_power_matrix (algebraMap O 𝔽) _ e
    have height_bound_prod : ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) *
        (toF (weighted_incidence_operator u) : Matrix (Fin 2) (Fin 2) 𝔽) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [weighted_incidence_operator, Matrix.mul_apply, Fin.sum_univ_two]
    have hlo_120 : G'.map (weighted_atlas_transform.symmetric_power_matrix (toF (weighted_incidence_operator u)) e) = 𝔟.b e := by
      rw [hG', h_loc_24829, int_102.Sub.ring_map_comp_compatible, ← weighted_atlas_transform.symmetric_power_matrix_mul, height_bound_prod, weighted_atlas_transform.symmetric_power_matrix_one, int_102.Sub.map_one_1]
    have blo_104 : G'.map (weighted_atlas_transform.trunc 𝔽 n e) ≤ h_loc_20801 := by
      have hlo_167 : G' ≤ (𝔟.b e).exi_108 (weighted_atlas_transform.symmetric_power_matrix (toF (weighted_incidence_operator u)) e) := by
        rw [← int_102.Sub.map_le_iff_le_comap_2, hlo_120]
      exact le_trans (int_102.Sub.map_monomial_1 _ hlo_167) (le_iSup (fun e' =>
        ((𝔟.b e').exi_108 (weighted_atlas_transform.symmetric_power_matrix (toF (weighted_incidence_operator u)) e')).map (weighted_atlas_transform.trunc 𝔽 n e')) e)
    have exi_115 : weighted_atlas_transform.binary_monomial_row (s - u, 1) e * F' = weighted_atlas_transform.binary_monomial_row (s, 1) e := by
      rw [hF', weighted_atlas_transform.binary_monomial_row_mul_symmetric_power]
      congr 1
      simp
    have h2 : B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (s, 1) e) (B.disjoint_average_norm_dist_bounds (𝔟.b e)) ≤ B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (s - u, 1) e) (B.disjoint_average_norm_dist_bounds G') := by
      rw [← exi_115, ← B.op_left_inverse]
      exact (B.matrix_descent_galois_connection _).monotone_l (B.local_subspace_map F' (𝔟.b e))
    have h3 := B.padic_scaling_bound h_loc_15586 blo_104
    set h_loc_15110 := B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (s, 1) e) (B.disjoint_average_norm_dist_bounds (𝔟.b e)) with h_diff_28
    have h_mem_1025 : h_loc_15110 ∈ T.C Unit := B.matrix_class_compat _ _ (B.prime_congruence_1 (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (h_loc_15110 ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((w : ℕ) * (2 * R : ℝ)) I) +
        T.rel (h_loc_15110 ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((w : ℕ) * (2 * R : ℝ)) I) N :=
      RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
    have h_loc_18028 : T.exists_uniform_valuation_bound_of_is_algebraic ((w : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ h_loc_5409
      have e1 : ((w : ℕ) : ℝ) * (2 * R : ℝ) = ((n * w : ℕ) : ℝ) := by
        rw [hn]; push_cast; ring
      rw [h_loc_21456, e1]
      exact (T.transform_le_transform_iff _ hpure.1.1 T.origin_mem_unit_cone_1).2 h_loc_4259
    have t2 : T.rel (h_loc_15110 ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((w : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel weighted_pair_height N := by
      calc _ ≤ T.rel h_loc_15110 N + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic ((w : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using MatrixSubspaces_1.rel_sup_le_add _ h_loc_15110 N _ N
        _ = T.rel h_loc_15110 N := by rw [T.ree_100 h_loc_18028, add_zero]
        _ ≤ T.rel (weighted_pair_height ⊔ Y) N := MatrixSubspaces_1.rel_monotone_left _ (h2.trans h3) N
        _ ≤ T.rel weighted_pair_height N + T.rel Y N := by simpa using MatrixSubspaces_1.rel_sup_le_add _ weighted_pair_height N Y N
        _ = T.rel weighted_pair_height N := by rw [T.ree_100 h_loc_5409, add_zero]
    have matrix_submodule_bound_combined := PolynomialMatrixMethods.relative_measure_multiple_le (T := T) hpure.1.1 h_mem_1025 (by positivity : (0 : ℝ) ≤ 2 * R) w
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add matrix_submodule_bound_combined t2
      _ = _ := rfl
  have h_le_3796 : 0 ≤ 𝔟.exi_111 := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set wr : ℝ := (w : ℝ) with hwr
  have h_loc_10126 : 0 < wr := by rw [hwr]; exact_mod_cast hw1
  set h_loc_6338 := Fin_101.eta_100 (h_loc_20801 ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin n => U j) with h_arg_6541
  have h_loc_15275 : T.rel weighted_pair_height N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add abv_100)
  have h_loc_24704 : (T.rel weighted_pair_height N).toReal ≤ wr * (2 * R * 𝔟.exi_111 - h_loc_6338) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top abv_100
    rw [ENNReal.toReal_add h_loc_15275 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [h_loc_12313, hn'] at e2
    have h1 := le_max_left (wr * h_loc_6338) 0
    have h2 : max (wr * (2 * R * 𝔟.exi_111)) 0 = wr * (2 * R * 𝔟.exi_111) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have h_loc_5629 : ∀ e : ℕ, ((T.rel I N).toReal - wr * (2 * R * 𝔟.exi_111 - h_loc_6338)) / wr ≤
      (T.rel I (B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (s, 1) e) (B.disjoint_average_norm_dist_bounds (𝔟.b e)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I (B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (s, 1) e) (B.disjoint_average_norm_dist_bounds (𝔟.b e)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (MatrixSubspaces_1.rel_antitone_right_1 _ _ le_sup_right)
      have h' := PolynomialMatrixMethods.principal_basis_power_measure (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.ree_100 bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (w : ENNReal) *
        T.rel I (B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (s, 1) e) (B.disjoint_average_norm_dist_bounds (𝔟.b e)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, h_loc_15275⟩) (key e)
    rw [ENNReal.toReal_add hm h_loc_15275, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ h_loc_10126, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - wr * (2 * R * 𝔟.exi_111 - h_loc_6338)) / wr ≤ B.model_level_integral 𝔟 s (2 * R) :=
    le_ciInf h_loc_5629
  have hτ' : (T.rel I N).toReal ≤ wr * (2 * R * 𝔟.exi_111 - h_loc_6338) + wr * B.model_level_integral 𝔟 s (2 * R) := by
    rw [div_le_iff₀ h_loc_10126] at hτ
    linarith [mul_comm (B.model_level_integral 𝔟 s (2 * R)) wr]
  have hb : ((R : ℝ) - z.mul_volume_ball_le_lintegral_of_circle_average) * (padic_valuation_scale : ℝ) * T.exi_111 I - (T.rel I N).toReal ≤
      T.relative_subobject_weight I (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (padic_valuation_scale • z)).pt.1 := PolynomialMatrixMethods.principal_part_real_le_weight B.exists_alg_closed_valuation_extension hpure.1 z padic_valuation_scale (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.matrix_action_weight (toF (weighted_incidence_operator u)) z R = h_loc_6338 - R * 𝔟.exi_111 := rfl
  show wr * (𝔟.matrix_action_weight (toF (weighted_incidence_operator u)) z R - z.mul_volume_ball_le_lintegral_of_circle_average * 𝔟.exi_111 - B.model_level_integral 𝔟 s (2 * R)) ≤
    T.relative_subobject_weight I (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (padic_valuation_scale • z)).pt.1
  rw [hcon]
  calc wr * (h_loc_6338 - R * 𝔟.exi_111 - z.mul_volume_ball_le_lintegral_of_circle_average * 𝔟.exi_111 - B.model_level_integral 𝔟 s (2 * R))
      = ((R : ℝ) - z.mul_volume_ball_le_lintegral_of_circle_average) * wr * 𝔟.exi_111 -
          (wr * (2 * R * 𝔟.exi_111 - h_loc_6338) + wr * B.model_level_integral 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.mul_volume_ball_le_lintegral_of_circle_average) * wr * 𝔟.exi_111 - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

end PrimeIdealModel
end com_125.Field

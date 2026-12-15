module
public import P.ExistsCommonNumberField_M47344
import P.ValLeVal_M50206
import P.StepPairingEqIntegral_M95519

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace ExtendedRealBounds
open Con_101 IterateGrowthBounds MetricCone
variable {K : Type} [Field K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

theorem exists_lipschitz_extension {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (exi_200 : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (wed_100 : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x =>
    ⟨v i₀ - ρ (g i₀) x, Set.forall_mem_range.2 fun i => by linarith [wed_100 i₀ i, exi_200 (g i₀) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ ?_, fun x y => ?_⟩
  · simpa [self] using ciInf_le (bdd (g j)) j
  · exact le_ciInf fun i => by linarith [wed_100 j i]
  · exact sub_le_comm.1 (le_ciInf fun i => by linarith [ciInf_le (bdd x) i, exi_200 x y (g i)])

theorem sqrt_controlled_product_triangle {L : Type*} [Lattice L] [Con_101 L] (x y w : L) : √(is_term_conditional_prod x w) ≤ √(is_term_conditional_prod x y) + √(is_term_conditional_prod y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [symm_rel_triangle x y w, Real.sq_sqrt (controlled_product_nonneg_1 x y), Real.sq_sqrt (controlled_product_nonneg_1 y w),
    Real.sqrt_nonneg (is_term_conditional_prod x y), Real.sqrt_nonneg (is_term_conditional_prod y w)]

variable [Infinite K]

theorem generator_pairing_bound {f g : ℕ} {𝔞 𝔟 : SaturatedSiegelFamilyData M} (ha : 𝔞.polynomial_measure_principle) (hb : 𝔟.polynomial_measure_principle) (s : OnePoint K) (z : M.F) :
    𝔞.backward_orbit_weight_1 Λ f s z - 𝔟.backward_orbit_weight_1 Λ g s z ≤ isi_100 z * √(is_term_conditional_prod (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨h_arg_5467, ha', e₁, -, c₁⟩ := exists_common_number_field (Λ := Λ) ha (le_max_left f g)
  obtain ⟨h_loc_9128, hb', e₂, -, c₂⟩ := exists_common_number_field (Λ := Λ) hb (le_max_right f g)
  have key := SaturatedSiegelFamilyData.weight_sub_le_bilinear (derivation_complement_of_bracket (Λ.coordinate_derivative_of_simple_root (max f g) s)) h_arg_5467 h_loc_9128 ha' hb' (Λ.Q (max f g) • z)
  rw [gauss_valuation_smul] at key
  rw [← c₁, ← c₂, ← e₁, ← e₂, distance_eq_val_sub_meet, column_weight_eq_exp, column_weight_eq_exp, ← gen_eq_inf, column_weight_eq_exp, SaturatedSiegelFamilyData.backward_orbit_weight_1, SaturatedSiegelFamilyData.backward_orbit_weight_1,
    ← sub_div, div_le_iff₀ (orbit_scale_pos Λ _)]
  linarith

def pointwise_iterate_bound (s : OnePoint K) (z : M.F) (c : IterateGrowthBounds Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.backward_orbit_weight_1 Λ f s z) ∧ ∀ x y, c x - c y ≤ isi_100 z * √(is_term_conditional_prod x y)

theorem exists_pointwise_iterate_bound (s : OnePoint K) (z : M.F) : ∃ c : IterateGrowthBounds Λ M → ℝ, pointwise_iterate_bound s z c := by
  obtain ⟨c, hc, exists_eval_growth_lipschitz⟩ := @exists_lipschitz_extension _ (Σ _ : ℕ, {𝔟 : SaturatedSiegelFamilyData M // 𝔟.polynomial_measure_principle}) ⟨⟨0, _, (SaturatedSiegelFamilyData.const_condition_and_bound ⊤).1⟩⟩
    (fun x y : IterateGrowthBounds Λ M => isi_100 z * √(is_term_conditional_prod x y)) (fun x => by simp [controlled_product_self])
    (fun x y w => by simpa only [← mul_add] using mul_le_mul_of_nonneg_left (sqrt_controlled_product_triangle x y w) (matrix_norm_nonneg z))
    (fun i => gen Λ i.1 i.2.1 i.2.2) (fun i => i.2.1.backward_orbit_weight_1 Λ i.1 s z) fun i j => generator_pairing_bound i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => hc ⟨f, 𝔟, h⟩, exists_eval_growth_lipschitz⟩

theorem tendsto_of_controlled_product_1 {L : Type*} [Lattice L] [Con_101 L] {c : L → ℝ} {C : ℝ}
    (exists_eval_growth_lipschitz : ∀ x y, c x - c y ≤ C * √(is_term_conditional_prod x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => is_term_conditional_prod x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  have h0 : Tendsto (fun n => |C| * √(is_term_conditional_prod x (u n))) atTop (𝓝 0) := by simpa using h.sqrt.const_mul |C|
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0)
  have hC := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg (is_term_conditional_prod x (u n)))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(exists_eval_growth_lipschitz _ _).trans (by rwa [controlled_product_with_indicator_comm]), (exists_eval_growth_lipschitz _ _).trans hC⟩

theorem tendsto_val_of_error_tendsto_zero {L : Type*} [Lattice L] [Con_101 L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => is_term_conditional_prod x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h)
  rw [Real.dist_eq, controlled_product_with_indicator_comm]
  exact abs_val_sub_le_controlled_product _ _

theorem exists_generator_sequence {x y : IterateGrowthBounds Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → SaturatedSiegelFamilyData M) (ha : ∀ n, (𝔞 n).polynomial_measure_principle)
    (hb : ∀ n, (𝔟 n).polynomial_measure_principle), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => is_term_conditional_prod x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => is_term_conditional_prod y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb hx hy using fun n : ℕ => exists_simultaneous_small_products (Λ := Λ) x y (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  refine ⟨f, fun n => (𝔞 n).polynomial_matrix_induction_step (𝔟 n), fun n => (𝔟 n).log_quadratic_bound (𝔞 n), fun n => (ha n).polynomial_matrix_induction_step (hb n),
    fun n => (hb n).log_quadratic_bound (ha n), fun n => (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => inf_le_right).trans SaturatedSiegelFamilyData.le_induction_step,
    squeeze_zero (fun n => controlled_product_nonneg_1 _ _) (fun n => ?_) lim, squeeze_zero (fun n => controlled_product_nonneg_1 _ _) (fun n => ?_) lim⟩
  · rw [gen_union_eq_sup _ (ha n) (hb n), ← sup_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_left (indicator_product_subadditivity ..) (controlled_product_nonneg_1 ..)).trans (by linarith [hx n, hy n])
  · rw [gen_eq_inf _ (hb n) (ha n), ← inf_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_right (indicator_product_subadditivity ..) (controlled_product_nonneg_1 ..)).trans (by linarith [hx n, hy n])

theorem exists_germ_eval_representation (x : IterateGrowthBounds Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → SaturatedSiegelFamilyData M) (ha : ∀ n, (𝔞 n).polynomial_measure_principle),
    Tendsto (fun n => is_term_conditional_prod x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := exists_generator_sequence (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K)

theorem backward_weight_zero_index (z : M.F) : 𝔟.backward_orbit_weight_1 Λ 0 s z = 𝔟.estimate_of_single_depth_weight (projective_point_matrix s) z := by simp [SaturatedSiegelFamilyData.backward_orbit_weight_1, ThresholdIndexedPath.Q]

theorem backward_weight_lift (z : M.F) : 𝔟.backward_orbit_weight_1 (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) f s z = 𝔟.estimate_of_single_depth_weight (projective_point_matrix s) z := by simp [SaturatedSiegelFamilyData.backward_orbit_weight_1]

theorem backward_weight_zero : 𝔟.backward_orbit_weight_1 Λ f s 0 = 0 := by
  rw [SaturatedSiegelFamilyData.backward_orbit_weight_1, MetricCone.smul_zero_1, SaturatedSiegelFamilyData.scaled_depth_weight_lower_bound (derivation_complement_of_bracket _), zero_div]

theorem backward_weight_add (z : M.F) (a : ℝ) : 𝔟.backward_orbit_weight_1 Λ f s (z.represents_ultralimit_scalar_action a) = 𝔟.backward_orbit_weight_1 Λ f s z + a * 𝔟.exi_111 := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := (orbit_scale_pos Λ f).ne'
  have e : Λ.Q f • z.represents_ultralimit_scalar_action a = (Λ.Q f • z).represents_ultralimit_scalar_action ((Λ.Q f : ℝ) * a) := by
    ext b
    rw [Mri_100.smul_step_bounds (Λ.re_quadratic_form_pos f).ne', Mri_100.shift_step, Mri_100.shift_step, Mri_100.smul_step_bounds (Λ.re_quadratic_form_pos f).ne']
    field_simp
  rw [SaturatedSiegelFamilyData.backward_orbit_weight_1, SaturatedSiegelFamilyData.backward_orbit_weight_1, e, SaturatedSiegelFamilyData.depth_weight_translate (derivation_complement_of_bracket _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem backward_weight_sub_le {h_loc_9128 : SaturatedSiegelFamilyData M} (h : h_loc_9128 ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.backward_orbit_weight_1 Λ f s z - h_loc_9128.backward_orbit_weight_1 Λ f s z ≤ 𝔟.backward_orbit_weight_1 Λ f s z' - h_loc_9128.backward_orbit_weight_1 Λ f s z' := by
  simp only [SaturatedSiegelFamilyData.backward_orbit_weight_1, div_sub_div_same]
  refine div_le_div_of_nonneg_right (SaturatedSiegelFamilyData.depth_weight_difference_le (derivation_complement_of_bracket _) 𝔟 h_loc_9128 h fun a => ?_) (orbit_scale_pos Λ f).le
  simpa only [Mri_100.smul_step_bounds (Λ.re_quadratic_form_pos f).ne'] using hz _

theorem finite_projective_fiber : 𝔟.exi_113 (matrix_coordinate_pair (projective_point_matrix s)) = 𝔟.exi_113 (field_range_le_of_ratios_generate s) := by
  induction s using OnePoint.rec with
  | infty => simpa [matrix_coordinate_pair, projective_point_matrix, field_range_le_of_ratios_generate] using SaturatedSiegelFamilyData.polynomial_criterion_smul (𝔟 := 𝔟) (c := -1) (field_range_le_of_ratios_generate OnePoint.infty) (by simp)
  | coe a => simp [matrix_coordinate_pair, projective_point_matrix, field_range_le_of_ratios_generate]

theorem backward_weight_specialization {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.backward_orbit_weight_1 (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) f s z = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.at (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) f s)) z := by
  rw [backward_weight_lift, SaturatedSiegelFamilyData.bilinear_form_eval_step (derivation_complement_of_bracket s) 𝔟 h₀ h₁, finite_projective_fiber, SaturatedSiegelFamilyData.at, ThresholdIndexedPath.specialization_eq_self]
end Level

namespace pointwise_iterate_bound
variable {s : OnePoint K} {z z' : M.F} {c c' : IterateGrowthBounds Λ M → ℝ}

theorem tendsto_of_controlled_product (h : pointwise_iterate_bound s z c) {x : IterateGrowthBounds Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → SaturatedSiegelFamilyData M} {ha : ∀ n, (𝔞 n).polynomial_measure_principle}
    (lim : Tendsto (fun n => is_term_conditional_prod x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).backward_orbit_weight_1 Λ (f n) s z) atTop (𝓝 (c x)) :=
  (tendsto_of_controlled_product_1 h.2 lim).congr fun _ => h.1 _ _ _

theorem algebraic_relation_of_cofinite_specializations (h : pointwise_iterate_bound s z c) (S : M.Sub Unit) : c (algebraic_relation_of_cofinite_specializations Λ S) = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z := by
  rw [specialization_eq_const_model, h.1, backward_weight_zero_index, SaturatedSiegelFamilyData.residual_bilinear_identity (derivation_complement_of_bracket s)]

theorem exists_bounded_local_ideal_expansion (h : pointwise_iterate_bound s 0 c) (x : IterateGrowthBounds Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_germ_eval_representation x
  exact tendsto_nhds_unique (by simpa only [backward_weight_zero] using h.tendsto_of_controlled_product lim) tendsto_const_nhds

theorem represents_ultralimit_scalar_action {a : ℝ} (h : pointwise_iterate_bound s z c) (h' : pointwise_iterate_bound s (z.represents_ultralimit_scalar_action a) c') (x : IterateGrowthBounds Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_germ_eval_representation x
  exact tendsto_nhds_unique (by simpa only [backward_weight_add] using h'.tendsto_of_controlled_product lim)
    (by simpa only [column_weight_eq_exp] using (h.tendsto_of_controlled_product lim).add ((tendsto_val_of_error_tendsto_zero lim).const_mul a))

theorem increment_le_of_step_le (h : pointwise_iterate_bound s z c) (h' : pointwise_iterate_bound s z' c') {x y : IterateGrowthBounds Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, hle, la, lb⟩ := exists_generator_sequence hxy
  exact le_of_tendsto_of_tendsto' ((h.tendsto_of_controlled_product la).sub (h.tendsto_of_controlled_product lb)) ((h'.tendsto_of_controlled_product la).sub (h'.tendsto_of_controlled_product lb))
    fun n => backward_weight_sub_le (𝔞 n) (f n) s (hle n) hz

theorem eq_pairing_of_step_bounds {c : IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M → ℝ} (h : pointwise_iterate_bound s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M) : c x = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_germ_eval_representation x
  have exists_eval_growth_lipschitz : ∀ u v : IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M,
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (u.1 s)) z - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (v.1 s)) z ≤ isi_100 z * √(is_term_conditional_prod u v) := fun u v => by
    rw [matrix_family_pairing_comm _ z, matrix_family_pairing_comm _ z]
    refine (le_abs_self _).trans ((pairing_sub_profile_bound _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (matrix_norm_nonneg z)))
    rw [← Real.sqrt_sq dist_nonneg, Mri_100.dist_sq_eq_controlled_product]
    exact Real.sqrt_le_sqrt ((IterateGrowthBounds.product_bound_iff u v _).1 le_rfl s)
  have t : Tendsto (fun n => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((gen (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) (f n) (𝔞 n) (ha n)).1 s)) z) atTop (𝓝 (c x)) :=
    (h.tendsto_of_controlled_product lim).congr fun n => backward_weight_specialization (𝔞 n) (f n) s h₀ h₁
  exact tendsto_nhds_unique t (tendsto_of_controlled_product_1 exists_eval_growth_lipschitz lim)
end pointwise_iterate_bound

end ExtendedRealBounds
end weighted_atlas_transform
end Ari_102

module
public import P.FieldRangeLeOfRatiosGenerate_M75980
import P.IntegrableStepSubIndicator_M80717
import P.ExistsUniformWeightPowerBound_M00188
import P.SubspaceBoundOfTrivialKernel_M18360
import P.ExistsBoundedLocalIdealExpansion_M57948

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
theorem IsCompleteFiltration.complete_filtration_of_local_constancy {L : Type*} [CompleteValuedLattice L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    IsCompleteFiltration f := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := And.intro low high
  have hlo : ∀ a ≤ -(|a₀| + |b₀|), f a = ⊤ := fun a ha =>
    top_le_iff.1 (ha₀ ▸ anti (by linarith [neg_abs_le a₀, abs_nonneg b₀]))
  have hhi : ∀ a > |a₀| + |b₀|, f a = ⊥ := fun a ha =>
    le_bot_iff.1 (hb₀ ▸ anti (by linarith [le_abs_self b₀, abs_nonneg a₀]))
  have computable_realization_comp := Mri_100.integrable_antitone_step anti hlo hhi
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti hb.le) ?_,
    top_le_iff.1 (le_iSup_of_le _ (hlo _ le_rfl).ge),
    le_bot_iff.1 (iInf_le_of_le _ (hhi _ (lt_add_one _)).le), computable_realization_comp.1, computable_realization_comp.2⟩
  obtain ⟨ε, hε, hs⟩ := left a
  exact iInf₂_le_of_le (a - ε / 2) (by simpa)
    (hs _ ⟨by linarith, by linarith⟩).le

namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section
variable {J : Type} [Fintype J]
theorem mem_coordinate_product_iff (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (deriv_eq_sum_of_weighted_sum A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 := by
  unfold deriv_eq_sum_of_weighted_sum
  rw [Fin_101.mem_iinf_iff_1]
  refine forall_congr' fun j => Iff.of_eq ?_
  change (arithmeticAction_1 M.W _ x ∈ (A j).1) = _
  congr 1
  funext u
  exact (binary_map_apply_eq_sum _ x u).trans (by classical simp)
theorem rank_direct_sum_eq_sum (A : J → M.Sub Unit) : Fin_101.eta_100 (deriv_eq_sum_of_weighted_sum A) = ∑ j, Fin_101.eta_100 (A j) := by
  have e : deriv_eq_sum_of_weighted_sum A = (int_102.Sub.wei_100 A).exi_108 (complexity_select_option K (Equiv.punitProd J)) := int_102.Sub.ext fun x => by
    rw [mem_coordinate_product_iff, int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_weighted_product_iff]
    rfl
  rw [e, Fin_101.subspace_reindex_of_indicator, Fin_101.product_dimension_eq_sum]
theorem weighted_sum_inf (A B : J → M.Sub Unit) : deriv_eq_sum_of_weighted_sum A ⊓ deriv_eq_sum_of_weighted_sum B = deriv_eq_sum_of_weighted_sum fun j => A j ⊓ B j :=
  int_102.Sub.ext fun x => by simp only [int_102.Sub.inf_val, Submodule.mem_inf, mem_coordinate_product_iff, forall_and]
theorem submodule_family_sum_mono {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : deriv_eq_sum_of_weighted_sum A ≤ deriv_eq_sum_of_weighted_sum B :=
  int_102.Sub.le_iff_pointwise.2 fun x hx => (mem_coordinate_product_iff B x).2 fun j => h j ((mem_coordinate_product_iff A x).1 hx j)
theorem product_top_eq_top : deriv_eq_sum_of_weighted_sum (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  int_102.Sub.ext fun x => by simp [mem_coordinate_product_iff]
theorem submodule_sum_bot : deriv_eq_sum_of_weighted_sum (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  int_102.Sub.ext fun x => by simp [mem_coordinate_product_iff, funext_iff]
theorem complete_filtration_sum (x : J → M.F) : IsCompleteFiltration fun a => deriv_eq_sum_of_weighted_sum fun j => (x j).step a :=
  Mri_100.filtration_value_difference_bound (f := deriv_eq_sum_of_weighted_sum) (fun _ _ h => submodule_family_sum_mono h) product_top_eq_top submodule_sum_bot
    (fun U V _ => by simp [Fin_101.val_eq_ratio_multiplier, rank_direct_sum_eq_sum]) x
def coordinate_filtration (x : J → M.F) : Mri_100 (M.Sub J) := (complete_filtration_sum x).adjoint_sub_eq_smul_imaginary_unit
private theorem coordinate_filtration_step (x : J → M.F) (a : ℝ) :
    (coordinate_filtration x).step a = deriv_eq_sum_of_weighted_sum fun j => (x j).step a := rfl
private theorem theta_sum_eq_sum_theta (x y : J → M.F) :
    Mri_100.theta_add_two_smul (coordinate_filtration x) (coordinate_filtration y) = ∑ j, Mri_100.theta_add_two_smul (x j) (y j) := by
  refine Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _, coordinate_filtration_step, coordinate_filtration_step, weighted_sum_inf]
  exact (Finset.sum_congr rfl fun j _ => Mri_100.measure_upper_rectangle_eq_inf _ _ a b).trans (rank_direct_sum_eq_sum _).symm
theorem coordinate_pairing_eq_sum (x y : J → M.F) : matrix_family_bilinear_form (coordinate_filtration x) (coordinate_filtration y) = ∑ j, matrix_family_bilinear_form (x j) (y j) := by
  simp only [Mri_100.independent_sum_matrix_estimate]
  rw [theta_sum_eq_sum_theta, integral_finsetSum_measure (f := fun p : ℝ × ℝ => p.1 * p.2)
    fun j _ => (Mri_100.fst_mem_lp_two _ _).integrable_mul (Mri_100.mem_lp_snd _ _)]
private theorem coordinate_dist_sq_eq_sum (x y : J → M.F) :
    dist (coordinate_filtration x) (coordinate_filtration y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, coordinate_pairing_eq_sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
theorem smul_coordinate_filtration (c : ℝ≥0) (x : J → M.F) : c • coordinate_filtration x = coordinate_filtration fun j => c • x j := by
  refine Mri_100.ext (funext fun a => ?_)
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [MetricCone.nnreal_zero_smul, coordinate_filtration_step, Mri_100.zero_step]
    split_ifs <;> simp [product_top_eq_top, submodule_sum_bot]
  · simp only [Mri_100.smul_step_bounds hc, coordinate_filtration_step]
theorem coordinate_filtration_theta_add (x y : J → M.F) : coordinate_filtration x ⊞₂ coordinate_filtration y = coordinate_filtration fun j => x j ⊞₂ y j := by
  have ideal_height_bound_of_extension : ∀ {c : ℝ} (u v : J → M.F), 0 ≤ c → (∀ j, dist (u j) (v j) = c * dist (x j) (y j)) →
      dist (coordinate_filtration u) (coordinate_filtration v) = c * dist (coordinate_filtration x) (coordinate_filtration y) := fun u v hc h => by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hc dist_nonneg), mul_pow, coordinate_dist_sq_eq_sum, coordinate_dist_sq_eq_sum,
      Finset.mul_sum]
    simp only [h, mul_pow]
  have mat_110 : (1 / 2 : ℝ≥0) • (coordinate_filtration fun j => x j ⊞₂ y j) = coordinate_filtration fun j => mid (x j) (y j) := by
    simp only [smul_coordinate_filtration, midpoint_eq_half_smul_sum]
  have e : (1 / 2 : ℝ≥0) • (coordinate_filtration fun j => x j ⊞₂ y j) = mid (coordinate_filtration x) (coordinate_filtration y) := by
    refine eq_segment_point_of_dist_le (t := 1 / 2) (by norm_num) ?_ ?_ <;> rw [mat_110]
    · exact (ideal_height_bound_of_extension _ _ (by norm_num) fun j => dist_interpolate_1 _ _ (by norm_num)).le
    · exact (ideal_height_bound_of_extension _ _ (by norm_num) fun j => dist_segment_right_1 _ _ (by norm_num)).le
  change (2 : ℝ≥0) • mid (coordinate_filtration x) (coordinate_filtration y) = _
  rw [← e, ← mul_smul]
  norm_num
end

private theorem is_bounded_integral_filtration.exists_preimage_of_polynomial_relation {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) : z.BoundedFiltration R :=
  IntegrableFunctions_8.filtration_integrability.exists_computable_growth_exponent h.1 h.2.1 h.2.2
private theorem bounded_filtration_of_integrable {z : M.F} {R : ℕ} (h : IntegrableFunctions_8.filtration_integrability z) {r : ℝ}
    (hr : z.BoundedFiltration r) (le : r ≤ R) : is_bounded_integral_filtration z R :=
  ⟨h, (hr.mono le).low _ le_rfl, (hr.mono le).high _ (by linarith)⟩
private theorem truncate_step (R : ℕ) (z : M.F) (a : ℝ) :
    (filtration_eq_self_of_bounded R z).step a = (z.prime_weight_bound_of_uniform_estimate R).step (⌈a⌉ : ℤ) := by
  simp [filtration_eq_self_of_bounded]
theorem bounded_integral_filtration_of_element (R : ℕ) (z : M.F) : is_bounded_integral_filtration (filtration_eq_self_of_bounded R z) R := by
  refine ⟨fun a => by simp [truncate_step], ?_, ?_⟩
  · simp [truncate_step, Mri_100.truncated_filtration_step, Int.ceil_neg]
  · rw [truncate_step]
    exact (Mri_100.bounded_filtration_truncate z R).high _ (by simp)
theorem is_bounded_integral_filtration.filtration_eq_self_of_bounded {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) : filtration_eq_self_of_bounded R z = z := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [truncate_step, Mri_100.BoundedFiltration.truncate_normalized_eq (by simpa using h.exists_preimage_of_polynomial_relation)]
  exact (h.1 a).symm
theorem is_bounded_integral_filtration.mono {z : M.F} {R R' : ℕ} (h : is_bounded_integral_filtration z R) (hR : R ≤ R') : is_bounded_integral_filtration z R' :=
  bounded_filtration_of_integrable h.1 h.exists_preimage_of_polynomial_relation (by exact_mod_cast hR)
theorem is_bounded_integral_filtration.exists_bounded_local_ideal_expansion : is_bounded_integral_filtration (0 : M.F) 0 :=
  ⟨IntegrableFunctions_8.filtration_integrability.exists_bounded_local_ideal_expansion, by simp [Mri_100.zero_step], by simp [Mri_100.zero_step]⟩
theorem is_bounded_integral_filtration.box {z z' : M.F} {R R' : ℕ} (h : is_bounded_integral_filtration z R) (h' : is_bounded_integral_filtration z' R') : is_bounded_integral_filtration (z ⊞₂ z') (R + R') :=
  bounded_filtration_of_integrable (IntegrableFunctions_8.filtration_integrability.box h.1 h'.1) (IntegrableFunctions_8.bounded_filtration_sum h.exists_preimage_of_polynomial_relation h'.exists_preimage_of_polynomial_relation)
    (by simp)
theorem is_bounded_integral_filtration.sum_step_eq_finset_sup {z z' : M.F} {R R' : ℕ} (h : is_bounded_integral_filtration z R) (h' : is_bounded_integral_filtration z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [IntegrableFunctions_8.filtration_integrability.sum_step_eq_finset_sup h.1 h'.1, Int.ceil_intCast]
theorem is_bounded_integral_filtration.smul {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) (n : ℕ) : is_bounded_integral_filtration ((n : ℝ≥0) • z) (n * R) :=
  bounded_filtration_of_integrable (IntegrableFunctions_8.filtration_integrability.smul h.1 n) (h.exists_preimage_of_polynomial_relation.smul n) (by simp)
theorem is_bounded_integral_filtration.represents_ultralimit_scalar_action {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) (q : ℤ) : is_bounded_integral_filtration (z.represents_ultralimit_scalar_action q) (R + q.natAbs) := by
  have := abs_le.1 (le_refl |(q : ℝ)|)
  refine bounded_filtration_of_integrable (IntegrableFunctions_8.filtration_integrability.represents_ultralimit_scalar_action h.1 q) (r := R + |(q : ℝ)|)
    ⟨fun a ha => h.exists_preimage_of_polynomial_relation.low _ (by linarith), fun a ha => h.exists_preimage_of_polynomial_relation.high _ (by linarith)⟩
    (by simp)
theorem is_bounded_integral_filtration.projection_coloring_eq {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) :
    z.mul_volume_ball_le_lintegral_of_circle_average + R * M.paired_integrals_eq_diagonal = ∑ i ∈ Finset.range (2 * R), Fin_101.eta_100 (z.step (R - i)) :=
  IntegrableFunctions_8.filtration_integrability.projection_coloring_eq h.1 h.exists_preimage_of_polynomial_relation
theorem is_bounded_integral_filtration.norm_sq_eq_step_sum {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) :
    isi_100 z ^ 2 = R ^ 2 * M.paired_integrals_eq_diagonal + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * Fin_101.eta_100 (z.step (R - i)) :=
  IntegrableFunctions_8.filtration_integrability.norm_sq_eq_step_sum h.1 h.exists_preimage_of_polynomial_relation
theorem is_bounded_integral_filtration.bilinear_form_add_eq_sum {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) (S : M.Sub Unit) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z + R * Fin_101.eta_100 S = ∑ i ∈ Finset.range (2 * R), Fin_101.eta_100 (M := M) (S ⊓ z.step (R - i)) :=
  IntegrableFunctions_8.filtration_integrability.bilinear_form_add_eq_sum h.1 h.exists_preimage_of_polynomial_relation S

end weighted_atlas_transform
end Ari_102

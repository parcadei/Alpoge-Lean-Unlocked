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
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := high
  have int := Mri_100.integrable_antitone_step anti (R := max (-a) b)
    (fun c hc => top_unique (ha.ge.trans (anti (by linarith [le_max_left (-a) b]))))
    (fun c hc => bot_unique ((anti ((le_max_right _ _).trans hc.le)).trans hb.le))
  refine ⟨anti, fun c => le_antisymm (le_iInf₂ fun d hd => anti (le_of_lt hd)) ?_,
    top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le), int.1, int.2⟩
  obtain ⟨ε, hε, const⟩ := left c
  exact iInf₂_le_of_le (c - ε / 2) (sub_lt_self c (half_pos hε)) (const _ ⟨by linarith, by linarith⟩).le

namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section
variable {J : Type} [Fintype J]
theorem mem_coordinate_product_iff (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (deriv_eq_sum_of_weighted_sum A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 :=
  Fin_101.mem_iinf_iff_1.trans (forall_congr' fun j => int_102.Sub.mem_selection_preimage_iff (f := fun _ : Unit => j))
theorem rank_direct_sum_eq_sum (A : J → M.Sub Unit) : Fin_101.eta_100 (deriv_eq_sum_of_weighted_sum A) = ∑ j, Fin_101.eta_100 (A j) := by
  have e : deriv_eq_sum_of_weighted_sum A = (int_102.Sub.wei_100 A).exi_108 (complexity_select_option K (Equiv.uniqueProd J Unit)) := int_102.Sub.ext fun x => by
    rw [mem_coordinate_product_iff, int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_weighted_product_iff]
    rfl
  rw [e, Fin_101.subspace_reindex_of_indicator, Fin_101.product_dimension_eq_sum]
theorem weighted_sum_inf (A B : J → M.Sub Unit) : deriv_eq_sum_of_weighted_sum A ⊓ deriv_eq_sum_of_weighted_sum B = deriv_eq_sum_of_weighted_sum fun j => A j ⊓ B j := int_102.Sub.ext fun x =>
  ((and_congr (mem_coordinate_product_iff A x) (mem_coordinate_product_iff B x)).trans forall_and.symm).trans (mem_coordinate_product_iff (fun j => A j ⊓ B j) x).symm
theorem submodule_family_sum_mono {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : deriv_eq_sum_of_weighted_sum A ≤ deriv_eq_sum_of_weighted_sum B :=
  fun x hx => (mem_coordinate_product_iff B x).2 fun j => h j ((mem_coordinate_product_iff A x).1 hx j)
theorem product_top_eq_top : deriv_eq_sum_of_weighted_sum (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  top_unique fun x _ => (mem_coordinate_product_iff _ x).2 fun _ => trivial
theorem submodule_sum_bot : deriv_eq_sum_of_weighted_sum (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  bot_unique fun x hx => funext fun j => congrFun ((mem_coordinate_product_iff _ x).1 hx j) ()
theorem complete_filtration_sum (x : J → M.F) : IsCompleteFiltration fun a => deriv_eq_sum_of_weighted_sum fun j => (x j).step a :=
  Mri_100.filtration_value_difference_bound (f := deriv_eq_sum_of_weighted_sum) (fun _ _ => submodule_family_sum_mono) product_top_eq_top submodule_sum_bot
    (fun U V _ => by simp only [Fin_101.val_eq_ratio_multiplier, rank_direct_sum_eq_sum, Finset.sum_sub_distrib, le_refl]) x
def coordinate_filtration (x : J → M.F) : Mri_100 (M.Sub J) := (complete_filtration_sum x).adjoint_sub_eq_smul_imaginary_unit
private theorem coordinate_filtration_step (x : J → M.F) (a : ℝ) : (coordinate_filtration x).step a = deriv_eq_sum_of_weighted_sum fun j => (x j).step a := rfl
private theorem theta_sum_eq_sum_theta (x y : J → M.F) : Mri_100.theta_add_two_smul (coordinate_filtration x) (coordinate_filtration y) = ∑ j, Mri_100.theta_add_two_smul (x j) (y j) :=
  Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [coordinate_filtration_step, coordinate_filtration_step, weighted_sum_inf, Fin_101.val_eq_ratio_multiplier, rank_direct_sum_eq_sum, Measure.real, Measure.finsetSum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun j _ => Mri_100.measure_upper_rectangle_eq_inf (x j) (y j) a b
private theorem filtration_action_sum (x : J → M.F) : (coordinate_filtration x).mul_volume_ball_le_lintegral_of_circle_average = ∑ j, (x j).mul_volume_ball_le_lintegral_of_circle_average := by
  simp only [fun j => Mri_100.eq_integral_fst (x j) (x j), Mri_100.eq_integral_fst (coordinate_filtration x) (coordinate_filtration x), theta_sum_eq_sum_theta]
  exact integral_finsetSum_measure fun j _ => Mri_100.integrable_fst_joint_measure _ _
theorem coordinate_pairing_eq_sum (x y : J → M.F) : matrix_family_bilinear_form (coordinate_filtration x) (coordinate_filtration y) = ∑ j, matrix_family_bilinear_form (x j) (y j) := by
  simp only [Mri_100.independent_sum_matrix_estimate, theta_sum_eq_sum_theta]
  exact integral_finsetSum_measure fun j _ => Mri_100.integrable_coordinate_product _ _
theorem coordinate_filtration_theta_add (x y : J → M.F) : coordinate_filtration x ⊞₂ coordinate_filtration y = coordinate_filtration fun j => x j ⊞₂ y j := by
  refine Mri_100.sum_eq_of_projection_add (fun a b => ?_) ?_
  · rw [coordinate_filtration_step, coordinate_filtration_step, weighted_sum_inf]
    exact submodule_family_sum_mono fun j => Mri_100.inf_step_le_sum_step_1 _ _ a b
  · simp only [filtration_action_sum, Mri_100.filtration_sum_projection, Finset.sum_add_distrib, le_refl]
theorem smul_coordinate_filtration (c : ℝ≥0) (x : J → M.F) : c • coordinate_filtration x = coordinate_filtration fun j => c • x j := by
  refine Mri_100.ext (funext fun a => ?_)
  simp only [coordinate_filtration_step, Mri_100.smul_eq_left_mul_matrix, Mri_100.unitriangular_reduction_step, Mri_100.const_step]
  split_ifs
  exacts [product_top_eq_top.symm, submodule_sum_bot.symm, rfl]
end

private theorem is_bounded_integral_filtration.exists_preimage_of_polynomial_relation {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) : z.BoundedFiltration R := IntegrableFunctions_8.filtration_integrability.exists_computable_growth_exponent h.1 h.2.1 h.2.2
private theorem bounded_filtration_of_integrable {z : M.F} {R : ℕ} (h : IntegrableFunctions_8.filtration_integrability z) {r : ℝ} (hr : z.BoundedFiltration r) (le : r ≤ R) :
    is_bounded_integral_filtration z R := ⟨h, hr.low _ (neg_le_neg le), hr.high _ (by linarith)⟩
private theorem truncate_step (R : ℕ) (z : M.F) (a : ℝ) : (filtration_eq_self_of_bounded R z).step a = (z.prime_weight_bound_of_uniform_estimate R).step (⌈a⌉ : ℤ) := by
  simp only [filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, sub_zero, div_one, one_mul, zero_add]
theorem bounded_integral_filtration_of_element (R : ℕ) (z : M.F) : is_bounded_integral_filtration (filtration_eq_self_of_bounded R z) R := by
  have range := Mri_100.bounded_filtration_truncate z R
  refine ⟨fun a => by rw [truncate_step, truncate_step, Int.ceil_intCast], ?_, ?_⟩ <;> rw [truncate_step]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)
theorem is_bounded_integral_filtration.filtration_eq_self_of_bounded {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) : filtration_eq_self_of_bounded R z = z :=
  Mri_100.ext (funext fun a => by rw [truncate_step, Mri_100.BoundedFiltration.truncate_normalized_eq (R := R) h.exists_preimage_of_polynomial_relation, ← h.1 a])
theorem is_bounded_integral_filtration.mono {z : M.F} {R R' : ℕ} (h : is_bounded_integral_filtration z R) (hR : R ≤ R') : is_bounded_integral_filtration z R' :=
  bounded_filtration_of_integrable h.1 h.exists_preimage_of_polynomial_relation (Nat.cast_le.2 hR)
theorem is_bounded_integral_filtration.exists_bounded_local_ideal_expansion : is_bounded_integral_filtration (0 : M.F) 0 :=
  ⟨IntegrableFunctions_8.filtration_integrability.exists_bounded_local_ideal_expansion, Mri_100.const_step_eq_top (by simp), Mri_100.const_step_eq_bot_of_lt (by simp)⟩
theorem is_bounded_integral_filtration.box {z z' : M.F} {R R' : ℕ} (h : is_bounded_integral_filtration z R) (h' : is_bounded_integral_filtration z' R') : is_bounded_integral_filtration (z ⊞₂ z') (R + R') :=
  bounded_filtration_of_integrable (IntegrableFunctions_8.filtration_integrability.box h.1 h'.1) (IntegrableFunctions_8.bounded_filtration_sum h.exists_preimage_of_polynomial_relation h'.exists_preimage_of_polynomial_relation) (Nat.cast_add R R').ge
theorem is_bounded_integral_filtration.sum_step_eq_finset_sup {z z' : M.F} {R R' : ℕ} (h : is_bounded_integral_filtration z R) (h' : is_bounded_integral_filtration z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [IntegrableFunctions_8.filtration_integrability.sum_step_eq_finset_sup h.1 h'.1, Int.ceil_intCast]
theorem is_bounded_integral_filtration.smul {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) (n : ℕ) : is_bounded_integral_filtration ((n : ℝ≥0) • z) (n * R) :=
  bounded_filtration_of_integrable (IntegrableFunctions_8.filtration_integrability.smul h.1 n) (h.exists_preimage_of_polynomial_relation.smul n) (by simp)
theorem is_bounded_integral_filtration.represents_ultralimit_scalar_action {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) (q : ℤ) : is_bounded_integral_filtration (z.represents_ultralimit_scalar_action q) (R + q.natAbs) := by
  have abs : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨IntegrableFunctions_8.filtration_integrability.represents_ultralimit_scalar_action h.1 q, h.exists_preimage_of_polynomial_relation.low _ ?_, h.exists_preimage_of_polynomial_relation.high _ ?_⟩ <;> rw [Nat.cast_add, abs]
  · linarith [neg_abs_le (q : ℝ)]
  · linarith [le_abs_self (q : ℝ)]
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

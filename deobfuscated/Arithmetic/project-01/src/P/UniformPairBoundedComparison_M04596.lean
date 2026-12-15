module

public import P.MatrixGroupDataComparison_M89266
public import P.CompatibleProjectiveFiltrations_M90152
import P.ExistsProjectiveData_M14438

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.dedekind_number_ring_condition
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem uniform_pair_bounded_comparison (x y y' : BoundedLieFiltration M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_translate_scaled_sum x y x y'

theorem uniform_test_bounds_smul_step {S : GradedOperatorFamilies M} {y : BoundedLieFiltration M} (hy : ∀ a, S.UniformTestBounds (y.step a)) {c : ℝ≥0} (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.UniformTestBounds ((filtration_eq_self_of_bounded R (c • y)).step a) := by
  rw [filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step, Mri_100.smul_step_bounds hc]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact hy _
  · exact ⟨fun _ => (int_102.Sub.transform_submodule_bot _).le, fun _ => ⟨(int_102.Sub.transform_submodule_bot _).le, (int_102.Sub.transform_submodule_bot _).le⟩⟩

theorem eventually_filtration_dist_le (z : BoundedLieFiltration M) : ∀ᶠ R : ℕ in atTop, dist z (filtration_eq_self_of_bounded R z) ≤ 1 + √M.paired_integrals_eq_diagonal := by
  have lim := (z.tendsto_filtration_approx.comp tendsto_natCast_atTop_atTop).eventually (Metric.closedBall_mem_nhds z one_pos)
  filter_upwards [lim] with R hR
  refine (dist_triangle _ (z.prime_weight_bound_of_uniform_estimate R) _).trans (add_le_add (dist_comm z _ ▸ hR) ?_)
  exact (Mri_100.dist_discretization_le one_pos _).trans_eq (one_mul _)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem abs_scaled_weight_sub_le (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = (p : ℝ≥0) ^ e * ω v := ⟨_, rfl⟩
  have h₁ : ((⌊t / 2⌋₊ : ℝ≥0) : ℝ) ≤ (t / 2 : ℝ≥0) := NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  have h₂ : ((t / 2 : ℝ≥0) : ℝ) < (⌊t / 2⌋₊ + 1 : ℝ≥0) := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [wt, ← ht, abs_le]
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith

theorem weighted_local_reconstruction {X : Type*} [MetricSpace X] [MetricCone X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, isi_100 (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (exists_integral_tuple_of_valuation_bounds : ∀ e, local_reconstruction_condition (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((weighted_order_sum (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (rational_map_apply (f e) (g e) s)) atTop (𝓝 (projective_weight_sum_2 C ω • x (weighted_point_map C ω s))) := by
  obtain ⟨field_tower_derivation_property_of_uniformity, val⟩ := tendsto_normalized_polynomial_count C ω f g exists_integral_tuple_of_valuation_bounds
  have coef : Tendsto (fun e => ((p : ℝ≥0) ^ e)⁻¹ * ((weighted_order_sum (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (projective_weight_sum_2 C ω)) := by
    refine NNReal.tendsto_coe.1 (field_tower_derivation_property_of_uniformity.congr fun e => ?_)
    obtain ⟨f₀, g₀, h_arg_10744, nonneg⟩ := exists_local_reconstruction_chart (wt p ω e) (fun v => even_two_mul _) C
    have cast : ((weighted_order_sum (wt p ω e) C (f e) (g e)).toNat : ℝ) = weighted_order_sum (wt p ω e) C (f e) (g e) := by
      exact_mod_cast Int.toNat_of_nonneg (nonneg.trans ((exists_integral_tuple_of_valuation_bounds e).2 f₀ g₀ h_arg_10744.1))
    push_cast
    rw [cast, div_eq_inv_mul]
  rcases (zero_le (a := projective_weight_sum_2 C ω)).eq_or_lt with zero | pos
  · rw [← zero, MetricCone.nnreal_zero_smul, tendsto_iff_dist_tendsto_zero]
    have := (NNReal.tendsto_coe.2 coef).mul_const r
    rw [← zero, NNReal.coe_zero, zero_mul] at this
    exact this.congr fun e => by rw [← hx (rational_map_apply (f e) (g e) s), ← gauss_valuation_smul, isi_100]
  · have := (MetricCone.continuous_smul_apply.tendsto (projective_weight_sum_2 C ω, x (weighted_point_map C ω s))).comp (coef.prodMk_nhds tendsto_const_nhds)
    exact this.congr' ((val pos).mono fun e he => by simp only [he, Function.comp_apply])

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : SpecialLinearAction M} {m : ℕ} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → BoundedLieFiltration M} (hy : ∀ v ∈ C, ∀ a, S.UniformTestBounds ((y (exists_intermediate_field_with_indep_generators p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (exists_intermediate_field_with_indep_generators p v) = ω v) (s : OnePoint (ZMod p))
include hS hy hw

theorem weighted_order_sum_smul_bound (e : ℕ) {f g : (ZMod p)[X]} (exists_integral_tuple_of_valuation_bounds : local_reconstruction_condition (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s))
      (((weighted_order_sum (wt p ω e) C f g).toNat : ℝ≥0) • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (rational_map_apply f g s)) ⊞₂
        (p : ℝ≥0) ^ e • finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s)) ≤
      C.card * (2 * isi_100 S.toSquareSummableGrading.coordinate_weight + 2 * (1 + √M.paired_integrals_eq_diagonal)) := by
  have entry_condition : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨R, hR⟩ := (((C.map (exists_intermediate_field_with_indep_generators p)).eventually_all).2 fun v _ =>
    eventually_filtration_dist_le ((p : ℝ≥0) ^ e • y v)).exists
  obtain ⟨z, hz⟩ : ∃ z : OnePoint K → BoundedLieFiltration M, z = fun v => filtration_eq_self_of_bounded R ((p : ℝ≥0) ^ e • y v) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : OnePoint K → ℕ, ∀ v, a (exists_intermediate_field_with_indep_generators p v) = wt p ω e v :=
    ⟨Function.extend (exists_intermediate_field_with_indep_generators p) (wt p ω e) 0, (exists_intermediate_field_with_indep_generators p).injective.extend_apply _ _⟩
  have exact := special_linear_intertwining p hS C exists_integral_tuple_of_valuation_bounds (z := z) (z' := fun v => (a v : ℝ≥0) • S.exists_compatible_valuation_family v ⊞₂ z v)
    (fun v _ => ⟨R, hz ▸ bounded_integral_filtration_of_element R _⟩) (fun v wed_100 => hz ▸ uniform_test_bounds_smul_step (hy v wed_100) entry_condition R)
    (fun v _ => by rw [ha, wt]) s
  have scale : ∀ x : OnePoint K → BoundedLieFiltration M, (p : ℝ≥0) ^ e • finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) x (exists_intermediate_field_with_indep_generators p s) =
      finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => (p : ℝ≥0) ^ e • x v) (exists_intermediate_field_with_indep_generators p s) := fun x => by
    rw [← rectification_map, (specialization_independent p e s).1]
  have mab_100 : ∀ v ∈ C, dist ((p : ℝ≥0) ^ e • y (exists_intermediate_field_with_indep_generators p v)) (z (exists_intermediate_field_with_indep_generators p v)) ≤ 1 + √M.paired_integrals_eq_diagonal := fun v wed_100 =>
    hz ▸ hR _ (Finset.mem_map_of_mem _ wed_100)
  have h₁ := dist_finite_modification_le p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => (p : ℝ≥0) ^ e • (w v • S.exists_compatible_valuation_family v ⊞₂ y v))
    (fun v => (a v : ℝ≥0) • S.exists_compatible_valuation_family v ⊞₂ z v) (exists_intermediate_field_with_indep_generators p s)
  have h₂ := dist_finite_modification_le p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => (p : ℝ≥0) ^ e • y v) z (exists_intermediate_field_with_indep_generators p s)
  rw [Finset.sum_map] at h₁ h₂
  replace h₂ := h₂.trans (Finset.sum_le_card_nsmul C _ _ mab_100)
  replace h₁ := h₁.trans (Finset.sum_le_card_nsmul C _ (2 * isi_100 S.toSquareSummableGrading.coordinate_weight + (1 + √M.paired_integrals_eq_diagonal)) fun v wed_100 => by
    rw [smul_metric_cone_box, ← mul_smul, hw v wed_100, ha]
    refine (dist_translate_scaled_sum _ _ _ _).trans (add_le_add ?_ (mab_100 v wed_100))
    rw [measure_lower_bound, ← isi_100, norm_valuation_family]
    exact mul_le_mul_of_nonneg_right (abs_scaled_weight_sub_le p ω e v) (matrix_norm_nonneg _))
  rw [exact, nsmul_eq_mul] at h₁
  rw [scale, scale]
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ (uniform_pair_bounded_comparison _ _ _)).trans ?_)
  rw [nsmul_eq_mul, dist_comm] at h₂
  linarith

theorem projective_measure_action_bound : finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s) =
    projective_weight_sum_2 C ω • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s) := by
  choose f g exists_integral_tuple_of_valuation_bounds _ using fun e => exists_local_reconstruction_chart (wt p ω e) (fun v => even_two_mul _) C
  have star := weighted_local_reconstruction p (fun l => S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p l)) (fun l => norm_valuation_family S _) C ω exists_integral_tuple_of_valuation_bounds s
  have sum := (continuous_pair_add.tendsto (_, finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s))).comp
    (star.prodMk_nhds tendsto_const_nhds)
  have small : Tendsto (fun e : ℕ => ((p : ℝ) ^ e)⁻¹ * (C.card * (2 * isi_100 S.toSquareSummableGrading.coordinate_weight + 2 * (1 + √M.paired_integrals_eq_diagonal)))) atTop
      (𝓝 0) := by
    have one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small))
    sum
  have entry_condition : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := mul_le_mul_of_nonneg_left (weighted_order_sum_smul_bound p hS C hy hw s e (exists_integral_tuple_of_valuation_bounds e)) (((p : ℝ≥0) ^ e)⁻¹).coe_nonneg
  rw [← MetricCone.dist_smul_smul, smul_metric_cone_box, inv_smul_smul₀ entry_condition, inv_smul_smul₀ entry_condition, ← mul_smul, dist_comm] at this
  simpa using this

end Ari_102.PrimeLocalAnalysis.dedekind_number_ring_condition

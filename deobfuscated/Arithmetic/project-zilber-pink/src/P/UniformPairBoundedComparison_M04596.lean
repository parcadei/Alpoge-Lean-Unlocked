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

theorem uniform_pair_bounded_comparison (x y y' : BoundedLieFiltration M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using MetricCone.dist_translate_scaled_sum x y x y'

theorem uniform_test_bounds_smul_step {S : GradedOperatorFamilies M} {y : BoundedLieFiltration M} (hy : ∀ a, S.UniformTestBounds (y.step a)) {c : ℝ≥0}
    (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.UniformTestBounds ((filtration_eq_self_of_bounded R (c • y)).step a) := by
  have top : S.UniformTestBounds ⊤ := ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  have bot : S.UniformTestBounds ⊥ :=
    ⟨fun _ => (int_102.Sub.transform_submodule_bot _).le, fun _ =>
        ⟨(int_102.Sub.transform_submodule_bot _).le, (int_102.Sub.transform_submodule_bot _).le⟩⟩
  simp only [weighted_atlas_transform.filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
  split_ifs
  · exact top
  · rw [Mri_100.smul_step_bounds hc]
    exact hy _
  · exact bot

theorem eventually_filtration_dist_le (z : BoundedLieFiltration M) : ∀ᶠ R : ℕ in atTop, dist z (filtration_eq_self_of_bounded R z) ≤
    1 + √M.paired_integrals_eq_diagonal := by
  have mab_100 := ((Mri_100.tendsto_filtration_approx z).comp tendsto_natCast_atTop_atTop).eventually
      (Metric.ball_mem_nhds z one_pos)
  filter_upwards [mab_100] with R hR
  have clip : dist z (Mri_100.prime_weight_bound_of_uniform_estimate (R : ℝ≥0) z) ≤ 1 := by
    rw [dist_comm]
    exact (Metric.mem_ball.1 hR).le
  have round := Mri_100.dist_discretization_le (θ := 0) one_pos (Mri_100.prime_weight_bound_of_uniform_estimate (R : ℝ≥0) z)
  rw [one_mul, Fin_101.weight_integral_eq_double_sum] at round
  exact (dist_triangle _ _ _).trans (add_le_add clip round)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem abs_scaled_weight_sub_le (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  have lo := NNReal.coe_le_coe.2 (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2))
  have hi := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  have hw : ((wt p ω e v : ℝ≥0) : ℝ) = 2 * ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) := by simp [wt]
  rw [hw, abs_le]
  push_cast at lo hi ⊢
  constructor <;> linarith

theorem weighted_local_reconstruction {X : Type*} [MetricSpace X] [MetricCone X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, isi_100 (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (exists_integral_tuple_of_valuation_bounds : ∀ e, local_reconstruction_condition (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((weighted_order_sum (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (rational_map_apply (f e) (g e) s)) atTop (𝓝 (projective_weight_sum_2 C ω • x (weighted_point_map C ω s))) := by
  obtain ⟨field_tower_derivation_property_of_uniformity, val⟩ := tendsto_normalized_polynomial_count C ω f g exists_integral_tuple_of_valuation_bounds
  have cut : ∀ e, ((((p : ℝ≥0) ^ e)⁻¹ *
      ((weighted_order_sum (wt p ω e) C (f e) (g e)).toNat : ℝ≥0) : ℝ≥0) : ℝ) =
      max ((weighted_order_sum (wt p ω e) C (f e) (g e) : ℝ) / p ^ e) 0 := by
    intro e
    have hp : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e
    rcases le_total (weighted_order_sum (wt p ω e) C (f e) (g e)) 0 with h | h
    · rw [Int.toNat_of_nonpos h, max_eq_right
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hp.le)]
      simp
    · have hn : (((weighted_order_sum (wt p ω e) C (f e) (g e)).toNat : ℕ) : ℝ) =
        (weighted_order_sum (wt p ω e) C (f e) (g e) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [max_eq_left (div_nonneg (by exact_mod_cast h) hp.le)]
      push_cast
      rw [hn, div_eq_inv_mul]
  have ideal_height_bound_of_extension : Tendsto (fun e =>
      ((p : ℝ≥0) ^ e)⁻¹ * ((weighted_order_sum (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (projective_weight_sum_2 C ω)) := by
    have := field_tower_derivation_property_of_uniformity.max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_left (projective_weight_sum_2 C ω).coe_nonneg] at this
    exact NNReal.tendsto_coe.1 (this.congr fun e => (cut e).symm)
  rcases (zero_le : (0 : ℝ≥0) ≤ projective_weight_sum_2 C ω).eq_or_lt with h0 | h0
  ·
    rw [← h0, MetricCone.nnreal_zero_smul, tendsto_iff_dist_tendsto_zero]
    rw [← h0] at ideal_height_bound_of_extension
    have := (NNReal.tendsto_coe.2 ideal_height_bound_of_extension).mul_const r
    rw [NNReal.coe_zero, zero_mul] at this
    refine this.congr fun e => ?_
    show _ = isi_100 _
    rw [MetricCone.gauss_valuation_smul, hx]
  ·
    refine ((MetricCone.continuous_smul_apply.tendsto _).comp
        (ideal_height_bound_of_extension.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [val h0] with e he
    simp only [Function.comp_apply, he]

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : SpecialLinearAction M} {m : ℕ} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → BoundedLieFiltration M}
      (hy : ∀ v ∈ C, ∀ a, S.UniformTestBounds ((y (exists_intermediate_field_with_indep_generators p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (exists_intermediate_field_with_indep_generators p v) = ω v)
      (s : OnePoint (ZMod p))
include hS hy hw

theorem weighted_order_sum_smul_bound (e : ℕ) {f g : (ZMod p)[X]} (exists_integral_tuple_of_valuation_bounds : local_reconstruction_condition (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s))
      (((weighted_order_sum (wt p ω e) C f g).toNat : ℝ≥0) • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (rational_map_apply f g s)) ⊞₂
        (p : ℝ≥0) ^ e • finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s)) ≤
      C.card * (2 * isi_100 S.toSquareSummableGrading.coordinate_weight + 2 * (1 + √M.paired_integrals_eq_diagonal)) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have cont_diff_at_smul_fderiv_apply : ∀ x : OnePoint K → BoundedLieFiltration M, (p : ℝ≥0) ^ e • finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) x (exists_intermediate_field_with_indep_generators p s) =
      finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun u => (p : ℝ≥0) ^ e • x u) (exists_intermediate_field_with_indep_generators p s) := fun x => by
    rw [← rectification_map p x (exists_intermediate_field_with_indep_generators p s) C e, (specialization_independent (K := K) p e s).1]
  have mab_100 : ∀ v ∈ C, ∀ᶠ R : ℕ in atTop, dist ((p : ℝ≥0) ^ e • y (exists_intermediate_field_with_indep_generators p v))
      (filtration_eq_self_of_bounded R ((p : ℝ≥0) ^ e • y (exists_intermediate_field_with_indep_generators p v))) ≤ 1 + √M.paired_integrals_eq_diagonal := fun v _ =>
          eventually_filtration_dist_le _
  obtain ⟨R, hR⟩ := ((Filter.eventually_all_finset C).2 mab_100).exists
  obtain ⟨z', hz'⟩ : ∃ z' : OnePoint K → BoundedLieFiltration M, ∀ v, z' (exists_intermediate_field_with_indep_generators p v) =
      ((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p v) ⊞₂ filtration_eq_self_of_bounded R
          ((p : ℝ≥0) ^ e • y (exists_intermediate_field_with_indep_generators p v)) :=
    ⟨Function.extend (exists_intermediate_field_with_indep_generators p) _ 0, fun v => (exists_intermediate_field_with_indep_generators p).injective.extend_apply _ _ v⟩
  have norm_kronecker_eq_mul := special_linear_intertwining p hS C (n := fun v => ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊) exists_integral_tuple_of_valuation_bounds
    (z := fun u => filtration_eq_self_of_bounded R ((p : ℝ≥0) ^ e • y u)) (z' := z')
        (fun v _ => ⟨R, weighted_atlas_transform.bounded_integral_filtration_of_element R _⟩)
    (fun v wed_100 a => uniform_test_bounds_smul_step (hy v wed_100) hq R a) (fun v _ => hz' v) s
  have nonproportional_of_distinct_unit_residues : dist (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p))
      (fun u => (p : ℝ≥0) ^ e • (w u • S.exists_compatible_valuation_family u ⊞₂ y u)) (exists_intermediate_field_with_indep_generators p s))
      (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z' (exists_intermediate_field_with_indep_generators p s)) ≤ C.card * (2 * isi_100 S.toSquareSummableGrading.coordinate_weight + (1 + √M.paired_integrals_eq_diagonal)) := by
    refine (dist_finite_modification_le p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v wed_100 => ?_).trans_eq (nsmul_eq_mul _ _)
    show dist ((p : ℝ≥0) ^ e • (w (exists_intermediate_field_with_indep_generators p v) • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p v) ⊞₂ y (exists_intermediate_field_with_indep_generators p v))) (z' (exists_intermediate_field_with_indep_generators p v)) ≤ _
    rw [hz', MetricCone.smul_metric_cone_box, ← mul_smul, hw v wed_100]
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add ?_ (hR v wed_100))
    have norm_bound_operator_action : |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ)
        - (((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) : ℝ)| ≤ 2 :=
      abs_scaled_weight_sub_le p ω e v
    rw [MetricCone.measure_lower_bound, ← norm_valuation_family S (exists_intermediate_field_with_indep_generators p v)]
    exact mul_le_mul_of_nonneg_right norm_bound_operator_action dist_nonneg
  have round : dist (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun u => filtration_eq_self_of_bounded R ((p : ℝ≥0) ^ e • y u)) (exists_intermediate_field_with_indep_generators p s))
      (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun u => (p : ℝ≥0) ^ e • y u) (exists_intermediate_field_with_indep_generators p s)) ≤
          C.card * (1 + √M.paired_integrals_eq_diagonal) := by
    refine (dist_finite_modification_le p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v wed_100 => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [dist_comm]
    exact hR v wed_100
  have mid : dist (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z' (exists_intermediate_field_with_indep_generators p s))
      (((weighted_order_sum (wt p ω e) C f g).toNat : ℝ≥0) • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (rational_map_apply f g s)) ⊞₂
        finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun u => (p : ℝ≥0) ^ e • y u) (exists_intermediate_field_with_indep_generators p s)) ≤
            C.card * (1 + √M.paired_integrals_eq_diagonal) := by
    rw [norm_kronecker_eq_mul]
    exact (uniform_pair_bounded_comparison _ _ _).trans round
  rw [cont_diff_at_smul_fderiv_apply, cont_diff_at_smul_fderiv_apply]
  exact (dist_triangle _ _ _).trans ((add_le_add nonproportional_of_distinct_unit_residues mid).trans_eq (by ring))

theorem projective_measure_action_bound : finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s) =
    projective_weight_sum_2 C ω • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s) := by
  choose f g exists_integral_tuple_of_valuation_bounds _ using fun e => exists_local_reconstruction_chart (wt p ω e) (fun v => even_two_mul _) C
  have hq : ∀ e : ℕ, ((p : ℝ≥0) ^ e) ≠ 0 := fun e =>
      pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have star := weighted_local_reconstruction p (fun l => S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p l)) (fun l => norm_valuation_family S (exists_intermediate_field_with_indep_generators p l)) C ω exists_integral_tuple_of_valuation_bounds s
  have lim := (MetricCone.continuous_pair_add.tendsto _).comp
    (star.prodMk_nhds (tendsto_const_nhds (x := finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s))))
  have small : Tendsto (fun e : ℕ => ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) *
      (C.card * (2 * isi_100 S.toSquareSummableGrading.coordinate_weight + 2 * (1 + √M.paired_integrals_eq_diagonal)))) atTop (𝓝 0) := by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp)).mul_const
      ((C.card : ℝ) * (2 * isi_100 S.toSquareSummableGrading.coordinate_weight + 2 * (1 + √M.paired_integrals_eq_diagonal)))
    rw [zero_mul] at this
    exact this.congr fun e => by simp
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small)) lim
  dsimp only [Function.comp_apply]
  rw [dist_comm, ← one_smul ℝ≥0 (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s)),
    ← one_smul ℝ≥0 (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s)), ← inv_mul_cancel₀ (hq e), mul_smul,
        mul_smul, mul_smul,
    ← MetricCone.smul_metric_cone_box, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (weighted_order_sum_smul_bound p hS C hy hw s e (exists_integral_tuple_of_valuation_bounds e)) (NNReal.coe_nonneg _)

end Ari_102.PrimeLocalAnalysis.dedekind_number_ring_condition

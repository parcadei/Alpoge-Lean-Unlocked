module

public import P.InvariantSiegelFamily_M87922
import P.HomogeneousEliminationData_M89851
import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (hol_101)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.polynomial_point_condition
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone

theorem measure_le_add_of_cover {A B B' : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : thi_100 A ≤ thi_100 B + thi_100 B' := by
  calc thi_100 A ≤ thi_100 fun ω => B ω ∨ B' ω := measureReal_mono fun ω hω => h ω hω
    _ ≤ thi_100 B + thi_100 B' := measureReal_union_le _ _

theorem reindex_inv_reindex_1 {Γ : Type} (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Z) = Z := by
  funext ω; simp [prime_power_lift_condition_reindex, Equiv.Perm.inv_def]

theorem uniformization_shear_3 {m : ℕ} [NeZero m] {E₁ E₂ : characteristic_locus → ZMod m} (h : siegel_uniformization_1 (exi_114 E₁ E₂)) (c : ℤ) :
    siegel_uniformization_1 (homogeneous_gluing_base_change E₁ E₂ c) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m := ⟨fun x => (x.1 + c * x.2, x.2),
    fun x => (x.1 - c * x.2, x.2), fun x => by simp, fun x => by simp⟩
  exact (uniform_pair_iff.1 (h.comp (uniform_fibers_of_equiv e) : siegel_uniformization_1 (exi_114 (homogeneous_gluing_base_change E₁ E₂ c) E₂))).1

theorem residue_condition_reindex_inv {s : Sc} {m : ℕ} [NeZero m] {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} {g : residue_coordinate_space}
    (h : prime_power_residue_family_condition s E (prime_power_lift_condition_reindex g V)) (hV : Loc V) : prime_power_residue_family_condition s (prime_power_lift_condition_reindex g⁻¹ E) V := by
  simpa [reindex_inv_reindex_1] using h.prime_power_lift_condition_reindex (hV.prime_power_lift_condition_reindex g) g⁻¹

theorem filtration_exceptional_set_bound {s : Sc} (blo_104 : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : characteristic_locus → ZMod m} {X Y : characteristic_locus → ℤ}
    {g : residue_coordinate_space} {v : ℤ} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (h : thi_100 (fun ω => E₁ ω ≠ derivation_residue_set _ X ω ∨ E₂ ω ≠ derivation_residue_set _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : thi_100 (fun ω => prime_power_lift_condition_reindex g (exi_114 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    prime_power_residue_family_condition s (homogeneous_gluing_base_change E₁ E₂ v) (prime_power_lift_condition_reindex g X) ∧ prime_power_residue_family_condition s E₂ (prime_power_lift_condition_reindex g Y) := by
  have h4 : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) blo_104
  have key : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4]
  have exists_uniform_lattice_bound_1 : ∀ A : characteristic_locus → Prop, (∀ ω, A ω → (E₁ ω ≠ derivation_residue_set _ X ω ∨ E₂ ω ≠ derivation_residue_set _ Y ω) ∨
      prime_power_lift_condition_reindex g (exi_114 X Y) ω ≠ (X ω + v * Y ω, Y ω)) → thi_100 A ≤ s.J⁻¹ ^ 4 := fun A hA =>
    (measure_le_add_of_cover hA).trans (by linarith)
  refine ⟨⟨uniformization_shear_3 hE v, exists_uniform_lattice_bound_1 _ fun ω hω => ?_⟩, ⟨(uniform_pair_iff.1 hE).2.1, exists_uniform_lattice_bound_1 _ fun ω hω => ?_⟩⟩
  all_goals
    by_contra hc; push Not at hc; obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    simp only [prime_power_lift_condition_reindex, exi_114, Function.comp, Prod.mk.injEq] at h3
    apply hω; simp only [homogeneous_gluing_base_change, derivation_residue_set, prime_power_lift_condition_reindex, Function.comp, h1, h2, h3.1, h3.2]
    all_goals push_cast; ring

theorem exception_bound_nonneg {C₀ : ℕ} {J ε : ℝ} {Q : TupleClosureAxioms C₀ J → Prop} (h : hol_101 ε Q) (hn : 0 < prime_measure_cutoff C₀ J) :
    0 ≤ ε := by
  obtain ⟨reduction_of_canonical_height_hypotheses, hb, -⟩ := h
  have : (0 : ℝ) < prime_measure_cutoff C₀ J := by exact_mod_cast hn
  nlinarith [(Nat.cast_nonneg reduction_of_canonical_height_hypotheses.card : (0 : ℝ) ≤ _)]

theorem uniformization_weighted_bound {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) :
    isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  simpa [isi_100] using dist_translate_scaled_sum x y 0 0

theorem abs_integral_test_sub_le_dist {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) :
    |isi_100 x - isi_100 y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_normalized_eq_abs_shift {L : Type*} [CompleteValuedLattice L] (hm : paired_integrals_eq_diagonal L = 1) (y : Mri_100 L) :
    dist y.exists_maximal_ideal_of_valuation y = |y.mul_volume_ball_le_lintegral_of_circle_average| := by
  have h := Mri_100.dist_sq_eq_base_add_coord_sq hm y.exists_maximal_ideal_of_valuation y
  rw [Mri_100.valuation_projection_idem hm, dist_self, Mri_100.filtration_invariant_eq_zero hm] at h
  rw [← Real.sqrt_sq dist_nonneg, h, ← Real.sqrt_sq_eq_abs]; ring_nf

structure NumberFieldApproximationData (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  half_le_step : η / 2 ≤ det_scaled_evaluations_eq_smul η
  abs_entry_list_prod_le : det_scaled_evaluations_eq_smul η ≤ η
  exp_le_pow_mul_exp : Real.exp (det_scaled_evaluations_eq_smul η) ≤ 1 + η
  lower_scale_ge : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : specialize_at_vanishing_parameter η l - lo η l ≤ (1 + η) * lo η l * det_scaled_evaluations_eq_smul η

theorem exists_group_factorization {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : NumberFieldApproximationData η l := by
  have hx : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have hw : det_scaled_evaluations_eq_smul η = Real.log ((1 + η / 2) / (1 - η / 4)) := rfl
  have up := Real.log_le_sub_one_of_pos hq
  have exi_145 := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div, one_sub_div (by positivity), div_le_iff₀ (by linarith), ← hw] at exi_145
  rw [div_sub_one hx.ne', le_div_iff₀ hx, ← hw] at up
  have hw0 : 0 ≤ det_scaled_evaluations_eq_smul η := by nlinarith
  refine ⟨h0, h4, by nlinarith, by nlinarith, ?_, by simp only [lo]; nlinarith,
    by simp only [lo]; nlinarith, ?_⟩
  · rw [hw, Real.exp_log hq, div_le_iff₀ hx]; nlinarith
  · simp only [specialize_at_vanishing_parameter, lo]
    nlinarith [mul_le_mul_of_nonneg_left exi_145 hl, mul_nonneg (mul_nonneg hl hw0) h0.le,
      mul_nonneg (mul_nonneg hl hw0) (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - η))]

theorem eventually_number_field_approximation : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, NumberFieldApproximationData s.weight_pairing_of_twisted_conjugacy s.lam := by
  filter_upwards [eval_threshold_atom 3, eventually_le_scale_parameter 0] with s ht hl
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have hp : 0 < s.t⁻¹ := inv_pos.2 (by linarith)
  have he : s.weight_pairing_of_twisted_conjugacy = s.t⁻¹ ^ 2 := rfl
  exact exists_group_factorization (by rw [he]; positivity) (by rw [he]; nlinarith) hl

theorem eventually_half_inv_le_sqrt_and_sqrt_le_inv : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, s.t⁻¹ / 2 ≤ √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) ∧ √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) ≤ s.t⁻¹ := by
  filter_upwards [eventually_number_field_approximation, eval_threshold_atom 3] with s w ht
  have exc_101 : 0 ≤ s.t⁻¹ := inv_nonneg.2 (by linarith)
  have he : s.weight_pairing_of_twisted_conjugacy = s.t⁻¹ ^ 2 := rfl
  constructor
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ s.t⁻¹ / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [w.half_le_step])
  · rw [← Real.sqrt_sq exc_101, ← he]; exact Real.sqrt_le_sqrt w.abs_entry_list_prod_le

theorem eventually_scaled_lower_bound : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 0 ≤ (1 + 3 / √s.t) * lo s.weight_pairing_of_twisted_conjugacy s.lam * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ∧
    (1 + 3 / √s.t) * lo s.weight_pairing_of_twisted_conjugacy s.lam * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ≤ s.lam := by
  filter_upwards [eventually_number_field_approximation, eval_threshold_atom 3] with s w ht
  have hr : 3 / √s.t ≤ 3 := div_le_self (by norm_num) (Real.one_le_sqrt.2 (by linarith))
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have he : s.weight_pairing_of_twisted_conjugacy ≤ 1 / 9 := show s.t⁻¹ ^ 2 ≤ 1 / 9 by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
  have hl : 0 ≤ s.lam := by linarith [w.lower_scale_ge, w.lo_le]
  have hlo_200 : 0 ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam := by linarith [w.lower_scale_ge]
  have hw0 : 0 ≤ det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy := by linarith [w.half_le_step, w.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.weight_pairing_of_twisted_conjugacy s.lam * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ≤ 4 * s.lam * s.weight_pairing_of_twisted_conjugacy := by
        gcongr <;> first | linarith | exact w.lo_le | exact w.abs_entry_list_prod_le
    _ ≤ s.lam := by nlinarith [mul_le_mul_of_nonneg_left he hl]

section EquivariantPeriodMap
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n j : ℕ} {lam η α : ℝ}
  (T : Tow_100 W n lam η)

theorem period_map_at_one (j : ℕ) : T.EquivariantPeriodMap j 1 = T.G (j + 1) := by
  funext E; simp [Tow_100.EquivariantPeriodMap, cone_interpolate]

theorem equivariant_period_map_filtration (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : EquivariantFiltrationAssignment (T.EquivariantPeriodMap j α) :=
  T.equivariant_intermediate_filtration j hj α hα

theorem period_map_le (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.EquivariantPeriodMap j α) (witt_lift_matrix_condition W) :=
  T.weighted_le_smul_uniform j hj α hα

theorem period_map_norm_le (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ det_scaled_evaluations_eq_smul η) {E} (hE : siegel_uniformization_1 E) :
    isi_100 (T.EquivariantPeriodMap j α E) ≤ √(n * det_scaled_evaluations_eq_smul η) := by
  have hn : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.interpolation_sq_bound j hj α hα E hE).2.1.trans (by nlinarith))

theorem prime_measure_scale_bound (hj : j ≤ n) (hw : 0 ≤ det_scaled_evaluations_eq_smul η) {E} (hE : siegel_uniformization_1 E) :
    isi_100 (T.G j E) ≤ √(n * det_scaled_evaluations_eq_smul η) := by
  have hn : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le (by nlinarith [(T.norm_sq_and_integrability j hj E hE).1])

theorem distance_to_next_period (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : siegel_uniformization_1 E) :
    dist (T.EquivariantPeriodMap j α E) (T.G (j + 1) E) = (1 - α) * √(det_scaled_evaluations_eq_smul η) := by
  rw [← Real.sqrt_sq dist_nonneg, Tow_100.EquivariantPeriodMap, (T.interpolation_sq_bound j hj α hα E hE).2.2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hα.2])]

end EquivariantPeriodMap

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.polynomial_point_condition

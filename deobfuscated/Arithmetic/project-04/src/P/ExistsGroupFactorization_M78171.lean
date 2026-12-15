module

public import P.InvariantSiegelFamily_M88393
import P.HomogeneousEliminationData_M68397
import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
open MetricCone

theorem measure_le_add_of_cover {A B B' : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : thi_100 A ≤ thi_100 B + thi_100 B' :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | B' ω}) fun ω hω => h ω hω).trans (measureReal_union_le _ _)

theorem reindex_inv_reindex_1 {Γ : Type} (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Z) = Z := by
  funext ω
  change Z (g.1.symm (g.1 ω)) = Z ω
  rw [Equiv.symm_apply_apply]

theorem uniformization_shear_3 {m : ℕ} [NeZero m] {E₁ E₂ : characteristic_locus → ZMod m} (h : siegel_uniformization_1 (exi_114 E₁ E₂)) (c : ℤ) : siegel_uniformization_1 (homogeneous_gluing_base_change E₁ E₂ c) := by
  obtain ⟨h₁, -, hi⟩ := uniform_pair_iff.1 h
  exact (Indep.finite_polynomial_system_estimate h₁ hi fun z => Equiv.addRight ((c : ZMod m) * z)).1

theorem residue_condition_reindex_inv {s : Sc} {m : ℕ} [NeZero m] {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} {g : residue_coordinate_space} (h : prime_power_residue_family_condition s E (prime_power_lift_condition_reindex g V))
    (hV : Loc V) : prime_power_residue_family_condition s (prime_power_lift_condition_reindex g⁻¹ E) V := by
  simpa only [reindex_inv_reindex_1] using h.prime_power_lift_condition_reindex (hV.prime_power_lift_condition_reindex g) g⁻¹

theorem filtration_exceptional_set_bound {s : Sc} (blo_104 : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : characteristic_locus → ZMod m} {X Y : characteristic_locus → ℤ} {g : residue_coordinate_space} {v : ℤ}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (h : thi_100 (fun ω => E₁ ω ≠ derivation_residue_set _ X ω ∨ E₂ ω ≠ derivation_residue_set _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : thi_100 (fun ω => prime_power_lift_condition_reindex g (exi_114 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    prime_power_residue_family_condition s (homogeneous_gluing_base_change E₁ E₂ v) (prime_power_lift_condition_reindex g X) ∧ prime_power_residue_family_condition s E₂ (prime_power_lift_condition_reindex g Y) := by
  have h_loc_16021 : 0 < s.J := by linarith
  have four : 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 :=
    calc 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 = 4 * s.J⁻¹ * s.J⁻¹ ^ 4 := by ring
      _ ≤ s.J * s.J⁻¹ * s.J⁻¹ ^ 4 := by gcongr
      _ = s.J⁻¹ ^ 4 := by rw [mul_inv_cancel₀ h_loc_16021.ne', one_mul]
  have key : ∀ B : characteristic_locus → Prop, (∀ ω, E₁ ω = derivation_residue_set m X ω → E₂ ω = derivation_residue_set m Y ω → prime_power_lift_condition_reindex g X ω = X ω + v * Y ω →
      prime_power_lift_condition_reindex g Y ω = Y ω → ¬ B ω) → thi_100 B ≤ s.J⁻¹ ^ 4 := fun B hB => by
    refine (measure_le_add_of_cover fun ω hω => ?_).trans ((add_le_add h hg).trans four)
    by_contra eva_108
    simp only [not_or, not_not, Prod.ext_iff] at eva_108
    exact hB ω eva_108.1.1 eva_108.1.2 eva_108.2.1 eva_108.2.2 hω
  refine ⟨⟨uniformization_shear_3 hE v, key _ fun ω h₁ h₂ h₃ _ => ?_⟩, (uniform_pair_iff.1 hE).2.1, key _ fun ω _ h₂ _ h₄ => ?_⟩
  · simp only [homogeneous_gluing_base_change, derivation_residue_set, h₁, h₂, h₃, not_not]
    push_cast
    rfl
  · simp only [derivation_residue_set, h₂, h₄, not_not]

theorem exception_bound_nonneg {C₀ : ℕ} {J ε : ℝ} {Q : TupleClosureAxioms C₀ J → Prop} (h : hol_101 ε Q) (hn : 0 < prime_measure_cutoff C₀ J) : 0 ≤ ε := by
  obtain ⟨b, hb, -⟩ := h
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hb) (by exact_mod_cast hn)

theorem uniformization_weighted_bound {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  simpa only [box_zero_eq_top, isi_100] using dist_translate_scaled_sum x y 0 0

theorem abs_integral_test_sub_le_dist {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : |isi_100 x - isi_100 y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_normalized_eq_abs_shift {L : Type*} [CompleteValuedLattice L] (hm : paired_integrals_eq_diagonal L = 1) (y : Mri_100 L) : dist y.exists_maximal_ideal_of_valuation y = |y.mul_volume_ball_le_lintegral_of_circle_average| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), Mri_100.dist_sq_eq_base_add_coord_sq hm, Mri_100.valuation_projection_idem hm, Mri_100.filtration_invariant_eq_zero hm]
  simp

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
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := HomogeneousEliminationData.abs_entry_list_prod_le (p := 7) (η := η) (l := 2) ⟨le_rfl, h0, h4, le_rfl, by norm_num⟩
  have hlo : l / 2 ≤ lo η l := by unfold lo; nlinarith
  refine ⟨h0, h4, h₁, h₂, h₃, hlo, by unfold lo; nlinarith, ?_⟩
  have hw : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith
  have hhi : specialize_at_vanishing_parameter η l = lo η l * Real.exp (det_scaled_evaluations_eq_smul η) := by
    have : 0 < 1 - η / 4 := by linarith
    have h₀ := h0.le
    rw [det_scaled_evaluations_eq_smul, Real.exp_log (by positivity), specialize_at_vanishing_parameter, lo, mul_assoc, mul_div_cancel₀ _ this.ne']
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (det_scaled_evaluations_eq_smul η) - 1 ≤ Real.exp (det_scaled_evaluations_eq_smul η) * det_scaled_evaluations_eq_smul η := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-det_scaled_evaluations_eq_smul η)) (Real.exp_pos (det_scaled_evaluations_eq_smul η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  calc specialize_at_vanishing_parameter η l - lo η l = lo η l * (Real.exp (det_scaled_evaluations_eq_smul η) - 1) := by rw [hhi]; ring
    _ ≤ lo η l * ((1 + η) * det_scaled_evaluations_eq_smul η) := by
        gcongr
        · linarith
        · exact parabolic_lie_automorphism_exp_of_nilpotent_ad.trans (by gcongr)
    _ = _ := by ring

theorem eventually_number_field_approximation : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, NumberFieldApproximationData s.weight_pairing_of_twisted_conjugacy s.lam := by
  filter_upwards [eval_threshold_atom 3, eventually_le_scale_parameter 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine exists_group_factorization (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith

theorem eventually_half_inv_le_sqrt_and_sqrt_le_inv : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, s.t⁻¹ / 2 ≤ √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) ∧ √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) ≤ s.t⁻¹ := by
  filter_upwards [eventually_number_field_approximation, eval_threshold_atom 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.weight_pairing_of_twisted_conjugacy = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.abs_entry_list_prod_le⟩⟩
  have := h.half_le_step
  rw [e] at this ⊢
  nlinarith

theorem eventually_scaled_lower_bound : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 0 ≤ (1 + 3 / √s.t) * lo s.weight_pairing_of_twisted_conjugacy s.lam * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ∧
    (1 + 3 / √s.t) * lo s.weight_pairing_of_twisted_conjugacy s.lam * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ≤ s.lam := by
  filter_upwards [eventually_number_field_approximation, eval_threshold_atom 1, eventually_le_scale_parameter 0] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam := by linarith [h.lower_scale_ge]
  have h₄ : 0 ≤ det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy := by linarith [h.half_le_step, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.weight_pairing_of_twisted_conjugacy s.lam * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.abs_entry_list_prod_le, h.small]
    _ = s.lam := by ring

section EquivariantPeriodMap
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n j : ℕ} {lam η α : ℝ} (T : Tow_100 W n lam η)

theorem period_map_at_one (j : ℕ) : T.EquivariantPeriodMap j 1 = T.G (j + 1) := by
  funext E
  simp [Tow_100.EquivariantPeriodMap, cone_interpolate]

theorem equivariant_period_map_filtration (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : EquivariantFiltrationAssignment (T.EquivariantPeriodMap j α) := T.equivariant_intermediate_filtration j hj α hα
theorem period_map_le (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.EquivariantPeriodMap j α) (witt_lift_matrix_condition W) := T.weighted_le_smul_uniform j hj α hα

theorem period_map_norm_le (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ det_scaled_evaluations_eq_smul η) {E} (hE : siegel_uniformization_1 E) :
    isi_100 (T.EquivariantPeriodMap j α E) ≤ √(n * det_scaled_evaluations_eq_smul η) := by
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.interpolation_sq_bound j hj α hα E hE).2.1.trans (by gcongr))

theorem prime_measure_scale_bound (hj : j ≤ n) (hw : 0 ≤ det_scaled_evaluations_eq_smul η) {E} (hE : siegel_uniformization_1 E) : isi_100 (T.G j E) ≤ √(n * det_scaled_evaluations_eq_smul η) :=
  Real.le_sqrt_of_sq_le ((T.norm_sq_and_integrability j hj E hE).1.trans_le (by gcongr))

theorem distance_to_next_period (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : siegel_uniformization_1 E) :
    dist (T.EquivariantPeriodMap j α E) (T.G (j + 1) E) = (1 - α) * √(det_scaled_evaluations_eq_smul η) := by
  have h := congrArg (√·) (T.interpolation_sq_bound j hj α hα E hE).2.2
  have h₁ : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  simpa only [Tow_100.EquivariantPeriodMap, Real.sqrt_sq dist_nonneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₁] using h
end EquivariantPeriodMap

end Ari_102.PrimeLocalAnalysis.polynomial_point_condition

module

public import P.PrimeIdealExtensionStep_M48617
import P.EventuallyNormSubFderivLeSecondVariabl_M36795
import P.IntegrableCharacterSum_M63145

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility
open MetricCone FiniteWeights_9
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ} {η l : ℝ}

theorem interpolate_apply_1 (x y : ReductionCompatible W n) {α : ℝ} (hα : 0 ≤ α) (E : characteristic_locus → ZMod (p ^ n)) :
    cone_interpolate α (x E) (y E) = exists_iterate_close_to_constant x y α.toNNReal E := by
  lift α to ℝ≥0 using hα
  rw [cone_interpolate, exists_iterate_close_to_constant, Real.toNNReal_coe]
  rfl
theorem first_iterate_eq_joint_value (x y : ReductionCompatible W n) : exists_iterate_close_to_constant x y 1 = y := funext fun E => by simp [exists_iterate_close_to_constant]

theorem geodesic_functional_estimate {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : ∃ E' : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (exi_114 E E') :=
  let ⟨E', u, ind⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n)) hE.1
  ⟨E', uniform_pair_iff.2 ⟨hE, u, ind.symm⟩⟩

variable [W.IsDense] {D : CommonMeasureFamily W}
theorem zero_filtration_integrable (D : CommonMeasureFamily W) (hp : 3 ≤ p) : filtration_integrability_condition (0 : W.M.F) := by
  obtain ⟨E, -, -, hE, -⟩ := finsupp_dual_coordinate_relation (Empty → ZMod p) ∅
  simpa [prime_power_fiber_scaling_finset_sum] using D.integrable_character_sum hp (E := fun α ω => E ω α) hE (fun _ => 0) fun α => α.elim

theorem squared_norm_gluing_identity {x y : ReductionCompatible W n} (hx : EquivariantFiltrationAssignment x) (hy : Eqv y) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (s : ℤ) : isi_100 (x (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ y E₂) ^ 2 = isi_100 (x E₁) ^ 2 + isi_100 (y E₂) ^ 2 := by
  obtain ⟨u₁, finite_index_system_data, ind⟩ := uniform_pair_iff.1 (uniformization_shear_3 hE s)
  rw [norm_add_sq_1, bilinear_form_eq_zero_of_indep ind (hx.preserved_under_nonneg_shift _ u₁) (hx.eqv.exists_base_coordinates_of_galois_stable_line u₁) (hy.exists_base_coordinates_of_galois_stable_line finite_index_system_data),
    norm_eq_of_equivalent_events hx.eqv u₁ (uniform_pair_iff.1 hE).1, mul_zero, add_zero]

variable (T : SubobjectIntervalQuotient D n η l) {j : ℕ}

theorem filtration_integrable_of_uniformization (hp : 3 ≤ p) (hj : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : filtration_integrability_condition (T.G j E) := by
  obtain _ | j := j
  · exact T.residue_sum_zero_index E ▸ zero_filtration_integrable D hp
  · obtain ⟨E', hle_121⟩ := geodesic_functional_estimate hE
    exact first_iterate_eq_joint_value (T.G j) (T.G (j + 1)) ▸ (T.integrable_character_sum j hj 1 le_rfl E E' hle_121).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem interpolation_sq_bound (h : HomogeneousEliminationData p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    filtration_integrability_condition (cone_interpolate α (T.G j E) (T.G (j + 1) E)) ∧ isi_100 (cone_interpolate α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * det_scaled_evaluations_eq_smul η ∧
      dist (cone_interpolate α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * det_scaled_evaluations_eq_smul η := by
  have le : α.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hα.2
  have w₀ : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [h.abs_entry_list_prod_le.1, h.eta_pos]
  obtain ⟨E', hle_121⟩ := geodesic_functional_estimate hE
  have self := T.bilinear_form_iterates j hj _ le _ le E hE
  have top := T.bilinear_form_iterates j hj _ le 1 le_rfl E hE
  rw [pairing_self_eq_norm_sq, Real.coe_toNNReal _ hα.1] at self
  rw [first_iterate_eq_joint_value, Real.coe_toNNReal _ hα.1, NNReal.coe_one] at top
  rw [interpolate_apply_1 _ _ hα.1, dist_sq_eq_symm_integral, self, top, (T.pairing_eq_index_mul (j + 1) hj E hE).2]
  refine ⟨(T.integrable_character_sum j hj _ le E E' hle_121).1, mul_le_mul_of_nonneg_right ?_ w₀, ?_⟩
  · nlinarith [hα.1, hα.2]
  · push_cast
    ring

variable {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
include hE

omit [W.IsDense] in
theorem reduction_comparison_of_cases (hp : 7 ≤ p) {r : ReductionCompatible W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) x 6
    mem_polar_cone_1 u ∧ mat_100 W (nonnegative_scale_1 η l) u = T.q j (homogeneous_gluing_base_change E₁ E₂ 6) ⊞₂ nonnegative_scale_3 η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : characteristic_locus → Δ) (y : Fin 3 → W.M.F), Indep (exi_114 E₁ E₂) Z → (∀ v, bou_100 Z (y v)) →
      int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) y 6 := by
  intro x u
  have shift : reduction_relation r (T.G j) := by
    rcases hr with rfl | rfl
    exacts [T.add_prime_mul_boxplus_up j hj, T.uniformization_compatibility j hj]
  have label : ∀ v, scaled_pair_sum (ReductionCompatible.mul l.toNNReal r) (ReductionCompatible.mul l.toNNReal (T.G j)) E₁ E₂ (prime_ideal_extension_step p (polynomial_bound_by_sixth_power v)) = x v := fun v =>
    (shift.smul l.toNNReal).scaled_pair_sum_step hE _
  have log_height_ratio_le : prime_ideal_extension_step p 6 = (6 : ZMod p) := by simp [prime_ideal_extension_step]
  obtain ⟨split, preserved_under_nonneg_shift, cut⟩ := T.lift_comparison j hj r hr E₁ E₂ hE
  have hu := periodic_family_of_injective_residues label 6
  refine ⟨?_, ?_, fun Z y int_109 hy => ?_⟩
  · rwa [← marked_residues_eq_projective_residues, ← log_height_ratio_le, ← hu] at preserved_under_nonneg_shift
  · rwa [← marked_residues_eq_projective_residues, ← log_height_ratio_le, ← hu, reduction_relation.scaled_pair_sum_step (T.uniform_trace_compat j hj) hE] at cut
  · have ext := (fin_three_cast_injective_1 (small_residue_injective hp)).extend_apply y fun _ => 0
    rw [periodic_family_of_injective_residues (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), periodic_family_of_injective_residues ext]
    refine (split Z _ _ _ int_109 fun v wed_100 => ?_).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, prime_ideal_extension_step p (polynomial_bound_by_sixth_power i) = v := by simpa [filtration_data_of_injective_cast] using wed_100
    exact (ext i).symm ▸ hy i

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem homogeneous_elimination_estimate_2 (h : HomogeneousEliminationData p η l) {α : ℝ} (hα : 2 * Real.exp (det_scaled_evaluations_eq_smul η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      scale_tolerance η l • (cone_interpolate α (T.G j (homogeneous_gluing_base_change E₁ E₂ (c v))) (T.G (j + 1) (homogeneous_gluing_base_change E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * isi_100 (x v)) ^ 2 - isi_100 (int_109 p c x s) ^ 2 ≤ 2 * k * lo η l * (specialize_at_vanishing_parameter η l - lo η l)) ∧
    dist (((k : ℝ≥0) * scale_tolerance η l)⁻¹ • int_109 p c x s)
      (cone_interpolate (α - 1 / k) (T.G j (homogeneous_gluing_base_change E₁ E₂ s)) (T.G (j + 1) (homogeneous_gluing_base_change E₁ E₂ s)) ⊞₂
        cone_interpolate (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * det_scaled_evaluations_eq_smul η) / k := by
  intro x
  have k₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k₀ : (0 : ℝ) < k := by linarith
  have h_le_7469 : 0 ≤ lo η l := mul_nonneg (by linarith [h.exists_square_decomposition_of_quartic]) (by linarith [h.eta_lt_quarter])
  have h_le_2033 : lo η l ≤ specialize_at_vanishing_parameter η l := by rw [lo, specialize_at_vanishing_parameter]; nlinarith [h.eta_pos, h.exists_square_decomposition_of_quartic]
  have inv : 1 / k ≤ α := by
    refine le_trans (div_le_div_of_nonneg_right ?_ k₀.le) hα
    linarith [Real.one_le_exp (show 0 ≤ det_scaled_evaluations_eq_smul η by linarith [h.abs_entry_list_prod_le.1, h.eta_pos])]
  have inv₀ : (0 : ℝ) ≤ 1 / k := by positivity
  lift α to ℝ≥0 using inv₀.trans inv
  have le : α ≤ 1 := by exact_mod_cast hα₁
  have coe_inv : (1 / k : ℝ) = ((k : ℝ≥0)⁻¹ : ℝ≥0) := by simp
  have inv' : (k : ℝ≥0)⁻¹ ≤ α := by rwa [coe_inv, NNReal.coe_le_coe] at inv
  obtain ⟨equivariant_filtration_assignment_of_approx, -, -⟩ := T.equivariant_intermediate_filtration j hj α le
  have low := T.equivariant_filtration_of_le j hj.le
  have label : ∀ t, scaled_pair_sum (exists_iterate_close_to_constant (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (prime_ideal_extension_step p t) =
      exists_iterate_close_to_constant (T.G j) (T.G (j + 1)) α (homogeneous_gluing_base_change E₁ E₂ t) ⊞₂ T.G j E₂ := reduction_relation.scaled_pair_sum_step (T.sum_eq_of_add_prime_smul j hj α le) hE
  have hx : ∀ v, x v = scale_tolerance η l • (exists_iterate_close_to_constant (T.G j) (T.G (j + 1)) α (homogeneous_gluing_base_change E₁ E₂ (c v)) ⊞₂ T.G j E₂) := fun v => by
    simp only [x, interpolate_apply_1 _ _ α.coe_nonneg, Real.toNNReal_coe]
  obtain ⟨norm, -, mab_100⟩ := T.estimate_of_card_lower_bound j hj α le (filtration_data_of_injective_cast p c) E₁ E₂ (prime_ideal_extension_step p s) hE
    (by rw [card_one_point_triple hc, mul_comm (k : ℝ)]; exact (div_le_iff₀ k₀).1 hα)
  rw [← periodic_family_of_injective_residues (z := x) fun v => by rw [hx, label]; rfl, card_one_point_triple hc] at norm mab_100
  refine ⟨fun v => ?_, ?_⟩
  · have sta_101 : isi_100 (x v) ^ 2 = isi_100 ((lo η l).toNNReal •
        scaled_pair_sum (exists_iterate_close_to_constant (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (prime_ideal_extension_step p s)) ^ 2 := by
      rw [hx, label, gauss_valuation_smul, gauss_valuation_smul, mul_pow, mul_pow, squared_norm_gluing_identity equivariant_filtration_assignment_of_approx low.eqv hE, squared_norm_gluing_identity equivariant_filtration_assignment_of_approx low.eqv hE, scale_tolerance]
    have field_tower_derivation_property_of_uniformity : 0 ≤ 2 * k * lo η l * (specialize_at_vanishing_parameter η l - lo η l) := by have := sub_nonneg.2 h_le_2033; positivity
    rw [mul_pow, sta_101, norm]
    nlinarith [mul_le_mul_of_nonneg_left hα₁ field_tower_derivation_property_of_uniformity, pow_le_pow_left₀ h_le_7469 h_le_2033 2]
  · obtain ⟨h_arg_6068, -, -⟩ := T.equivariant_intermediate_filtration j hj (α - (k : ℝ≥0)⁻¹) (tsub_le_self.trans le)
    obtain ⟨h_arg_10552, -, above⟩ := T.equivariant_intermediate_filtration j hj (k : ℝ≥0)⁻¹ (inv'.trans le)
    have shift := reduction_relation.trans (T.sum_eq_of_add_prime_smul j hj _ (tsub_le_self.trans le)) h_arg_6068.eqv low h_arg_10552.eqv above
    rw [shift.scaled_pair_sum_step hE] at mab_100
    rwa [coe_inv, ← NNReal.coe_sub inv', interpolate_apply_1 _ _ (NNReal.coe_nonneg _), interpolate_apply_1 _ _ (NNReal.coe_nonneg _),
      Real.toNNReal_coe, Real.toNNReal_coe]

omit [W.IsDense] in
theorem dist_interpolate_le_2 (s : ℤ) : dist (int_109 p c (fun v => T.q j (homogeneous_gluing_base_change E₁ E₂ (c v)) ⊞₂ nonnegative_scale_3 η l • T.G j E₂) s)
    ((k : ℝ≥0) • (T.q j (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ nonnegative_scale_3 η l • T.G j E₂)) ≤ 7 * l * √(det_scaled_evaluations_eq_smul η) := by
  have label := reduction_relation.scaled_pair_sum_step (y := ReductionCompatible.mul (RationalSymplecticTransport η l) (T.G j)) (T.uniform_trace_compat j hj) hE
  have mab_100 := T.projective_set_estimate j hj (filtration_data_of_injective_cast p c) E₁ E₂ (prime_ideal_extension_step p s) hE ((card_one_point_triple hc).symm ▸ hk)
  dsimp only at mab_100
  rwa [← periodic_family_of_injective_residues fun v => label (c v), card_one_point_triple hc, label] at mab_100

end Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility

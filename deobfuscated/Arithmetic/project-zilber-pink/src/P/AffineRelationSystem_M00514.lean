module

public import P.ExistsRationalIntertwinerOfWeightVanis_M91245
public import P.IntCastInjectiveOfSevenLe_M09124
public import P.MatrixBoundsOfEntrywiseApprox_M14974

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
export _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures (finite_alphabet_entropy_bound independent_parameter_bound dist_add_right_le dist_smul_filtration_le exists_group_morphism_mul exists_common_residue_reindex)
export _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures (exists_uniform_witt_bound_1 bounded_filtration_map_mem bounded_and_zero_smul uniformization_weighted_bound integral_le_sqrt_log_card dist_filtration_map_le_1)
export _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures (bounded_polar_pair_condition reindex_eq_of_observable)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (indep_sum_polar_properties box_cone_and_is_closed_of_bounded_parameters polar_transform_dist_bound bounded_parameter_transform dist_local_mean_le exists_independent_subset_rank_bound)
export _root_.Ari_102.PrimeLocalAnalysis (smul_local_average exi_148 filtration_map_eq_of_mutual_observability filtration_map_independent_sum)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
export _root_.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 (H)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 ModularMeasure_3

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ Δ : Type}

namespace ModularMeasures
open _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures
section binary_value_condition_2
variable {m : ℕ} [NeZero m] {E₁ E₂ : characteristic_locus → ZMod m}

omit [NeZero m] in
theorem observable_relation_glue {Z : characteristic_locus → Δ} (h₁ : observable_relation E₁ Z) (h₂ : observable_relation E₂ Z) (s : ℤ) :
    observable_relation (homogeneous_gluing_base_change E₁ E₂ s) Z := by
  intro ω ω' h
  simp only [homogeneous_gluing_base_change, h₁ ω ω' h, h₂ ω ω' h]

theorem uniformization_shear_3 (h : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : ℤ) : siegel_uniformization_1 (exi_114 (homogeneous_gluing_base_change E₁ E₂ s) E₂) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
    { toFun := fun a => (a.1 + (s : ZMod m) * a.2, a.2)
      invFun := fun a => (a.1 - (s : ZMod m) * a.2, a.2)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv h e

omit [NeZero m] in
theorem indep_shift_pair {Z : characteristic_locus → Δ} (h : Indep (exi_114 E₁ E₂) Z) (s : ℤ) :
    Indep (exi_114 (homogeneous_gluing_base_change E₁ E₂ s) E₂) Z :=
  h.mono (observable_relation_pair_1 (observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) s) (coordinate_pair_relation _ _)) (random_variable_relation_refl Z)

omit [NeZero m] in
theorem gluing_base_change_add (V₁ V₂ : characteristic_locus → ZMod m) (s : ℤ) : homogeneous_gluing_base_change (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => homogeneous_gluing_base_change E₁ E₂ s ω + homogeneous_gluing_base_change V₁ V₂ s ω := by
  funext ω
  simp only [homogeneous_gluing_base_change]
  ring

omit [NeZero m] in
theorem gluing_reindex_base_change (g : residue_coordinate_space) (s : ℤ) : prime_power_lift_condition_reindex g (homogeneous_gluing_base_change E₁ E₂ s) = homogeneous_gluing_base_change (prime_power_lift_condition_reindex g E₁) (prime_power_lift_condition_reindex g E₂) s := rfl

end binary_value_condition_2

abbrev weighted_triple_value (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := mat_100 W θ (int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem bounded_parameter_combination {Z : characteristic_locus → Γ} (int_109 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, bou_100 Z (y v)) (θ : ℝ≥0) :
    bou_100 Z (weighted_triple_value θ y) :=
  bounded_parameter_transform int_109 (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hy 6) θ

theorem weighted_triple_invariant {Z : characteristic_locus → Γ} (int_109 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, bou_100 Z (y v))
    (θ : ℝ≥0) (g : residue_coordinate_space) : g • weighted_triple_value θ y = weighted_triple_value θ fun v => g • y v := by
  rw [weighted_triple_value, smul_local_average g ((bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hy 6).parameter_condition_of_local int_109), interpolation_action_invariant (int_cast_injective_of_seven_le hp)]

theorem dist_weighted_triple_le_sum {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, bou_100 Z (y v)) (hy' : ∀ v, bou_100 Z' (y' v)) (θ : ℝ≥0) :
    dist (weighted_triple_value θ y) (weighted_triple_value θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (dist_local_mean_le ((bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hy 6).parameter_condition_of_local int_109) ((bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hy' 6).parameter_condition_of_local hZ')
    θ).trans (dist_interpolate_int_le_sum p (int_cast_injective_of_seven_le hp) y y' 6)

theorem dist_smul_weighted_triple_le {Z : characteristic_locus → Γ} (int_109 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, bou_100 Z (y v))
    (θ : ℝ≥0) (g : residue_coordinate_space) : dist (g • weighted_triple_value θ y) (weighted_triple_value θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [weighted_triple_invariant hp int_109 hy]
  exact dist_weighted_triple_le_sum hp (int_109.prime_power_lift_condition_reindex g) int_109 (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem equivariant_filtration_assignment_and_le [NeZero p] {n : ℕ} {lam η : ℝ} {T : Tow_100 W n lam η} {j : ℕ} (hj : j < n)
    {r : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    EquivariantFiltrationAssignment r ∧ Le r (witt_lift_matrix_condition W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.filtration_assignment_equivariant j hj, T.valuation_eval_le_one j hj⟩, ⟨T.equivariant_filtration_of_le (j + 1) hj, T.g_mono_of_inseparable_residue_comparison (j + 1) hj⟩]

end ModularMeasures
open ModularMeasures

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : Tow_100 W n lam η}
theorem uniform_pair_independence (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (characteristic_locus → ZMod (p ^ n)) → W.M.F}
    (hr : r = T.f j ∨ r = T.G (j + 1)) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {Z : characteristic_locus → Δ} (hi : Indep (exi_114 E₁ E₂) Z) {y : Fin 3 → W.M.F} (hy : ∀ v, bou_100 Z (y v)) (σ : residue_coordinate_space)
    {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ lam.toNNReal • T.G j E₂
    let distinguished_filtration := mat_100 W (nonnegative_scale_1 η lam) (int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) y 6)
    let Φ := T.q j (homogeneous_gluing_base_change E₁ E₂ 6) ⊞₂ nonnegative_scale_3 η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ distinguished_filtration)) (Φ ⊞₂ distinguished_filtration) ≤
      δ + 2 * √(2 * (∑ v, isi_100 (x v) + nonnegative_scale_1 η lam * √(H (exi_114 E₁ E₂))) * isi_100 (exi_148 distinguished_filtration)) := by
  intro x distinguished_filtration Φ hδ
  obtain ⟨hN, h_loc_11894, hsplit⟩ := T.reduction_comparison_of_cases j hj r hr E₁ E₂ hE
  have hinj := int_cast_injective_of_seven_le hp
  have hG := T.equivariant_filtration_of_le j hj.le
  have fx : ∀ v, bou_100 (exi_114 E₁ E₂) (x v) := fun v =>
    exists_uniform_witt_bound_1 (bounded_and_zero_smul (((equivariant_filtration_assignment_and_le hj hr).1.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hE _)).1).mono
      (observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) _)) _)
      (bounded_and_zero_smul ((hG.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 hE).2.1).mono (coordinate_pair_relation _ _)) _)
  have transform_polynomial_pair := bounded_interpolate_at_int hinj fx 6
  have exists_map_of_commuting_action := bounded_interpolate_at_int hinj hy 6
  set w := int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) x 6 ⊞₂ int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) y 6 with hw
  have witt_linear_map : bou_100 (exi_114 (exi_114 E₁ E₂) Z) w :=
    exists_uniform_witt_bound_1 (transform_polynomial_pair.mono (observable_relation_prime_power_zero_one _ _)) (exists_map_of_commuting_action.mono (coordinate_pair_relation _ _))
  have hloc := hi.1.exi_114 hi.2.1
  obtain ⟨h_loc_7277, mem_subfield_of_algebraic_sequence, iterate_six_apply⟩ := uniform_pair_iff.1 (uniformization_shear_3 hE 6)
  have hΦ : mem_polar_cone_1 Φ := (indep_sum_polar_properties iterate_six_apply ((T.transfer_eq j hj).preserved_under_nonneg_shift _ h_loc_7277) ((T.transfer_eq j hj).eqv.exists_base_coordinates_of_galois_stable_line h_loc_7277)
    (bounded_and_zero_smul (hG.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) _)).2 ((hG.preserved_under_nonneg_shift _ mem_subfield_of_algebraic_sequence).smul _)
  have hcb := polar_transform_dist_bound hE hi transform_polynomial_pair exists_map_of_commuting_action (nonnegative_scale_1 η lam) hN (h_loc_11894 ▸ hΦ)
  rw [h_loc_11894] at hcb
  have hε := (le_abs_self _).trans (Real.abs_le_sqrt (hcb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (filtration_bound_le_sum p hinj x 6) le_rfl) zero_le_two)
    (matrix_norm_nonneg _))))
  set bounded_weighted_family_estimate := mat_100 W (nonnegative_scale_1 η lam) w with h_loc_8932
  have hσ : dist (σ • bounded_weighted_family_estimate) bounded_weighted_family_estimate ≤ δ := by
    rw [h_loc_8932, smul_local_average σ (witt_linear_map.parameter_condition_of_local hloc)]
    refine (dist_local_mean_le ((witt_linear_map.smul σ).parameter_condition_of_local (hloc.prime_power_lift_condition_reindex σ)) (witt_linear_map.parameter_condition_of_local hloc) _).trans ?_
    rw [hw, ← hsplit Z y hi hy, interpolation_action_invariant hinj]
    exact (dist_interpolate_int_le_sum p hinj _ _ 6).trans hδ
  have h4 := dist_triangle4 (σ • (Φ ⊞₂ distinguished_filtration)) (σ • bounded_weighted_family_estimate) bounded_weighted_family_estimate (Φ ⊞₂ distinguished_filtration)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ distinguished_filtration)] at h4
  linarith

namespace ModularMeasures
open _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures
structure AffineRelationSystem (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  node_value_nonneg : 0 ≤ lam
  cyclotomic_valuation_at_index : 0 ≤ η
  error_le_inv_two_pow : η ≤ 1
  exists_uniform_approximation_exponent : finite_alphabet_entropy_bound (ZMod m) τ κ
  exists_monic_annihilator_of_commute : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace AffineRelationSystem
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : AffineRelationSystem m lam η τ κ ℓ)
include h
theorem coe_lambda_to_nnreal : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.node_value_nonneg

theorem coe_weight_eq : (nonnegative_scale_1 η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.node_value_nonneg (by linarith [h.error_le_inv_two_pow]))

theorem coe_nonnegative_scale : (nonnegative_scale_3 η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.node_value_nonneg (by linarith [h.cyclotomic_valuation_at_index]))

theorem kappa_nonneg : 0 ≤ κ := le_trans (by positivity) h.exists_uniform_approximation_exponent.2

theorem exp_factor_le_scale_sq : (nonnegative_scale_3 η lam : ℝ) ≤ 2 * lam := by
  rw [h.coe_nonnegative_scale]; nlinarith [h.node_value_nonneg, h.error_le_inv_two_pow]

theorem automorphic_norm_le : (nonnegative_scale_1 η lam : ℝ) ≤ 2 * lam := by
  rw [h.coe_weight_eq]; nlinarith [h.node_value_nonneg, h.cyclotomic_valuation_at_index]

theorem scale_add_eq_three_mul : nonnegative_scale_1 η lam + nonnegative_scale_3 η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.coe_weight_eq, h.coe_nonnegative_scale, h.coe_lambda_to_nnreal]; ring)

end AffineRelationSystem

variable {τ κ ℓ : ℝ} (ok : AffineRelationSystem (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem independence_of_uniformization {r : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : characteristic_locus → ZMod (p ^ n)} (hA : siegel_uniformization_1 (exi_114 A₁ A₂)) {Z : characteristic_locus → Δ}
    (hi : Indep (exi_114 A₁ A₂) Z) (hD : siegel_uniformization_1 D) (analytic_continuity_21 : observable_relation D Z) {c : Fin 3 → W.M.F}
    (hc : ∀ v, bou_100 Z (c v)) (σ : residue_coordinate_space) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ c v))
      (lam.toNNReal • r (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ c v) ≤ δ)
    {distinguished_filtration : W.M.F} (uniform_points_of_torsion_orbit_sum : distinguished_filtration = weighted_triple_value (nonnegative_scale_1 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : isi_100 (exi_148 distinguished_filtration) ≤ π) :
    dist (σ • ((T.q j (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ nonnegative_scale_3 η lam • T.G j A₂) ⊞₂ distinguished_filtration))
      ((T.q j (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ nonnegative_scale_3 η lam • T.G j A₂) ⊞₂ distinguished_filtration) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  have hG := T.equivariant_filtration_of_le j hj.le
  have hrn := equivariant_filtration_assignment_and_le hj hr
  have specialize_bivariate_coeffs_2 := bounded_and_zero_smul ((hG.eqv.exists_base_coordinates_of_galois_stable_line hD).mono analytic_continuity_21) lam.toNNReal
  have key := uniform_pair_independence (δ := 3 * δ) hp hj hr hA hi (fun v => exists_uniform_witt_bound_1 (hc v) specialize_bivariate_coeffs_2) σ
  dsimp only at key
  subst uniform_points_of_torsion_orbit_sum
  have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.exists_monic_annihilator_of_commute
  have hsum : ∀ a : ℝ, ∑ _v : Fin 3, a = 3 * a := fun a => by simp
  obtain ⟨-, eval_det_mul_det_mem, -⟩ := uniform_pair_iff.1 hA
  refine (key ((Finset.sum_le_sum fun v _ => ?_).trans (hsum δ).le)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two))
  · obtain ⟨h_loc_24651, -, h_loc_760⟩ := uniform_pair_iff.1 (uniformization_shear_3 hA (polynomial_bound_by_sixth_power v))
    rw [independent_parameter_bound h_loc_760 (indep_shift_pair hi _) ((hrn.1.preserved_under_nonneg_shift _ h_loc_24651).smul _) (bounded_and_zero_smul (hrn.1.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) _)
      ((hG.preserved_under_nonneg_shift _ eval_det_mul_det_mem).smul _) (bounded_and_zero_smul (hG.eqv.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem) _) (hc v) specialize_bivariate_coeffs_2, smul_box_add]
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [← smul_metric_cone_box, smul_comm σ lam.toNNReal (T.G j A₂ ⊞₂ T.G j D), flat, dist_self, zero_add]
    exact move v
  have hnx : ∀ L E, siegel_uniformization_1 L → siegel_uniformization_1 E →
      isi_100 (lam.toNNReal • r L ⊞₂ lam.toNNReal • T.G j E) ≤ 2 * lam * ℓ := fun L E h_loc_24651 successor_subspace => by
    have a1 := mul_le_mul_of_nonneg_left ((integral_le_sqrt_log_card hrn.1 hrn.2 h_loc_24651).trans ok.exists_monic_annihilator_of_commute) ok.node_value_nonneg
    have a2 := mul_le_mul_of_nonneg_left ((integral_le_sqrt_log_card hG (T.g_mono_of_inseparable_residue_comparison j hj.le) successor_subspace).trans ok.exists_monic_annihilator_of_commute)
      ok.node_value_nonneg
    refine (uniformization_weighted_bound _ _).trans ?_
    rw [gauss_valuation_smul, gauss_valuation_smul, ok.coe_lambda_to_nnreal]
    linarith
  have hS := (Finset.sum_le_sum fun (v : Fin 3) _ =>
    hnx _ _ (uniform_pair_iff.1 (uniformization_shear_3 hA (polynomial_bound_by_sixth_power v))).1 eval_det_mul_det_mem).trans (hsum _).le
  have hc0 : (Fintype.card (ZMod (p ^ n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hH : √(H (exi_114 A₁ A₂)) ≤ 3 / 2 * ℓ := Real.sqrt_le_iff.2 ⟨by linarith, by
    rw [siegel_uniformization_1.H hA, Fintype.card_prod, Nat.cast_mul, Real.log_mul hc0 hc0]
    nlinarith [(Real.sqrt_le_iff.1 ok.exists_monic_annihilator_of_commute).2]⟩
  have hθ := mul_le_mul ok.automorphic_norm_le hH (Real.sqrt_nonneg _) (by linarith [ok.node_value_nonneg])
  have uniformizer_ne_zero_1 := (matrix_norm_nonneg _).trans hπ
  have h_loc_102 := mul_le_mul (add_le_add hS hθ) hπ (matrix_norm_nonneg _) (by nlinarith [ok.node_value_nonneg])
  nlinarith [ok.node_value_nonneg, mul_nonneg (mul_nonneg ok.node_value_nonneg hℓ) uniformizer_ne_zero_1]

theorem observable_triple_relation {r : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : characteristic_locus → ZMod (p ^ n)} {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hD : siegel_uniformization_1 D) (analytic_continuity_21 : observable_relation D Z)
    (h_le_6061 : observable_relation V Z) {c : Fin 3 → W.M.F} (hc : ∀ v, bou_100 Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, siegel_uniformization_1 L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + homogeneous_gluing_base_change V D (polynomial_bound_by_sixth_power v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v)
        ≤ δ)
    {distinguished_filtration : W.M.F} (uniform_points_of_torsion_orbit_sum : distinguished_filtration = weighted_triple_value (nonnegative_scale_1 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : isi_100 (exi_148 distinguished_filtration) ≤ π) {C : characteristic_locus → Γ} (hC : observable_relation C Z) {f : Γ → ZMod (p ^ n)}
    (hf : thi_100 (fun ω => homogeneous_gluing_base_change V D 6 ω ≠ f (C ω)) ≤ τ) :
    finite_group_approximation_condition (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (filtration_level_condition_bounded_filtration_map C distinguished_filtration) := by
  have hG := T.equivariant_filtration_of_le j hj.le
  have h_loc_10654 := T.transfer_eq j hj
  obtain ⟨A, h_loc_504, h_le_1240⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n) × ZMod (p ^ n)) int_109
  set A₁ := fun ω => (A ω).1
  set A₂ := fun ω => (A ω).2
  have hA : siegel_uniformization_1 (exi_114 A₁ A₂) := h_loc_504
  have hi : Indep (exi_114 A₁ A₂) Z := h_le_1240
  obtain ⟨σ, h₁, h₂, h_loc_12784⟩ := exists_common_residue_reindex hA hi h_le_6061 analytic_continuity_21
  have hL : ∀ s, prime_power_lift_condition_reindex σ (homogeneous_gluing_base_change A₁ A₂ s) = fun ω => homogeneous_gluing_base_change A₁ A₂ s ω + homogeneous_gluing_base_change V D s ω := fun s => by
    rw [gluing_reindex_base_change, h₁, h₂, gluing_base_change_add]
  have specialize_bivariate_coeffs_2 := bounded_and_zero_smul ((hG.eqv.exists_base_coordinates_of_galois_stable_line hD).mono analytic_continuity_21) lam.toNNReal
  have h_loc_19872 : bou_100 Z distinguished_filtration := uniform_points_of_torsion_orbit_sum ▸ bounded_parameter_combination hp int_109 (fun v => exists_uniform_witt_bound_1 (hc v) specialize_bivariate_coeffs_2) _
  obtain ⟨-, h_loc_22076, -⟩ := uniform_pair_iff.1 hA
  have flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D := by
    rw [smul_box_add, hG.eqv σ A₂ h_loc_22076, hG.eqv σ D hD, h₂, reindex_eq_of_observable h_loc_12784 analytic_continuity_21]
    exact T.le_refl_1 j hj.le A₂ D (uniform_pair_iff.2 ⟨h_loc_22076, hD, hi.mono (coordinate_pair_relation _ _) analytic_continuity_21⟩)
  have hW := independence_of_uniformization ok hp hj hr hA hi hD analytic_continuity_21 hc σ flat (fun v => by
    obtain ⟨h_loc_24651, -, -⟩ := uniform_pair_iff.1 (uniformization_shear_3 hA (polynomial_bound_by_sixth_power v))
    rw [smul_box_add, smul_comm σ lam.toNNReal, (equivariant_filtration_assignment_and_le hj hr).1.eqv σ _ h_loc_24651, hL, hc v σ h_loc_12784]
    exact move v _ h_loc_24651 ((indep_shift_pair hi _).mono (observable_relation_prime_power_zero_one _ _) (random_variable_relation_refl Z))) uniform_points_of_torsion_orbit_sum hπ
  obtain ⟨h_loc_7277, mem_subfield_of_algebraic_sequence, iterate_six_apply⟩ := uniform_pair_iff.1 (uniformization_shear_3 hA 6)
  have iZ := (indep_shift_pair hi 6).mono (observable_relation_prime_power_zero_one _ _) (random_variable_relation_refl Z)
  have definable_iterate_growth_bounds := observable_relation_glue h_le_6061 analytic_continuity_21 6
  set P := exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) Z
  have semiring_polynomial : observable_relation (prime_power_lift_condition_reindex σ P) P ∧ observable_relation P (prime_power_lift_condition_reindex σ P) := by
    change observable_relation (exi_114 (prime_power_lift_condition_reindex σ (homogeneous_gluing_base_change A₁ A₂ 6)) (prime_power_lift_condition_reindex σ Z)) P ∧
      observable_relation P (exi_114 (prime_power_lift_condition_reindex σ (homogeneous_gluing_base_change A₁ A₂ 6)) (prime_power_lift_condition_reindex σ Z))
    rw [hL, h_loc_12784]
    refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> simp only [P, exi_114, Prod.mk.injEq] at e ⊢
    · rw [e.1, definable_iterate_growth_bounds ω ω' e.2]; exact ⟨rfl, e.2⟩
    · rw [definable_iterate_growth_bounds ω ω' e.2] at e; exact ⟨add_right_cancel e.1, e.2⟩
  have h_loc_19032 := (dist_smul_filtration_le semiring_polynomial.1 semiring_polynomial.2 _).trans hW
  have homogeneous_component_eq_self_1 : filtration_level_condition_bounded_filtration_map Z distinguished_filtration = distinguished_filtration := pro_108 ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2) h_loc_19872
  rw [bounded_polar_pair_condition iterate_six_apply (indep_shift_pair hi 6) (random_variable_relation_refl Z) (h_loc_10654.preserved_under_nonneg_shift _ h_loc_7277) (h_loc_10654.eqv.exists_base_coordinates_of_galois_stable_line h_loc_7277)
    ((hG.preserved_under_nonneg_shift _ mem_subfield_of_algebraic_sequence).smul _) (bounded_and_zero_smul (hG.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) _) h_loc_19872, homogeneous_component_eq_self_1, smul_box_add,
    h_loc_10654.eqv σ _ h_loc_7277, hL, h_loc_19872 σ h_loc_12784] at h_loc_19032
  obtain ⟨τ', e₁, e₂⟩ :=
    exists_group_morphism_mul (f := fun ω => f (C ω)) h_loc_7277 iZ fun ω ω' e => congrArg f (hC ω ω' e)
  have u1 : siegel_uniformization_1 fun ω => homogeneous_gluing_base_change A₁ A₂ 6 ω + f (C ω) := e₁ ▸ h_loc_7277.prime_power_lift_condition_reindex τ'
  have ist_101 : Indep (fun ω => homogeneous_gluing_base_change A₁ A₂ 6 ω + f (C ω)) Z := by
    have := iZ.prime_power_lift_condition_reindex τ'; rwa [e₁, e₂] at this
  have h_loc_11946 := ok.exists_uniform_approximation_exponent.uniformized_family_estimate h_loc_10654.eqv (T.conjugate_diagonal_quadratic_le j hj) (hL 6 ▸ h_loc_7277.prime_power_lift_condition_reindex σ) u1
    (by simpa only [ne_eq, add_right_inj] using hf)
  refine dist_of_independent_shift h_loc_10654.eqv (bounded_filtration_map_mem C distinguished_filtration) h_loc_7277 (iZ.mono (random_variable_relation_refl _) hC) ?_
  rw [← filtration_map_independent_sum ist_101 hC (h_loc_10654.preserved_under_nonneg_shift _ u1) (h_loc_10654.eqv.exists_base_coordinates_of_galois_stable_line u1) h_loc_19872,
    ← filtration_map_independent_sum iZ hC (h_loc_10654.preserved_under_nonneg_shift _ h_loc_7277) (h_loc_10654.eqv.exists_base_coordinates_of_galois_stable_line h_loc_7277) h_loc_19872,
    filtration_map_eq_of_mutual_observability (Z' := exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) C) (fun ω ω' e => by
      simp only [exi_114, Prod.mk.injEq] at e ⊢; exact ⟨by rw [e.1, e.2], e.2⟩) (fun ω ω' e => by
      simp only [exi_114, Prod.mk.injEq] at e ⊢; obtain ⟨e1, e2⟩ := e; rw [e2] at e1
      exact ⟨add_right_cancel e1, e2⟩)]
  refine (dist_filtration_map_le_1 _ _ _).trans ((dist_triangle _ (T.q j (fun ω => homogeneous_gluing_base_change A₁ A₂ 6 ω + homogeneous_gluing_base_change V D 6 ω) ⊞₂ distinguished_filtration)
    _).trans ?_)
  have := (dist_add_right_le _ _ distinguished_filtration).trans h_loc_11946
  rw [dist_comm] at this
  nlinarith [ok.exp_factor_le_scale_sq, ok.kappa_nonneg]

end ModularMeasures
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis

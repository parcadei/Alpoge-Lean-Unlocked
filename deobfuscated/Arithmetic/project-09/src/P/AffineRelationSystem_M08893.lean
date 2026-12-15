module

public import P.ExistsRationalIntertwinerOfWeightVanis_M45816
public import P.IntCastInjectiveOfSevenLe_M04225
public import P.MatrixBoundsOfEntrywiseApprox_M14974

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone ModularMeasure_3

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ Δ : Type}

namespace ModularMeasures
section binary_value_condition_2
variable {m : ℕ} [NeZero m] {E₁ E₂ : characteristic_locus → ZMod m}
omit [NeZero m] in
theorem observable_relation_glue {Z : characteristic_locus → Δ} (h₁ : observable_relation E₁ Z) (h₂ : observable_relation E₂ Z) (s : ℤ) : observable_relation (homogeneous_gluing_base_change E₁ E₂ s) Z :=
  fun ω ω' e => by rw [homogeneous_gluing_base_change, homogeneous_gluing_base_change, h₁ ω ω' e, h₂ ω ω' e]
theorem uniformization_shear_3 (h : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : ℤ) : siegel_uniformization_1 (exi_114 (homogeneous_gluing_base_change E₁ E₂ s) E₂) := by
  obtain ⟨u₁, finite_index_system_data, i⟩ := uniform_pair_iff.1 h
  obtain ⟨u, i'⟩ := shift (f := fun ω => (s : ZMod m) * E₂ ω) u₁ i fun _ _ e => congrArg _ e
  exact uniformization_of_pair_transform u finite_index_system_data i'
omit [NeZero m] in
theorem indep_shift_pair {Z : characteristic_locus → Δ} (h : Indep (exi_114 E₁ E₂) Z) (s : ℤ) : Indep (exi_114 (homogeneous_gluing_base_change E₁ E₂ s) E₂) Z :=
  indep_of_observable_left h (observable_relation_pair_1 (observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) s) (coordinate_pair_relation _ _))
omit [NeZero m] in
theorem gluing_base_change_add (V₁ V₂ : characteristic_locus → ZMod m) (s : ℤ) : homogeneous_gluing_base_change (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => homogeneous_gluing_base_change E₁ E₂ s ω + homogeneous_gluing_base_change V₁ V₂ s ω := funext fun ω => by simp only [homogeneous_gluing_base_change]; ring
omit [NeZero m] in
theorem gluing_reindex_base_change (g : residue_coordinate_space) (s : ℤ) : prime_power_lift_condition_reindex g (homogeneous_gluing_base_change E₁ E₂ s) = homogeneous_gluing_base_change (prime_power_lift_condition_reindex g E₁) (prime_power_lift_condition_reindex g E₂) s := rfl
end binary_value_condition_2

abbrev weighted_triple_value (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := mat_100 W θ (int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem bounded_parameter_combination {Z : characteristic_locus → Γ} (int_109 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, bou_100 Z (y v)) (θ : ℝ≥0) :
    bou_100 Z (weighted_triple_value θ y) := bounded_parameter_transform int_109 (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hy 6) θ
theorem weighted_triple_invariant {Z : characteristic_locus → Γ} (int_109 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, bou_100 Z (y v)) (θ : ℝ≥0) (g : residue_coordinate_space) :
    g • weighted_triple_value θ y = weighted_triple_value θ fun v => g • y v := by
  rw [smul_local_average g ((bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hy 6).parameter_condition_of_local int_109), interpolation_action_invariant (int_cast_injective_of_seven_le hp)]
theorem dist_weighted_triple_le_sum {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, bou_100 Z (y v)) (hy' : ∀ v, bou_100 Z' (y' v)) (θ : ℝ≥0) :
    dist (weighted_triple_value θ y) (weighted_triple_value θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (dist_local_mean_le ((bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hy 6).parameter_condition_of_local int_109) ((bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hy' 6).parameter_condition_of_local hZ') θ).trans
    (dist_interpolate_int_le_sum p (int_cast_injective_of_seven_le hp) y y' 6)
theorem dist_smul_weighted_triple_le {Z : characteristic_locus → Γ} (int_109 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, bou_100 Z (y v)) (θ : ℝ≥0) (g : residue_coordinate_space) :
    dist (g • weighted_triple_value θ y) (weighted_triple_value θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [weighted_triple_invariant hp int_109 hy]
  exact dist_weighted_triple_le_sum hp (int_109.prime_power_lift_condition_reindex g) int_109 (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem equivariant_filtration_assignment_and_le [NeZero p] {n : ℕ} {lam η : ℝ} {T : Tow_100 W n lam η} {j : ℕ} (hj : j < n)
    {r : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) : EquivariantFiltrationAssignment r ∧ Le r (witt_lift_matrix_condition W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.filtration_assignment_equivariant j hj, T.valuation_eval_le_one j hj⟩, ⟨T.equivariant_filtration_of_le _ hj, T.g_mono_of_inseparable_residue_comparison _ hj⟩]
end ModularMeasures
open ModularMeasures

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : Tow_100 W n lam η}
theorem uniform_pair_independence (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {Z : characteristic_locus → Δ} (hi : Indep (exi_114 E₁ E₂) Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, bou_100 Z (y v)) (σ : residue_coordinate_space) {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ lam.toNNReal • T.G j E₂
    let distinguished_filtration := mat_100 W (nonnegative_scale_1 η lam) (int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) y 6)
    let Φ := T.q j (homogeneous_gluing_base_change E₁ E₂ 6) ⊞₂ nonnegative_scale_3 η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ distinguished_filtration)) (Φ ⊞₂ distinguished_filtration) ≤
      δ + 2 * √(2 * (∑ v, isi_100 (x v) + nonnegative_scale_1 η lam * √(H (exi_114 E₁ E₂))) * isi_100 (exi_148 distinguished_filtration)) := by
  intro x distinguished_filtration Φ hδ
  obtain ⟨nu, exists_base_change_locus, add⟩ := T.reduction_comparison_of_cases j hj r hr E₁ E₂ hE
  have h_loc_20767 := (uniform_pair_iff.1 hE).2.1
  have evaluate_relation_family : bou_100 E₂ (T.G j E₂) := (T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line h_loc_20767
  have fx : ∀ v, bou_100 (exi_114 E₁ E₂) (x v) := fun v => exists_uniform_witt_bound_1
    (bounded_and_zero_smul (((equivariant_filtration_assignment_and_le hj hr).1.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hE _)).1).mono
      (observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) _)) _) (bounded_and_zero_smul (evaluate_relation_family.mono (coordinate_pair_relation _ _)) _)
  obtain ⟨h_loc_24651, -, iL⟩ := uniform_pair_iff.1 (uniformization_shear_3 hE 6)
  have global_measure_bound : mem_polar_cone_1 Φ := (indep_sum_polar_properties iL ((T.transfer_eq j hj).preserved_under_nonneg_shift _ h_loc_24651) ((T.transfer_eq j hj).eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) (bounded_and_zero_smul evaluate_relation_family _)).2
    (((T.equivariant_filtration_of_le j hj.le).preserved_under_nonneg_shift _ h_loc_20767).smul _)
  have move := (dist_smul_weighted_triple_le hp (hE.1.exi_114 hi.2.1) (y := fun v => x v ⊞₂ y v)
    (fun v => exists_uniform_witt_bound_1 ((fx v).mono (observable_relation_prime_power_zero_one _ _)) ((hy v).mono (coordinate_pair_relation _ _))) (nonnegative_scale_1 η lam) σ).trans hδ
  have mab_100 := polar_transform_dist_bound hE hi (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) fx 6) (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hy 6) (nonnegative_scale_1 η lam) nu (exists_base_change_locus ▸ global_measure_bound)
  rw [← add Z y hi hy, exists_base_change_locus] at mab_100
  set w := weighted_triple_value (nonnegative_scale_1 η lam) fun v => x v ⊞₂ y v
  have valuation_aeval_lt_one_iff_specialize : dist w (Φ ⊞₂ distinguished_filtration) ≤ √(2 * (∑ v, isi_100 (x v) + nonnegative_scale_1 η lam * √(H (exi_114 E₁ E₂))) * isi_100 (exi_148 distinguished_filtration)) := by
    refine Real.le_sqrt_of_sq_le (mab_100.trans ?_)
    gcongr
    exacts [matrix_norm_nonneg _, filtration_bound_le_sum p (int_cast_injective_of_seven_le hp) x 6]
  have exi_200 := dist_triangle4 (σ • (Φ ⊞₂ distinguished_filtration)) (σ • w) w (Φ ⊞₂ distinguished_filtration)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ distinguished_filtration) w] at exi_200
  linarith

namespace ModularMeasures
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
theorem exp_factor_le_scale_sq : (nonnegative_scale_3 η lam : ℝ) ≤ 2 * lam := by rw [h.coe_nonnegative_scale]; nlinarith [h.node_value_nonneg, h.error_le_inv_two_pow]
theorem automorphic_norm_le : (nonnegative_scale_1 η lam : ℝ) ≤ 2 * lam := by rw [h.coe_weight_eq]; nlinarith [h.node_value_nonneg, h.cyclotomic_valuation_at_index]
theorem scale_add_eq_three_mul : nonnegative_scale_1 η lam + nonnegative_scale_3 η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.coe_weight_eq, h.coe_nonnegative_scale, h.coe_lambda_to_nnreal]; ring)
end AffineRelationSystem

variable {τ κ ℓ : ℝ} (ok : AffineRelationSystem (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem independence_of_uniformization {r : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : characteristic_locus → ZMod (p ^ n)} (hA : siegel_uniformization_1 (exi_114 A₁ A₂)) {Z : characteristic_locus → Δ} (hi : Indep (exi_114 A₁ A₂) Z) (hD : siegel_uniformization_1 D)
    (analytic_continuity_21 : observable_relation D Z) {c : Fin 3 → W.M.F} (hc : ∀ v, bou_100 Z (c v)) (σ : residue_coordinate_space) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ c v))
      (lam.toNNReal • r (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ c v) ≤ δ)
    {distinguished_filtration : W.M.F} (uniform_points_of_torsion_orbit_sum : distinguished_filtration = weighted_triple_value (nonnegative_scale_1 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : isi_100 (exi_148 distinguished_filtration) ≤ π) :
    dist (σ • ((T.q j (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ nonnegative_scale_3 η lam • T.G j A₂) ⊞₂ distinguished_filtration))
      ((T.q j (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ nonnegative_scale_3 η lam • T.G j A₂) ⊞₂ distinguished_filtration) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  subst uniform_points_of_torsion_orbit_sum
  have hG := T.equivariant_filtration_of_le j hj.le
  obtain ⟨hr₁, hr₂⟩ := equivariant_filtration_assignment_and_le hj hr
  have h_loc_22076 := (uniform_pair_iff.1 hA).2.1
  have specialize_bivariate_coeffs_2 : bou_100 Z (lam.toNNReal • T.G j D) := bounded_and_zero_smul ((hG.eqv.exists_base_coordinates_of_galois_stable_line hD).mono analytic_continuity_21) _
  refine (uniform_pair_independence hp hj hr hA hi (fun v => exists_uniform_witt_bound_1 (hc v) specialize_bivariate_coeffs_2) σ (δ := 3 * δ) ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp)
    obtain ⟨h_loc_24651, -, iL⟩ := uniform_pair_iff.1 (uniformization_shear_3 hA (polynomial_bound_by_sixth_power v))
    rw [independent_parameter_bound iL (indep_shift_pair hi _) ((hr₁.preserved_under_nonneg_shift _ h_loc_24651).smul _) (bounded_and_zero_smul (hr₁.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) _) ((hG.preserved_under_nonneg_shift _ h_loc_22076).smul _)
      (bounded_and_zero_smul (hG.eqv.exists_base_coordinates_of_galois_stable_line h_loc_22076) _) (hc v) specialize_bivariate_coeffs_2, smul_box_add, ← smul_metric_cone_box, smul_comm σ, flat]
    exact (uniform_pair_bounded_comparison _ _ _).trans (move v)
  · have h0 := ok.node_value_nonneg
    have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.exists_monic_annihilator_of_commute
    have scaled_pair_sum : ∀ v : Fin 3, isi_100 (lam.toNNReal • r (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ lam.toNNReal • T.G j A₂) ≤ 2 * lam * ℓ :=
      fun v => by
        have h₁ := (integral_le_sqrt_log_card hr₁ hr₂ (uniform_pair_iff.1 (uniformization_shear_3 hA (polynomial_bound_by_sixth_power v))).1).trans ok.exists_monic_annihilator_of_commute
        have h₂ := (integral_le_sqrt_log_card hG (T.g_mono_of_inseparable_residue_comparison j hj.le) h_loc_22076).trans ok.exists_monic_annihilator_of_commute
        refine (uniformization_weighted_bound _ _).trans ?_
        rw [gauss_valuation_smul, gauss_valuation_smul, ok.coe_lambda_to_nnreal]
        nlinarith
    have exists_uniform_residue_bound : √(H (exi_114 A₁ A₂)) ≤ 2 * ℓ := by
      have sq := Real.sqrt_le_iff.1 ok.exists_monic_annihilator_of_commute
      rw [(uniform_pair_iff.1 hA).2.2.H, (uniform_pair_iff.1 hA).1.H, h_loc_22076.H]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq.2]⟩
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => scaled_pair_sum v
    have exists_rational_intertwiner_of_weight_vanishing := mul_le_mul ok.automorphic_norm_le exists_uniform_residue_bound (Real.sqrt_nonneg _) (by positivity)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum
    gcongr 3 * δ + 2 * √(?_)
    exact mul_le_mul (by linarith) hπ (matrix_norm_nonneg _) (by positivity)

theorem observable_triple_relation {r : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : characteristic_locus → ZMod (p ^ n)} {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hD : siegel_uniformization_1 D) (analytic_continuity_21 : observable_relation D Z) (h_le_6061 : observable_relation V Z)
    {c : Fin 3 → W.M.F} (hc : ∀ v, bou_100 Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, siegel_uniformization_1 L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + homogeneous_gluing_base_change V D (polynomial_bound_by_sixth_power v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v) ≤ δ)
    {distinguished_filtration : W.M.F} (uniform_points_of_torsion_orbit_sum : distinguished_filtration = weighted_triple_value (nonnegative_scale_1 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : isi_100 (exi_148 distinguished_filtration) ≤ π)
    {C : characteristic_locus → Γ} (hC : observable_relation C Z) {f : Γ → ZMod (p ^ n)} (hf : thi_100 (fun ω => homogeneous_gluing_base_change V D 6 ω ≠ f (C ω)) ≤ τ) :
    finite_group_approximation_condition (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (filtration_level_condition_bounded_filtration_map C distinguished_filtration) := by
  have hG := T.equivariant_filtration_of_le j hj.le
  have hq := T.transfer_eq j hj
  obtain ⟨A, hA, hi⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n) × ZMod (p ^ n)) int_109
  set A₁ : characteristic_locus → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : characteristic_locus → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : siegel_uniformization_1 (exi_114 A₁ A₂) := hA
  replace hi : Indep (exi_114 A₁ A₂) Z := hi
  obtain ⟨σ, σ₁, σ₂, h_arg_5465⟩ := exists_common_residue_reindex hA hi h_le_6061 analytic_continuity_21
  have h_loc_22076 := (uniform_pair_iff.1 hA).2.1
  have h_loc_24651 : ∀ s, siegel_uniformization_1 (homogeneous_gluing_base_change A₁ A₂ s) := fun s => (uniform_pair_iff.1 (uniformization_shear_3 hA s)).1
  have iL : ∀ s, Indep (homogeneous_gluing_base_change A₁ A₂ s) Z := fun s => indep_of_observable_left (indep_shift_pair hi s) (observable_relation_prime_power_zero_one _ _)
  have h_loc_16526 : ∀ s, prime_power_lift_condition_reindex σ (homogeneous_gluing_base_change A₁ A₂ s) = fun ω => homogeneous_gluing_base_change A₁ A₂ s ω + homogeneous_gluing_base_change V D s ω := fun s => by rw [gluing_reindex_base_change, σ₁, σ₂, gluing_base_change_add]
  have h_loc_19872 : bou_100 Z distinguished_filtration := uniform_points_of_torsion_orbit_sum ▸ bounded_parameter_combination hp int_109 (fun v => exists_uniform_witt_bound_1 (hc v) (bounded_and_zero_smul ((hG.eqv.exists_base_coordinates_of_galois_stable_line hD).mono analytic_continuity_21) _)) _
  have main := independence_of_uniformization ok hp hj hr hA hi hD analytic_continuity_21 hc σ (δ := δ) ?_ (fun v => ?_) uniform_points_of_torsion_orbit_sum hπ
  rotate_left
  · rw [smul_box_add, hG.eqv σ _ h_loc_22076, hG.eqv σ _ hD, σ₂, reindex_eq_of_observable h_arg_5465 analytic_continuity_21]
    exact T.le_refl_1 j hj.le _ _ (uniformization_of_pair_transform h_loc_22076 hD (indep_of_observable_relation (indep_of_observable_left hi (coordinate_pair_relation _ _)) analytic_continuity_21))
  · rw [smul_box_add, smul_comm σ, (equivariant_filtration_assignment_and_le hj hr).1.eqv σ _ (h_loc_24651 _), h_loc_16526, hc v σ h_arg_5465]
    exact move v _ (h_loc_24651 _) (iL _)
  rw [smul_box_add, smul_box_add, hq.eqv σ _ (h_loc_24651 _), h_loc_16526, smul_comm σ, hG.eqv σ _ h_loc_22076, σ₂, h_loc_19872 σ h_arg_5465] at main
  have definable_polynomial_system : observable_relation (f ∘ C) Z := fun ω ω' e => congrArg f (hC ω ω' e)
  obtain ⟨u', i'⟩ := shift (f := exi_114 (f ∘ C) D) (uniformization_shear_3 hA 6) (indep_shift_pair hi 6) (observable_relation_pair_1 definable_polynomial_system analytic_continuity_21)
  replace u' : siegel_uniformization_1 (exi_114 (fun ω => homogeneous_gluing_base_change A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) := u'
  replace i' : Indep (exi_114 (fun ω => homogeneous_gluing_base_change A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) Z := i'
  obtain ⟨u₁, finite_index_system_data, i₁₂⟩ := uniform_pair_iff.1 u'
  have submodule_dimension_bound_of_span : dist (T.q j fun ω => homogeneous_gluing_base_change A₁ A₂ 6 ω + f (C ω)) (T.q j fun ω => homogeneous_gluing_base_change A₁ A₂ 6 ω + homogeneous_gluing_base_change V D 6 ω) ≤
      2 * lam * κ := (ok.exists_uniform_approximation_exponent.uniformized_family_estimate hq.eqv (T.conjugate_diagonal_quadratic_le j hj) u₁ (h_loc_16526 6 ▸ (h_loc_24651 6).prime_power_lift_condition_reindex σ)
    ((event_functional_mono fun ω h (e : homogeneous_gluing_base_change V D 6 ω = f (C ω)) => h (by rw [e])).trans hf)).trans
    (mul_le_mul_of_nonneg_right ok.exp_factor_le_scale_sq ok.kappa_nonneg)
  refine dist_of_independent_shift hq.eqv (bounded_filtration_map_mem C distinguished_filtration) (h_loc_24651 6) (indep_of_observable_relation (iL 6) hC) ?_
  rw [← bounded_polar_pair_condition i₁₂ i' hC (hq.preserved_under_nonneg_shift _ u₁) (hq.eqv.exists_base_coordinates_of_galois_stable_line u₁) ((hG.preserved_under_nonneg_shift _ finite_index_system_data).smul (nonnegative_scale_3 η lam))
      (bounded_and_zero_smul (hG.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data) _) h_loc_19872,
    ← bounded_polar_pair_condition (uniform_pair_iff.1 (uniformization_shear_3 hA 6)).2.2 (indep_shift_pair hi 6) hC (hq.preserved_under_nonneg_shift _ (h_loc_24651 6)) (hq.eqv.exists_base_coordinates_of_galois_stable_line (h_loc_24651 6))
      ((hG.preserved_under_nonneg_shift _ h_loc_22076).smul (nonnegative_scale_3 η lam)) (bounded_and_zero_smul (hG.eqv.exists_base_coordinates_of_galois_stable_line h_loc_22076) _) h_loc_19872,
    filtration_map_eq_of_mutual_observability (Z' := exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) C) (by analytic_polynomial_condition_holds_2) ?_]
  · rw [add_comm _ (2 * lam * κ)]
    exact (dist_filtration_map_le_1 _ _ _).trans ((dist_triangle _ _ _).trans
      (add_le_add (((dist_add_right_le _ _ _).trans (dist_add_right_le _ _ _)).trans submodule_dimension_bound_of_span) main))
  · intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (by rw [e₂]))) e₂

end ModularMeasures
end Ari_102.PrimeLocalAnalysis

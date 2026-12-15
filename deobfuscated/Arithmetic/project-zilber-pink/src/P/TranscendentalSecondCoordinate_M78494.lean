module

public import P.ExistsBranchedFibersAndPullback_M54853
public import P.AdmissibleRayOfLocalBounds_M72296
public import P.ExistsBoundedIndexSpanningFamily_M49599

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.ResidueIntegration_1
open MetricCone PrimeLocalAnalysis Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem injective_of_injective_mod : Injective (residue_point_over_closure (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def filtration_data_of_injective_cast (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨residue_point_over_closure, injective_of_injective_mod⟩

def projective_line_extension {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun residue_point_over_closure v)

omit [NeZero p] in
@[simp] theorem residue_extension_apply {X : Type*} (z : ZMod p → X) (s : ZMod p) : projective_line_extension z (residue_point_over_closure s) = z s := by
  rw [projective_line_extension, Function.leftInverse_invFun (injective_of_injective_mod (p := p)) s]

omit [NeZero p] in
theorem interpolation_sum_eq_coeff {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ filtration_data_of_injective_cast T, f v (projective_line_extension z v) = ∑ t ∈ T, f (residue_point_over_closure t) (z t) := by
  simp only [filtration_data_of_injective_cast, Finset.sum_map, Function.Embedding.coeFn_mk, residue_extension_apply]

variable {W : PrimeLocalAnalysis.prime_measure_space_2 p}

def transcendental_second_coordinate (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := finite_point_modification p (filtration_data_of_injective_cast T) (projective_line_extension z) (residue_point_over_closure s)

omit [NeZero p] in
theorem coordinate_cost_le_sum (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    MetricCone.isi_100 (transcendental_second_coordinate T z s) ≤ ∑ t ∈ T, MetricCone.isi_100 (z t) := by
  unfold transcendental_second_coordinate
  exact (finite_modification_le_sum p _ _ _).trans (interpolation_sum_eq_coeff T z fun _ x => MetricCone.isi_100 x).le

omit [NeZero p] in
theorem matrix_form_le_second_coordinate_form (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, MetricCone.matrix_family_bilinear_form (z t) u ≤ MetricCone.matrix_family_bilinear_form (transcendental_second_coordinate T z s) u := by
  have hg := transcendental_submodule_condition p (filtration_data_of_injective_cast T) (projective_line_extension z)
  have c := hg.le (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) (by unfold weighted_atlas_transform.TranscendentalParameter.transcendental_parameter_condition; rw [weighted_atlas_transform.TranscendentalParameter.specialization_relation_vanishes]; simp)
  rw [weighted_atlas_transform.TranscendentalParameter.pairing_eq_sum_local_pairings] at c
  have f := weighted_atlas_transform.TranscendentalParameter.bilinear_form_le_specialization (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) (linear_relation_space p (filtration_data_of_injective_cast T) (projective_line_extension z)) (residue_point_over_closure s)
  rw [weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate, finite_fiber_map_eq_modification] at f
  have e : ∑ v ∈ filtration_data_of_injective_cast T, MetricCone.matrix_family_bilinear_form (projective_line_extension z v) u = ∑ t ∈ T, MetricCone.matrix_family_bilinear_form (z t) u :=
    interpolation_sum_eq_coeff T z fun _ x => MetricCone.matrix_family_bilinear_form x u
  have comm : MetricCone.matrix_family_bilinear_form u (transcendental_second_coordinate T z s) = MetricCone.matrix_family_bilinear_form (transcendental_second_coordinate T z s) u := by
    unfold MetricCone.matrix_family_bilinear_form; rw [dist_comm]; ring
  unfold transcendental_second_coordinate at comm ⊢
  linarith

omit [NeZero p] in
theorem second_coordinate_reindex {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    perfect_field_interpolant p (fun v => residue_point_over_closure (N v)) (fun v => z (N v)) (residue_point_over_closure s) = transcendental_second_coordinate (Finset.univ.map ⟨N, hN⟩) z s := by
  classical
  unfold perfect_field_interpolant transcendental_second_coordinate
  refine (finite_point_modification_congr p _ _ (projective_line_extension z) _ fun v wed_100 => ?_).trans ?_
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 wed_100
    rw [residue_extension_apply]
    exact (injective_of_injective_mod.comp hN).extend_apply _ _ k
  · congr 1
    ext x
    simp [filtration_data_of_injective_cast]

omit [NeZero p] in
theorem disjoint_residue_sum_bound {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (r v).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (q v).mul_volume_ball_le_lintegral_of_circle_average = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (MetricCone.isi_100 (transcendental_second_coordinate T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • transcendental_second_coordinate T' q v) * MetricCone.isi_100 (transcendental_second_coordinate T' q s) +
        ∑ t ∈ T', MetricCone.matrix_family_bilinear_form (q t) (r v)) -
      MetricCone.isi_100 (transcendental_second_coordinate T' q s) * (∑ t ∈ T', MetricCone.isi_100 (q t) - MetricCone.isi_100 (transcendental_second_coordinate T' q s)) ≤
    MetricCone.matrix_family_bilinear_form (transcendental_second_coordinate T (fun v => a v ⊞₂ r v) s) (transcendental_second_coordinate T' q s) := by
  have key := disjoint_projective_sets_estimate p (M := W.M) W.2
    (filtration_data_of_injective_cast T) (filtration_data_of_injective_cast T') ((Finset.disjoint_map _).2 hd) (by rwa [filtration_data_of_injective_cast, Finset.card_map])
    (projective_line_extension a) (projective_line_extension r) (projective_line_extension q) (fun v => h0 (invFun residue_point_over_closure v)) ξ (by rwa [filtration_data_of_injective_cast, Finset.card_map]) (residue_point_over_closure s)
  simp only [transcendental_second_coordinate, filtration_data_of_injective_cast, Finset.sum_map, Function.Embedding.coeFn_mk, residue_extension_apply] at key ⊢
  exact key

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω δ => E δ ω) (eva_108 : α ≠ γ)
include hE

theorem bilinear_form_eq_sum_pairings (w w' : σ × Λ × Fin n → ℝ≥0) : MetricCone.matrix_family_bilinear_form (𝒥.comb E w) (𝒥.comb E w') = gram_form_eq_quadratic_of_sum η w w' := by
  exact 𝒥.gram E w w' hE

theorem square_comb_eq_gram (w : σ × Λ × Fin n → ℝ≥0) : MetricCone.isi_100 (𝒥.comb E w) ^ 2 = gram_form_eq_quadratic_of_sum η w w := by
  rw [← bilinear_form_eq_sum_pairings 𝒥 hE w w]
  unfold MetricCone.matrix_family_bilinear_form
  simp

theorem comb_integral_test_le_weight_sum (h0 : 0 ≤ det_scaled_evaluations_eq_smul η) (h1 : det_scaled_evaluations_eq_smul η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    MetricCone.isi_100 (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) := by
  have hf := gram_form_of_unit_bounds h0 h1 w
  rw [← square_comb_eq_gram 𝒥 hE w] at hf
  have hB : 0 ≤ (n : ℝ) * ∑ q, (w q : ℝ) := by positivity
  nlinarith

include eva_108

theorem comb_pullback_identity (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.projective_residue_value l j (E α) (E γ) s = 𝒥.comb (exists_branched_fibers_and_pullback E α γ s) (exists_scaled_comparison_maps α γ l j) := by
  let i : Fin 2 ↪ σ := ⟨![α, γ], fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all [eva_108.symm]⟩
  have i0 : i 0 = α := rfl
  have ist_101 : i 1 = γ := rfl
  have hz : ∀ q : σ × Λ × Fin n, q.1 ∉ Set.range i → exists_scaled_comparison_maps α γ l j q = 0 := by
    rintro ⟨δ, l', k⟩ hq
    exact comparison_map_eq_zero_off_support (fun h => hq ⟨0, i0.trans h.symm⟩) (fun h => hq ⟨1, ist_101.trans h.symm⟩) l l' j k
  rw [𝒥.sub (exists_branched_fibers_and_pullback E α γ s) i (exists_scaled_comparison_maps α γ l j) (uniformization_projective_transform hE eva_108 s) hz]
  dsimp only [NormalizedMomentBounds.projective_residue_value]
  congr 1
  · funext k ω
    fin_cases k
    · simp [i0, exists_branched_fibers_and_pullback, top_differential_form]
    · simp [ist_101, exists_branched_fibers_and_pullback, update_of_ne eva_108.symm]
  · funext q
    obtain ⟨k, l', m⟩ := q
    fin_cases k
    · change _ = exists_scaled_comparison_maps α γ l j (α, l', m)
      rw [ray_map_left_apply eva_108]
      simp only [admissible_ray_of_local_bounds, add_zero, Nat.add_right_cancel_iff, Fin.val_inj]
      split_ifs <;> simp_all
    · change _ = exists_scaled_comparison_maps α γ l j (γ, l', m)
      rw [ray_map_right_apply eva_108]
      simp only [admissible_ray_of_local_bounds]
      split_ifs <;> simp_all

theorem moment_estimate_of_three_residues (hK : 𝒥.normalized_moment_condition_1) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (exists_branched_fibers_and_pullback E α γ t) (exists_scaled_comparison_maps α γ l j)
    MetricCone.isi_100 (transcendental_second_coordinate T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * det_scaled_evaluations_eq_smul η -
      2 * T.card * lo η l * (specialize_at_vanishing_parameter η l - lo η l) + (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) ∧
    dist (transcendental_second_coordinate T q s) ((T.card : ℝ≥0) • q s) ^ 2 = specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2 := by
  intro q
  set N : Finset (OnePoint (ZMod p)) :=
    T.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩
    with hN
  have hc : N.card = T.card := Finset.card_map _
  have H := hK l j (E α) (E γ) N (s : OnePoint (ZMod p)) (uniformization_pair_of_ne hE eva_108) (by rw [hc]; exact h3)
  simp only at H
  obtain ⟨h1, h2⟩ := H
  have is_unit_of_matrix_base_change : N.map (exists_intermediate_field_with_indep_generators p) = filtration_data_of_injective_cast T := by
    rw [hN, Finset.map_map]
    rfl
  have key : finite_point_modification p (N.map (exists_intermediate_field_with_indep_generators p))
      (fun v => (lo η l).toNNReal • 𝒥.projective_residue_value l j (E α) (E γ) (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
      (exists_intermediate_field_with_indep_generators p (s : OnePoint (ZMod p))) = transcendental_second_coordinate T q s := by
    rw [is_unit_of_matrix_base_change]
    refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 wed_100
    have ht : Function.invFun (exists_intermediate_field_with_indep_generators p) (residue_point_over_closure t) = (t : OnePoint (ZMod p)) :=
      Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective (t : OnePoint (ZMod p))
    simp only [Function.Embedding.coeFn_mk, residue_extension_apply, ht, comb_pullback_identity 𝒥 hE eva_108, q]
  rw [key, hc] at h1 h2
  refine ⟨h1, ?_⟩
  rw [mul_smul, comb_pullback_identity 𝒥 hE eva_108] at h2
  exact h2

theorem scaled_comb_comparison (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ field_tower_derivation_property_of_uniformity α γ R l m)
    (hlo_118 : field_tower_derivation_property_of_uniformity α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    MetricCone.matrix_family_bilinear_form (𝒥.comb (exists_branched_fibers_and_pullback E α γ t) (exists_scaled_comparison_maps α γ l j)) (𝒥.comb (exists_branched_fibers_and_pullback E α γ v) R) = gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps α γ l j) R := by
  have hP : ∀ (l' : Λ) (m : ℕ),
      norm_kronecker_eq_mul (fun i => exists_scaled_comparison_maps α γ l j (γ, l', i)) m ≤ norm_kronecker_eq_mul (fun i => exists_scaled_comparison_maps α γ l j (α, l', i)) m := by
    intro l' m
    rw [← comparison_iff_coordinate_le, comparison_map_delta eva_108]
    split_ifs <;> norm_num
  rw [comb_swap_factors hE eva_108 𝒥 h hP, comparison_maps_swap,
    local_factor_expansion_eq_combination hE eva_108 𝒥 h fun l' m => comparison_iff_coordinate_le.1 (hR l' m)]
  have key : MetricCone.matrix_family_bilinear_form (𝒥.comb (product_expansion_of_local_factors E α γ v t) (exists_scaled_comparison_maps γ α l j)) (𝒥.comb (product_expansion_of_local_factors E α γ v t) R) =
      gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps γ α l j) R := 𝒥.gram _ _ _ (uniformization_pair_interchange hE eva_108 h)
  rw [key, gram_form_comparison_swap, hlo_118, zero_mul, sub_zero]

theorem normalized_moment_comb_bound (hK : 𝒥.normalized_moment_condition_1) (hη : 0 < η) (complex_coordinates : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ specialize_at_vanishing_parameter η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ field_tower_derivation_property_of_uniformity α γ R l m)
    (hlo_118 : field_tower_derivation_property_of_uniformity α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • exists_scaled_comparison_maps α γ l j
    let h := transcendental_second_coordinate T (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) (c • P + R)) s
    T.card * gram_form_eq_quadratic_of_sum η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * det_scaled_evaluations_eq_smul η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.isi_100 h * L) / p ≤ MetricCone.matrix_family_bilinear_form h (𝒥.comb (exists_branched_fibers_and_pullback E α γ s) (c • P)) := by
  dsimp only
  classical
  have hlo : 0 < lo η l := lo_pos_and_le complex_coordinates hl.1
  have h_loc_12016 : lo η l ≤ specialize_at_vanishing_parameter η l := lo_le_specialization hη hl.1
  have h_loc_20383 : 0 ≤ det_scaled_evaluations_eq_smul η := linear_coeff_bound_nonneg hη complex_coordinates
  have h_loc_16581 : det_scaled_evaluations_eq_smul η ≤ 1 := linear_coefficient_le_one hη complex_coordinates
  have weight_difference_bound : specialize_at_vanishing_parameter η l - lo η l ≤ (1 + η) * lo η l * det_scaled_evaluations_eq_smul η := interval_width_le hη complex_coordinates hl.1
  have hL : specialize_at_vanishing_parameter η l ≤ L := hl.2
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hu : ∀ v : ZMod p, siegel_uniformization_1 fun ω δ => exists_branched_fibers_and_pullback E α γ v δ ω := fun v => uniformization_projective_transform hE eva_108 v
  set lo' : ℝ≥0 := (lo η l).toNNReal with h_loc_22453
  have hlor : (lo' : ℝ) = lo η l := Real.coe_toNNReal _ hlo.le
  set hC := transcendental_second_coordinate T (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) (c • lo' • exists_scaled_comparison_maps α γ l j + R)) s with h_loc_4090
  have hH : 0 ≤ MetricCone.isi_100 hC := matrix_norm_nonneg _
  have h_loc_8280 : gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps α γ l j) (exists_scaled_comparison_maps α γ l j) = (2 * j + 1) * det_scaled_evaluations_eq_smul η := gram_form_comparison_self eva_108 l j
  have complex_function_pairing : gram_form_eq_quadratic_of_sum η (c • lo' • exists_scaled_comparison_maps α γ l j) (c • lo' • exists_scaled_comparison_maps α γ l j + R) =
      c * lo η l * (c * lo η l * ((2 * j + 1) * det_scaled_evaluations_eq_smul η) + gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps α γ l j) R) := by
    rw [gram_form_smul_3, gram_form_smul_3, gram_form_symmetric_1, gram_form_add_left, gram_form_smul_3, gram_form_smul_3,
      gram_form_symmetric_1 R, h_loc_8280, hlor]
    ring
  rw [complex_function_pairing]
  rcases eq_or_ne c 0 with hc0 | h_loc_1941
  · subst hc0
    rw [𝒥.valuation_witness_smul _ _ _ (hu s), matrix_family_bilinear_form_smul_right]
    have : 0 ≤ 2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.isi_100 hC * L) / p := by
      have : 0 < L := hlo.trans_le (h_loc_12016.trans hL)
      positivity
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_zero, zero_sub]
    linarith
  set T' : Finset (ZMod p) := Finset.univ \ T with hT'
  have hd : Disjoint T T' := Finset.disjoint_sdiff
  have hN : T'.card = p - T.card := by rw [hT', Finset.card_univ_sdiff, ZMod.card]
  have h3 : 3 ≤ T'.card := by omega
  have cn := moment_estimate_of_three_residues 𝒥 hE eva_108 hK l j h3 s
  dsimp only at cn
  set q : ZMod p → W.M.F := fun t => lo' • 𝒥.comb (exists_branched_fibers_and_pullback E α γ t) (exists_scaled_comparison_maps α γ l j) with hq
  have h_loc_17231 : ∀ t, q t = 𝒥.comb (exists_branched_fibers_and_pullback E α γ t) (lo' • exists_scaled_comparison_maps α γ l j) := fun t =>
    (𝒥.valuation_witness_smul (exists_branched_fibers_and_pullback E α γ t) lo' (exists_scaled_comparison_maps α γ l j) (hu t)).symm
  set N : ℝ := (T'.card : ℝ) with h_loc_22791
  have h_loc_9978 : (8 : ℝ) ≤ N := by
    have : 8 ≤ T'.card := by omega
    rw [h_loc_22791]
    exact_mod_cast this
  have h_loc_7281 : (p : ℝ) ≤ 2 * N := by
    have : p ≤ 2 * T'.card := by omega
    rw [h_loc_22791]
    exact_mod_cast this
  have hcpos : 0 < c := pos_iff_ne_zero.2 h_loc_1941
  have h_loc_16502 : (0 : ℝ) < c := hcpos
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have h_loc_1298 : (T'.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set ξ : ℝ≥0 := (T'.card : ℝ≥0) / c with h_arg_10529
  have h_mem_1479 : (ξ : ℝ) = N / c := by rw [h_arg_10529, NNReal.coe_div, NNReal.coe_natCast]
  have hξ : (T'.card : ℝ) - 2 ≤ ξ := by
    rw [h_mem_1479, le_div_iff₀ h_loc_16502]
    nlinarith
  set a : ZMod p → W.M.F := fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) (c • lo' • exists_scaled_comparison_maps α γ l j) with ha
  set r : ZMod p → W.M.F := fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) R with hr
  have h0 : ∀ v, (a v).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (r v).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (q v).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun v =>
    ⟨𝒥.mean _ _ (hu v), 𝒥.mean _ _ (hu v), by rw [h_loc_17231]; exact 𝒥.mean _ _ (hu v)⟩
  have test := disjoint_residue_sum_bound hd h3 a r q h0 ξ hξ s
  have hh : hC = transcendental_second_coordinate T (fun v => a v ⊞₂ r v) s := by
    rw [h_loc_4090]
    congr 1
    funext v
    exact 𝒥.weierstrass_operator_add _ _ _ (hu v)
  rw [← hh] at test
  set G := MetricCone.isi_100 (transcendental_second_coordinate T' q s) with h_loc_7129
  set D := dist (transcendental_second_coordinate T' q s) ((T'.card : ℝ≥0) • q s) with h_arg_1973
  have h_loc_17076 : ∀ v, dist (transcendental_second_coordinate T' q v) ((T'.card : ℝ≥0) • q v) = D := fun v => by
    have e := (moment_estimate_of_three_residues 𝒥 hE eva_108 hK l j h3 v).2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (e.trans cn.2.symm)
  have hav : ∀ v, a v = c • q v := fun v => by
    rw [h_loc_17231]
    exact 𝒥.valuation_witness_smul _ _ _ (hu v)
  have h_loc_17015 : ∀ v, dist (a v) (ξ⁻¹ • transcendental_second_coordinate T' q v) = c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) := fun v => by
    rw [hav, h_arg_10529, inv_div, div_eq_mul_inv, ← smul_smul, MetricCone.dist_smul_smul, ← h_loc_17076 v]
    congr 1
    conv_lhs => rw [← inv_smul_smul₀ h_loc_1298 (q v)]
    rw [MetricCone.dist_smul_smul, dist_comm]
  have hip : ∀ v ∈ T, ∑ t ∈ T', MetricCone.matrix_family_bilinear_form (q t) (r v) = N * (lo η l * gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps α γ l j) R) := by
    intro v wed_100
    rw [Finset.sum_congr rfl (g := fun _ => lo η l * gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps α γ l j) R), Finset.sum_const,
      nsmul_eq_mul]
    intro t ht
    have hvt : v ≠ t := fun e => Finset.disjoint_left.1 hd wed_100 (e ▸ ht)
    simp only [hq, hr]
    rw [matrix_family_pairing_comm, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, scaled_comb_comparison 𝒥 hE eva_108 l j hR hlo_118 hvt, hlor]
  have hnq : ∀ t, MetricCone.isi_100 (q t) ^ 2 = lo η l ^ 2 * ((2 * j + 1) * det_scaled_evaluations_eq_smul η) := fun t => by
    rw [h_loc_17231, square_comb_eq_gram 𝒥 (hu t), gram_form_smul_3, gram_form_symmetric_1, gram_form_smul_3, h_loc_8280, hlor]
    ring
  have h_loc_17945 : ∀ t, MetricCone.isi_100 (q t) = MetricCone.isi_100 (q s) := fun t =>
    (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 ((hnq t).trans (hnq s).symm)
  have hsum : ∑ v ∈ T, (G ^ 2 / ξ - dist (a v) (ξ⁻¹ • transcendental_second_coordinate T' q v) * G +
      ∑ t ∈ T', MetricCone.matrix_family_bilinear_form (q t) (r v)) =
      T.card * (G ^ 2 / ξ - c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) * G +
        N * (lo η l * gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps α γ l j) R)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun v wed_100 => by rw [h_loc_17015 v, hip v wed_100]
  have hsq : ∑ t ∈ T', MetricCone.isi_100 (q t) = N * MetricCone.isi_100 (q s) := by
    rw [Finset.sum_congr rfl fun t _ => h_loc_17945 t, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hsq, h_mem_1479, NNReal.coe_inv, NNReal.coe_natCast] at test
  rw [𝒥.valuation_witness_smul _ _ _ (hu s), matrix_family_bilinear_form_smul_right, ← h_loc_17231 s]
  have hB := pairing_sub_profile_bound hC (transcendental_second_coordinate T' q s) ((T'.card : ℝ≥0) • q s)
  rw [matrix_family_bilinear_form_smul_right, NNReal.coe_natCast] at hB
  have hB' := (abs_le.1 hB).2
  rw [← h_arg_1973] at hB'
  simp only [← h_loc_22791] at test hB'
  set H := MetricCone.isi_100 hC
  set J := MetricCone.matrix_family_bilinear_form hC (q s)
  set I := MetricCone.matrix_family_bilinear_form hC (transcendental_second_coordinate T' q s)
  set quadratic_forms_eq_sum_embeddings := MetricCone.isi_100 (q s)
  set F := gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps α γ l j) R
  have hne_106 : 0 ≤ G := matrix_norm_nonneg _
  have hD0 : 0 ≤ D := dist_nonneg
  have h_le_4249 : 0 ≤ quadratic_forms_eq_sum_embeddings := matrix_norm_nonneg _
  have differential_eq := cn.1
  have analytic_norm_bound_eq := cn.2
  have h_loc_8024 : quadratic_forms_eq_sum_embeddings ^ 2 = lo η l ^ 2 * ((2 * j + 1) * det_scaled_evaluations_eq_smul η) := hnq s
  have h_le_1119 : (0 : ℝ) < N := by linarith
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ j := by positivity
  set w := det_scaled_evaluations_eq_smul η
  set x := lo η l
  set y := specialize_at_vanishing_parameter η l
  have hinv : N * N⁻¹ = 1 := mul_inv_cancel₀ h_le_1119.ne'
  have h_loc_2861 : 0 < N⁻¹ := inv_pos.2 h_le_1119
  have h_loc_456 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_loc_1471 : G ^ 2 / (N / c) = c * G ^ 2 * N⁻¹ := by field_simp
  rw [h_loc_1471] at test
  clear_value G D H J I quadratic_forms_eq_sum_embeddings F w x y N
  have e1 : G * (N * quadratic_forms_eq_sum_embeddings - G) ≤ N * ((1 + η) * (x ^ 2 * w)) := by
    have shifted_commutator_sandwich_eq_zero : N * x * (y - x) ≤ N * x * ((1 + η) * x * w) :=
      mul_le_mul_of_nonneg_left weight_difference_bound (mul_nonneg h_le_1119.le hlo.le)
    have mul_106 : (N * quadratic_forms_eq_sum_embeddings) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, h_loc_8024]
    linarith [sq_nonneg (N * quadratic_forms_eq_sum_embeddings - G), sq_nonneg D, cn.1, cn.2]
  have h_lt_325 : 0 ≤ L := hlo.le.trans (h_loc_12016.trans hL)
  have hxL : x ≤ L := h_loc_12016.trans hL
  have hyL : y * y ≤ L * L := mul_le_mul hL hL (by linarith) h_lt_325
  have h_le_7310 : D ^ 2 ≤ L ^ 2 := by linarith only [hyL, cn.2, sq_nonneg x]
  have hDL : D ≤ L := (pow_le_pow_iff_left₀ hD0 h_lt_325 two_ne_zero).1 h_le_7310
  have h_le_3699 : quadratic_forms_eq_sum_embeddings ≤ n * L := by
    have a1 : x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlo.le hxL 2
    have a0 := mul_le_mul_of_nonneg_left h_loc_16581 (by linarith : (0 : ℝ) ≤ 2 * j + 1)
    have a2 : (2 * j + 1) * w ≤ (n : ℝ) ^ 2 := by
      linarith only [a0, hj, sq_nonneg ((n : ℝ) - 1)]
    have a3 := mul_le_mul a1 a2 (by positivity) (sq_nonneg L)
    have : quadratic_forms_eq_sum_embeddings ^ 2 ≤ (n * L) ^ 2 := by rw [h_loc_8024]; linarith only [a3]
    exact (pow_le_pow_iff_left₀ h_le_4249 (mul_nonneg (Nat.cast_nonneg n) h_lt_325) two_ne_zero).1 this
  have shifted_commutator_sandwich_eq_zero : 0 ≤ N * x * (y - x) := mul_nonneg (mul_nonneg h_le_1119.le hlo.le) (sub_nonneg.2 h_loc_12016)
  have mul_106 : (N * quadratic_forms_eq_sum_embeddings) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, h_loc_8024]
  have hlo_167 : G ≤ N * quadratic_forms_eq_sum_embeddings + D := by
    have : G ^ 2 ≤ (N * quadratic_forms_eq_sum_embeddings + D) ^ 2 := by
      linarith only [cn.1, cn.2, shifted_commutator_sandwich_eq_zero, mul_106, mul_nonneg (mul_nonneg h_le_1119.le h_le_4249) hD0]
    exact (pow_le_pow_iff_left₀ hne_106 (by positivity) two_ne_zero).1 this
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have spe_100 : c ^ 2 * (2 * x * (y - x) + N⁻¹ * D * G) ≤ (2 + 2 * n) * L ^ 2 := by
    have evr_100 : x * (y - x) ≤ L * L := mul_le_mul hxL (by linarith) (sub_nonneg.2 h_loc_12016) h_lt_325
    have e := mul_le_mul_of_nonneg_left hlo_167 (mul_nonneg h_loc_2861.le hD0)
    have e' : N⁻¹ * D * (N * quadratic_forms_eq_sum_embeddings + D) = D * quadratic_forms_eq_sum_embeddings + N⁻¹ * D ^ 2 := by
      linear_combination (D * quadratic_forms_eq_sum_embeddings) * hinv
    have def_100 : D * quadratic_forms_eq_sum_embeddings ≤ L * (n * L) := mul_le_mul hDL h_le_3699 h_le_4249 h_lt_325
    have par_102 : N⁻¹ * D ^ 2 ≤ D ^ 2 := mul_le_of_le_one_left (sq_nonneg D) h_loc_456
    have auxiliary_height_bound : 0 ≤ 2 * x * (y - x) + N⁻¹ * D * G :=
      add_nonneg (mul_nonneg (mul_nonneg two_pos.le hlo.le) (sub_nonneg.2 h_loc_12016))
        (mul_nonneg (mul_nonneg h_loc_2861.le hD0) hne_106)
    have polynomial_matrix_data_1 : (c : ℝ) ^ 2 ≤ 1 := pow_le_one₀ h_loc_16502.le hc1
    have ideal_polynomial_data := mul_le_of_le_one_left auxiliary_height_bound polynomial_matrix_data_1
    linarith only [ideal_polynomial_data, evr_100, e, e', def_100, par_102, h_le_7310, mul_nonneg (sub_nonneg.2 hn1) (sq_nonneg L)]
  set Q := 2 * (T.card * (2 + 2 * n) * L ^ 2 + H * L) / p with hQ
  have complex_auxiliary_function_1 : T.card * (2 + 2 * n) * L ^ 2 + H * L ≤ N * Q := by
    have first_variable_not_mem_ideal : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + H * L :=
      add_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hn1])) (sq_nonneg L))
        (mul_nonneg hH h_lt_325)
    rw [hQ, mul_div_assoc', le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h_loc_7281 first_variable_not_mem_ideal]
  have e2 : c * H * D ≤ H * L := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hc1 hDL hD0 zero_le_one) hH
    linarith only [this]
  have adj_101 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left spe_100 adj_101
  have integral_polynomial_hypothesis_of_aux_conditions : 0 ≤ T.card * c ^ 2 * ((y ^ 2 - x ^ 2) * N⁻¹) := by
    rw [← cn.2]
    exact mul_nonneg (mul_nonneg adj_101 (sq_nonneg _)) (mul_nonneg (sq_nonneg D) h_loc_2861.le)
  have hle_102 : T.card * (c ^ 2 * G ^ 2 * N⁻¹) = T.card * (c ^ 2 * (N * (x ^ 2 * ((2 * j + 1) * w)) -
      2 * x * (y - x) + (y ^ 2 - x ^ 2) * N⁻¹)) := by
    linear_combination (T.card * c ^ 2 * N⁻¹) * cn.1 +
      (T.card * c ^ 2 * (N * x ^ 2 * ((2 * j + 1) * w) - 2 * x * (y - x))) * hinv
  have scaled_corrections_mem_valuation_subring := mul_le_mul_of_nonneg_left e1 h_loc_16502.le
  have BinaryPolynomial_1 := mul_le_mul_of_nonneg_left hB' h_loc_16502.le
  have finite_place_chordal_distance_properties := mul_le_mul_of_nonneg_left test h_loc_16502.le
  have key : N * (T.card * (c * x * (c * x * ((2 * j + 1) * w) + F)) - c * ((1 + η) * (x ^ 2 * w)) -
      Q) ≤ N * (c * J) := by
    linarith only [scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties, hle_102, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, complex_auxiliary_function_1, e2]
  exact le_of_mul_le_mul_left key h_le_1119

end Ari_102.number_field_zeta_condition.ResidueIntegration_1

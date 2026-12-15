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
theorem injective_of_injective_mod : Injective (residue_point_over_closure (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def filtration_data_of_injective_cast (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨residue_point_over_closure, injective_of_injective_mod⟩

def projective_line_extension {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun residue_point_over_closure v)

omit [NeZero p] in
@[simp] theorem residue_extension_apply {X : Type*} (z : ZMod p → X) (s : ZMod p) : projective_line_extension z (residue_point_over_closure s) = z s :=
  congrArg z (leftInverse_invFun injective_of_injective_mod s)

omit [NeZero p] in
theorem interpolation_sum_eq_coeff {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ filtration_data_of_injective_cast T, f v (projective_line_extension z v) = ∑ t ∈ T, f (residue_point_over_closure t) (z t) := by
  rw [filtration_data_of_injective_cast, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (residue_extension_apply z t)

variable {W : PrimeLocalAnalysis.prime_measure_space_2 p}

def transcendental_second_coordinate (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := finite_point_modification p (filtration_data_of_injective_cast T) (projective_line_extension z) (residue_point_over_closure s)

omit [NeZero p] in
theorem coordinate_cost_le_sum (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    MetricCone.isi_100 (transcendental_second_coordinate T z s) ≤ ∑ t ∈ T, MetricCone.isi_100 (z t) :=
  (finite_modification_le_sum p _ _ _).trans_eq (interpolation_sum_eq_coeff T z fun _ => MetricCone.isi_100)

omit [NeZero p] in
theorem matrix_form_le_second_coordinate_form (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, MetricCone.matrix_family_bilinear_form (z t) u ≤ MetricCone.matrix_family_bilinear_form (transcendental_second_coordinate T z s) u :=
  (interpolation_sum_eq_coeff T z fun _ x => MetricCone.matrix_family_bilinear_form x u).ge.trans (sum_pairing_le_modified_pairing p _ _ _ u)

omit [NeZero p] in
theorem second_coordinate_reindex {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    perfect_field_interpolant p (fun v => residue_point_over_closure (N v)) (fun v => z (N v)) (residue_point_over_closure s) = transcendental_second_coordinate (Finset.univ.map ⟨N, hN⟩) z s := by
  have sta_101 : ∀ inst : DecidableEq (OnePoint (AlgebraicClosure (ZMod p))),
      (Finset.univ.image fun v => residue_point_over_closure (N v)) = filtration_data_of_injective_cast (Finset.univ.map ⟨N, hN⟩) := by
    intro _
    ext v
    simp [filtration_data_of_injective_cast]
  rw [perfect_field_interpolant, sta_101 _, transcendental_second_coordinate]
  refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
  obtain ⟨_, ht, rfl⟩ := Finset.mem_map.1 wed_100
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 ht
  exact ((injective_of_injective_mod.comp hN).extend_apply _ _ t).trans (residue_extension_apply z _).symm

omit [NeZero p] in
theorem disjoint_residue_sum_bound {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (r v).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (q v).mul_volume_ball_le_lintegral_of_circle_average = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (MetricCone.isi_100 (transcendental_second_coordinate T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • transcendental_second_coordinate T' q v) * MetricCone.isi_100 (transcendental_second_coordinate T' q s) +
        ∑ t ∈ T', MetricCone.matrix_family_bilinear_form (q t) (r v)) -
      MetricCone.isi_100 (transcendental_second_coordinate T' q s) * (∑ t ∈ T', MetricCone.isi_100 (q t) - MetricCone.isi_100 (transcendental_second_coordinate T' q s)) ≤
    MetricCone.matrix_family_bilinear_form (transcendental_second_coordinate T (fun v => a v ⊞₂ r v) s) (transcendental_second_coordinate T' q s) := by
  have := disjoint_projective_sets_estimate p W.mass (filtration_data_of_injective_cast T) (filtration_data_of_injective_cast T') ((Finset.disjoint_map _).2 hd) (by rwa [filtration_data_of_injective_cast, Finset.card_map])
    (projective_line_extension a) (projective_line_extension r) (projective_line_extension q) (fun v => h0 _) ξ (by rwa [filtration_data_of_injective_cast, Finset.card_map]) (residue_point_over_closure s)
  simp only [filtration_data_of_injective_cast, Finset.sum_map, Embedding.coeFn_mk, residue_extension_apply] at this
  exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω δ => E δ ω) (eva_108 : α ≠ γ)
include hE

theorem bilinear_form_eq_sum_pairings (w w' : σ × Λ × Fin n → ℝ≥0) : MetricCone.matrix_family_bilinear_form (𝒥.comb E w) (𝒥.comb E w') = gram_form_eq_quadratic_of_sum η w w' :=
  𝒥.gram E w w' hE

theorem square_comb_eq_gram (w : σ × Λ × Fin n → ℝ≥0) : MetricCone.isi_100 (𝒥.comb E w) ^ 2 = gram_form_eq_quadratic_of_sum η w w := by
  rw [← pairing_self_eq_norm_sq, bilinear_form_eq_sum_pairings 𝒥 hE]

theorem comb_integral_test_le_weight_sum (h0 : 0 ≤ det_scaled_evaluations_eq_smul η) (h1 : det_scaled_evaluations_eq_smul η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    MetricCone.isi_100 (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) :=
  le_of_sq_le_sq (square_comb_eq_gram 𝒥 hE w ▸ gram_form_of_unit_bounds h0 h1 w) (by positivity)

include eva_108

theorem comb_pullback_identity (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.projective_residue_value l j (E α) (E γ) s = 𝒥.comb (exists_branched_fibers_and_pullback E α γ s) (exists_scaled_comparison_maps α γ l j) := by
  have inj : Injective ![α, γ] := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]
  rw [𝒥.sub (exists_branched_fibers_and_pullback E α γ s) ⟨_, inj⟩ (exists_scaled_comparison_maps α γ l j) (uniformization_projective_transform hE eva_108 s) fun q hq =>
    comparison_map_eq_zero_off_support (fun h => hq ⟨0, h.symm⟩) (fun h => hq ⟨1, h.symm⟩) _ _ _ _]
  refine congrArg₂ 𝒥.comb (?_ : ![top_differential_form E α γ s, E γ] = _) ?_
  · funext i
    fin_cases i
    · simp [exists_branched_fibers_and_pullback]
    · simp [exists_branched_fibers_and_pullback, update_of_ne eva_108.symm]
  · funext ⟨i, l', j'⟩
    fin_cases i
    · simp [ray_map_left_apply eva_108, admissible_ray_of_local_bounds, ite_and]
    · simp [ray_map_right_apply eva_108, admissible_ray_of_local_bounds, ite_and]

theorem moment_estimate_of_three_residues (hK : 𝒥.normalized_moment_condition_1) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (exists_branched_fibers_and_pullback E α γ t) (exists_scaled_comparison_maps α γ l j)
    MetricCone.isi_100 (transcendental_second_coordinate T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * det_scaled_evaluations_eq_smul η -
      2 * T.card * lo η l * (specialize_at_vanishing_parameter η l - lo η l) + (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) ∧
    dist (transcendental_second_coordinate T q s) ((T.card : ℝ≥0) • q s) ^ 2 = specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2 := by
  intro q
  have := hK l j (E α) (E γ) (T.map ⟨(↑), OnePoint.coe_injective⟩) s (uniformization_pair_of_ne hE eva_108) (by rwa [Finset.card_map])
  have sta_101 : finite_point_modification p ((T.map ⟨(↑), OnePoint.coe_injective⟩).map (exists_intermediate_field_with_indep_generators p))
      (fun v => (lo η l).toNNReal • 𝒥.projective_residue_value l j (E α) (E γ) (invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s) = transcendental_second_coordinate T q s := by
    rw [Finset.map_map]
    refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 wed_100
    refine Eq.trans ?_ (residue_extension_apply q t).symm
    rw [Embedding.trans_apply, leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective]
    exact congrArg _ (comb_pullback_identity 𝒥 hE eva_108 l j t)
  simp only [sta_101, Finset.card_map, comb_pullback_identity 𝒥 hE eva_108, mul_smul] at this
  exact this

theorem scaled_comb_comparison (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ field_tower_derivation_property_of_uniformity α γ R l m)
    (hlo_118 : field_tower_derivation_property_of_uniformity α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    MetricCone.matrix_family_bilinear_form (𝒥.comb (exists_branched_fibers_and_pullback E α γ t) (exists_scaled_comparison_maps α γ l j)) (𝒥.comb (exists_branched_fibers_and_pullback E α γ v) R) = gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps α γ l j) R := by
  rw [local_factor_expansion_eq_combination hE eva_108 𝒥 h fun l m => comparison_iff_coordinate_le.1 (hR l m),
    comb_swap_factors hE eva_108 𝒥 h fun l' m => comparison_iff_coordinate_le.1 (by rw [comparison_map_delta eva_108]; positivity),
    bilinear_form_eq_sum_pairings 𝒥 (uniformization_pair_interchange hE eva_108 h), comparison_maps_swap, gram_form_comparison_swap, hlo_118, zero_mul, sub_zero]

omit hE eva_108 in
private theorem quadratic_moment_estimate {k k' c q ρ A d G H I : ℝ} (hk : 0 ≤ k) (hk' : 0 < k') (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hG : 0 ≤ G) (hH : 0 ≤ H) (h_lt_377 : G ≤ k' * q)
    (differential_eq : G ^ 2 = k' ^ 2 * q ^ 2 - 2 * k' * A + d ^ 2)
    (test : k * (G ^ 2 / (k' / c) - c / k' * d * G + k' * ρ) - G * (k' * q - G) ≤ k' * I + H * d) :
    k * (c * (c * q ^ 2 + ρ)) - c * A - (k * (2 * A + d * q) + H * d) / k' ≤ c * I := by
  obtain ⟨g, rfl⟩ : ∃ g, G = k' * g := ⟨G / k', by field_simp⟩
  have hg : 0 ≤ g := (mul_nonneg_iff_of_pos_left hk').1 hG
  have hgq : g ≤ q := le_of_mul_le_mul_left h_lt_377 hk'
  have low : k' * q ^ 2 - 2 * A ≤ k' * g ^ 2 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg d]) hk'
  have deg : k' * g * (k' * q - k' * g) ≤ k' * A := by nlinarith [sq_nonneg d, sq_nonneg (k' * q - k' * g)]
  have node : c * (k' * q ^ 2) - (2 * A + d * q) ≤ (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) := by
    have e : (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) = c * (k' * g ^ 2) - c * (d * g) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left low hc
    have h₂ : c * (d * g) ≤ d * q := (mul_le_of_le_one_left (by positivity) hc').trans (by gcongr)
    have h₃ : c * A ≤ A := mul_le_of_le_one_left hA hc'
    linarith
  have err : 0 ≤ k * (2 * A + d * q) + H * d := by have := hg.trans hgq; positivity
  have main : k' * (k * (c * q ^ 2 + ρ) - A - I) ≤ k * (2 * A + d * q) + H * d := by
    nlinarith [mul_le_mul_of_nonneg_left node hk]
  have := (mul_le_mul_of_nonneg_left main hc).trans (mul_le_of_le_one_left err hc')
  rw [sub_le_comm, le_div_iff₀ hk']
  linarith

private theorem moment_bound_of_vanishing (hK : 𝒥.normalized_moment_condition_1) (l : Λ) (j : Fin n) (h0 : 0 < lo η l) (h1 : lo η l ≤ specialize_at_vanishing_parameter η l) {c : ℝ≥0}
    (hc0 : c ≠ 0) (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ field_tower_derivation_property_of_uniformity α γ R l m)
    (hlo_118 : field_tower_derivation_property_of_uniformity α γ R l j = 0) {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (s : ZMod p) :
    let P := (lo η l).toNNReal • exists_scaled_comparison_maps α γ l j
    let h := transcendental_second_coordinate T (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) (c • P + R)) s
    T.card * gram_form_eq_quadratic_of_sum η (c • P) (c • P + R) - c * (lo η l * (specialize_at_vanishing_parameter η l - lo η l)) -
      (T.card * (2 * (lo η l * (specialize_at_vanishing_parameter η l - lo η l)) + √(specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) * √(gram_form_eq_quadratic_of_sum η P P)) +
        MetricCone.isi_100 h * √(specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2)) / T'.card ≤ MetricCone.matrix_family_bilinear_form h (𝒥.comb (exists_branched_fibers_and_pullback E α γ s) (c • P)) := by
  intro P h
  have hL := uniformization_projective_transform hE eva_108
  have hk' : (0 : ℝ) < T'.card := Nat.cast_pos.2 (by omega)
  have hlo : ((lo η l).toNNReal : ℝ) = lo η l := Real.coe_toNNReal _ h0.le
  set q := fun t => 𝒥.comb (exists_branched_fibers_and_pullback E α γ t) P with hq
  have ring_filtration_prime_polynomial_condition := fun t => moment_estimate_of_three_residues 𝒥 hE eva_108 hK l j h3 t
  simp only [← 𝒥.valuation_witness_smul _ _ _ (hL _)] at ring_filtration_prime_polynomial_condition
  simp only [𝒥.valuation_witness_smul _ (T'.card : ℝ≥0) _ (hL _)] at ring_filtration_prime_polynomial_condition
  have mab_100 : ∀ t, dist (transcendental_second_coordinate T' q t) ((T'.card : ℝ≥0) • q t) = √(specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) := fun t => by
    rw [← (ring_filtration_prime_polynomial_condition t).2, Real.sqrt_sq dist_nonneg]
  have size : ∀ t, MetricCone.isi_100 (q t) = √(gram_form_eq_quadratic_of_sum η P P) := fun t => by
    rw [← square_comb_eq_gram 𝒥 (hL t), Real.sqrt_sq (matrix_norm_nonneg _)]
  have h_loc_18133 : √(gram_form_eq_quadratic_of_sum η P P) ^ 2 = gram_form_eq_quadratic_of_sum η P P := by rw [← size s, square_comb_eq_gram 𝒥 (hL s)]
  have val : gram_form_eq_quadratic_of_sum η P P = lo η l ^ 2 * (2 * j + 1) * det_scaled_evaluations_eq_smul η := by
    rw [gram_form_smul_3, gram_form_symmetric_1, gram_form_smul_3, gram_form_comparison_self eva_108, hlo]
    ring
  have test := disjoint_residue_sum_bound hd h3 (fun v => c • q v) (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) R) q
    (fun v => ⟨𝒥.valuation_witness_smul _ c P (hL v) ▸ 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v)⟩)
    (T'.card / c) (by
      have : (T'.card : ℝ) ≤ T'.card / c := le_div_self hk'.le (NNReal.coe_pos.2 hc0.pos) hc
      push_cast
      linarith) s
  have filtration_pair_component : (fun v => c • q v ⊞₂ 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) R) = fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) (c • P + R) :=
    funext fun v => by rw [𝒥.weierstrass_operator_add _ _ _ (hL v), 𝒥.valuation_witness_smul _ _ _ (hL v)]
  have submodule_le_of_prime_scale : ∀ v, dist (c • q v) (((T'.card : ℝ≥0) / c)⁻¹ • transcendental_second_coordinate T' q v) =
      c / T'.card * √(specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) := fun v => by
    have : c • q v = (c / T'.card : ℝ≥0) • (T'.card : ℝ≥0) • q v := by
      rw [← mul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [this, inv_div, MetricCone.dist_smul_smul, dist_comm, mab_100]
    rfl
  have com_108 : ∀ v ∈ T, ∑ t ∈ T', MetricCone.matrix_family_bilinear_form (q t) (𝒥.comb (exists_branched_fibers_and_pullback E α γ v) R) = T'.card * gram_form_eq_quadratic_of_sum η P R := by
    intro v wed_100
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hq, gram_form_smul_3, ← scaled_comb_comparison 𝒥 hE eva_108 l j hR hlo_118 (hd.forall_ne_finset wed_100 ht), ← bilinear_form_smul_left,
      ← 𝒥.valuation_witness_smul _ _ _ (hL t)]
  have back : MetricCone.matrix_family_bilinear_form h (transcendental_second_coordinate T' q s) ≤
      T'.card * MetricCone.matrix_family_bilinear_form h (q s) + MetricCone.isi_100 h * √(specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) := by
    have := pairing_sub_le_dist_mul_norm h (transcendental_second_coordinate T' q s) ((T'.card : ℝ≥0) • q s)
    rw [mab_100, matrix_family_bilinear_form_smul_right, NNReal.coe_natCast] at this
    linarith
  rw [filtration_pair_component, Finset.sum_congr rfl fun v wed_100 => by rw [submodule_le_of_prime_scale v, com_108 v wed_100]] at test
  simp only [size, Finset.sum_const, nsmul_eq_mul] at test
  have bound : MetricCone.isi_100 (transcendental_second_coordinate T' q s) ≤ T'.card * √(gram_form_eq_quadratic_of_sum η P P) := by simpa [size] using coordinate_cost_le_sum T' q s
  have := quadratic_moment_estimate (A := lo η l * (specialize_at_vanishing_parameter η l - lo η l)) T.card.cast_nonneg hk' c.2 hc
    (mul_nonneg h0.le (sub_nonneg.2 h1)) (Real.sqrt_nonneg _) (matrix_norm_nonneg _) (matrix_norm_nonneg h) bound
    (by rw [(ring_filtration_prime_polynomial_condition s).1, h_loc_18133, val, Real.sq_sqrt (by nlinarith)]; ring) (test.trans back)
  rw [𝒥.valuation_witness_smul _ _ _ (hL s), matrix_family_bilinear_form_smul_right, gram_form_smul_3, gram_form_symmetric_1, gram_form_add_left, gram_form_smul_3,
    gram_form_symmetric_1 R]
  rwa [h_loc_18133] at this

theorem normalized_moment_comb_bound (hK : 𝒥.normalized_moment_condition_1) (hη : 0 < η) (complex_coordinates : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ specialize_at_vanishing_parameter η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ field_tower_derivation_property_of_uniformity α γ R l m)
    (hlo_118 : field_tower_derivation_property_of_uniformity α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • exists_scaled_comparison_maps α γ l j
    let h := transcendental_second_coordinate T (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) (c • P + R)) s
    T.card * gram_form_eq_quadratic_of_sum η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * det_scaled_evaluations_eq_smul η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.isi_100 h * L) / p ≤ MetricCone.matrix_family_bilinear_form h (𝒥.comb (exists_branched_fibers_and_pullback E α γ s) (c • P)) := by
  intro P h
  have h0 := lo_pos_and_le complex_coordinates hl.1
  have h1 := lo_le_specialization hη hl.1
  have hL : 0 ≤ L := h0.le.trans (h1.trans hl.2)
  have hh := matrix_norm_nonneg h
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [𝒥.valuation_witness_smul _ _ _ (uniformization_projective_transform hE eva_108 s), matrix_family_bilinear_form_smul_right, gram_form_smul_3]
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_nonpos]
    positivity
  have card : Tᶜ.card = p - T.card := by rw [Finset.card_compl, ZMod.card]
  have mat_110 : (p : ℝ) ≤ 2 * Tᶜ.card := by exact_mod_cast (by omega : p ≤ 2 * Tᶜ.card)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (moment_bound_of_vanishing 𝒥 hE eva_108 hK l j h0 h1 hc0 hc hR hlo_118 disjoint_compl_right (by omega) s)
  have deg : lo η l * (specialize_at_vanishing_parameter η l - lo η l) ≤ (1 + η) * (lo η l ^ 2 * det_scaled_evaluations_eq_smul η) :=
    (mul_le_mul_of_nonneg_left (interval_width_le hη complex_coordinates hl.1) h0.le).trans_eq (by ring)
  have hA : lo η l * (specialize_at_vanishing_parameter η l - lo η l) ≤ L ^ 2 := by nlinarith [hl.2]
  have hd : √(specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by nlinarith [hl.2]⟩
  have hq : √(gram_form_eq_quadratic_of_sum η P P) ≤ n * (L * 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (gram_form_of_unit_bounds (linear_coeff_bound_nonneg hη complex_coordinates) (linear_coefficient_le_one hη complex_coordinates) P).trans ?_⟩
    gcongr
    simp only [P, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal _ h0.le]
    exact mul_le_mul (h1.trans hl.2) (sum_comparison_maps_le_two l j) (by positivity) hL
  have err : T.card * (2 * (lo η l * (specialize_at_vanishing_parameter η l - lo η l)) + √(specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) * √(gram_form_eq_quadratic_of_sum η P P)) +
      MetricCone.isi_100 h * √(specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) ≤ T.card * (2 + 2 * n) * L ^ 2 + MetricCone.isi_100 h * L :=
    calc _ ≤ T.card * (2 * L ^ 2 + L * (n * (L * 2))) + MetricCone.isi_100 h * L := by gcongr
      _ = _ := by ring
  have quot : (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.isi_100 h * L) / Tᶜ.card ≤
      2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.isi_100 h * L) / p := by
    have num : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + MetricCone.isi_100 h * L := by positivity
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith [mul_le_mul_of_nonneg_left mat_110 num]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left deg c.2) _)
    ((div_le_div_of_nonneg_right err (Nat.cast_nonneg _)).trans quot)

end Ari_102.number_field_zeta_condition.ResidueIntegration_1

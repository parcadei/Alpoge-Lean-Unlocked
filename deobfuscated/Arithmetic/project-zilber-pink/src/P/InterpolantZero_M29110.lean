module
public import P.WeightedIrreducibilityBounds_M47776

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidueMeasure_1
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis weighted_atlas_transform

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]

omit [Had_100 X] in
theorem eq_of_pairing_bounds {u w : X} (h : isi_100 u ^ 2 ≤ isi_100 w ^ 2) (h' : isi_100 w ^ 2 ≤ matrix_family_bilinear_form u w) :
    u = w := by
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := u) (y := w), dist_sq_eq_symm_integral u w])

theorem eq_of_midpoint_extremal {x y : X} {r : ℝ} (hx : isi_100 x ^ 2 ≤ r) (hy : isi_100 y ^ 2 ≤ r)
    (h : r ≤ isi_100 (Had_100.mid x y) ^ 2) : x = y := by
  have cn := Had_100.dist_midpoint_sq_le x y 0
  simp only [dist_comm (0 : X), isi_100] at *
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

theorem midpoint_sq_le {x y : X} {r : ℝ} (hx : isi_100 x ^ 2 ≤ r) (hy : isi_100 y ^ 2 ≤ r) :
    isi_100 (Had_100.mid x y) ^ 2 ≤ r := by
  have cn := Had_100.dist_midpoint_sq_le x y 0
  simp only [dist_comm (0 : X)] at cn
  simp only [isi_100] at hx hy ⊢
  nlinarith [sq_nonneg (dist x y)]

theorem le_bilinear_form_midpoint {z x y : X} {r : ℝ} (hx : r ≤ matrix_family_bilinear_form z x) (hy : r ≤ matrix_family_bilinear_form z y) :
    r ≤ matrix_family_bilinear_form z (Had_100.mid x y) := by
  have := pairing_measure_condition z x y (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [Had_100.mid]
  linarith

theorem bilinear_form_lower_bound {t u y : X} {δ : ℝ} (h : isi_100 t ^ 2 ≤ matrix_family_bilinear_form t u) (mab_100 : dist t y ≤ δ) :
    isi_100 y ^ 2 - 3 * isi_100 u * δ - δ ^ 2 ≤ matrix_family_bilinear_form u y := by
  have hδ : 0 ≤ δ := dist_nonneg.trans mab_100
  have local_condition_of_not_dvd : isi_100 t ≤ isi_100 u := by
    nlinarith [abs_le.1 (abs_bilinear_form_le_1 t u), matrix_norm_nonneg t, matrix_norm_nonneg u]
  have hy : isi_100 y ≤ isi_100 t + δ := by unfold isi_100; linarith [dist_triangle y t 0, dist_comm y t]
  rw [matrix_family_pairing_comm] at h
  nlinarith [pairing_sub_le_dist_mul_norm u t y, mul_le_mul_of_nonneg_left mab_100 (matrix_norm_nonneg u), matrix_norm_nonneg y]

omit [Had_100 X] in
theorem bilinear_bound_transfer {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * isi_100 w' ^ 2 ≤ matrix_family_bilinear_form u w') :
    isi_100 w ^ 2 ≤ matrix_family_bilinear_form u w := by
  choose! w' mab_100 bound using h
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))
  have lin : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul C
  have conv : Tendsto w' (𝓝[>] 0) (𝓝 w) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (small.mono fun t ht => mab_100 t ht.1 ht.2) lin
  have ci : Continuous fun x : X => matrix_family_bilinear_form u x :=
    continuous_bilinear_form_1.comp (continuous_const.prodMk continuous_id)
  have cn : Continuous fun x : X => isi_100 x := continuous_id.dist continuous_const
  refine le_of_tendsto_of_tendsto ?_ ((ci.tendsto w).comp conv)
    (small.mono fun t ht => bound t ht.1 ht.2)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lin).mul
    ((cn.tendsto w).comp conv |>.pow 2)

end Cone

section FixedPairDecomposition
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c)
include hab hac hbc

theorem finite_modification_local_test_le {z : OnePoint K → M.F} (adj_100 : Mri_100.compatible_ring_filtrations (z a) (z c)) (s : OnePoint K) :
    isi_100 (finite_point_modification p {a, b, c} z s) ≤ isi_100 (z b) := by
  set z₀ := Function.update z b 0
  have zero : finite_point_modification p {a, b, c} z₀ s = 0 := by
    rw [finite_point_modification_stable p z₀ s (N := {a, c}) (by intro v; simp; tauto) fun v wed_100 hn => by
      obtain rfl : v = b := by simp at wed_100 hn; tauto
      simp [z₀], finite_modification_pair p z₀ s hac, show z₀ a = z a from Function.update_of_ne hab _ _,
      show z₀ c = z c from Function.update_of_ne hbc.symm _ _]
    exact adj_100
  simpa [hab, hac, hbc, z₀, isi_100, hbc.symm, zero] using dist_finite_modification_le p {a, b, c} z z₀ s

theorem weighted_pair_congr {z z' : OnePoint K → M.F} {V V' : M.F} (hV : Mri_100.compatible_ring_filtrations V V')
    (adj_100 : Mri_100.compatible_ring_filtrations (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), Mri_100.weighted_witt_matrix_condition V V' (z v)) (ha : z' a = z a)
    (hb : z' b = z b) (hc : z' c = z c ⊞₂ V) : isi_100 (linear_relation_space p {a, b, c} z') ≤ isi_100 (V ⊞₂ z b) := by
  set N : Finset (OnePoint K) := {a, b, c}
  set h := finite_point_modification p N z a
  have shift : finite_point_modification p N z' a = h ⊞₂ V := by
    have e := finite_modification_add_smul p N z a hV hk (Pi.single c 1)
    simp [N] at e
    rw [← e]
    refine finite_point_modification_congr p N z' _ a fun v wed_100 => ?_
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at wed_100
    rcases wed_100 with rfl | rfl | rfl <;> simp [*]
  have sum := sum_pairing_le_modified_pairing p N z a V'
  have level_seven_fiber_relations := pairing_box_add_of_opposite V (z a) (z c)
  rw [show z a ⊞₂ z c = 0 from adj_100, show matrix_family_bilinear_form V (0 : M.F) = 0 by simp [matrix_family_bilinear_form, isi_100]] at level_seven_fiber_relations
  simp [N, hab, hac, hbc] at sum
  have prod : matrix_family_bilinear_form h V ≤ matrix_family_bilinear_form (z b) V := by
    linarith [(hV.filtration_split_iff _).1 (hk a (by simp [N])), (hV.filtration_split_iff _).1 (hk b (by simp [N])),
      (hV.filtration_split_iff _).1 (hk c (by simp [N])), matrix_family_pairing_comm V (z a),
      matrix_family_pairing_comm V (z c), bilinear_add_nonpos_of_sum_zero hV h]
  rw [finite_modification_invariant p N z' a, shift]
  refine (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_add_sq_1, norm_add_sq_1, matrix_family_pairing_comm V (z b)]
  nlinarith [matrix_norm_nonneg h, finite_modification_local_test_le p hab hac hbc adj_100 a]

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem linear_relation_pairing_bound {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F}
    (e : ∀ v ∈ N, z' v = z v ⊞₂ r v) (pos : ∀ v ∈ N, ∀ s, 0 ≤ matrix_family_bilinear_form (r v) (finite_point_modification p N z s)) :
    isi_100 (linear_relation_space p N z) ^ 2 ≤ matrix_family_bilinear_form (linear_relation_space p N z) (linear_relation_space p N z') := by
  have H := transcendental_submodule_condition p N z
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  have h_le_2792 : ∀ v ∈ N, 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (r v)) (linear_relation_space p N z) := fun v wed_100 =>
    ge_of_tendsto' (TranscendentalParameter.tendsto_specialized_pairing _ _) fun s => by
      rw [TranscendentalParameter.recover_lattice_coordinate, finite_fiber_map_eq_modification]; exact pos v wed_100 s
  have step : ∀ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (z v) (linear_relation_space p N z) ≤ TranscendentalParameter.estimate_of_single_depth_weight v (z' v) (linear_relation_space p N z) := fun v wed_100 => by
    rw [e v wed_100]; linarith [TranscendentalParameter.estimate_add_limit_le_translate (linear_relation_space p N z) v (z v) (r v), h_le_2792 v wed_100]
  have deg : TranscendentalParameter.PolynomialGrowthFiltration N z (linear_relation_space p N z) ≤ TranscendentalParameter.PolynomialGrowthFiltration N z' (linear_relation_space p N z) := by
    unfold TranscendentalParameter.PolynomialGrowthFiltration; linarith [Finset.sum_le_sum step]
  linarith [H.eq, (transcendental_submodule_condition p N z').le _ H.fin]

end FixedPairDecomposition

section coprime_plane_polynomial_conditions
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (a b c : M.F)

theorem zero_ne_infinity : ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ≠ ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) :=
  fun h => _root_.zero_ne_one (OnePoint.coe_injective h)

theorem interpolant_zero : theta_triple_profile a b c ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = a := by
  simp [theta_triple_profile]

theorem interpolant_one : theta_triple_profile a b c ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = b := by
  simp [theta_triple_profile]

theorem interpolant_infty : theta_triple_profile a b c OnePoint.infty = c := by
  simp [theta_triple_profile]

variable {a b c}
theorem theta_triple_profile_satisfies {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (padic_matrix_set_transform p)) :
    P (theta_triple_profile a b c v) := by
  unfold theta_triple_profile; split_ifs <;> assumption

theorem theta_triple_profile_add (a' b' c' : M.F) (v : OnePoint (padic_matrix_set_transform p)) :
    theta_triple_profile (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = theta_triple_profile a b c v ⊞₂ theta_triple_profile a' b' c' v := by
  unfold theta_triple_profile; split_ifs <;> rfl

variable {V V' : M.F} (hV : Mri_100.compatible_ring_filtrations V V') (mem_level_three_of_related : Mri_100.weighted_witt_matrix_condition V V' a) (analytic_growth_bound_of_local_estimates : Mri_100.weighted_witt_matrix_condition V V' b)
  (dot_product_ad_eq : Mri_100.weighted_witt_matrix_condition V V' c)
include hV mem_level_three_of_related analytic_growth_bound_of_local_estimates dot_product_ad_eq

theorem theta_profile_bound_right (adj_100 : Mri_100.compatible_ring_filtrations a c) :
    isi_100 (linear_relation_space p (projective_residue_finset p) (theta_triple_profile a b (c ⊞₂ V))) ≤ isi_100 (V ⊞₂ b) := by
  classical
  have := weighted_pair_congr p zero_ne_infinity (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := theta_triple_profile a b c) (z' := theta_triple_profile a b (c ⊞₂ V)) hV (by rwa [interpolant_zero, interpolant_infty])
    (fun v _ => theta_triple_profile_satisfies mem_level_three_of_related analytic_growth_bound_of_local_estimates dot_product_ad_eq v) (by simp [theta_triple_profile]) (by simp [theta_triple_profile]) (by simp [theta_triple_profile])
  rw [interpolant_one] at this
  convert this using 4
  unfold projective_residue_finset; rfl

theorem theta_profile_bound_left (adj_100 : Mri_100.compatible_ring_filtrations b c) :
    isi_100 (linear_relation_space p (projective_residue_finset p) (theta_triple_profile a b (c ⊞₂ V))) ≤ isi_100 (V ⊞₂ a) := by
  classical
  have := weighted_pair_congr p zero_ne_infinity.symm (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := theta_triple_profile a b c) (z' := theta_triple_profile a b (c ⊞₂ V)) hV (by rwa [interpolant_one, interpolant_infty])
    (fun v _ => theta_triple_profile_satisfies mem_level_three_of_related analytic_growth_bound_of_local_estimates dot_product_ad_eq v) (by simp [theta_triple_profile]) (by simp [theta_triple_profile]) (by simp [theta_triple_profile])
  rw [interpolant_zero, Finset.insert_comm] at this
  convert this using 4
  unfold projective_residue_finset; rfl

end coprime_plane_polynomial_conditions

theorem finite_modification_preserves_boundedness {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ : Type} {Z : characteristic_locus → Γ}
    {N : Finset (OnePoint (padic_matrix_set_transform p))} {z : OnePoint (padic_matrix_set_transform p) → W.M.F} (hz : ∀ v ∈ N, bou_100 Z (z v))
    (s) : bou_100 Z (finite_point_modification p N z s) := fun g hg =>
  (measure_hom_of_singleton_bounds p N z s (W.act.hom g) (W.ratio_multiplier_eq g Unit)).symm.trans
    (finite_point_modification_congr p N _ _ s fun v wed_100 => hz v wed_100 g hg)

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidueMeasure_1

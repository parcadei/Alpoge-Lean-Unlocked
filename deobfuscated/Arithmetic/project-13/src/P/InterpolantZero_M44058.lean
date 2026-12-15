module
public import P.WeightedIrreducibilityBounds_M30832

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeResidueMeasure_1
open MetricCone PrimeLocalAnalysis weighted_atlas_transform

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]

omit [Had_100 X] in
theorem eq_of_pairing_bounds {u w : X} (h : isi_100 u ^ 2 ≤ isi_100 w ^ 2) (h' : isi_100 w ^ 2 ≤ matrix_family_bilinear_form u w) : u = w :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_sq_eq_symm_integral u w]) (sq_nonneg _)))

theorem eq_of_midpoint_extremal {x y : X} {r : ℝ} (hx : isi_100 x ^ 2 ≤ r) (hy : isi_100 y ^ 2 ≤ r) (h : r ≤ isi_100 (Had_100.mid x y) ^ 2) :
    x = y := by
  have cn := Had_100.dist_midpoint_sq_le x y 0
  simp only [dist_comm (0 : X)] at cn
  change isi_100 _ ^ 2 ≤ (isi_100 x ^ 2 + isi_100 y ^ 2) / 2 - _ at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem midpoint_sq_le {x y : X} {r : ℝ} (hx : isi_100 x ^ 2 ≤ r) (hy : isi_100 y ^ 2 ≤ r) :
    isi_100 (Had_100.mid x y) ^ 2 ≤ r := by
  have cn := Had_100.dist_midpoint_sq_le x y 0
  simp only [dist_comm (0 : X)] at cn
  change isi_100 _ ^ 2 ≤ (isi_100 x ^ 2 + isi_100 y ^ 2) / 2 - _ at cn
  linarith [sq_nonneg (dist x y)]

theorem le_bilinear_form_midpoint {z x y : X} {r : ℝ} (hx : r ≤ matrix_family_bilinear_form z x) (hy : r ≤ matrix_family_bilinear_form z y) : r ≤ matrix_family_bilinear_form z (Had_100.mid x y) := by
  rw [midpoint_eq_half_smul_sum, matrix_family_bilinear_form_smul_right]
  push_cast
  linarith [pairing_box_add_of_opposite z x y]

theorem bilinear_form_lower_bound {t u y : X} {δ : ℝ} (h : isi_100 t ^ 2 ≤ matrix_family_bilinear_form t u) (mab_100 : dist t y ≤ δ) :
    isi_100 y ^ 2 - 3 * isi_100 u * δ - δ ^ 2 ≤ matrix_family_bilinear_form u y := by
  have t0 := matrix_norm_nonneg t
  have u0 := matrix_norm_nonneg u
  have δ0 : 0 ≤ δ := dist_nonneg.trans mab_100
  have short : isi_100 t ≤ isi_100 u := by
    have := h.trans ((le_abs_self _).trans (abs_bilinear_form_le_1 t u))
    rcases t0.eq_or_lt with e | pos
    · exact e ▸ u0
    · exact le_of_mul_le_mul_left (by rwa [← pow_two]) pos
  have exi_200 : isi_100 y ≤ isi_100 t + δ := (dist_triangle_left y 0 t).trans (by rw [add_comm]; exact add_le_add le_rfl mab_100)
  have sq := pow_le_pow_left₀ (matrix_norm_nonneg y) exi_200 2
  have exists_eval_growth_lipschitz := (pairing_sub_le_dist_mul_norm u t y).trans (mul_le_mul_of_nonneg_left mab_100 u0)
  rw [matrix_family_pairing_comm u t] at exists_eval_growth_lipschitz
  nlinarith [mul_le_mul_of_nonneg_right short δ0]

omit [Had_100 X] in
theorem bilinear_bound_transfer {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * isi_100 w' ^ 2 ≤ matrix_family_bilinear_form u w') :
    isi_100 w ^ 2 ≤ matrix_family_bilinear_form u w := by
  have small : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by simp)
  choose w' mab_100 le using fun n : ℕ => h (1 / (n + 1)) (by positivity) (small n)
  have zero : Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have lim : Tendsto w' atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) mab_100 zero)
  have left := (zero.const_sub 1).mul ((lim.dist (tendsto_const_nhds (x := (0 : X)))).pow 2)
  rw [sub_zero, one_mul] at left
  exact le_of_tendsto_of_tendsto' left
    ((continuous_bilinear_form_1.tendsto (u, w)).comp (tendsto_const_nhds.prodMk_nhds lim)) le
end Cone

section FixedPairDecomposition
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

theorem finite_modification_local_test_le {z : OnePoint K → M.F} (adj_100 : Mri_100.compatible_ring_filtrations (z a) (z c)) (s : OnePoint K) :
    isi_100 (finite_point_modification p {a, b, c} z s) ≤ isi_100 (z b) := by
  have zero : finite_point_modification p {a, b, c} (Function.update z b 0) s = 0 := by
    rw [finite_point_modification_stable p _ _ (N := {a, c}) (by simp [Finset.insert_subset_iff]), finite_modification_pair p _ _ hac,
      Function.update_of_ne hab, Function.update_of_ne hbc.symm, adj_100]
    intro v wed_100 hv'
    obtain rfl : v = b := by simpa [not_or.1 (show ¬(v = a ∨ v = c) by simpa using hv')] using wed_100
    exact Function.update_self ..
  have exists_eval_growth_lipschitz := dist_finite_modification_le p {a, b, c} z (Function.update z b 0) s
  rw [zero, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, Function.update_of_ne hab,
    Function.update_of_ne hbc.symm, Function.update_self, dist_self, dist_self, zero_add, add_zero] at exists_eval_growth_lipschitz
  exact exists_eval_growth_lipschitz

theorem weighted_pair_congr {z z' : OnePoint K → M.F} {V V' : M.F} (hV : Mri_100.compatible_ring_filtrations V V') (adj_100 : Mri_100.compatible_ring_filtrations (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), Mri_100.weighted_witt_matrix_condition V V' (z v)) (ha : z' a = z a) (hb : z' b = z b)
    (hc : z' c = z c ⊞₂ V) : isi_100 (linear_relation_space p {a, b, c} z') ≤ isi_100 (V ⊞₂ z b) := by
  have sum : ∀ f : OnePoint K → ℝ, ∑ v ∈ {a, b, c}, f v = f a + (f b + f c) := fun f => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have keep : finite_point_modification p {a, b, c} z' a = finite_point_modification p {a, b, c} z a ⊞₂ V := by
    have := finite_modification_add_smul p {a, b, c} z a hV hk fun v => if v = c then 1 else 0
    rw [Finset.sum_ite_eq', ite_eq_left (by simp), one_smul] at this
    rw [← this]
    refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at wed_100
    rcases wed_100 with rfl | rfl | rfl <;> simp [*]
  have up := hV.bilinear_le_adjoint_transform (finite_point_modification p {a, b, c} z a)
  have pos := sum_pairing_le_modified_pairing p {a, b, c} z a V'
  have mem_level_three_of_related := (hV.filtration_split_iff _).1 (hk a (by simp))
  have analytic_growth_bound_of_local_estimates := (hV.filtration_split_iff _).1 (hk b (by simp))
  have dot_product_ad_eq := (hV.filtration_split_iff _).1 (hk c (by simp))
  have level_seven_fiber_relations := adj_100.bilinear_le_adjoint_transform V
  have short := pow_le_pow_left₀ (matrix_norm_nonneg _) (finite_modification_local_test_le p hab hac hbc adj_100 a) 2
  rw [sum] at pos
  rw [matrix_family_pairing_comm V, matrix_family_pairing_comm V] at level_seven_fiber_relations
  refine (sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 ?_
  rw [finite_modification_invariant p _ _ a, keep, norm_add_sq_1, norm_add_sq_1, matrix_family_pairing_comm V]
  linarith

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem linear_relation_pairing_bound {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F} (e : ∀ v ∈ N, z' v = z v ⊞₂ r v)
    (pos : ∀ v ∈ N, ∀ s, 0 ≤ matrix_family_bilinear_form (r v) (finite_point_modification p N z s)) : isi_100 (linear_relation_space p N z) ^ 2 ≤ matrix_family_bilinear_form (linear_relation_space p N z) (linear_relation_space p N z') := by
  have H := transcendental_submodule_condition p N z
  refine H.eq.ge.trans (le_trans ?_ ((transcendental_submodule_condition p N z').le _ H.fin))
  refine sub_le_sub_right (Finset.sum_le_sum fun v wed_100 => ?_) _
  have com_108 : 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (r v)) (linear_relation_space p N z) :=
    ge_of_tendsto' (TranscendentalParameter.tendsto_specialized_pairing _ _) fun s => by rw [TranscendentalParameter.recover_lattice_coordinate, finite_fiber_map_eq_modification]; exact pos v wed_100 s
  rw [e v wed_100]
  linarith [TranscendentalParameter.estimate_add_limit_le_translate (linear_relation_space p N z) v (z v) (r v)]
end FixedPairDecomposition

section coprime_plane_polynomial_conditions
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (a b c : M.F)

theorem zero_ne_infinity : ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ≠ ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) :=
  fun e => _root_.zero_ne_one (OnePoint.coe_injective e)
theorem interpolant_zero : theta_triple_profile a b c ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = a := ite_eq_left rfl
theorem interpolant_one : theta_triple_profile a b c ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = b := by
  rw [theta_triple_profile, ite_eq_right zero_ne_infinity.symm, ite_eq_left rfl]
theorem interpolant_infty : theta_triple_profile a b c OnePoint.infty = c := by
  rw [theta_triple_profile, ite_eq_right (OnePoint.infty_ne_coe _), ite_eq_right (OnePoint.infty_ne_coe _)]
variable {a b c}
theorem theta_triple_profile_satisfies {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (padic_matrix_set_transform p)) : P (theta_triple_profile a b c v) := by
  unfold theta_triple_profile
  split_ifs <;> assumption
theorem theta_triple_profile_add (a' b' c' : M.F) (v : OnePoint (padic_matrix_set_transform p)) :
    theta_triple_profile (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = theta_triple_profile a b c v ⊞₂ theta_triple_profile a' b' c' v := by
  unfold theta_triple_profile
  split_ifs <;> rfl

variable {V V' : M.F} (hV : Mri_100.compatible_ring_filtrations V V') (mem_level_three_of_related : Mri_100.weighted_witt_matrix_condition V V' a) (analytic_growth_bound_of_local_estimates : Mri_100.weighted_witt_matrix_condition V V' b) (dot_product_ad_eq : Mri_100.weighted_witt_matrix_condition V V' c)
include hV mem_level_three_of_related analytic_growth_bound_of_local_estimates dot_product_ad_eq
theorem theta_profile_bound_right (adj_100 : Mri_100.compatible_ring_filtrations a c) : isi_100 (linear_relation_space p (projective_residue_finset p) (theta_triple_profile a b (c ⊞₂ V))) ≤ isi_100 (V ⊞₂ b) := by
  classical
  have := weighted_pair_congr p zero_ne_infinity (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := theta_triple_profile a b c)
    (z' := theta_triple_profile a b (c ⊞₂ V)) hV (by rwa [interpolant_zero, interpolant_infty]) (fun v _ => theta_triple_profile_satisfies mem_level_three_of_related analytic_growth_bound_of_local_estimates dot_product_ad_eq v)
    (by rw [interpolant_zero, interpolant_zero]) (by rw [interpolant_one, interpolant_one]) (by rw [interpolant_infty, interpolant_infty])
  rw [interpolant_one] at this
  convert this
  ext v
  simp [projective_residue_finset]
theorem theta_profile_bound_left (adj_100 : Mri_100.compatible_ring_filtrations b c) : isi_100 (linear_relation_space p (projective_residue_finset p) (theta_triple_profile a b (c ⊞₂ V))) ≤ isi_100 (V ⊞₂ a) := by
  classical
  have := weighted_pair_congr p zero_ne_infinity.symm (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := theta_triple_profile a b c)
    (z' := theta_triple_profile a b (c ⊞₂ V)) hV (by rwa [interpolant_one, interpolant_infty]) (fun v _ => theta_triple_profile_satisfies mem_level_three_of_related analytic_growth_bound_of_local_estimates dot_product_ad_eq v)
    (by rw [interpolant_one, interpolant_one]) (by rw [interpolant_zero, interpolant_zero]) (by rw [interpolant_infty, interpolant_infty])
  rw [interpolant_zero] at this
  convert this
  ext v
  simp [projective_residue_finset, or_left_comm]
end coprime_plane_polynomial_conditions

theorem finite_modification_preserves_boundedness {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ : Type} {Z : characteristic_locus → Γ} {N : Finset (OnePoint (padic_matrix_set_transform p))}
    {z : OnePoint (padic_matrix_set_transform p) → W.M.F} (hz : ∀ v ∈ N, bou_100 Z (z v)) (s) : bou_100 Z (finite_point_modification p N z s) := fun g hg =>
  (measure_hom_of_singleton_bounds p _ _ _ (W.act.hom g) (W.ratio_multiplier_eq g Unit)).symm.trans (finite_point_modification_congr p _ _ _ _ fun v wed_100 => hz v wed_100 g hg)

end Ari_102.Pri_101.PrimeResidueMeasure_1

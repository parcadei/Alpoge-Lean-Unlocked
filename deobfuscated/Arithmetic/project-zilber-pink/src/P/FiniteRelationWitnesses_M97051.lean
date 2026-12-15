import P.ExistsUniformValuationBoundOfIsAlgebra_M72813
import P.MapPowAndAevalOfMapMulRight_M29272
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.B
open Matrix Complex Filter Topology Metric
open SiegelGeometry (ex)
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition zilber_pink_height_bound_13 analytic_matrix_condition_17)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients local_parameter_action_1)
open finite_scale_index.analytic_on_complex_ball.Y (map_pow_and_aeval_of_map_mul_right mono product_automorphism_of_coordinates action_iff_mul_action e_two_zero)
variable {D : IsHypersurfacePresentation}

def prime_transform_condition (g : transform_compatible D.n ℂ) (C : ℝ) (c : ℕ) : Prop := ∀ y ∈ D.X,
  (∀ γ, real_matrix_condition D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
    (∀ φ ∈ s, ∃ γ, real_matrix_condition D.L D.y₀ γ ∧ (φ = fun x => D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) x.1) ∧ ‖D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) y‖ ≤ T) →
      (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
abbrev FiniteRelationWitnesses (M : ℕ) (g : transform_compatible D.n ℂ) : Type := {φ : D.X → ℂ // ∃ γ ∈ D.norm_kronecker_eq_mul M, φ = fun x => D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) x.1}
theorem int_cast_matrix_mul (γ δ : matrix_transformation_group D.n) : local_parameter D (γ * δ) = local_parameter D γ * local_parameter D δ := Sym_100.B.lift_mul_eq_lift_add γ δ
theorem strict_valuation_product_bounds : local_parameter D 1 = 1 := Sym_100.B.matrix_lift_one

theorem exists_etale_chart_auxiliary (cn : smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) (cont_diff_at_smul_fderiv_apply : analytic_matrix_condition_2) (M : ℕ) {g : transform_compatible D.n ℂ} {C : ℝ} {c : ℕ} (h : prime_transform_condition g C c) :
    ∃ (ι : Type) (G : ι → transform_compatible D.n ℂ) (i₁ : ι), (∀ y ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (G i₁) y = D.automorphy_factor_pow_ne_zero_and_continuous g y ∧ ∀ i, D.automorphy_factor_pow_ne_zero_and_continuous (G i) y ≠ 0) ∧
      ∀ k, 2 * c + 2 ≤ k → D.OrthogonalTripotentDecomposition M k (fun y => ∑' i, 1 / D.automorphy_factor_pow_ne_zero_and_continuous (G i) y ^ k) ∧
        ∀ y ∈ D.X, Summable fun i => ‖1 / D.automorphy_factor_pow_ne_zero_and_continuous (G i) y ^ k‖ := by
  choose γ hγ eγ using fun φ : FiniteRelationWitnesses M g => φ.2
  have ia := fun δ (h : δ ∈ D.norm_kronecker_eq_mul M) => (((lv D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (local_parameter_action_1 (ia δ h)).1 y hy _ ((local_parameter_action_1 (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((local_parameter_action_1 (ia δ h)).2.2 y hy).1
  refine ⟨_, fun i => g * local_parameter D (γ i), ⟨_, 1, one_mem _, rfl⟩, fun y hy => ⟨?_, fun i e => ?_⟩, fun k hk => ?_⟩
  · refine (ev _ y hy).trans ?_
    show D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D 1) y = _
    rw [strict_valuation_product_bounds, mul_one]
  · have := (h y hy).1 _ (ia _ (hγ i))
    rw [show D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) y = 0 from e, norm_zero, mul_zero] at this
    exact absurd this (by norm_num)
  obtain ⟨s1, s2⟩ := cont_diff_at_smul_fderiv_apply D _ (fun i => g * local_parameter D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1
    one_pos).elim fun _ h => (h y rfl).1⟩
  obtain ⟨r, is_analytic_over_of_involution_preserving⟩ : ∃ r : ∀ δ ∈ D.norm_kronecker_eq_mul M, FiniteRelationWitnesses M g → FiniteRelationWitnesses M g, ∀ δ h i, ∀ x ∈ D.X,
      D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ (r δ h i))) x = D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, is_analytic_over_of_involution_preserving _ _ _ _ x.2, int_cast_matrix_mul, ← mul_assoc, (co δ' h' _ x.2).2.1, is_analytic_over_of_involution_preserving _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← int_cast_matrix_mul, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) (arithmeticAction_1 δ y) ^ k = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ) y ^ k * ∑' i, 1 / D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, is_analytic_over_of_involution_preserving _ _ _ _ hy, int_cast_matrix_mul, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

theorem val (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (cn : smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) (cont_diff_at_smul_fderiv_apply : analytic_matrix_condition_2) (M : ℕ) {g : transform_compatible D.n ℂ} {C : ℝ} {c : ℕ} (h : prime_transform_condition g C c)
    (a : D.CompactDomainData) (hg : ∀ z, D.exi_101 D.y₀ * g * D.e2 (a.complex_linear_combination_1 z) = D.exi_101 D.y₀ * g) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) :
    ∃ k f l, 0 < k ∧ D.OrthogonalTripotentDecomposition M k f ∧ l ≠ 0 ∧ ∀ y : ℝ → complex_coordinate_condition D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.PeriodUniformization (a.complex_linear_combination_1 fun _ => I * t) x (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun _ => I * t)) x ^ k) atTop (𝓝 l) := by
  obtain ⟨ι, G, i₁, h1, h2⟩ := exists_etale_chart_auxiliary cn lv cont_diff_at_smul_fderiv_apply M h
  choose p hp using fun i => map_pow_and_aeval_of_map_mul_right a (G i) 1 x
  have hp : ∀ i ζ, (p i).eval ζ = D.automorphy_factor_pow_ne_zero_and_continuous (G i * D.e2 (a.complex_linear_combination_1 fun _ => ζ)) x := fun i ζ => (hp i ζ).trans (by
    rw [show (ζ • 1 : Fin a.m → ℂ) = fun _ => ζ from funext fun _ => mul_one ζ])
  choose l hl using fun i => uniform_bound_of_projective_generators (p i)
  have co := fun z y t => (cn D).1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse a z) x hx y t
  have ne : ∀ i (ζ : ℂ), 0 ≤ ζ.im → (p i).eval ζ ≠ 0 := fun i ζ hζ => by
    obtain ⟨y, t⟩ := a.pos (fun _ => ζ) (fun _ => hζ) x hx
    rw [hp, (co _ y t).2.1]
    exact mul_ne_zero ((h1 y t.1).2 i) (co _ y t).1
  have norm_sq_mul_pow_le_sum_of_squares : ∀ t : ℝ, 0 ≤ t → ∀ i, ‖((p i).eval (I * t))⁻¹‖ ≤ ‖D.automorphy_factor_pow_ne_zero_and_continuous (G i) x‖⁻¹ := fun t ht i => by
    have := mono ((p i).comp (Polynomial.X * Polynomial.C (t : ℂ))) fun ζ hζ => by
      rw [Polynomial.eval_comp]
      exact ne i _ (by simpa using mul_nonneg ht hζ)
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, zero_mul] at this
    rw [hp i 0, show (a.complex_linear_combination_1 fun _ => 0) = 0 by simp [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1], e_two_zero, mul_one] at this
    rw [norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 ((h1 x hx).2 i)) this
  have nm : ∀ k i, ‖D.automorphy_factor_pow_ne_zero_and_continuous (G i) x‖⁻¹ ^ k = ‖1 / D.automorphy_factor_pow_ne_zero_and_continuous (G i) x ^ k‖ := fun k i => by
    rw [one_div, norm_inv, norm_pow, inv_pow]
  have l1 : l i₁ ≠ 0 := by
    rw [tendsto_nhds_unique (hl i₁) (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      congrArg Inv.inv (show D.automorphy_factor_pow_ne_zero_and_continuous g x = _ from ?_)))]
    · exact inv_ne_zero ((h1 x hx).1 ▸ (h1 x hx).2 i₁)
    · obtain ⟨y, t⟩ := a.pos (fun _ => I * t) (fun _ => by simpa using ht) x hx
      rw [hp, (co _ y t).2.1, (h1 y t.1).1, ← (co _ y t).2.1, IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, ← mul_assoc (D.exi_101 D.y₀), hg]
  obtain ⟨m, hm⟩ := exists_uniform_valuation_bound_of_is_algebraic l (2 * c + 2) (Summable.of_nonneg_of_le (fun _ => by positivity) (fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_tendsto (hl i).norm ((eventually_ge_atTop 0).mono fun t ht => norm_sq_mul_pow_le_sum_of_squares t ht i))
      _).trans_eq (nm _ i)) ((h2 _ le_rfl).2 x hx)) l1
  obtain ⟨f1, f2⟩ := h2 (2 * c + 2 + m) (Nat.le_add_right _ _)
  refine ⟨_, _, _, by omega, f1, hm, fun y hy => (tendsto_tsum_of_dominated_convergence (f2 x hx)
    (fun i => (hl i).pow _) ((eventually_ge_atTop 0).mono fun t ht i => ?_)).congr'
      ((eventually_ge_atTop 0).mono fun t ht => ?_)⟩
  · rw [norm_pow, ← nm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sq_mul_pow_le_sum_of_squares t ht i) _
  · refine Eq.trans (tsum_congr fun i => ?_) tsum_div_const
    rw [hp, (co _ _ (hy t ht)).2.1, inv_pow, mul_pow, div_div, one_div]

theorem intermediate_field_ideal_bound (M : ℕ) (z : ℂ) : ‖ex (z / (2 * M))‖ = Real.exp (-(Real.pi / M * z.im)) := by
  rw [ex, norm_exp, show 2 * (Real.pi : ℂ) * I * (z / (2 * M)) = ((Real.pi / M : ℝ) : ℂ) * (I * z) by push_cast; ring,
    re_ofReal_mul]
  simp

theorem mab_100 (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (cn : smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : finite_family_type) {M : ℕ} (M0 : 0 < M) (a : D.CompactDomainData) {x₀ : complex_coordinate_condition D.n ℝ}
    (hx : x₀ ∈ D.X) {k f} {l : ℂ} (hf : D.OrthogonalTripotentDecomposition M k f) (analytic_at_of_local_condition : l ≠ 0)
    (h : ∀ y : ℝ → complex_coordinate_condition D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.PeriodUniformization (a.complex_linear_combination_1 fun _ => I * t) x₀ (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun _ => I * t)) x₀ ^ k) atTop (𝓝 l)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, R ≤ (z j).im) → D.PeriodUniformization (a.complex_linear_combination_1 z) x y →
      ‖l‖ / 2 * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ^ k ≤ ‖f y‖ := by
  obtain ⟨η, eta_pos, O, def_101, ist_100, -, H⟩ := matrix_lattice_of_coprime_level D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  obtain ⟨Θ, ana_103, e, -⟩ := H k f hf
  have matrix_criterion_of_valuation_reduction : D.co D.y₀ x₀ ∈ O := ist_100 ⟨_, rfl, rfl⟩
  have matrix_reduction_of_auxiliary_bounds := (ana_103 (0, D.co D.y₀ x₀) ⟨mem_ball_self (Real.exp_pos _), matrix_criterion_of_valuation_reduction⟩).continuousAt
  have pM : 0 < Real.pi / M := div_pos Real.pi_pos (Nat.cast_pos.2 M0)
  have cartan_sum_bracket_generators : Tendsto (fun t : ℝ => Real.exp (-(Real.pi / M * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop pM)
  choose! y hy using fun (t : ℝ) (ht : 0 ≤ t) => a.pos (fun _ => I * t) (fun _ => by simpa using ht) x₀ hx
  have v : Θ (0, D.co D.y₀ x₀) = l := by
    refine tendsto_nhds_unique ((matrix_reduction_of_auxiliary_bounds.tendsto.comp ((tendsto_pi_nhds.2 fun _ => ?_ :
      Tendsto (fun (t : ℝ) (_ : Fin a.m) => ex (I * t / (2 * M))) atTop (𝓝 0)).prodMk_nhds tendsto_const_nhds)).congr'
        ((eventually_ge_atTop 0).mono fun t ht => ?_)) (h y hy)
    · exact tendsto_zero_iff_norm_tendsto_zero.2 (cartan_sum_bracket_generators.congr fun t => by rw [intermediate_field_ideal_bound]; simp)
    · exact eq_div_of_mul_eq (pow_ne_zero _ ((cn D).1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) x₀ hx _ (hy t ht)).1)
        (e x₀ hx matrix_criterion_of_valuation_reduction (fun _ => I * t) _ (fun _ => by simpa using (neg_lt_zero.2 eta_pos).trans_le ht) (hy t ht))
  have := matrix_reduction_of_auxiliary_bounds.norm.eventually (lt_mem_nhds (show ‖l‖ / 2 < ‖Θ (0, D.co D.y₀ x₀)‖ from v ▸ half_lt_self (norm_pos_iff.2 (v ▸ analytic_at_of_local_condition))))
  rw [nhds_prod_eq] at this
  obtain ⟨A, hA, B, hB, AB⟩ := eventually_prod_iff.1 this
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.eventually_nhds_iff.1 hA
  obtain ⟨R, local_pair_relation, hR⟩ := ((eventually_ge_atTop 0).and (cartan_sum_bracket_generators.eventually (gt_mem_nhds tendsto_inv_pow_at_top_zero))).exists
  refine ⟨R, local_pair_relation, ?_⟩
  filter_upwards [(((ch D).1 _ exists_bounded_polynomial_coefficients).1 x₀ hx).eventually (hB.and (def_101.mem_nhds matrix_criterion_of_valuation_reduction)), self_mem_nhdsWithin] with x b hX z y hz t
  rw [← e x hX b.2 z y (fun j => (neg_lt_zero.2 eta_pos).trans_le (local_pair_relation.trans (hz j))) t, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right (AB (hr ?_) b.1).le (by positivity)
  rw [dist_zero_right, pi_norm_lt_iff tendsto_inv_pow_at_top_zero]
  exact fun j => (intermediate_field_ideal_bound M _).trans_lt
    ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hz j) pM.le))).trans_lt hR)

theorem comp (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (a : D.CompactDomainData) {z z' : Fin a.m → ℂ} {x x' y} (hx : x ∈ D.X) (t : D.PeriodUniformization (a.complex_linear_combination_1 z') x x') :
    D.PeriodUniformization (a.complex_linear_combination_1 z) x' y ↔ D.PeriodUniformization (a.complex_linear_combination_1 (z + z')) x y := by
  have := action_iff_mul_action weighted_projectors_mul_inverse hx (product_automorphism_of_coordinates weighted_projectors_mul_inverse a z') t (y' := y) (product_automorphism_of_coordinates weighted_projectors_mul_inverse a z)
  rwa [← (weighted_projectors_mul_inverse D).2.1] at this

def shift (hc : IsClosed D.X) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (a : D.CompactDomainData) {R : ℝ} (local_pair_relation : 0 ≤ R) {K : Set (complex_coordinate_condition D.n ℝ)} (hK : IsCompact K)
    (s : K ⊆ a.K) : D.CompactDomainData where
  m := a.m
  N := a.N
  K := {y | ∃ x ∈ K, D.PeriodUniformization (a.complex_linear_combination_1 fun _ => I * R) x y}
  exists_finite_valuation_cover_2 := ⟨by
    obtain ⟨B, hB⟩ := a.norm_sq_mul_pow_le_sum_of_squares
    have c1 : Continuous (block_mem_lie_algebra_iff : complex_coordinate_condition D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
    have c2 : Continuous D.complex_structure_intertwine := (Sym_100.B.matrix_to_derivation_polynomial D.L ℂ).continuous_of_finiteDimensional.comp c1
    have curve_point_vanishing_of_fiber_hypotheses : Continuous D.exi_101 := (((c2.const_smul I).add (c2.pow 2)).const_smul (2 : ℂ)⁻¹).neg.congr fun _ => rfl
    have integer_ring_criterion_of_saturation : Continuous fun p : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ => block_mem_lie_algebra_iff p.2 - D.e2 (a.complex_linear_combination_1 fun _ => I * R) *ᵥ block_mem_lie_algebra_iff p.1 :=
      (c1.comp continuous_snd).sub (continuous_const.matrix_mulVec (c1.comp continuous_fst))
    have := ((hK.prod (isCompact_closedBall (-∑ j, (R / 2) • fun i => (a.N j i : ℝ)) B)).inter_right
      ((hc.preimage continuous_snd).inter (isClosed_eq ((curve_point_vanishing_of_fiber_hypotheses.comp continuous_snd).matrix_mulVec integer_ring_criterion_of_saturation) integer_ring_criterion_of_saturation))).image
        continuous_snd
    refine (congrArg IsCompact (Set.ext fun y => ⟨?_, ?_⟩)).mp this
    · rintro ⟨p, ⟨m, t⟩, rfl⟩
      exact ⟨p.1, m.1, t⟩
    · rintro ⟨x, hx, t⟩
      refine ⟨(x, y), ⟨⟨hx, ?_⟩, t⟩, rfl⟩
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      exact hB (fun _ => R) (fun _ => local_pair_relation) x (s hx) y t, fun _ ⟨_, _, t⟩ => t.1⟩
  ind := a.ind
  adjoint_commutator_estimate := a.adjoint_commutator_estimate
  pos := a.pos
  norm_sq_mul_pow_le_sum_of_squares := by
    obtain ⟨B, hB⟩ := a.norm_sq_mul_pow_le_sum_of_squares
    refine ⟨B + ‖∑ j, (R / 2) • fun i => (a.N j i : ℝ)‖, fun t ht x' ⟨x, hx, t1⟩ y t2 => ?_⟩
    have matrix_submodule_bound_combined := (comp weighted_projectors_mul_inverse a (z := fun j => I * t j) (a.exists_finite_valuation_cover_2.2 (s hx)) t1).1 t2
    rw [show ((fun j => I * t j) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * (t j + R : ℝ) from funext fun j => by
      simp [mul_add]] at matrix_submodule_bound_combined
    refine le_trans (le_of_eq_of_le (congrArg _ ?_) (norm_sub_le _ _)) (add_le_add
      (hB (fun j => t j + R) (fun j => add_nonneg (ht j) local_pair_relation) x (s hx) y matrix_submodule_bound_combined) le_rfl)
    simp only [add_div, add_smul, Finset.sum_add_distrib]
    abel

theorem polynomial_differentiation_bound (hc : Lie.bounded_convex_lie_chart_laws) (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (lv : F.CanonicalHeights_1) (cn : smooth_continuity_condition_2) (h_loc_2298 : analytic_matrix_hypothesis) (cont_diff_at_smul_fderiv_apply : analytic_matrix_condition_2) (matrix_lattice_of_coprime_level : finite_family_type) (sq : period_uniformization_near_ultrafilter_limit)
    (finite_index_bound_of_height_count : analytic_matrix_condition) (exists_adjoint_orbit_approximation_1 : analytic_matrix_criterion_2) : linear_relations_analytic_matrix_condition := by
  intro D M P c U y₁ M0 c0 hU
  refine (exists_ultraproduct_field_maps {y | y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁ ∧ D.CompatibleValuationFamily P c y} {a : D.CompactDomainData | a.K ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y₁ ∧ (∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) ∈ U) ∧
    ∃ k f, 0 < k ∧ D.OrthogonalTripotentDecomposition M k f ∧ wit_100 a k f} IsHypersurfacePresentation.CompactDomainData.set fun 𝒰 hS => ?_).imp fun 𝒞 h =>
      ⟨h.2.1, fun y a b => h.2.2 y ⟨a, b⟩, h.1⟩
  obtain ⟨a, b, x₀, h, pb, hN, h_loc_19056, intermediate_field_data_1, -, ev⟩ := sq D P c U y₁ 𝒰 c0 hU hS
  obtain ⟨g, C, c', g1, g2⟩ := exists_adjoint_orbit_approximation_1 D b x₀ h pb
  have hx := pb.mem.1
  choose ρ hρ using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((pb.top _).1 (hN j).2)
  obtain ⟨k, f, l, com_109, hf, analytic_at_of_local_condition, tendsto_coeff_sum_smul⟩ := val weighted_projectors_mul_inverse cn lv cont_diff_at_smul_fderiv_apply M g2 a (fun z => by
    refine (congrArg (D.exi_101 D.y₀ * g * D.e2 ·) (funext fun q => ?_)).trans (g1 fun i => ∑ j, z j * ρ j i)
    have : ∀ j, (a.N j q : ℂ) = ∑ i, ρ j i * (b.N i q : ℂ) := fun j => by
      simpa [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using congrArg ofReal (congrFun (hρ j) q).symm
    simp only [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm) hx
  obtain ⟨R, local_pair_relation, galois_valuation_estimate⟩ := mab_100 ch weighted_projectors_mul_inverse cn matrix_lattice_of_coprime_level M0 a hx hf analytic_at_of_local_condition tendsto_coeff_sum_smul
  have up := fun x hx => a.pos (fun _ => I * R) (fun _ => by simpa using local_pair_relation) x hx
  have co := fun x hx y t => (cn D).1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse a fun _ => I * R) x hx y t
  have eventually_eq_of_equal_invariants : 0 < ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun _ => I * R)) x₀‖ := (up x₀ hx).elim fun y t => norm_pos_iff.2 (co _ hx y t).1
  have exists_alg_equiv_of_fixed_values : ContinuousOn (D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun _ => I * R))) D.X := by
    obtain ⟨φ, p1, p2⟩ := ((h_loc_2298 D).2.1 (D.e2 (a.complex_linear_combination_1 fun _ => I * R))).1
    exact (p1.continuousOn.comp ((ch D).1 _ exists_bounded_polynomial_coefficients).1 (Set.mapsTo_image _ _)).congr p2
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall D.X).mem_iff.1
    (galois_valuation_estimate.and ((exists_alg_equiv_of_fixed_values x₀ hx).norm.eventually (lt_mem_nhds (half_lt_self eventually_eq_of_equal_invariants))))
  obtain ⟨-, -, -, -, ws, -⟩ := finite_index_bound_of_height_count D a U y₁ hU fun j => (hN j).1
  refine ⟨shift (hc _ _ _ D.mem).2.2.2.1 weighted_projectors_mul_inverse a local_pair_relation (a.exists_finite_valuation_cover_2.1.inter_left (isClosed_closedBall (x := x₀) (ε := r)))
    Set.inter_subset_right, ⟨fun y ⟨x, m, t⟩ => ws _ x y (h_loc_19056 m.2) t, fun j => (hN j).1, k, f, com_109, hf, _,
      mul_pos (half_pos (norm_pos_iff.2 analytic_at_of_local_condition)) (pow_pos (half_pos eventually_eq_of_equal_invariants) k), fun x' ⟨x, m, t⟩ (z : Fin a.m → ℂ) y
        (hz : ∀ j : Fin a.m, 0 ≤ (z j).im) (t' : D.PeriodUniformization (a.complex_linear_combination_1 z) x' y) => (?_ : _ * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x'‖ ^ k ≤ _)⟩,
    mem_of_superset (ev R _ (closedBall_mem_nhds x₀ tendsto_inv_pow_at_top_zero)) fun y ⟨x, m, t, ht, tr⟩ => ?_⟩
  · have hX := a.exists_finite_valuation_cover_2.2 m.2
    obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := hr ⟨m.1, hX⟩
    refine le_trans ?_ (n1 _ y (fun j => by simpa using hz j) ((comp weighted_projectors_mul_inverse a (z := z) hX t).1 t'))
    rw [(weighted_projectors_mul_inverse D).2.1 a z fun _ => I * R, (co x hX x' t).2.1 (D.e2 (a.complex_linear_combination_1 z)), norm_mul, mul_pow, mul_assoc, mul_comm (_ ^ k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos eventually_eq_of_equal_invariants).le power_growth_estimate_of_le_pow.le k)
      (pow_nonneg (norm_nonneg _) k)) (half_pos (norm_pos_iff.2 analytic_at_of_local_condition)).le
  · obtain ⟨x', t'⟩ := up x (a.exists_finite_valuation_cover_2.2 m.2)
    refine ⟨fun j => t j - R, fun j => sub_nonneg.2 (ht j), x', ⟨x, m, t'⟩,
      (comp weighted_projectors_mul_inverse a (z := fun j => I * (t j - R : ℝ)) (a.exists_finite_valuation_cover_2.2 m.2) t').2 ?_⟩
    rwa [show ((fun j => I * (t j - R : ℝ)) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * t j from funext fun j => by
      simp [mul_sub]]

theorem exists_polynomial_relation_of_periodic (sq : period_uniformization_near_ultrafilter_limit) : analytic_differentiability_condition_2 := fun D P c c0 =>
  (exists_ultraproduct_field_maps {y | D.CompatibleValuationFamily P c y} Set.univ IsHypersurfacePresentation.CompactDomainData.set fun 𝒰 hS => by
    obtain ⟨a, -, x₀, -, -, -, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0 ⟨exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩
      (mem_of_superset hS fun y h => ⟨⟨h.1, L.mem_derivation_residue_set_top⟩, h⟩)
    exact ⟨a, trivial, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩).imp
      fun _ h => h.2

end finite_scale_index.analytic_on_complex_ball.B

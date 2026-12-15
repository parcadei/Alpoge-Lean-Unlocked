import P.ExistsUniformTraceBound_M21989
import P.HomogeneousIdealVanishesSmul_M49144

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.BoundedMatrixComparison
open Matrix finite_scale_index.L MvPolynomial
open SiegelGeometry.F (exists_valuation_comparison_family)
variable {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : analytic_polynomial_principle e) (ch : N.analytic_matrix_condition_17) {f : complex_coordinate_condition E.n ℝ → ℂ}
  {x : complex_coordinate_condition D.n ℝ} {x' : complex_coordinate_condition D'.n ℝ}

theorem product_coordinate_apply {κ κ' : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (θ' : complex_coordinate_condition D'.n ℝ → κ' → ℂ) (p : κ × κ') :
    exists_generators_with_coordinate_ratios e θ θ' (bound_succ_of_transfer e x x') p = θ x p.1 * θ' x' p.2 := by rw [exists_generators_with_coordinate_ratios, transfer_inl, transfer_inr]
theorem polynomial_eval_mem_pullback {κ : Type} {s : complex_coordinate_condition E.n ℝ → κ → ℂ} (m : ∀ i, (fun z => s z i) ∈ E.affine_pullback_mem) (P : MvPolynomial κ ℂ) :
    (fun z => eval (s z) P) ∈ E.affine_pullback_mem := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact (analytic_on_complex_ball.P.intertwining_condition E).algebraMap_mem a
  | add p q a b => simp only [map_add]; exact (analytic_on_complex_ball.P.intertwining_condition E).add_mem a b
  | mul_X p i a => simp only [map_mul, eval_X]; exact (analytic_on_complex_ball.P.intertwining_condition E).mul_mem a (m i)
theorem pull {F : IsHypersurfacePresentation} (j : Fin F.n → Fin E.n) (k : ∀ z ∈ E.X, (fun i => z (j i)) ∈ F.X ∧
    F.co F.y₀ (fun i => z (j i)) = fun i => E.co E.y₀ z (j i)) {g : complex_coordinate_condition F.n ℝ → ℂ} (m : g ∈ F.affine_pullback_mem) :
    (fun z : complex_coordinate_condition E.n ℝ => g fun i => z (j i)) ∈ E.affine_pullback_mem := by
  obtain ⟨⟨φ, d, q⟩, C, w, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ i => ξ (j i), d.comp (differentiable_pi.2 fun i => differentiable_apply (j i)).differentiableOn ?_,
    fun z b => (q _ (k z b).1).trans (congrArg φ (k z b).2)⟩, |C|, w, fun z b => (c _ (k z b).1).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (add_le_add le_rfl
        ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => norm_le_pi_norm z (j i))) w)
      (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) w) (abs_nonneg C))⟩
  rintro _ ⟨z, b, rfl⟩
  exact ⟨_, (k z b).1, (k z b).2⟩
include h
theorem scaled_span_pow_mul_mem {C : ℝ} {k : ℕ} (c : ∀ y ∈ E.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    ‖f (bound_succ_of_transfer e x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (c _ ((mem_product_domain_iff h x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (one_add_norm_pair_le x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
include ch
theorem left_coordinate_pullback_mem {g : complex_coordinate_condition D.n ℝ → ℂ} (m : g ∈ D.affine_pullback_mem) : (fun z : complex_coordinate_condition E.n ℝ => g fun i => z (e (.inl i))) ∈ E.affine_pullback_mem :=
  pull (fun i => e (.inl i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := exists_split_fin_vector e z
    have := (mem_product_domain_iff h u v).1 b
    rw [product_coordinates h ch this.1 this.2, transfer_inl, transfer_inl]
    exact ⟨this.1, rfl⟩) m
theorem right_coordinate_pullback_mem {g : complex_coordinate_condition D'.n ℝ → ℂ} (m : g ∈ D'.affine_pullback_mem) : (fun z : complex_coordinate_condition E.n ℝ => g fun i => z (e (.inr i))) ∈ E.affine_pullback_mem :=
  pull (fun i => e (.inr i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := exists_split_fin_vector e z
    have := (mem_product_domain_iff h u v).1 b
    rw [product_coordinates h ch this.1 this.2, transfer_inr, transfer_inr]
    exact ⟨this.2, rfl⟩) m
theorem affine_pullback_mem_of_fixed_right (m : f ∈ E.affine_pullback_mem) (b' : x' ∈ D'.X) : (fun x => f (bound_succ_of_transfer e x x')) ∈ D.affine_pullback_mem := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => bound_succ_of_transfer e ξ (D'.co D'.y₀ x'), d.comp (product_chart_map.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (q _ ((mem_product_domain_iff h x x').2 ⟨b, b'⟩)).trans (congrArg φ (product_coordinates h ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (scaled_span_pow_mul_mem h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨bound_succ_of_transfer e x x', (mem_product_domain_iff h x x').2 ⟨b, b'⟩, product_coordinates h ch b b'⟩
theorem affine_pullback_mem_of_point (m : f ∈ E.affine_pullback_mem) (b : x ∈ D.X) : (fun x' => f (bound_succ_of_transfer e x x')) ∈ D'.affine_pullback_mem := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => bound_succ_of_transfer e (D.co D.y₀ x) ξ, d.comp (product_chart_map.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (q _ ((mem_product_domain_iff h x x').2 ⟨b, b'⟩)).trans (congrArg φ (product_coordinates h ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (scaled_span_pow_mul_mem h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨bound_succ_of_transfer e x x', (mem_product_domain_iff h x x').2 ⟨b, b'⟩, product_coordinates h ch b b'⟩
variable (lv : F.CanonicalHeights_1) {M k : ℕ} (h3 : 3 ∣ M) (m : E.OrthogonalTripotentDecomposition M k f)
include lv h3 m
theorem product_section_level_comparison {γ δ} (g : γ ∈ D.norm_kronecker_eq_mul M) (g' : δ ∈ D'.norm_kronecker_eq_mul M) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (bound_succ_of_transfer e (arithmeticAction_1 γ x) (arithmeticAction_1 δ x')) = (D.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ γ) x * D'.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ δ) x') ^ k * f (bound_succ_of_transfer e x x') := by
  rw [← arithmetic_action_block_sum, ← automorphy_factor_prod_eq_mul h ch b b', ← integral_matrix_pair_condition_2]
  exact m.2 _ ((mem_block_group_iff h lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((mem_product_domain_iff h x x').2 ⟨b, b'⟩)
theorem section_pullback_right (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (b' : x' ∈ D'.X) : D.OrthogonalTripotentDecomposition M k fun x => f (bound_succ_of_transfer e x x') :=
  ⟨affine_pullback_mem_of_fixed_right h ch m.1 b', fun γ g x b => by
    have := product_section_level_comparison h ch lv h3 m g (one_mem _) b b'
    rwa [local_approximation_bound.one_matrix_action, matrix_lift_one, analytic_on_complex_ball.P.automorphy_factor_one cn b', mul_one] at this⟩
theorem section_pullback_left (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (b : x ∈ D.X) : D'.OrthogonalTripotentDecomposition M k fun x' => f (bound_succ_of_transfer e x x') :=
  ⟨affine_pullback_mem_of_point h ch m.1 b, fun γ g x' b' => by
    have := product_section_level_comparison h ch lv h3 m (one_mem _) g b b'
    rwa [local_approximation_bound.one_matrix_action, matrix_lift_one, analytic_on_complex_ball.P.automorphy_factor_one cn b, one_mul] at this⟩
omit h ch lv h3 m

theorem finite_condition_of_analytic_bounds (ch : N.analytic_matrix_condition_17) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) (base : absolute_value_hypothesis) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) : analytic_polynomial_bounds := by
  intro D D' E e h M κ κ' _ _ θ 𝒯 θ' h_arg_14064 m0 ad_cube_apply_eq_ad_apply B B' W
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 ad_cube_apply_eq_ad_apply
    obtain ⟨T, hT, rfl⟩ := (homogeneous_pullback_vanishing E M _ Θ 𝒮 m0 ad_cube_apply_eq_ad_apply A W).2 cl
    obtain ⟨k, com_109, transform_polynomial_pair⟩ := B.full
    obtain ⟨k', h_loc_20332, h_loc_5169⟩ := B'.full
    obtain ⟨l, -, even_coordinate_form⟩ := A.full
    have key : ∀ F ∈ T, ∀ p : κ × κ', ∃ G ∈ exists_valuation_comparison_family (exists_generators_with_coordinate_ratios e θ θ'), ∀ x ∈ D.X, ∀ x' ∈ D'.X, (F (bound_succ_of_transfer e x x') = 0 → G (bound_succ_of_transfer e x x') = 0) ∧
        (θ x p.1 ≠ 0 → θ' x' p.2 ≠ 0 → G (bound_succ_of_transfer e x x') = 0 → F (bound_succ_of_transfer e x x') = 0) := fun F hF p => by
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have exists_valuation_comparison_family : E.OrthogonalTripotentDecomposition M (l * (j * (k * k'))) fun u => eval (Θ u) (P ^ (k * k')) := (even_coordinate_form _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩
      have f1 := exists_valuation_comparison_family
      have f2 := exists_valuation_comparison_family
      rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
      rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
      obtain ⟨N, Q, R, ho, q⟩ := BoundedIntegralSolution.separately_polynomial_bound D.X D'.X θ θ' (fun p q => eval (Θ (bound_succ_of_transfer e p q)) (P ^ (k * k'))) (l * j * k') (l * j * k)
        (fun q hq => (transform_polynomial_pair _ _).1 (section_pullback_right h ch lv ad_cube_apply_eq_ad_apply f1 cn hq))
        fun p hp => (h_loc_5169 _ _).1 (section_pullback_left h ch lv ad_cube_apply_eq_ad_apply f2 cn hp)
      refine ⟨_, ⟨l * j * k' + l * j * k, ∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i),
        IsHomogeneous.sum _ _ _ fun i _ => (ho i).1.rename_isHomogeneous.mul (ho i).2.rename_isHomogeneous,
        fun _ => trivial, rfl⟩, fun x b x' b' => ?_⟩
      have : eval (exists_generators_with_coordinate_ratios e θ θ' (bound_succ_of_transfer e x x')) (∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i)) =
          θ' x' p.2 ^ (l * j * k') * θ x p.1 ^ (l * j * k) * eval (Θ (bound_succ_of_transfer e x x')) P ^ (k * k') := by
        rw [← map_pow, show eval (Θ (bound_succ_of_transfer e x x')) (P ^ (k * k')) = _ from q x b x' b', map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, eval_rename, eval_rename, show (exists_generators_with_coordinate_ratios e θ θ' (bound_succ_of_transfer e x x') ∘ fun a => (a, p.2)) = θ' x' p.2 • θ x from
          funext fun a => (product_coordinate_apply θ θ' _).trans (mul_comm _ _), show (exists_generators_with_coordinate_ratios e θ θ' (bound_succ_of_transfer e x x') ∘ fun a => (p.1, a)) = θ x p.1 • θ' x' from
          funext fun a => product_coordinate_apply θ θ' _, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (ho i).1, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (ho i).2]
        ring
      simp only [this]
      exact ⟨fun z => by rw [z, zero_pow (mul_pos com_109 h_loc_20332).ne', mul_zero], fun u v z =>
        eq_zero_of_pow_eq_zero ((mul_eq_zero.1 z).resolve_left (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)))⟩
    choose! G hG h_loc_16674 using key
    refine ⟨{g | ∃ F ∈ T, ∃ p, g = G F p}, by rintro _ ⟨F, a, p, rfl⟩; exact hG F a p, Set.ext fun z => and_congr_right fun b => ?_⟩
    obtain ⟨x, x', rfl⟩ := exists_split_fin_vector e z
    obtain ⟨c, c'⟩ := (mem_product_domain_iff h x x').1 b
    refine ⟨by rintro t _ ⟨F, a, p, rfl⟩; exact (h_loc_16674 F a p x c x' c').1 (t F a), fun t F a => ?_⟩
    obtain ⟨i, u⟩ := Function.ne_iff.1 (B.model.ne x c)
    obtain ⟨i', u'⟩ := Function.ne_iff.1 (B'.model.ne x' c')
    exact (h_loc_16674 F a (i, i') x c x' c').2 u u' (t _ ⟨F, a, _, rfl⟩)
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F a => ?_, rfl⟩, Set.Subset.antisymm ?_ (local_approximation_bound.subset_group_saturation _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT a
      refine polynomial_eval_mem_pullback (s := exists_generators_with_coordinate_ratios e θ θ') (fun p => ?_) P
      have u := left_coordinate_pullback_mem h ch (B.integral_of_derivation_valuation_bounds p.1)
      have v := right_coordinate_pullback_mem h ch (B'.integral_of_derivation_valuation_bounds p.2)
      exact analytic_on_complex_ball.P.mem_of_eq_on_domain ((analytic_on_complex_ball.P.intertwining_condition E).mul_mem (x := fun z => θ (fun i => z (e (.inl i))) p.1)
        (y := fun z => θ' (fun i => z (e (.inr i))) p.2) u v) fun _ _ => rfl
    · rintro _ ⟨γ, g, z, ⟨b, t⟩, rfl⟩
      obtain ⟨α, a, β, a', rfl⟩ := (mem_block_group_iff h lv ad_cube_apply_eq_ad_apply γ).1 g
      obtain ⟨x, x', rfl⟩ := exists_split_fin_vector e z
      obtain ⟨c, c'⟩ := (mem_product_domain_iff h x x').1 b
      have d := local_approximation_bound.aeval_mem_valuation_subring_2 (((lv D M).1 α).1 a).1 c
      have d' := local_approximation_bound.aeval_mem_valuation_subring_2 (((lv D' M).1 β).1 a').1 c'
      obtain ⟨s, -, hs⟩ := (B.sep x c _ d).2 ⟨α, a, rfl⟩
      obtain ⟨s', -, hs'⟩ := (B'.sep x' c' _ d').2 ⟨β, a', rfl⟩
      rw [arithmetic_action_block_sum]
      refine ⟨(mem_product_domain_iff h _ _).2 ⟨d, d'⟩, fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have : exists_generators_with_coordinate_ratios e θ θ' (bound_succ_of_transfer e (arithmeticAction_1 α x) (arithmeticAction_1 β x')) = (s * s') • exists_generators_with_coordinate_ratios e θ θ' (bound_succ_of_transfer e x x') := funext fun p => by
        rw [Pi.smul_apply, product_coordinate_apply, product_coordinate_apply, hs, hs']
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp only [this, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul hP]
      exact mul_eq_zero_of_right _ (t _ hF)

end finite_scale_index.fib_100.BoundedMatrixComparison

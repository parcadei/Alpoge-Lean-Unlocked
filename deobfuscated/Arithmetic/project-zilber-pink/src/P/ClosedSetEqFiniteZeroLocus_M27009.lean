import P.HeightBoundOfValuationBound_M93851
import P.ExistsUniformValuationBoundOfIsAlgebra_M77125
import P.RationalAndLocalMatrixData_M24257

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.PolynomialElimination_1
open Matrix Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data)
open finite_scale_index.analytic_on_complex_ball (local_parameter)
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates matrix_lift_one)

theorem closed_set_eq_finite_zero_locus {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (n : SiegelGeometry.F.NoetherianHeightHypotheses X 𝓕) (h : SiegelGeometry.F.Closed_1 X 𝓕 W) :
    ∃ T ⊆ 𝓕, T.Finite ∧ W = {τ ∈ X | ∀ f ∈ T, f τ = 0} := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨_, ⟨T, t, f, rfl⟩, m⟩ := n.wf {Y | ∃ T ⊆ S, T.Finite ∧ Y = {τ ∈ X | ∀ f ∈ T, f τ = 0}} ⟨_, ∅, empty_subset _, finite_empty, rfl⟩
    fun _ ⟨T, t, _, e⟩ => ⟨T, t.trans s, e⟩
  exact ⟨T, t.trans s, f, Subset.antisymm (fun _ u => ⟨u.1, fun g a => u.2 g (t a)⟩) fun τ u => ⟨u.1, fun g a =>
    (m ⟨insert g T, insert_subset a t, f.insert g, rfl⟩ (fun _ w => ⟨w.1, fun g' a' => w.2 g' (mem_insert_of_mem _ a')⟩) u).2 g (mem_insert ..)⟩⟩
theorem arithmetic_orbit_closed (v : RationalMatrixAlgebraConditions) {E : IsHypersurfacePresentation} {Δ} (a : is_arithmetic_subgroup E.L E.y₀ Δ) {R} (c : SiegelGeometry.F.Closed_1 E.X E.affine_pullback_mem R) (i : mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul 3) R = R)
    {S : Set (matrix_transformation_group E.n)} (s : S ⊆ Δ) : SiegelGeometry.F.Closed_1 E.X (finite_closure_of_mul_sub_mul E Δ) (mem_of_iterate_smul_relation Δ {z ∈ R | ∀ g ∈ S, arithmeticAction_1 g z ∈ R}) := by
  obtain ⟨le, Λ, -, f1, map_ring_bifiltration_exp_mul_exp, nm⟩ := (v.reindex_sigma_of_admissible E).2 Δ a
  obtain ⟨T, t1, t2⟩ := exists_theta_addition_numerator (Λ := Λ) (H := Δ) ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) f1.2.1⟩
  obtain ⟨c1, c2⟩ := saturation_of_divisor_data.1 c
  refine ((field_tower_polynomial_criterion v a).cl _).2 ⟨saturation_of_divisor_data.2 ⟨fun _ ⟨g, u, z, w, e⟩ => e ▸ matrix_action_mem_of_maps_le v.lv (le u) (c1 w.1), fun τ u n => ?_⟩,
    saturation_eq_self_iff.2 fun γ u _ ⟨g, u', z, w, e⟩ => ⟨_, mul_mem u u', z, w, by rw [e, RationalBoxApproximation.matrix_mul_action_eq_comp_apply]⟩⟩
  choose! f g1 g2 lift_compatibility_of_intertwining using fun t (w : t ∈ T) => show ∃ f ∈ dyadic_quadratic_valuation_bound E, f (arithmeticAction_1 t τ) ≠ 0 ∧ ∀ z ∈ R, (∀ g ∈ S, arithmeticAction_1 g z ∈ R) → f z = 0 by
    have m := matrix_action_mem_of_maps_le v.lv (le (t1 t w)) u
    by_cases o : arithmeticAction_1 t τ ∈ R
    · obtain ⟨g, p, q⟩ : ∃ g ∈ S, arithmeticAction_1 g (arithmeticAction_1 t τ) ∉ R := by_contra fun z => n ⟨_, inv_mem (t1 t w), _,
        ⟨o, fun g p => by_contra fun q => z ⟨g, p, q⟩⟩, (RationalBoxApproximation.inverse_action_action t τ).symm⟩
      obtain ⟨f, b, b', d⟩ := c2 _ (matrix_action_mem_of_maps_le v.lv (le (s p)) m) q
      exact ⟨_, dyadic_bound_arithmetic_pullback v.ho (a.1 g (s p)) b, b', fun z _ k => d _ (k g p)⟩
    · exact (c2 _ m o).imp fun f b => ⟨b.1, b.2.1, fun z k _ => b.2.2 z k⟩
  refine ⟨fun z => ∏ t ∈ T, f t (arithmeticAction_1 t z), mul_prod_mem_lie_word_functional (R := dyadic_quadratic_valuation_bound E) fun t w => dyadic_bound_arithmetic_pullback v.ho (a.1 t (t1 t w)) (g1 t w), Finset.prod_ne_zero_iff.2 g2, ?_⟩
  rintro _ ⟨g, w, z, k, rfl⟩
  obtain ⟨t, p, l, q, e⟩ := t2 _ (inv_mem w)
  refine Finset.prod_eq_zero p ?_
  rw [← RationalBoxApproximation.matrix_mul_action_eq_comp_apply, show t * g = l⁻¹ by rw [← inv_inv g, e, _root_.mul_inv_rev, mul_inv_cancel_left]]
  refine lift_compatibility_of_intertwining t p _ (saturation_eq_self_iff.1 i _ (map_ring_bifiltration_exp_mul_exp.1 (inv_mem q)) z k.1) fun g' p' => ?_
  rw [← RationalBoxApproximation.matrix_mul_action_eq_comp_apply, ← inv_mul_cancel_right (g' * l⁻¹) g', RationalBoxApproximation.matrix_mul_action_eq_comp_apply]
  exact saturation_eq_self_iff.1 i _ (map_ring_bifiltration_exp_mul_exp.1 (nm _ (le (s p')) _ (inv_mem q))) _ (k.2 g' p')

theorem finite_matrix_count : finite_group_condition_6 := fun v differential_system_pairing D Γ κ _ θ 𝒯 ar B N ι _ γ s => by
  obtain ⟨μ, hu⟩ := exists_bounded_galois_extension (X := D.X) (θ := θ) N
  suffices ∀ r, ∃ C, ∀ y : Fin r → _, (∀ l, y l ∈ D.X) → ∀ Z, Z = {p ∈ D.X | ideal_tuple_condition θ N (Fin.cons p y : Fin (r + 1) → _)} →
      is_bounded_polynomial_ideal D.L D.y₀ Γ C (mem_of_iterate_smul_relation Γ (Z ∩ ⋂ q ∈ s, arithmeticAction_1 (γ q).1 '' Z)) by
    choose C c using this
    refine ⟨(Finset.range (μ + 1)).sup C, fun Z z => ?_⟩
    obtain ⟨r, l, y, a, b⟩ := hu Z z
    exact (c r y a Z b).imp fun T t => ⟨fun f u => (t.1 f u).imp fun k w =>
      ⟨w.1.trans (Finset.le_sup (f := C) (Finset.mem_range.2 (Nat.lt_succ_of_le l))), w.2⟩, t.2⟩
  intro r
  obtain ⟨P, π, p1, p2⟩ := exists_uniform_valuation_bound_of_is_algebraic v D r
  obtain ⟨E, e, h⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv P D
  have a3 := fun D => exists_uniform_integral_span_bound v.lv ((v.reindex_sigma_of_admissible D).1 3 three_pos)
  obtain ⟨Δ, g, a⟩ := exists_compatible_arithmetic_subgroup h v (a3 P) ar
  obtain ⟨R, c, i, m⟩ : ∃ R, SiegelGeometry.F.Closed_1 E.X E.affine_pullback_mem R ∧ mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul 3) R = R ∧ ∀ x ∈ P.X, ∀ p,
      bound_succ_of_transfer e x p ∈ R ↔ p ∈ D.X ∧ ideal_tuple_condition θ N (Fin.cons p fun l => π l x : Fin (r + 1) → _) := by
    obtain ⟨c, i⟩ := ((field_tower_polynomial_criterion v (a3 E)).cl _).1 (ideal_tuple_locus_closed (δ := N) v B (field_tower_polynomial_criterion v (a3 E)) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
      (Fin.cases (derivation_frame_base_change v h).2 fun l => (p1 l).comp (derivation_frame_base_change v h).1))
    refine ⟨_, c, i, fun x w p => and_congr ((mem_product_domain_iff h x p).trans (and_iff_right w)) (iff_of_eq (congrArg (ideal_tuple_condition θ N) (funext fun l => ?_)))⟩
    cases l using Fin.cases
    exacts [transfer_inr (e := e) x p, congrArg (π _) (transfer_inl (e := e) x p)]
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := closed_set_eq_finite_zero_locus (field_tower_polynomial_criterion v a).n (arithmetic_orbit_closed v a c i (S := (fun q => exi_114 e 1 (γ q).1⁻¹) '' s)
    (forall_mem_image.2 fun q _ => (g _).2 ⟨1, one_mem _, _, inv_mem (γ q).2, rfl⟩))
  choose! k shifted_commutator_sandwich_eq_zero using fun f (u : f ∈ T) => t1 u
  obtain ⟨C, hC⟩ := (t2.image k).bddAbove
  refine ⟨C, fun y u Z z => ?_⟩
  obtain ⟨x, w, rfl⟩ := p2 y u
  obtain ⟨Φ, evr_100, blm_100, def_100⟩ := differential_system_pairing D
  have symmetric_shear_conjugation : analytic_on_complex_ball.sum_100 P x ≠ 0 := fun o => by
    obtain ⟨_, _, q⟩ := (v.nu P).1
    exact (q x w).not_gt (by simp [o])
  have derivation_coordinate_eq_sum : P.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ 1) x = 1 := by
    have := (automorphy_factor_action v.fr (algebraic_adjoin_of_dimension_gap v.lv (one_mem (P.norm_kronecker_eq_mul 1))) w).2 (analytic_on_complex_ball.exists_bounded_integer_kernel_generators P x)
    rw [RationalBoxApproximation.one_matrix_action, show analytic_on_complex_ball.exists_bounded_integer_kernel_generators P x * local_parameter P 1 = _ from (congrArg _ matrix_lift_one).trans (mul_one _)] at this
    exact (left_eq_mul₀ (norm_ne_zero_iff.1 symmetric_shear_conjugation)).1 this
  choose! F f1 f2 using fun f (u : f ∈ T) => (def_100 Γ (field_tower_polynomial_criterion v ar).g1 (k f)).2 (fun p => f (bound_succ_of_transfer e x p))
    (affine_pullback_mem_of_point h v.ch ((v.zero_free_polydisc_iff_ring_bifiltration E Δ (field_tower_polynomial_criterion v a).g1).1 (t1 u)) w).1 (fun β m p q => by
      have := (shifted_commutator_sandwich_eq_zero f u).2.1 _ ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) _ ((mem_product_domain_iff h x p).2 ⟨w, q⟩)
      rwa [arithmetic_action_block_sum, RationalBoxApproximation.one_matrix_action, local_parameter, integral_matrix_pair_condition_2, automorphy_factor_prod_eq_mul h v.ch w q, derivation_coordinate_eq_sum, one_mul] at this) ((shifted_commutator_sandwich_eq_zero f u).2.2.elim fun C o => ⟨C / analytic_on_complex_ball.sum_100 P x ^ k f, fun p q => by
      have := o _ ((mem_product_domain_iff h x p).2 ⟨w, q⟩)
      rw [analytic_on_complex_ball.sum_100, analytic_on_complex_ball.exists_bounded_integer_kernel_generators, product_coordinates h v.ch w q, show -star (bound_succ_of_transfer e _ _) = _ from map_transfer_eq_transfer_map _ _ fun t : ℂ => -star t, paired_embedding_apply h, automorphy_factor_prod_eq_mul h v.ch w q, norm_mul,
        mul_pow, mul_comm (_ ^ k f), ← mul_assoc] at this
      exact (le_div_iff₀ (pow_pos ((norm_nonneg _).lt_of_ne' symmetric_shear_conjugation) _)).2 this⟩)
  replace m : ∀ p, p ∈ Z ↔ bound_succ_of_transfer e x p ∈ R := fun p => by rw [z]; exact (m x w p).symm
  refine ⟨F '' T, forall_mem_image.2 fun f u => ⟨_, hC ⟨f, u, rfl⟩, f1 f u⟩, Set.ext fun p => Iff.trans ?_ ((Set.ext_iff.1 matrix_submodule_bound_combined (bound_succ_of_transfer e x p)).trans
    ((and_congr_left' ((mem_product_domain_iff h x p).trans (and_iff_right w))).trans (and_congr_right fun q => ⟨fun o => forall_mem_image.2 fun f u G b => ?_,
      fun o f u => (f2 f u p q).symm.trans (o _ ⟨f, u, rfl⟩ _ (evr_100 p q))⟩)))⟩
  · refine ⟨fun ⟨β, o, p', q, r⟩ => ⟨_, (g _).2 ⟨1, one_mem _, β, o, rfl⟩, bound_succ_of_transfer e x p', ⟨(m _).1 q.1, forall_mem_image.2 fun j l => ?_⟩, by
      rw [arithmetic_action_block_sum, RationalBoxApproximation.one_matrix_action, r]⟩, fun ⟨δ, o, z', q, r⟩ => ?_⟩
    · obtain ⟨t, l', rfl⟩ := mem_iInter₂.1 q.2 j l
      rwa [arithmetic_action_block_sum, RationalBoxApproximation.one_matrix_action, RationalBoxApproximation.inverse_action_action, ← m]
    obtain ⟨α, def_101, β, ist_100, rfl⟩ := (g δ).1 o
    obtain ⟨x', p', rfl⟩ := exists_split_fin_vector e z'
    rw [arithmetic_action_block_sum, pair_eq_pair_iff_1] at r
    have n : ∀ t, bound_succ_of_transfer e x' t ∈ R → t ∈ Z := fun t l => (m t).2 (by
      simpa only [arithmetic_action_block_sum, RationalBoxApproximation.one_matrix_action, ← r.1] using saturation_eq_self_iff.1 i _ ((level_three_submodule_compatibility h v _).2 ⟨α, def_101, 1, one_mem _, rfl⟩) _ l)
    exact ⟨β, ist_100, p', ⟨n _ q.1, mem_iInter₂.2 fun j l => ⟨_, n _ (by simpa only [arithmetic_action_block_sum, RationalBoxApproximation.one_matrix_action] using q.2 _ ⟨j, l, rfl⟩),
      RationalBoxApproximation.inverse_action_action (γ j).1⁻¹ p'⟩⟩, r.2⟩
  · obtain ⟨t, -, l⟩ := blm_100 p G b
    rw [l Γ _ _ (f1 f u), f2 f u p q, o f u, mul_zero]

end finite_scale_index.WeightedAutomorphyFactor.PolynomialElimination_1

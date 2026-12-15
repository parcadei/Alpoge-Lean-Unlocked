import P.CutOutInWeight_M59887
import P.Eval2SmulOfIsHomogeneous_M66036

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.ControlledFiberMap
open MvPolynomial Set
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (ProjectiveImageCriterion exists_valuation_comparison_family vanishing_of_homogeneous_saturation exists_intermediate_field_with_indep_generators exists_homogenization exists_primitive_element_over_basis ideal_coordinate_condition_1)

theorem exi_113 : multivariate_polynomial_compatibility := by
  intro shifted_commutator_sandwich_eq_zero mul_106 exists_bounded_integer_kernel_generators A A' B κ κ' _ _ X X' Y j θ θ' η 𝒯 h_arg_14064 M M' o h Z W z w s
  obtain ⟨𝒮, N⟩ := exists_generators_with_coordinate_ratios M M' o h
  have coordinate_exponent_2 : ∀ x y, j x y ∈ W → x ∈ X ∧ y ∈ X' := fun x y u => (h x y).1.1 (w.1.choose_spec.2.le u).1
  obtain ⟨z₀, map_zeta_ratio_inv_action⟩ := w.2.1
  obtain ⟨x₀, y₀, rfl⟩ := o z₀
  obtain ⟨⟨a, b⟩, determinant_product_equations_of_fintype⟩ := Function.ne_iff.1 (N.ne _ ((h _ _).1.2 (coordinate_exponent_2 _ _ map_zeta_ratio_inv_action)))
  obtain ⟨p, e, -⟩ := ((mul_106 _ _ Y η 𝒮 N).2 (a, b)).1 W w ⟨_, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩
  have unit_equation_ratio_height_le : ∃ x ∈ Z, θ x a ≠ 0 := ⟨x₀, s _ _ map_zeta_ratio_inv_action, left_ne_zero_of_mul (((h _ _).2 _).symm.trans_ne determinant_product_equations_of_fintype)⟩
  rw [(exists_bounded_integer_kernel_generators _ _ Y η 𝒮 N).2 W _ w ⟨_, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, (exists_bounded_integer_kernel_generators _ _ X θ 𝒯 M).2 Z a z unit_equation_ratio_height_le]
  have definable_coordinate_bounds : ∀ x y, exists_intermediate_field_with_indep_generators η (a, b) (j x y) = fun p => exists_intermediate_field_with_indep_generators θ a x p.1 * exists_intermediate_field_with_indep_generators θ' b y p.2 := fun x y => funext fun p => by
    simp only [exists_intermediate_field_with_indep_generators, (h x y).2, mul_div_mul_comm]
  have mp : ∀ G, G ∈ vanishing_of_homogeneous_saturation η (a, b) W ↔ ∀ x y, j x y ∈ W → θ x a ≠ 0 ∧ θ' y b ≠ 0 →
      aeval (fun p : κ × κ' => exists_intermediate_field_with_indep_generators θ a x p.1 * exists_intermediate_field_with_indep_generators θ' b y p.2) G = 0 := fun G => ⟨fun u x y v t => definable_coordinate_bounds x y ▸ u _ ⟨_, ⟨v, ((h x y).2 _).trans_ne
    (mul_ne_zero_iff.2 t)⟩, rfl⟩, fun u => forall_mem_image.2 fun τ v => by
      obtain ⟨x, y, rfl⟩ := o τ
      exact definable_coordinate_bounds x y ▸ u x y v.1 (mul_ne_zero_iff.1 (((h x y).2 _).symm.trans_ne v.2))⟩
  generalize vanishing_of_homogeneous_saturation η (a, b) W = P at p e mp
  have r1 : ∀ x, θ x a ≠ 0 → exists_intermediate_field_with_indep_generators θ a x a = 1 := fun _ t => div_self t
  have r2 : ∀ y, θ' y b ≠ 0 → exists_intermediate_field_with_indep_generators θ' b y b = 1 := fun _ t => div_self t
  obtain ⟨r, m, c, i, D, padic_field_derivation, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := valuation_eval_degree_bound shifted_commutator_sandwich_eq_zero p (a := a) (b := b) fun p => (mp _).2 fun x y _ t => by
    simp only [map_sub, map_mul, aeval_X, r1 x t.1, r2 y t.2, mul_one, one_mul, sub_self]
  obtain ⟨n, H, H1, H2⟩ := exists_homogeneous_substitution D (a, b)
  replace H2 : ∀ x y, eval (η (j x y)) H ≠ 0 ↔ (θ x a ≠ 0 ∧ θ' y b ≠ 0) ∧
      aeval (fun p : κ × κ' => exists_intermediate_field_with_indep_generators θ a x p.1 * exists_intermediate_field_with_indep_generators θ' b y p.2) D ≠ 0 := fun x y => by rw [H2, ← definable_coordinate_bounds, (h x y).2, mul_ne_zero_iff, ← (h x y).2 (a, b)]; rfl
  have ev := fun x y (u : j x y ∈ W \ {τ ∈ Y | eval (η τ) H = 0}) => (H2 x y).1 fun v => u.2 ⟨(h _ _).1.2 (coordinate_exponent_2 _ _ u.1), v⟩
  refine ⟨m, c, {τ ∈ Y | eval (η τ) H = 0}, ⟨{fun τ => eval (η τ) H}, singleton_subset_iff.2 ⟨n, H, H1, fun _ => trivial, rfl⟩, by simp⟩,
    fun u => padic_field_derivation ((mp D).2 fun x y v t => not_not.1 fun d => (H2 x y).2 ⟨t, d⟩ (u v).2), c2.trans (Nat.add_le_add_right
      (((shifted_commutator_sandwich_eq_zero _ _ (((mul_106 _ _ X θ 𝒯 M).2 a).1 Z z unit_equation_ratio_height_le).1).1 r).2 ⟨i, fun Q u => c1 Q ((mp _).2 fun x y v t => ?_)⟩) m), fun x y u => ?_,
    fun m0 x S u v => ?_⟩
  · have := u _ ⟨x, ⟨s x y v, t.1⟩, rfl⟩
    rw [aeval_rename] at this ⊢
    simpa only [Function.comp_def, r2 y t.2, mul_one] using this
  · obtain ⟨t, d⟩ := ev x y u
    obtain ⟨P', p', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := curve_point_vanishing_of_fiber_hypotheses _ (fun G v => (mp G).1 v x y u.1 t) d
    simp only [r1 x t.1, r2 y t.2, mul_one, one_mul] at definable_formula_exists_arrays eva_104
    obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := prime_ideal_chart_criterion mul_106 exists_bounded_integer_kernel_generators M' p' (coordinate_exponent_2 x y u.1).2 t.2 (fun Q v => by
      rw [← (aeval_rename_product Q a (r1 x t.1)).1]
      refine eva_104 _ ((mp _).2 fun x' y' v' t' => ?_)
      rw [(aeval_rename_product Q a (r1 x' t'.1)).2]
      exact v _ ⟨y', ⟨(coordinate_exponent_2 x' y' v').2, t'.2⟩, rfl⟩) definable_formula_exists_arrays
    refine ⟨_, f1, f2, fun τ v => e.le ⟨(h _ _).1.2 ⟨(coordinate_exponent_2 x y u.1).1, v.1⟩, fun G g k g' => ?_⟩, bracket_quadratic_form_le.trans map_ring_bifiltration_exp_mul_exp.ge⟩
    rw [funext (h x τ).2]
    exact (exists_nonzero_specialization_factor g' (θ x) t.1).2 _ (v.2 _ (eva_104 G g) _ (exists_nonzero_specialization_factor g' (θ x) t.1).1)
  · have t := fun y : S => ev x y (u y.2)
    rw [← Fintype.card_coe]
    refine integer_ring_criterion_of_saturation m0 S (fun y p => exists_intermediate_field_with_indep_generators θ a x p.1 * exists_intermediate_field_with_indep_generators θ' b y p.2) (fun y y' g => Subtype.ext (v _ y.2 _ y'.2 (homogeneous_elimination_of_weighted_matrix (t y).1.2 (t y').1.2
      fun k => ?_))) (fun y G g => (mp G).1 g x y (u y.2).1 (t y).1) (fun y y' i => ?_) fun y => (t y).2
    · exact mul_left_cancel₀ ((r1 x (t y).1.1).trans_ne one_ne_zero) (congrFun g (a, k))
    · simp only [r2 _ (t _).1.2]
end finite_scale_index.WeightedAutomorphyFactor.ControlledFiberMap

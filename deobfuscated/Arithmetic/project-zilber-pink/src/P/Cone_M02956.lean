import P.IsIntegralOfPrimeLocalTests_M63161
import P.LeExpandedBoundOfLevelLe_M87340
import P.ExistsCombinedThetaData_M85176
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.AlgebraicRelationOfCofiniteSpecializat_M87200
import P.FieldTowerPolynomialCriterion_M77839

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.MultivariateSubstitution
open finite_scale_index Matrix MvPolynomial PolynomialMethods.K
open SiegelGeometry (HomogeneousEliminationData)
open is_adjoint_weight_basis.PolynomialRelations_8 (filtered_section_one_iff field_tower_polynomial_criterion)
attribute [local irreducible] A
variable {F : ℕ → ℕ} {R a j : ℕ} {σ τ : Type}

theorem estimate_of_bounded_index (g : GradedFractionGenerators F) (h : a ≤ A j R) (l : j ≤ 9 := by decide) : a ≤ F R := (NumberFieldPolynomials_5.up h l).trans (g.le R)
theorem bounded_automorphy_coordinate {α : Type} [WeightedAutomorphyFactor ℂ α] (l : 1 ≤ R) (i) : bounded_automorphy_condition R fun x : α => WeightedAutomorphyFactor.e (K := ℂ) x i ≠ 0 := fun w x w' x' e h z =>
  h (P.rel (T := period_point_functional) (P.co (P.generated_degree_bound_id l) i) (P.algebraic_relation_of_cofinite_specializations (b := (0 : ℂ)) fun _ => AckermannBounds_1.zero_is_dependent l) w' x' w x (P.is_symm_smul_single_zero e) z)
theorem eventually_ring_hom_prod_mul (B : ContainsSpecialLinear_1 R) {x : σ → ℂ} {y : τ → ℂ} (h : EventuallyRingHom R x) (h' : EventuallyRingHom R y) : EventuallyRingHom (A 1 R) fun i : σ × τ => x i.1 * y i.2 := by
  obtain ⟨x0, s, s0, h⟩ := h
  obtain ⟨frame_residual, t, t0, h'⟩ := h'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨k, hk⟩ := Function.ne_iff.1 frame_residual
  exact ⟨fun e => mul_ne_zero hi hk (congrFun e (i, k)), _, mul_ne_zero s0 t0, fun i => by
    rw [mul_mul_mul_comm]; exact is_dependent_over_set_mono (AckermannBounds_1.dependent_mul (h _) (h' _) (P.exists_rescaled_parameter_bounds B)) (AckermannBounds_1.special_linear_small_rank B)⟩
theorem evaluation_bound_affine {n m : ℕ} (B : ContainsSpecialLinear_1 R) (l : n ≤ R) {α : Matrix (Fin m) (Fin n) ℚ} {y z} (a : IteratedIdealBounds R α) (h : dependent_automorphy_entries ℝ R y) (h' : dependent_automorphy_entries ℝ R z) :
    dependent_automorphy_entries ℝ (A 1 (A 1 (A 1 R))) (exists_positive_trace_ratio α *ᵥ y + z) := fun i => by
  have u : is_dependent_over_set (A 1 (A 1 R)) (∑ k, (α i.1 k : ℝ) * y k) := is_dependent_over_set_mono (AckermannBounds_1.dependent_sum_of_card_le_1 ((Finset.card_fin n).le.trans (NumberFieldPolynomials_5.polynomial_sum_range_bound l)) fun k _ =>
    is_dependent_over_set_mono (AckermannBounds_1.dependent_mul (P.dependent_map (Rat.castHom ℝ) (a i.1 k)) (h (k, ())) (P.exists_rescaled_parameter_bounds B)) (AckermannBounds_1.special_linear_small_rank B)) (AckermannBounds_1.special_linear_small_rank (NumberFieldPolynomials_5.exi_138 B))
  have v : is_dependent_over_set (A 1 (A 1 R)) (z i.1) := is_dependent_over_set_mono (h' i) (NumberFieldPolynomials_5.polynomial_sum_range_bound (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl))
  exact is_dependent_over_set_mono (AckermannBounds_1.dependent_add_1 u v (P.exists_rescaled_parameter_bounds (NumberFieldPolynomials_5.exi_138 (NumberFieldPolynomials_5.exi_138 B)))) (AckermannBounds_1.special_linear_small_rank (NumberFieldPolynomials_5.exi_138 (NumberFieldPolynomials_5.exi_138 B)))
section
variable [Fintype σ] [Fintype τ]
theorem ceil_div_identities : smooth_transition_chain_rule ℂ (σ → ℂ) = Fintype.card σ := by
  unfold smooth_transition_chain_rule
  exact (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem product_space_complexity_bound : smooth_transition_chain_rule ℂ ((σ → ℂ) × (τ → ℂ)) = Fintype.card σ + Fintype.card τ := by
  unfold smooth_transition_chain_rule
  exact (Fintype.card_congr (β := σ × Unit ⊕ τ × Unit) (Equiv.refl _)).trans (by simp)
theorem bounded_automorphy_product (B : ContainsSpecialLinear_1 R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l' : Fintype.card (σ × τ) ≤ R) {C : (σ → ℂ) → Prop}
    {Z : (σ × τ → ℂ) → Prop} (c : bounded_automorphy_condition R C) (z : bounded_automorphy_condition R Z) :
    bounded_automorphy_condition (A 1 (A 1 R)) fun p : (σ → ℂ) × (τ → ℂ) => C p.1 ∧ (∃ i, p.2 i ≠ 0) ∧ Z fun i => p.1 i.1 * p.2 i.2 := by
  have n := product_space_complexity_bound.le.trans l
  have bracket_quadratic_form_le : GeneratedDegreeBound ℂ R fun p : (σ → ℂ) × (τ → ℂ) => p.1 := fun i => P.generated_degree_bound_id (K := ℂ) (α := (σ → ℂ) × (τ → ℂ)) (P.exists_rescaled_parameter_bounds B) (Sum.inl i)
  have definable_formula_exists_arrays : GeneratedDegreeBound ℂ (A 1 R) fun (p : (σ → ℂ) × (τ → ℂ)) (i : σ × τ) => p.1 i.1 * p.2 i.2 := fun i => by
    refine ⟨X (Sum.inl (i.1.1, ())) * X (Sum.inr (i.1.2, ())), AckermannBounds_1.closed_projective_embedding_mono (AckermannBounds_1.zero_free_polydisc_mul_1 n (AckermannBounds_1.zero_free_polydisc_variable (P.exists_rescaled_parameter_bounds B) _) (AckermannBounds_1.zero_free_polydisc_variable (P.exists_rescaled_parameter_bounds B) _)
      (P.exists_rescaled_parameter_bounds B)) (AckermannBounds_1.special_linear_small_rank B), fun p => ?_⟩
    rw [ev, map_mul, eval_X, eval_X]
    rfl
  have d1 := bounded_automorphy_mono_3 (P.expression_bound_comp n (ceil_div_identities.le.trans ((Nat.le_add_right _ _).trans l)) (P.exists_rescaled_parameter_bounds B) bracket_quadratic_form_le c) (NumberFieldPolynomials_5.polynomial_sum_range_bound (j := 1) (AckermannBounds_1.special_linear_small_rank B))
  have d2 := bounded_automorphy_mono_3 (P.expression_bound_comp (NumberFieldPolynomials_5.polynomial_sum_range_bound n) (NumberFieldPolynomials_5.polynomial_sum_range_bound (ceil_div_identities.le.trans l')) (P.exists_rescaled_parameter_bounds (NumberFieldPolynomials_5.exi_138 B)) definable_formula_exists_arrays (bounded_automorphy_mono_3 z (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl))) (AckermannBounds_1.special_linear_small_rank (NumberFieldPolynomials_5.exi_138 B))
  exact fun w p w' p' e h => ⟨d1 w p w' p' e h.1, h.2.1.imp fun i => bounded_automorphy_coordinate (α := (σ → ℂ) × (τ → ℂ)) (P.exists_rescaled_parameter_bounds (NumberFieldPolynomials_5.exi_138 (NumberFieldPolynomials_5.exi_138 B)))
    (Sum.inr (i, ()) : σ × Unit ⊕ τ × Unit) w p w' p' e,
    d2 w p w' p' e h.2.2⟩
end

theorem con_100 (is_term_eval_section : graded_fraction_valuation_criterion) (projective_line_zero_count : automorphy_bound_of_section_uniqueness) (F : ℕ → ℕ) (g : GradedFractionGenerators F) : smooth_continuity_condition_2 F := fun D R Q B hB M w r θ l s bs v => by
  obtain ⟨⟨𝒯, b, one⟩, wei_121, pair_eq_code_of_equality, -, full⟩ := bs
  have constantZero_1 : ContainsSpecialLinear_1 B := le_trans Q.sd.1 hB
  have n1 : D.n ≤ B := Q.sd.2.1.1.trans hB
  have L := signed_level_realization_mono (field_tower_polynomial_criterion (D := D) l.1 l.2.1) (estimate_of_bounded_index g (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 1) constantZero_1 (NumberFieldPolynomials_5.polynomial_sum_range_bound l.2.2) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 0) constantZero_1 (NumberFieldPolynomials_5.polynomial_sum_range_bound n1) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations constantZero_1 (by decide)))))
  have u := indicator_transform_le_smul g
  have mem_subfield_of_algebraic_sequence : B ≤ F (F B) := (u _).trans (u _)
  have h_loc_20248 : F (F (F B)) ≤ F (F (F (F (F B)))) := (u _).trans (u _)
  have differential_field_condition_11 : ContainsSpecialLinear_1 (F (F B)) := le_trans constantZero_1 mem_subfield_of_algebraic_sequence
  have e1 : W.differential_anticommutes_with_action D ≤ F (F B) := (Nat.div_le_self _ _).trans ((rank_le_width _).trans (n1.trans mem_subfield_of_algebraic_sequence))
  have e2 : w ≤ F (F B) := le_trans (by omega) mem_subfield_of_algebraic_sequence
  have analytic_complexity_bound : F (F B) * (w + 1) ^ W.differential_anticommutes_with_action D * (W.differential_anticommutes_with_action D + 1) ^ W.differential_anticommutes_with_action D ≤ A (3 + 1) (F (F B)) :=
    NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter differential_field_condition_11 (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 2) differential_field_condition_11 (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 1) differential_field_condition_11 (NumberFieldPolynomials_5.ad (j := 0) differential_field_condition_11 (NumberFieldPolynomials_5.polynomial_sum_range_bound e2) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations differential_field_condition_11 (by decide))) (NumberFieldPolynomials_5.polynomial_sum_range_bound e1)))
      (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 2) differential_field_condition_11 (NumberFieldPolynomials_5.ad (j := 1) differential_field_condition_11 (NumberFieldPolynomials_5.polynomial_sum_range_bound e1) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations differential_field_condition_11 (by decide))) (NumberFieldPolynomials_5.polynomial_sum_range_bound e1))
  have Z := bounded_automorphy_mono_3 (projective_line_zero_count D (D.norm_kronecker_eq_mul M) w (Fin r) θ (F (F B)) _ (F (F (F (F (F B))))) {y | FilteredCoefficientConditions D (F (F (F (F B)))) y} (fun y h => h.1.1)
    (le_trans differential_field_condition_11 ((u _).trans h_loc_20248)) ((Fintype.card_fin r).le.trans (le_trans (by omega) (mem_subfield_of_algebraic_sequence.trans ((u _).trans h_loc_20248))))
    ((estimate_of_bounded_index g analytic_complexity_bound).trans h_loc_20248) le_rfl (fun i => filtered_section_one_iff.2 (pair_eq_code_of_equality i)) (fun k n f => Q.dim (F B) (hB.le.trans (u _)) _ k n f L)
    (is_term_eval_section D M w (Fin r) θ l.1 l.2.1 wei_121 ⟨pair_eq_code_of_equality, fun k f h => by
      obtain ⟨P, p, e⟩ := full k f h
      exact (hb p).imp fun C c y m => e y m ▸ c _⟩).2.1
    (fun y h => v _ (mem_subfield_of_algebraic_sequence.trans ((u _).trans (u _))) y h) fun j hj f sf h => Q.torsion_vanishing_of_degree_bound (F (F (F B))) (hB.le.trans (mem_subfield_of_algebraic_sequence.trans (u _))) _ _
      (estimate_of_bounded_index g (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter differential_field_condition_11 (NumberFieldPolynomials_5.polynomial_sum_range_bound e2) (hj.trans analytic_complexity_bound))) f (signed_level_realization_mono L ((u _).trans (u _))) sf h) ((estimate_of_bounded_index g le_rfl).trans (map_mul_eq_trace_mul g (j := 6) (k := 9) (by decide) B))
  rintro _ p _ p' e ⟨y, m, c, c0, rfl⟩
  obtain ⟨T, a, z⟩ := b.model.exists_bounded_eliminant_of_invariant_family y m
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
  rw [Finset.prod_singleton] at z
  have n : p' t ≠ 0 := bounded_automorphy_coordinate (α := Fin r → ℂ) ((P.exists_rescaled_parameter_bounds constantZero_1).trans (map_mul_eq_trace_mul g (j := 0) (k := 9) (by decide) B)) ((t, ()) : Fin r × Unit) _ _ _ _ e (mul_ne_zero c0 z)
  exact b.model.image p' (fun h => n (congrFun h t)) ⟨_, a, by rwa [Finset.prod_singleton]⟩
    (Z _ _ _ _ e fun j P q h => (is_admissible_matrix.homogeneous_ideal_vanishes_smul q _ _).trans (mul_eq_zero_of_right _ (h y m)))

theorem finite_bound_of_graded_generators (lv : finite_scale_index.F.CanonicalHeights_1) (ho : RationalBoxApproximation.analytic_differential_condition_7) (nu : RationalBoxApproximation.finite_fiber_closure) (cl : polynomial_method_condition) (F : ℕ → ℕ) (g : GradedFractionGenerators F) : joint_value_automorphy_bound F :=
  fun ld cn D D' α z M' R sd h_loc_505 l' sα sz mp M w w' r r' θ θ' Q l s bs bs' v v' => by
  obtain ⟨Γ, q, k, h_loc_15189, q0, quadratic_form_eq_neg_trace, G⟩ := ld D D' α z M' R sd h_loc_505 l' sα sz mp
  have C := cn D R Q R le_rfl M w r θ l (by omega) bs v
  obtain ⟨⟨𝒯, b, -⟩, wei_121, pair_eq_code_of_equality, -, full⟩ := bs
  obtain ⟨⟨h_arg_14064, b', -⟩, -, h_loc_4499, -, -⟩ := bs'
  have exists_uniform_length_of_degree_growth := field_tower_polynomial_criterion (D := D) l.1 l.2.1
  have group_action_of_lie_data : Γ.relIndex (D.norm_kronecker_eq_mul M) ≠ 0 := fun e => h_loc_15189.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right exists_uniform_length_of_degree_growth.1 e)
  have m1 := (Subgroup.relIndex_le_of_le_right exists_uniform_length_of_degree_growth.1 h_loc_15189.2.1.ne').trans h_loc_15189.2.2
  have u := indicator_transform_le_smul g
  have signed_trivariate_family := u R
  have triple_sub_one_mul_eq_zero : R ≤ F (F (F R)) := signed_trivariate_family.trans ((u _).trans (u _))
  have h_loc_7277 : F (F (F R)) ≤ F (F (F (F (F (F R))))) := (u _).trans ((u _).trans (u _))
  have h_le_8648 : R ≤ F^[9] R := map_mul_eq_trace_mul g (j := 0) (by decide) R
  have B : ContainsSpecialLinear_1 (F R) := le_trans sd.1 signed_trivariate_family
  have map_polynomial_family_comp : ∀ {a j}, a ≤ F R → a ≤ A j (F R) := NumberFieldPolynomials_5.polynomial_sum_range_bound
  have L : polynomial_differentiation_condition_1.Sig_100 D (Γ ⊓ D.norm_kronecker_eq_mul M) (F (F R)) := ⟨inf_le_left.trans h_loc_15189.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero h_loc_15189.2.1.ne' exists_uniform_length_of_degree_growth.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (estimate_of_bounded_index g (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 2) B (map_polynomial_family_comp h_loc_15189.2.2) (exists_uniform_length_of_degree_growth.2.2.trans (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 1) B (map_polynomial_family_comp (l.2.2.trans signed_trivariate_family))
      (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 0) B (map_polynomial_family_comp (sd.2.1.1.trans signed_trivariate_family)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))))))⟩
  obtain ⟨d, hd, analytic_complexity_bound⟩ : ∃ d, 1 + (k * w' * Γ.relIndex (D.norm_kronecker_eq_mul M) + w * (Γ.relIndex (D.norm_kronecker_eq_mul M) * q)) ≤ d ∧ d ≤ A (3 + 1) (F R) :=
    ⟨_, le_rfl, NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.ad (j := 2) B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 1) B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) B (map_polynomial_family_comp (by omega)) (map_polynomial_family_comp (by omega))) (map_polynomial_family_comp m1))
      (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 1) B (map_polynomial_family_comp (by omega)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) B (map_polynomial_family_comp m1) (map_polynomial_family_comp (by omega)))))⟩
  have rr : Fintype.card (Fin r × Fin r') ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact estimate_of_bounded_index g (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) sd.1 (NumberFieldPolynomials_5.polynomial_sum_range_bound (by omega)) (NumberFieldPolynomials_5.polynomial_sum_range_bound (by omega)))
  have Z := bounded_automorphy_mono_3 (cl _ (Fin r × Fin r') {y | FilteredCoefficientConditions D (F (F (F R))) y} (fun y i => θ y i.1 * θ' (exists_positive_trace_ratio α *ᵥ y + z) i.2) d
    (F (F (F (F (F (F R)))))) (le_trans sd.1 (triple_sub_one_mul_eq_zero.trans h_loc_7277)) (rr.trans ((u _).trans ((u _).trans h_loc_7277))) ((estimate_of_bounded_index g analytic_complexity_bound).trans ((u _).trans h_loc_7277))
    fun y h => (eventually_ring_hom_prod_mul (le_trans sd.1 (triple_sub_one_mul_eq_zero.trans ((u _).trans (u _)))) ((v _ triple_sub_one_mul_eq_zero y h).mono (u _)) (v' _ (triple_sub_one_mul_eq_zero.trans (u _)) _
      ⟨⟨mp.mem y h.1.1, weighted_subobject_derivation_eq mp.lie mp.exists_common_valuation_denominator h.1.2⟩, valuation_parameter_mono (evaluation_bound_affine (le_trans sd.1 triple_sub_one_mul_eq_zero) (sd.2.1.1.trans triple_sub_one_mul_eq_zero) (iterated_ideal_bounds_mono sα triple_sub_one_mul_eq_zero) h.2 (valuation_parameter_mono sz triple_sub_one_mul_eq_zero))
        (estimate_of_bounded_index g (j := 1 + (1 + 1)) (by rw [NumberFieldPolynomials_5.iterate_bound_add, NumberFieldPolynomials_5.iterate_bound_add]))⟩)).mono (estimate_of_bounded_index g le_rfl))
    ((estimate_of_bounded_index g le_rfl).trans (map_mul_eq_trace_mul g (j := 7) (k := 9) (by decide) R))
  have E := bounded_automorphy_mono_3 (bounded_automorphy_product (le_trans sd.1 h_le_8648) (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    (rr.trans (map_mul_eq_trace_mul g (j := 1) (by decide) R)) C Z)
    ((estimate_of_bounded_index g NumberFieldPolynomials_5.iterate_bound_add.le).trans ((Function.iterate_succ_apply' F 9 R).ge.trans (map_mul_eq_trace_mul g (k := 99) (by decide) R)))
  rintro _ p _ ⟨p₁, p₂⟩ e ⟨y, m, c, c', c0, c1, rfl⟩
  obtain ⟨⟨x, hx, t, t0, rfl : p₁ = _⟩, n, h⟩ := E _ _ _ _ e ⟨⟨y, m, c, c0, rfl⟩,
    Function.ne_iff.1 (smul_ne_zero c1 (b'.model.ne _ (mp.mem y m))), fun j hj P hP h => by
      obtain ⟨G, -, g1, g2⟩ := G {y} (by simpa using m)
      have s := eval_product_mem_of_separable_terms (S := automorphic_forms_3 (Γ ⊓ D.norm_kronecker_eq_mul M) (w * (j * q) + k * (w' * j))) (a := θ) (b := fun y => θ' (exists_positive_trace_ratio α *ᵥ y + z))
        (g := fun x => G x ^ (w' * j)) (fun P₁ P₂ h₁ h₂ =>
          have a := homogeneous_eval_weight pair_eq_code_of_equality h₁ rfl
          have a' := filtered_section_one_iff.1 (g2 (w' * j) _ (homogeneous_eval_weight h_loc_4499 h₂ (by ring)))
          ⟨mul_mem (s := RationalBoxApproximation.dyadic_quadratic_valuation_bound D) a.1 a'.1, fun γ u y v => (congrArg₂ (· * ·) (a.2 γ u.2 y v) (a'.2 γ u.1 y v)).trans
            ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩) (hP.pow q)
      have coordinate_ratio_bound := hj.trans analytic_complexity_bound
      have := Q.torsion_vanishing_of_degree_bound (F (F R)) (signed_trivariate_family.trans (u _)) _ _ (estimate_of_bounded_index g (NumberFieldPolynomials_5.ad (j := 6) B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 5) B (map_polynomial_family_comp (by omega)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B coordinate_ratio_bound (map_polynomial_family_comp (by omega))))
        (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 5) B (map_polynomial_family_comp (by omega)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (map_polynomial_family_comp (by omega)) coordinate_ratio_bound)))) _ L (filtered_section_one_iff.2 s)
        (fun x a => by simp only [map_pow, h x a, zero_pow q0.ne', mul_zero]) y m
      rw [mul_eq_zero, map_pow, or_iff_right (pow_ne_zero _ (g1 y (Finset.mem_singleton_self y)))] at this
      exact (congrArg (eval · P) (funext fun i => mul_mul_mul_comm _ _ _ _)).trans
        ((is_admissible_matrix.homogeneous_ideal_vanishes_smul hP (c * c') _).trans (mul_eq_zero_of_right _ ((pow_eq_zero_iff q0.ne').1 this)))⟩
  obtain ⟨γ, hγ, s', s0, rfl⟩ := adjoin_generator_comparison lv ho nu (t := fun y => θ' (exists_positive_trace_ratio α *ᵥ y + z)) (k := k * w') group_action_of_lie_data wei_121 q0
    (fun y m => b'.model.ne _ (mp.mem y m)) full (fun Ξ a => (G Ξ a).elim fun G h => ⟨fun y => G y ^ w', fun y m =>
      pow_ne_zero _ (h.2.1 y m), fun P p => filtered_section_one_iff.1 (h.2.2 w' _ (homogeneous_eval_weight h_loc_4499 p (mul_comm _ _)))⟩) hx
    (smul_ne_zero t0 (b.model.ne x hx)) (u := p₂) (Function.ne_iff.2 n) fun P p a => h _ hd P p fun y m => a y m.1.1
  obtain ⟨ρ, family_projection_1, h_loc_24581⟩ := (b.sep x hx _ (RationalBoxApproximation.matrix_action_mem_of_maps_le lv hγ hx)).2 ⟨γ, hγ, rfl⟩
  exact ⟨_, RationalBoxApproximation.matrix_action_mem_of_maps_le lv hγ hx, _, s', mul_ne_zero t0 (inv_ne_zero family_projection_1), s0, by rw [h_loc_24581, mul_smul, inv_smul_smul₀ family_projection_1]⟩
end PolynomialMethods.AdjointGeneratingTriple.MultivariateSubstitution

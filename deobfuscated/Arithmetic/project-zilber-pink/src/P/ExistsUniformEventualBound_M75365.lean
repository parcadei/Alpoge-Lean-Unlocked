import P.AlgebraicIndependentOfAdjoinEqTop_M14754
import P.RationalAndLocalMatrixData_M24257
import P.HeightBoundOfValuationBound_M93851

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Matrix Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 MvPolynomial
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data closed_subset_cone)
open SiegelGeometry.F (exists_valuation_comparison_family)
open finite_scale_index.analytic_on_complex_ball (local_parameter has_normalized_inverse_data)
variable {D : IsHypersurfacePresentation} {Γ Λ : Subgroup (matrix_transformation_group D.n)} {k w : ℕ} {u f : complex_coordinate_condition D.n ℝ → ℂ} {V : Set (complex_coordinate_condition D.n ℝ)}

theorem adic_lifting_mul (a : AdicLiftingConditions D Γ k u) (b : AdicLiftingConditions D Γ w f) : AdicLiftingConditions D Γ (k + w) (u * f) := fun γ g y m => by
  rw [Pi.mul_apply, a γ g y m, b γ g y m, pow_add, mul_mul_mul_comm]; rfl
variable (D Λ w V) in
def uniform_bound_polynomial_relation_condition : Prop := V ⊆ D.X ∧ ∀ y ∈ D.X, y ∉ V → ∃ u ∈ D.affine_pullback_mem, AdicLiftingConditions D Λ w u ∧ u y ≠ 0 ∧ ∀ x ∈ V, u x = 0
variable (v : RationalMatrixAlgebraConditions)
include v
theorem exists_lift_with_translated_zeros (le : Λ ≤ D.norm_kronecker_eq_mul 1) (nm : ∀ γ ∈ D.norm_kronecker_eq_mul 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) {γ} (g : γ ∈ D.norm_kronecker_eq_mul 1) (m : u ∈ D.affine_pullback_mem)
    (l : AdicLiftingConditions D Λ w u) : ∃ f ∈ D.affine_pullback_mem, AdicLiftingConditions D Λ w f ∧ ∀ y ∈ D.X, f y = 0 ↔ u (arithmeticAction_1 γ y) = 0 := by
  have K := (v.nu D).2 _ le_rfl
  refine ⟨(fun y => u (arithmeticAction_1 γ y)) * (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ))⁻¹ ^ w, ?_, fun s a y b => ?_, fun y b =>
    mul_eq_zero.trans (or_iff_left (pow_ne_zero _ (inv_ne_zero (K.derivation_criterion_of_generators ⟨γ, g⟩ b))))⟩
  · obtain ⟨C, n, n0, hC⟩ := K.dec
    exact mul_mem (dyadic_bound_arithmetic_pullback v.ho (algebraic_adjoin_of_dimension_gap v.lv g) m) (pow_mem (dyadic_bound_of_normalized_inverse (k := 1) v.nu (differentiable_germ_inv ((v.ho D).1 _) fun y b => K.derivation_criterion_of_generators ⟨γ, g⟩ b)
      (derivative_bounds_iff_list.2 ⟨max 1 C, fun y b => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem ⟨γ, g⟩ y b)
        rw [pow_one, ← K.exists_universal_support_polynomial ⟨γ, g⟩ y b, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.derivation_criterion_of_generators ⟨γ, g⟩ b))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem ⟨γ, g⟩ y b)))⟩)) w)
  · have e := l _ (nm γ g s a) _ (matrix_action_mem_of_maps_le v.lv g b)
    have e1 : D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D (γ * s)) y = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) (arithmeticAction_1 s y) * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D s) y := (K.mul ⟨γ, g⟩ ⟨s, le a⟩ y b).2
    have e2 : D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D (γ * s * γ⁻¹ * γ)) y = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D (γ * s * γ⁻¹)) (arithmeticAction_1 γ y) * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y :=
      (K.mul ⟨_, le (nm γ g s a)⟩ ⟨γ, g⟩ y b).2
    have n1 : D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ≠ 0 := K.derivation_criterion_of_generators ⟨γ, g⟩ b
    have power_growth_estimate_of_le_pow : D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) (arithmeticAction_1 s y) ≠ 0 := K.derivation_criterion_of_generators ⟨γ, g⟩ (matrix_action_mem_of_maps_le v.lv (le a) b)
    rw [inv_mul_cancel_right, e1] at e2
    rw [matrix_mul_action_eq_comp_apply, inverse_action_action, matrix_mul_action_eq_comp_apply, (eq_div_iff n1).2 e2.symm] at e
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, e, div_pow, mul_pow, inv_pow]
    field_simp
theorem matrix_descent_on_base (galois_valuation_estimate : matrix_descent_1) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (f : coordinate_expansion_condition D 3 Λ) (w : ℕ) :
    ∃ N, ∀ V, uniform_bound_polynomial_relation_condition D Λ w V → CutOutInWeight_1 D.X θ N (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) V) := by
  classical
  obtain ⟨N, h⟩ := galois_valuation_estimate D 3 κ θ 𝒯 three_pos dvd_rfl B Λ w f
  obtain ⟨T, t, r⟩ := exists_theta_addition_numerator f.2
  refine ⟨N, fun V ⟨a, b⟩ => ⟨{P | P.IsHomogeneous N ∧ ∀ x ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) V, eval (θ x) P = 0}, fun _ => And.left,
    Subset.antisymm (fun x m => ⟨m.elim fun _ ⟨g, _, i, e⟩ => e ▸ matrix_action_mem_of_maps_le v.lv g (a i), fun _ p => p.2 x m⟩)
      fun y m => by_contra fun n => ?_⟩⟩
  choose u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4 using fun s : T => b _ (matrix_action_mem_of_maps_le v.lv (t s s.2) m.1) fun z => n ⟨_, inv_mem (t s s.2), _, z, (inverse_action_action _ y).symm⟩
  obtain ⟨P, p1, p2⟩ := h T u fun i => ⟨u1 i, mem_subfield_of_algebraic_sequence i⟩
  have q : ∀ (a : T → ℂ) x, eval (θ x) (eval (C ∘ a) P) = eval a (map (eval (θ x)) P) := fun a x => by
    rw [map_eval]; exact congrArg (eval · _) (funext fun _ => eval_C _)
  obtain ⟨γ, g, o⟩ := exists_translate_vanishing v (u := fun y i => u i y) f mem_subfield_of_algebraic_sequence m.1 ⊤ fun c _ => (p2 c y m.1).1 ((q c y).symm.trans (m.2 _ ⟨by
    rw [eval_eq']
    refine IsHomogeneous.sum _ _ _ fun d _ => (p1 d).mul (n := 0) ?_
    simpa only [map_prod, map_pow, Function.comp_apply] using isHomogeneous_C κ (∏ i, c i ^ d i), fun _ ⟨γ, g, x, i, e⟩ =>
      (q c _).trans ((p2 c _ (e ▸ matrix_action_mem_of_maps_le v.lv g (a i))).2 ⟨_, inv_mem g, by simp [e, inverse_action_action, u4 _ x i]⟩)⟩))
  obtain ⟨β, i, s, j, rfl⟩ := r γ g
  have := o (Pi.single ⟨β, i⟩ 1) trivial
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, matrix_mul_action_eq_comp_apply,
    mem_subfield_of_algebraic_sequence _ s j _ (matrix_action_mem_of_maps_le v.lv (t β i) m.1)] at this
  exact mul_ne_zero (pow_ne_zero _ (((v.nu D).2 _ le_rfl).derivation_criterion_of_generators ⟨s, mem_unit_bound_of_transformation v.lv (algebraic_adjoin_of_dimension_gap v.lv (f.1 j))⟩
    (matrix_action_mem_of_maps_le v.lv (t β i) m.1))) (triple_sub_one_mul_eq_zero ⟨β, i⟩) this

theorem exists_uniform_eventual_bound (zp : matrix_differential_hypothesis_1) (fb : analytic_continuation_hypothesis_1) (sc : field_valuation_compatibility) (commuting_span_involution_bound : matrix_growth_condition_1) (galois_valuation_estimate : matrix_descent_1) (bounded_polynomial_projection : form_zero_locus_characterization) (dg : height_bound_condition_3) (c2 : finite_group_action_condition) (eval_eq_zero_of_aeval_eq_zero_of_indep : finite_group_orbit_condition)
    (S : DerivationEmbeddingInvariance) (ar : is_arithmetic_subgroup D.L D.y₀ Γ) : Uniform_1 D.L D.y₀ Γ := by
  have h := field_tower_polynomial_criterion v ar
  refine ⟨fun V ⟨T, t, e⟩ => ?_, fun δ => ?_⟩
  · obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm_1 D.L D.y₀ Γ k f},
      ∀ B, IntegralDifferentialBasis D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    refine ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨Λ, g1, exi_119, le, iterate_bound_of_small_index, nm, c, c', -, n, -⟩ := exists_map_of_projective_relations v.n1 v.exists_bounded_integer_kernel_generators v.p2 v.lv v.symplectic_comparison_of_auxiliary_bounds v.reindex_sigma_of_admissible v.ho v.zero_free_polydisc_iff_ring_bifiltration v.exists_valuation_comparison_family v.sp B ar
  have a := field_tower_polynomial_criterion v (exists_uniform_integral_span_bound v.lv (Γ := Λ) ⟨le.trans g1, ⟨Subgroup.relIndex_ne_zero_trans c.fin.index_ne_zero
    ((v.reindex_sigma_of_admissible D).1 3 three_pos).2.index_ne_zero⟩⟩)
  have mv : ∀ S, dyadic_derivation_condition D.L D.y₀ Λ S → ∀ γ ∈ D.norm_kronecker_eq_mul 1, dyadic_derivation_condition D.L D.y₀ Λ (arithmeticAction_1 γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := specialization_bounds_eq v.lv g a
    exact ⟨U', a', e ▸ b.image _, (closure_arithmetic_image nm g _).trans (congrArg _ e)⟩
  obtain ⟨k₀, com_109, transform_polynomial_pair⟩ := B.full
  obtain ⟨N, hN⟩ := matrix_descent_on_base v galois_valuation_estimate B ⟨iterate_bound_of_small_index, c.fin⟩ (k₀ * δ)
  obtain ⟨C, hC⟩ := sc _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (integral_coordinate_specialization v zp fb B) N
  obtain ⟨C', up⟩ := (commuting_span_involution_bound _ _ _ _ _ _ _ _ D.is_subalgebra_orbit_image c n (fun S h γ => mv S h _ (exi_119 γ.2))
    (fun S => by simpa only [subgroup_image_eq_orbit] using orbit_image_of_sequence_subset iterate_bound_of_small_index S) (a.snd v)).2 C
  have transfer_of_algebraic_independent_images : ∀ V ∈ {V | uniform_bound_polynomial_relation_condition D Λ (k₀ * δ) V}, SiegelGeometry.F.Closed_1 D.X (finite_closure_of_mul_sub_mul D Λ) V ∧ (∀ γ : D.norm_kronecker_eq_mul 3, uniform_bound_polynomial_relation_condition D Λ (k₀ * δ) (arithmeticAction_1 γ.1 '' V)) ∧
      ∀ V' ∈ {V | uniform_bound_polynomial_relation_condition D Λ (k₀ * δ) V}, uniform_bound_polynomial_relation_condition D Λ (k₀ * δ) (V ∩ V') := fun V b => ⟨(a.cl V).2 ⟨saturation_of_divisor_data.2 ⟨b.1, fun y i j =>
      (b.2 y i j).imp fun _ z => ⟨z.1, z.2.2⟩⟩, saturation_eq_self_iff.2 fun γ g x i => by_contra fun j =>
      let ⟨_, _, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := b.2 _ (matrix_action_mem_of_maps_le v.lv (iterate_bound_of_small_index g) (b.1 i)) j
      triple_sub_one_mul_eq_zero ((mem_subfield_of_algebraic_sequence γ g x (b.1 i)).trans (mul_eq_zero_of_right _ (u4 x i)))⟩,
    fun γ => ⟨forall_mem_image.2 fun x i => matrix_action_mem_of_maps_le v.lv γ.2 (b.1 i), fun y i j => by
      obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := b.2 _ (matrix_action_mem_of_maps_le v.lv γ⁻¹.2 i) fun z => j ⟨_, z, inverse_action_action γ.1⁻¹ y⟩
      obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_lift_with_translated_zeros v a.g1 nm (exi_119 γ⁻¹.2) u1 mem_subfield_of_algebraic_sequence
      exact ⟨f, f1, f2, mt (map_ring_bifiltration_exp_mul_exp y i).1 triple_sub_one_mul_eq_zero, forall_mem_image.2 fun x z => (map_ring_bifiltration_exp_mul_exp _ (matrix_action_mem_of_maps_le v.lv γ.2 (b.1 z))).2
        ((congrArg u (inverse_action_action γ.1 x)).trans (u4 x z))⟩⟩,
    fun V' b' => ⟨inter_subset_left.trans b.1, fun y i j => (not_and_or.1 j).elim
      (fun j => (b.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.1⟩)
      fun j => (b'.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.2⟩⟩⟩
  replace up := up _ fun V b => ⟨(transfer_of_algebraic_independent_images V b).1, (transfer_of_algebraic_independent_images V b).2.1, (transfer_of_algebraic_independent_images V b).2.2, (subgroup_image_eq_orbit _ V).symm ▸ hC _ (hN V b)⟩
  obtain ⟨N', dg⟩ := dg _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (integral_coordinate_specialization v zp fb B) N
  obtain ⟨-, u1, mem_subfield_of_algebraic_sequence, -⟩ := c2 _ _ _ _ _ _ _ _ D.is_subalgebra_orbit_image c n (fun S h γ => mv S h _ (exi_119 γ.2))
    (fun S => by simpa only [subgroup_image_eq_orbit] using orbit_image_of_sequence_subset iterate_bound_of_small_index S) (a.snd v)
  obtain ⟨triple_sub_one_mul_eq_zero, -, -, u4⟩ := c2 _ _ _ _ _ _ _ _ (dyadic_derivation_condition D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2))
    (fun S => by simpa only [subgroup_image_eq_orbit] using orbit_image_of_sequence_subset le S) (a.snd v)
  have := c'.fin
  choose b eval_eq_zero_of_aeval_eq_zero_of_indep using eval_eq_zero_of_aeval_eq_zero_of_indep D Γ _ _ _ ar B N' (Γ ⧸ Λ.subgroupOf Γ) fun q => q.out
  obtain ⟨C₁, c1⟩ := (finite_range b).bddAbove
  obtain ⟨F, d1, d2, d3⟩ := bounded_polynomial_projection D
  refine ⟨C' + C₁, fun V ⟨T, t, e⟩ => ?_⟩
  have cl : SiegelGeometry.F.Closed_1 D.X (finite_closure_of_mul_sub_mul D Γ) V := h.e ▸ ⟨T, fun f i => (t f i).imp fun _ => And.right, e⟩
  have kronecker_mul_vec_apply_1 : uniform_bound_polynomial_relation_condition D Λ (k₀ * δ) V := ⟨fun _ i => (e.le i).1, fun y i j => by
      obtain ⟨f, f1, G, f2, map_ring_bifiltration_exp_mul_exp⟩ : ∃ f ∈ T, ∃ G, IntegralDifferentialBasis D.L D.y₀ y G ∧ f G ≠ 0 := by
        by_contra! z
        exact j (e.ge ⟨i, z⟩)
      obtain ⟨k, l, b⟩ := t f f1
      obtain ⟨evr_100, blm_100, def_100⟩ := (d3 Γ g1 k).1 f b
      obtain ⟨s, -, q⟩ := d2 y G f2
      obtain ⟨r, p⟩ := Function.ne_iff.1 (B.model.ne y i)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
      obtain ⟨x1, deformed_anticommutator⟩ := (transform_polynomial_pair m fun x => (S.C D).θ 3 x r ^ m).2 ⟨_, isHomogeneous_X_pow r m, by simp⟩
      exact ⟨_, mul_mem (pow_mem (dyadic_bound_of_normalized_inverse v.nu evr_100 def_100) k₀) (show _ ∈ dyadic_quadratic_valuation_bound D from x1), mul_add k₀ k m ▸ adic_lifting_mul
        (adic_lifting_conditions_pow (fun γ g => blm_100 γ (le g)) k₀) fun γ g => deformed_anticommutator γ (iterate_bound_of_small_index g), mul_ne_zero
          (pow_ne_zero _ (right_ne_zero_of_mul (q Γ k f b ▸ map_ring_bifiltration_exp_mul_exp))) (pow_ne_zero _ p), fun x z => mul_eq_zero_of_left
            (pow_eq_zero_iff com_109.ne' |>.2 ((e.le z).2 f f1 _ (d1 x (e.le z).1))) _⟩⟩
  unfold domain_pair_condition local_derivation_defect dim exists_convex_interpolation_data matrix_domain_condition
  rw [h.e]
  refine ⟨(((commuting_span_involution_bound _ _ _ _ _ _ _ _ (dyadic_derivation_condition D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2)) (fun S => by
    simpa only [subgroup_image_eq_orbit] using orbit_image_of_sequence_subset le S) (a.snd v)).1 V cl).trans (up V kronecker_mul_vec_apply_1)).trans (Nat.cast_le.2 le_self_add), fun W w => ?_⟩
  obtain ⟨Y, y, rfl⟩ := triple_sub_one_mul_eq_zero V W cl w
  obtain ⟨V', i, j⟩ := u1 _ transfer_of_algebraic_independent_images V kronecker_mul_vec_apply_1 Y y
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := dg _ ((subgroup_image_eq_orbit _ V').symm ▸ hN V' i) _ j
  have z : SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family ((S.C D).θ 3)) Z := let ⟨T, a, e⟩ := map_zeta_ratio_inv_action; ⟨(fun P x => eval ((S.C D).θ 3 x) P) '' T,
    forall_mem_image.2 fun P m => ⟨N', P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, o⟩ := u4 Z Y ((c.cl Z).1 z).1 (mem_subfield_of_algebraic_sequence Z Y z y.1 determinant_product_equations_of_fintype)
  obtain ⟨R, r1, r2⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep s Z map_zeta_ratio_inv_action
  exact ⟨_, ⟨R, fun f m => (r1 f m).imp fun _ l => ⟨l.1.trans ((c1 ⟨s, rfl⟩).trans le_add_self), l.2⟩, (subgroup_image_eq_orbit _ _).trans r2⟩, o⟩

end finite_scale_index.WeightedAutomorphyFactor

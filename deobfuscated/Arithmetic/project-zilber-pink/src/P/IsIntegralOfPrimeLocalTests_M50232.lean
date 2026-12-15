import P.HomogeneousVanishingBound_M15074

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PolynomialIdeal_4
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration MatrixModules
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open growth_subalgebra.binary_lie_comparison_property (exi_103 exists_uniform_fixed_space_bounds)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials)
open LT.A (InvariantTensorStabilizer)
open PolynomialMethods.growth_subalgebra (tuple_scale_growth exists_positive_level_bound exists_factorial_unit_threshold exists_uniform_witt_matrix_lift exists_local_entry_lifts exists_weight_separating_vector exists_prime_threshold_for_weight_differences ideal_point_of_normalized_entries ideal_point_of_coordinate_chart ideal_point_of_projection_entries)
theorem _root_.PolynomialMethods.growth_subalgebra.level_presentation_criterion (w : automorphic_norm_condition_1) : PolynomialMethods.growth_subalgebra.prime_bound_condition_1 (PolynomialMethods.growth_subalgebra.TupleClosureAxioms · 31) polynomial_coefficient_condition_5 rfl := fun D C g _ R₀ h_arg_2969 => by
  have hT := tuple_scale_growth h_arg_2969.1
  have exists_nonarchimedean_approximation := algebraic_of_automorphic_norm w
  classical
  obtain ⟨-, u, al, -⟩ := g.exists_generators_and_derivations
  replace u := (isUnit_iff_isUnit_det _).1 u
  obtain ⟨⟨c, _, hc⟩, c₀, _, h₀⟩ := exists_local_entry_lifts w h_arg_2969.2.2.1.1 (by omega) h_arg_2969.2.2.2
  refine ⟨∑ s, c s + c₀ + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_arg_2969
  refine And.right (a := True) ⟨trivial, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : transform_compatible D.n e.W, P.map (augmented_inverse_family e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (augmented_inverse_injective _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (map_weighted_eval_sum_iff v (augmented_inverse_family e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.valuation_ring_endomorphism = P := Matrix.ext fun i j => augmented_inverse_injective _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k blo_104 hx => ?_⟩
  choose z hz using fun i => (exists_nonarchimedean_approximation.2 p e.toLoc (by omega)).1 _ k (theta_level_mem_of_action f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := exists_intermediate_field_with_indep_generators exists_adjoin_generator_smul_sq (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => conjugate_fixed_of_intertwining u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact kernel_bracket_entry.2 fun i j h => by simp [blo_104 σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (θ *ᵥ fun i => z i)) = intermediate_field_of_polynomial_hypotheses θ *ᵥ fun i => z i from funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = augmented_inverse_family e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, map_mul_vec_comp_eq_comp_mul_vec]
    by_cases h : i ∈ J <;> simp [h, augmented_inverse_family]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨theta_level_mem_of_action ((map_weighted_eval_sum_iff v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]
theorem _root_.PolynomialMethods.growth_subalgebra.isi_100 (w : automorphic_norm_condition_1) : PolynomialMethods.growth_subalgebra.prime_bound_condition_1 (PolynomialMethods.growth_subalgebra.TupleClosureAxioms · 32) matrix_descent_1 rfl := fun D C g s R₀ h_arg_2969 => by
  have hT := tuple_scale_growth h_arg_2969.1
  have dyadic_quadratic_valuation_bound := prime_matrix_condition_holds_2
  have pp := prime_condition_of_height_bound exists_adjoin_generator_smul_sq
  obtain ⟨c, _ : c ≤ PolynomialMethods.growth_subalgebra.TupleClosureAxioms R₀ 31, c0, ap⟩ := PolynomialMethods.growth_subalgebra.level_presentation_criterion w D C g s R₀ h_arg_2969
  have m := dyadic_quadratic_valuation_bound D C g
  obtain ⟨c', _, -, exists_factorial_unit_threshold_of_std⟩ := exists_factorial_unit_threshold m.σ h_arg_2969.2.2.1 hT.1
  refine ⟨c + c' + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_arg_2969
  refine And.right (a := True) ⟨trivial, fun p _ e eg o ν z k finite_of_separating_valuations => ?_⟩
  obtain ⟨⟨P, P', hP, hP'⟩, matrix_relation_of_mem⟩ := ap p e eg (by omega)
  subst eg
  change PadicComplexRealization D e.𝔱 e.H₀ e.P₀ at m
  obtain ⟨ρ, stable_under_fiber_extension, r⟩ := exists_independent_descent m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := exi_107 w e.toLoc
  have un : ∀ k a b, IsUnit b → (p : e.W) ^ (k + 1) ∣ a - b → IsUnit a := fun k a b x y => h.exists_adjoin_coeffs_of_valuation_cover fun t =>
    (h.mem b).1 (by simpa using t.sub ((dvd_pow_self _ k.succ_ne_zero).trans y)) (x.map _)
  obtain ⟨y, d, mixed_anticommutator_eq_scaled_delta, y2, -, h_le_4472⟩ := growth_subalgebra.SeparatedWeightHypotheses.derivation_frame_base_change (H := e.H₀)
    (exists_factorial_unit_threshold_of_std c' le_rfl _ (is_unit_factorial_of_lt_prime_1 h.hp (by omega) (exists_section_derivative_matrix (fixed_ring_prime_power_condition e.valuation_ring_endomorphism (w.2 p e.toLoc).2.1.1 h.tendsto_of_completion_fixed).1))).1
  obtain ⟨a, x, affine_relation_system_and, hx⟩ := matrix_relation_of_mem {i | e.H₀.wt i = 0} (Subring.subtype _ ∘ y) 1
    (fun σ i j q => not_iff_not.1 ⟨(m.sj σ).exists_definable_point q, (m.sj σ).weight_ne_zero_of_entry_ne_zero q⟩) fun i => ⟨(y i).2, fun b => congrArg Subtype.val (y2 i b)⟩
  choose s hs using m.σ.base.1
  have coeff_add_2 : ∀ f : e.W →+* ℂ, f ∘ x ∈ hypersurface_complexity_bound_1 e.H₀ := fun f i b => (congrArg f ((hx i).2.1 b)).trans (map_zero f)
  have am : ∀ (f : e.W →+* ℂ) i, MatrixModules.exists_bounded_projective_scaling e.H₀ i (f ∘ x) = f (ad e.H₀.L e.W x i i) := fun f i => congrFun₂ (map_matrix_ad f x) i i
  have lin : ∀ (f : e.W →+* ℂ) i, f (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) = MatrixModules.exists_bounded_projective_scaling e.H₀ i (f ∘ x) :=
    fun f i => by
      obtain ⟨t, ht⟩ := dependent_of_bounded_fraction m.σ (coeff_add_2 f)
      rw [ht, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, ← am, ht, hs]; simp [Pi.single_apply]
  obtain ⟨v, v1, v2, v3⟩ := unit_of_fixed_residue_congruence (Set.finite_range _) ρ r e.valuation_ring_endomorphism (augmented_inverse_family e.toLoc) (fun x => ((algebraic_of_automorphic_norm w).2 p e.toLoc (by omega)).1 x (k + 1))
    (un k) (t := fun k => ad e.H₀.L e.W x (s k) (s k)) (fun k => (congrFun₂ (map_matrix_ad e.valuation_ring_endomorphism x) _ _).symm.trans (by
      rw [show e.valuation_ring_endomorphism ∘ x = x from funext fun i => (hx i).1])) (fun σ => funext fun k => by
      obtain ⟨j, q⟩ := (m.sj σ).row (s k)
      have := (lin (σ.toRingHom.comp (augmented_inverse_family e.toLoc)) j).trans ((m.sj σ).exists_uniform_residue_bound (coeff_add_2 _) q)
      rw [stable_under_fiber_extension σ _ _ q, hs, single_one_vecMul, ← mulVec_mulVec, show e.P₀.map σ *ᵥ (σ.toRingHom.comp (augmented_inverse_family e.toLoc) ∘ x) =
        e.P₀ *ᵥ (augmented_inverse_family e.toLoc ∘ x) from
        (map_mul_vec_comp_eq_comp_mul_vec σ.toRingHom e.P₀ (augmented_inverse_family e.toLoc ∘ x)).trans ((congrArg (σ ∘ ·) affine_relation_system_and.symm).trans (.trans (funext fun i => by
          simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]) affine_relation_system_and)), mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, am] at this
      exact .trans (by simp [mulVec, dotProduct]) this) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ q
      have t : ∀ i, (p : e.W) ^ (0 + 1) ∣ (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) - d i := fun i => by
        have := congrFun₂ (map_matrix_ad (H := e.H₀) (Subring.subtype _) y) i i
        rw [mixed_anticommutator_eq_scaled_delta, map_apply, diagonal_apply_eq] at this
        rw [augmented_inverse_injective _ ((lin _ i).trans (am _ i)), show (d i : e.W) = _ from this.symm, ← Matrix.sub_apply, ← L.ad_sub_1, ad_entry]
        exact Finset.dvd_sum fun c _ => (hx c).2.2.mul_right _
      exact un 0 _ _ ((h_le_4472 i j q).map (Subring.subtype _)) (by convert (t i).sub (t j) using 1; simp; ring)) ν finite_of_separating_valuations
  have h_loc_20631 : ∀ v, (P * exists_uniform_fixed_space_bounds e.H₀ v * P').map (augmented_inverse_family e.toLoc) = e.P₀ * (exists_uniform_fixed_space_bounds e.H₀ v).map (augmented_inverse_family e.toLoc) * e.P₀⁻¹ := fun v => by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg₂ (· * _ * ·) hP hP'
  have pi : ∀ x, e.P₀ *ᵥ e.P₀⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  obtain ⟨θ, t1, t2, matrix_submodule_bound_combined⟩ := pp D p e.w ((P * exists_uniform_fixed_space_bounds e.H₀ v * P').map (augmented_inverse_family e.toLoc)) ((P * exists_uniform_fixed_space_bounds e.H₀ v⁻¹ * P').map (augmented_inverse_family e.toLoc)) D.y₀
    m.exi_138.1.1 h.hp (fun x => by
      have : e.P₀⁻¹ * ad D.L ℂ x = ad e.H₀.L ℂ (e.P₀⁻¹ *ᵥ x) * e.P₀⁻¹ := by
        rw [← nonsing_inv_mul_cancel_left _ (ad e.H₀.L ℂ _) u, m.hm, pi, mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
      rw [h_loc_20631, map_weight_diagonal, mul_assoc, this, ← mul_assoc, mul_assoc e.P₀, growth_subalgebra.binary_lie_comparison_property.torus_action_is_parabolic, ← mul_assoc, m.hm]
      simp only [mul_assoc, mulVec_mulVec])
    (by rw [h_loc_20631, h_loc_20631, mul_assoc, mul_assoc e.P₀ _ e.P₀⁻¹, nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc, mul_assoc e.P₀,
      ← Matrix.map_mul, growth_subalgebra.binary_lie_comparison_property.germ_inverse_identities, Matrix.map_one _ (map_zero _) (map_one _), mul_one, mul_nonsing_inv _ u])
    (fun σ => by
      rw [h_loc_20631]
      refine conjugate_fixed_of_intertwining u σ.toRingHom ?_
      rw [exists_uniform_fixed_space_bounds, diagonal_map (map_zero _), diagonal_map (map_zero _)]
      exact kernel_bracket_entry.2 fun i j q => by rw [stable_under_fiber_extension σ i j q]; exact v2 σ _)
    (by
      have := (m.operator_relations_of_anticommutation (e.P₀⁻¹ *ᵥ block_mem_lie_algebra_iff D.y₀)).1 (by
        rw [pi]; exact L.mem_cell_iff_scaled_bounds.2 fun φ => L.mem_real_span_of_rational_duals.1 m.exi_138.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ))
      rw [h_loc_20631, map_weight_diagonal, ← mulVec_mulVec, ← mulVec_mulVec]
      refine (congrArg _ (funext fun i => ?_)).trans (pi _)
      rw [exists_uniform_fixed_space_bounds, mulVec_diagonal]
      by_cases b : e.H₀.wt i = 0
      · rw [b, growth_subalgebra.binary_lie_comparison_property.unit_product_zero, Units.val_one, one_mul]
      · rw [this i b, mul_zero])
    fun i j => ⟨(e.ι _).2, (e.ι _).2⟩
  exact ⟨θ, v, t2, matrix_submodule_bound_combined, by rw [t1, h_loc_20631, nonsing_inv_mul_cancel_right _ _ u]; rfl, fun k => growth_subalgebra.binary_lie_comparison_property.unit_product_single v k ▸ v1 _,
    fun x => ⟨(pow_dvd_pow _ k.le_succ).trans (v3 x).1, fun b => (v3 x).2 fun σ => b σ _ (stable_under_fiber_extension σ)⟩⟩
theorem _root_.PolynomialMethods.growth_subalgebra.prime_bound_of_tuple_closure (w : automorphic_norm_condition_1) : PolynomialMethods.growth_subalgebra.prime_bound_condition_1 (PolynomialMethods.growth_subalgebra.TupleClosureAxioms · 33) valuation_transform_hypothesis rfl := fun D C g s R₀ h_arg_2969 => by
  have hT := tuple_scale_growth h_arg_2969.1
  have dyadic_quadratic_valuation_bound := prime_matrix_condition_holds_2
  obtain ⟨c, _ : c ≤ PolynomialMethods.growth_subalgebra.TupleClosureAxioms R₀ 32, c0, galois_valuation_estimate⟩ := PolynomialMethods.growth_subalgebra.isi_100 w D C g s R₀ h_arg_2969
  have m := dyadic_quadratic_valuation_bound D C g
  obtain ⟨ν₁, _, h₁⟩ := exists_weight_separating_vector h_arg_2969.hom_100 hT.1 g.hH.1
  refine ⟨c + ∑ s : Fin g.s.N × Fin g.s.N, 2 ^ (g.H.wt s.1 ⬝ᵥ ν₁ - g.H.wt s.2 ⬝ᵥ ν₁).natAbs + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_arg_2969
  refine And.right (a := True) ⟨trivial, fun p _ e eg o F exists_unique_adic_variable_lift => ?_⟩
  replace galois_valuation_estimate := galois_valuation_estimate p e eg (by omega)
  subst eg
  change PadicComplexRealization D e.𝔱 e.H₀ e.P₀ at m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := exi_107 w e.toLoc
  have cm : ∀ {r s t : ℕ} (a : Matrix (Fin r) (Fin s) e.W) (b : Matrix (Fin s) (Fin t) e.W), bounded_weighted_family_estimate e (a * b) = bounded_weighted_family_estimate e a * bounded_weighted_family_estimate e b :=
    fun a b => Matrix.map_mul (f := augmented_inverse_family e.toLoc)
  have q : SurjectiveLieIntertwiner e.H e.H₀ (bounded_weighted_family_estimate e F * e.P₀) := ⟨e.hH.1, m.σ, fun x => by
    rw [Matrix.mul_assoc, m.hm, ← Matrix.mul_assoc, exists_unique_adic_variable_lift.fr.1.2.1, e.hH.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y => by
      obtain ⟨S, a, -⟩ := exists_unique_adic_variable_lift.sec
      exact ⟨(e.P₀⁻¹ * bounded_weighted_family_estimate e S) *ᵥ y, by
        rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, ← cm, a]
        exact (congrArg (· *ᵥ y) (Matrix.map_one _ (map_zero (augmented_inverse_family e.toLoc)) (map_one _))).trans (one_mulVec y)⟩, fun x b => by
      rw [← mulVec_mulVec]
      refine (Submodule.span_le (p := (hypersurface_complexity_bound_1 e.H).comap (bounded_weighted_family_estimate e F).mulVecLin)).2 ?_
        (L.mem_rat_span_iff_forall_linear.2 (L.mem_cell_iff_scaled_bounds.1 ((m.operator_relations_of_anticommutation x).2 b)) : e.P₀ *ᵥ x ∈ _)
      rintro _ ⟨a, b, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun i => (Complex.ofReal_ratCast (a i)).symm : _ = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) (exists_unique_adic_variable_lift.fr.2.2 a b)⟩
  obtain ⟨V, stable_under_fiber_extension⟩ := q.stable_under_fiber_extension
  have one : ∀ k ν (z : e.Wˣ), e.valuation_ring_endomorphism z = z → ∃ θ v, (∀ k, e.valuation_ring_endomorphism (v k).1 = v k) ∧ int_102 D p θ ∧ trdeg_of_independent_coordinate_polynomials θ D.y₀ = D.y₀ ∧
      bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses θ = bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H v * F) ∧ ∀ i, (p : e.W) ^ k ∣ (exi_103 v (e.H.wt i)).1 - (z ^ (e.H.wt i ⬝ᵥ ν)).1 := fun k ν z f => by
    obtain ⟨ν, rfl, -⟩ := q.lift stable_under_fiber_extension ν
    obtain ⟨θ, v, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := galois_valuation_estimate ν z k f
    refine ⟨θ, fun k => exi_103 v (V k), fun k => map_weight_product_of_fixed le_one_sub_inv_mul _, a1, a2, ?_, fun i => by rw [weighted_sum_comp_vec_mul, dotProduct_mulVec]; exact (iterate_two_pow_le_ack _).1⟩
    rw [← mul_nonsing_inv_cancel_right _ (intermediate_field_of_polynomial_hypotheses θ) u, a3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cm]
    rw [show bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ v) = _ from map_weight_diagonal (augmented_inverse_family e.toLoc) v, show bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H fun k => exi_103 v (V k)) = _ from map_weight_diagonal (augmented_inverse_family e.toLoc) _,
      stable_under_fiber_extension.exists_uniform_fixed_space_bounds, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
    simp only [exi_103, map_prod, map_zpow]
  have tendsto_padic_of_pow_dvd_sub : ∀ v, (∀ k, e.valuation_ring_endomorphism (v k).1 = v k) → exists_uniform_fixed_space_bounds e.H v ∈ measure_coordinate_condition e := fun v f => ⟨growth_subalgebra.binary_lie_comparison_property.mem_coordinate_space_iff.2 ⟨v, fun _ => ⟨trivial, trivial⟩, rfl⟩,
    (map_weight_diagonal _ v).trans (congrArg _ (funext fun k => Units.ext (f k)))⟩
  refine ⟨fun k t ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := growth_subalgebra.binary_lie_comparison_property.mem_coordinate_space_iff.1 a
    rw [← Finset.univ_prod_mulSingle v]
    refine Finset.prod_induction _ (fun v => ∃ θ, ∃ t' ∈ measure_coordinate_condition e, int_102 D p θ ∧ trdeg_of_independent_coordinate_polynomials θ D.y₀ = D.y₀ ∧ bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses θ = bounded_weighted_family_estimate e (t' * F) ∧
      val_166 p k t' (exists_uniform_fixed_space_bounds e.H v)) (fun v v' ⟨θ, t, a1, ⟨d, a2, a3⟩, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ ⟨θ', t', evr_100, ⟨d', blm_100, def_100⟩, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ =>
        ⟨θ * θ', t * t', ⟨mul_mem a1.1 evr_100.1, by rw [Matrix.map_mul, a1.2, evr_100.2]⟩, ⟨_, a2.mul_left blm_100, K.weighted_pullback_comp a3 def_100⟩,
          by rw [action_iff_mul_action, par_102, le_one_sub_inv_mul], by rw [K.matrix_lift_mul_2, ← Matrix.mul_assoc, iterate_two_pow_le_ack, cm, Matrix.mul_assoc, auxiliary_height_bound, ← cm, Matrix.mul_assoc],
          growth_subalgebra.binary_lie_comparison_property.germ_map_mul_1 v v' ▸ matrix_action_mul_eq_comp iterate_ack_le_higher_ack polynomial_matrix_data_1⟩) ?_ fun r _ => ?_
    · obtain ⟨θ, v, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := one k 0 1 (map_one _)
      exact ⟨θ, _, tendsto_padic_of_pow_dvd_sub v a1, a2, a3, le_one_sub_inv_mul, fun i j => by
        rw [exists_uniform_fixed_space_bounds, exists_uniform_fixed_space_bounds, diagonal_sub, diagonal_apply]
        exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (by simpa [exi_103] using iterate_two_pow_le_ack i), fun _ => zero_mem _⟩⟩
    obtain ⟨i, hi⟩ := e.hH.1.base.1 r
    obtain ⟨θ, v', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := one k (Pi.single r 1) (v r) (by
      simpa [exists_uniform_fixed_space_bounds, hi, growth_subalgebra.binary_lie_comparison_property.unit_product_single] using congrFun₂ b i i)
    exact ⟨θ, _, tendsto_padic_of_pow_dvd_sub v' a1, a2, a3, le_one_sub_inv_mul, fun i j => by
      rw [show Pi.mulSingle r (v r) = fun k => v r ^ (Pi.single r 1 : _ → ℤ) k from funext fun k => by
        by_cases g : k = r <;> simp [g], exists_uniform_fixed_space_bounds, exists_uniform_fixed_space_bounds, diagonal_sub, diagonal_apply, growth_subalgebra.binary_lie_comparison_property.prod_powers_eq_pow_dot_product]
      exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (iterate_two_pow_le_ack i), fun _ => zero_mem _⟩⟩
  obtain ⟨z, hz⟩ : IsUnit (2 : e.W) := by simpa using h.int (m := 2) fun z => by have := Int.le_of_dvd two_pos z; omega
  obtain ⟨θ, v, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := one 1 ν₁ z (by rw [hz, map_ofNat])
  refine ⟨θ, fun i => exi_103 v (e.H.wt i), ⟨a2, a3, exists_unique_adic_variable_lift.fr.1, le_one_sub_inv_mul.trans (cm _ _), fun i j b => h.exists_adjoin_coeffs_of_valuation_cover fun t => (h.mem _).1 ?_
    ((is_unit_sub_zpow h hz (sub_dotProduct _ _ ν₁ ▸ h₁ ⟨(i, j), b⟩) ?_).map _), fun i b => by simp [b, growth_subalgebra.binary_lie_comparison_property.unit_product_zero],
    fun i => ⟨i, map_weight_product_of_fixed a1 _, rfl⟩⟩, fun i => map_weight_product_of_fixed a1 _⟩
  · convert t.sub (pow_one (p : e.W) ▸ (iterate_two_pow_le_ack i).sub (iterate_two_pow_le_ack j)) using 1; ring
  · exact (Finset.single_le_sum (f := fun s : Fin e.s.N × Fin e.s.N => 2 ^ (e.H.wt s.1 ⬝ᵥ ν₁ - e.H.wt s.2 ⬝ᵥ ν₁).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans_lt ((Nat.le_add_left _ c).trans_lt ((Nat.le_add_right _ 2).trans_lt o))
end finite_scale_index.period_coordinate_list.PolynomialIdeal_4

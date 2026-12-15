import P.DependentPairGermBound_M92353

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1
open MvPowerSeries IsLocalRing finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open matrix_coordinate_polynomial (IsRationalIsomorphismWithDenominators NondegenerateThetaFrame)
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p j N : ℕ} {e f : T.R} {w w' : ValuationSubring T.Ω} {A H : Subgroup T.G}
  {g β γ : T.G} {s s' : ℂˣ} {Φ Φ' : InvariantTensorStabilizer T} {x y : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T} {𝓗 : Set T.G}

theorem dual_lie_frames_of_height (G : PairedRepresentationBounds m V p) (b : monodromy_comparison_condition m V p s g Φ x I τ) (W : DifferentialHeightData m V τ w) : DualLieFrames m V p Φ w :=
  ⟨W.1, fun i => (W.2 _ (b.fr i).1).1, ⟨I 0, valuation_eq_one_of_constant_coeff W (b.fr _).1 (by rw [b.exists_maximal_ideal_of_valuation.1.2.2.1, b.pb.1, b.pb.2]; exact eq_zero_of_pairing_vanishes G b.exists_maximal_ideal_of_valuation.1)⟩,
    fun i l => (W.2 _ (compatible_lift_of_weighted_bounds ((b.fr i).2 l))).2.2 ((b.fr i).2 l)⟩
theorem isi_100 (transfer_invariant_valuation_predicate : exists_adjoint_weight_projector) (G : PairedRepresentationBounds m V p) (u : m.ValuationIntegralityCriterion V w) (β : T.G) : ∃ s Φ, Int_100 s β Φ ∧ (∀ i, T.ι (Φ (m.z i)) ∈ w) ∧
    ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1 := by
  obtain ⟨i, z⟩ := exists_coordinate_valuation_one G u
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨l, analytic_at_of_local_condition, l1⟩ := eval_weighted_homogeneous_scale w (fun i => T.ι (T.ρ β⁻¹ (m.z i))) ⟨i, by simpa using (is_unit_at_iff_valuation_eq_one.1 z).1⟩
  obtain ⟨c, e⟩ := G.val u (T.ι (T.ρ β⁻¹ (m.z l)))⁻¹
  have c0 : (c : ℂ) ≠ 0 := fun t => analytic_at_of_local_condition (by simpa [show c = 0 from Subtype.ext t] using e)
  obtain ⟨Φ, b⟩ := (transfer_invariant_valuation_predicate T).2.2 (.mk0 _ c0) β c.2
  have k : ∀ i, w.valuation (T.ι (Φ (m.z i))) = w.valuation (T.ι (T.ρ β⁻¹ (m.z i)) / T.ι (T.ρ β⁻¹ (m.z l))) := fun i => by
    rw [show Φ (m.z i) = T.ρ β⁻¹ (m.z i) * algebraMap Alg_100 T.R c from eq_of_agree_on_eigenvectors fun x => by
      rw [b, PadicComplexRealization.eval_chart_coordinate, map_mul, eval_action, inv_inv, AlgHom.commutes, mul_comm]; rfl, map_mul, map_mul, ← e, ← map_mul, div_eq_mul_inv]
  exact ⟨_, Φ, b, fun i => (w.valuation_le_one_iff _).1 (k i ▸ diagonal_exponent_le_add_one (l1 i)), l, by rw [k, div_self analytic_at_of_local_condition, map_one]⟩
theorem exists_theta_addition_numerator (B : IsRationalIsomorphismWithDenominators m.Γ 𝓗 N) : ∃ R : Finset T.G, ∀ β ∈ 𝓗, ∃ r ∈ R, r * β⁻¹ ∈ m.Γ := by
  obtain ⟨-, S, -, k⟩ := B
  have := fun t => finite_cartier_operator (m := m) le_rfl (subspace_image_mem_open m.op.1 t)
  refine ⟨(S.finite_toSet.biUnion fun t _ => Set.finite_range fun q : CartierOperator m.Γ (exists_alg_equiv_of_fixed_values t m.Γ) => t * (q.out : T.G)⁻¹).toFinset, fun β b => ?_⟩
  obtain ⟨t, t1, t2⟩ := k β b
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul ((exists_alg_equiv_of_fixed_values t m.Γ).subgroupOf m.Γ) ⟨_, inv_mem t2⟩
  refine ⟨_, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion t1 ⟨(⟨_, inv_mem t2⟩ : m.Γ), rfl⟩), ?_⟩
  beta_reduce
  rw [e]
  simpa [mul_assoc] using inv_mem (show t * a.1.1 * t⁻¹ ∈ m.Γ from a.2)
theorem nondegenerate_theta_frame_smul {y' : T.X} (h : NondegenerateThetaFrame m V p y y') (a : γ ∈ m.Γ) (b : β ∈ m.Γ) : NondegenerateThetaFrame m V p (γ • y) (β • y') :=
  ⟨h.1.smul a, h.2.imp fun _ k i => by rw [eventually_exists_fixed_witness (m.mem_subgroup_space_of_mem_top i) a, eventually_exists_fixed_witness (m.mem_subgroup_space_of_mem_top i) b]; exact k i⟩

theorem exists_eventual_simultaneous_approximation (transfer_invariant_valuation_predicate : exists_adjoint_weight_projector) (integral_field_realization_norm_of_coords : weighted_residue_transform) (ge : product_locus_dimension_bound_1) (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) : UniformBounds_1 := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ B a b
  obtain ⟨w, W, -⟩ := valuation_div_lt_one_iff weighted_polynomial_degree G b.exists_maximal_ideal_of_valuation.1
  have F := dual_lie_frames_of_height G b W
  replace b := b.pb.1
  have J := F.section_of_specialization ge weighted_polynomial_degree G b
  have D := F.exists_approx_of_decomposition_invariant G (lie_102 B a).1 b J
  obtain ⟨e, S⟩ := D.coefficient_property_of_finite_expansion W.1 (arithmetic_family_mem δ) inf_le_left
  obtain ⟨R, hR⟩ := exists_theta_addition_numerator B
  choose d f f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine using fun r : T.G => show ∃ d, ∃ f ∈ m.B V ⊥, T.ideal_tuple_condition d f ∧ w.valuation (T.ι f) = 1 ∧ ∀ y,
      V.valuation (T.ev y f) = 1 → r ∈ 𝓗 → NondegenerateThetaFrame m V p y (r • y) → r * δ⁻¹ ∈ m.Γ by
    obtain ⟨s', Φ', b', o, u⟩ := isi_100 transfer_invariant_valuation_predicate G W.1 r
    by_cases n : ∀ i l : m.κ, w.valuation (T.ι (symplectic_similitude_restriction p Φ' i l)) < 1
    · refine ⟨0, 1, one_mem _, by simpa using algebra_map_mem_level_zero 1, by simp, fun _ _ k _ => ?_⟩
      obtain ⟨γ, l, q, y⟩ := lift_unique_of_jacobian G B a k b b' J (DualLieFrames.section_of_specialization ge weighted_polynomial_degree G b' ⟨W.1, o, u, n⟩)
      simpa [mul_assoc] using mul_mem q (inv_mem (show δ * γ * δ⁻¹ ∈ m.Γ from
        (D γ l fun j f r d => y j f (m.sum_smul_div_pow_mem.1 r).1 d (map_mem_valuation_subring_of_integrality W.1 r)).2))
    obtain ⟨i, l, n⟩ : ∃ i l : m.κ, ¬ w.valuation (T.ι (symplectic_similitude_restriction p Φ' i l)) < 1 := by simpa only [not_forall] using n
    choose k t t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level using fun i => projective_image_valuation G bot_le W.1 mem_fixed_space_bot_1 (o i) ((ideal_tuple_map b').2 (m.map_zeta_ratio_inv_action i))
    have q : ∀ i, (∏ i, t i) * Φ' (m.z i) ∈ m.B V ⊥ := fun i => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]; exact mul_mem (prod_mem fun i _ => t1 i) (integral_base_of_positive_level i)
    have z := fun i => pow_mem (m.top_bound_le_subgroup_bound (V := V) bot_le (m.coordinate_mem_of_irreducible_chart V i)) p
    have v : (∏ i, t i) * symplectic_similitude_restriction p Φ' i l ∈ m.B V ⊥ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc]; exact sub_mem (mul_mem (q i) (z l)) (mul_mem (q l) (z i))
    exact ⟨_, _, v, total_degree_mul_le_of_add_le (ideal_tuple_condition_sum_prod _ fun i _ => t2 i) (similitude_restriction_mem_intersection b' i l).1, bounded_doubled_coordinates (map_mem_valuation_subring_of_integrality W.1 v) (by rwa [map_mul, valuation_mul_of_left_eq_one (by simp [matrix_submodule_bound_combined])]),
      fun y u _ h => ((valuation_symplectic_eval_lt_one G.1.ne_zero b' h (fun i => PadicComplexRealization.eval_mem_of_generators_mem h.1.1 (q i)) i l).ne u).elim⟩
  obtain ⟨N, lie_adjoint_matrix⟩ := S.dependent_pair_germ_bound G integral_field_realization_norm_of_coords b F
  obtain ⟨i, u⟩ := F.one
  obtain ⟨j, period_pairing_sequence⟩ := S.dg
  have P := prod_mem (t := R) fun r _ => f1 r
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_prime_le_of_derivative_det_not_mem le_rfl (mul_mem (mul_mem (constantZero_1 S.mem) (lie_adjoint_matrix i)) P) T.ι (fun _ => map_mem_valuation_subring_of_integrality W.1) (by simp [S.one, u, map_ring_bifiltration_exp_mul_exp])
  obtain ⟨k, h3⟩ := h3 _ (total_degree_mul_le_of_add_le (total_degree_mul_le_of_add_le period_pairing_sequence (total_degree_mul_le_of_add_le (total_degree_pow_le_of_mul_le period_pairing_sequence N) ((ideal_tuple_map b).2 (m.map_zeta_ratio_inv_action i)))) (ideal_tuple_condition_sum_prod R fun r _ => f2 r))
  refine ⟨k, ⟨h, mem_top_of_mem_bot G (constantZero_1 h1) (m.sum_smul_div_pow_mem.1 h1).1⟩, h3, fun t => ((W.1 _).2.2 t).ne h2, fun y o v => ?_⟩
  obtain ⟨γ, l, v⟩ : ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) (e * (e ^ N * Φ (m.z i)) * ∏ r ∈ R, f r)) = 1 := by_contra fun n =>
    (show V.valuation _ < 1 from h4 (valuation_preimage_add_submonoid (T.ev y : T.R →+* ℂ) V) fun γ l t r => show V.valuation (T.ev y _) < 1 by
      rw [map_mul, eval_action]
      exact small (valuation_eval_var_lt_one (PadicComplexRealization.eval_mem_of_generators_mem (o.smul (inv_mem l)).1 (mul_mem (mul_mem (constantZero_1 S.mem) (lie_adjoint_matrix i)) P)) fun z => n ⟨_, inv_mem l, z⟩)
        (PadicComplexRealization.eval_mem_of_generators_mem o.1 r)).ne v
  replace o := o.smul l
  have t := fun f (r : f ∈ m.B V ⊥) => PadicComplexRealization.eval_mem_of_generators_mem o.1 r
  rw [map_mul (T.ev _), map_mul (T.ev _)] at v
  obtain ⟨v1, v3⟩ := valuation_eq_one_of_mul_eq_one (mul_mem (t _ (constantZero_1 S.mem)) (t _ (lie_adjoint_matrix i))) (t _ P) v
  obtain ⟨v1, v2⟩ := valuation_eq_one_of_mul_eq_one (t _ (constantZero_1 S.mem)) (t _ (lie_adjoint_matrix i)) v1
  refine ⟨γ, l, ?_, fun β k mixed_anticommutator_eq_scaled_delta => ?_⟩
  · obtain ⟨I', τ', c⟩ := (weighted_polynomial_degree T m V p G _).1 o
    replace v2 : V.valuation (T.ev (γ • y) (Φ (m.z i))) = 1 := by simpa [v1] using v2
    have := nondegenerate_theta_frame_smul (y' := δ • γ • y) ⟨o, s * T.ev (γ • y) (m.z i) ^ p / T.ev (γ • y) (Φ (m.z i)), fun n => by
      have := (is_unit_at_iff_valuation_eq_one.1 v2).1
      rw [← valuation_mul_of_left_eq_one v2]
      convert (S.compatible_lift_of_unit_eval G integral_field_realization_norm_of_coords weighted_polynomial_degree c v1 (similitude_restriction_mem_intersection b n i).2 (mem_image_iff_mul_vec_mem (F.fr n i))).2 (F.fr n i) 0 using 2
      rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, map_mul, map_mul, map_pow, map_pow, b _ (m.z n), PadicComplexRealization.eval_chart_coordinate]
      field_simp⟩ (inv_mem l) (one_mem _)
    simpa [mul_smul] using this
  have k := (B.1 β k _ (inv_mem l)).2
  obtain ⟨r, r1, r2⟩ := hR _ k
  rw [← Finset.mul_prod_erase R f r1, map_mul (T.ev _)] at v3
  have := lie_bracket_matrix_intertwine r _ (valuation_eq_one_of_mul_eq_one (t _ (f1 r)) (t _ (prod_mem fun r _ => f1 r)) v3).1 (by simpa [mul_assoc] using (B.1 _ k _ r2).1)
    (by simpa [mul_smul] using nondegenerate_theta_frame_smul mixed_anticommutator_eq_scaled_delta l r2)
  simpa [mul_assoc] using mul_mem (inv_mem r2) this

theorem realization_cross_products_eq (b : Int_100 s g Φ) (b' : Int_100 s' g Φ') (i l : m.κ) : Φ (m.z i) * Φ' (m.z l) = Φ (m.z l) * Φ' (m.z i) := eq_of_agree_on_eigenvectors fun x => by
  simp only [map_mul, b _ _, b' _ _, PadicComplexRealization.eval_chart_coordinate]; ring
theorem affine_relation_arithmetic_action (G : PairedRepresentationBounds m V p) (l : m.Ari_100 A) (le : H ≤ m.Γ) (u : m.ValuationIntegralityCriterion V w) (u' : m.ValuationIntegralityCriterion V w')
    (h : ∀ f ∈ m.B V H, w'.valuation (T.ι f) < 1 → w.valuation (T.ι f) < 1) : ∃ γ ∈ H, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A,
      (w.valuation (T.ι f) < 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) < 1) ∧ (w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) = 1) := by
  classical
  have := finite_cartier_operator le l.op
  have := Fintype.ofFinite (CartierOperator H A)
  choose P scaled_corrections_mem_valuation_subring BinaryPolynomial_1 using fun q : CartierOperator H A => dist_le_of_observable_family_close.T.exists_balanced_affine_rescaling ((T.ι.comp (T.ρ q.out : T.R →+* T.R)).comp (m.B V A).subtype) w
    fun b => map_mem_valuation_subring_of_integrality u (convergent_power_series (le q.out.2) b.2)
  obtain ⟨Q, -, weighted_value_condition⟩ := dist_le_of_observable_family_close.T.exists_balanced_affine_rescaling (T.ι.comp (m.B V A).subtype) w' fun b => map_mem_valuation_subring_of_integrality u' b.2
  obtain ⟨q, -, k⟩ := (Ideal.subset_union_prime_finite (Set.finite_univ (α := CartierOperator H A)) (f := P) (1 : H) (1 : H) (fun i _ _ _ => scaled_corrections_mem_valuation_subring i)
      (I := Q)).1 fun b r => by_contra fun n => by
    have a := (m.sum_smul_div_pow_mem.1 b.2).1
    have t := fun q : CartierOperator H A => convergent_power_series (le q.out.2) b.2
    refine (h (∏ q : CartierOperator H A, T.ρ q.out b.1) (m.sum_smul_div_pow_mem.2 ⟨by simpa [Polynomial.coeff_zero_prod] using map_weighted_sum_of_fixed a 0,
      bracket_mem_bot_right.1 (prod_mem fun q _ => t q)⟩) ?_).ne ?_
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((1 : H) : CartierOperator H A)), one_out_action_eq_self a, map_mul]
      exact small ((weighted_value_condition b).1 r) (map_mem_valuation_subring_of_integrality u' (prod_mem fun q _ => t q))
    · rw [map_prod, map_prod]
      exact Finset.prod_eq_one fun q _ => bounded_doubled_coordinates (map_mem_valuation_subring_of_integrality u (t q)) fun z => n (Set.mem_biUnion trivial ((BinaryPolynomial_1 q b).2 z))
  have a := inv_mem (le q.out.2)
  have shifted_commutator_sandwich_eq_zero : ∀ f ∈ m.B V A, w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ (q.out : T.G)⁻¹ f)) = 1 := fun f b t => bounded_doubled_coordinates (map_mem_valuation_subring_of_integrality u' (convergent_power_series a b))
    fun z => ((BinaryPolynomial_1 q _).1 (k ((weighted_value_condition ⟨_, l.trace_span_of_paired_scalars V a b⟩).2 z))).ne ((congrArg (fun y => w.valuation (T.ι y)) (action_inv_apply _ f)).trans t)
  refine ⟨q.out, q.out.2, fun f b => ⟨fun t => ?_, fun t => ?_⟩⟩
  · obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_scalar_inverse_factorization G u t
    obtain ⟨e, e1, e2, spe_100⟩ := transcendence_basis_derivation_estimate G l.le u ((ThetaLevelHypotheses A).mul_mem ((ThetaLevelHypotheses A).algebraMap_mem _) b) c2
    rw [curve_point_vanishing_of_fiber_hypotheses, map_mul, map_mul, AlgEquiv.commutes]
    exact small ((u'.valuation_map_lt_one_iff_2 c).2 c1) (mem_of_valuation_one_of_mul_mem (shifted_commutator_sandwich_eq_zero e e1 e2) (by rw [← map_mul, ← map_mul]; exact map_mem_valuation_subring_of_integrality u' (convergent_power_series a spe_100)))
  · obtain ⟨e, e1, e2, spe_100⟩ := transcendence_basis_derivation_estimate G l.le u b (mem_of_valuation_eq_one t)
    rw [← valuation_mul_of_left_eq_one (shifted_commutator_sandwich_eq_zero e e1 e2), ← map_mul T.ι, ← map_mul]; exact shifted_commutator_sandwich_eq_zero _ spe_100 (by simp [e2, t])

theorem prime_valuation_of_adic_lifting (transfer_invariant_valuation_predicate : exists_adjoint_weight_projector) (ge : product_locus_dimension_bound_1) (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (exists_unique_adic_variable_lift : differential_height_valuation_condition) (cn : ring_lift_and_power_comparison_condition) : bounded_sum_filtration_of_lift_comparison := by
  rintro T m V p G 𝓗 δ s Φ x I τ s' Φ' y I' τ' B a exists_integral_commutator_expansion b' c ⟨u, -, -, -, h⟩ σ Ψ A projective_realization_bound variable_degree_and_coeff_le lv eA
  obtain ⟨w, W, -⟩ := valuation_div_lt_one_iff weighted_polynomial_degree G exists_integral_commutator_expansion.exists_maximal_ideal_of_valuation.1
  obtain ⟨w', W', k⟩ := valuation_div_lt_one_iff weighted_polynomial_degree G c
  have F := dual_lie_frames_of_height G exists_integral_commutator_expansion W
  have b := exists_integral_commutator_expansion.pb.1
  have t := c.2.2.1
  have z := eq_zero_of_pairing_vanishes G c
  set i := I' 0
  have zp := fun l => (prime_pow_mem_bounded_series (prime_valuation_lt_one G) ((weighted_polynomial_degree T m V p G y).2 I' τ' c (projective_filtration_family m V l)).1).1
  have n : τ' (Φ (m.z i)) * (τ' (Φ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ fun e => (h i 0).ne (by
    rw [t, b, PadicComplexRealization.eval_chart_coordinate, mul_eq_zero_iff_left s.ne_zero] at e
    simp [t, b' _ _, PadicComplexRealization.eval_chart_coordinate, e, z])
  obtain ⟨u, h⟩ : ∃ u, ∀ l, WeightedIrreducibilityBounds V (u * τ' (Φ (m.z l)) - τ' (m.z l) ^ p) := ⟨u * τ' (Φ' (m.z i)) * (τ' (Φ (m.z i)))⁻¹, fun l => by
    have := congrArg τ' (realization_cross_products_eq b b' i l)
    simp only [map_mul] at this
    convert h l using 2
    linear_combination u * τ' (Φ' (m.z l)) * n - u * (τ' (Φ (m.z i)))⁻¹ * this⟩
  have h1 : ∀ l, CompatibleRingLift V (u * τ' (Φ (m.z l))) := fun l => sub_add_cancel (u * _) _ ▸ fun a => add_mem (compatible_lift_of_weighted_bounds (h l) a) (zp l a)
  have h0 : ∀ l, V.valuation (constantCoeff u * T.ev y (Φ (m.z l)) - T.ev y (m.z l) ^ p) < 1 := fun l => by simpa [t] using h l 0
  have h2 : V.valuation (constantCoeff u * T.ev y (Φ (m.z i))) = 1 := mab_100 (by simp [z]) (h0 i)
  have i0 : T.ι (Φ (m.z i)) ≠ 0 := fun e => by simp [show Φ (m.z i) = 0 from local_inclusion_injective (e.trans (map_zero _).symm)] at h2
  obtain ⟨s₁, Φ₁, b₁, o, v⟩ := isi_100 transfer_invariant_valuation_predicate G W'.1 δ
  have F₁ : DualLieFrames m V p Φ₁ w' := ⟨W'.1, o, v, fun l n => by
    have : WeightedIrreducibilityBounds V (u * τ' (symplectic_similitude_restriction p Φ l n)) := by
      convert weighted_bounds_subst (weighted_bounds_mul (h l) (zp n)) (weighted_bounds_mul (h n) (zp l)) using 1
      simp only [map_sub, map_mul, map_pow, projective_filtration_family]; ring
    convert homogeneous_system_change_of_basis (o i) ((k _ _ u (compatible_lift_of_weighted_bounds this) (h1 i) (nsmul_eq_zero_iff_mem_lattice (by simpa [t] using h2))).2 this) using 2
    rw [← mul_div_assoc, eq_div_iff i0, ← map_mul, ← map_mul]
    exact congrArg _ (by linear_combination m.z n ^ p * realization_cross_products_eq b b₁ i l - m.z l ^ p * realization_cross_products_eq b b₁ i n)⟩
  obtain ⟨N, le, l⟩ := m.monomial_circuit_antitone ((T.up A lv.1).2.1 _ (subspace_image_mem_open lv.1 δ))
  obtain ⟨γ, g1, g2⟩ := affine_relation_arithmetic_action G l (H := m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ) inf_le_left W.1 W'.1 fun f r q => valuation_lt_one_of_coefficients T.ι fun j => exists_rescaled_parameter_bounds G (lie_102 B a).1 b b₁
    (F.section_of_specialization ge weighted_polynomial_degree G b) (F₁.section_of_specialization ge weighted_polynomial_degree G b₁) (m.sum_smul_div_pow_mem.1 (PadicComplexRealization.coeff_recursive_weight_mem r j)).1 (recursive_coeff_mem_1 f j) (map_mem_valuation_subring_of_integrality W.1 (PadicComplexRealization.coeff_recursive_weight_mem r j)) (grw W'.1 r q j)
  obtain ⟨valuation_one_of_integrality_criterion, modular_divisibility_of_parabolic_product⟩ := cn T m V p G 1 s δ Φ x I τ σ Ψ A (by rwa [pow_one]) (by rwa [pow_one]) variable_degree_and_coeff_le lv eA
  replace exists_unique_adic_variable_lift := (exists_unique_adic_variable_lift T m V p G A lv.1 lv.2.1 eA).1
  have c₁ := action_preserves_valuation_ideal G c g1.1
  have φ : ∀ l, T.ρ γ⁻¹ (Φ (m.z l)) = Φ (m.z l) := fun l => fixed_of_conjugate_fixed b (m.mem_subgroup_space_of_mem_top l) _ (inv_mem g1)
  let r : ℂˣ := .mk0 _ (left_ne_zero_of_mul (is_unit_at_iff_valuation_eq_one.1 h2).1)
  have e : ∀ l, T.ev (r • s • δ • γ • y) (m.z l) = constantCoeff u * T.ev y (Φ (m.z l)) := fun l => by
    rw [PadicComplexRealization.eval_chart_coordinate, ← b, eventually_exists_fixed_witness (fixed_of_conjugate_fixed b (m.mem_subgroup_space_of_mem_top l)) g1]; rfl
  have pt : ∀ y', (∀ l, V.valuation (T.ev y' (m.z l) - T.ev y (m.z l) ^ p) < 1) → m.WittCoordinateLift V y' := fun y' q => PadicComplexRealization.witt_coordinate_lift_iff.2
    ⟨fun l => sub_add_cancel (T.ev y' _) _ ▸ add_mem (mem_image_iff_mul_vec_mem (q l)) (pow_mem (c.1.1 l) p),
      (PadicComplexRealization.witt_coordinate_lift_iff.1 c.1).2.imp fun _ d => ⟨d.1, fun l v => mab_100 (by simp [d.2 l v]) (q l)⟩⟩
  have o := pt _ fun l => (e l).symm ▸ h0 l
  obtain ⟨I₂, τ₂, c₂⟩ := (weighted_polynomial_degree T m V p G _).1 o
  refine ⟨γ, g1, fun y' mv q => ⟨r * s, ?_⟩⟩
  rw [mul_smul]
  refine ⟨o, pt _ fun l => ?_, fun f d => ?_⟩
  · have := q _ (m.top_bound_le_subgroup_bound lv.2.1 (m.coordinate_mem_of_irreducible_chart V l))
    rwa [← mv _ (mem_span_of_mem_bounded lv.2.1 (m.mem_subgroup_space_of_mem_top l)), variable_degree_and_coeff_le.2.1, eventually_exists_fixed_witness (m.mem_subgroup_space_of_mem_top l) g1.1] at this
  obtain ⟨f, rfl⟩ := Ψ.surjective f
  rw [recursive_weight_coeff_sum f, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
  have d : co f j ∈ m.B V A := PadicComplexRealization.coeff_recursive_weight_mem ((valuation_one_of_integrality_criterion f).1 d) j
  have analytic_comparison_of_trace : T.ideal_tuple_condition j (co f j) := recursive_coeff_mem_1 f j
  generalize co f j = f at d analytic_comparison_of_trace ⊢
  have d' := (valuation_one_of_integrality_criterion f).2 d
  have h_loc_23619 := variable_degree_and_coeff_le.1.2.1 j f analytic_comparison_of_trace
  have valuation_subring_coordinate_criterion := fun l => mem_span_of_mem_bounded (le.trans (inf_le_inf lv.2.1 (Subgroup.comap_mono lv.2.1))) (fixed_of_conjugate_fixed (H := m.Γ) b (m.mem_subgroup_space_of_mem_top l))
  have D := (modular_divisibility_of_parabolic_product j f d analytic_comparison_of_trace).2 i
  rw [pow_one] at D
  have D := (g2 _ ((ThetaLevelHypotheses N).sub_mem ((ThetaLevelHypotheses N).mul_mem ((ThetaLevelHypotheses N).pow_mem (mem_span_of_mem_bounded l.le (m.mem_subgroup_space_of_mem_top i)) _) (mem_span_of_mem_bounded le (fixed_of_conjugate_fixed b (m.sum_smul_div_pow_mem.1 d').1)))
    ((ThetaLevelHypotheses N).mul_mem ((ThetaLevelHypotheses N).pow_mem (valuation_subring_coordinate_criterion i) j) ((ThetaLevelHypotheses N).pow_mem (mem_span_of_mem_bounded (le.trans inf_le_left) (m.sum_smul_div_pow_mem.1 d).1) p)))).1
    ((W.2 _ (compatible_lift_of_weighted_bounds D)).2.2 D)
  have U := (g2 _ (valuation_subring_coordinate_criterion i)).2 (F.valuation_map_eq_one_1 (W.1.exists_adjoin_coeffs_of_valuation_cover (a := projective_filtration_family m V i) fun v => (PadicComplexRealization.eval_specialization_eq_eval_1 c.1.1 v).ne z))
  rw [φ] at U
  have exists_uniform_valuation_bound_of_is_algebraic := fun {F : ZeroFreePolydisc T ℂ} (h : CompatibleRingLift V F) n => compatible_lift_iff_mem_range.2 (pow_mem (compatible_lift_iff_mem_range.1 h) n)
  have := (k (T.ρ γ⁻¹ (m.z i ^ (p * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p)) (Φ (m.z i) ^ j) (u ^ j) (by
    convert compatible_ring_lift_subst (compatible_ring_lift_mul (exists_uniform_valuation_bound_of_is_algebraic (zp i) j) ((scale_bounds_2 G b c₁.2.2.1 (t := r) (μ := u) rfl c₂ h_loc_23619 (exists_unique_adic_variable_lift _ _ _ c₂ _ d')).1 fun l => by
      simpa [φ, mul_comm, -map_inv] using h1 l)) (compatible_ring_lift_mul (exists_uniform_valuation_bound_of_is_algebraic (h1 i) j) (exists_uniform_valuation_bound_of_is_algebraic (exists_unique_adic_variable_lift _ _ _ c₁ f d) p)) using 1
    simp only [map_sub, map_mul, map_pow, projective_filtration_family, φ, m.mem_subgroup_space_of_mem_top i _ (inv_mem g1.1), show ∀ a, τ'.comp (T.ρ γ⁻¹) a = τ' (T.ρ γ⁻¹ a) from fun _ => rfl]; ring)
    (by simpa [mul_pow] using exists_uniform_valuation_bound_of_is_algebraic (h1 i) j) (nsmul_eq_zero_iff_mem_lattice (by rw [map_pow, ← mul_pow, map_pow, map_pow, map_mul, t, h2, one_pow]))).1
    (by rw [map_div₀, map_pow, map_pow, U, one_pow, div_one]; exact D) 0
  obtain ⟨ν, hν⟩ := sub_dvd_pow_sub_pow (⟨_, mem_of_valuation_eq_one h2⟩ : V) (⟨_, c.1.1 i⟩ ^ p) j
  have z : V.valuation (T.ev y (m.z i) ^ (p * j)) = 1 := by simp [z]
  rw [mv f (m.sum_smul_div_pow_mem.1 d).1, ← valuation_mul_of_left_eq_one z]
  convert V.valuation.map_sub_lt (V.valuation.map_add_lt this (small (small (h0 i) ν.2) (pow_mem (PadicComplexRealization.eval_mem_of_generators_mem c₁.1.1 d) p)))
    (homogeneous_system_change_of_basis (mem_of_valuation_eq_one z) (q f d)) using 2
  replace hν := congrArg Subtype.val hν
  simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_pow, t, φ, m.mem_subgroup_space_of_mem_top i _ (inv_mem g1.1), eval_action, inv_inv, b _ (Ψ f),
    show T.ev (r • _) _ = _ from h_loc_23619 r _, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow, r, Units.val_mk0] at hν ⊢
  linear_combination T.ev (γ • y) f ^ p * hν

end finite_scale_index.analytic_index_list_1

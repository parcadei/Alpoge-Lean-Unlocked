import P.IsAlgebraicOfMemAdjoin_M66812

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.C.PolynomialAbsoluteValue_3
open Matrix MvPolynomial finite_scale_index finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P PolynomialMethods.K PolynomialMethods.AckermannBounds_1
open valuation_polynomial_data_1 (CompatibleLevelOperators Alg_100)
open M (smul_mixed_monomial_inl integer_exponent_data parametrization_local_valuation_hypothesis)
variable {F : ℕ → ℕ} {T : CompatibleLevelOperators} {ξ x : T.X}
theorem val_of_cross_mul {f c c'} (v : Val ⊥ ξ f c') {g h : T.R} (e : T.φ f * T.ι g = T.ι h) (n : T.ev x g ≠ 0) (k : c * T.ev x g = T.ev x h) :
    Val ⊥ x f c := by
  obtain ⟨j, A, -, B, -, a, b, constantZero_1, e1, -⟩ := v
  have fx : ∀ f, f ∈ T.exists_base_coordinates_of_galois_stable_line ⊥ := fun f γ q => by rw [Subgroup.mem_bot.1 q, map_one]; rfl
  have e2 : ∀ d, T.φ f * T.ι ((T.recursive_weight_bound g).coeff d) = T.ι ((T.recursive_weight_bound h).coeff d) := fun d => by
    have := congrArg (fun r => T.ι ((T.recursive_weight_bound r).coeff (d + j))) (show g * A = h * B from local_inclusion_injective (by rw [map_mul, map_mul, ← e, ← e1]; ring))
    simp only [map_mul, CompatibleLevelOperators.weight_eq_monomial a, CompatibleLevelOperators.weight_eq_monomial b, Polynomial.coeff_mul_monomial, ← e1] at this
    exact mul_right_cancel₀ ((map_ne_zero_iff _ local_inclusion_injective).2 fun z => constantZero_1 (by rw [z, map_zero])) (Eq.trans (by ring) this)
  obtain ⟨d, -, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((Polynomial.eval₂_eq_sum_range _ _).symm.trans
    ((CompatibleLevelOperators.eval_weight_polynomial g x 1).trans (by rw [one_smul]))).trans_ne n)
  refine ⟨d, _, fx _, _, fx _, CompatibleLevelOperators.recursive_coeff_mem_1 h d, CompatibleLevelOperators.recursive_coeff_mem_1 g d, left_ne_zero_of_mul q, e2 d, mul_right_cancel₀ n ?_⟩
  rw [mul_right_comm, k, ← map_mul, ← map_mul]
  exact congrArg _ (local_inclusion_injective (by rw [map_mul, map_mul, ← e, ← e2]; ring))
variable (g : GradedFractionGenerators F) (r1 : parametrization_local_valuation_hypothesis F)
include g r1

theorem polynomial_bound_of_analytic_bound (va : prime_field_principle) (bounded_complexity_of_uniform_implication : M.coordinate_ratio_analyticity_and_matrix_ode F) : bounded_degree_rational_representation (mem_succ_of_bounded_iteration F) := by
  intro T m R m0 ξ ε gp n a i f definable_formula_forall_of_reindex h
  obtain rfl := a.hn
  obtain ⟨e, he, hε⟩ := exists_common_evaluation_extension gp
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g m0.1) T.k 0 := ⟨m0.2.2.2.2.1⟩
  have t : ∀ b, ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g m0.1).arithmetic_function_family_of_intertwining 10) (smul_mixed_monomial_inl m ξ) (e (T.φ (a.t b))) := fun b => by
    rw [(a.ht b).1, map_div₀, he, he]; exact integral_polynomial_of_degree_bound (s := product_coordinate_model_of_automorphic_norm g m0.1) r1 (projector_data_apply _) (projector_data_apply _)
  have v0 : T.compact_chart_density_gluing a.t ≠ 0 := right_ne_zero_of_mul ((m.jac a.I a.t fun b => (a.ht b).1).symm.trans_ne
    ((map_ne_zero_iff _ local_inclusion_injective).2 fun z => definable_formula_forall_of_reindex (by rw [z, mul_zero, map_zero])))
  have v1 : T.compact_chart_density_gluing (Function.update a.t i f) = T.compact_chart_density_gluing a.t * T.φ (a.d i f) ^ T.k := by
    have : (of fun p b => T.d p (Function.update a.t i f b)) = (of fun p b => T.d p (a.t b)) * updateCol 1 i fun j => a.d j f :=
      Matrix.ext fun p b => ((((va T).2.2 m _).2 a).1 _ _).trans (Finset.sum_congr rfl fun j _ => congrArg _ (Eq.trans (by
        rw [Function.update_apply]; split_ifs; exacts [rfl, (a.ht b).2 j]) updateCol_apply.symm))
    simp only [CompatibleLevelOperators.compact_chart_density_gluing, this, det_mul, ← cramer_apply, cramer_one, Module.End.one_apply, mul_pow, map_mul, map_pow, mul_assoc]
  have := bounded_complexity_of_uniform_implication T m _ (integer_exponent_data_mono m0 ((product_coordinate_model_of_automorphic_norm g m0.1).up (i := 0) (j := 10))) ξ e a.t (Function.update a.t i f) gp.1 he (arithmetic_projector_data_pi fun b => arithmetic_projector_prod (t b) (by
    rw [Function.update_apply]; split_ifs; exacts [hε f ▸ arithmetic_projector_data_mono h ((product_coordinate_model_of_automorphic_norm g m0.1).up (i := 0)), t b]))
  rw [v1, mul_div_cancel_left₀ _ v0, map_pow, hε] at this
  exact arithmetic_projector_data_mono (projector_data_of_pow (s := product_coordinate_model_of_automorphic_norm g m0.1) (k := 11) r1 T.kpos (arithmetic_projector_data_mono this ((product_coordinate_model_of_automorphic_norm g m0.1).resolution_step_of_smooth 10).ge)) ((product_coordinate_model_of_automorphic_norm g m0.1).up (j := 99))

theorem finite_type_of_scheme (en : M.local_field_valuation_condition_2 F) (invariant_eq_prod_one_sub_sq : M.graded_vanishing_filtration_bound_1 F) : bounded_automorphy_valuation_locus (mem_succ_of_bounded_iteration F) := by
  intro T m R m0 ξ ε gp ι _ f c h
  classical
  obtain ⟨e, he, hε⟩ := exists_common_evaluation_extension gp
  replace h : ∀ i, ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (ε (f i)) := fun i _ => h (i, ())
  choose P p1 p2 u projection_eq_of_bracket_eq_zero using fun i => lead (m := m) he (ω := T.φ (f i)) (hε (f i) ▸ h i)
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g m0.1) (Fintype.card ι) 0 := ⟨c⟩
  have e1 : ∀ i, ε (f i) * T.ev ξ (aeval m.z (P i)) = T.ev ξ (u i) := fun i => by rw [← hε, ← he, ← he, ← map_mul, projection_eq_of_bracket_eq_zero]
  have t : ∀ i, ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g m0.1).arithmetic_function_family_of_intertwining 9) (smul_mixed_monomial_inl m ξ) (T.ev ξ (aeval m.z (P i))) := fun i => arithmetic_projector_data_mono (projector_data_of_eval_ratio m0.1 m0.2.1
    (P := map (algebraMap Alg_100 ℂ) (P i)) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p1 i).1, fun α => by
      rw [coeff_map]; exact K.P.dependent_map _ ((p1 i).2 α)⟩ (zero_free_polydisc_const (exists_int_eq_coordinate (Int.ofNat_le.2 (K.P.exists_rescaled_parameter_bounds m0.1 (k := 1))) (K.P.exists_rescaled_parameter_bounds m0.1))) (by simp)
        (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)) (generated_subring_le g (n := 9) (by omega) R)
  have G := invariant_eq_prod_one_sub_sq T m _ (integer_exponent_data_mono m0 ((product_coordinate_model_of_automorphic_norm g m0.1).up (i := 0) (j := 11))) (ι ⊕ ι) (Sum.elim (fun i => aeval m.z (P i)) u) (o097893 _ _ _) fun i =>
    lowering_condition_mono ((en T m _ (integer_exponent_data_mono m0 ((product_coordinate_model_of_automorphic_norm g m0.1).up (i := 0) (j := 10))) _).1 ξ gp.1 (by
      cases i with
      | inl i => exact arithmetic_projector_data_mono (t i) (product_coordinate_model_of_automorphic_norm g m0.1).up
      | inr i => rw [Sum.elim_inr, ← e1]; exact arithmetic_projector_mul (s := product_coordinate_model_of_automorphic_norm g m0.1) r1 (arithmetic_projector_data_mono (h i) ((product_coordinate_model_of_automorphic_norm g m0.1).up (i := 0))) (t i))) ((product_coordinate_model_of_automorphic_norm g m0.1).resolution_step_of_smooth 10).ge
  obtain ⟨S, G, hS⟩ : ∃ S : (m.κ → ℂ) × (ι ⊕ ι → ℂ) → Prop, bounded_automorphy_condition (F ((product_coordinate_model_of_automorphic_norm g m0.1).arithmetic_function_family_of_intertwining 11)) S ∧ ∀ w, S w ↔ ∃ x, (smul_mixed_monomial_inl m x, fun i =>
    T.ev x (Sum.elim (fun i => aeval m.z (P i)) u i)) = w := ⟨_, G, fun _ => Iff.rfl⟩
  refine ⟨fun v => ∃ w : (m.κ → ℂ) × (ι ⊕ ι → ℂ), S w ∧ ∀ i, w.2 (.inl i) ≠ 0 ∧ v i * w.2 (.inl i) = w.2 (.inr i), ?_,
    ⟨_, (hS _).2 ⟨ξ, rfl⟩, fun i => ⟨(map_ne_zero_iff _ gp.1).2 (p2 i), e1 i⟩⟩, fun v ⟨w, q, k⟩ => ?_⟩
  · have := box_parametrization_principle.number_field_valuation_condition_holds_6.product_coordinate_model_of_automorphic_norm g m0.1
    have := (HasBoundedRelationComplexity.reindex_bounded_family (s := product_coordinate_model_of_automorphic_norm g m0.1) (K.P.expression_bound_condition_mono G ((product_coordinate_model_of_automorphic_norm g m0.1).resolution_step_of_smooth 11).ge)).comp
    exact quotient_mem_of_not_exceptional (product_coordinate_model_of_automorphic_norm g m0.1) 99
  · obtain ⟨x, rfl⟩ := (hS _).1 q
    exact ⟨x, fun i => val_of_cross_mul (gp.2 _) (projection_eq_of_bracket_eq_zero i) (k i).1 (k i).2⟩

theorem exists_integral_lift_of_integer (va : prime_field_principle) (en : M.local_field_valuation_condition_2 F) (pow_100 : bounded_degree_rational_representation F) : witt_weighted_submodule_membership_condition (mem_succ_of_bounded_iteration F) := by
  intro T m R m0 ξ ε gp D o K μ ψ n a a' c c' γ π transcendence_basis_specialization_step h hp integral_and_residue_independent definable_formula_forall_of_reindex _
  obtain ⟨e, he, hε⟩ := exists_common_evaluation_extension gp
  obtain ⟨π₀, p, -⟩ := (va T).2.1 γ
  have valuation_bound_polynomial_eval : ∀ f, ψ (π₀ f) = π (ψ f) := fun f => let ⟨_, q, k⟩ := transcendence_basis_specialization_step.pull γ π₀ p; (k f).trans (compatible_lift_unique q hp _)
  choose r hr using fun i => surjective_of_integral_lie_realization va p (a.t i)
  obtain ⟨s, sF, projective_family_weight_2, a2, h_loc_2295⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.arithmetic_function_family_of_intertwining k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ s.arithmetic_function_family_of_intertwining 99 = mem_succ_of_bounded_iteration F R :=
    ⟨product_coordinate_model_of_automorphic_norm g m0.1, rfl, fun _ => (product_coordinate_model_of_automorphic_norm g m0.1).up (i := 0), generated_subring_le g (n := 1) (by omega), rfl⟩
  subst sF
  have : ScaleDominates s (Fintype.card m.κ) 0 := ⟨m0.2.1.trans (projective_family_weight_2 0)⟩
  have : ScaleDominates s n 0 := ⟨a.hn.trans_le (m0.2.2.2.1.trans (projective_family_weight_2 0))⟩
  have blo_104 : ∀ b i, ψ (a.d i (π₀ (a'.t b))) = c.δ i ((pull c' (is_unit_det_action γ) hp).t b) := fun b i => by rw [((h i).2.2 _).1, valuation_bound_polynomial_eval, (h b).2.1]; rfl
  have hY : ∀ i j, ψ (π₀ (a'.d j (r i))) = (pull c' (is_unit_det_action γ) hp).δ j (c.t i) := fun i j => by
    rw [valuation_bound_polynomial_eval, ((h j).2.2 _).2, ← transport_derivation_apply_2, ← valuation_bound_polynomial_eval, hr, (h i).1]; rfl
  have d : ∀ k i f, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) (smul_mixed_monomial_inl m ξ) (ε f) → ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) (smul_mixed_monomial_inl m ξ) (ε (a.d i f)) := fun k i f q =>
    s.resolution_step_of_smooth k ▸ pow_100 T m _ (integer_exponent_data_mono m0 (projective_family_weight_2 k)) ξ ε gp n a i f definable_formula_forall_of_reindex q
  have symplectic_pairing_from_rows : ∀ b i, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 12) (smul_mixed_monomial_inl m ξ) (ε (a.d i (π₀ (a'.t b)))) := fun b i => d 11 i _ (by
    have z := fun j => arithmetic_projector_data_mono (((en T m _ (integer_exponent_data_mono m0 (projective_family_weight_2 9)) _).2 (lowering_condition_mono (integral_and_residue_independent j) (projective_family_weight_2 9))).1 ξ) (s.resolution_step_of_smooth 9).ge
    rw [← hε, p, (a'.ht b).1, map_div₀, ext_apply_inclusion, ext_apply_inclusion, map_div₀, he, he]
    exact integral_polynomial_of_degree_bound r1 (z _) (z _))
  have rin_100 : ∀ i j, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 14) (smul_mixed_monomial_inl m ξ) (ε (π₀ (a'.d j (r i)))) := fun i j => inverse_entry_projector_estimate r1 a2 (J := of fun b i => ε (a.d i (π₀ (a'.t b))))
    (Y := of fun i j => ε (π₀ (a'.d j (r i)))) symplectic_pairing_from_rows (Matrix.ext fun b j => by
      have : ∑ i, a.d i (π₀ (a'.t b)) * π₀ (a'.d j (r i)) = if b = j then 1 else 0 := ψ.injective (by
        simp only [map_sum, map_mul, blo_104, hY, mul_comm (c.δ _ _), ← coordinate_change_expansion c, valuation_matrix_subring.WeightedAutomorphyFactor.dt, apply_ite ψ, map_one, map_zero, eq_comm])
      simpa only [map_sum, map_mul, apply_ite ε, map_one, map_zero, mul_apply, of_apply, one_apply] using congrArg ε this) i j
  have weierstrass_invariants_and_torsion_mem : ∀ (a : ConvexCoordinateChart m n) x, a.GeneratedFunctionAlgebra x → ∀ b, ψ (a.t b) ∈ μ.O (o.pr x) ∧ ∀ f, ψ f ∈ μ.O (o.pr x) → ψ (a.d b f) ∈ μ.O (o.pr x) := fun a x q b =>
    let ⟨_, k, v⟩ := transcendence_basis_specialization_step.co n a; ⟨(k b).1 ▸ ((v x q).2 b).1, fun f u => (k b).2 f ▸ ((v x q).2 b).2 _ u⟩
  have pm : ∀ x, a.GeneratedFunctionAlgebra x → ∀ f, ψ (π₀ f) ∈ μ.O (o.pr x) ↔ ψ f ∈ μ.O (o.pr (γ • x)) := fun x q f => by
    rw [valuation_bound_polynomial_eval, o.eqv]; exact ((hp _).2 _ ((transcendence_basis_specialization_step.co n a).choose_spec.2 x q).1).1
  have h_loc_11384 : ∀ x, a.GeneratedFunctionAlgebra x → a'.GeneratedFunctionAlgebra (γ • x) → ∀ i j, ψ (π₀ (a'.d j (r i))) ∈ μ.O (o.pr x) := fun x q q' i j =>
    (pm x q _).2 ((weierstrass_invariants_and_torsion_mem a' _ q' j).2 _ ((pm x q _).1 ((hr i).symm ▸ (weierstrass_invariants_and_torsion_mem a x q i).1)))
  choose κ shifted_commutator_sandwich_eq_zero mul_106 using fun u : BoundedLatticePairs n => derivation_compatibility_transform c _ ψ (a.d · ·) (fun i f => ((h i).2.2 f).1) (J := of _) (Y := of _) blo_104 hY
    (fun k f => ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (2 * k + 14)) (smul_mixed_monomial_inl m ξ) (ε f) ∧ ∀ x, a.GeneratedFunctionAlgebra x → a'.GeneratedFunctionAlgebra (γ • x) → ψ f ∈ μ.O (o.pr x))
    (fun k => by rw [map_zero, map_zero]; exact ⟨arithmetic_projector_zero (PolynomialMethods.K.P.exists_rescaled_parameter_bounds (s.definable_vector_combination _)), fun _ _ _ => zero_mem _⟩)
    (fun b i => ⟨arithmetic_projector_data_mono (symplectic_pairing_from_rows b i) s.up, fun x q q' => (weierstrass_invariants_and_torsion_mem a x q i).2 _ ((pm x q _).2 (weierstrass_invariants_and_torsion_mem a' _ q' b).1)⟩) (fun k f ⟨v, w⟩ => ⟨⟨arithmetic_projector_data_mono v s.up, w⟩, fun j => by
      simp only [map_sum, map_mul]
      exact ⟨⟨projector_data_of_coordinate_families r1 (fun i => arithmetic_projector_data_mono (rin_100 i j) s.up) fun i => d _ i f v, fun x q q' => sum_mem fun i _ => mul_mem (h_loc_11384 x q q' i j)
        ((weierstrass_invariants_and_torsion_mem a x q i).2 f (w x q q'))⟩, fun i => ⟨arithmetic_projector_mul r1 (arithmetic_projector_data_mono (rin_100 i j) s.up) (arithmetic_projector_data_mono v s.up), fun x q q' =>
          mul_mem (h_loc_11384 x q q' i j) (w x q q')⟩⟩⟩) 3 u.1 u.2
  exact ⟨κ, arithmetic_projector_data_pi fun u => arithmetic_projector_data_pi fun v => arithmetic_projector_data_mono (shifted_commutator_sandwich_eq_zero u v).1 (s.up.trans_eq h_loc_2295), fun x q q' u v => ⟨_, (transcendence_basis_specialization_step.val x _ _).2 ⟨(shifted_commutator_sandwich_eq_zero u v).2 x q q', rfl⟩⟩,
    fun u => (mapped_row_mul_matrix c' _ hp _ _).symm.trans (mul_106 u)⟩

end PolynomialMethods.C.PolynomialAbsoluteValue_3

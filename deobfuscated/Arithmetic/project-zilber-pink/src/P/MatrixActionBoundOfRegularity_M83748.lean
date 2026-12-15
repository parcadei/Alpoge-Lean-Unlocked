import P.ExistsSubstHomPreservingConstant_M16914
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.RootCorootAxioms
open Matrix NumberField valuative_approximation
open L (SurjectiveParabolicLieEndomorphism)
open polynomial_differentiation_condition_1 (com_124)
theorem matrix_action_bound_of_regularity [PolynomialMethods.T.Sc] (number_field_subextension_condition_holds : finite_scale_index.finitary_prime_condition.T.encard_unit_conjugates_le_divisor_bound) (quadratic_form_eq_neg_trace : differential_regularity) : finite_scale_index.finitary_prime_condition.T.matrix_action_bound := by
  intro c c₁
  obtain ⟨K, number_field_subextension_condition_holds⟩ := number_field_subextension_condition_holds (c * c₁)
  refine ⟨0, fun C C' _ => ⟨(c₁ + 3 * K) * c₁, fun D D' i q s τ q₁ κ N h => ?_⟩⟩
  have := fderiv_block_component s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := lie_bracket_retract_conditions κ.b s.mul_ad_eq_zero_of_weights.1.fa.2.2.1
  have z := specialize_integer_variables s quadratic_form_eq_neg_trace
  have g : ∀ d ∈ Q κ.D₁, SurjectiveParabolicLieEndomorphism κ.D₁.L (com_124 d.1) ∧ κ.b.J * κ.b.J' * com_124 d.1 = com_124 d.1 * (κ.b.J * κ.b.J') := fun d m =>
    (Adj_101.mem_weight_space_iff.1 (Adj_101.map_mem_generated_group (Rat.castHom ℂ) m.1)).imp id fun h => h _ p.d
  have u : ∀ d d' : growth_subalgebra κ.D₁.n, com_124 (d * d').1 = com_124 d.1 * com_124 d'.1 := fun d d' => valuation_matrix_mul (Rat.castHom ℂ) d.1 d'.1
  have o : ∀ d : growth_subalgebra κ.D₁.n, com_124 d.1 * com_124 d⁻¹.1 = 1 := fun d => by rw [← u, mul_inv_cancel]; exact matrix_map_one (Rat.castHom ℂ)
  refine (lie_102 (fun A (φ : Fin s.R'.m → Fin s.R'.m) => ∀ k, ∃ c : ℂ, A *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z (φ k))
    (fun A k => A *ᵥ s.R'.z k) (number_field_subextension_condition_holds _ (N * N) ((IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul s.definable_coordinate_bounds.2.2 κ.num.2.2.1)) (mul_pos h h)) ?_ ?_ ?_).trans (Nat.cast_le.2 ?_)
  · rintro _ ⟨d, m, -, a, rfl⟩
    have : ∀ k, ∃ j, ∃ c : ℂ, (com_124 d⁻¹.1 * κ.b.J * i.e) *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z j := fun k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      obtain w | w := z.2 k <;> rw [w]
      exacts [exists_bounded_span_witness s.R' p (g _ (inv_mem m)).1 (mul_eq_one_comm.1 (o d)) (g _ (inv_mem m)).2 a k w, ⟨k, 0, by simp⟩]
    exact Classical.skolem.1 this
  · rintro _ ⟨d, m, ⟨-, -, _, B, -, hB⟩, -, rfl⟩ _ ⟨d', m', ⟨-, -, A, _, hA, -⟩, -, rfl⟩ φ a a' k
    obtain ⟨x, a⟩ := a k
    obtain ⟨x', a'⟩ := a' k
    simp only [← mulVec_mulVec] at a a' ⊢
    by_cases wei_121 : κ.b.J *ᵥ i.e *ᵥ s.R'.z k = 0
    · exact ⟨1, ⟨one_mem _, (isIntegral_natCast _).mul isIntegral_one, fun σ => by rw [map_one, norm_one]⟩, by
        rw [wei_121, mulVec_zero, mulVec_zero, smul_zero]⟩
    have w := (z.2 k).resolve_right fun w => wei_121 (by rw [w, mulVec_zero])
    rw [w] at a a' wei_121 ⊢
    have n0 : ∀ (d : growth_subalgebra κ.D₁.n) (x : ℂ), com_124 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = x • κ.b.J *ᵥ s.R'.z (φ k) → x ≠ 0 := fun d x a x0 =>
      wei_121 (by rw [← one_mulVec (κ.b.J *ᵥ _), ← o d, ← mulVec_mulVec, a, x0, zero_smul, mulVec_zero])
    have e : com_124 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = (x / x') • com_124 d'⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k := by
      rw [a, a', smul_smul, div_mul_cancel₀ _ (n0 _ _ a')]
    have r := s.definable_coordinate_bounds.2.1.pr k
    obtain ⟨l, hl⟩ := exists_smul_eq_projection s.R' (s.R'.polynomial_family_relation_of_det_bound k) (exists_alg_equiv_of_fixed_values ∘ s.R'.z k)
    rw [← show (s.R'.π k).map exists_alg_equiv_of_fixed_values = _ from r.2.2.2.2.1, ← comp_mul_vec_eq_map_mul_vec, (s.R'.proj_comp_smul_add k).2.1] at hl
    refine ⟨_, isolate_weight_component (optional_place_transition s) (H := A * B) ((Adj_101.local_number_field_estimate (Int.castRingHom ℚ) A B).trans (show multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le B = _ by
      rw [hA, hB, smul_mul_smul_comm, Units.val_mul, coe_units_inv, Nat.cast_mul])) (g _ (mul_mem m' (inv_mem m))).1 wei_121
      (exi_104 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 a b)) fun j =>
        (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F) (r.2.2.2.1 j)) (μ := l * -2)
      (mul_ne_zero (fun analytic_at_of_local_condition => (s.R'.proj_comp_smul_add k).1 (Adj_101.sub_mem_of_equal_images exists_alg_equiv_of_fixed_values (by rw [← hl, analytic_at_of_local_condition, zero_smul, Adj_101.torsion_valuation_of_unit_order]))) (by norm_num))
      (div_ne_zero (n0 _ _ a) (n0 _ _ a')) ?_ ?_, e⟩
    · rw [comp_mul_vec_eq_map_mul_vec, map_eq_self_of_character_agreement exists_alg_equiv_of_fixed_values κ.b.rat.1 fun z m => (s.fl.1.2 z m exists_alg_equiv_of_fixed_values).2, ← hl, ← aeval_homogeneous_map_mul p, ← aeval_homogeneous_map_mul p, mulVec_smul, mulVec_smul, adjoint_conjugate_bracket_coordinates,
        smul_smul, mulVec_smul]
    · rw [u, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, o, one_mulVec]
  · rintro _ ⟨d, m, -, -, rfl⟩ _ ⟨d', m', -, -, rfl⟩ e
    have : ∀ d ∈ Q κ.D₁, ∀ a b, (com_124 d⁻¹.1 * κ.b.J) *ᵥ ad D.L ℂ a *ᵥ b =
        ad κ.D₁.L ℂ ((com_124 d⁻¹.1 * κ.b.J) *ᵥ a) *ᵥ (com_124 d⁻¹.1 * κ.b.J) *ᵥ b := fun d m a b => by
      simp only [← mulVec_mulVec, aeval_homogeneous_map_mul p, (g _ (inv_mem m)).1.exists_integral_commutator_expansion]
    exact mul_eq_of_agree_on_generators s.R' s.mul_ad_eq_zero_of_weights.2.2.1.1 z (this d m) (this d' m') (congrFun e)
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact exists_exponential_counting_parameters ((card s.R').trans (κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.1.ge.trans ((rank_le_height _).trans (Nat.le_of_add_right_le κ.num.2.1)))) h
end finite_scale_index.finitary_prime_condition.RootCorootAxioms

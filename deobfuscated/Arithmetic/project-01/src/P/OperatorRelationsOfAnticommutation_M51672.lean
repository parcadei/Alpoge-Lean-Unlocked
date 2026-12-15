import P.TransferInvariantValuationPredicate_M77504

noncomputable section

open Complex
open scoped ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector.bounded_integral_relation_of_rational

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)

theorem complex_linear_part_formula (w : E n) : G.exists_uniform_adjoint_residual_bound w = (1 / 2 : ℂ) • (G.i w + (-I) • G.i (I • w)) := by
  rw [ExteriorOperatorData.exists_uniform_adjoint_residual_bound, neg_smul, ← sub_eq_add_neg]

theorem coordinate_derivation_eq_component (j : Fin n) (w : E n) : derivation_eq_on_transcendence_basis j w = w j := rfl
theorem matrix_action_eq_conjugation (ξ : E n →L[ℝ] ℂ) (w : E n) : exists_alg_equiv_of_fixed_values ξ w = starRingEnd ℂ (ξ w) := rfl
theorem subspace_image_inverse (ξ : E n →L[ℝ] ℂ) : exists_alg_equiv_of_fixed_values (exists_alg_equiv_of_fixed_values ξ) = ξ := by
  apply ContinuousLinearMap.ext
  intro w
  rw [matrix_action_eq_conjugation, matrix_action_eq_conjugation, Complex.conj_conj]

theorem single_one_apply (j k : Fin n) : (Pi.single k 1 : E n) j = det_linear_evaluations_eq_det_mul_det j k := by
  rw [Pi.single_apply, det_linear_evaluations_eq_det_mul_det]

theorem id_comp_coordinate_derivative (j k : Fin n) : starRingEnd ℂ (det_linear_evaluations_eq_det_mul_det j k) = det_linear_evaluations_eq_det_mul_det j k := by
  unfold det_linear_evaluations_eq_det_mul_det
  split_ifs <;> simp

theorem operator_relations_of_anticommutation [FiniteDimensional ℂ V] (hD : adjoint_commutator_identity) : PairedAnticommutationRelations G.a G.b G.a' G.b' := by
  have h := (hD n V G).1
  have hI : I * I = -1 := I_mul_I
  refine ⟨fun j k => G.eval_product_coeff_relation _ _, fun j k => G.eval_product_coeff_relation _ _, fun j k => G.eval_product_coeff_relation _ _, fun j k => ?_, fun j k => ?_, fun j k => ?_,
    fun j k => ?_, fun j k => ?_, fun j k => ?_, fun j k => ?_⟩
  · rw [ExteriorOperatorData.a', ExteriorOperatorData.a', complex_linear_part_formula, complex_linear_part_formula]
    exact anticommutator_smul_add (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [ExteriorOperatorData.a', ExteriorOperatorData.b', complex_linear_part_formula, ExteriorOperatorData.translation_operator]
    exact anticommutator_smul_add (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [ExteriorOperatorData.b', ExteriorOperatorData.b', ExteriorOperatorData.translation_operator, ExteriorOperatorData.translation_operator]
    exact anticommutator_smul_add (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · refine (h (derivation_eq_on_transcendence_basis j) (Pi.single k 1)).1.trans ?_
    congr 1
    rw [coordinate_derivation_eq_component, coordinate_derivation_eq_component, Pi.smul_apply, single_one_apply, smul_eq_mul]
    linear_combination (-(1 / 2 : ℂ) * det_linear_evaluations_eq_det_mul_det j k) * hI
  · refine (h (derivation_eq_on_transcendence_basis j) (Pi.single k 1)).2.1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [coordinate_derivation_eq_component, coordinate_derivation_eq_component, Pi.smul_apply, single_one_apply, smul_eq_mul]
    linear_combination ((1 / 2 : ℂ) * det_linear_evaluations_eq_det_mul_det j k) * hI
  · refine (h (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j)) (Pi.single k 1)).1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [matrix_action_eq_conjugation, matrix_action_eq_conjugation, coordinate_derivation_eq_component, coordinate_derivation_eq_component, Pi.smul_apply, single_one_apply, smul_eq_mul, map_mul, id_comp_coordinate_derivative, conj_I]
    linear_combination ((1 / 2 : ℂ) * det_linear_evaluations_eq_det_mul_det j k) * hI
  · refine (h (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j)) (Pi.single k 1)).2.1.trans ?_
    congr 1
    rw [matrix_action_eq_conjugation, matrix_action_eq_conjugation, coordinate_derivation_eq_component, coordinate_derivation_eq_component, Pi.smul_apply, single_one_apply, smul_eq_mul, map_mul, id_comp_coordinate_derivative, conj_I]
    linear_combination (-(1 / 2 : ℂ) * det_linear_evaluations_eq_det_mul_det j k) * hI

theorem lefschetz_at_one : G.L 1 = I • ∑ j, G.a j * G.b j := by
  simp [ExteriorOperatorData.L, Matrix.one_apply]

theorem dual_lefschetz_at_one : G.Λ 1 = (-I) • ∑ j, G.b' j * G.a' j := by
  simp [ExteriorOperatorData.Λ, Matrix.one_apply]

theorem transform_one_eq_sum (h : PairedAnticommutationRelations G.a G.b G.a' G.b') : G.T 1 = ∑ k, hom_200 G.a G.b G.a' G.b' k := by
  rw [ExteriorOperatorData.T, lefschetz_at_one, dual_lefschetz_at_one, smul_sub, smul_smul, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, neg_smul, one_smul,
    ExteriorOperatorData.N, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := h.mixed_anticommutator k k
  rw [det_linear_evaluations_eq_det_mul_det, if_pos rfl, one_smul] at e
  unfold hom_200
  linear_combination (norm := noncomm_ring) - e

theorem operator_relation_symm {X Y : V →L[ℂ] V} (h : G.operator_pair_condition X Y) : G.operator_pair_condition Y X := fun u v => by
  rw [← G.conj_apply_2, ← h, G.conj_apply_2]

theorem sigma_intertwines_generators [FiniteDimensional ℂ V] (hP : height_data_analytic_differential_condition) (hD : adjoint_commutator_identity) (j : Fin n) : G.σ 1 * G.a j = G.b' j * G.σ 1 ∧
    G.σ 1 * G.b' j = G.a j * G.σ 1 ∧ G.σ 1 * G.a' j = G.b j * G.σ 1 ∧ G.σ 1 * G.b j = G.a' j * G.σ 1 :=
  (operator_relations_of_anticommutation G hD).root_weight_of_positive_form hP j _ (by rw [ExteriorOperatorData.σ, transform_one_eq_sum G (operator_relations_of_anticommutation G hD)])

theorem twisted_pairing_adjoint_relations [FiniteDimensional ℂ V] (hP : height_data_analytic_differential_condition) (hD : adjoint_commutator_identity) (j : Fin n) (u v : V) :
    G.q (G.a j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a' j v)) ∧ G.q (G.a' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a j v)) ∧
    G.q (G.b j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b' j v)) ∧ G.q (G.b' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b j v)) := by
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := sigma_intertwines_generators G hP hD j
  have bracket_quadratic_form_le : G.operator_pair_condition (G.a j) (G.b j) := fun u v => G.matrix_intertwines_complexification _ u v
  have definable_formula_exists_arrays : G.operator_pair_condition (G.a' j) (G.b' j) := ((hD n V G).1 0 (Pi.single j 1)).2.2.1
  refine ⟨(bracket_quadratic_form_le _ _).trans ?_, (definable_formula_exists_arrays _ _).trans ?_, (operator_relation_symm G bracket_quadratic_form_le _ _).trans ?_, (operator_relation_symm G definable_formula_exists_arrays _ _).trans ?_⟩
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) mul_vec_eq_zero_of_det_ne_zero.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s1.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s2.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) determinant_product_equations_of_pos.symm

theorem action_top_of_pos_def [FiniteDimensional ℂ V] (hP : height_data_analytic_differential_condition) (hL : smoothness_condition_5) {g : transform_compatible n} (hg : g.PosDef) : G.σ g G.top = G.top := by
  have h := (hL n V G g hg).2.2.2.2.2.2.1
  have := ((hP (V →L[ℂ] V) n (G.T g)).2.2.2 V
    (AlgHom.ofLinearMap (ContinuousLinearMap.coeLM ℂ) rfl fun _ _ => rfl) 0 G.top (Nat.zero_le n)
      (h.trans (by simp [prime_ideal_extension_step]))).2
  rw [pow_zero, one_smul] at this
  exact this

theorem quadratic_pairing_re_pos [FiniteDimensional ℂ V] (hP : height_data_analytic_differential_condition) (hD : adjoint_commutator_identity) (hL : smoothness_condition_5) (u : V) (hu : u ≠ 0) :
    0 < (G.q u (G.σ 1 u)).re := by
  have c := operator_relations_of_anticommutation G hD
  have ad := twisted_pairing_adjoint_relations G hP hD
  refine anticommuting_operator_pairing (Sum.elim G.a G.b') (Sum.elim G.a' G.b) (fun u => G.q u ∘L G.σ 1) ?_ ?_ ?_ ?_ ?_ ?_ u hu
  · rintro (i | i) (k | k)
    · exact c.directional_valuation_bounds i k
    · exact c.adjoint_mul_initial_eq_zero i k
    · exact (add_comm _ _).trans (c.adjoint_mul_initial_eq_zero k i)
    · exact c.b_prime_anticommute i k
  · rintro (i | i)
    · exact (c.aa' i i).trans (by rw [det_linear_evaluations_eq_det_mul_det, if_pos rfl, one_smul])
    · exact ((add_comm _ _).trans (c.mixed_anticommutator i i)).trans (by rw [det_linear_evaluations_eq_det_mul_det, if_pos rfl, one_smul])
  · rintro (i | i) (k | k) hik
    · exact (c.aa' i k).trans (by rw [det_linear_evaluations_eq_det_mul_det, if_neg fun e => hik (congrArg _ e), zero_smul])
    · exact c.norm_bound_operator_action i k
    · exact (add_comm _ _).trans (c.mixed_anticommute_1 k i)
    · exact ((add_comm _ _).trans (c.mixed_anticommutator k i)).trans (by rw [det_linear_evaluations_eq_det_mul_det, if_neg fun e => hik (congrArg _ e.symm), zero_smul])
  · rintro (i | i) u v
    · exact (ad i u v).1
    · exact (ad i u v).2.2.2
  · rintro (i | i) u v
    · exact (ad i u v).2.1
    · exact (ad i u v).2.2.1
  · intro u hu h
    obtain ⟨s, rfl⟩ := (hD n V G).2.2.2.2.2.2.2.2.2.2.2.1 u fun j => ⟨h (.inl j), h (.inr j)⟩
    have hs : s ≠ 0 := fun e => hu (by rw [e, zero_smul])
    have definable_chart_fiber_condition : G.q G.top G.top = 1 := G.q_top_top
    show 0 < (G.q (s • G.top) (G.σ 1 (s • G.top))).re
    rw [map_smul (G.σ 1), action_top_of_pos_def G hP hL Matrix.PosDef.one, map_smul (G.q (s • G.top)), map_smulₛₗ G.q, ContinuousLinearMap.smul_apply, definable_chart_fiber_condition,
      smul_eq_mul, smul_eq_mul, mul_one, Complex.mul_conj, ofReal_re]
    exact normSq_pos.2 hs

end ProjectiveVarieties_1.centralizes_rational_vector.bounded_integral_relation_of_rational

namespace ProjectiveVarieties_1.centralizes_rational_vector
open bounded_integral_relation_of_rational

theorem polynomial_differential_of_smooth : height_data_analytic_differential_condition → smooth_map_condition → smooth_antirepresentation_and_pullback_laws → adjoint_commutator_identity → smoothness_condition_5 → positive_definite_operator_compatibility := by
  intro hP h_loc_3778 hΓ hD hL n V _ _ _ G g hg
  obtain ⟨sl, c1, c2, -, rational_to_complex_linear, h_arg_11753, -, -⟩ := hL n V G g hg
  obtain ⟨-, -, A, A', legendre_parameter, -, ist_101, ite_101, dA, eg⟩ := (h_loc_3778 n).2.1 g hg
  obtain ⟨h_mem_1711, h_loc_19751, -, -, h_arg_13798, -⟩ := hΓ n V G
  obtain ⟨-, -, -, exi_145, lie_adjoint_matrix, -, -, h_loc_7062, -⟩ := hD n V G
  obtain ⟨-, -, padic_prime_ideal, h_arg_11901, hlo_116⟩ := (hL n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A legendre_parameter dA.ne'
  rw [← eg] at padic_prime_ideal h_arg_11901 hlo_116
  have inv : G.Γ A * G.Γ A' = 1 := by rw [← h_loc_19751, ite_101, h_mem_1711]
  have nN : G.Γ A * G.N = G.N * G.Γ A := by
    have : coordinate_relation_set n ∘L A = A ∘L coordinate_relation_set n := ContinuousLinearMap.ext fun y => (legendre_parameter y).symm
    rw [lie_adjoint_matrix, mul_smul_comm, smul_mul_assoc, (exi_145 A _ _ this).1]
  have coordinate_not_mem : G.T g * G.Γ A = G.Γ A * G.T 1 := by
    simp only [ExteriorOperatorData.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, nN, padic_prime_ideal, h_arg_11901]
  have g1 : analytic_order_condition n (G.T 1) := by
    rw [transform_one_eq_sum G (operator_relations_of_anticommutation G hD)]
    exact (operator_relations_of_anticommutation G hD).transfer_invariant_valuation_predicate
  have transfer_invariant_valuation_predicate : analytic_order_condition n (G.T g) := by
    unfold analytic_order_condition at g1 ⊢
    have := aeval_intertwines coordinate_not_mem (Lagrange.nodal (Finset.range (n + 1)) (prime_ideal_extension_step n))
    rw [g1, mul_zero] at this
    rw [← mul_one (Polynomial.aeval (G.T g) _), ← inv, ← mul_assoc, this, zero_mul]
  refine ⟨transfer_invariant_valuation_predicate, ?_, fun u hu => ?_, theta_intertwines_lefschetz hP sl c1 c2 transfer_invariant_valuation_predicate, ?_⟩
  · refine ((hP _ n (G.T g)).2.1 G.operator_pair_condition (G.T g) (fun u v => rfl) (fun u v => ?_) (fun x x' y y' hx hy => ⟨fun u v => ?_, fun u v => ?_⟩)
      fun c x x' hx u v => ?_).2
    · have e1 := h_loc_7062 u v
      have e2 : G.q (G.L g u) v = -G.q u (G.L g v) := (rational_to_complex_linear u v).trans (map_neg (G.q u) (G.L g v))
      have spe_100 : G.q (G.Λ g u) v = -G.q u (G.Λ g v) := (h_arg_11753 u v).trans (map_neg (G.q u) (G.Λ g v))
      show G.q (G.N u + I • (G.L g u - G.Λ g u)) v = G.q u (G.N v + I • (G.L g v - G.Λ g v))
      rw [map_add G.q, map_smulₛₗ G.q, map_sub G.q, map_add (G.q u), map_smul (G.q u), map_sub (G.q u), conj_I,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, e1, e2, spe_100,
        smul_eq_mul, smul_eq_mul]
      ring
    · show G.q (x u + y u) v = G.q u (x' v + y' v)
      rw [map_add G.q, map_add (G.q u), ContinuousLinearMap.add_apply, hx, hy]
    · exact (hx (y u) v).trans (hy u (x' v))
    · show G.q ((c : ℂ) • x u) v = G.q u ((c : ℂ) • x' v)
      rw [map_smulₛₗ G.q, map_smul (G.q u), ContinuousLinearMap.smul_apply, conj_ofReal, hx]
  · have map_partial_sum : G.Γ A (G.Γ A' u) = u := congrArg (fun f : V →L[ℂ] V => f u) inv
    have hu' : G.Γ A' u ≠ 0 := fun e => hu (by rw [← map_partial_sum, e, map_zero])
    have eval_sum_smul_basis : G.Γ A (G.σ 1 (G.Γ A' u)) = G.σ g (G.Γ A (G.Γ A' u)) := congrArg (fun f : V →L[ℂ] V => f (G.Γ A' u)) hlo_116
    have := h_arg_13798 A (G.Γ A' u) (G.σ 1 (G.Γ A' u))
    rw [eval_sum_smul_basis, map_partial_sum] at this
    rw [this, re_ofReal_mul]
    exact mul_pos dA (quadratic_pairing_re_pos G hP hD hL _ hu')
  · have : G.T g * G.N = G.N * G.T g := ((Commute.refl G.N).add_right ((c1.sub_right c2).smul_right I)).symm.eq
    exact ((hP _ n (G.T g)).1 _ _ this).2.symm

end ProjectiveVarieties_1.centralizes_rational_vector

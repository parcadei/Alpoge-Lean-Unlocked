import P.UniformPointsOfDehomogenization_M06872
import P.NormalizedInverseBranchMul_M70462
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M72725
import P.WeightedIrreducibilityFamily_M32809
import P.MatrixCongruenceDegreeBound_M41652
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.int_102
open Matrix Finset NormedSpace Filter Topology
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair rational_matrix_bound_2 WronskianValuationBounds bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings pairing_condition_of_abs_det_le LieEndomorphismCompatibility ModularDivisibilityData paired_transform_approximation)
open polynomial_differentiation_condition_1.A
variable {D : IsHypersurfacePresentation} {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z A B : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
  {g h : transform_compatible D.n ℝ} {x y : complex_coordinate_condition D.n ℝ}
open is_adjoint_weight_basis.Int_101
theorem minimal_polynomial_matrix_estimate : matrix_minpoly_condition_3 := by
  intro _ _ block_diag_mem_symplectic_lie _ analytic_condition_of_finset split_frame_polynomial_bound n m
  obtain ⟨c, hc⟩ := weighted_irreducibility_family block_diag_mem_symplectic_lie analytic_condition_of_finset n m
  refine ⟨8 * c + 8 * m + (m * m + 2), fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, zero_free_polydisc_iff_ring_bifiltration⟩ := R.pair
  obtain ⟨x, d, P, P', N, w, w', Δ, i, complex_auxiliary_function_1, int, W⟩ := hc D ρ ψ a z y t e X q l R
  have polynomial_index_of_pair := fun b => iterate_mem_ratio_closure (x := b) (R := graph_coordinates.range) (j := m * m + 1) int
  have lv : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ G, Lift ρ ψ a (graph_coordinates γ.1) G ∧ ∀ b ∈ Submodule.span ℤ (PlaneCurveParametrizationData ρ a d) ^ (m * m + 1),
      ∃ b' ∈ Submodule.span ℤ (PlaneCurveParametrizationData ρ a d) ^ (m * m + 1), G * b * G⁻¹ = b + 3 • b' := fun γ u => by
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := ((L.canonical_heights D 3).1 γ).1 u
    choose C hC using mem_subfield_of_algebraic_sequence
    have e1 : γ.1 = 1 + 3 • of C := eq_add_of_sub_eq' (Matrix.ext fun i j => (hC i j).trans (by simp))
    obtain ⟨G, v⟩ := valuation_growth_sequence_bound p _ (split_frame_polynomial_bound D (pairing_condition_of_abs_det_le γ) 1 R.cut.1 ((L.canonical_heights D 3).2 γ u1) (by norm_num) (by
      convert (Matrix.isIntegral (of C)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
      ext i j
      by_cases k : i = j <;> simp [pairing_condition_of_abs_det_le, e1, k]))
    rw [show bifiltration_and_deriv_compatibility_of_over (pairing_condition_of_abs_det_le γ) = graph_coordinates γ.1 from base_change_matrix_eq _] at v
    have := span_pow_lift_bound (k := 1) (r := 3) (d := d) (j := m * m + 1) v (lift_inverse p v).1 (.inl rfl) fun v => ⟨of C *ᵥ v, by
      rw [one_smul, graph_coordinates_equivariant, e1, map_add, map_one, map_nsmul, add_mulVec, one_mulVec, smul_mulVec]⟩
    exact ⟨G, v, by simpa only [one_pow, one_smul] using this⟩
  refine ⟨valuation_growth_sequence_bound p, fun x => algebraic_coordinates_of_mem p R.cut.2.1 zero_free_polydisc_iff_ring_bifiltration, fun B α j ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ => ?_, fun γ u => ?_⟩
  · obtain ⟨A, v⟩ := valuation_growth_sequence_bound p _ mem_subfield_of_algebraic_sequence
    obtain ⟨ist_101, ite_101, -⟩ := lift_inverse p v
    obtain ⟨k, com_109, shifted_commutator_sandwich_eq_zero, mul_106⟩ := rational_cast_mul_vec_eq triple_sub_one_mul_eq_zero
    obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, r2⟩ := exists_integral_matrix_scaling.1 (R.den.2.2.2.2.2 j).2
    obtain ⟨-, -, -, e1, -, e2, spe_100⟩ := p.inv j
    have complex_linear_part_basis : Commute (bifiltration_and_deriv_compatibility_of_over (e j)) (bifiltration_and_deriv_compatibility_of_over a) := Commute.map e2.symm rational_matrix_to_real_1
    have hm : Δ.natAbs • r • bifiltration_and_deriv_compatibility_of_over (e j) ∈ Submodule.span ℤ (PlaneCurveParametrizationData ρ a d) ^ (m * m + 1) := by
      rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul, (W.eq _ (complex_linear_part_basis.smul_left r)).1]
      refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
      obtain ⟨Y, h⟩ := mul_mem r2 (polynomial_index_of_pair _ (W.mem i).2.1)
      rw [← h, trace_real_matrix_of_int, Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (W.mem i).1
    obtain ⟨b, evr_100, blm_100⟩ := span_pow_lift_bound (k := k) (r := 1) (d := d) v ist_101 (.inr rfl) (fun v => let ⟨y, h⟩ := mul_106 v; ⟨y - v, by
      rw [map_rat_matrix_mul_vec, ← Nat.cast_smul_eq_nsmul ℝ, ← Rat.cast_natCast, ← real_coordinate_scaling, ← h]
      exact funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]⟩) (Δ.natAbs • r • bifiltration_and_deriv_compatibility_of_over (e j)) (j := m * m + 1) hm
    have def_100 : (k ^ (m * m + 1) * (Δ.natAbs * r)) • (A * bifiltration_and_deriv_compatibility_of_over (e j) * A⁻¹) ∈ Submodule.span ℤ (PlaneCurveParametrizationData ρ a d) ^ (m * m + 1) := by
      refine Set.mem_of_eq_of_mem (Eq.trans ?_ blm_100) (add_mem hm (nsmul_mem evr_100 1))
      simp only [mul_smul, mul_smul_comm, smul_mul_assoc]
    have is_compatible_lie_extension : 0 < k ^ (m * m + 1) * (Δ.natAbs * r) := by have := Int.natAbs_pos.2 W.le.2.1; positivity
    have exists_symplectic_action_with_shift : k ^ (m * m + 1) * (Δ.natAbs * r) ≤ (X + B + 2) ^ (8 * c + 8 * m + (m * m + 2)) := by
      have : Δ.natAbs ≤ (X + 2) ^ c := by
        have := W.le.2.2
        rw [← Int.cast_abs, ← Nat.cast_natAbs] at this
        exact_mod_cast this
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : k ≤ X + B + 2) _) (Nat.mul_le_mul (this.trans
        (Nat.pow_le_pow_left (by omega : _ ≤ X + B + 2) _)) (by omega : r ≤ X + B + 2))).trans ?_
      rw [← pow_succ, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    generalize k ^ (m * m + 1) * (Δ.natAbs * r) = N at def_100 is_compatible_lie_extension exists_symplectic_action_with_shift
    obtain ⟨Y, hY⟩ := polynomial_index_of_pair _ def_100
    have finite_prime_condition_of_max_valuation_diff : bifiltration_and_deriv_compatibility_of_over ((N : ℚ)⁻¹ • multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le Y) = A * bifiltration_and_deriv_compatibility_of_over (e j) * A⁻¹ := by
      rw [rational_transform_eq, map_smul, ← rational_transform_eq, base_change_matrix_eq, hY, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')]
    have integral_polynomial_hypothesis_of_aux_conditions := (congrArg (· * A) finite_prime_condition_of_max_valuation_diff).trans ((mul_assoc _ _ _).trans ((congrArg _ ist_101).trans (mul_one _)))
    refine ⟨_, ⟨A, v, integral_polynomial_hypothesis_of_aux_conditions⟩, exists_integral_matrix_scaling.2 ⟨N, is_compatible_lie_extension, exists_symplectic_action_with_shift, finite_prime_condition_of_max_valuation_diff ▸ ⟨Y, hY⟩⟩, fun γ u h => ?_⟩
    obtain ⟨G, g1, g2⟩ := lv γ u
    obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := lift_inverse p g1
    refine ⟨G * A, (congrArg (Lift ρ ψ a · (G * A)) ((map_mul rational_matrix_to_real_1 (pairing_condition_of_abs_det_le γ) α).trans (congrArg (· * bifiltration_and_deriv_compatibility_of_over α) (base_change_matrix_eq γ.1)))).mpr
      (lift_mul_1 g1 v), ?_⟩
    let C := fun b => Commute b (bifiltration_and_deriv_compatibility_of_over a) ∧ ∀ x, t j *ᵥ x = x → Commute b (optional_sum_weight ρ (cartier_operator_of_perfect_field (α *ᵥ x)))
    have commuting_span_involution_bound : ∀ {G G' u v : transform_compatible m ℝ} (i : G' * G = 1), G * u = v * G → exists_alg_equiv_of_fixed_values i u = v := fun i h =>
      (congrArg (· * _) h).trans ((mul_assoc _ _ _).trans ((congrArg _ (mul_eq_one_comm.1 i)).trans (mul_one _)))
    have c0 : ∀ x, exists_alg_equiv_of_fixed_values ist_101 (optional_sum_weight ρ (cartier_operator_of_perfect_field x)) = optional_sum_weight ρ (cartier_operator_of_perfect_field (α *ᵥ x)) := fun x => commuting_span_involution_bound ist_101 (map_rat_matrix_mul_vec α x ▸ v.2.2 _)
    have c1 : ∀ b, C b → Commute b (exists_alg_equiv_of_fixed_values ist_101 (bifiltration_and_deriv_compatibility_of_over (e j))) := fun b k => by
      obtain ⟨b, rfl⟩ : ∃ b', exists_alg_equiv_of_fixed_values ist_101 b' = b := ⟨A⁻¹ * (b * A), commuting_span_involution_bound ist_101 (by rw [← mul_assoc, ite_101, one_mul])⟩
      have weighted_polynomial_degree : Function.Injective (exists_alg_equiv_of_fixed_values ist_101) := fun x y h => (IsUnit.of_mul_eq_one _ ite_101).mul_left_cancel
        ((IsUnit.of_mul_eq_one _ ist_101).mul_right_cancel h)
      refine Commute.map (mem_of_intertwining_equations (W := LinearMap.eqLocus (.mulRight ℝ (bifiltration_and_deriv_compatibility_of_over (e j))) (.mulLeft ℝ (bifiltration_and_deriv_compatibility_of_over (e j)))) (S := (fun b => (b, b)) ''
        insert a ((fun x => ∑ k, x k • ρ k) '' {x | t j *ᵥ x = x})) (fun c h => Commute.map (R.exists_common_valuation_denominator j c (h _ ⟨_, .inl rfl, rfl⟩)
          fun x u => h _ ⟨_, .inr ⟨x, u, rfl⟩, rfl⟩) rational_matrix_to_real_1) (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨Commute.of_map weighted_polynomial_degree ?_,
            Set.forall_mem_image.2 fun x u => Commute.of_map weighted_polynomial_degree ?_⟩))) _
      exacts [(congrArg _ (commuting_span_involution_bound ist_101 v.2.1)).mpr k.1, (congrArg _ ((congrArg _ (extend_sum_smul x)).trans (c0 x))).mpr (k.2 x u)]
    have lift_compatibility_of_intertwining : pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le γ⁻¹ = 1 := (map_mul (Int.castRingHom ℚ).mapMatrix _ _).symm.trans (by rw [γ.mul_inv, map_one])
    have a1 := ordered_iso_mul_inv u1
    have := idempotent_fixed_of_congruence polynomial_index_of_pair (exists_alg_equiv_of_fixed_values derivation_coordinate_eq_sum) g2 is_compatible_lie_extension def_100 ((map_mul (exists_alg_equiv_of_fixed_values ist_101) _ _).symm.trans (congrArg _ ((map_mul rational_matrix_to_real_1 _ _).symm.trans (congrArg _ e1))))
      fun k => c1 _ (by
        induction k with
        | zero => exact ⟨(congrArg _ (commuting_span_involution_bound ist_101 v.2.1)).mp (complex_linear_part_basis.map (exists_alg_equiv_of_fixed_values ist_101)), fun x u => (congrArg _ ((congrArg _ (extend_sum_smul x)).trans (c0 x))).mp
            ((Commute.map ((spe_100 x).1 u).symm rational_matrix_to_real_1).map (exists_alg_equiv_of_fixed_values ist_101))⟩
        | succ k ih =>
          rw [pow_succ']
          refine ⟨(congrArg _ (commuting_span_involution_bound derivation_coordinate_eq_sum g1.2.1)).mp (ih.1.map (exists_alg_equiv_of_fixed_values derivation_coordinate_eq_sum)), fun x u => (congrArg _ (commuting_span_involution_bound derivation_coordinate_eq_sum ((g1.2.2 _).trans ?_))).mp
            ((ih.2 ((α⁻¹ * pairing_condition_of_abs_det_le γ⁻¹ * α) *ᵥ x) ?_).map (exists_alg_equiv_of_fixed_values derivation_coordinate_eq_sum))⟩
          · rw [← base_change_matrix_eq, map_rat_matrix_mul_vec, mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, mul_assoc _ α, a1, mul_one]
            exact congrArg (fun b => optional_sum_weight ρ (cartier_operator_of_perfect_field (b *ᵥ x)) * G) ((congrArg (· * α) lift_compatibility_of_intertwining).trans (one_mul α))
          · have := congrArg (α⁻¹ * pairing_condition_of_abs_det_le γ⁻¹ * · * pairing_condition_of_abs_det_le γ⁻¹ * α) h
            simp only [mul_assoc, ← mul_assoc (pairing_condition_of_abs_det_le γ⁻¹) (pairing_condition_of_abs_det_le γ), ← mul_assoc (pairing_condition_of_abs_det_le γ) (pairing_condition_of_abs_det_le γ⁻¹), ← mul_assoc α⁻¹ α, lift_compatibility_of_intertwining, mul_eq_one_comm.1 lift_compatibility_of_intertwining,
              mul_eq_one_comm.1 a1, one_mul, mul_one] at this
            simp only [mulVec_mulVec, mul_assoc, this]
            simp only [← mulVec_mulVec, u])
    rw [mul_assoc G, ← integral_polynomial_hypothesis_of_aux_conditions, finite_prime_condition_of_max_valuation_diff, ← mul_assoc _ G]
    exact (congrArg (· * G * A) this.symm).trans (congrArg (· * A) ((mul_assoc _ _ _).trans ((congrArg _ derivation_coordinate_eq_sum).trans (mul_one _))) |>.trans
      (mul_assoc _ _ _))
  obtain ⟨G, g1, g2⟩ := lv γ u
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := lift_inverse p g1
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have cm : ∀ {b c : transform_compatible m ℚ}, Commute (bifiltration_and_deriv_compatibility_of_over b) (bifiltration_and_deriv_compatibility_of_over c) → b * c = c * b := Commute.of_map rational_matrix_to_real_injective
  obtain ⟨κ, ⟨A, hA⟩, com_109, shifted_commutator_sandwich_eq_zero, mul_106⟩ := adic_lifting_of_orthogonality log_product_ratio_le_matrix_bound (Nat.pos_of_ne_zero fun z => a0 (Matrix.ext fun i => (Fin.cast z i).elim0)) W i deriv_eq_sub_base_value g1.2.1 tensor_valuation_bound
    (fun b u => ⟨(Subring.mem_centralizer_iff.1 (iterate_mem_ratio_closure (R := Subring.centralizer {bifiltration_and_deriv_compatibility_of_over a}) (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩) _ rfl
      exacts [Commute.one_right _, rfl, (commute_of_representation p _).symm.smul_right _]) u) _ rfl).symm, polynomial_index_of_pair b u,
        let ⟨b', u', h⟩ := g2 b u; h ▸ add_mem (polynomial_index_of_pair b u) (nsmul_mem (polynomial_index_of_pair b' u') 3)⟩) (by
      rintro _ ⟨Z, rfl⟩ h n
      rw [← base_change_matrix_eq] at h n ⊢
      exact (exists_bounded_conjugate_fields p.cm.2.2.2.1 (R.congruent_up_to_unit_transfer _ (cm (h _ (.refl _)).symm) fun k => cm (h _ (weighted_sum_single (ρ := ρ) k ▸ commute_of_representation p _)).symm)
        fun z => n (z ▸ map_zero rational_matrix_to_real_1)).map rational_matrix_to_real_1) fun u v h => by
      have st : ∀ s, a * s = s * a → ∀ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v)),
          s *ᵥ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v)) := by
        rintro s k _ ⟨b, m, rfl⟩
        exact ⟨s * b, (Subalgebra.centralizer ℚ {a}).mul_mem (fun _ z => z ▸ k) m, (mulVec_mulVec (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v) s b).symm⟩
      refine (invariant_subspace_eq_bot_or_top p zero_free_polydisc_iff_ring_bifiltration R.congruent_up_to_unit_transfer _ (st a rfl) fun k => st _ (p.lie k k).2.2).symm.imp (fun z => ?_) fun z => funext fun i => ?_
      · obtain ⟨b, m, e⟩ := z.ge (Submodule.mem_top (x := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u))
        have := h (bifiltration_and_deriv_compatibility_of_over b) (Commute.map (m a rfl).symm rational_matrix_to_real_1)
        rw [show (fun i => (v i : ℝ)) = cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v) from funext fun _ => (Rat.cast_intCast _).symm, map_rat_matrix_mul_vec, show b *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u from e,
          show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u) = fun i => (u i : ℝ) from funext fun _ => Rat.cast_intCast _, dotProduct_self_eq_zero] at this
        exact funext fun i => Int.cast_eq_zero.1 (congrFun this i)
      · exact Int.cast_eq_zero.1 (congrFun (z.le ⟨1, (Subalgebra.centralizer ℚ {a}).one_mem, one_mulVec _⟩ : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v = 0) i)
  have a1 : multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A * a = a * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A := cm (by rw [base_change_matrix_eq, hA]; exact Commute.mul_left g1.2.1 (shifted_commutator_sandwich_eq_zero _ (.refl _)).symm)
  have a2 : ∀ x, bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A) * optional_sum_weight ρ x = optional_sum_weight ρ (graph_coordinates γ.1 *ᵥ x) * bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A) := fun x => by
    rw [base_change_matrix_eq, hA, mul_assoc, ← (shifted_commutator_sandwich_eq_zero _ (commute_of_representation p x)).eq, ← mul_assoc, g1.2.2, mul_assoc]
  refine ⟨A, fun z => ?_, Rat.cast_le (K := ℝ).1 ?_, a1, a2⟩
  · obtain ⟨v, v0, v1⟩ := (exists_mulVec_eq_zero_iff (M := multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A)).2 ((Int.cast_det A).symm.trans (Int.cast_eq_zero.2 z))
    have st : ∀ s s', multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A * s = s' * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A → ∀ x ∈ LinearMap.ker (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A).mulVecLin, s *ᵥ x ∈ LinearMap.ker (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A).mulVecLin :=
      fun s s' k x (m : _ *ᵥ x = 0) => (mulVec_mulVec x _ s).trans (by rw [k, ← mulVec_mulVec, m, mulVec_zero])
    refine (invariant_subspace_eq_bot_or_top p zero_free_polydisc_iff_ring_bifiltration R.congruent_up_to_unit_transfer _ (st a a a1) fun k => st _ (∑ l, (pairing_condition_of_abs_det_le γ *ᵥ Pi.single k 1) l • ρ l) (rational_matrix_to_real_injective ?_)).elim (fun z => v0 (z.le v1))
      fun z => com_109 ((IsUnit.of_mul_eq_one _ deriv_eq_sub_base_value).mul_right_eq_zero.1 ?_)
    · rw [map_mul, map_mul, ← rational_transform_eq, ← rational_transform_eq, ← rational_transform_eq, extend_sum_smul, ← weighted_sum_single, a2, ← map_rat_matrix_mul_vec, show bifiltration_and_deriv_compatibility_of_over (pairing_condition_of_abs_det_le γ) = graph_coordinates γ.1 from base_change_matrix_eq _,
        show cartier_operator_of_perfect_field (Pi.single k 1) = Pi.single k 1 from funext fun i => by by_cases h : i = k <;> simp [cartier_operator_of_perfect_field, h]]
    · rw [← hA, ← base_change_matrix_eq, toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z), rational_transform_eq, map_zero]
  have ite_102 : bifiltration_and_deriv_compatibility_of_over ψ * bifiltration_and_deriv_compatibility_of_over ψ⁻¹ = 1 := (map_mul rational_matrix_to_real_1 _ _).symm.trans (by rw [mul_nonsing_inv _ p.cm.2.1.isUnit, map_one])
  have fou_104 := L.exp_mul_exp_neg ((Real.pi / 2) • real_coordinate_matrix_1 ρ z x)
  have := (trace_mul_le_of_normalized_inverse (y := exp (-((Real.pi / 2) • real_coordinate_matrix_1 ρ z x)) * (bifiltration_and_deriv_compatibility_of_over ψ⁻¹ * (κᵀ * bifiltration_and_deriv_compatibility_of_over ψ)) * coordinate_exponent_2 ρ z x) i (by
    simp only [← complex_auxiliary_function_1, ← mul_assoc, mul_assoc (bifiltration_and_deriv_compatibility_of_over ψ) _ (exp _), fou_104, ite_102, mul_one, one_mul]) log_product_ratio_le_matrix_bound mul_106).trans
      (pow_le_restrict_scalars log_product_ratio_le_matrix_bound (by omega : _ ≤ 8 * c + 8 * m + (m * m + 2)))
  rw [mul_assoc, (shifted_commutator_sandwich_eq_zero _ (commute_coordinate_exponent p (.refl _) (commute_of_representation p x).symm).symm).eq, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, fou_104, one_mul,
    ← g1.1] at this
  rw [show ∀ b : transform_compatible m ℚ, (b.trace : ℝ) = (rational_matrix_to_real_1 b).trace from fun b => by simp [rational_matrix_to_real_1, trace], map_mul, map_mul, map_mul, rational_matrix_to_real_transpose, ← rational_transform_eq (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A),
    base_change_matrix_eq, hA]
  simpa only [transpose_mul, mul_assoc, rational_transform_eq, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] using this
end finite_scale_index.is_adjoint_weight_basis.int_102

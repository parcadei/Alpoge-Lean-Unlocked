import P.AnalyticAtOfLocalCondition_M64508
import P.ExistsMonicAnnihilatorOfCommute_M99025
import P.LieRepresentationOfAdjointGeneration_M69091
import P.IsSemisimpleAdOfCommuting_M23688
import P.AevalIntCastRat_M50212

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
open Matrix finite_scale_index.L finite_scale_index.LT finite_scale_index.LT.A.K finite_scale_index.indexed_polynomial_row.R finite_scale_index.finitary_prime_condition Polynomial
open Algebra (adjoin)
open polynomial_differentiation_condition_1 (com_124)
open indexed_polynomial_row.AlgebraicFunctions (weighted_norm_bound)
theorem exists_prime_polynomial_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (scaled_matrix_product_expansion : valuation_condition_over_number_fields_1) (D : IsHypersurfacePresentation) (hn : D.n ≤ valuation_filtration_piece) (hk : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.presentation_valuation_specialization D c := by
  classical
  obtain ⟨-, E, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := scaled_matrix_product_expansion D
  have hc : ∀ T, (scaled_mul_mem_filtration D.L ℤ).det.natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n)) := fun T => by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _))
  refine ⟨(scaled_mul_mem_filtration D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n), by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := exists_monic_annihilator_of_commute hx h k u
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := van_200 f1 f2 lie_bracket_matrix_intertwine bracket_eq_zero_of_fixed
  refine ⟨(exists_separable_integral_annihilator dg).1, (scaled_mul_mem_filtration D.L ℤ).det.natAbs * (N ^ D.n * d), mul_pos (PolynomialMethods.NumberFieldPolynomials_5.killing_det_nat_abs_pos D)
    (mul_pos (pow_pos (Nat.pos_of_mul_pos_right p) _) d0), le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
      le_self_add _) (d1.trans (by have := Nat.le_add_left N' N; gcongr)))) (hc (N + N')), fun v o π m id a' b' => ?_⟩
  rw [← mul_one π, ← e2, Finset.mul_sum, Finset.smul_sum, Matrix.sum_apply]
  refine log_sum_le_weighted_fibre_sum _ zero_le_one fun ε r => ?_
  obtain ⟨ψ, g⟩ : ∃ ψ : ℂ → ℂ, ∀ μ w, com_124 η *ᵥ w = μ • w → π *ᵥ ε *ᵥ w = ψ μ • ε *ᵥ w := by
    clear id
    induction m using Algebra.adjoin_induction with
    | mem X m =>
      obtain rfl | m := m
      · exact ⟨fun μ => μ, fun μ w t => by
          rw [valuation_comap_is_equiv (show Commute (com_124 η) ε from (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft ℂ (com_124 η))
            (LinearMap.mulRight ℂ (com_124 η)))).2 (Set.image_subset_iff.2 fun ω k => (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans
              ((congrArg com_124 (cm ω k)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))) (spe_100.le (Submodule.subset_span r))), t, mulVec_smul]⟩
      · obtain ⟨s, t : _ = X * ε⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap
          (LinearMap.mulRight ℂ ε))).2 (fun ε' r' => show ε' * ε ∈ Submodule.span ℂ {ε} by
            obtain rfl | k := eq_or_ne ε' ε
            · exact ((e1 _).1 r).1.symm ▸ Submodule.mem_span_singleton_self _
            · exact ((finite_prime_condition_of_max_valuation_diff _ r').2 ε r k).symm ▸ zero_mem _) (spe_100.ge (Submodule.subset_span m)))
        exact ⟨fun _ => s, fun μ w _ => by rw [mulVec_mulVec, ← t, smul_mulVec]⟩
    | algebraMap s => exact ⟨fun _ => s, fun μ w _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨ψ + χ, fun μ w t => by
        rw [add_mulVec, a μ w t, b μ w t, Pi.add_apply, add_smul]⟩
    | mul X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨χ * ψ, fun μ w t => by
        rw [← mulVec_mulVec, b μ w t, mulVec_smul, a μ w t, Pi.mul_apply, mul_smul]⟩
  obtain ⟨M, -, l⟩ := exists_bifiltration_of_centralizes ((N' : ℂ) • com_124 η) fun μ => (if ψ (μ / N') = 1 then 1 else 0 : ℤ)
  rw [show π * ε = ε * M from dg.ext fun μ w t => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, l (N' * μ) w (by rw [smul_mulVec, t, smul_smul]), mulVec_smul]
    simp only [mul_div_cancel_left₀ μ (Nat.cast_ne_zero.2 p'.ne')]
    split_ifs with s
    · rw [g μ w t, s, Int.cast_one]
    · rw [Int.cast_zero, zero_smul]
      refine (smul_eq_zero.1 (?_ : (ψ μ - 1) • π *ᵥ ε *ᵥ w = 0)).resolve_left (sub_ne_zero.2 s)
      rw [sub_smul, one_smul, ← mulVec_smul, ← g μ w t, mulVec_mulVec _ π π, id, sub_self], Nat.cast_mul, ← smul_mul_smul_comm,
    Nat.cast_mul, Nat.cast_pow]
  refine period_embedding_of_projective_criterion (fun i j => ?_) (separating_coordinates_of_derivative_ideal (dg.reindex_bounded_family (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _)) f1 f2 lie_bracket_matrix_intertwine (by
    rw [← complexify_nat_smul_1]
    exact (aeval_algHom_apply (Rat.castHom ℂ).mapMatrix.toIntAlgHom ((N' : ℚ) • η) f).trans
      ((congrArg _ map_ring_bifiltration_exp_mul_exp).trans (map_zero _))) d2 (fun i j => ?_) l) a' b'
  · exact abs_le_one_of_is_integral (PolynomialMethods.NumberFieldPolynomials_5.det_matrix_valuation_condition ((e1 ε).1 r) i j)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • com_124 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, map_apply, Matrix.smul_apply, smul_eq_mul, com_124] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := sum_imaginary_smul_eq (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this
end finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
namespace finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
open Matrix finite_scale_index.L finite_scale_index.LT finite_scale_index.LT.A.K finite_scale_index.indexed_polynomial_row.R finite_scale_index.finitary_prime_condition
open Algebra (adjoin commute_of_mem_adjoin_self)
open indexed_polynomial_row (polynomial_base map_aeval_eq_zero_of_ker_le)
theorem exists_scaled_projection {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (D : IsHypersurfacePresentation) (hn : D.n ≤ valuation_filtration_piece) (hk : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.presentation_matrix_norm D c := by
  refine ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P inu_100 bifiltration_and_deriv_compatibility_of_over weierstrass_invariants_and_torsion_mem id p => ?_⟩
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := valuation_of_lie_reduction lie_normalizer_reduction_1 D U y a inu_100 bifiltration_and_deriv_compatibility_of_over weierstrass_invariants_and_torsion_mem
  have σ := invariant_lie_subalgebra_of_derivation inu_100.1 ((lie_normalizer_reduction_1 D _ y).2 inu_100).2.1.ge
  obtain ⟨e, valuation_bound_polynomial_eval : IsScaledOrthogonalProjection D.L e _⟩ := proj (M := exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) fun w => σ.eq_zero_of_pairing_vanishes_1
  obtain ⟨T, t1, t2⟩ := exists_image_pair_of_cartier D.mem (ideal_tuple_of_separable_minpoly weierstrass_invariants_and_torsion_mem.2.1)
  obtain ⟨R⟩ := valuation_growth_condition_holds _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := torsion_points_over_number_field_bound R σ valuation_bound_polynomial_eval (fun b h => sup_le_sup inf_le_left orthogonal_iff_pairing_vanishes.le (determinant_product_equations_of_fintype b fun s m => h s ⟨m.1, t2 (mem_normalizer_iff_1.2 fun t q =>
    Set.mem_of_eq_of_mem (map_zeta_ratio_inv_action t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (weierstrass_invariants_and_torsion_mem.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, killing_pairing_ne_zero D.L (rational_to_complex_linear _ a) (rational_to_complex_linear _ b) = (a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [rational_to_complex_linear, scaled_mul_mem_filtration, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.eq_zero_of_pairing_vanishes_1 (sub_mem (Submodule.smul_mem _ (N : ℂ) (valuation_bound_polynomial_eval.le (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1))))) (ex_mem_closed_unit_ball p1))
      ((linear_map_mem_of_span (S := LinearMap.ker (coordinate_bilinear_form D.L _))).2 fun x m => show killing_pairing_ne_zero D.L _ _ = 0 by
        rw [← valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.1 (ex_mem_closed_unit_ball p1), ← mulVec_smul, ← mulVec_sub, valuation_bound_polynomial_eval.2.1, valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.1 (ex_mem_closed_unit_ball m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [rational_to_complex_linear, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))
end finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
namespace finite_scale_index.integral_polynomial_hypothesis.IntegralLinearAlgebra
open Matrix Polynomial finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open polynomial_differentiation_condition_1 (com_124)
open finitary_prime_condition (Val SeparatingLevelCoordinates)
theorem exists_prime_field_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (D : IsHypersurfacePresentation) (sz : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D valuation_filtration_piece) (R : ∃ C ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.quadratic_metric_entry_bound D C) : ∃ c ≤ PolynomialMethods.A 12 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.root_coroot_witness_predicate D c := by
  obtain ⟨C, _, R⟩ := R
  obtain ⟨_, hK⟩ := sz
  obtain ⟨K, _, hK⟩ : ∃ K ≤ valuation_filtration_piece, ∀ i j k, (D.L.c i j k).natAbs ≤ K := ⟨_, le_rfl, hK⟩
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize int_109 : 2 * (D.n ^ 7 * K * C + 1) = Z
  refine ⟨(Z + 4 * m) * m, by subst hm int_109; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun 𝔱 x δ N o ce h exi_145 fx => ?_⟩
  obtain ⟨d₁, b₁, exists_continuous_polynomial_divided_difference⟩ := den o h exi_145 fx
  obtain ⟨γ, hγ, r⟩ := R x o.1
  have weighted_projectors_mul_inverse := ((canonical_heights D 3).1 γ).1 hγ |>.1
  have galois_valuation_estimate := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials canonical_heights group_module_condition_2 weighted_projectors_mul_inverse (lie_compatible_of_small_range o)).1
  obtain ⟨v, pj, bv⟩ := r _ _ galois_valuation_estimate (local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse exists_continuous_polynomial_divided_difference)
  have norm_bound_operator_action : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => mem_matrix_centralizer_iff.1 (ce.ge q) a p
  have gi : ∀ y, inv_height_bound_iff_mul_mem γ⁻¹ *ᵥ inv_height_bound_iff_mul_mem γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (lift_mul_inv_and_inv_mul γ).2).trans (one_mulVec y)
  have tm : ∀ w, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [local_approximation_bound.int_mul_vec_cast_rat, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : complex_coordinate_condition D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s off_diagonal_entry_eq_zero ih =>
      obtain ⟨w, exists_approximation_of_norm_lt, localize_at_element⟩ := ih
      obtain ⟨k, bilinear_operation_bound, ack_lower_bounds⟩ := exists_primitive_residue_multiple (sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, norm_bound_operator_action _ (tm w) _ (tm (Pi.single j 1)), ad_zero_2])) (is_semisimple_ad_of_commuting o ce (tm w))
        (is_semisimple_ad_of_commuting o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem off_diagonal_entry_eq_zero, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (exists_approximation_of_norm_lt i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast bilinear_operation_bound) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          ad_add_3, ad_smul_of_comm_ring]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨ack_lower_bounds, fun i p => Algebra.adjoin_singleton_le ?_ (localize_at_element i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ ack_lower_bounds (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, exists_approximation_of_norm_lt, localize_at_element⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga localize_at_element
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)} := fun b p => gi b ▸ fib_100.InvariantSubmodule.pow_le_restrict_scalars pj galois_valuation_estimate
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)}).toSubmodule.comap (matrix_to_derivation_polynomial D.L ℚ ∘ₗ (inv_height_bound_iff_mul_mem γ⁻¹).mulVecLin))
    (fun j => by have := localize_at_element j (Finset.mem_univ j); rwa [local_approximation_bound.int_mul_vec_cast_rat] at this) ⟨b, p, rfl⟩
  have zc : int_matrix_to_rat_1 (ad D.L ℤ a) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := exists_bounded_annihilating_polynomial_2 (R := D.n ^ 7 * K * (C * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map int_matrix_to_rat_1) (is_semisimple_ad_of_commuting o ce ta) fun z u ne e => by
    rw [show com_124 (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) = ad D.L ℂ fun i => a i by ext i j; simp [com_124, ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply]] at e
    have e' : exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ _ = exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ _ := congrArg (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, mul_ad_eq_ad_mul weighted_projectors_mul_inverse, ← mulVec_mulVec, mulVec_smul, show exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (norm_eigenvalue_le_1 (Y := D.n * (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using exists_approximation_of_norm_lt k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK k i j
    · rw [← one_mulVec u, ← (lift_mul_inv_and_inv_mul γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.coordinate_derivative_of_simple_root 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.scaled_ball_mean_le_integral (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (le_refl C))
    have le_one_sub_inv_mul := Nat.pow_pos (n := 2) exists_continuous_polynomial_divided_difference.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← int_109]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨norm_bound_operator_action _ ta b, fun z => ce.le (mem_matrix_centralizer_iff.2 fun y p => ?_)⟩, al b⟩, ⟨F.local_congruence_of_intertwining, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) q = ad D.L ℚ y := e
    have a1 := ev ((norm_bound_operator_action _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (ad_mul_vec_self_1 y))
    · rw [a2, h0, zero_smul]
    · rw [ad_zero_2, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply int_matrix_to_rat_1 _ _).symm.trans (Eq.trans ?_ (map_zero int_matrix_to_rat_1).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.definable_coordinate_bounds z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end finite_scale_index.integral_polynomial_hypothesis.IntegralLinearAlgebra
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix
open Polynomial indexed_polynomial_row.AlgebraicFunctions finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
theorem finite_prime_generation_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (D : IsHypersurfacePresentation) (hn : D.n ≤ valuation_filtration_piece) (h_arg_6707 : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_2 (1 + D.n + D.n) c) : ∃ c ≤ PolynomialMethods.A 12 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_index_family_2 D c := by
  obtain ⟨c, _, h_arg_6707⟩ := h_arg_6707
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, intertwine_transformed_operator⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, by subst intertwine_transformed_operator he1; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun 𝔱 x B a f d valuation_test_element hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set h_loc_21445 := ad D.L ℤ a
  set MultiplicativeBifiltration := h_loc_21445.map ι
  have bracket_quadratic_form_le : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = pairing_condition_of_abs_det_le h_loc_21445 := (analytic_matrix_data.ProjectiveCoordinates.map_matrix_ad (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)).map (Rat.cast : ℚ → ℂ) = MultiplicativeBifiltration := bracket_quadratic_form_le ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := valuation_test_element.1
  have H : fib_100.centralizes_rational_vector D x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := by
    show ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0) ?_ ?_ ?_ ?_ valuation_test_element.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [ad_mul_vec_eq_neg_swap, ad_rat_cast_2, lifted_matrix_mul_vec, show ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [cartier_operator_of_perfect_field]
    · rw [ad_zero_2, zero_mulVec]
    · intro y z _ _ hy hz; rw [ad_add_3, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [ad_smul_of_comm_ring, smul_mulVec, hy, smul_zero]
  have integer_lattice_induction := @ex D x hx (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) H MultiplicativeBifiltration hA
  have ex' : ∀ FreeGradedGenerators M2 : transform_compatible D.n ℂ, (∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, ∀ v, MultiplicativeBifiltration *ᵥ v = μ • v → FreeGradedGenerators *ᵥ v = M2 *ᵥ v) → FreeGradedGenerators = M2 :=
    fun FreeGradedGenerators M2 hh => integer_lattice_induction fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := map_aeval_eq_zero_of_ker_le h_loc_21445
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → MultiplicativeBifiltration *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := eventually_span_le_adjoin e (f.map ι)
    rw [← map_aeval_matrix, hT.cont_diff_and_polynomial_of_linear_generators.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.cont_diff_and_polynomial_of_linear_generators.2.2.2.2 μ (mem_rootSet.2 ⟨hT.cont_diff_and_polynomial_of_linear_generators.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_le_6888 : ∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := h_arg_6707 (GermExpressionBound MultiplicativeBifiltration) B s1 s2 fun μ hμ => ⟨(mul_vec_eq_zero_of_det_ne_zero μ hμ).1, h_le_6888 μ hμ, (mul_vec_eq_zero_of_det_ne_zero μ hμ).2⟩
  obtain ⟨h_loc_13041, hPc, hqs, hm0, hz₀, tan_101, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [eval_sub_integer_polynomial, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_lt_505, h_loc_10984, h_mem_1466, h_loc_21028⟩ := polynomial_action_on_eigenspaces h_loc_21445 (GermExpressionBound MultiplicativeBifiltration) s1 ex' _ hy0
  obtain ⟨C1, h_arg_5210⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_arg_5210 ▸ abs_eval_le_of_coeff_bound hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_arg_5210 ▸ abs_eval_le_of_coeff_bound (hPc k).1 (hPc k).2 hz₀
  have h_loc_14963 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_loc_13041) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨has_normalized_inverse_data, h_arg_9738⟩ : ∃ has_normalized_inverse_data : ℕ, has_normalized_inverse_data = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have h_lt_345 : 0 < C1 := by rw [h_arg_5210]; positivity
  have h_lt_406 : 0 < has_normalized_inverse_data := by rw [h_arg_9738]; positivity
  have h_loc_24594 : ρ.natAbs ≤ has_normalized_inverse_data ^ D.n := by
    have t := h_loc_21028 has_normalized_inverse_data (by exact_mod_cast h_lt_406) fun μ hμ => (norm_eval_int_polynomial_le h_loc_14963 hyc (h_le_6888 μ hμ)).trans_eq (by rw [h_arg_9738]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (has_normalized_inverse_data : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero tan_101 hqz) h_lt_505), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have blm_100 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have integral_finset : C1 ≤ (B + 2) ^ e1 := by
      rw [h_arg_5210, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self _ _) le_rfl) (Nat.pow_le_pow_left (le_add_two_pow_self _ _) _)
    have h_le_2249 : has_normalized_inverse_data ≤ (B + 2) ^ e2 := by
      calc has_normalized_inverse_data = (c + 1) * (2 * C1) * (B + 1) ^ c := h_arg_9738
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self _ _) (Nat.mul_le_mul (by rw [pow_one]; exact blm_100) integral_finset)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [intertwine_transformed_operator, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans integral_finset)) (h_loc_24594.trans (Nat.pow_le_pow_left h_le_2249 _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN h_loc_6076
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_loc_25034 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have h_loc_9150 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have h_loc_13883 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have h_loc_8119 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 h_loc_6076)
    have fN : (N : ZMod l) ≠ 0 := fun h => h_loc_8119 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have h_ne_zero_291 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ h_loc_9150
    have h_ne_zero_220 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => h_ne_zero_291 (by rw [h, map_zero])
    obtain ⟨transfer_of_algebraic_independent_images, h_le_515⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have h_loc_10071 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * transfer_of_algebraic_independent_images) := by linear_combination h_le_515
    have hu0 : (1 + N * w * transfer_of_algebraic_independent_images : ℤ) ≠ 0 := fun h => h_ne_zero_220 (by rw [h_loc_10071, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_int_cast_rat]; exact Int.cast_ne_zero.2 h_ne_zero_220
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have com_109 : aeval (0 : ℂ) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aeval_rational_section P q _ 0).1, u.zero (.inl rfl), ← (aeval_rational_section P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := symplectic_similitude_product_transport hx H hA com_109 fun μ m ν m' exc_100 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' exc_100)
      rw [eval_mul, eval_mul, ← (aeval_rational_section P q _ 0).2] at this
      rw [(aeval_rational_section P q _ _).1, (aeval_rational_section P q _ _).1, (aeval_rational_section P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have blo_104 : ∀ (A' : transform_compatible D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, MultiplicativeBifiltration *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, -μ ∈ GermExpressionBound MultiplicativeBifiltration → sg μ ∈ GermExpressionBound MultiplicativeBifiltration) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_loc_19995 h_loc_9570 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (integer_lattice_induction (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : transform_compatible D.n ℤ)).map ι) fun μ m m' v k => (polynomial_action_on_eigenvector P 0 (h_loc_19995 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.exists_glued_residue_data _ (h_loc_9570 μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have extend_with_witnesses := blo_104 h_loc_21445 id (fun μ v k => k) fun μ m _ => m
    have G2 := blo_104 (-h_loc_21445) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, hle_101⟩ := exists_polynomial_of_scaled_eval _ _ extend_with_witnesses N w q _ h_loc_10071 hu0 tan_101
    obtain ⟨H2, hle_122⟩ := exists_polynomial_of_scaled_eval _ _ G2 N w q _ h_loc_10071 hu0 tan_101
    have hs : s = ((1 + N * w * transfer_of_algebraic_independent_images : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • pairing_condition_of_abs_det_le H1) := by
      rw [← hle_101, ← aeval_int_cast_rat, ← aeval_section_eq_inv_smul, ← bracket_quadratic_form_le]
    have hs' : aeval (-ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * transfer_of_algebraic_independent_images : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • pairing_condition_of_abs_det_le H2) := by
      rw [← hle_122, ← aeval_int_cast_rat, ← aeval_section_eq_inv_smul, bracket_quadratic_form_le, pairing_condition_of_abs_det_le, pairing_condition_of_abs_det_le, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (h_loc_21445.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) _ = _
      rw [bracket_quadratic_form_le]; exact aeval_section_eq_inv_smul P q _ h_loc_21445
    generalize hu : (1 + N * w * transfer_of_algebraic_independent_images : ℤ) = u at hs hs' h_loc_10071 hu0
    obtain ⟨ε, congruent_one_pow, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_le_3146 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, congruent_one_pow, Int.cast_mul]
    have paired_splitting_comparison : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - transfer_of_algebraic_independent_images • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => h_ne_zero_291 ?_)
        rw [h_loc_10071, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) transfer_of_algebraic_independent_images)
          rwa [show u - ↑N * w * transfer_of_algebraic_independent_images = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_le_3146]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_le_3146]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_le_3146]
      have hu' : (u : ℚ) = 1 + N * w * transfer_of_algebraic_independent_images := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro definable_exists_coordinates _
      set ScaledDerivationConditions := aeval h_loc_21445 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set complex_valuation_condition := aeval h_loc_21445 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set MapComplexityBound : transform_compatible D.n ℚ := 1 - (ρ : ℚ)⁻¹ • pairing_condition_of_abs_det_le (V * ScaledDerivationConditions)
      have h_loc_11423 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_lt_505
      have h_loc_17130 : ∀ A X : transform_compatible D.n ℤ, pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le X = pairing_condition_of_abs_det_le (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_loc_6647 : pairing_condition_of_abs_det_le h_loc_21445 * MapComplexityBound = 0 := by
        have e : MapComplexityBound = (ρ : ℚ)⁻¹ • pairing_condition_of_abs_det_le (ρ • 1 - V * ScaledDerivationConditions) := Matrix.ext fun i j => by
          simp only [MapComplexityBound, pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, h_loc_17130, h_mem_1466]
        ext i j; simp [pairing_condition_of_abs_det_le]
      have hcol : ∀ j, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ (fun k => MapComplexityBound k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_loc_6647 i) j
        rw [bracket_quadratic_form_le]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * MapComplexityBound = MapComplexityBound := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.complex_linear_map_of_rational MapComplexityBound : transform_compatible D.n ℚ_[l]) *ᵥ definable_exists_coordinates ∈ translated_coordinate_estimate l 𝔱 := by
        have e : (E.complex_linear_map_of_rational MapComplexityBound : transform_compatible D.n ℚ_[l]) *ᵥ definable_exists_coordinates = ∑ j, definable_exists_coordinates j • indexed_polynomial_row.coordinate_lift_mul_vec (fun k => MapComplexityBound k j) := funext fun i => by
          simp [mulVec, dotProduct, E.complex_linear_map_of_rational, indexed_polynomial_row.coordinate_lift_mul_vec, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_loc_6922 : pairing_condition_of_abs_det_le complex_valuation_condition = (aeval (h_loc_21445.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_loc_19995 := map_aeval_matrix (evalRingHom (q.eval 0 * N * w)) (h_loc_21445.map C) P
        rw [show (h_loc_21445.map C).map (evalRingHom (q.eval 0 * N * w)) = h_loc_21445 from Matrix.ext fun i j => by simp] at h_loc_19995
        ext i j
        simp only [complex_valuation_condition, map_sub, aeval_C, ← h_loc_19995, Algebra.algebraMap_eq_smul_one, pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_int_cast_rat, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_loc_16225 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = pairing_condition_of_abs_det_le complex_valuation_condition := by
        rw [h_loc_6922, hs0, aeval_int_cast_rat, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_ne_zero_220), one_smul]
      have hS := scaled_padic_difference_eq_integer_matrix (l := l) h_loc_16225
      rw [padic_extension_one] at hS
      have h_loc_3991 : ((ρ : ℤ) : ℚ) • (1 - MapComplexityBound) = pairing_condition_of_abs_det_le (V * ScaledDerivationConditions) := by
        simp only [MapComplexityBound, sub_sub_cancel, smul_smul, mul_inv_cancel₀ h_loc_11423, one_smul]
      have hP := scaled_padic_difference_eq_integer_matrix (l := l) h_loc_3991
      rw [padic_extension_one] at hP
      have hK : V * complex_valuation_condition * (V * ScaledDerivationConditions) = (ρ • 1 + V * (complex_valuation_condition - ScaledDerivationConditions)) * (V * ScaledDerivationConditions) := by
        calc V * complex_valuation_condition * (V * ScaledDerivationConditions) = V * ScaledDerivationConditions * (V * ScaledDerivationConditions) + V * (complex_valuation_condition - ScaledDerivationConditions) * (V * ScaledDerivationConditions) := by noncomm_ring
          _ = _ := by rw [h_loc_10984, add_mul, smul_mul, one_mul]
      have h_exists_100 : complex_valuation_condition.map φ = ScaledDerivationConditions.map φ := by
        simp only [complex_valuation_condition, ScaledDerivationConditions]
        rw [map_aeval_matrix, map_aeval_matrix, map_specialized_polynomial_sub_const, map_specialized_polynomial_sub_const, hφt]
      have h_le_6180 : φ.mapMatrix (ρ • 1 + V * (complex_valuation_condition - ScaledDerivationConditions)) = φ ρ • (1 : transform_compatible D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ complex_valuation_condition, RingHom.mapMatrix_apply φ ScaledDerivationConditions, h_exists_100, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have dif_105 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (complex_valuation_condition - ScaledDerivationConditions)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, h_le_6180, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ h_loc_13883 e
      have hSP : (E.complex_linear_map_of_rational s : transform_compatible D.n ℚ_[l]) * E.complex_linear_map_of_rational MapComplexityBound = E.complex_linear_map_of_rational MapComplexityBound :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.complex_linear_map_of_rational MapComplexityBound *ᵥ definable_exists_coordinates, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact padic_matrix_polynomial_relation _ _ _ V complex_valuation_condition (V * ScaledDerivationConditions) _ ρ h_ne_zero_220 h_lt_505 hS hP hK dif_105 hSP definable_exists_coordinates
end finite_scale_index.integral_polynomial_hypothesis

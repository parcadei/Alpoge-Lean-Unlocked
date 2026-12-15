import P.SeparatingCoordinatesSmul_M07073

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
open Matrix finite_scale_index.L finite_scale_index.LT finite_scale_index.LT.A.K finite_scale_index.indexed_polynomial_row.R finite_scale_index.finitary_prime_condition Polynomial
open Algebra (adjoin)
open polynomial_differentiation_condition_1 (com_124)
open indexed_polynomial_row.AlgebraicFunctions (weighted_norm_bound)
variable {D : IsHypersurfacePresentation} {x : complex_coordinate_condition D.n ℝ} {η : transform_compatible D.n ℚ} {V : RootCorootAxioms D.n}

theorem complexify_nat_smul_1 {n : ℕ} (N : ℕ) (A : transform_compatible n ℚ) : com_124 ((N : ℚ) • A) = (N : ℂ) • com_124 A := Matrix.ext fun _ _ => by simp [com_124]
theorem exists_monic_annihilator_of_commute (hx : x ∈ D.X) (h : SurjectiveParabolicLieEndomorphism D.L η) (c : Commute (exists_positive_trace_ratio η) (ad D.L ℝ x)) (u : η.det ≠ 0) : ideal_tuple_condition (com_124 η) ∧ ∀ N : ℕ,
    IsIntegral ℤ ((N : ℚ) • η) → ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ D.n ∧ aeval ((N : ℚ) • η) f = 0 ∧
      (f.map (algebraMap ℤ ℂ)).Separable ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ N := by
  obtain ⟨d, s⟩ : ideal_tuple_condition (com_124 η) ∧ ∀ μ ∈ spectrum ℂ (com_124 η), ‖μ‖ = 1 := indexed_polynomial_row.AlgebraicFunctions.complex_matrix_eq_map_real_1 η ▸ symplectic_similitude_product_transport (fiber_matrix_pos_def (mem_homogeneous_system_1 hx)) (by
    have := congrArg exists_positive_trace_ratio (h.scaled_mul_mem_filtration (mul_nonsing_inv η u.isUnit))
    rw [matrix_transform_mul_1, matrix_transform_mul_1, show exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ) = scaled_mul_mem_filtration D.L ℝ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
    rw [finite_type_of_open_fiber_point, mul_neg, neg_mul, mul_assoc, mul_assoc, affine_map_intertwines, ← ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq,
      ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * _)) this)
  refine ⟨d, fun N i => ((exists_separable_integral_annihilator (complexify_nat_smul_1 N η ▸ d.reindex_bounded_family (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _))).2 i).imp
    fun f a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, fun z t => ?_⟩⟩
  obtain ⟨w, wei_121, p, χ, q⟩ := exists_common_eigenvector ((Commute.refl (com_124 η)).smul_left (N : ℂ)) (complexify_nat_smul_1 N η ▸ a.2.2.2.2 z t)
  rw [smul_mulVec, q, smul_smul] at p
  rw [← smul_left_injective ℂ wei_121 p, norm_mul, s χ (mem_spec_iff.2 ⟨w, wei_121, q⟩), mul_one, Complex.norm_natCast]

theorem clear_denominators_of_polynomial_relation (scaled_matrix_product_expansion : valuation_condition_over_number_fields_1) : integer_kernel_valuation_condition := by
  classical
  intro D
  obtain ⟨-, E, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := scaled_matrix_product_expansion D
  choose y frame_residual hy using fun p : E × Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 ((finite_prime_condition_of_max_valuation_diff _ p.1.2).1 p.2.1 p.2.2)).exists_integral_multiple
  obtain ⟨c, hc⟩ := weighted_norm_bound.le (f := fun T => (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n))
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply weighted_norm_bound.add | apply weighted_norm_bound.mul | apply weighted_norm_bound.pow)
  replace hc : ∀ T, (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ c := fun T => by
    exact_mod_cast hc T T (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)
  refine ⟨c, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := exists_monic_annihilator_of_commute hx h k u
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := van_200 f1 f2 lie_bracket_matrix_intertwine bracket_eq_zero_of_fixed
  refine ⟨(exists_separable_integral_annihilator dg).1, (∏ p, y p).natAbs * (N ^ D.n * d), mul_pos (Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => frame_residual p))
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
  · obtain ⟨t, s⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem y (Finset.mem_univ (⟨ε, r⟩, i, j)))
    rw [Matrix.smul_apply, ← Int.cast_natCast, s, Int.cast_smul_eq_zsmul, mul_comm, mul_smul]
    exact abs_le_one_of_is_integral ((hy (⟨ε, r⟩, i, j)).zsmul t)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • com_124 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, map_apply, Matrix.smul_apply, smul_eq_mul, com_124] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := sum_imaginary_smul_eq (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this

end finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix

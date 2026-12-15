import P.PolynomialSizeBounds_M82975
import P.EventuallyNormSubFderivLeSecondVariabl_M98716
set_option autoImplicit false

namespace SmoothHypersurfaces_1
open NumberField Module SmoothHypersurfaces_1.NumberFieldPolynomials_5

theorem polynomial_relation_of_dedekind_hypotheses : polynomial_size_local_condition → adapted_derivation_basis → dedekind_extension_property → dedekind_arithmetic_condition_35 → polynomial_relation_condition_1 := by
  intro rel_index_eq_map_mul_ker pulled_back_operator_condition total_degree_aeval_le_sq ta n r
  obtain ⟨c, hc⟩ := pulled_back_operator_condition n r
  refine ⟨2 * c * r * r, fun K L _ _ _ _ _ exists_independent_descent g b N B hr exi_122 is_compatible_lie_extension co hO => ?_⟩
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  have := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨γ, hγ⟩ := hc K L g hr
  have k := fun z i j => hγ (fun l => Algebra.trace K L (z * (g⁻¹).val i l)) j
  simp only [trdeg_of_surjective_eval_with_relation, trdeg_quotient_ker_of_independent_vars, Algebra.trace_trace] at k
  have has_deriv_at_linear_exp_action : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ l j, (discr K : L) * algebraMap K L (γ.val l j) ∈ O := fun O o l j => by
    obtain ⟨e, he⟩ := eventually_norm_sub_fderiv_le_second_variable fun m => (rel_index_eq_map_mul_ker.1 L N (g.val l m) is_compatible_lie_extension).1 fun O o => (hO O o l m).1
    have a := is_integral_map_int (algebraMap K L) (total_degree_aeval_le_sq K ((N : K) ^ e * γ.val l j) fun w hw => by
      have q := (hγ (Pi.single l (w * (N : K) ^ e)) j).1 fun m => by
        rw [real_bound_of_theta_relations (algebraMap K L) l _ fun l => g.val l m, map_mul, map_pow, map_natCast, mul_assoc]
        exact (is_integral_map_int _ hw).mul (he m)
      exact q.imp fun t u => (congrArg _ ((mul_assoc _ _ _).symm.trans (real_bound_of_theta_relations (RingHom.id K) l _ fun l => γ.val l j).symm)).trans u).1
    rw [map_mul, map_mul, map_pow, map_natCast, map_intCast, mul_left_comm] at a
    exact (rel_index_eq_map_mul_ker.1 L N _ is_compatible_lie_extension).2 ⟨e, a⟩ O o
  obtain ⟨γ', h'⟩ := scalar_of_preserves_annihilator (L := L) γ (s := ((finrank ℚ L * N : ℕ) : K) * ((discr K : K) * b)) (mul_ne_zero (Nat.cast_ne_zero.2 (mul_pos finrank_pos is_compatible_lie_extension).ne')
    (mul_ne_zero (Int.cast_ne_zero.2 (discr_ne_zero K)) (Nat.cast_ne_zero.2 exi_122.ne')))
  refine ⟨γ', fun i j => ?_⟩
  rw [h', map_mul, map_mul, map_natCast, map_natCast, map_intCast, mul_assoc ((finrank ℚ L * N : ℕ) : L), mul_assoc (discr K : L)]
  refine ⟨(total_degree_aeval_le_sq L _ fun z hz => ?_).2 N exists_independent_descent fun O o => ?_, fun e => size e _ hr (ta L _ _ (fun z A hz => ?_) e)⟩
  · rw [← mul_assoc, ← mul_assoc]
    refine (k _ i j).1 fun m => IsIntegral.sum _ fun σ _ => is_integral_map_int (σ : L →+* L) ?_
    rw [mul_assoc]
    exact (hz.mul (is_integral_int_cast_1 _)).mul (co σ.symm i m).1
  · rw [mul_left_comm, Matrix.mul_apply, Finset.mul_sum]
    refine mul_mem (natCast_mem O b) (sum_mem fun l _ => ?_)
    rw [mul_left_comm]
    exact mul_mem (hO O o i l).2 (has_deriv_at_linear_exp_action O o l j)
  · exact ((k z i j).2 _ fun e m => embedding_norm_bound_of_galois_bounds hr hz (fun σ => (co σ.symm i m).2) e).trans_eq (by ring)
end SmoothHypersurfaces_1

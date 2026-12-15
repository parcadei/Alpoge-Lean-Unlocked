import P.ExistsNonzeroMinorAndLargerVanish_M22440

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.PolynomialMatrixFunctions
open Matrix Polynomial int_102 polynomial_differentiation_condition_1.A
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over BoundedCentralizerWitness Pair)
theorem prime_power_move_estimate : polynomial_support_condition_2 := fun _ m => ⟨0, fun D ρ ψ a z y t e X q _ R valuation_bound_weighted_family => by
  obtain ⟨p, a0, chart_linear_comp_eq_transition⟩ := R.pair
  have hy := R.cut.2.1
  let φ := (complex_of_rooted_direction_system.restrictScalars ℚ).comp (rational_matrix_to_real_1 (m := m))
  obtain ⟨s, P, sc, ⟨l₁, h₁⟩, s1, hs⟩ := polynomial_growth_and_local_extension (α := complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over a)) p.cm.2.2.2.1 (minpoly.monic (Algebra.IsIntegral.isIntegral a))
    ((aeval_algHom_apply φ a _).trans (by rw [minpoly.aeval, map_zero]))
  have α0 : complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over a) ≠ 0 := fun h => a0 (rational_matrix_to_real_injective (valuation_estimate_injective (h.trans (map_zero φ).symm)))
  have hs' : ∀ l ∈ s, IsScaledOrthogonalProjection (complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over a)) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0 := fun l h => ⟨(hs l h).1, (hs l h).2.1, fun i0 => α0 (by
    have c0 : l.re ≠ 0 := fun tendsto_inv_pow_at_top_zero => α0 ((hs l h).2.2.1 (Complex.ext tendsto_inv_pow_at_top_zero i0))
    have : P l = 0 := Matrix.ext fun i j => Complex.ext
      (congrFun (eigenvector_eq_zero p chart_linear_comp_eq_transition c0 (v := fun i => (P l i j).re) (funext fun i => by
        simpa [complex_of_rooted_direction_system, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.re (congrFun₂ (hs l h).1.1 i j))) i)
      (congrFun (eigenvector_eq_zero p chart_linear_comp_eq_transition c0 (v := fun i => (P l i j).im) (funext fun i => by
        simpa [complex_of_rooted_direction_system, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.im (congrFun₂ (hs l h).1.1 i j))) i)
    rw [← mul_one (complex_of_rooted_direction_system _), ← s1, Finset.sum_eq_zero fun l' h' => ?_, mul_zero]
    obtain ⟨σ, rfl⟩ := (hs l h).2.2.2 l' h'
    rw [← ((hs l h).1.map σ (map_lifted_matrix σ a)).eq (hs _ h').1, this, Matrix.map_zero _ (map_zero σ)])⟩
  by_cases d : ∀ l ∈ s, (complex_of_rooted_direction_system (real_coordinate_matrix_1 ρ z y) * (P l * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e 0)))).trace = (complex_of_rooted_direction_system (real_coordinate_matrix_1 ρ z y) * (P l * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e 1)))).trace
  · obtain ⟨u, hu, -⟩ := mk s1 hs' (ε := fun _ => Complex.I) fun _ _ => Complex.I_mul_I
    refine ⟨fun _ => u, fun _ => hu, fun h e' x H _ => .inl ⟨rfl, fun b k => ?_⟩⟩
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ a).le k
    have c : ∀ i, ((bifiltration_and_deriv_compatibility_of_over (aeval a Q) * bifiltration_and_deriv_compatibility_of_over (e' i) * real_coordinate_matrix_1 ρ z x).trace : ℂ) =
        ∑ l ∈ s, (Q.map (algebraMap ℚ ℂ)).eval l * (complex_of_rooted_direction_system (real_coordinate_matrix_1 ρ z y) * (P l * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i)))).trace := fun i => by
      obtain ⟨-, rfl, A, l, w⟩ := H i
      have n : Commute A (bifiltration_and_deriv_compatibility_of_over (aeval a Q)) := by
        rw [rational_transform_eq, ← aeval_algHom_apply]
        exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℚ _) l.2.1
      have : bifiltration_and_deriv_compatibility_of_over (aeval a Q) * bifiltration_and_deriv_compatibility_of_over (e' i) * real_coordinate_matrix_1 ρ z (h i *ᵥ y) = A * (bifiltration_and_deriv_compatibility_of_over (aeval a Q) * bifiltration_and_deriv_compatibility_of_over (e i) * real_coordinate_matrix_1 ρ z y) * A⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, n.eq, mul_assoc _ A, ← w, ← mul_assoc, mul_assoc _ A, coordinate_matrix_intertwines p l, ← mul_assoc, mul_assoc _ A,
          (lift_inverse p l).2.1, mul_one]
      rw [this, trace_mul_cycle, (lift_inverse p l).1, one_mul, trace_mul_comm]
      rw [show ∀ M : transform_compatible m ℝ, (M.trace : ℂ) = (complex_of_rooted_direction_system M).trace from AddMonoidHom.map_trace (algebraMap ℝ ℂ), map_mul, map_mul, show complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (aeval a Q)) = _ from (aeval_algHom_apply φ a Q).symm, ← aeval_map_algebraMap ℂ,
        ← mul_one (aeval _ _), ← s1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, trace_sum]
      exact Finset.sum_congr rfl fun l k => by
        rw [show φ a = complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over a) from rfl, ev (hs l k).1.1, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    change (rational_matrix_to_real_1 (aeval a Q * _) * _).trace = 0
    rw [map_mul, map_sub, mul_sub, sub_mul, trace_sub, sub_eq_zero]
    exact Complex.ofReal_injective ((c 0).trans ((Finset.sum_congr rfl fun l k => by rw [d l k]).trans (c 1).symm))
  push Not at d
  obtain ⟨l₀, h₀, d⟩ := d
  choose! ε e1 e2 using fun i l => addition_formula_derivatives p hy R.cut.2.2.2 valuation_bound_weighted_family s1 (fun l h => ⟨(hs l h).1, (hs l h).2.2.2⟩) (l := l) h₀
    (Fin.forall_fin_two.2 ⟨d, d.symm⟩) i
  choose u hu wed_100 using fun i => mk s1 hs' (e1 i)
  refine ⟨fun i => u (i + 1), fun i => hu _, fun h e' x H k => .inr ?_⟩
  choose g hx A l w using H
  have W : ∀ i, ∀ l ∈ s, 0 < l.im → ∃ w, w ≠ 0 ∧ complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over a) *ᵥ w = l • w ∧ complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e' i)) *ᵥ w = w ∧ complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e' (i + 1))) *ᵥ w = 0 ∧
      complex_of_rooted_direction_system (real_coordinate_matrix_1 ρ z x - u i) *ᵥ w = 0 := fun i c cs ci => by
    have n := (finite_family_of_mem_centralizer (g (i + 1))).1.1
    obtain ⟨B, b, b'⟩ := trace_span_of_paired_scalars p hy (bounded_centralizer_mul_mem (bounded_centralizer_inv (g (i + 1))) (g i)) (by
      rw [← mulVec_mulVec, hx, ← hx (i + 1), mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec])
    obtain ⟨v, v0, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := e2 i c cs _ b' (Commute.map b.2.1 complex_of_rooted_direction_system)
    have l' := lift_mul_1 (l (i + 1)) b
    rw [mul_nonsing_inv_cancel_left _ _ n] at l'
    have mv : ∀ X Y, X * (A (i + 1) * B) = A (i + 1) * B * Y → complex_of_rooted_direction_system X *ᵥ complex_of_rooted_direction_system (A (i + 1) * B) *ᵥ v = complex_of_rooted_direction_system (A (i + 1) * B) *ᵥ complex_of_rooted_direction_system Y *ᵥ v :=
      fun X Y h => by rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, h, map_mul]
    obtain ⟨ist_101, ite_101, -⟩ := lift_inverse p (l i)
    have exists_uniform_adjoint_residual_bound : ∀ X Y, A i * X = Y * A i → A (i + 1) * B * X = Y * (A (i + 1) * B) →
        (A i)⁻¹ * (A (i + 1) * B) * X = X * ((A i)⁻¹ * (A (i + 1) * B)) := fun X Y f f' => (bounded_doubled_coordinates p (l i)).mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, ite_101, one_mul, ← mul_assoc (A i), f, mul_assoc Y, ← mul_assoc (A i), ite_101, one_mul, f'])
    have ce := commute_of_mem_adjoin (complex_linear_part_basis p i) (mem_adjoin_of_commutes R.congruent_up_to_unit_transfer (exists_uniform_adjoint_residual_bound _ _ (l i).2.1 l'.2.1) fun x => exists_uniform_adjoint_residual_bound _ _ ((l i).2.2 x) (l'.2.2 x))
    have a1 : complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over a) *ᵥ complex_of_rooted_direction_system (A (i + 1) * B) *ᵥ v = c • complex_of_rooted_direction_system (A (i + 1) * B) *ᵥ v := by rw [mv _ _ l'.2.1.symm, v1, mulVec_smul]
    refine ⟨_, fun z => v0 (mulVec_injective_iff_isUnit.2 ((bounded_doubled_coordinates p l').map complex_of_rooted_direction_system) (z.trans (mulVec_zero _).symm)), a1, ?_, ?_, ?_⟩
    · rw [mv _ (bifiltration_and_deriv_compatibility_of_over (e i)), v2]
      rw [← one_mul (A (i + 1) * B), ← ite_101, mul_assoc (A i), ← mul_assoc, w, mul_assoc, ce, mul_assoc (A i)]
    · rw [mulVec_mulVec, ← map_mul, ← mul_assoc, w, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, le_mul_pow_succ_of_div_le, mulVec_zero]
    · rw [map_sub, sub_mulVec, wed_100 i c cs ci _ a1, mv _ _ (hx i ▸ (coordinate_matrix_intertwines p l' y).symm), v3, mulVec_smul, sub_self]
  have C := fun i => lie_102 (s := s) fun c cs => (hs' c cs).2.2.lt_or_gt.elim (fun ci => by
    obtain ⟨w, wei_121, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := W i _ (hs' c cs).2.1 (by simpa using ci)
    exact ⟨star w, star_ne_zero.2 wei_121, by rw [matrix_product_mem_real_extension, tez_100]; simp, by rw [matrix_product_mem_real_extension, twm_100], by rw [matrix_product_mem_real_extension, analytic_tensor_entry, star_zero],
      by rw [matrix_product_mem_real_extension, invariant_period_coefficient, star_zero]⟩) (W i c cs)
  simp only [← map_mul, rational_transform_eq, sc] at C
  simp only [← rational_transform_eq, (rank_preserved_under_extension _).1] at C
  have r1 : ∀ i, (e' i).rank = (e i).rank := fun i => by rw [← (rank_preserved_under_extension _).2, exi_111 (bounded_doubled_coordinates p (l i)) (w i), (rank_preserved_under_extension _).2]
  have r2 : (e' 0 * e' 1).rank = (e' 1 * e' 0).rank := by
    rw [← (rank_preserved_under_extension _).2, ← (rank_preserved_under_extension (e' 1 * _)).2, ← rank_transpose, rational_transform_eq, rational_transform_eq, map_mul, map_mul]
    exact exi_111 (is_unit_of_extended_map p) (by rw [transpose_mul, mul_assoc, ← rational_transform_eq, ← rational_transform_eq, exists_spanning_families_of_power_bound p (l 0) (w 0), ← mul_assoc, exists_spanning_families_of_power_bound p (l 1) (w 1), mul_assoc])
  refine ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right (sc ▸ Finset.card_pos.2 ⟨_, h₁⟩)) (C 0).1, fun i v v1 v2 => ?_⟩
  have k' : (e' 1).rank ≤ (e' 0 * e' 1).rank + (minpoly ℚ a).natDegree := by rwa [r1, ← p.cross.1, ← r1, r2]
  have := (C i).2 (by fin_cases i; exacts [k, k']) (fun i => v i) (by rw [complex_cast_mul_vec_3, v1]) (by rw [complex_cast_mul_vec_3, v2]; rfl)
  rw [complex_cast_mul_vec_3, sub_mulVec] at this
  show _ = u (i + 1 + 1) *ᵥ v
  rw [show i + 1 + 1 = i by fin_cases i <;> rfl]
  exact sub_eq_zero.1 (funext fun j => Complex.ofReal_injective (congrFun this j))⟩
end finite_scale_index.is_adjoint_weight_basis.PolynomialMatrixFunctions

import P.BihomogeneousAtlasHypotheses_M32477
import P.ContDiffAtSmulFderivApply_M45682
set_option autoImplicit false

namespace ProjectiveVarieties_1.D
open MvPolynomial SmoothHypersurfaces_1.ValuedSubfield Matrix
attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials

theorem finite_valuation_condition_of_atlas : BihomogeneousAtlasHypotheses → scalar_of_scalar_pow_and_congruent_one → mapped_matrix_eq_smul_of_quotient_pow_eq_one := by
  intro o residue_approximation_of_discrete_norm s N n d a b K Ω _ _ _ _ _ T F F' g O σ e a0 f f' eg hT I definable_eq ord
  have := IsAlgClosure.isAlgClosed (R := K) (K := Ω)
  have := continuous_polynomial_bound.is_algebraic_of_mem_adjoin_1 O
  have up : ∀ G : matrix_coordinate_polynomial s N K, matrix_polynomial_grid_condition n d a b T G → ∃ (u : Kˣ) (p : GL (Fin N) Ω), exists_map_of_cone_preserving σ p = p ∧ matrix_polynomial_degree_bound d (C (algebraMap K Ω u) * matrix_action_on_polynomial p.val (map (algebraMap K Ω) G)) ∧
      valuation_polynomial_bounds n d a b O (C (algebraMap K Ω u) * matrix_action_on_polynomial p.val (map (algebraMap K Ω) G)) := fun G k => by
    obtain ⟨u, γ, q⟩ := k.2 (O.comap (algebraMap K Ω)) hT
    have m := (((o.finite_field_condition_2 s N n d a b K _).1 (((o.finite_field_condition_2 s N n d a b K G).1 k.1).1 γ).1).2.1 u).1.multiadditive_extension
    have e1 : map (algebraMap K Ω) (C (u : K) * matrix_action_on_polynomial γ.val G) = C (algebraMap K Ω u) * matrix_action_on_polynomial (GeneralLinearGroup.map (algebraMap K Ω) γ).val (map (algebraMap K Ω) G) := by
      rw [map_mul, map_C, ((o.matrix_action_on_polynomial s N K G).2.2.2.2.2.1 Ω (algebraMap K Ω)).1]
      rfl
    refine ⟨u, GeneralLinearGroup.map (algebraMap K Ω) γ, Units.ext (Matrix.ext fun i j => σ.commutes _), ?_⟩
    rw [← e1]
    exact ⟨((o.matrix_action_on_polynomial s N K _).2.2.2.2.2.1 Ω (algebraMap K Ω)).2.2.2.2 d m, ((o.field_valuation_condition s N n d a b K _ _ m).2.2 q).2.2 Ω O rfl⟩
  obtain ⟨u, p, sp, m, q⟩ := up F f
  obtain ⟨u', p', h_exists_141, m', q'⟩ := up F' f'
  have padic_field_derivation : 0 < (s + 1) * d := Nat.mul_pos s.succ_pos f.1.pos
  obtain ⟨l, number_field_log_bound⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (u' / u)) padic_field_derivation
  have analytic_at_of_local_condition : l ≠ 0 := ne_zero_pow padic_field_derivation.ne' (number_field_log_bound.trans_ne ((_root_.map_ne_zero _).2 (div_ne_zero u'.ne_zero u.ne_zero)))
  obtain ⟨h, h1, h2⟩ := continuous_polynomial_bound.cont_diff_at_smul_fderiv_apply (p⁻¹ * g * p') analytic_at_of_local_condition
  refine continuous_polynomial_bound.exists_quartic_duplication_matrix (fun A c => residue_approximation_of_discrete_norm N e Ω O A c definable_eq) I analytic_at_of_local_condition padic_field_derivation.ne' number_field_log_bound sp h_exists_141 h1 h2 ((o.integral_valuation_condition_7 s N n d a b Ω O _ 1 h a0 f.1.pos m q ?_).2 rfl) ord
  rw [Units.val_one, map_one, one_mul, h1, ((o.matrix_action_on_polynomial s N Ω _).2.2.2.1 d m).2.1, (o.matrix_action_on_polynomial s N Ω _).2.2.1, (o.matrix_action_on_polynomial s N Ω _).2.1, ← Units.val_mul, mul_assoc p⁻¹, mul_inv_cancel_left,
    Units.val_mul, ← (o.matrix_action_on_polynomial s N Ω _).2.1, ← eg, ← mul_assoc, ← map_mul, number_field_log_bound, ← map_mul, div_mul_cancel₀ _ u.ne_zero]
  exact ((o.field_valuation_condition s N n d a b Ω O _ m').2.2 q').1

end ProjectiveVarieties_1.D

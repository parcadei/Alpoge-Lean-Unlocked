module
public import P.MemWeightFiltrationMono_M01690
public import Q.NormKroneckerEqMul_M85062
public import Q.AdditionFormulaDerivatives_M63779
import P.HomogeneousEliminationData_M34780

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

theorem exists_uniform_place_bound : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ),
      r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ joint_weight_filtration p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := MultivariatePolynomial_2.exists_uniform_place_bound 2 3
  refine ⟨c + 2, fun l => (hc l).imp fun m hm p _ K _ _ _ r T hr hT => ?_⟩
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨P, hP⟩ :=
    hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (PolynomialIdentities_1.matrix_triple (WittVector p K))
  obtain ⟨Q, rfl⟩ := PolynomialIdentities_1.scaled_pair_sum_move_iff hP.supp
  refine ⟨Q, fun h0 => hP.ne (by simp [h0]), mem_joint_weight_filtration_iff.2 ⟨fun i => mem_iff_support_weight_le.2 fun a ha => ?_,
    fun v e he torsion_points_modular_matrix_property => mem_iff_derivative_eval_bounds.2 fun I a ha => ?_⟩⟩
  ·
    have height_linear_forms_le := hP.up 0 i
    rw [show PolynomialIdentities_1.matrix_triple (WittVector p K) 0 = 1 from rfl, MultivariatePolynomial_2.one_matrix_action, MultivariatePolynomial_2.eval_elimination_coordinate] at height_linear_forms_le
    have hinj : Function.Injective fun w : RelationTerm (exponent_vector 2 (m + 1)) => w.1 := Subtype.val_injective
    have hw := (Nat.cast_le (α := ℝ)).2
      (height_linear_forms_le _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha))
    push_cast at hw
    rw [PolynomialIdentities_1.weighted_exponent_sum, div_le_iff₀ projection_intertwines_matrix]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg T) projection_intertwines_matrix.le]
  ·
    have hx := PolynomialIdentities_1.ternary_coeff_of_prime_not_dvd hP v (Nat.not_dvd_of_pos_of_lt he (torsion_points_modular_matrix_property.trans_lt hr)) I ha
    have hx' := (Nat.cast_le (α := ℝ)).2 (tsub_le_iff_right.1 (tsub_le_iff_right.1 hx))
    push_cast at hx'
    have hc0 : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg T) projection_intertwines_matrix.le)
        (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    have hwt : ((e : ℝ) + m + 1) * ((PolynomialIdentities_1.wt p I : ℝ) / (p : ℝ) ^ m) * (p : ℝ) ^ m =
        ((e : ℝ) + m + 1) * (PolynomialIdentities_1.wt p I : ℝ) := by field_simp
    rw [Set.mem_ofPred_eq, PolynomialIdentities_1.weight_eq_head_add_sum, le_div_iff₀ projection_intertwines_matrix]
    push_cast
    nlinarith

end Ari_102.Pri_101.PolynomialElimination_2

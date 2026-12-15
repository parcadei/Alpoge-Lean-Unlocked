import P.ExistsBoundedRadicalCertificate_M02337
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1.centralizes_rational_vector
namespace coordinate_field
variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {U U' V V' W W' : Module.End ℂ S}

theorem lift_unique_of_jacobian (h : SplitLieQuotient U V) (h' : SplitLieQuotient U V') : V = V' :=
  LinearMap.ext fun v => ext_inner_left ℂ fun u => (h u v).symm.trans (h' u v)

theorem add (h : SplitLieQuotient U U') (h' : SplitLieQuotient V V') : SplitLieQuotient (U + V) (U' + V') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h, h']

theorem fg_adjoin_and_is_transcendence_basis (h : SplitLieQuotient U U') (h' : SplitLieQuotient V V') : SplitLieQuotient (U - V) (U' - V') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h, h']

theorem smul (a : ℂ) (h : SplitLieQuotient U U') : SplitLieQuotient (a • U) (starRingEnd ℂ a • U') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, h]

theorem mul (h : SplitLieQuotient U U') (h' : SplitLieQuotient V V') : SplitLieQuotient (U * V) (V' * U') := fun u v => (h (V u) v).trans (h' u (U' v))

theorem exists_integral_commutator_expansion (h : SplitLieQuotient U U') (h' : SplitLieQuotient V V') (h'' : SplitLieQuotient W W') (e : U * V - V * U = W) : V' * U' - U' * V' = W' :=
  lift_unique_of_jacobian (e ▸ fg_adjoin_and_is_transcendence_basis (mul h h') (mul h' h)) h''

theorem commute_local_parameter_pow (h : SplitLieQuotient U U') (h' : SplitLieQuotient V V') (c : Commute U V) : Commute U' V' :=
  lift_unique_of_jacobian (mul h' h) (c.eq ▸ mul h h')

theorem exists_bounded_radical_certificate (h : SplitLieQuotient U U') (u : S) : ((‖U u‖ ^ 2 : ℝ) : ℂ) = ⟪u, (U' * U) u⟫_ℂ := by
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U u)).symm.trans (h u (U u))

theorem exists_invertible_matrix_of_composition (h : SplitLieQuotient U U') (c : Commute U U') (u : S) : ‖U' u‖ = ‖U u‖ := by
  have e := exists_bounded_radical_certificate h.symm u
  rw [c.eq, ← exists_bounded_radical_certificate h u, Complex.ofReal_inj] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

theorem weighted_sum_on_count_fibre (h : SplitLieQuotient U U') (e : U * U' + U' * U = 1) (u : S) : ‖U u‖ ≤ ‖u‖ ∧ ‖U' u‖ ≤ ‖u‖ := by
  have a : ‖U' u‖ ^ 2 + ‖U u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_add, exists_bounded_radical_certificate h u, exists_bounded_radical_certificate h.symm u, ← inner_add_right, ← LinearMap.add_apply, e, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U' u‖]) (norm_nonneg u) |>.2, abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U u‖]) (norm_nonneg u) |>.2⟩

theorem aev_100 (m : GeneratedDegreeBound n →ₐ[ℂ] Module.End ℂ S) (i : Fin n) (h : ∀ j, U * m (X j) - m (X j) * U = if i = j then 1 else 0) (g : GeneratedDegreeBound n) :
    U * m g - m g * U = m (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, algHom_C, Algebra.commutes, sub_self]
  | add p q hp hq => rw [map_add, map_add, map_add, ← hp, ← hq]; noncomm_ring
  | mul_X p j hp =>
    have e : m (pderiv i (X j)) = U * m (X j) - m (X j) * U := by
      rw [h]
      split_ifs with q
      · rw [q, pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne (Ne.symm q), map_zero]
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, ← hp, e]
    noncomm_ring

theorem adjoint_commutator_estimate (m : GeneratedDegreeBound n →ₐ[ℂ] Module.End ℂ S) (h : ∀ j, Commute U (m (X j))) (g : GeneratedDegreeBound n) : Commute U (m g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [algHom_C]; exact (Algebra.commutes a U).symm
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul_right (h j)
end coordinate_field

open coordinate_field in
theorem continuous_differential_of_hypotheses_1 : EquivariantRadialContraction := by
  intro n S _ _ M
  have ad := M.alg.adj
  have map_tensor_action_1 := M.map_mem_of_mem_adjoin_1
  have mul_mem_both : ∀ i j, Commute (M.c (.inl i)) (M.c' (.inr j)) := fun i j => sub_eq_zero.1 ((M.alg.commutator_eq_delta _ _).trans (by simp))
  have partial_derivative_relations : ∀ i j, Commute (M.c (.inr i)) (M.c' (.inl j)) := fun i j => sub_eq_zero.1 ((M.alg.commutator_eq_delta _ _).trans (by simp))
  have opposite_eigenvalues_mul_eq_one : ∀ i j, M.c (.inl i) * M.c' (.inl j) - M.c' (.inl j) * M.c (.inl i) = if i = j then 1 else 0 := fun i j => (M.alg.commutator_eq_delta _ _).trans (by simp)
  have rr : ∀ i j, M.c (.inr j) * M.c' (.inr i) - M.c' (.inr i) * M.c (.inr j) = if i = j then 1 else 0 := fun i j => (M.alg.commutator_eq_delta _ _).trans (by simp [eq_comm])
  have pa : ∀ i, SplitLieQuotient (M.p i) (M.p' i) := fun i => by
    have := smul (1 / 2 : ℂ) (fg_adjoin_and_is_transcendence_basis (ad (.inl i)) (ad (.inr i)).symm)
    rwa [map_div₀, map_one, map_ofNat] at this
  have mm : ∀ g h, Commute (M.m g) (M.m h) := fun g h => (Commute.all g h).map M.m
  have c1 : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) := fun i => aev_100 M.m i fun j => by
    rw [M.mass_eq_sum, ← opposite_eigenvalues_mul_eq_one, mul_add, add_mul, (M.alg.comm _ _).eq]
    abel
  have c2 : ∀ i g, Commute (M.c (.inr i)) (M.m g) := fun i => adjoint_commutator_estimate M.m fun j => M.mass_eq_sum j ▸ (partial_derivative_relations i j).add_right (M.alg.comm _ _)
  have curve_point_vanishing_of_fiber_hypotheses : ∀ i g, Commute (M.c' (.inl i)) (M.m g) := fun i => adjoint_commutator_estimate M.m fun j => M.mass_eq_sum j ▸ (M.alg.comm' _ _).add_right (partial_derivative_relations j i).symm
  have integer_ring_criterion_of_saturation : ∀ i g, M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g) := fun i g => by
    rw [← aev_100 (U := -M.c' (.inr i)) M.m i (fun j => by
      rw [M.mass_eq_sum, ← rr, neg_mul, mul_neg, mul_add, add_mul, (M.alg.comm' _ _).eq]
      abel) g]
    noncomm_ring
  have d1 := fun i g => exists_integral_commutator_expansion (map_tensor_action_1 g) (ad (.inr i)).symm (map_tensor_action_1 _) (integer_ring_criterion_of_saturation i g)
  have analytic_complexity_bound := fun i g => exists_integral_commutator_expansion (ad (.inl i)) (map_tensor_action_1 g) (map_tensor_action_1 _) (c1 i g)
  have dot_product_singleton_words : ∀ g h, Commute (M.m g) (M.m' h) := fun g h => (adjoint_commutator_estimate M.m (fun j => sub_eq_zero.1 (by
    rw [M.mass_eq_sum, ← sub_self (M.m' (pderiv j h))]
    nth_rw 1 [← analytic_complexity_bound j h]
    rw [← d1 j h]
    noncomm_ring)) g).symm
  have p1 : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) := fun i g => by
    have e : (M.c (.inl i) - M.c' (.inr i)) * M.m g - M.m g * (M.c (.inl i) - M.c' (.inr i)) = M.m (pderiv i g) + M.m (pderiv i g) := by
      nth_rw 1 [← c1 i g]
      rw [← integer_ring_criterion_of_saturation i g]
      noncomm_ring
    rw [ProjectiveImageCriterion.p, smul_mul_assoc, mul_smul_comm, ← smul_sub, e, smul_add, ← add_smul, add_halves, one_smul]
  have p2 : ∀ i g, Commute (M.p' i) (M.m g) := fun i g => ((curve_point_vanishing_of_fiber_hypotheses i g).sub_left (c2 i g)).smul_left _
  have bracket_quadratic_form_le : ∀ i j, Commute (M.p i) (M.p j) := fun i j =>
    ((((M.alg.comm _ _).sub_right (mul_mem_both i j)).sub_left ((mul_mem_both j i).symm.sub_right (M.alg.comm' _ _))).smul_left _).smul_right _
  have definable_formula_exists_arrays : ∀ i j, Commute (M.p i) (M.p' j) := fun i j => by
    have e : Commute (M.c (.inl i) - M.c' (.inr i)) (M.c' (.inl j) - M.c (.inr j)) := sub_eq_zero.1 (by
      rw [← sub_eq_zero.2 ((opposite_eigenvalues_mul_eq_one i j).trans (rr i j).symm), mul_sub, sub_mul, sub_mul, mul_sub, sub_mul, sub_mul, (M.alg.comm (.inl i) (.inr j)).eq, (M.alg.comm' (.inr i) (.inl j)).eq]
      abel)
    exact (e.smul_left _).smul_right _
  have e1 : ∀ s g, Commute (M.e s) (M.m g) := fun s => adjoint_commutator_estimate M.m fun j => M.mass_eq_sum j ▸ (M.aeval_tower_eq_eval_map s _).2.1.add_right (M.aeval_tower_eq_eval_map s _).1
  have spe_100 : ∀ s g, Commute (M.e' s) (M.m g) := fun s => adjoint_commutator_estimate M.m fun j => M.mass_eq_sum j ▸ (M.aeval_tower_eq_eval_map s _).2.2.2.add_right (M.aeval_tower_eq_eval_map s _).2.2.1
  exact
    { split_lie_quotient_1 := pa
      add' := fun g h => lift_unique_of_jacobian (map_tensor_action_1 _) (map_add M.m g h ▸ add (map_tensor_action_1 g) (map_tensor_action_1 h))
      is_rat_smul := fun a g => lift_unique_of_jacobian (map_tensor_action_1 _) (map_smul M.m a g ▸ smul a (map_tensor_action_1 g))
      mul' := fun g h => lift_unique_of_jacobian (map_tensor_action_1 _) (by rw [mul_comm g, map_mul]; exact mul (map_tensor_action_1 h) (map_tensor_action_1 g))
      one' := lift_unique_of_jacobian (map_tensor_action_1 _) (by rw [map_one]; exact fun _ _ => rfl)
      X' := fun i => lift_unique_of_jacobian (map_tensor_action_1 _) (M.mass_eq_sum i ▸ add (ad _).symm (ad _))
      mm := fun g h => ⟨mm g h, dot_product_singleton_words g h, commute_local_parameter_pow (map_tensor_action_1 g) (map_tensor_action_1 h) (mm g h)⟩
      cm := fun i g => ⟨c1 i g, c2 i g, curve_point_vanishing_of_fiber_hypotheses i g, integer_ring_criterion_of_saturation i g⟩
      valuation_le_of_map_le := fun i g => ⟨d1 i g, commute_local_parameter_pow (ad _).symm (map_tensor_action_1 g) (curve_point_vanishing_of_fiber_hypotheses i g), commute_local_parameter_pow (ad _) (map_tensor_action_1 g) (c2 i g), analytic_complexity_bound i g⟩
      pm := fun i g => ⟨p1 i g, p2 i g, commute_local_parameter_pow (pa i).symm (map_tensor_action_1 g) (p2 i g), exists_integral_commutator_expansion (pa i) (map_tensor_action_1 g) (map_tensor_action_1 _) (p1 i g)⟩
      pp := fun i j => ⟨bracket_quadratic_form_le i j, definable_formula_exists_arrays i j, commute_local_parameter_pow (pa i) (pa j) (bracket_quadratic_form_le i j)⟩
      em := fun s g => ⟨e1 s g, commute_local_parameter_pow (M.operator_relations_of_anticommutation.adj s).symm (map_tensor_action_1 g) (spe_100 s g), spe_100 s g, commute_local_parameter_pow (M.operator_relations_of_anticommutation.adj s) (map_tensor_action_1 g) (e1 s g)⟩
      f670928 := fun s i => ⟨((M.aeval_tower_eq_eval_map s _).1.sub_right (M.aeval_tower_eq_eval_map s _).2.1).smul_right _, ((M.aeval_tower_eq_eval_map s _).2.1.sub_right (M.aeval_tower_eq_eval_map s _).1).smul_right _,
        ((M.aeval_tower_eq_eval_map s _).2.2.1.sub_right (M.aeval_tower_eq_eval_map s _).2.2.2).smul_right _, ((M.aeval_tower_eq_eval_map s _).2.2.2.sub_right (M.aeval_tower_eq_eval_map s _).2.2.1).smul_right _⟩
      enorm := fun s => weighted_sum_on_count_fibre (M.operator_relations_of_anticommutation.adj s) ((M.operator_relations_of_anticommutation.operator_relations_of_anticommutation s s).trans (by simp))
      valuation_norm := fun g => exists_invertible_matrix_of_composition (map_tensor_action_1 g) (dot_product_singleton_words g g)
      paired_coordinate_norm := fun i => exists_invertible_matrix_of_composition (pa i) (definable_formula_exists_arrays i i) }

end SmoothHypersurfaces_1.centralizes_rational_vector

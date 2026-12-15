import P.AdjointRelationOfTraceSqEq_M47199
import P.LocalComponentLifting_M38144

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.monomial_parameter_count_condition.K
open Matrix Polynomial finite_scale_index.L
open Lie (exists_integral_commutator_expansion ProductFieldAutomorphism)
open NormedSpace (exp)
open finite_scale_index.analytic_on_complex_ball.G Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P P' : Matrix ι ι ℂ}
def mul_vec_mem_ideal (l : κ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ → ι) (κ → ι) ℂ := .ofLinearMap
  ⟨⟨fun x => local_component_lifting (update (fun _ => 1) l x), fun x y => by ext; simp only [tensor_update_apply, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [tensor_update_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg local_component_lifting (update_eq_self l _)).trans point_representation_one) fun x y => .symm ((local_lifting_mul_add_kernel _ _).trans (congrArg local_component_lifting (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem complex_adjoint_commutator {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℂ) : Commute (mul_vec_mem_ideal l x) (mul_vec_mem_ideal l' y) :=
  (local_lifting_mul_add_kernel _ _).trans (.trans (congrArg local_component_lifting (funext fun j => by by_cases a : j = l <;> simp [a, h])) (local_lifting_mul_add_kernel _ _).symm)
theorem tensor_action_commutator (x y : Matrix ι ι ℂ) : tensor_action κ (x * y - y * x) = tensor_action κ x * tensor_action κ y - tensor_action κ y * tensor_action κ x := by
  change ∑ l, mul_vec_mem_ideal l _ = (∑ l, mul_vec_mem_ideal l x) * (∑ l, mul_vec_mem_ideal l y) - (∑ l, mul_vec_mem_ideal l y) * ∑ l, mul_vec_mem_ideal l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, mul_vec_mem_ideal l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (complex_adjoint_commutator h.symm x y),
    map_sub, map_mul, map_mul]
theorem exp_tensor_action (x : Matrix ι ι ℂ) : exp (tensor_action κ x) = lie_representation_of_adjoint_generation κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, mul_vec_mem_ideal l x) = local_component_lifting fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, if_false]; exact point_representation_one.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => complex_adjoint_commutator (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (mul_vec_mem_ideal l x) = mul_vec_mem_ideal l (exp x) from (NormedSpace.map_exp (mul_vec_mem_ideal (ι := ι) l) (mul_vec_mem_ideal l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (local_lifting_mul_add_kernel _ _).trans (congrArg local_component_lifting (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg local_component_lifting (funext fun l => if_pos (Finset.mem_univ l)))
theorem tensor_diagonal_eq_diagonal_prod (a : κ → ι → ℂ) : (local_component_lifting fun l => diagonal (a l)) = diagonal fun I => ∏ l, a l (I l) := by
  ext I J
  simp only [local_component_lifting, of_apply, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
theorem tensor_power_diagonalization (a : ι → ℂ) : lie_representation_of_adjoint_generation κ (P * diagonal a * P') = lie_representation_of_adjoint_generation κ P * diagonal (fun I => ∏ l, a (I l)) * lie_representation_of_adjoint_generation κ P' := by
  rw [matrix_map_mul_2, matrix_map_mul_2, ← tensor_diagonal_eq_diagonal_prod fun _ => a]; rfl
variable (u : P' * P = 1)
include u
theorem representation_mul_eq_one : lie_representation_of_adjoint_generation κ P' * lie_representation_of_adjoint_generation κ P = 1 := by rw [← matrix_map_mul_2, u, point_representation_one]
theorem weight_sum_diagonal_conjugation (a : ι → ℂ) : tensor_action κ (P * diagonal a * P') = lie_representation_of_adjoint_generation κ P * diagonal (fun I => ∑ l, a (I l)) * lie_representation_of_adjoint_generation κ P' := by
  rw [← mul_one (tensor_action κ _), ← representation_mul_eq_one (mul_eq_one_comm.1 u), ← mul_assoc, ← tensor_action_intertwining (x := diagonal a) (by rw [mul_assoc, u, mul_one])]
  congr 2
  refine (Finset.sum_congr rfl fun l _ => (congrArg local_component_lifting (funext fun j => ?_)).trans (tensor_diagonal_eq_diagonal_prod (update 1 l a))).trans
    ((map_sum (diagonalAddMonoidHom _ ℂ) _ _).symm.trans (congrArg diagonal (funext fun I => ?_)))
  · by_cases h : j = l <;> simp [h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (Fintype.prod_eq_single l fun j h => by simp [h]).trans (by simp)
end

variable {D : IsHypersurfacePresentation} {x : complex_coordinate_condition D.n ℂ}
theorem base_rank_eq_trace (a : assemble_complex_blocks D.L x) : ((exi_101 (ad D.L ℂ x)).rank : ℂ) = 2⁻¹ * (ad D.L ℂ x ^ 2).trace := by
  have u := (killing_det_ne_zero (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (scaled_mul_mem_filtration D.L ℂ)⁻¹).trace) (transpose_ad_mul_eq_neg_mul_ad (L := D.L) x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, neg_mul, trace_neg, trace_transpose, trace_mul_cycle (scaled_mul_mem_filtration D.L ℂ), nonsing_inv_mul _ u,
    one_mul, self_eq_neg] at this
  rw [← trace_eq_rank_of_idempotent (annihilator_idempotent a), exi_101, trace_smul, trace_add, this, add_zero, smul_eq_mul]

theorem rep : mv_polynomial_relation_condition := fun D μ a => by
  obtain ⟨G₀, S₀, f1, f2⟩ := factorial_mem_prime_of_log_norm_bound (annihilator_idempotent a)
  generalize hk : (exi_101 (ad D.L ℂ μ)).rank = k at G₀ S₀ f1 f2
  obtain ⟨d, B, B', evr_100, blm_100, def_100⟩ := is_transcendence_basis_sum_elim (Submodule.span ℂ {w | ∃ x, ∃ G : Matrix (Fin k) (Fin D.n) ℂ, RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) μ x ∧
    G * ad D.L ℂ x = G ∧ w = exists_nonzero_single_mem_span G})
  have st : ∀ g ∈ LieEndomorphismCompatibility D.L, B * lie_representation_of_adjoint_generation (Fin k) g * B' * B = B * lie_representation_of_adjoint_generation (Fin k) g := fun g m => ext_iff_vecMul.2 fun w => by
    obtain ⟨-, ⟨g', m', e⟩, -⟩ := split_frame_polynomial_bound m
    rw [Matrix.mul_assoc, ← vecMul_vecMul w, ← vecMul_vecMul w]
    refine def_100 _ ((Submodule.mem_comap (f := (lie_representation_of_adjoint_generation (Fin k) g).vecMulLinear)).1 (Submodule.span_le.2 ?_ (blm_100 w)))
    rintro _ ⟨x, G, c, f, rfl⟩
    exact Submodule.subset_span ⟨_, G * g, c.trans ((split_frame_polynomial_bound m').2.2 x (exists_equal_ad_square_trace c a).1), by
      rw [(split_frame_polynomial_bound m').1.adjoint_matrix_eq (mul_eq_one_comm.1 e), ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, e, Matrix.mul_one, f],
      row_action_eq_matrix_mul G g⟩
  have sd : ∀ y, B * tensor_action (Fin k) (ad D.L ℂ y) * B' * B = B * tensor_action (Fin k) (ad D.L ℂ y) := fun y => by
    have := mul_eq_zero_of_exp_sandwich (G := B) (A := tensor_action (Fin k) (ad D.L ℂ y)) (B := B' * B - 1) fun t => by
      rw [← map_smul, exp_tensor_action, ← ad_smul_of_comm_ring, Matrix.mul_sub, ← Matrix.mul_assoc, st _ (exp_ad_mem_lie_endomorphisms _), Matrix.mul_one, sub_self]
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at this
  have cn : ∀ {M : transform_compatible d ℂ} {M' : Matrix (Fin k → Fin D.n) (Fin k → Fin D.n) ℂ}, M * B = B * M' → M = B * M' * B' :=
    fun e => by rw [← e, Matrix.mul_assoc, evr_100, mul_one]
  obtain ⟨R, r⟩ : ∃ R : transform_compatible d (IntegralExtensions.GeneratedDegreeBound D.n ℂ), ∀ g, R.map (aeval_tower_eq_eval_map · g) = B * lie_representation_of_adjoint_generation (Fin k) g * B' :=
    ⟨B.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)) * lie_representation_of_adjoint_generation (Fin k) (of fun i j => .X (i, j) : transform_compatible D.n (IntegralExtensions.GeneratedDegreeBound D.n ℂ)) *
      B'.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)), fun g => by
      refine (Matrix.map_mul (f := MvPolynomial.eval _)).trans ?_
      rw [Matrix.map_mul, map_binary_specialization]
      congr 3 <;> ext <;> simp⟩
  obtain ⟨hypersurface_presentation_inr, r'⟩ : ∃ hypersurface_presentation_inr : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible d ℂ, ∀ y, hypersurface_presentation_inr y = B * tensor_action (Fin k) (ad D.L ℂ y) * B' :=
    ⟨⟨⟨fun y => B * tensor_action (Fin k) (ad D.L ℂ y) * B', fun y z => by rw [ad_add_3, map_add, Matrix.mul_add, Matrix.add_mul]⟩, fun c y => by
      simp only [ad_smul_of_comm_ring, map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl⟩, fun _ => rfl⟩
  refine ⟨k, d, R, hypersurface_presentation_inr, fun g m h => ?_, fun y z => ?_, fun y => ?_, fun P P' b c q h u m e w => ?_, spec.2 ?_, fun y c t s => ?_⟩
  · simp only [r, ← Matrix.mul_assoc, st g m, matrix_map_mul_2]
  · simp only [r', ← Matrix.mul_assoc, sd, exists_integral_commutator_expansion, ad_mul_vec_eq_commutator, tensor_action_commutator, Matrix.mul_sub, Matrix.sub_mul]
  · rw [r, r', cn (intertwines_matrix_exp (sd y)), exp_tensor_action]
  · rw [r, r', cn (aeval_intertwine (st _ m) q), e, tensor_power_diagonalization, aeval_conjugate_diagonal (representation_mul_eq_one u), weight_sum_diagonal_conjugation u, funext w]
  · have g : G₀ * exi_101 (ad D.L ℂ μ) = G₀ := by rw [← f2, ← Matrix.mul_assoc, f1, Matrix.one_mul]
    have e : G₀ * ad D.L ℂ μ = (1 : transform_compatible k ℂ) * G₀ := by rw [Matrix.one_mul, ← g, Matrix.mul_assoc, annihilator_mul_fixed a]
    have m := def_100 (exists_nonzero_single_mem_span G₀) (Submodule.subset_span ⟨μ, G₀, .refl, e.trans G₀.one_mul, rfl⟩)
    refine ⟨exists_nonzero_single_mem_span G₀ ᵥ* B', fun z => ?_, ?_⟩
    · have := minor_eq_selected_columns_det G₀ (fun _ => S₀) id
      rw [← m, ← vecMul_vecMul, z, zero_vecMul,    zero_vecMul, f1] at this
      exact zero_ne_one (this.trans det_one)
    rw [r', ← vecMul_vecMul, ← vecMul_vecMul,      vecMul_vecMul _ B', m, tensor_action_trace_eigenvector e, smul_vecMul, trace_one, Fintype.card_fin]
  obtain ⟨w, wei_121, tez_100⟩ := spec.1 s
  obtain ⟨P, P', v, u, e, v1⟩ := exists_diagonalization_signed_units c
  obtain ⟨I, i⟩ := ne_iff.1 (show w ᵥ* B ᵥ* lie_representation_of_adjoint_generation (Fin k) P ≠ 0 from fun z => wei_121 (by
    rw [← vecMul_one w, ← evr_100, ← Matrix.mul_one B, ← representation_mul_eq_one (mul_eq_one_comm.1 u), ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, z,
      zero_vecMul, zero_vecMul]))
  have shifted_commutator_sandwich_eq_zero := congrFun (congrArg (· ᵥ* B ᵥ* lie_representation_of_adjoint_generation (Fin k) P) tez_100) I
  have com_109 : ∀ (z f : _ → ℂ), (z ᵥ* (lie_representation_of_adjoint_generation (Fin k) P * diagonal f * lie_representation_of_adjoint_generation (Fin k) P') ᵥ* lie_representation_of_adjoint_generation (Fin k) P) I = (z ᵥ* lie_representation_of_adjoint_generation (Fin k) P) I * f I := fun z f => by
    rw [vecMul_vecMul, mul_assoc, representation_mul_eq_one u, mul_one, ← vecMul_vecMul, vecMul_diagonal]
  beta_reduce at shifted_commutator_sandwich_eq_zero
  rw [vecMul_vecMul w, r', sd, e, weight_sum_diagonal_conjugation u, ← vecMul_vecMul w, com_109, smul_vecMul, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_comm,
    mul_left_inj' i] at shifted_commutator_sandwich_eq_zero
  have mul_106 := (Finset.sum_eq_sum_iff_of_le (s := .univ) (f := fun l => v (I l)) (g := fun _ => 1) fun l _ => by have := v1 (I l); omega).1
    (Int.cast_injective (α := ℂ) (by simpa using shifted_commutator_sandwich_eq_zero))
  obtain ⟨_, ⟨x, G, c', f, rfl⟩, z⟩ := Set.not_subset.1 (mt (Submodule.span_le (p := LinearMap.ker
    (lie_representation_of_adjoint_generation (Fin k) (exi_101 (ad D.L ℂ y))).vecMulLinear)).2 fun l => i (by
      have := com_109 (w ᵥ* B) fun J => ∏ l, ((2 : ℂ)⁻¹ • ((fun i => (v i : ℂ)) ^ 2 + fun i => (v i : ℂ))) (J l)
      rw [← tensor_power_diagonalization, show P * _ * P' = exi_101 (ad D.L ℂ y) from (map_smul (coefficient_bound_of_algebraic_independence u) _ _).trans (by rw [map_add, map_pow, e]; rfl),
        show _ ᵥ* _ ᵥ* _ = 0 from l (blm_100 w), Finset.prod_eq_one fun l m => by norm_num [show v (I l) = 1 from mul_106 l m],
        mul_one, zero_vecMul] at this
      exact this.symm))
  obtain ⟨J, j⟩ := ne_iff.1 (mt (row_action_eq_matrix_mul G _).trans z)
  obtain ⟨S, s⟩ := exi_111 (A := exi_101 (ad D.L ℂ x)) (B := exi_101 (ad D.L ℂ y)) (by
    have := matrix_function_intertwines (G.one_mul.trans f.symm)
    rw [exi_101, one_pow, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, Matrix.one_mul] at this
    rw [Nat.cast_injective ((base_rank_eq_trace c).trans (t ▸ (base_rank_eq_trace a).symm)), hk, ← Fintype.card_fin k,
      ← rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 j.isUnit), this, Matrix.mul_assoc]
    generalize exi_101 (ad D.L ℂ x) * exi_101 (ad D.L ℂ y) = X
    rw [show (G * X).submatrix id J = G * (X * (1 : transform_compatible D.n ℂ).submatrix id J) from Matrix.ext fun _ _ => by
      simp [Matrix.mul_apply, one_apply]]
    exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _))
  exact c'.trans (adj_100 (exists_equal_ad_square_trace c' a).1 c ((exists_equal_ad_square_trace c' a).2.trans t.symm) s)

open MvPolynomial in
theorem exists_multiple_of_eigenvalue_mem : polynomial_method_condition := fun D d R x x' l h => trace_exp_eq_of_trace_pow_eq fun j => by
  let Y : transform_compatible d (MvPolynomial (Fin D.n) ℂ) := of fun a b => ∑ i, R (Pi.single i 1) a b • .X i
  have r : ∀ y a b, ∑ i, R (Pi.single i 1) a b * y i = R y a b := fun y a b => by
    rw [← congrArg (R · a b) (Finset.univ_sum_single y), map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_one (y i), ← smul_eq_mul (y i), Pi.single_smul', map_smul]; simp [mul_comm]
  have e : ∀ y, (MvPolynomial.eval y).mapMatrix Y = R y := fun y => Matrix.ext fun a b => by simp [Y, r]
  obtain ⟨τ, β, s, Q, i, f⟩ := exists_approx_of_decomposition_invariant ℚ (Y ^ j).trace
  have t : ∀ y, (R y ^ j).trace = ∑ b ∈ s, β b * MvPolynomial.aeval y (Q b) := fun y => by
    rw [← e, ← map_pow, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, f]
    simp [MvPolynomial.aeval_def]
  rw [t, t]
  refine Finset.sum_congr rfl fun b m => congrArg _ (h _ fun a => MvPolynomial.ext _ _ fun ν => ?_)
  let v := (ad D.L ℚ a).map MvPolynomial.C *ᵥ (MvPolynomial.X : _ → MvPolynomial _ ℚ)
  let δ := ∑ i, (v i).map (algebraMap ℚ ℂ) • pderiv (R := ℂ) i
  have k : ∀ p, δ p = ∑ i, (v i).map (algebraMap ℚ ℂ) * pderiv i p := fun p =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := MvPolynomial _ ℂ) (M := MvPolynomial _ ℂ)) _ _) p).trans (Finset.sum_apply _ _ _)
  have := deriv_trace_pow_eq_zero δ (Y := Y) (Z := (R fun i => a i).map MvPolynomial.C) (Matrix.ext fun p q => MvPolynomial.funext fun y => by
    refine .trans ?_ (congrFun₂ (show R (exists_integral_commutator_expansion D.L ℂ (fun i => a i) y) = (MvPolynomial.eval y).mapMatrix _ by
      rw [l, map_sub, map_mul, map_mul, e]; congr 2 <;> ext <;> simp) p q)
    rw [← r, map_apply, show Y p q = _ from of_apply _ _ _, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, k, Fintype.sum_eq_single i fun _ h => by rw [pderiv_X_of_ne h.symm, mul_zero], pderiv_X_self, mul_one,
      MvPolynomial.smul_eval]
    exact congrArg _ (by simp [v, exists_integral_commutator_expansion, mulVec, dotProduct, ad, Matrix.sum_apply])) j
  rw [f, map_sum] at this
  refine linearIndependent_iff'.1 i s (fun b => (∑ i, pderiv i (Q b) * v i).coeff ν) (.trans (Finset.sum_congr rfl fun b _ => ?_)
    ((MvPolynomial.coeff_sum s _ ν).symm.trans (congrArg (·.coeff ν) this))) b m
  rw [Derivation.map_smul, k, MvPolynomial.coeff_smul, Algebra.smul_def, mul_comm, ← MvPolynomial.coeff_map, map_sum]
  exact congrArg (fun P : MvPolynomial _ ℂ => β b * P.coeff ν) (Finset.sum_congr rfl fun i _ => by rw [map_mul, pderiv_map, mul_comm])

end finite_scale_index.monomial_parameter_count_condition.K

import P.FlatGradedFrame_M49019
import P.PowMulMemOfSpanMulLe_M69269

namespace NumberFieldEmbeddings_1

open Matrix LinearIndependenceBounds

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}

open RealInnerProductSpace MatrixOrder

private noncomputable def smul_one_add_smul_apply : Matrix κ κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (κ × κ) :=
  (LinearEquiv.curry ℝ ℝ κ κ).symm.trans (WithLp.linearEquiv 2 ℝ _).symm

omit [DecidableEq κ] in
private theorem matrix_inner_eq_trace_mul_transpose (A B : Matrix κ κ ℝ) : ⟪smul_one_add_smul_apply A, smul_one_add_smul_apply B⟫ = (A * Bᵀ).trace := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, trace, diag, mul_apply, transpose_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm (B i k) (A i k)

omit [DecidableEq κ] in
private theorem matrix_action_norm_mul_le (A B : Matrix κ κ ℝ) :
    ‖smul_one_add_smul_apply (A * B)‖ ≤ ‖smul_one_add_smul_apply A‖ * ‖smul_one_add_smul_apply B‖ := by
  have h : ∀ C : Matrix κ κ ℝ, ‖smul_one_add_smul_apply C‖ ^ 2 = ∑ i, ∑ k, C i k ^ 2 := fun C => by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    rfl
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, h, h, h, Finset.sum_comm (f := fun i k => B i k ^ 2), Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem exists_inner_product_ring_action {R : Type} [Ring R] (φ : R →+* Matrix κ κ ℝ)
    (hφ : Function.Injective φ)
    (adj : R → R) (hadj : ∀ a, φ (adj a) = (φ a)ᵀ) (hint : ∀ a, ∃ z : ℤ, (φ a).trace = z) :
    ∃ F : InnerProductRingAction R (EuclideanSpace ℝ (κ × κ)), F.adjoint = adj ∧ ∀ a,
      ‖F.embed a‖ ^ 2 = (φ (a * adj a)).trace := by
  let ι : R →+ EuclideanSpace ℝ (κ × κ) := smul_one_add_smul_apply.toAddEquiv.toAddMonoidHom.comp φ.toAddMonoidHom
  let α : R →+ EuclideanSpace ℝ (κ × κ) →ₗ[ℝ] EuclideanSpace ℝ (κ × κ) :=
    (smul_one_add_smul_apply.conj.toLinearMap.comp (LinearMap.mul ℝ _)).toAddMonoidHom.comp φ.toAddMonoidHom
  have hι : ∀ a, ι a = smul_one_add_smul_apply (φ a) := fun _ => rfl
  have hα : ∀ a B, α a (smul_one_add_smul_apply B) = smul_one_add_smul_apply (φ a * B) :=
    fun a B => by simp [α, LinearEquiv.conj_apply]
  refine ⟨⟨ι, α, adj, fun a b => by
    rw [hι, hι, hα, map_mul], fun a u v => ?_, fun a b x => ?_, fun a v => ?_,
    fun a b => ?_, smul_one_add_smul_apply.injective.comp hφ⟩, rfl, fun a => ?_⟩
  · obtain ⟨u, rfl⟩ := smul_one_add_smul_apply.surjective u
    obtain ⟨v, rfl⟩ := smul_one_add_smul_apply.surjective v
    rw [hα, hα, matrix_inner_eq_trace_mul_transpose, matrix_inner_eq_trace_mul_transpose, hadj, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc]
  · rw [hι, hι, hι, hι, matrix_inner_eq_trace_mul_transpose, matrix_inner_eq_trace_mul_transpose, map_mul, map_mul, hadj, transpose_mul,
      transpose_transpose,
      Matrix.mul_assoc]
  · obtain ⟨v, rfl⟩ := smul_one_add_smul_apply.surjective v
    rw [hα, hι]
    exact matrix_action_norm_mul_le _ _
  · rw [hι, hι, matrix_inner_eq_trace_mul_transpose, ← hadj, ← map_mul]
    exact hint _
  · rw [← real_inner_self_eq_norm_sq]
    change ⟪ι a, ι a⟫ = _
    rw [hι, matrix_inner_eq_trace_mul_transpose, map_mul, hadj]

theorem IsInvariantCoveringOn.positive_definite_adjoint_identity (h : IsInvariantCoveringOn j E) :
    ∃ F : InnerProductRingAction (integral_matrix_subring j) (EuclideanSpace ℝ (κ × κ)),
      (∀ a, (F.adjoint a : Matrix κ κ ℤ) = E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E) ∧ ∀ a,
        ‖F.embed a‖ ^ 2 = trace_mul_inverse_mul_transpose_mul E a := by
  let c : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix
  have hct : ∀ A, c Aᵀ = (c A)ᵀ := fun _ => rfl
  have hmem : ∀ A, A ∈ integral_matrix_subring j ↔ j * c A = c A * j := fun A => by
    simp only [integral_matrix_subring, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff,
      forall_eq, c]
  have hpos : (jᵀ * c E).PosDef := h.positive
  obtain ⟨U, hU, hS⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hpos.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
  have hsym : jᵀ * c E = -(c E * j) := by
    have e := hpos.isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, ← hct,
      h.alternating, map_neg,
      neg_mul] at e
    exact e.symm
  have hE : ∀ A, c E * c (E⁻¹ * Aᵀ * E) = (c A)ᵀ * c E := fun A => by
    rw [← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ h.matrix_sum_identity,
      Matrix.one_mul, map_mul, hct]
  have hT : ∀ a : integral_matrix_subring j, jᵀ * (c a)ᵀ = (c a)ᵀ * jᵀ := fun a => by
    rw [← transpose_mul, ← transpose_mul, (hmem _).1 a.2]
  have hadj : ∀ a : integral_matrix_subring j, E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E ∈ integral_matrix_subring j := fun a => by
    refine (hmem _).2 ((((isUnit_iff_isUnit_det E).2 h.matrix_sum_identity).map c).mul_left_cancel
      (neg_injective ?_))
    rw [← Matrix.mul_assoc, ← neg_mul, ← hsym, Matrix.mul_assoc, hE, ← Matrix.mul_assoc (c E), hE,
      Matrix.mul_assoc,
      ← mul_neg, ← hsym, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT]
  obtain ⟨U, rfl⟩ := hU
  let φ : integral_matrix_subring j →+* Matrix κ κ ℝ :=
    (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct U)).comp (c.comp (integral_matrix_subring j).subtype)
  have hφ : ∀ a, φ a = U * c a * (U⁻¹ :) := fun _ => rfl
  have trace_bound_of_entry_bounds : ∀ a, (φ a).trace = (a : Matrix κ κ ℤ).trace := fun a => by
    rw [hφ, trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
    simp [c, trace]
  refine (exists_inner_product_ring_action φ (fun a b hab => ?_) (fun a => ⟨_, hadj a⟩) (fun a => ?_)
    fun a => ⟨_, trace_bound_of_entry_bounds a⟩).imp fun F ⟨hF, hn⟩ => ⟨fun a => by rw [hF], fun a => by rw [hn, trace_bound_of_entry_bounds]; rfl⟩
  · rw [hφ, hφ, Units.mul_left_inj, Units.mul_right_inj] at hab
    exact Subtype.ext (map_injective Int.cast_injective hab)
  · refine ((isUnit_transpose _).2 U.isUnit).mul_left_cancel ?_
    have e : U.valᵀ * U.val * c (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E) = (c a)ᵀ * (U.valᵀ * U.val) := by
      rw [← hS, Matrix.mul_assoc, hE, ← Matrix.mul_assoc, hT, Matrix.mul_assoc]
    rw [← transpose_mul, hφ, hφ, Units.inv_mul_cancel_right, transpose_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, e,
      ← Matrix.mul_assoc, Units.mul_inv_cancel_right]

end NumberFieldEmbeddings_1

section

open ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open Matrix LinearIndependenceBounds

theorem computable_growth_index_bound : Computable growth_index_bound := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t :=
    IntegerArithmetic_1.computable_pointwise_pow (IntegerArithmetic_1.computable_pointwise_add_2 .id (.const 2)) .id
  have hd : Computable matrix_growth_bound_2 :=
    IntegerArithmetic_1.computable_factorial_2 (IntegerArithmetic_1.computable_mul_3
      (IntegerArithmetic_1.computable_factorial_2 .id) (IntegerArithmetic_1.computable_pointwise_pow
      (IntegerArithmetic_1.computable_pointwise_add_2 (IntegerArithmetic_1.computable_mul_3 .id .id) (.const 1)) .id))
  have hi : Computable matrix_norm_cutoff :=
    IntegerArithmetic_1.computable_pointwise_pow (IntegerArithmetic_1.computable_pointwise_add_2
    (IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_mul_3 (.const 2) .id) hρ)
    (.const 1)) .id
  have hc : Computable matrix_norm_scale :=
    IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_mul_3 (.const 2) hi)
    (IntegerArithmetic_1.computable_factorial_2 hi)
  exact IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_factorial_2 .id)
    (IntegerArithmetic_1.computable_pointwise_pow (IntegerArithmetic_1.computable_pointwise_add_2
      (IntegerArithmetic_1.computable_mul_3 hc (IntegerArithmetic_1.computable_mul_3 .id
      (IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_mul_3 hd
      (IntegerArithmetic_1.computable_mul_3 hc hρ)) hρ))) (.const 1)) .id)

theorem valuation_cover_of_finite_data : matrix_factorization_condition := by
  refine ⟨fun t => growth_index_bound (t * t),
    computable_growth_index_bound.comp (IntegerArithmetic_1.computable_mul_3 .id .id),
    fun κ _ _ j E t hκ hE hS e he eval_product_coeff_relation => ?_⟩
  obtain ⟨F, adjoint, norm⟩ := hE.positive_definite_adjoint_identity
  have matrix_condition_of_level_bound : F.frame_index_condition (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀,
      (AddSubgroup.mem_map_iff_mem (f := (integral_matrix_subring j).subtype.toAddMonoidHom)
      Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_),
      rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans
      (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := matrix_condition_of_level_bound.exists_adjoint_frame
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext eval_product_coeff_relation)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (growth_index_bound (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul,
      adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy =>
    ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix
      (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc,
      ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

end NumberFieldEmbeddings_1

end

import Mathlib
import P.BlockSumEqReindex_M49738
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type} [Fintype m] (l : ℝ →ₗ[ℚ] ℚ)
theorem map_rat_mul (q : ℚ) (x : ℝ) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem map_rat_matrix_mul_2 (A : Matrix k m ℚ) (y : Matrix m n ℝ) : (exists_positive_trace_ratio A * y).map l = A * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, exists_positive_trace_ratio, map_rat_mul]
theorem map_mul_rat_matrix_1 (y : Matrix k m ℝ) (A : Matrix m n ℚ) : (y * exists_positive_trace_ratio A).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, exists_positive_trace_ratio, mul_comm (y _ _), map_rat_mul, mul_comm (l _)]
theorem matrix_transform_mul_1 (A : Matrix k m ℚ) (B : Matrix m n ℚ) : exists_positive_trace_ratio (A * B) = exists_positive_trace_ratio A * exists_positive_trace_ratio B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem trace_pairing_linear_map [Fintype n] (μ : Matrix m n ℝ) (A : Matrix m n ℚ) :
    ((exists_positive_trace_ratio (μ.map l))ᵀ * exists_positive_trace_ratio A).trace = l (μᵀ * exists_positive_trace_ratio A).trace := by
  have h1 : ∀ Z : Matrix n n ℚ, (exists_positive_trace_ratio Z).trace = (Z.trace : ℚ) := fun Z => by simp [trace, exists_positive_trace_ratio]
  have h2 : ∀ Z : Matrix n n ℝ, l Z.trace = (Z.map l).trace := fun Z => by simp [trace]
  rw [h2, map_mul_rat_matrix_1, ← h1, matrix_transform_mul_1]
  rfl
theorem exists_real_extension_of_rat_linear_form [Fintype n] (ν : Matrix m n ℚ →ₗ[ℚ] ℚ) : ∃ ν' : Matrix m n ℝ →ₗ[ℝ] ℝ, ∀ x, ν' (exists_positive_trace_ratio x) = ν x := by
  classical
  refine ⟨∑ i, ∑ j, (ν (single i j 1) : ℝ) • entryLinearMap ℝ ℝ i j, fun x => ?_⟩
  conv_rhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, Rat.cast_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (x i j) = x i j • single i j (1 : ℚ) by rw [smul_single, smul_eq_mul, mul_one], map_smul,
    smul_eq_mul, Rat.cast_mul, mul_comm]
  rfl
end
theorem map_bilinear_base_change (l : ℝ →ₗ[ℚ] ℚ) (b : is_projective_tensor_power g r ℚ) (y : is_projective_tensor_power g r ℝ) : (bilinear_operation_bound (exists_positive_trace_ratio b) y).map l = bilinear_operation_bound b (y.map l) := by
  have blo_104 : Matrix.J (Fin g) ℝ = exists_positive_trace_ratio (Matrix.J (Fin g) ℚ) := by
    ext (i | i) (j | j) <;> simp [exists_positive_trace_ratio, Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  rw [bilinear_operation_bound, Matrix.map_sub _ (map_sub l), blo_104, map_mul_rat_matrix_1, map_mul_rat_matrix_1, show (exists_positive_trace_ratio b)ᵀ = exists_positive_trace_ratio bᵀ from rfl, ← matrix_transform_mul_1, map_rat_matrix_mul_2]
  rfl
theorem transpose_bilinear_operation {R : Type} [Field R] (x y : is_projective_tensor_power g r R) : (bilinear_operation_bound x y)ᵀ = bilinear_operation_bound x y := by
  simp only [bilinear_operation_bound, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

theorem projective_matrix_polynomial_condition : tensor_uniform_bound := by
  intro mean span_mul_mono aeval_eq_zero_iff_of_prime_relation average_endomorphism integral_of_derivation_valuation_bounds G g r d e _ _ h S Γ hc hconn X B y W 𝔫 hn
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hb := fun γ => real_matrix_mem_base_change (W.mem γ)
  let N : Submodule ℝ (IteratedIdealBounds r ℝ) := Submodule.span ℝ {A | (∃ x ∈ extend_matrix_subspace ℝ B, ∃ x' ∈ extend_matrix_subspace ℝ B, A = bilinear_operation_bound x x') ∨
    ∃ p ∈ S, ∃ q ∈ S, A = X.s₂ p.2.1 - X.s₂ q.2.1 ∨
      A = X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • bilinear_operation_bound (X.v p.2.1 - X.v q.2.1) y}
  have n1 : ∀ x ∈ extend_matrix_subspace ℝ B, ∀ x' ∈ extend_matrix_subspace ℝ B, bilinear_operation_bound x x' ∈ N := fun x hx x' hx' =>
    Submodule.subset_span (.inl ⟨x, hx, x', hx', rfl⟩)
  have power_growth_estimate_of_le_pow : ∀ p ∈ S, ∀ q ∈ S, X.s₂ p.2.1 - X.s₂ q.2.1 ∈ N ∧
      X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • bilinear_operation_bound (X.v p.2.1 - X.v q.2.1) y ∈ N := fun p hp q hq =>
    ⟨Submodule.subset_span (.inr ⟨p, hp, q, hq, .inl rfl⟩), Submodule.subset_span (.inr ⟨p, hp, q, hq, .inr rfl⟩)⟩
  have h_mem_1978 : ∀ A ∈ N, Aᵀ = A := fun A hA => by
    refine Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap LinearMap.id)
      |>.2 ?_ hA
    rintro A (⟨x, -, x', -, rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    · exact transpose_bilinear_operation x x'
    · exact (X.ran p hp).2.2.2.2.sub (X.ran q hq).2.2.2.2
    · exact ((X.ran p hp).2.2.2.1.sub (X.ran q hq).2.2.2.1).add (IsSymm.smul (transpose_bilinear_operation _ _) _)
  have polynomial_bound_by_sixth_power : ∀ γ, exists_positive_trace_ratio (X.c γ) + bilinear_operation_bound (exists_positive_trace_ratio (X.b γ)) y ∈ N := fun γ => by
    obtain ⟨h1, -, h2⟩ := X.law γ p0 hp0
    have h3 : X.s₁ (act_on_analytic_coordinates γ.1 p0.2.1) - _ + (2 : ℝ)⁻¹ • bilinear_operation_bound (X.v (act_on_analytic_coordinates γ.1 p0.2.1) - _) y ∈ N :=
      (power_growth_estimate_of_le_pow _ (hc.der_100 γ.1 γ.2 p0 hp0) p0 hp0).2
    have h4 := extended_subspace_stable_under_mul W.trace_span_of_paired_scalars γ _ (W.pt p0 hp0).1
    have h5 : bilinear_operation_bound (integral_matrix_over_ring ℝ (X.π γ) * X.v p0.2.1) y = bilinear_operation_bound (X.v p0.2.1) y := by
      conv_lhs => rw [← W.inv γ, block_pair_inv]
    rw [Matrix.mul_sub, W.inv] at h4
    refine Set.mem_of_eq_of_mem ?_ (N.sub_mem h3 (N.smul_mem (2 : ℝ)⁻¹ (n1 _ (hb γ) _ h4)))
    rw [h1, h2]
    simp only [block_sum_eq_reindex_1, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h5 ⊢
    rw [h5]
    module
  have key : ∀ (l : IteratedIdealBounds r ℝ →ₗ[ℝ] ℝ) (μ : is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ x' ∈ B, l (exists_positive_trace_ratio (bilinear_operation_bound x x')) = 0) →
      (∀ γ, l (exists_positive_trace_ratio (X.c γ)) = μ (X.b γ)) → ∀ A ∈ N, l A = 0 := fun l μ h1 h2 A hA => by
    obtain ⟨μ', hμ⟩ := exists_real_extension_of_rat_linear_form μ
    have h3 : ∀ x ∈ extend_matrix_subspace ℝ B, ∀ x' ∈ extend_matrix_subspace ℝ B, l (bilinear_operation_bound x x') = 0 := fun x hx =>
      extend_subspace_map_eq_span ⊥ (l ∘ₗ tensor_power_pairing ℝ x) fun x' hx' => extend_subspace_map_eq_span ⊥ (l ∘ₗ (tensor_power_pairing ℝ).flip (exists_positive_trace_ratio x'))
        (fun z hz => (congrArg l (bilinear_operation_map z x')).symm.trans (h1 z hz x' hx')) x hx
    obtain ⟨-, h4⟩ := integral_of_derivation_valuation_bounds G g r d e h S Γ hc hconn X B y W l (μ' + l ∘ₗ (tensor_power_pairing ℝ).flip y) h3 fun γ => by
      rw [map_add, h2, ← hμ]
      rfl
    refine Submodule.span_le (p := LinearMap.ker l) |>.2 ?_ hA
    rintro A (⟨x, hx, x', hx', rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    exacts [h3 x hx x' hx', (h4 p hp q hq).1, (h4 p hp q hq).2]
  obtain ⟨L, hL⟩ := (aeval_eq_zero_iff_of_prime_relation _ _).2 N fun μ hμ l => key (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ (exists_positive_trace_ratio (μ.map l))ᵀ)
    (-(l ∘ₗ (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ μᵀ ∘ₗ (tensor_power_pairing ℝ).flip y).restrictScalars ℚ ∘ₗ rational_matrix_to_real _ _))
    (fun x hx x' hx' => (trace_pairing_linear_map l μ _).trans (by
      rw [bilinear_operation_map, hμ _ (n1 _ (real_matrix_mem_base_change hx) _ (real_matrix_mem_base_change hx')), map_zero, Rat.cast_zero]))
    fun γ => (trace_pairing_linear_map l μ _).trans (congrArg _ (by
      have := hμ _ (polynomial_bound_by_sixth_power γ)
      rw [Matrix.mul_add, trace_add] at this
      rw [eq_neg_of_add_eq_zero_left this, map_neg]
      rfl))
  obtain ⟨analytic_at_of_local_condition, hlo_200⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have tan_101 : ∀ A : IteratedIdealBounds r ℚ, (exists_positive_trace_ratio A).map analytic_at_of_local_condition = A := fun A => by
    ext i j
    have := map_rat_mul analytic_at_of_local_condition (A i j) 1
    rwa [mul_one, hlo_200, mul_one] at this
  have hmem : ∀ A ∈ N, A.map analytic_at_of_local_condition ∈ L := fun A hA => ((aeval_eq_zero_iff_of_prime_relation _ _).1 L A).1 (hL ▸ hA) analytic_at_of_local_condition
  have commuting_matrix_polynomial_relation : ∀ γ : GermExpressionBound g, exists_positive_trace_ratio (integral_matrix_over_ring ℚ γ) = integral_matrix_over_ring ℝ γ := fun γ => by
    ext i j
    simp [exists_positive_trace_ratio, integral_matrix_over_ring]
  have wed_100 : ∀ γ, integral_matrix_over_ring ℚ (X.π γ) * y.map analytic_at_of_local_condition = y.map analytic_at_of_local_condition := fun γ => by rw [← map_rat_matrix_mul_2, commuting_matrix_polynomial_relation, W.inv]
  have eight_mul_sq_le_add_three_cube : ∀ γ, X.c γ + bilinear_operation_bound (X.b γ) (y.map analytic_at_of_local_condition) ∈ L := fun γ => by
    have := hmem _ (polynomial_bound_by_sixth_power γ)
    rwa [Matrix.map_add _ (map_add analytic_at_of_local_condition), tan_101, map_bilinear_base_change] at this
  generalize y.map analytic_at_of_local_condition = v₁ at wed_100 eight_mul_sq_le_add_three_cube
  have mixed_sum_le_cube : ∀ x ∈ extend_matrix_subspace ℝ B, bilinear_operation_bound x (y - exists_positive_trace_ratio v₁) ∈ N := fun x hx => mem_submodule_of_annihilator_vanishes N _ fun l hl =>
    invariant_on_matrix_extension W.comparison_of_bifiltration (l ∘ₗ (tensor_power_pairing ℝ).flip (y - exists_positive_trace_ratio v₁)) 0 0 (fun γ => by
      have h1 := hl _ (N.sub_mem (polynomial_bound_by_sixth_power γ) (hL ▸ real_matrix_mem_base_change (eight_mul_sq_le_add_three_cube γ)))
      rw [matrix_transfer_add, bilinear_operation_map, add_sub_add_left_eq_sub, block_sum_eq_reindex_1, block_sum_eq_reindex_1, ← map_sub] at h1
      exact h1.trans (sub_zero 0).symm) x hx
  obtain ⟨Y, t1, t2, matrix_submodule_bound_combined⟩ := average_endomorphism G g r d e h S Γ hc hconn X v₁
  have h_loc_1502 : Y.π = X.π := congrArg EquivariantAnalyticProjection.π t1
  have f670928 : Y.pr = X.pr := congrArg EquivariantAnalyticProjection.pr t1
  have antilinear_part_eq : Y.b = X.b := funext fun γ => by rw [(matrix_submodule_bound_combined γ).1, wed_100, add_sub_cancel_right]
  have aeval_tower_eq_eval_map : ∀ γ, Y.c γ = X.c γ + bilinear_operation_bound (X.b γ) v₁ := fun γ => by
    have h1 : bilinear_operation_bound v₁ (X.b γ + v₁) = -bilinear_operation_bound (X.b γ) v₁ := by
      rw [block_sum_eq_reindex_1, map_add, ← block_sum_eq_reindex_1, ← block_sum_eq_reindex_1, bilinear_operation_skew v₁ (X.b γ), show bilinear_operation_bound v₁ v₁ = 0 from sub_self _, add_zero]
    rw [(matrix_submodule_bound_combined γ).2, wed_100, h1]
    module
  have h_loc_17015 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ extend_matrix_subspace ℝ B := fun p hp q hq => by
    have := (extend_matrix_subspace ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
    rwa [sub_sub_sub_cancel_right] at this
  have det_eq_weight_two_minor := (span_mul_mono G d e h S Γ hc hconn g X.toEquivariantAnalyticProjection).2 𝔫 hn
  refine ⟨v₁, Y, L, ⟨t1, t2, matrix_submodule_bound_combined⟩, ⟨by rw [h_loc_1502, f670928]; exact hn, ⟨hn.sp, fun A hA => ?_, fun a ha x hx => ?_,
    fun x hx x' hx' => ?_⟩, ⟨Y.automorphy_factor_action, mean G d e h S Γ hc hconn g Y.toEquivariantAnalyticProjection, h_loc_1502 ▸ W.trace_span_of_paired_scalars,
    fun γ => ⟨antilinear_part_eq ▸ W.mem γ, aeval_tower_eq_eval_map γ ▸ eight_mul_sq_le_add_three_cube γ⟩, by rw [h_loc_1502, antilinear_part_eq]; exact W.comparison_of_bifiltration, fun l μ h1 h2 A hA => ?_⟩,
    fun p hp q hq => ?_, fun p hp => ⟨fun x hx => ⟨f670928 ▸ (W.pt p hp).2 _ (real_matrix_mem_base_change hx), ?_⟩, fun a ha => ?_⟩⟩, wed_100⟩
  · have := congrArg (fun Z => Z.map analytic_at_of_local_condition) (h_mem_1978 _ (hL ▸ real_matrix_mem_base_change hA))
    exact (tan_101 Aᵀ).symm.trans (this.trans (tan_101 A))
  · obtain ⟨s, t, rfl, -⟩ := det_eq_weight_two_minor a ha
    rw [Matrix.sum_mul]
    refine B.sum_mem fun γ _ => ?_
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
    exact B.smul_mem _ (B.sub_mem (W.trace_span_of_paired_scalars γ x hx) hx)
  · have := hmem _ (n1 _ (real_matrix_mem_base_change hx) _ (real_matrix_mem_base_change hx'))
    rwa [← bilinear_operation_map, tan_101] at this
  · obtain ⟨l', hl'⟩ := exists_real_extension_of_rat_linear_form l
    have := key l' (-μ - l ∘ₗ (tensor_power_pairing ℚ).flip v₁) (fun x hx x' hx' => by rw [hl', h1 x hx x' hx', Rat.cast_zero])
      (fun γ => by
        have h3 := h2 γ
        rw [aeval_tower_eq_eval_map, antilinear_part_eq, map_add] at h3
        rw [hl']
        refine congrArg _ (show _ = -μ _ - l (bilinear_operation_bound _ _) by linarith)) _ (hL ▸ real_matrix_mem_base_change hA)
    rwa [hl', Rat.cast_eq_zero] at this
  · rw [hL, (t2 _).1, (t2 _).1, (t2 _).2.1, (t2 _).2.1, (t2 _).2.2, (t2 _).2.2, sub_sub_sub_cancel_right]
    refine ⟨h_loc_17015 p hp q hq, Set.mem_of_eq_of_mem ?_ (N.sub_mem (power_growth_estimate_of_le_pow p hp q hq).2
      (N.smul_mem (2 : ℝ)⁻¹ (mixed_sum_le_cube _ (h_loc_17015 p hp q hq)))), (power_growth_estimate_of_le_pow p hp q hq).1⟩
    rw [bilinear_operation_skew (exists_positive_trace_ratio v₁), bilinear_operation_skew (exists_positive_trace_ratio v₁)]
    simp only [block_sum_eq_reindex_1, map_sub, LinearMap.sub_apply]
    module
  · rw [hL, (t2 _).1, bilinear_operation_skew, ← sub_add_sub_cancel _ y, block_sum_eq_reindex_1, map_add]
    exact N.neg_mem (N.add_mem (n1 _ (real_matrix_mem_base_change hx) _ (W.pt p hp).1) (mixed_sum_le_cube _ (real_matrix_mem_base_change hx)))
  · obtain ⟨s, t, rfl, -⟩ := det_eq_weight_two_minor a ha
    rw [(t2 _).1, show toR _ = rational_matrix_to_real _ _ _ from rfl, map_sum, Matrix.sum_mul]
    refine Submodule.sum_mem _ fun γ _ => ?_
    have h1 := (extend_matrix_subspace ℝ B).sub_mem (extended_subspace_stable_under_mul W.trace_span_of_paired_scalars γ _ (W.pt p hp).1) (W.pt p hp).1
    rw [Matrix.mul_sub, W.inv, sub_sub_sub_cancel_right] at h1
    rw [show rational_matrix_to_real _ _ _ = exists_positive_trace_ratio _ from rfl, real_matrix_map_smul, trace_ratio_sub, ← integral_matrix_one_1 ℚ, commuting_matrix_polynomial_relation, commuting_matrix_polynomial_relation, integral_matrix_one_1, Matrix.smul_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← real_lift_mul, wed_100, sub_sub_sub_cancel_right]
    exact Submodule.smul_mem _ _ h1

end is_admissible_matrix.holds_for_admissible_forms

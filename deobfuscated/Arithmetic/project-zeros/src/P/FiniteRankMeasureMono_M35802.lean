module

public import P.ModelPairSubobject_M62985
public import P.RelAntitoneRight_M18295
public import P.NatDegreeIndexedPolynomialLe_M58709

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

namespace PrimeMatrixPolynomials

variable {A : DenseRationalPlaceSystem} {k : ℕ}

theorem aeval_ne_zero_of_invariant_specialization (F : IntegralNodeData A k) (v : Fin k) : F.scaled_ball_mean_le_integral v ≠ 0 := by
  unfold IntegralNodeData.scaled_ball_mean_le_integral IntegralNodeData.indexed_int_polynomial
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem lie_coordinate_mul_vec_injective (F : IntegralNodeData A k) : Function.Injective F.lie_coordinate_transform.mulVec := by
  intro x y hxy
  funext exists_uniform_adjoint_residual_bound
  obtain ⟨Q, hQ⟩ := column_selection_eq F exists_uniform_adjoint_residual_bound.2
  have h := congrArg Q.mulVec hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.smul_mulVec, Matrix.smul_mulVec] at h
  have hc : F.scaled_ball_mean_le_integral exists_uniform_adjoint_residual_bound.2 ^ (2 * (2 * F.local_pair_relation)) ≠ 0 := pow_ne_zero _ (aeval_ne_zero_of_invariant_specialization F exists_uniform_adjoint_residual_bound.2)
  have h2 := congrFun (smul_right_injective _ hc h) exists_uniform_adjoint_residual_bound.1
  simpa [Matrix.mulVec, dotProduct, complexity_select_option] using h2

theorem fin_104 {ι : Type} [Fintype ι] {U U' : A.M.Sub ι} (h : U ≤ U') : Fin_101.eta_100 U ≤ Fin_101.eta_100 U' := by
  unfold Fin_101.eta_100
  refine ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) ?_
  have h1 := RelativeSubmoduleMeasure.rel_inf_le_2 _ U' ⊥ U
  rwa [inf_eq_right.2 h, inf_comm, A.M.rel_inf_right] at h1

end PrimeMatrixPolynomials

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem local_matrix_error_update_le (ℓ : Nat.Primes) (T T' : Fin k → A.M.Sub (Fin (2 * F.local_pair_relation))) (v : Fin k)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.local_matrix_error ℓ F.lie_coordinate_transform (int_102.Sub.wei_100 T) ≤ A.local_matrix_error ℓ F.lie_coordinate_transform (int_102.Sub.wei_100 T') +
      ENNReal.ofReal (F.prime_coordinate_weight_2 ℓ v * (Fin_101.eta_100 (T v) - Fin_101.eta_100 (T' v))) := by
  obtain ⟨Q, hQ⟩ := PrimeMatrixPolynomials.column_selection_eq F v
  have hd := PrimeMatrixPolynomials.aeval_ne_zero_of_invariant_specialization F v
  have h := PrimeMatrixPolynomials.map_product_mono_at ℓ F.lie_coordinate_transform Q (pow_ne_zero (2 * (2 * F.local_pair_relation)) hd) v hQ T T' hoff hle
  have he : (padicValInt ℓ (F.scaled_ball_mean_le_integral v ^ (2 * (2 * F.local_pair_relation))) : ℝ) = F.prime_coordinate_weight_2 ℓ v := by
    haveI := Fact.mk ℓ.2
    have hp : padicValInt ℓ (F.scaled_ball_mean_le_integral v ^ (2 * (2 * F.local_pair_relation))) = 2 * (2 * F.local_pair_relation) * padicValInt ℓ (F.scaled_ball_mean_le_integral v) := by
      simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [hp]
    unfold IntegralNodeData.prime_coordinate_weight_2
    push_cast
    ring
  rwa [he] at h

theorem local_matrix_error_additive_bound (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation)
    {B : ℕ → SaturatedSiegelFamilyData A.M} (hB : Antitone B) (hfin : ∀ i, (B i).polynomial_measure_principle) :
    A.local_matrix_error ℓ F.lie_coordinate_transform (F.model_pair_submodule b B) ≤
      A.local_matrix_error ℓ F.lie_coordinate_transform F.S + ENNReal.ofReal (∑ v, F.prime_coordinate_weight_2 ℓ v * F.delta b B v) := by
  classical
  let U : Finset (Fin k) → Fin k → A.M.Sub (Fin (2 * F.local_pair_relation)) := fun s w =>
    if w ∈ s then F.model_pair_subobject b B w ⊓ exists_common_integral_basis (F.E.z w) F.local_pair_relation else F.model_pair_subobject b B w
  have he0 : ∀ v, 0 ≤ F.prime_coordinate_weight_2 ℓ v := fun v => by
    unfold IntegralNodeData.prime_coordinate_weight_2
    positivity
  have has_matrix_derivative_at_ratio : ∀ v, 0 ≤ F.delta b B v := fun v =>
    sub_nonneg.2 (PrimeMatrixPolynomials.fin_104 inf_le_left)
  have exists_square_parameter_configuration : ∀ s : Finset (Fin k), A.local_matrix_error ℓ F.lie_coordinate_transform (int_102.Sub.wei_100 (U ∅)) ≤
      A.local_matrix_error ℓ F.lie_coordinate_transform (int_102.Sub.wei_100 (U s)) + ENNReal.ofReal (∑ v ∈ s, F.prime_coordinate_weight_2 ℓ v * F.delta b B v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hoff : ∀ w, w ≠ a → U (insert a s) w = U s w := fun w hw => by
        simp only [U, Finset.mem_insert, hw, false_or]
      have hle : U (insert a s) a ≤ U s a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        exact inf_le_left
      have hlg : Fin_101.eta_100 (U s a) - Fin_101.eta_100 (U (insert a s) a) = F.delta b B a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        rfl
      have h1 := F.local_matrix_error_update_le ℓ (U s) (U (insert a s)) a hoff hle
      rw [hlg] at h1
      calc A.local_matrix_error ℓ F.lie_coordinate_transform (int_102.Sub.wei_100 (U ∅))
          ≤ A.local_matrix_error ℓ F.lie_coordinate_transform (int_102.Sub.wei_100 (U s)) + ENNReal.ofReal (∑ v ∈ s, F.prime_coordinate_weight_2 ℓ v * F.delta b B v) := ih
        _ ≤ A.local_matrix_error ℓ F.lie_coordinate_transform (int_102.Sub.wei_100 (U (insert a s))) + ENNReal.ofReal (F.prime_coordinate_weight_2 ℓ a * F.delta b B a) +
            ENNReal.ofReal (∑ v ∈ s, F.prime_coordinate_weight_2 ℓ v * F.delta b B v) := add_le_add h1 le_rfl
        _ = A.local_matrix_error ℓ F.lie_coordinate_transform (int_102.Sub.wei_100 (U (insert a s))) +
            ENNReal.ofReal (∑ v ∈ insert a s, F.prime_coordinate_weight_2 ℓ v * F.delta b B v) := by
          rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg (he0 a) (has_matrix_derivative_at_ratio a))
            (Finset.sum_nonneg fun v _ => mul_nonneg (he0 v) (has_matrix_derivative_at_ratio v)), Finset.sum_insert ha]
  have h0 : int_102.Sub.wei_100 (U ∅) = F.model_pair_submodule b B := by
    unfold IntegralNodeData.model_pair_submodule
    congr 1
  have hS : int_102.Sub.wei_100 (U Finset.univ) ≤ F.S := int_102.Sub.weighted_product_mono fun w => by
    simp only [U, Finset.mem_univ, if_true]
    exact inf_le_right
  rw [← h0]
  calc A.local_matrix_error ℓ F.lie_coordinate_transform (int_102.Sub.wei_100 (U ∅))
      ≤ A.local_matrix_error ℓ F.lie_coordinate_transform (int_102.Sub.wei_100 (U Finset.univ)) +
          ENNReal.ofReal (∑ v, F.prime_coordinate_weight_2 ℓ v * F.delta b B v) := exists_square_parameter_configuration Finset.univ
    _ ≤ A.local_matrix_error ℓ F.lie_coordinate_transform F.S + ENNReal.ofReal (∑ v, F.prime_coordinate_weight_2 ℓ v * F.delta b B v) :=
        add_le_add (local_matrix_error_mono ℓ (PrimeMatrixPolynomials.lie_coordinate_mul_vec_injective F) hS) le_rfl

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions

module

public import P.ModelPairSubobject_M62985
public import P.RelEqMapAddKernel_M41945

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimePolynomial_1

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)


theorem det_ne_zero_2 (v : Fin k) : (F.E.g v).det ≠ 0 := by
  have h1 := (Int.castRingHom ℚ).map_det (F.E.exists_factorial_unit_threshold_of_std v)
  rw [RingHom.mapMatrix_apply, F.E.one v] at h1
  rw [F.E.cast v]
  have : (cast_int_matrix ℚ (F.E.exists_factorial_unit_threshold_of_std v)).det = 1 := by simpa [cast_int_matrix] using h1.symm
  rw [this]; exact one_ne_zero

theorem map_indeterminate_coefficient_matrix (b : ℕ) :
    cast_int_matrix ℚ (rectangular_polynomial_matrix (Polynomial.X : ℤ[X]) b b) = rectangular_polynomial_matrix (Polynomial.X : ℚ[X]) b b := by
  ext r j
  simp only [cast_int_matrix, Matrix.map_apply, rectangular_polynomial_matrix, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem period_discriminant_ne_zero (v : Fin k) : F.scaled_ball_mean_le_integral v ≠ 0 := by
  unfold IntegralNodeData.scaled_ball_mean_le_integral IntegralNodeData.indexed_int_polynomial
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem padic_val_int_pow (ℓ : Nat.Primes) (d : ℤ) (i : ℕ) :
    padicValInt ℓ (d ^ i) = i * padicValInt ℓ d := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  unfold padicValInt
  rw [Int.natAbs_pow]
  exact padicValNat.pow _ i

theorem shifted_polynomial_pow_coeff_zero (v : Fin k) (i : ℕ) :
    (((F.indexed_int_polynomial v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 = F.scaled_ball_mean_le_integral v ^ i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_comp]
  simp [IntegralNodeData.scaled_ball_mean_le_integral]

theorem local_relation_coefficient_map (ℓ : Nat.Primes) (𝔟 : SaturatedSiegelFamilyData A.M) (b i : ℕ) :
    (A.pl ℓ).T.rel (int_102.Sub.wei_100 fun v => A.disjoint_average_norm_dist_bounds ℓ (𝔟.exists_glued_residue_data (F.E.g v) b))
        (int_102.Sub.wei_100 fun v => (A.disjoint_average_norm_dist_bounds ℓ (𝔟.exists_glued_residue_data (F.E.g v) b)).map
          (rectangular_polynomial_matrix (((F.indexed_int_polynomial v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal (𝔟.exi_111 * (i * b) * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ)) := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [RelativeSubmoduleMeasure.rel_product_eq_sum]
  have key : ∀ v, (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (𝔟.exists_glued_residue_data (F.E.g v) b))
      ((A.disjoint_average_norm_dist_bounds ℓ (𝔟.exists_glued_residue_data (F.E.g v) b)).map
        (rectangular_polynomial_matrix (((F.indexed_int_polynomial v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal ((i * (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ)) * Fin_101.eta_100 (𝔟.exists_glued_residue_data (F.E.g v) b)) := by
    intro v
    have blo_104 : ((𝔟.exists_glued_residue_data (F.E.g v) b).map (cast_int_matrix ℚ (rectangular_polynomial_matrix (Polynomial.X : ℤ[X]) b b)) :
        A.M.Sub (Fin b)) ≤ 𝔟.exists_glued_residue_data (F.E.g v) b := by
      rw [map_indeterminate_coefficient_matrix]; exact SaturatedSiegelFamilyData.analytic_expansion_mul 𝔟 (det_ne_zero_2 F v) _ b
    have hf : (((F.indexed_int_polynomial v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 ≠ 0 := by
      rw [shifted_polynomial_pow_coeff_zero F]; exact pow_ne_zero _ (period_discriminant_ne_zero F v)
    rw [ideal_average_estimate ℓ blo_104 hf, shifted_polynomial_pow_coeff_zero F, padic_val_int_pow ℓ]
    push_cast; ring_nf
  simp_rw [key]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (by positivity) (Fin_101.subspace_measure_nonneg_1 _)]
  congr 1
  simp_rw [SaturatedSiegelFamilyData.rank_glued_eq_mul 𝔟 (det_ne_zero_2 F _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimePolynomial_1

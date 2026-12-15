import P.PositiveDefiniteAdjointIdentity_M63514
import P.PowMulMemOfSpanMulLe_M71550
import P.ExistsUniformTraceBound_M57288

namespace NumberFieldEmbeddings_1

open Matrix LinearIndependenceBounds ind_102

private theorem computable_growth_index_bound : Computable growth_index_bound := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := val_166.pow (val_166.add .id (.const 2)) .id
  have hd : Computable matrix_growth_bound_2 :=
    val_166.counting_profile_condition_factorial (val_166.mul (val_166.counting_profile_condition_factorial .id) (val_166.pow (val_166.add (val_166.mul .id .id) (.const 1)) .id))
  have hi : Computable matrix_norm_cutoff := val_166.pow (val_166.add (val_166.mul (val_166.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable matrix_norm_scale := val_166.mul (val_166.mul (.const 2) hi) (val_166.counting_profile_condition_factorial hi)
  exact val_166.mul (val_166.counting_profile_condition_factorial .id)
    (val_166.pow (val_166.add (val_166.mul hc (val_166.mul .id (val_166.mul (val_166.mul hd (val_166.mul hc hρ)) hρ))) (.const 1)) .id)

theorem valuation_cover_of_finite_data : matrix_factorization_condition := by
  refine ⟨fun t => growth_index_bound (t * t), computable_growth_index_bound.comp (val_166.mul .id .id),
    fun κ _ _ j E t hκ hE hS e he eval_product_coeff_relation => ?_⟩
  obtain ⟨F, adjoint, norm⟩ := hE.positive_definite_adjoint_identity
  have matrix_condition_of_level_bound : F.frame_index_condition (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (integral_matrix_subring j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := matrix_condition_of_level_bound.exists_adjoint_frame
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext eval_product_coeff_relation)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (growth_index_bound (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy => ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

end NumberFieldEmbeddings_1

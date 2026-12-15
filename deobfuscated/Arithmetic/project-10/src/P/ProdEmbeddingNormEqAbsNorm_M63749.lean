module
public import P.GeneralPosition_M20894

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.Loc
open NumberField

theorem norm_embedding_le_house_3 {L : Type} [Field L] [NumberField L] (φ : L →+* ℂ) (x : L) :
    ‖φ x‖ ≤ house x := by
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ φ

theorem prod_embedding_norm_eq_abs_norm {L : Type} [Field L] [NumberField L] (y : 𝓞 L) :
    ∏ σ : L →ₐ[ℚ] ℂ, ‖σ (y : L)‖ = |((Algebra.norm ℤ y : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : L) := Algebra.coe_norm_int y
  have h2 : |((Algebra.norm ℤ y : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (y : L))‖ := by
    rw [← h1]
    simp
  rw [h2, Algebra.norm_eq_prod_embeddings ℚ ℂ (y : L), norm_prod]

theorem number_field_integrality_23 : algebraic_integer_property := by
  intro L _ _ δ x H hδ hx hx0 hH h_loc_2879
  classical
  let y : 𝓞 L := ⟨x, hx⟩
  have hyx : (y : L) = x := rfl
  have hy0 : y ≠ 0 := by
    intro h
    apply hx0
    rw [← hyx, h]
    simp
  have hm0 : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy0
  have height_bound_prod := prod_embedding_norm_eq_abs_norm y
  have hd : Fintype.card (L →ₐ[ℚ] ℂ) = Module.finrank ℚ L := AlgHom.card ℚ L ℂ
  have hle : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (y : L)‖ ≤ Real.exp H :=
    fun σ => (norm_embedding_le_house_3 σ.toRingHom x).trans h_loc_2879
  refine ⟨(Algebra.norm ℤ y).natAbs, Int.natAbs_pos.mpr hm0, ?_, ?_, ?_⟩
  · have hN : (((Algebra.norm ℤ y).natAbs : ℕ) : ℝ) ≤ Real.exp H ^ Module.finrank ℚ L := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← height_bound_prod, ← hd, ← Finset.card_univ, ← Finset.prod_const]
      gcongr with σ
      exact hle σ
    have h_le_1119 : (0 : ℝ) < ((Algebra.norm ℤ y).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr hm0
    calc Real.log ((Algebra.norm ℤ y).natAbs : ℝ)
        ≤ Real.log (Real.exp H ^ Module.finrank ℚ L) := Real.log_le_log h_le_1119 hN
      _ = Module.finrank ℚ L * H := by rw [Real.log_pow, Real.log_exp]
      _ ≤ δ * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hδ) hH
  · obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {y}))
    rw [Ideal.absNorm_span_singleton] at hz
    have h_mem_2075 : (((Algebra.norm ℤ y).natAbs : ℕ) : L) = (z : L) * x := by
      rw [← hyx]
      have := congrArg (fun t : 𝓞 L => (t : L)) hz
      simpa using this.symm
    have height_ratio_le : (((Algebra.norm ℤ y).natAbs : ℕ) : L) / x = (z : L) := by
      rw [div_eq_iff hx0, h_mem_2075]
    rw [height_ratio_le]
    exact z.isIntegral_coe
  · intro τ
    let τ' : L →ₐ[ℚ] ℂ := τ.toRatAlgHom
    have hτ : τ' (y : L) = τ x := rfl
    have hsplit : ‖τ' (y : L)‖ * ∏ σ ∈ (Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ', ‖σ (y : L)‖ = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ (y : L)‖ :=
      Finset.mul_prod_erase _ (fun σ : L →ₐ[ℚ] ℂ => ‖σ (y : L)‖) (Finset.mem_univ τ')
    have hk : ((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card ≤ Module.finrank ℚ L := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hd]
      exact Nat.sub_le _ _
    have h_le_3415 : (((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card : ℝ) ≤ δ := by exact_mod_cast hk.trans hδ
    have h_mem_588 : ∏ σ ∈ (Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ', ‖σ (y : L)‖ ≤ Real.exp H ^ ((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card := by
      rw [← Finset.prod_const]
      gcongr with σ
      exact hle σ
    have bounded_field_representation_one : (1 : ℝ) ≤ |((Algebra.norm ℤ y : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have key : 1 ≤ ‖τ x‖ * Real.exp (((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card * H) := by
      rw [Real.exp_nat_mul, ← hτ]
      calc (1 : ℝ) ≤ |((Algebra.norm ℤ y : ℤ) : ℝ)| := bounded_field_representation_one
        _ = ‖τ' (y : L)‖ * ∏ σ ∈ (Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ', ‖σ (y : L)‖ := by rw [hsplit, height_bound_prod]
        _ ≤ ‖τ' (y : L)‖ * Real.exp H ^ ((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card :=
          mul_le_mul_of_nonneg_left h_mem_588 (norm_nonneg _)
    have hinv : Real.exp (((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card * H) *
        Real.exp (-(((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card * H)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_right key (Real.exp_pos (-(((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card * H))).le
    rw [one_mul, mul_assoc, hinv, mul_one] at h3
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) h3
    exact mul_le_mul_of_nonneg_right h_le_3415 hH

end w_arith.exists_symplectic_action_with_shift.Loc

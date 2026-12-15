import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

namespace dedekind_absolute_value_property

open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

def ex (P : FinitePlaceParameters F) (l : FinitePlace F) : ℕ :=
  multiplicity l.maximalIdeal.asIdeal (Ideal.span {((P.p l : ℕ) : 𝓞 F)})

lemma one_lt_abs_norm_maximal_ideal (l : FinitePlace F) : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal

lemma place_mul_norm_pow_eq_one (P : FinitePlaceParameters F) (l : FinitePlace F) :
    l (P.p l : F) * (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l = 1 := by
  have hx : ((P.p l : ℕ) : 𝓞 F) ≠ 0 := by exact_mod_cast (P.prime l).ne_zero
  have := FinitePlace.apply_mul_absNorm_pow_eq_one l hx
  simpa [ex] using this

lemma one_le_ex (P : FinitePlaceParameters F) (l : FinitePlace F) : 1 ≤ ex P l := by
  by_contra h
  have h0 : ex P l = 0 := by omega
  have := place_mul_norm_pow_eq_one P l
  rw [h0, pow_zero, mul_one] at this
  have := P.lt l
  linarith

lemma bounded_interpolation_coordinate_bound (P : FinitePlaceParameters F) (l : FinitePlace F) :
    P.exists_integral_tuple_nonvanishing l = ((ex P l - 1 : ℕ) : ℝ) * sum_sq_norm_inner_matrix_mul_vec_eq l := by
  have hN : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := one_lt_abs_norm_maximal_ideal l
  have lie_103 : (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by linarith
  have hp := place_mul_norm_pow_eq_one P l
  have hm := one_le_ex P l
  have h_loc_17970 : l (P.p l : F) = ((Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l)⁻¹ :=
    eq_inv_of_mul_eq_one_left hp
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-sum_sq_norm_inner_matrix_mul_vec_eq l) = (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ)⁻¹ := by
    rw [sum_sq_norm_inner_matrix_mul_vec_eq, Real.exp_neg, Real.exp_log lie_103]
  obtain ⟨k, hk⟩ : ∃ k, ex P l = k + 1 := ⟨ex P l - 1, by omega⟩
  unfold FinitePlaceParameters.exists_integral_tuple_nonvanishing
  rw [map_div₀, P.size l, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_17970, hk, Nat.add_sub_cancel, sum_sq_norm_inner_matrix_mul_vec_eq, ← Real.log_pow]
  congr 1
  rw [pow_succ]
  field_simp

lemma maximal_ideal_pow_dvd_different (P : FinitePlaceParameters F) (l : FinitePlace F) :
    l.maximalIdeal.asIdeal ^ (ex P l - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  have : Fact (P.p l).Prime := ⟨P.prime l⟩
  refine pow_sub_one_dvd_differentIdeal (A := ℤ) (p := Ideal.span {((P.p l : ℕ) : ℤ)})
    _ _ ?_ ?_
  · simp [(P.prime l).ne_zero]
  · rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact pow_multiplicity_dvd _ _

end dedekind_absolute_value_property

theorem dedekind_absolute_value_property : archimedean_height_bound_3 := by
  intro F _ _ P
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hS : (Function.support P.exists_integral_tuple_nonvanishing).Finite := by
    have hfin := Ideal.finite_factors (R := 𝓞 F) (I := differentIdeal ℤ (𝓞 F)) hD
    refine (hfin.preimage FinitePlace.maximalIdeal_injective.injOn).subset ?_
    intro l hl
    simp only [Function.mem_support, Set.mem_preimage, Set.mem_ofPred_eq] at hl ⊢
    rw [dedekind_absolute_value_property.bounded_interpolation_coordinate_bound] at hl
    have h1 : dedekind_absolute_value_property.ex P l - 1 ≠ 0 := by
      intro h; apply hl; simp [h]
    exact (dvd_pow_self _ h1).trans (dedekind_absolute_value_property.maximal_ideal_pow_dvd_different P l)
  refine ⟨hS, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hS.coe_toFinset.symm.subset]
  set s := hS.toFinset
  have height_bound_prod : (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (dedekind_absolute_value_property.ex P l - 1)) ∣
      differentIdeal ℤ (𝓞 F) := by
    refine Finset.prod_dvd_of_coprime ?_ (fun l _ => dedekind_absolute_value_property.maximal_ideal_pow_dvd_different P l)
    intro a _ b _ hab
    refine IsCoprime.pow ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne a.maximalIdeal.isMaximal b.maximalIdeal.isMaximal
      (fun h => hab (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)))
  have hn : Ideal.absNorm (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (dedekind_absolute_value_property.ex P l - 1)) ∣
      (discr F).natAbs := by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd height_bound_prod)
  rw [map_prod] at hn
  simp only [map_pow] at hn
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) hn
  have hpos : ∀ l : FinitePlace F, (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal :=
    fun l => by linarith [dedekind_absolute_value_property.one_lt_abs_norm_maximal_ideal l]
  have hsum : ∑ l ∈ s, P.exists_integral_tuple_nonvanishing l = Real.log (((∏ l ∈ s,
      Ideal.absNorm l.maximalIdeal.asIdeal ^ (dedekind_absolute_value_property.ex P l - 1) : ℕ) : ℝ)) := by
    push_cast
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [dedekind_absolute_value_property.bounded_interpolation_coordinate_bound, Real.log_pow, sum_sq_norm_inner_matrix_mul_vec_eq]
    · intro l _
      exact pow_ne_zero _ (hpos l).ne'
  rw [hsum, algebraic_dependence_over_tower]
  have hd : (((discr F).natAbs : ℕ) : ℝ) = |(discr F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hd]
  apply Real.log_le_log
  · push_cast
    exact Finset.prod_pos fun l _ => pow_pos (hpos l) _
  · exact_mod_cast hle

end w_arith.ValuedFieldExtensions_5.valued_extension_condition

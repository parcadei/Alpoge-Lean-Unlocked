import P.DiscriminantNormLowerEstimate_M59846
import P.MixedNormSqEqSum_M77580
import P.LinearIndependentOfCoordinates_M15145
import P.LatticeBasisComparison_M92255
import P.DimensionFactorLeExp_M92272

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem abs_norm_codifferent_eq_inv_abs_discr :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) = |(discr F : ℚ)|⁻¹ := by
  have h := congrArg FractionalIdeal.absNorm (coeIdeal_differentIdeal ℤ ℚ F (𝓞 F))
  rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), map_inv₀] at h
  rw [← inv_inv (FractionalIdeal.absNorm _), ← h]
  simp [Nat.cast_natAbs]

theorem discriminant_dual_norm :
    6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
        (finrank ℚ F : ℝ)⁻¹ *
      (6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹) = 36 := by
  have hD0 : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
  have hs : √|(discr F : ℝ)| * (√|(discr F : ℝ)| * |(discr F : ℝ)|⁻¹) = 1 := by
    rw [← mul_assoc, Real.mul_self_sqrt hD0.le, mul_inv_cancel₀ hD0.ne']
  rw [FractionalIdeal.absNorm_one, abs_norm_codifferent_eq_inv_abs_discr]
  push_cast
  rw [mul_one, div_mul_div_comm, ← Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), hs, Real.one_rpow]
  norm_num

theorem exists_integer_pair_basis (wide : simultaneous_fractional_ideal_approximation) (reduced : integral_local_model_condition) (hd : 2 ≤ finrank ℚ F) :
    ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ring_of_integers_pair_basis_condition e := by
  have hI' : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  obtain ⟨x, ε, hε, h1, h2⟩ := wide F 1 _ one_ne_zero hI'
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := Module.finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  let v : Basis (Fin (finrank ℚ F + finrank ℚ F)) ℤ (𝓞 F × 𝓞 F) := (ω.prod ω).reindex finSumFinEquiv
  let ψ : 𝓞 F × 𝓞 F →+ complex_field_data F := (finite_polynomial_system_estimate F x ε).comp
    ((algebraMap (𝓞 F) F).toAddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom)
  have hψ (p : 𝓞 F × 𝓞 F) : ψ p = finite_polynomial_system_estimate F x ε ((p.1 : F), (p.2 : F)) := rfl
  let b : Fin (finrank ℚ F + finrank ℚ F) → complex_field_data F := fun i => finite_polynomial_system_estimate F x ε (((v i).1 : F), ((v i).2 : F))
  have hb : LinearIndependent ℝ b := linear_independent_of_coordinates x hε.ne' v
  have hlo_136 : Submodule.span ℤ (Set.range b) =
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => finite_polynomial_system_estimate F x ε ((p.1 : F), (p.2 : F))) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact (exists_integral_pair_iff x ε v _).2 ⟨p, rfl⟩
  set ρ := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
    (finrank ℚ F : ℝ)⁻¹ with hρ
  set ρ' := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹ with h_loc_17569
  have h_loc_8969 : ρ * ρ' = 36 := discriminant_dual_norm
  have h_lt_505 : 0 ≤ ρ := by
    rw [hρ, FractionalIdeal.absNorm_one]
    positivity
  have h_lt_1294 : 0 ≤ ρ' := by
    rw [h_loc_17569, abs_norm_codifferent_eq_inv_abs_discr]
    push_cast
    positivity
  have eva_108 (p : 𝓞 F × 𝓞 F) (hp : finite_polynomial_system_estimate F x ε ((p.1 : F), (p.2 : F)) ≠ 0) : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (by rw [h.1, h.2, Prod.mk_zero_zero, map_zero])
  have h_loc_3002 : ∀ z ∈ Submodule.span ℤ (Set.range b), z ≠ 0 → 1 ≤ ρ * ‖z‖ := by
    intro z hz h_loc_8439
    obtain ⟨p, rfl⟩ := (exists_integral_pair_iff x ε v z).1 hz
    exact discriminant_norm_lower_estimate hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) (eva_108 p h_loc_8439)
  have h_loc_16134 : ∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → lattice_vector_condition (Submodule.span ℤ (Set.range b)) y →
      1 ≤ ρ' * ‖y‖ := by
    intro y _ hy0 hy
    rw [hlo_136] at hy
    obtain ⟨a, ha, c, hc, hac, hle⟩ := exists_dual_ideal_element x hε y hy0 hy
    exact (discriminant_norm_lower_estimate hε h2 ha hc hac).trans (mul_le_mul_of_nonneg_left hle h_lt_1294)
  obtain ⟨b', h_loc_12334, hlen, h_loc_18213⟩ := reduced (complex_field_data F) _ b ρ ρ' hb h_loc_3002 h_loc_16134
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hp1 : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
      by_contra h
      push Not at h
      exact hp0 (Prod.ext (by simpa using h.1) (by simpa using h.2))
    have := discriminant_norm_lower_estimate hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) hp1
    rw [← hψ, hp, norm_zero, mul_zero] at this
    linarith
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := lattice_basis_comparison ψ hinj v hb b' h_loc_12334
  refine ⟨e'.reindex finSumFinEquiv.symm, fun a i j => ?_⟩
  simp only [Basis.reindex_apply, Basis.repr_reindex_apply, Equiv.symm_symm]
  generalize finSumFinEquiv i = i'
  generalize finSumFinEquiv j = j'
  set c : Fin (finrank ℚ F + finrank ℚ F) → ℝ := fun k => (e'.repr (a • e' j') k : ℝ) with hc
  have hsum : ∑ k, c k • b' k = ψ (a • e' j') := by
    conv_rhs => rw [← e'.sum_repr (a • e' j')]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, lie_bracket_eq_zero_of_ne k, hc, Int.cast_smul_eq_zsmul]
  have hmul : ψ (a • e' j') = finite_polynomial_system_estimate F x ε ((a : F) * (e' j').1, (a : F) * (e' j').2) := by
    rw [hψ]
    simp
  have hj : ‖ψ (a • e' j')‖ ≤ house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
      (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ') := by
    rw [hmul]
    refine (norm_scaled_pair_le x ε _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
    rw [← hψ, lie_bracket_eq_zero_of_ne j']
    exact hlen j'
  have hK : 0 ≤ (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
      Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) := by
    positivity
  change |c i'| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)
  calc |c i'| ≤ _ := h_loc_18213 c i'
    _ ≤ _ * ρ * (house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
        (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ')) := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left hj (mul_nonneg hK h_lt_505)
    _ = 36 * (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
        Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) *
        (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * house (a : F) := by
      rw [← h_loc_8969]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (house_nonneg _)
      have := dimension_factor_le_exp (finrank ℚ F) hd
      simpa only [mul_assoc] using this

end w_arith.AllDegreesForm_1

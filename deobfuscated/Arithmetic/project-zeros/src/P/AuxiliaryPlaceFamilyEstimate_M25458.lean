module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.RealSliceIndexUnique_M15119

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisFamilySize

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem auxiliary_place_family_estimate {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
    (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (p : R.supp) {κ : Type} [Fintype κ]
    {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ} (h : (R.L' p).GaloisCountingBounds GeneratedFunctionAlgebra.a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : (R.L' p).flat GeneratedFunctionAlgebra.a₀ (S k) τ j ≠ 0) : (R.L' p).measure_scale_2 j ≤ GeneratedFunctionAlgebra.a₀ := by
  set E := R.L' p with hE
  have hη := E.g.inv_sq_pos
  have hβ := E.g.beta_condition
  have hN := E.two_le_threshold
  have ha0 : 0 < GeneratedFunctionAlgebra.a₀ := h.initial_coeff_pos
  set μ := E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant with hμ
  have h_loc_9686 : μ ∈ E.real_slice j := ArithmeticDistributions.measure_scale_mul_exp_mem_slice E j
  have hμ0 : 0 < μ := mul_pos (mul_pos hβ (Real.exp_pos _)) (Real.exp_pos _)
  have hS : S k τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ)) ≠ 0 := by
    have h1 : 1 ≤ sInf ((fun ν => S k τ (Real.log (GeneratedFunctionAlgebra.a₀ / ν))) '' E.real_slice j) := by
      by_contra hlt
      push_neg at hlt
      exact hf (Nat.floor_eq_zero.mpr hlt)
    have hbdd : BddBelow ((fun ν => S k τ (Real.log (GeneratedFunctionAlgebra.a₀ / ν))) '' E.real_slice j) :=
      ⟨0, by rintro _ ⟨ν, -, rfl⟩; exact h.nonneg k τ _⟩
    have h2 : sInf ((fun ν => S k τ (Real.log (GeneratedFunctionAlgebra.a₀ / ν))) '' E.real_slice j) ≤ S k τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ)) :=
      csInf_le hbdd ⟨μ, h_loc_9686, rfl⟩
    intro h0
    rw [h0] at h2
    linarith
  obtain ⟨-, hsupp⟩ := h.supp k τ _ hS
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : GeneratedFunctionAlgebra.a₀ * Real.exp (-Real.log (GeneratedFunctionAlgebra.a₀ / μ)) = μ := by
    have h_loc_12293 : GeneratedFunctionAlgebra.a₀ ≠ 0 := ha0.ne'
    have h_ne_zero_457 : μ ≠ 0 := hμ0.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha0 hμ0)]
    field_simp
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at hsupp
  have hk : j + 1 ≤ E.preserves_product_and_polynomial - E.m₁ := by
    have h4 : Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.arithmetic_measure_constant) ≤ Real.exp (((E.preserves_product_and_polynomial - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
      have h3 : E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.arithmetic_measure_constant) ≤
          E.g.β * Real.exp (((E.preserves_product_and_polynomial - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
        rw [Real.exp_add, ← mul_assoc]
        exact hsupp
      exact le_of_mul_le_mul_left h3 hβ
    rw [Real.exp_le_exp] at h4
    have hl : E.arithmetic_measure_constant = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
    rw [hl] at h4
    have h5 : ((j : ℝ) * E.N₁ + (E.N₁ - 1)) * E.g.η ≤ (((E.preserves_product_and_polynomial - E.m₁ : ℕ) : ℝ) * E.N₁) * E.g.η := by
      linarith
    have abv_100 := le_of_mul_le_mul_right h5 hη
    by_contra hlt
    push_neg at hlt
    have h7 : ((E.preserves_product_and_polynomial - E.m₁ : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have hN' : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ E.N₁)]
  have h_lt_840 : (j : ℝ) ≤ (E.preserves_product_and_polynomial : ℝ) - 1 - E.m₁ := by
    have h_loc_9582 : j + 1 + E.m₁ ≤ E.preserves_product_and_polynomial := by omega
    have h_loc_102 : ((j + 1 + E.m₁ : ℕ) : ℝ) ≤ E.preserves_product_and_polynomial := by exact_mod_cast h_loc_9582
    push_cast at h_loc_102
    linarith
  have lie_103 : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have h_mem_1689 : E.g.β = R.β := R.place_beta_eq p.1 p.2
  have hmono : E.measure_scale_2 j ≤ E.g.β * Real.exp (((E.preserves_product_and_polynomial : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_lt_840 lie_103) hη.le)) hβ.le
  have htop : E.g.β * Real.exp (((E.preserves_product_and_polynomial : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) < GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := by
    rw [h_mem_1689]
    exact R.prime_exp_bound p.1 p.2
  have ha : GeneratedFunctionAlgebra.a₀ = GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := rfl
  rw [ha]
  exact (hmono.trans_lt htop).le

end ExtendedRiemannHypothesis_1.GaloisFamilySize

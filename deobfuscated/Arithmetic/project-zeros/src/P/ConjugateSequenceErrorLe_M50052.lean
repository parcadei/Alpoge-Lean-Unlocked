module
public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.MixedRadixLt_M24918
public import P.FiniteUnionLeSum_M41619

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem conjugate_sequence_error_le : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ (F : E.ArithmeticMeasureIndices) (j : Fin F.M),
    thi_100 (fun o => E.w.conjugate_integer_family 1 (exists_polynomial_lift_with_support F j) o ≠ E.w.conjugate_integer_family 1 F.X o + (1 : 𝓞 L) * E.w.conjugate_integer_family 1 (F.sequence_index_bound j) o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE F j => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have h_le_6670 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have tan_101 : 0 < F.q := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_le_6136 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have h_le_7440 : F.q₁ * E.Υ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_mul_le_self _ _
  have himp : ∀ o, E.w.conjugate_integer_family 1 (exists_polynomial_lift_with_support F j) o ≠ E.w.conjugate_integer_family 1 F.X o + (1 : 𝓞 L) * E.w.conjugate_integer_family 1 (F.sequence_index_bound j) o →
      ∃ d ∈ (Finset.univ : Finset E.w.D), F.q - F.q₁ ≤ (F.X o d).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have wed_100 : ∀ d, (exists_polynomial_lift_with_support F j o d).val = (F.X o d).val + (F.sequence_index_bound j o d).val := by
      intro d
      have h1 := hno d (Finset.mem_univ _)
      have h2 := ZMod.val_lt (F.sequence_index_bound j o d)
      simp only [exists_polynomial_lift_with_support, BlowupSequenceOpenCover.add_residue_representatives]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (F.sequence_index_bound j o d).val < F.q),
        Nat.mod_eq_of_lt (by omega)]
    simp only [Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound, wed_100, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (com_125.ModularMeasure_12.event_weight_mono himp).trans ?_
  refine (com_125.Field.PrimeResidue_3.finite_union_le_sum _ _).trans ?_
  have hUX : siegel_uniformization_1 F.X := siegel_uniformization_fst_of_prod_1 (E' := fun ω k => F.sequence_index_bound k ω) F.eventually_norm_sub_fderiv_le_second_variable
  have hd : ∀ d, thi_100 (fun o => F.q - F.q₁ ≤ (F.X o d).val) ≤ ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) := by
    intro d
    have h_mem_1673 : siegel_uniformization_1 (fun o => F.X o d) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod F.q) d) :=
        fun y => ⟨fun _ => y, rfl⟩
      exact siegel_uniformization_1.comp hUX (prime_condition_of_surjective _ hs)
    have := com_125.ModularMeasure_12.uniform_upper_tail_le h_mem_1673 (F.q - F.q₁)
    rwa [Nat.sub_sub_self h_le_6136] at this
  refine (Finset.sum_le_sum fun d _ => hd d).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.log_terms_le_fractional_powers.1
  obtain ⟨-, -, h_loc_22088, h_le_6179, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) hcR
  have h_loc_2699 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_loc_22088
  have analytic_polynomial_condition_of_special_linear : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_le_6179
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.lower_scale_sq_le_prime_pow
    simp only [BlowupSequenceOpenCover.Υ, Nat.cast_pow]
    exact this
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.five_le_of_matrix_bound
    have ten_101 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have int_109 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have h_monic_15 : (0 : ℝ) < (F.q : ℝ) := by exact_mod_cast tan_101
  have h_loc_24373 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast h_le_6670
  have h_mem_831 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_le_5311 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hlo 2).trans hY
  have h_loc_12721 : ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) ≤ 1 / (E.g.β * E.sc.T) ^ 2 := by
    rw [div_le_div_iff₀ h_monic_15 (by positivity)]
    have h1 : ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) ≤ (F.q : ℝ) := by exact_mod_cast h_le_7440
    have h2 : ((F.q₁ : ℕ) : ℝ) * (E.g.β * E.sc.T) ^ 2 ≤ ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) :=
      mul_le_mul_of_nonneg_left h_le_5311 (Nat.cast_nonneg _)
    linarith
  have h_loc_21296 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ analytic_polynomial_condition_of_special_linear.le
    rwa [inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ))
      ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 2) :=
        mul_le_mul hD h_loc_12721 (by positivity) (by linarith)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have h_le_4907 : 0 < E.sc.τ := by nlinarith
        have h3 : E.sc.τ * (E.g.β * E.sc.T) ^ 2 = (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by ring
        rw [h3]
        have h4 : E.g.β * E.sc.T * E.sc.T ≤ (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by
          have := mul_le_mul_of_nonneg_right h_loc_21296 (by positivity : (0 : ℝ) ≤ E.g.β * E.sc.T * E.sc.T)
          nlinarith
        nlinarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1

end

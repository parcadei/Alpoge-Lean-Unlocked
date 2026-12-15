module

public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisFieldMeasureCondition_M09036
public import P.DistinguishedPairingUpperBound_M43525

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniform_bound_of_galois_measure (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i f : ℕ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁)) → i + E.m₁ < E.preserves_product_and_polynomial → f ≤ r →
      SmallRangeSequence E.w E.sc m q → E.arithmetic_parameter_condition_1 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → siegel_uniformization_1 X →
      E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i f)) q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) -
          (Real.sqrt E.N₁)⁻¹ * isi_100 (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i f)) q X) * isi_100 (E.scaled_coordinate_measure σ r X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i f)) q X)
          (E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.weighted_prime_data σ r (E.galois_index_step (τ, i)))) q X)) := by
  intro k
  obtain ⟨c, hc⟩ := scaled_measure_sqrt_error hH k
  refine ⟨c, ?_⟩
  intro E hE m r q _ σ τ i f X h1 hr h_loc_17113 hmn hσ h_loc_12459 h_le_6533 hst h_arg_6989 hi hf hadm h_le_8100 hq hX
  have h_le_468 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_le_2302 : E.Υ ≤ q :=
    calc E.Υ ≤ E.Υ ^ 4 := Nat.le_self_pow (by norm_num) _
      _ ≤ E.P ^ (2 * r) * E.Υ ^ 4 := Nat.le_mul_of_pos_left _ (pow_pos E.p.1.P.prop.pos _)
      _ ≤ q := h_le_8100.2.1
  haveI : NeZero (q / E.Υ) := ⟨(Nat.div_pos h_le_2302 h_le_468).ne'⟩
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  set x : ℝ := E.Z ^ (2 * k + 20) with hx
  have hx1 : 1 ≤ x := one_le_pow₀ (by linarith)
  obtain ⟨sequence_index_bound, hXs⟩ := exists_joint_uniform_sequence (q₁ := q / E.Υ) X hX ⌈x⌉₊
  have hM1 : 1 ≤ ⌈x⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have h_le_5587 : (⌈x⌉₊ : ℝ) ≤ E.Z ^ (2 * k + 21) := by
    have h_loc_21736 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    have h2 : E.Z ^ (2 * k + 21) = x * E.Z := by rw [hx, pow_succ]
    rw [h2]
    nlinarith
  let F : E.ArithmeticMeasureIndices :=
    { m := m, r := r, q := q, q₁ := q / E.Υ, M := ⌈x⌉₊, σ := σ, τ := τ, i := i, f := f, X := X, sequence_index_bound := sequence_index_bound,
      q₁_eq := rfl, one_le_cast_add_one := hM1, one_le_m := h1, r_le := hr, m_le_z := h_loc_17113, m_le_n := hmn,
      scale_witness := hσ, sigma_le_beta_mul_z := h_loc_12459, finite_matrix_identity_3 := h_le_6533, gap_eq_zero_or_ge := hst, gap_le := h_arg_6989, relfinrank_and_pow_lt_char := hi, valuation_eval_le_one := hf,
      adm := hadm, side := h_le_8100, conjugate_diagonal_quadratic_le := hq, eventually_norm_sub_fderiv_le_second_variable := hXs }
  exact hc E hE F (Nat.le_ceil x) h_le_5587

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end

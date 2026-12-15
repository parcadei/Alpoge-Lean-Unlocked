import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

private theorem uniform_criterion_refl {𝒜 : Type} (Z : 𝒜 → augmented_index_sum) : uniform_polynomial_criterion Z Z 0 := by
  simp [uniform_polynomial_criterion, PrimeLocalAnalysis.thi_100]

private theorem integer_row_evaluation {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [exponent_vector_bound σ] (α : σ) :
    weight_map_compatible (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (exponent_vector_bound.int α))
      (fun _ : Unit => K.exists_complementary_rank_minor σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [gram_form_eq_quadratic_of_sum, BlockMatrixModel.exists_complementary_rank_minor, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp

private theorem coordinate_data_bound (h_arg_10365 : number_field_prime_condition_7) (h_le_3460 : prime_arithmetic_condition_3) (h_le_3359 : block_frame_and_weight_action_laws) {A : MaskedCoefficientBounds}
    {n : ℕ} {K : BlockMatrixModel A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ]
    (Z : σ × K.C → augmented_index_sum) (z : σ → ℝ) (h_loc_16461 : CharZeroCoordinateData Z (K.image_kernel_factorizations z) 0)
    (hsize : ∀ α, K.Pol_100 (exponent_vector_bound.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.ProbabilityAction (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.eval_append_rename_right 90 * K.lam * K.J)) y ∧
      K.S.hol_101 (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.weighted_realization_estimate P Z (K.exists_complementary_rank_minor σ) (Pi.single i t) y ((t : ℝ) * K.eval_append_rename_right 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : CharZeroCoordinateData (fun I => Z (α, I)) (fun I => z α + subset_parameter K.x I) 0 :=
    w_arith.E.RelationTerm.finite_measure_spec Z (K.image_kernel_factorizations z) 0 h_loc_16461 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, outside_exceptional_primes, hD⟩, B, hB, hrep⟩ := hK.one (exponent_vector_bound.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, h_finite_16, h_arg_1932, h_mem_1263, hdist⟩ := A.exists_scaled_filtration_approximation_1 hfin outside_exceptional_primes.exists_computable_growth_exponent t
  refine ⟨y, ⟨h_finite_16, h_arg_1932, h_mem_1263.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP h_loc_24806 => ?_⟩
  have hframe : projective_direction_relation P (K.exists_complementary_rank_minor σ) := ((h_le_3359 K).1 σ).frame P
  have h1 : K.S.weighted_realization_estimate P Z (fun _ : Unit => K.exists_complementary_rank_minor σ α) (Pi.single ((), j) 1) y₁ (K.eval_append_rename_right 90)
      (100 * K.π) := by
    have := (h_le_3460 K.S P _ _ _ _ _ _ hP (hrep P hP h_loc_24806)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (uniform_criterion_refl _) (integer_row_evaluation K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (h_le_3460 K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (h_le_3460 K.S P _ _ _ _ _ _ hP h2).mab_100 y ((t : ℝ) * K.eval_append_rename_right 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (h_arg_10365 K.S P (K.exists_complementary_rank_minor σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE


private theorem remaining_size_bounds {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hN : K.ScaleSeparationBounds_1) {b : Bool} {z : ℝ}
    (h : K.Pol_100 b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, h_loc_11775, h_le_3757, hW, polynomial_compatibility_6, hx⟩ := hN.bounded_complexity_polynomial_locus
  have blo_104 := hN.scale_j_pos
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.scaled_div_pow_le blo_104.le (by norm_num)
  have h_le_2297 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self blo_104.le (hN.one_le_relation_prime_pow 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.prime_parameter_2 := by simpa [BlockMatrixModel.Pol_100] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.relation_scale + i * K.L := by
      simpa [BlockMatrixModel.Pol_100] using h
    have hL := hN.length_pos_1
    have h_loc_23023 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have h_loc_23611 : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right h_loc_23023 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.pow_mul_length_eq_scale, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left blo_104.le (hN.prime_pow_pos 12) (hN.base_pow_mono (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have h_le_5568 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg blo_104.le (hN.prime_pow_pos 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith

private theorem affine_height_eq_sum {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.affineHeight_1 z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [BlockMatrixModel.affineHeight_1, number_field_zeta_condition.paired_integrals_eq_diagonal, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring

theorem finite_number_field_criterion_2 : arithmetic_compatibility := by
  intro h_loc_21951 h_arg_10365 h_le_3460 h_loc_2605 h_le_3359 A n K hK σ _ _ _ Z z a h_loc_16461 hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    coordinate_data_bound h_arg_10365 h_le_3460 h_le_3359 hK Z z h_loc_16461 hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with h_loc_22791
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with h_loc_18331
  have h_loc_1709 : N ≤ K.Q ^ 16 := by
    rw [h_loc_22791, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.scale_error_le_fourth_pow
  have h_loc_16930 : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast h_loc_1709
  have h_le_7006 : 1 ≤ K.ρ₁ := hN.dist_segment_le_max.2.1
  have hk : 1 ≤ K.k := (hN.one_le_q_pow 122).trans hN.nodes.1
  have h_le_5761 : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have h_loc_19003 : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ h_loc_1709
      _ = K.Q ^ 45 * K.ρ₁ := by rw [h_loc_18331]; ring
      _ ≤ K.ρ₀ := hN.dist_segment_le_max.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.one_le_q_pow 28) h_le_7006
    have hQ := hN.hundred_le_Q
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [h_loc_18331, this]
    nlinarith
  have blo_104 := hN.scale_j_pos
  have hL := hN.eventually_lambda_pos
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.eval_append_rename_right 90 * K.lam * K.J
    with h_arg_12545
  have h_loc_1111 : ∀ i, A.ProbabilityAction R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have h_loc_22266 : ∑ i, ((a i : ℝ) * c i + K.S.scaled_observable_preserves_invariant_tensors) =
      K.affineHeight_1 z a + (∑ i, (a i : ℝ)) * (K.eval_append_rename_right 90 * K.lam * K.J) + N * K.S.scaled_observable_preserves_invariant_tensors := by
    rw [affine_height_eq_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [h_arg_12545, mul_add]
    rfl
  have exists_homogeneous_specialization : (N : ℝ) * K.S.scaled_observable_preserves_invariant_tensors ≤ K.J := by
    calc (N : ℝ) * K.S.scaled_observable_preserves_invariant_tensors ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.scaled_observable_preserves_invariant_tensors (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (h_loc_16930.trans (hN.base_pow_mono (by norm_num)))
            (div_nonneg blo_104.le (hN.prime_pow_pos 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.prime_pow_pos 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have h_loc_13725 : (∑ i, (a i : ℝ)) * (K.eval_append_rename_right 90 * K.lam * K.J) ≤ K.eval_append_rename_right 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.eval_append_rename_right 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.eval_append_rename_right 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.scale_function_pos 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.eval_append_rename_right 90) * K.lam * K.J := by ring
      _ = K.eval_append_rename_right 62 * K.lam * K.J := by rw [hN.scale_pow_mul_shift (by norm_num : 90 = 62 + 28)]
  have h_le_5537 : 100 * K.eval_append_rename_right 62 ≤ K.eval_append_rename_right 60 := hN.hundred_mul_later_le_earlier (by norm_num)
  have h_loc_18083 : (100 : ℝ) ≤ K.lam := by
    have := hN.mul_pow_le_of_mul_le (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.scale_product_le_lambda
  have h_le_1898 : 1 ≤ K.eval_append_rename_right 60 := hN.one_le_eval_append_rename_right_of_le_sixty le_rfl
  have h_le_8273 : 100 * K.J ≤ K.eval_append_rename_right 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.eval_append_rename_right 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this blo_104.le
  have h_loc_2216 : ∑ i, ((a i : ℝ) * c i + K.S.scaled_observable_preserves_invariant_tensors) ≤ K.affineHeight_1 z a + K.eval_append_rename_right 60 * K.lam * K.J := by
    have h1 : 100 * (K.eval_append_rename_right 62 * K.lam * K.J) ≤ K.eval_append_rename_right 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right h_le_5537 (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [h_loc_22266]
    linarith
  have h_loc_5629 : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.nat_cast_le_q
    obtain ⟨h_loc_8439, hz2⟩ := remaining_size_bounds hN (hsize i.1)
    have hκ := K.S.parameter_nonneg_4
    exact mul_le_mul (mul_le_mul hj hN.exists_integral_lift_of_integer.2 hκ hN.re_quadratic_form_pos.le) hz2 h_loc_8439 (by positivity)
  have h_le_1509 : K.affineHeight_1 z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [affine_height_eq_sum]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h_loc_5629 i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.re_quadratic_form_pos; positivity)
  have h_le_6526 : K.affineHeight_1 z a + K.eval_append_rename_right 60 * K.lam * K.J ≤ K.D₁ := by
    have h_le_2620 : K.eval_append_rename_right 60 ≤ K.lam := (hN.weighted_valuation_bound (Nat.zero_le 60)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have h_loc_21370 : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.mul_pow_le_of_mul_le (by norm_num)
    have h1 := hN.one_le_relation_prime_pow 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.eval_append_rename_right 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right h_le_2620 (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.dist_segment_le_max.2.2.1
    nlinarith
  have h_le_778 : K.D₁ ≤ K.D₀ := by
    have h_le_7410 : 0 ≤ K.D₁ := le_trans (by positivity) hN.dist_segment_le_max.2.2.1
    have h_loc_23798 : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left h_le_7410 h_loc_23798).trans hN.nodes.2.2.1
  have h_loc_21879 : ∑ i, ((a i : ℝ) * c i + K.S.scaled_observable_preserves_invariant_tensors) ≤ K.S.auxiliary_matrix_minor := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.one_le_relation_prime_pow 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.one_le_power_representation
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.base_constant_pos.le h1
    linarith [hN.low.2.1]
  have h_le_8075 : N * R ≤ K.S.ThetaAdditionLaw :=
    (h_loc_19003.trans h_le_5761).trans ((Nat.le_mul_of_pos_left _ (hN.one_le_q_pow 200)).trans hN.low.1)
  have h_loc_22551 : K.S.hol_101 (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => projective_direction_relation P (K.exists_complementary_rank_minor σ) ∧
      ∀ i, K.S.weighted_realization_estimate P Z (K.exists_complementary_rank_minor σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.eval_append_rename_right 90 + 2)
        (100 * K.π) := by
    have := (h_loc_21951 K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (h_loc_21951 K.S).mono this le_rfl fun P _ hP =>
      ⟨((h_le_3359 K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨h_arg_11382, h_arg_5028, hxD⟩, h_arg_12435⟩ := h_loc_2605 K.S Z (K.exists_complementary_rank_minor σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.eval_append_rename_right 90 + 2) (100 * K.π) _ h_loc_1111 h_le_8075 h_loc_21879 h_loc_22551
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at h_arg_12435
  have hlo_101 : ∑ i, ((a i : ℝ) * K.eval_append_rename_right 90 + 2 + K.S.trdeg_of_independent_coordinate_polynomials) ≤ K.eval_append_rename_right 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.eval_append_rename_right 90 + 2 + K.S.trdeg_of_independent_coordinate_polynomials) =
        (∑ i, (a i : ℝ)) * K.eval_append_rename_right 90 + N * (2 + K.S.trdeg_of_independent_coordinate_polynomials) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← h_loc_22791]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.eval_append_rename_right 90 ≤ K.eval_append_rename_right 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.scale_function_pos 90).le).trans_eq
        (hN.scale_pow_mul_shift (by norm_num : 90 = 62 + 28))
    have h_le_1312 : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.hundred_le_Q]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ h_le_7006)).trans hN.dist_segment_le_max.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast h_le_1312)
    have abv_100 := hN.dist_segment_le_max.2.2.2
    have h_loc_20251 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.base_pow_mono (by norm_num)
    have trace_bound_of_entry_bounds : 0 ≤ K.S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
    have size_le_theta_pow : (N : ℝ) * (2 + K.S.trdeg_of_independent_coordinate_polynomials) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul h_loc_16930 (by linarith [hN.valuation_bound_le_one]) (by positivity) (hN.prime_pow_pos 16).le
    have := hN.scale_function_pos 62
    linarith
  have h_le_2407 : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.prime_density_constant ≤ K.μ := by
    have hμ := hN.first_scale_nonneg
    have hlo_200 := hN.prime_density_constant.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right h_loc_16930 (div_nonneg hμ (hN.prime_pow_pos 20).le)).trans_eq
        (hN.pow_mul_div_pow K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.scaled_div_pow_le hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.prime_density_constant ≤ (K.Q : ℝ) ^ 16 * K.S.prime_density_constant := mul_le_mul_of_nonneg_right h_loc_16930 hlo_200
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.mul_pow_le_of_mul_le (by norm_num)
    have h5 := hN.prime_density_constant.2.1
    have abv_100 : 100 * ((K.Q : ℝ) ^ 16 * K.S.prime_density_constant) ≤ (K.Q : ℝ) ^ 20 * K.S.prime_density_constant := by
      have := mul_le_mul_of_nonneg_right h4 hlo_200
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := h_arg_12435
  refine ⟨x, ⟨h_arg_11382, h_arg_5028.mono h_loc_19003, hxD.trans (h_loc_2216.trans h_le_6526)⟩,
    ⟨⟨h_arg_11382, h_arg_5028.mono (by rw [one_mul]; exact h_loc_19003.trans h_le_5761), ?_⟩, B, ?_, fun P hP h_loc_24806 => ?_⟩,
    hxD.trans h_loc_2216⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (h_loc_2216.trans h_le_6526)).trans h_le_778
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right h_le_2407 (zero_le_one.trans A.one_le_dim))
  · obtain ⟨hfr, hd⟩ := hq P hP h_loc_24806
    refine ⟨hfr, fun E hE => (hd E ?_).trans hlo_101⟩
    simpa using hE

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

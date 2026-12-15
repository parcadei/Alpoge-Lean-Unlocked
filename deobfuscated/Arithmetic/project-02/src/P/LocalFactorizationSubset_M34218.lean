import P.WeightedResidueSubobject_M74154

open scoped NNReal
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.PrimeResidues_6
open w_arith.E.PrimeSums (weight_pairing_of_twisted_conjugacy scale_index_1 PrimeSumParameters_1)
open Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws (finite_evaluation_bound)

theorem local_factorization_subset {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ} (h : normalized_moment_condition_2 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, PrimeLocalAnalysis.exists_group_factorization η l ⊆ Pri_101.ima_100 p)
    (card : Λ.card * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, PrimeLocalAnalysis.specialize_at_vanishing_parameter η l ≤ lam) :
    ∃ (ζ' : IndependentSum W n) (ξ : local_measure_index W n),
      IndependentSumNormalForm η Λ lam ζ' (tendsto_centered_value_log 𝒥) ∧ ExactFibreBounds ζ' ξ (finite_spectrum_bound η Λ) lam := by
  obtain ⟨ζ', ξ, moment_bounds_of_normalization, cont, mab_100⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨moment_bounds_of_normalization, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((mab_100 E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem ExactFibreBounds.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : IndependentSum W n} {ξ coordinate_values : local_measure_index W n} (h : ExactFibreBounds ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @coordinate_values = @ξ) : ExactFibreBounds ζ' coordinate_values κ lam := by
  subst hζ hξ
  exact h

theorem flat_model_prime_measure_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * weight_pairing_of_twisted_conjugacy t < 1 - θ)
    (range : t ^ b ≤ J) (blo_104 : 2 ≤ J)
    (exists_nonsingular_derivative_matrix : w_arith.Pri_100.moment_bound_condition d (fun p _ _ _ 𝒥 => normalized_moment_condition_2 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, local_measure_index (p := P) (A.res P) n),
      PrimeSumParameters_1 d b C J t (finite_evaluation_bound θ (weight_pairing_of_twisted_conjugacy t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy t) (finite_evaluation_bound θ (weight_pairing_of_twisted_conjugacy t) (t ^ b)) (scale_index_1 b t) (ζ' P) (ζ P) ∧
        ExactFibreBounds (ζ' P) (ξ P) (finite_spectrum_bound (weight_pairing_of_twisted_conjugacy t) (finite_evaluation_bound θ (weight_pairing_of_twisted_conjugacy t) (t ^ b))) (scale_index_1 b t) := by
  set Λ := finite_evaluation_bound θ (weight_pairing_of_twisted_conjugacy t) (t ^ b)
  obtain ⟨hη, complex_coordinates⟩ := w_arith.E.PrimeSums.weight_pairing_bounds ht
  have hL : 0 < t ^ b := by positivity
  have hmem := scale_lift_block_sum_laws.evaluation_index_bounds h0 h1 hη complex_coordinates hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := exists_nonsingular_derivative_matrix Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (scale_lift_block_sum_laws.specialization_le_lower_endpoint h0 hη complex_coordinates hL)
  have hei_109 : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have h_loc_13721 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let filtration_level_condition (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ h_loc_22541 hcont using fun (P : Nat.Primes) (h : filtration_level_condition P) =>
    local_factorization_subset (hKN P h.1 h.2).2 hη.le (finite_evaluation_bound_nonempty h0 h1 hη complex_coordinates hL small)
      (evaluation_sets_subset h0 h1 hη complex_coordinates hei_109 (h_loc_13721.trans h.1)) (card_mul_weight_le_two h0 h1 hη complex_coordinates)
      (lam := scale_index_1 b t) fun l hl => (hmem l hl).2.trans w_arith.E.PrimeSums.pow_le_majorant
  refine ⟨fun P => if h : filtration_level_condition P then tendsto_centered_value_log (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : filtration_level_condition P then ζ' P h else fun _ _ => 0,
    fun P => if h : filtration_level_condition P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (scale_lift_block_sum_laws.evaluation_card_le h0 h1 hη complex_coordinates).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [weight_pairing_of_twisted_conjugacy, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (h_loc_22541 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩

end w_arith.AllDegreesForm_1

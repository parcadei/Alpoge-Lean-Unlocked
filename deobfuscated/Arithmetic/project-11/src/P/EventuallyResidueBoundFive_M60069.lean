module

public import P.MaxEntryValuationLtInverseBound_M66888
public import P.BoundedPowerSeriesSubring_M72769

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop} {D OrthogonalMatrixSplitting X : Type} [Fintype D] [Fintype OrthogonalMatrixSplitting] [Fintype X]

lemma card_compatibility_indices : card (ArithmeticCompatibility D OrthogonalMatrixSplitting) = 2 * (card D * card D) + card OrthogonalMatrixSplitting := by simp

lemma presentation_card_le_subring_card : card (bounded_power_series_subring D OrthogonalMatrixSplitting) + card (PairedRepresentationBounds D OrthogonalMatrixSplitting) = 640 * card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) ∧
    card (PairedRepresentationBounds D OrthogonalMatrixSplitting) ≤ card (bounded_power_series_subring D OrthogonalMatrixSplitting) := by
  have kinds : card (finite_pair_index_1 D OrthogonalMatrixSplitting) + (card (PairedRepresentationBounds D OrthogonalMatrixSplitting) + card (PairedRepresentationBounds D OrthogonalMatrixSplitting)) = card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) := by
    rw [← Fintype.card_of_bijective (compatibility_map_bijective (D := D) (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting)), Fintype.card_sum, Fintype.card_sum]
  have sum : card (bounded_power_series_subring D OrthogonalMatrixSplitting) = card (finite_pair_index_1 D OrthogonalMatrixSplitting) * 640 + card (PairedRepresentationBounds D OrthogonalMatrixSplitting) * 1279 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, smul_eq_mul]
  omega

private lemma eventually_residue_bound_five {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  have low := Nat.lt_pow_succ_log_self one_lt_two (4 * (d * d))
  have high := Nat.pow_log_le_self 2 (x := 4 * (d * d)) (by positivity)
  refine ⟨Nat.log 2 (4 * (d * d)) + 1, 2 ^ (Nat.log 2 (4 * (d * d)) + 1) - 2 * (d * d), ?_, ?_, ?_⟩ <;> omega

section Count
variable (h_loc_9582 : card (ArithmeticCompatibility D OrthogonalMatrixSplitting) ≤ 8 * (card D * card D)) (h2 : card (ArithmeticCompatibility D OrthogonalMatrixSplitting) ≤ 2 * card OrthogonalMatrixSplitting)

include h_loc_9582 in
lemma scaled_card_subring_le_pow : 40960 * card (bounded_power_series_subring D OrthogonalMatrixSplitting) ≤ (40960 * card D) ^ 5 := by
  have h := (Nat.le_add_right _ _).trans_eq (presentation_card_le_subring_card (D := D) (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting)).1
  rw [Fintype.card_prod, Fintype.card_prod] at h
  calc 40960 * card (bounded_power_series_subring D OrthogonalMatrixSplitting)
      ≤ 40960 * (640 * (card D * (8 * (card D * card D) * (8 * (card D * card D))))) := by
        refine Nat.mul_le_mul_left _ (h.trans ?_)
        gcongr
    _ = 40960 ^ 2 * card D ^ 5 := by ring
    _ ≤ 40960 ^ 5 * card D ^ 5 := by gcongr; norm_num
    _ = (40960 * card D) ^ 5 := (mul_pow ..).symm

include h_loc_9582 h2 in
lemma card_compatibility_pair_bound : (card (bounded_power_series_subring D OrthogonalMatrixSplitting) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) := by
  have part : card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) ≤ 16 * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    calc card D * (card (ArithmeticCompatibility D OrthogonalMatrixSplitting) * card (ArithmeticCompatibility D OrthogonalMatrixSplitting)) ≤ card D * (8 * (card D * card D) * (2 * card OrthogonalMatrixSplitting)) := by gcongr
      _ = 16 * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) := by simp only [Fintype.card_prod]; ring
  have h_loc_23641 := (Nat.cast_le (α := ℝ)).2 part
  have sum := congrArg (Nat.cast (R := ℝ)) (presentation_card_le_subring_card (D := D) (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting)).1
  push_cast at h_loc_23641 sum
  linarith

end Count

private lemma paired_weight_ratio {log_growth_bound_1 s : ℕ} {π : D → Equiv.Perm X} (h : mem_valuation_relation_of_basis_power log_growth_bound_1 s π) :
    mem_valuation_relation_of_basis_power log_growth_bound_1 s fun k : bounded_power_series_subring D OrthogonalMatrixSplitting => abs_sum_le_of_forall_le π k.1 true * (abs_sum_le_of_forall_le π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, h_arg_8994, comm⟩ := h
  have h_loc_20290 : ∀ l : ArithmeticCompatibility D OrthogonalMatrixSplitting, exists_product_coeff_of_bounded_degree π l ∈ FilteredCoefficientConditions e := by
    rintro (l | l)
    exacts [comm _, one_mem _]
  have h_loc_22350 : ∀ (q : finite_pair_index_1 D OrthogonalMatrixSplitting ⊕ PairedRepresentationBounds D OrthogonalMatrixSplitting) b, abs_sum_le_of_forall_le π q b ∈ FilteredCoefficientConditions e := by
    rintro (k | g) (_ | _)
    exacts [h_loc_20290 _, mul_mem (h_loc_20290 _) (comm _), comm _, comm _]
  exact ⟨Y, _, e, h_arg_8994, fun k => mul_mem (h_loc_22350 _ _) (inv_mem (h_loc_22350 _ _))⟩

private lemma scaled_quadratic_estimate {x x' d L c : ℕ} {δ Ψ h_loc_7724 Φ measure_element : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ measure_element) (hΦ : x * d * Ψ ≤ Φ)
    (h : x' * L ^ 2 * h_loc_7724 ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * h_loc_7724 ≤ (1 + δ) * Φ + (d * c : ℕ) * measure_element ^ 2 :=
  calc x' * (d * (L * L) : ℕ) * h_loc_7724 = d * (x' * L ^ 2 * h_loc_7724) := by push_cast; ring
    _ ≤ d * ((1 + δ) * x * Ψ + c * x' ^ 2) := by gcongr
    _ = (1 + δ) * (x * d * Ψ) + (d * c : ℕ) * x' ^ 2 := by push_cast;       ring
    _ ≤ (1 + δ) * Φ + (d * c : ℕ) * measure_element ^ 2 := by gcongr

private lemma quadratic_sum_le_square {u B : ℕ} {δ Φ measure_element : ℝ} (prime_bound_le : 0 ≤ δ) (hδ : δ ≤ 1) (h_loc_24386 : 0 ≤ measure_element) (hX : measure_element ≤ B)
    (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * measure_element ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 :=
  calc (1 + δ) * Φ + u * measure_element ^ 2 ≤ (1 + δ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ ≤ (1 + 1 : ℝ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ = (u + 2 : ℝ) * B ^ 2 := by ring
    _ ≤ (u + 2 : ℝ) ^ 2 * B ^ 2 := by
        gcongr
        exact le_self_pow₀ (by linarith [u.cast_nonneg (α := ℝ)]) two_ne_zero
    _ = ((u + 2) * B : ℕ) ^ 2 := by push_cast; ring

private lemma weighted_quadratic_bound {x A m u c t : ℕ} {δ y Ψ Φ measure_element : ℝ} (prime_bound_le : 0 ≤ δ) (hδ : 4 * δ ≤ 1) (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ)
    (hx : x ≤ measure_element) (hy0 : 0 ≤ y) (hy : y ≤ measure_element) (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * measure_element ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * measure_element ^ 2 := by
  have hX : 0 ≤ measure_element := hy0.trans hy
  have ht' : (u + 2 * (m * c) : ℝ) ≤ t := by exact_mod_cast ht
  have pos : 0 ≤ 1 - 4 * δ := by linarith
  have once : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have exists_equal_valuation_of_sum_eq_zero : (1 - 4 * δ) * (1 + δ) * (1 + δ) ≤ 1 - δ := by nlinarith [mul_nonneg prime_bound_le (mul_nonneg prime_bound_le prime_bound_le)]
  have main : x * m * ((1 + δ) * (Ψ / 640)) ≤ (1 - δ) * Φ + u * measure_element ^ 2 :=
    calc x * m * ((1 + δ) * (Ψ / 640)) ≤ x * ((1 - 4 * δ) * 640 * A) * ((1 + δ) * (Ψ / 640)) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (x * A * Ψ) := by ring
      _ ≤ (1 - 4 * δ) * (1 + δ) * ((1 + δ) * Φ + u * measure_element ^ 2) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (1 + δ) * Φ + (1 - 4 * δ) * (1 + δ) * (u * measure_element ^ 2) := by ring
      _ ≤ (1 - δ) * Φ + 1 * (u * measure_element ^ 2) := by gcongr
      _ = (1 - δ) * Φ + u * measure_element ^ 2 := by ring
  calc x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y)
      = x * m * ((1 + δ) * (Ψ / 640)) + m * c * (x * x + x * y) := by ring
    _ ≤ (1 - δ) * Φ + u * measure_element ^ 2 + m * c * (measure_element * measure_element + measure_element * measure_element) := by gcongr
    _ = (1 - δ) * Φ + (u + 2 * (m * c)) * measure_element ^ 2 := by ring
    _ ≤ (1 - δ) * Φ + t * measure_element ^ 2 := by gcongr

private lemma twice_card_le_of_equiv {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma scaled_card_splitting_le (hh : ∀ 𝓕 p j, hyp 𝓕 p j → commutator_eq_pairing_smul 𝓕 p j) {a : ℕ} (hL : card (ArithmeticCompatibility D OrthogonalMatrixSplitting) = 2 ^ a)
    (hL2 : 2 ≤ card (ArithmeticCompatibility D OrthogonalMatrixSplitting))
    (local_exponent_sum_sub_correction : (card (bounded_power_series_subring D OrthogonalMatrixSplitting) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting)) (c : ℕ) :
    ∃ t f, finite_pair_substitution_estimate hyp D (bounded_power_series_subring D OrthogonalMatrixSplitting) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have h_loc_25221 : card (modular_matrix_space a) = 2 ^ a := by simp
  obtain ⟨c₁, merge⟩ := exists_uniform_period_bound D (modular_matrix_space a) (ArithmeticCompatibility D OrthogonalMatrixSplitting) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq (h_loc_25221.trans hL.symm)) c hδ
  obtain ⟨c₂, cross⟩ := star D OrthogonalMatrixSplitting c₁ hδ
  obtain ⟨t, h₁, h_loc_1921, hd, h_loc_21441, h_loc_18314⟩ : ∃ t, c₁ ≤ t ∧ c₁ * c₂ + c₂ ≤ t ∧ card D + 1 ≤ t ∧
      card D * c₁ + 2 * (card (bounded_power_series_subring D OrthogonalMatrixSplitting) * c₂) ≤ t ∧ 6 + c₂ * (card D * c₁ + 3) ≤ t :=
    ⟨c₁ + (c₁ * c₂ + c₂) + (card D + 1) + (card D * c₁ + 2 * (card (bounded_power_series_subring D OrthogonalMatrixSplitting) * c₂)) + (6 + c₂ * (card D * c₁ + 3)),
      by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → modular_matrix_space a),
    fun 𝒜 nR N K log_growth_bound_1 s B measure_element Φ ok hy global_bound_of_local_estimates_1 sd hΦ H => ?_⟩
  have hX := H.measure_element_nonneg
  obtain ⟨X, _, _, π, Ψ, h_arg_4041, sym, state, wedge_derivative_formula⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.mul_log_growth_lt_pow (by omega))
  obtain ⟨h_loc_7724, h_arg_1546, h_arg_2093⟩ := merge 𝒜 X X' π π' ε v nR N K B Ψ lift state (sd.mul_succ_lt_capacity h₁) (wedge_derivative_formula.trans hΦ)
  have mat_110 : (card X' : ℝ) * 2 ≤ measure_element :=
    le_trans (by exact_mod_cast twice_card_le_of_equiv (hL2.trans_eq (hL.trans h_loc_25221.symm)) ε) h_arg_4041
  have h_loc_6381 : (card X' : ℝ) ≤ measure_element := by linarith
  have hXB : card X' ≤ B := by exact_mod_cast h_loc_6381.trans sd.nodes
  have h_loc_25143 := scaled_quadratic_estimate hδ.le h_loc_6381 wedge_derivative_formula h_arg_2093
  rw [← Fintype.card_prod, ← Fintype.card_prod] at h_loc_25143
  have load : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) := le_trans (by nlinarith) (Nat.mul_le_mul_right _ h_loc_1921)
  have state₂ := cross 𝒜 X' π' nR _ _ ((card D * c₁ + 2) * B) h_loc_7724 ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) h_arg_1546 (load.trans_lt sd.load)
    (h_loc_25143.trans (quadratic_sum_le_square hδ.le (by norm_num) hX sd.nodes hΦ)) sd.witt_substitution_bound
    (sd.mul_vanishing_bound_le_capacity (Nat.mul_le_mul (by omega) hXB) (by omega))
  have count : N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + t * B :=
    calc N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + 6 * B + c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
      _ = N + (6 + c₂ * (card D * c₁ + 3)) * B := by ring
      _ ≤ N + t * B := by gcongr
  obtain ⟨Y, _, e, h_arg_8994, comm⟩ := paired_weight_ratio (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith, ⟨Y, _, e, h_arg_8994.trans (Nat.le_mul_of_pos_left _ (by omega)), comm⟩,
    (state₂.valuation_bound_polynomial_eval (.refl _)).mono (by omega) (by gcongr; omega) count load le_rfl, ?_⟩
  have h_loc_3015 : 0 ≤ Φ := le_trans (mul_nonneg (by positivity) state.nonneg_of_invariant_approximation) wedge_derivative_formula
  exact weighted_quadratic_bound hδ.le (by norm_num) h_arg_1546.nonneg_of_invariant_approximation h_loc_3015 h_loc_6381 (by positivity) (sd.sum_lattice_height_sq_le (by omega)) local_exponent_sum_sub_correction h_loc_21441 h_loc_25143

lemma exists_bounded_finite_model (hh : ∀ 𝓕 p j, hyp 𝓕 p j → commutator_eq_pairing_smul 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ σ, 0 < card (bounded_power_series_subring D (Fin σ)) ∧ 40960 * card (bounded_power_series_subring D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, finite_pair_substitution_estimate hyp D (bounded_power_series_subring D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, ha, h_loc_9582, h2⟩ := eventually_residue_bound_five hD
  have hL : card (ArithmeticCompatibility D (Fin σ)) = 2 ^ a := by rw [card_compatibility_indices, Fintype.card_fin, ha]
  have h_diff_20 := Nat.mul_pos hD hD
  have hσ : 0 < σ := by omega
  refine ⟨σ, lt_of_lt_of_le ?_ presentation_card_le_subring_card.2, scaled_card_subring_le_pow (hL ▸ h_loc_9582), scaled_card_splitting_le hh hL (by omega)
    (card_compatibility_pair_bound (hL ▸ h_loc_9582) (by rwa [hL, Fintype.card_fin]))⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  positivity

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1

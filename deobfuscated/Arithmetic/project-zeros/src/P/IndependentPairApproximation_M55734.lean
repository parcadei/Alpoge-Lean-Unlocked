module

public import P.SmallRangeSequence_M22798
public import P.PrimePowerDimensionRatioLe_M37800

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem galois_coordinate_comparison {m q q' : ℕ} [NeZero q] [NeZero q'] {a : galois_weight_type L} (hc : 1 ≤ c)
    (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q) (hq' : SmallRangeSequence w sc m q') {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {X' : characteristic_locus → mem_of_coordinate_extension w.D q'} {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (hXZ : siegel_uniformization_1 (exi_114 X Z)) (hX' : siegel_uniformization_1 X')
    (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0} (is_unit_of_invertible_change : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (infinite_place_bounds_1 : Δ → 𝓞 L)
    (h : thi_100 (fun o => w.conjugate_integer_family 1 X' o ≠ ε * w.conjugate_integer_family 1 X o + infinite_place_bounds_1 (Z o)) ≤ sc.τ / 8) :
    dist (R.pow_100 a q' X' ⊞₂ s • witt_lift_matrix_condition w.W Z) (R.pow_100 a q X ⊞₂ s • witt_lift_matrix_condition w.W Z) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hX, -, h_arg_10924⟩ := uniform_pair_iff.1 hXZ
  have int_109 : Loc Z := h_arg_10924.2.1
  obtain ⟨hm1, hmn, g, ⟨-, -, h_loc_22099, extension_size_le⟩, -, h_mem_1067⟩ := id ha
  have hn : (RationalUltrascale.depth sc m).n = m := RationalUltrascale.depth_index hm1 hmn
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hc1 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans w.card_domain_le_bound
  have h_loc_6340 : w.extension_set_of_finset ≤ (RationalUltrascale.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans extension_size_le
  have combine_arithmetic_bounds : w.GeneratedFunctionAlgebra (RationalUltrascale.depth sc m).ω := h_loc_22099.2.1
  have hν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.hundred_le_thirtieth_power]
  have hx' := R.parameter_estimate (ν := Unit) m (fun _ => a) (fun _ => q') (fun _ => X') (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  have hx := R.parameter_estimate (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have key := ArithmeticPolynomialData.bounded_family_smul_estimate w h_loc_6340 combine_arithmetic_bounds
    (fun i => by rw [hn]; simpa using (h_mem_1067 i.2).1) hs (fun i μ => by simpa using is_unit_of_invertible_change i.2 0 μ) hx' hx int_109 hH
    (fun _ => ε) (fun _ => hε) (fun _ => infinite_place_bounds_1) (fun _ => h) (fun P hP => by
      have hSp : P ∈ w.GermExpressionBound := combine_arithmetic_bounds hP
      obtain ⟨hb, h_loc_3991⟩ := ArithmeticPolynomialData.prime_power_dimension_ratio_le w hc ha hq hP
      have h_loc_20901 : (P : ℕ) ^ (RationalUltrascale.depth sc m).n ≤ q := by rw [hn]; exact h_loc_3991
      have hb' : (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) / q ≤ 7 / 8 * sc.τ := by
        rw [hn]; exact hb
      obtain ⟨E₀, h_loc_16118, h_loc_12773⟩ := com_125.Field.Quantitative_1.AdelicResidues.large_modulus_coordinate_bound w hSp _ h_loc_20901 hX int_109 h_arg_10924
      exact ⟨E₀, ⟨h_loc_16118.1, fun α σ => (h_loc_16118.2 α σ).trans hb'⟩, h_loc_12773⟩)
  simp only [Finset.univ_unique, finset_sum_character_singleton, one_smul] at key
  exact key

theorem independent_pair_approximation {m q q' : ℕ} [NeZero q] [NeZero q'] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) (hq' : SmallRangeSequence w sc m q') {X : characteristic_locus → mem_of_coordinate_extension w.D q} {X' : characteristic_locus → mem_of_coordinate_extension w.D q'} {Δ : Type}
    [Fintype Δ] {Z : characteristic_locus → Δ} (hXZ : siegel_uniformization_1 (exi_114 X Z)) (hX' : siegel_uniformization_1 X') (hH : H Z ≤ sc.T ^ 2) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (infinite_place_bounds_1 : Δ → 𝓞 L)
    (h : thi_100 (fun o => w.conjugate_integer_family 1 X' o ≠ ε * w.conjugate_integer_family 1 X o + infinite_place_bounds_1 (Z o)) ≤ sc.τ / 8) :
    dist (R.pow_100 a q' X' ⊞₂ witt_lift_matrix_condition w.W Z) (R.pow_100 a q X ⊞₂ witt_lift_matrix_condition w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, g, -, -, h_mem_1067⟩ := id ha
  have key := galois_coordinate_comparison R hc ha hq hq' hXZ hX' hH (s := 1) (fun τ k μ => (h_mem_1067 τ).2.2 k μ) le_rfl
    ε hε infinite_place_bounds_1 h
  simpa only [one_smul] using key

theorem galois_coordinate_transfer {m q q' : ℕ} [NeZero q] [NeZero q'] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) (hq' : SmallRangeSequence w sc m q') {X : characteristic_locus → mem_of_coordinate_extension w.D q} {X' : characteristic_locus → mem_of_coordinate_extension w.D q'} {Δ : Type}
    [Fintype Δ] {Z : characteristic_locus → Δ} (hXZ : siegel_uniformization_1 (exi_114 X Z)) (hX' : siegel_uniformization_1 X') (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0}
    (is_unit_of_invertible_change : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (infinite_place_bounds_1 : Δ → 𝓞 L)
    (h : thi_100 (fun o => w.conjugate_integer_family 1 X' o ≠ ε * w.conjugate_integer_family 1 X o + infinite_place_bounds_1 (Z o)) ≤ sc.τ / 8) :
    dist (R.pow_100 a q' X' ⊞₂ s • witt_lift_matrix_condition w.W Z) (R.pow_100 a q X ⊞₂ s • witt_lift_matrix_condition w.W Z) ≤ 3 * (sc.e * sc.T ^ 2) := by
  have key := galois_coordinate_comparison R hc ha hq hq' hXZ hX' hH is_unit_of_invertible_change hs ε hε infinite_place_bounds_1 h
  have h0 : 0 ≤ sc.e * sc.T ^ 2 := mul_nonneg sc.ramification_index_pos.le (sq_nonneg _)
  linarith

theorem bounded_sum_family {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → galois_weight_type L} (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a i))
    (hq : ∀ i, SmallRangeSequence w sc m (q i)) (hq' : ∀ i, SmallRangeSequence w sc m (q' i)) {X : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q i)}
    {X' : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q' i)} {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ}
    (hXZ : siegel_uniformization_1 (exi_114 (fun o i => X i o) Z)) (hX' : ∀ i, siegel_uniformization_1 (X' i)) (hH : H Z ≤ sc.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε i = k) (infinite_place_bounds_1 : ν → Δ → 𝓞 L)
    (h : ∀ i, thi_100 (fun o => w.conjugate_integer_family 1 (X' i) o ≠ ε i * w.conjugate_integer_family 1 (X i) o + infinite_place_bounds_1 i (Z o)) ≤ sc.τ / 8) :
    dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q' i) (X' i)) ⊞₂ witt_lift_matrix_condition w.W Z)
      ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q i) (X i)) ⊞₂ witt_lift_matrix_condition w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨h_loc_10274, -, h_arg_10924⟩ := uniform_pair_iff.1 hXZ
  have int_109 : Loc Z := h_arg_10924.2.1
  have hX : ∀ i, siegel_uniformization_1 (X i) := (joint_iff_marginals_and_independence.1 h_loc_10274).1
  rcases isEmpty_or_nonempty ν with h_loc_5653 | ⟨⟨i₀⟩⟩
  · have hb : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q' i) (X' i)) =
        prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q i) (X i) := finset_sum_character_congr_1 fun i _ => isEmptyElim i
    rw [hb, dist_self]
    exact mul_nonneg sc.ramification_index_pos.le (sq_nonneg _)
  obtain ⟨hm1, hmn, g, ⟨-, -, h_loc_22099, extension_size_le⟩, -, -⟩ := id (ha i₀)
  have hn : (RationalUltrascale.depth sc m).n = m := RationalUltrascale.depth_index hm1 hmn
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hc1 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans w.card_domain_le_bound
  have h_loc_6340 : w.extension_set_of_finset ≤ (RationalUltrascale.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans extension_size_le
  have combine_arithmetic_bounds : w.GeneratedFunctionAlgebra (RationalUltrascale.depth sc m).ω := h_loc_22099.2.1
  have hx' := R.parameter_estimate m a q' X' (fun _ => 1) hν ha hq' hX' (fun _ => le_rfl)
  have hx := R.parameter_estimate m a q X (fun _ => 1) hν ha hq hX (fun _ => le_rfl)
  have key := ArithmeticPolynomialData.bounded_family_smul_estimate w h_loc_6340 combine_arithmetic_bounds (ϱ := 1)
    (fun i => by
      obtain ⟨-, -, g', -, -, h_mem_1067⟩ := id (ha i.1)
      rw [hn]; simpa using (h_mem_1067 i.2).1) le_rfl
    (fun i μ => by
      obtain ⟨-, -, g', -, -, h_mem_1067⟩ := id (ha i.1)
      simpa using (h_mem_1067 i.2).2.2 0 μ) hx' hx int_109 hH ε hε infinite_place_bounds_1 h
    (fun P hP => by
      have hSp : P ∈ w.GermExpressionBound := combine_arithmetic_bounds hP
      have h_loc_20901 : ∀ α, (P : ℕ) ^ (RationalUltrascale.depth sc m).n ≤ q α := fun α => by
        rw [hn]; exact (ArithmeticPolynomialData.prime_power_dimension_ratio_le w hc (ha α) (hq α) hP).2
      have hb' : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) / q α ≤ 7 / 8 * sc.τ :=
        fun α => by rw [hn]; exact (ArithmeticPolynomialData.prime_power_dimension_ratio_le w hc (ha α) (hq α) hP).1
      exact ArithmeticPolynomialData.uniformized_coordinate_measure_bound w hSp _ h_loc_20901 h_loc_10274 int_109 h_arg_10924 hb')
  simp only [one_smul] at key
  exact key

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

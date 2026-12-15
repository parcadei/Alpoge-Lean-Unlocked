import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open w_arith.E.RationalUltrascale (weighted_monomial_index cont_diff_at_complex_linear_apply)
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace ScaledRoundingBounds

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem common_multiple_le {l : ι} (hτ : τ l ≤ 1) : commute_or_bounded_common_multiple K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)

theorem rounded_scale_bounds {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ commute_or_bounded_common_multiple K τ l ∧ commute_or_bounded_common_multiple K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ commute_or_bounded_common_multiple K τ l ∧
      commute_or_bounded_common_multiple K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, common_multiple_le hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]

theorem common_multiple_eq_succ (l : ι) : ∃ c, commute_or_bounded_common_multiple K τ l = c + 1 := ⟨_, rfl⟩

theorem generator_index_succ (β : FilteredNilpotentGenerators dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    scaled_filtration_equivariant_le K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

theorem bounded_generator_index_injective {β β' : FilteredNilpotentGenerators dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    scaled_filtration_equivariant_le K dep β i = scaled_filtration_equivariant_le K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [scaled_filtration_equivariant_le, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [scaled_filtration_equivariant_le] at h
  | _ + 1, 0, _, _, h => by simp [scaled_filtration_equivariant_le] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [generator_index_succ β (Nat.le_of_succ_le_succ hi),
        generator_index_succ β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem scaled_filtration_equivariant (β β' : FilteredNilpotentGenerators dep) : ∀ i, scaled_filtration_equivariant_le K dep β i ≠ .inr (β', true)
  | 0 => by simp [scaled_filtration_equivariant_le]
  | _ + 1 => by simp [scaled_filtration_equivariant_le]

theorem generator_index_bound (β : FilteredNilpotentGenerators dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → hom_100 K dep (scaled_filtration_equivariant_le K dep β i) =
    K.relation_scale + i * K.L
  | 0, _ => by simp [scaled_filtration_equivariant_le, hom_100]
  | i + 1, hi => by
    rw [generator_index_succ β (Nat.le_of_succ_le_succ hi)]
    rfl

theorem generator_coordinate_bound (hτ : ∀ l, τ l ≤ 1) (β : FilteredNilpotentGenerators dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) → relation_witness_weight K dep τ (scaled_filtration_equivariant_le K dep β i, j) =
        weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [generator_index_succ β (Nat.le_of_succ_le_succ (hi.trans (common_multiple_le (hτ _))))]
    exact if_pos hi

theorem generator_circuit_bound (hτ : ∀ l, τ l ≤ 1) (β : FilteredNilpotentGenerators dep) (j : Fin n) :
    exists_polynomial_circuit_coefficients K dep τ (exists_valuation_adapted_coordinates K dep τ (β, false), j) = weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) j := by
  obtain ⟨c, hc⟩ := common_multiple_eq_succ (K := K) (τ := τ) (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
  have h_loc_16318 : c ≤ K.Q ^ 13 := by
    have := common_multiple_le (K := K) (hτ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show exists_polynomial_circuit_coefficients K dep τ (scaled_filtration_equivariant_le K dep β (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)), j) = _
  rw [hc, generator_index_succ β h_loc_16318]
  exact if_pos hc.ge

theorem weighted_monomial_index_eq_1 {o : ℕ} (ho : o < n) (i : ℕ) : (weighted_monomial_index (n := n) o i : Fin n → ℝ≥0) =
    transition_weight ⟨o, ho⟩ i := by
  funext j
  unfold weighted_monomial_index transition_weight
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem weighted_monomial_condition (hS : ValuativeRankOneBounds K dep τ) (β : FilteredNilpotentGenerators dep) (i : ℕ) :
    weight_vector_condition (weighted_monomial_index (n := n) (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (i + 1)) (weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) i) := by
  have ho : G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β < n := lt_of_lt_of_le β.2 (hS.depth_bounds_1 (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2
  rw [weighted_monomial_index_eq_1 ho, weighted_monomial_index_eq_1 ho]
  exact transition_weight_succ_1 _ i

theorem adapted_coordinates_injective (hτ : ∀ l, τ l ≤ 1) : Function.Injective (exists_valuation_adapted_coordinates K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change scaled_filtration_equivariant_le K dep β (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) = scaled_filtration_equivariant_le K dep β' (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β')) at h
    rw [(bounded_generator_index_injective (common_multiple_le (hτ _)) (common_multiple_le (hτ _)) h).1]
  · exact absurd h (scaled_filtration_equivariant (K := K) β β' (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)))
  · exact absurd h.symm (scaled_filtration_equivariant (K := K) β' β (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β')))
  · change (Sum.inr (β, true) : FiniteRelationWitnesses K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem relation_weight_zero_outside_range (ω : ι → ℝ≥0) :
    (∀ α j, relation_weight_zero_on_left K dep τ ω (exists_valuation_adapted_coordinates K dep τ α, j) = exists_rational_intertwiner_of_weight_vanishing K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (exists_valuation_adapted_coordinates K dep τ) → relation_weight_zero_on_left K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := common_multiple_eq_succ (K := K) (τ := τ) (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
      show relation_weight_zero_on_left K dep τ ω (scaled_filtration_equivariant_le K dep β (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)), j) = exists_rational_intertwiner_of_weight_vanishing K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := exists_valuation_adapted_coordinates K dep τ) (β, true))).elim

theorem prime_and_weight_card_bounds (hN : K.ScaleSeparationBounds_1) (hS : ValuativeRankOneBounds K dep τ) :
    Fintype.card (FiniteRelationWitnesses K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (prime_place_data K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (NormalizedWeightCoordinates dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.mul_pow_le_geometric_moment (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (FilteredNilpotentGenerators dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (FilteredNilpotentGenerators dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (FilteredNilpotentGenerators dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (FilteredNilpotentGenerators dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (FilteredNilpotentGenerators dep) * 2 ≤ Fintype.card (FilteredNilpotentGenerators dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (FilteredNilpotentGenerators dep) * (K.Q ^ 13 + 1) + Fintype.card (FilteredNilpotentGenerators dep) * 2 =
      Fintype.card (FilteredNilpotentGenerators dep) * (K.Q ^ 13 + 3) := by ring
  simp only [FiniteRelationWitnesses, prime_place_data, NormalizedWeightCoordinates, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩

theorem weighted_monomial_index_le (o i : ℕ) (j : Fin n) : (weighted_monomial_index o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold weighted_monomial_index
  split_ifs <;> simp

theorem sum_weighted_indices_le (o i : ℕ) : ∑ j : Fin n, (weighted_monomial_index o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (weighted_monomial_index o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => weighted_monomial_index_le o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

theorem sum_weighted_index_le (hN : K.ScaleSeparationBounds_1) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (weighted_monomial_index o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sum_weighted_indices_le (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.nat_cast_le_q
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.base_pow_mono (i := 1) (j := 13) (by norm_num)
  have h5 := hN.one_le_relation_prime_pow 13
  linarith

theorem sum_prod_le_card_mul {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_local_weights_le (hN : K.ScaleSeparationBounds_1) (y : prime_place_data K dep) : ∑ j, (coordinate_local_weight K dep τ (y, j) : ℝ) ≤
    3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain y.1)
  · simp only [coordinate_local_weight, if_pos hc]
    exact sum_weighted_index_le hN (Nat.succ_le_of_lt y.2.2)
  · simp only [coordinate_local_weight, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_witness_weights_le (hN : K.ScaleSeparationBounds_1) : ∀ x : FiniteRelationWitnesses K dep, ∑ j, (relation_witness_weight K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => sum_local_weights_le hN y
  | .inr (β, false) => sum_weighted_index_le hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem normalized_coordinate_weight_bound (hN : K.ScaleSeparationBounds_1) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : NormalizedWeightCoordinates dep, ∑ j, (exists_rational_intertwiner_of_weight_vanishing K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
    · simp only [exists_rational_intertwiner_of_weight_vanishing, if_pos hc]
      exact sum_weighted_index_le hN (common_multiple_le (hτ _))
    · simp only [exists_rational_intertwiner_of_weight_vanishing, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem ultrascale_bounds (hN : K.ScaleSeparationBounds_1) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤
    (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.hundred_le_scale_1]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem scaled_rounding_of_rank_one_bounds (hN : K.ScaleSeparationBounds_1) (hS : ValuativeRankOneBounds K dep τ) : ScaledRoundingBounds K dep τ where
  generators_mem_ker_of_span_eq _ := rounded_scale_bounds (hS.tau _)
  generator_index_injective _ _ _ _ hi hi' h := bounded_generator_index_injective hi hi' h
  dependency_ne_inr_true β β' i := scaled_filtration_equivariant β β' i
  decode_succ_eq_inl x := generator_index_succ x.1 (Nat.le_of_lt_succ x.2.2)
  vanishing_order_eq_affine β i hi := generator_index_bound β i hi
  index_eq_weighted_monomial β i j hi := generator_coordinate_bound hS.tau β i j hi
  endpoint_eq_weighted_monomial β j := generator_circuit_bound hS.tau β j
  successive_measure_bounds β i := weighted_monomial_condition hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change exponent_vector_bound.int (scaled_filtration_equivariant_le K dep β (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))) = false
      cases commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) <;> rfl
    | (_, true) => rfl⟩
  zero_one_two_injective := adapted_coordinates_injective hS.tau
  adapted_coordinate_eq ω := relation_weight_zero_outside_range ω
  card := by
    obtain ⟨h1, h2, h3⟩ := prime_and_weight_card_bounds hN hS
    have h_lt_190 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.hundred_le_Q])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans h_lt_190, h2.trans h_lt_190, h3.trans h_lt_190⟩
  size x := by
    have hzs := hN.bounded_complexity_polynomial_locus
    have blo_104 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.scale_j_pos.le (hN.prime_pow_pos 12).le
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.bounded_complexity_polynomial_locus.2.2.2.2.2)
        (Nat.cast_nonneg _)
    have hW : K.prime_parameter_2 ≤ K.relation_scale := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨⟨_, hy, rfl⟩, ?_⟩
      show K.prime_parameter_2 ≤ K.relation_scale + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.length_pos_1.le
      linarith
    | .inr (_, false) =>
      exact ⟨⟨0, Nat.zero_le _, (by simp : K.relation_scale = K.relation_scale + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨rfl, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, h_loc_4948⟩ := prime_and_weight_card_bounds hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sum_prod_le_card_mul _ _ (sum_local_weights_le hN)).trans (ultrascale_bounds hN hY)
    · exact (sum_prod_le_card_mul _ _ (sum_witness_weights_le hN)).trans (ultrascale_bounds hN hI)
    · exact (sum_prod_le_card_mul _ _ (normalized_coordinate_weight_bound hN hS.tau ω)).trans (ultrascale_bounds hN h_loc_4948)

end ScaledRoundingBounds

theorem finite_relation_bound : index_block_core_compatibility := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact ScaledRoundingBounds.scaled_rounding_of_rank_one_bounds hN hS

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem le_smul_step_zero {L : Type*} [CompleteValuedLattice L] (c : ℝ≥0) (x : Mri_100 L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.nnreal_zero_smul, Mri_100.zero_step]
    simp
  · rw [Mri_100.smul_step_bounds hc, zero_div]
    exact h

private theorem le_combined_step_zero {L : Type*} [CompleteValuedLattice L] (x y : Mri_100 L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := Mri_100.inf_step_le_sum_step x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem sum_index_indicator_le_one (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem generator_weight_insert {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : FilteredNilpotentGenerators dep → ℝ≥0) (c : FilteredNilpotentGenerators dep) (s : Finset (FilteredNilpotentGenerators dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, chart_coordinate_criterion⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem representation_bound_of_monotonicity {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : BlockMatrixModel A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → augmented_index_sum}
    {w : NormalizedWeightCoordinates dep → 𝒜 → A.Pol_101} (hR : RepresentationMonotonicity K F w) (hfr : ∀ P, projective_direction_relation P w) (x : FilteredNilpotentGenerators dep → A.M.F)
    (r : FilteredNilpotentGenerators dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.LieRepresentationData F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (FilteredNilpotentGenerators dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.LieRepresentationData F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (FilteredNilpotentGenerators dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [Mri_100.zero_step]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.LieRepresentationData F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [generator_weight_insert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact le_combined_step_zero _ _ (le_smul_step_zero _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem sum_weight_rounding_error_bound {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : FilteredNilpotentGenerators dep → ℝ≥0) (α : NormalizedWeightCoordinates dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_index_indicator_le_one n (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension α.1))
  obtain ⟨β, chart_coordinate_criterion⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem core_descent_holds_1 : core_descent := by
  intro base_condition_15 finite_family_eq measure_independence_eq finite_family_eq_1 finite_type_eq real_identity A n ι _ _ K dep τ a hN hS V t ht
  have h_loc_8440 := finite_family_eq K dep τ hN hS
  have hR : RepresentationMonotonicity K a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) := measure_independence_eq K hN a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))
  have hw : ∀ P, projective_direction_relation P (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) := ((finite_family_eq_1 K).1 (NormalizedWeightCoordinates dep)).frame
  have h_loc_4948 : Fintype.card (NormalizedWeightCoordinates dep) ≤ K.Q ^ 15 := h_loc_8440.card.2.2
  have h_le_1300 : Fintype.card (FilteredNilpotentGenerators dep) ≤ K.Q ^ 15 := by
    have h := h_loc_4948
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with h_loc_22791
  have hN1 : 1 ≤ N := hN.one_le_q_pow 20
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h_le_5814 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.mul_pow_le_geometric_moment (i := 20) (j := 21) (by norm_num)
    omega
  have h_le_5254 : (Fintype.card (FilteredNilpotentGenerators dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (FilteredNilpotentGenerators dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.mul_pow_le_geometric_moment (i := 15) (j := 16) (by norm_num)
      have := hN.one_le_q_pow 15
      omega
    calc (Fintype.card (FilteredNilpotentGenerators dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ h_le_5814
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.hundred_le_Q; omega) (by norm_num)
  have h_le_6738 : Fintype.card (FilteredNilpotentGenerators dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (h_le_5254.trans (Nat.pow_le_pow_right (by have := hN.hundred_le_Q; omega) (by norm_num)))
  let r : FilteredNilpotentGenerators dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right h_le_1119.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.eval_append_rename_right 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, exists_square_parameter_configuration⟩ := representation_bound_of_monotonicity hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.eval_append_rename_right 60) (hN.scale_function_pos 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact h_le_6738)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep 0 t) (V.x 0 t) (K.eval_append_rename_right 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have h_le_3333 := hR.smul _ _ _ _ _ N hxt
    have pro_100 : K.S.Inv_100 a.F ((10 : ℕ) * K.π) :=
      ((finite_type_eq K hN).2 a.F a.irreducibility_scalar a.finite_index_condition_3 h_loc_4948).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (real_identity K hN a.F _ _ _ _ _ _ _ _ _ _ _ pro_100 h_le_3333 hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (base_condition_15 K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : NormalizedWeightCoordinates dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (sum_weight_rounding_error_bound N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast h_loc_4948
    set u := K.eval_append_rename_right 10 with hu
    have hu1 : 1 ≤ u := hN.one_le_eval_append_rename_right_of_le_sixty (by norm_num)
    have homogeneous_pred : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.scale_pow_mul_shift (a := 10) (i := 0) (j := 10) rfl, BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1]
    have h_loc_7396 : g_of_lefschetz_and_symmetric_operators K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : g_of_lefschetz_and_symmetric_operators K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.mul_kappa_le
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : NormalizedWeightCoordinates dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [homogeneous_pred]
        have hQ := hN.re_quadratic_form_pos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have h_loc_19427 : (N : ℝ) * K.eval_append_rename_right 60 = K.eval_append_rename_right 40 := by
      rw [h_loc_22791, Nat.cast_pow]
      exact hN.scale_pow_mul_shift (a := 20) rfl
    have h_loc_6274 : (K.Q : ℝ) ^ 15 * K.eval_append_rename_right 40 = K.eval_append_rename_right 25 := hN.scale_pow_mul_shift (a := 15) rfl
    have h_loc_14222 : (Fintype.card (FilteredNilpotentGenerators dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h_le_1300
    have hE : ((Finset.univ : Finset (FilteredNilpotentGenerators dep)).card : ℝ) * (N * K.eval_append_rename_right 60 + 1) ≤
        K.eval_append_rename_right 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, h_loc_19427, ← h_loc_6274]
      have := mul_le_mul_of_nonneg_right h_loc_14222 (by linarith [hN.scale_function_pos 40] : (0 : ℝ) ≤ K.eval_append_rename_right 40 + 1)
      linarith
    have hlo_139 : K.eval_append_rename_right 40 ≤ u := hN.weighted_valuation_bound (by norm_num)
    have h_loc_10886 : K.eval_append_rename_right 25 ≤ u := hN.weighted_valuation_bound (by norm_num)
    have h_le_5362 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.one_le_relation_prime_pow 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.mul_pow_le_of_mul_le (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.mul_pow_le_of_mul_le (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have h_le_3096 : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) h_le_5362
      have h_le_5361 : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          g_of_lefschetz_and_symmetric_operators K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.eval_append_rename_right 60 + ((Finset.univ : Finset (FilteredNilpotentGenerators dep)).card : ℝ) * (N * K.eval_append_rename_right 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [h_loc_19427] at h_le_5361
      rw [h_loc_19427] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h_le_1119]
    have h_loc_19003 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [h_loc_22791, Nat.cast_pow]
    rw [h_loc_19003]
    exact h_le_3096
  ·
    refine le_smul_step_zero _ _ (exists_square_parameter_configuration S fun b _ => ?_)
    have h := hS' b
    have com_102 : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.norm_kronecker_eq_mul 0 (Pi.single b 1) 0) := by
      change A.exists_bounded_metric_extension (a.mv 0) _ = _
      rw [a.eventually_bounded_scaled_displacement]
      exact A.arithmeticAction_1.one Unit _
    rw [com_102] at h
    have hl : (0 : ℝ) ≤ (V.norm_kronecker_eq_mul 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.exists_group_factorization 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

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

theorem initial_scale_le_of_mul_le (hN : K.ScaleSeparationBounds_1) {i : ℕ} (h : 2 * K.x ≤ i * K.L) : K.r₀ ≤ i :=
  Nat.ceil_le.2 ((div_le_iff₀ hN.length_pos_1).2 h)

theorem sixth_power_dyadic_bound (hN : K.ScaleSeparationBounds_1) (hτ : ∀ l, τ l ≤ 1) (l : ι) : top K τ l ≤ K.Q ^ 13 + 1 := by
  refine max_le (common_multiple_le (hτ l)) ((initial_scale_le_of_mul_le hN ?_).trans (Nat.le_succ _))
  rw [BlockMatrixModel.L, Nat.cast_pow, mul_div_cancel₀ _ (hN.prime_pow_pos 13).ne']
  linarith [hN.flat.2, hN.bounded_complexity_polynomial_locus.2.2.2.2.2]

theorem exists_top_eq_succ (l : ι) : ∃ c, top K τ l = c + 1 :=
  Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'

theorem fiber_of_bijective_sections (β : FilteredNilpotentGenerators dep) : exists_valuation_adapted_coordinates K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ := exists_top_eq_succ (K := K) (τ := τ) (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
  show scaled_filtration_equivariant_le K dep τ β (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) = _
  rw [hc, scaled_filtration_equivariant_le, hc, Nat.sub_self]
  rfl

theorem scaled_filtration_equivariant (β β' : FilteredNilpotentGenerators dep) : ∀ i, scaled_filtration_equivariant_le K dep τ β i ≠ .inr (β', true)
  | 0 => by simp [scaled_filtration_equivariant_le]
  | _ + 1 => by simp [scaled_filtration_equivariant_le]

section
variable (hT : ∀ l, top K τ l ≤ K.Q ^ 13 + 1)
include hT

theorem generator_index_succ (β : FilteredNilpotentGenerators dep) (i : ℕ) :
    scaled_filtration_equivariant_le K dep τ β (i + 1) = .inl (β, ⟨top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) - (i + 1), by have := hT (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β); omega⟩) :=
  congrArg (fun k => Sum.inl (β, k)) (Fin.ext (Nat.mod_eq_of_lt (by have := hT (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β); omega)))

theorem filtration_bound_of_le_top {β : FilteredNilpotentGenerators dep} {x : prime_place_data K dep} : ∀ {i : ℕ}, i ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) → scaled_filtration_equivariant_le K dep τ β i = .inl x →
    x.1 = β ∧ 0 < i ∧ i + x.2 = top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
  | 0, _, h => by simp [scaled_filtration_equivariant_le] at h
  | i + 1, hi, h => by
    obtain rfl := Sum.inl_injective ((generator_index_succ hT β i).symm.trans h)
    exact ⟨rfl, Nat.succ_pos _, Nat.add_sub_cancel' hi⟩

theorem bounded_generator_index_injective {β β' : FilteredNilpotentGenerators dep} : ∀ {i i' : ℕ}, i ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) → i' ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β') →
    scaled_filtration_equivariant_le K dep τ β i = scaled_filtration_equivariant_le K dep τ β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [scaled_filtration_equivariant_le, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | _ + 1, 0, _, _, h => by simp [scaled_filtration_equivariant_le] at h
  | i, i' + 1, hi, hi', h => by
    obtain ⟨rfl, -, e⟩ := filtration_bound_of_le_top hT hi (h.trans (generator_index_succ hT β' i'))
    exact ⟨rfl, by dsimp only at e; omega⟩

theorem generator_index_bound (β : FilteredNilpotentGenerators dep) : ∀ i, i ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) → hom_100 K dep τ (scaled_filtration_equivariant_le K dep τ β i) = K.relation_scale + i * K.L
  | 0, _ => by simp [scaled_filtration_equivariant_le, hom_100]
  | i + 1, hi => by
    rw [generator_index_succ hT β i]
    simp only [hom_100, Nat.sub_sub_self hi]

theorem generator_coordinate_bound (β : FilteredNilpotentGenerators dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) → relation_witness_weight K dep τ (scaled_filtration_equivariant_le K dep τ β i, j) = weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [generator_index_succ hT β i]
    simp only [relation_witness_weight, coordinate_local_weight, Nat.sub_sub_self hi]
    exact if_pos (by omega)

end

theorem generator_circuit_bound (β : FilteredNilpotentGenerators dep) (j : Fin n) :
    exists_polynomial_circuit_coefficients K dep τ (exists_valuation_adapted_coordinates K dep τ (β, false), j) = weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) j := by
  rw [fiber_of_bijective_sections]
  exact if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))

theorem weighted_monomial_index_eq_1 {o : ℕ} (ho : o < n) (i : ℕ) : (weighted_monomial_index (n := n) o i : Fin n → ℝ≥0) = transition_weight ⟨o, ho⟩ i := by
  funext j
  unfold weighted_monomial_index transition_weight
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem weighted_monomial_condition (hS : ValuativeRankOneBounds K dep τ) (β : FilteredNilpotentGenerators dep) (i : ℕ) :
    weight_vector_condition (weighted_monomial_index (n := n) (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (i + 1)) (weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) i) := by
  have ho : G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β < n := lt_of_lt_of_le β.2 (hS.depth_bounds_1 (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2
  rw [weighted_monomial_index_eq_1 ho, weighted_monomial_index_eq_1 ho]
  exact transition_weight_succ_1 _ i

theorem adapted_coordinates_injective : Function.Injective (exists_valuation_adapted_coordinates K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [fiber_of_bijective_sections, fiber_of_bijective_sections] at h
    exact congrArg (·, false) (congrArg Prod.fst (Sum.inl_injective h))
  · exact absurd h (scaled_filtration_equivariant (K := K) β β' _)
  · exact absurd h.symm (scaled_filtration_equivariant (K := K) β' β _)
  · change (Sum.inr (β, true) : FiniteRelationWitnesses K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem relation_weight_zero_outside_range (ω : ι → ℝ≥0) :
    (∀ α j, relation_weight_zero_on_left K dep τ ω (exists_valuation_adapted_coordinates K dep τ α, j) = exists_rational_intertwiner_of_weight_vanishing K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (exists_valuation_adapted_coordinates K dep τ) → relation_weight_zero_on_left K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · rw [fiber_of_bijective_sections]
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

theorem weighted_monomial_index_le (o i : ℕ) (j : Fin n) : (weighted_monomial_index o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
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
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.base_pow_mono (i := 1) (j := 13) (by norm_num)
  have h5 := hN.one_le_relation_prime_pow 13
  linarith

theorem sum_prod_le_card_mul {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_local_weights_le (hN : K.ScaleSeparationBounds_1) (hτ : ∀ l, τ l ≤ 1) (y : prime_place_data K dep) :
    ∑ j, (coordinate_local_weight K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) < top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain y.1)
  · simp only [coordinate_local_weight, if_pos hc]
    exact sum_weighted_index_le hN ((Nat.sub_le _ _).trans (sixth_power_dyadic_bound hN hτ _))
  · simp only [coordinate_local_weight, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_witness_weights_le (hN : K.ScaleSeparationBounds_1) (hτ : ∀ l, τ l ≤ 1) :
    ∀ x : FiniteRelationWitnesses K dep, ∑ j, (relation_witness_weight K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => sum_local_weights_le hN hτ y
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

theorem ultrascale_bounds (hN : K.ScaleSeparationBounds_1) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.hundred_le_scale_1]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem scaled_rounding_of_rank_one_bounds (hN : K.ScaleSeparationBounds_1) (hS : ValuativeRankOneBounds K dep τ) : ScaledRoundingBounds K dep τ where
  generators_mem_ker_of_span_eq _ := rounded_scale_bounds (hS.tau _)
  top_mem l := ⟨le_max_left _ _, le_max_right _ _, sixth_power_dyadic_bound hN hS.tau l, fun h =>
    max_eq_left (initial_scale_le_of_mul_le hN (by linarith [hN.bounded_complexity_polynomial_locus.2.2.2.2.2]))⟩
  generator_index_injective _ _ _ _ hi hi' h := bounded_generator_index_injective (sixth_power_dyadic_bound hN hS.tau) hi hi' h
  dependency_ne_inr_true β β' i := scaled_filtration_equivariant β β' i
  decode_succ_eq_inl x hx := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hx)
    rw [hc, generator_index_succ (sixth_power_dyadic_bound hN hS.tau)]
    exact congrArg (fun k => Sum.inl (x.1, k)) (Fin.ext (by dsimp only; omega))
  inl_of_index_le_top _ _ _ hi h := filtration_bound_of_le_top (sixth_power_dyadic_bound hN hS.tau) hi h
  vanishing_order_eq_affine β i hi := generator_index_bound (sixth_power_dyadic_bound hN hS.tau) β i hi
  index_eq_weighted_monomial β i j hi := generator_coordinate_bound (sixth_power_dyadic_bound hN hS.tau) β i j hi
  endpoint_eq_weighted_monomial β j := generator_circuit_bound β j
  successive_measure_bounds β i := weighted_monomial_condition hS β i
  kind := ⟨fun
    | _, 0, _ => rfl
    | β, i + 1, hi => by
      rw [generator_index_succ (sixth_power_dyadic_bound hN hS.tau)]
      exact decide_eq_true (Nat.sub_ne_zero_of_lt hi), fun
    | (β, false) => by
      rw [fiber_of_bijective_sections]
      rfl
    | (_, true) => rfl⟩
  zero_one_two_injective := adapted_coordinates_injective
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
    have hW : K.prime_parameter_2 ≤ K.relation_scale := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      refine ⟨.inr ⟨_, (Nat.sub_le _ _).trans (sixth_power_dyadic_bound hN hS.tau _), fun h => ?_, rfl⟩,
        hW.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hN.length_pos_1.le))⟩
      rw [not_not.1 (of_decide_eq_false h)]
      exact le_max_right _ _
    | .inr (_, false) => exact ⟨.inr ⟨0, Nat.zero_le _, nofun, (by simp : K.relation_scale = K.relation_scale + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨.inl ⟨rfl, rfl⟩, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, h_loc_4948⟩ := prime_and_weight_card_bounds hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sum_prod_le_card_mul _ _ (sum_local_weights_le hN hS.tau)).trans (ultrascale_bounds hN hY)
    · exact (sum_prod_le_card_mul _ _ (sum_witness_weights_le hN hS.tau)).trans (ultrascale_bounds hN hI)
    · exact (sum_prod_le_card_mul _ _ (normalized_coordinate_weight_bound hN hS.tau ω)).trans (ultrascale_bounds hN h_loc_4948)

end ScaledRoundingBounds

theorem finite_relation_bound : index_block_core_compatibility := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact ScaledRoundingBounds.scaled_rounding_of_rank_one_bounds hN hS

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

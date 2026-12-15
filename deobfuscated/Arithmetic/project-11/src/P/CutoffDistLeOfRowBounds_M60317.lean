import P.UltrascaleBounds_M74046

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

section FiniteFamilies_3
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
private theorem absolute_inner_product_diagonal_bound {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |sum_100 σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (min_le_left _ _).trans_lt x.2.isLt
  unfold sum_100
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm) hκ
  · simp

private theorem paired_residue_bound_le (S : PrimeCutoffData d n) (v : σ × Fin n → ℝ) :
    meromorphic_valuation_condition_2.paired_residue_bound S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  calc meromorphic_valuation_condition_2.paired_residue_bound S v v = ∑ x, ∑ y, v x * sum_100 σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        gcongr with x _ y _
        calc v x * sum_100 σ n S.κ x y * v y ≤ |v x| * |sum_100 σ n S.κ x y| * |v y| := by
              rw [← abs_mul, ← abs_mul]; exact le_abs_self _
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| := by
              gcongr; exact absolute_inner_product_diagonal_bound S.parameter_nonneg_4 x y
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        simp_rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

private theorem cutoff_dist_le_of_row_bounds (S : PrimeCutoffData d n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : meromorphic_valuation_condition_2.prime_cutoff_pairing S a b ≤ c := by
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 := by
    gcongr with α; exact hB α
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg n.cast_nonneg S.parameter_nonneg_4
  rw [meromorphic_valuation_condition_2.prime_cutoff_pairing, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt ((paired_residue_bound_le S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))

end FiniteFamilies_3

section Weights
variable {n : ℕ}

private theorem sum_single_index_le {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  exact mul_le_of_le_one_left hc (by exact_mod_cast h1)

private theorem sum_le_constant_add_card {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) := by gcongr with j; exact hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sum_single_index_le hc o

private theorem coordinate_pair_weight_le_1 (o i : ℕ) (j : Fin n) :
    (coordinate_pair_weight o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold coordinate_pair_weight
  split_ifs <;> simp

private theorem sum_coordinate_pair_weight_le (o i : ℕ) : ∑ j : Fin n, (coordinate_pair_weight o i j : ℝ) ≤ i + n :=
  sum_le_constant_add_card i.cast_nonneg o _ (coordinate_pair_weight_le_1 o i)

end Weights

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem sum_bool_indicator_sq {β : Type} [Fintype β] (M : ℝ) :
    ∑ x : β × Bool, (if x.2 then M else 0) ^ 2 = Fintype.card β * M ^ 2 := by
  simp [Fintype.sum_prod_type]

private theorem large_parameter_pow_bound (h : K.LargeParameterBounds) :
    (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h1 := h.hundred_mul_pow_le_pow (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h1
  linarith [h.one_le_scale_q]

omit [Fintype ι] [DecidableEq ι] in
private theorem weight_le_coordinate_indicator {s t : FilteredNilpotentGenerators dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : FilteredNilpotentGenerators dep)
    (b : Bool) (j : Fin n) :
    (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β then 1 else 0 := by
  unfold G.wt
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem prime_sum_le_quadratic (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) :
    meromorphic_valuation_condition_2.prime_cutoff_pairing K.level (extend_weight_by_zero K dep τ) (generator_weight_entry K dep τ) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant := by
  have hc : (Fintype.card (FilteredNilpotentGenerators dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_filtered_generators_le
  refine cutoff_dist_le_of_row_bounds K.level _ _
    (Sum.elim (fun _ => 0) fun x : NormalizedWeightCoordinates dep => if x.2 then 0 else (n : ℝ)) ?_
    (by have := h.prime_constant_pos; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [extend_weight_by_zero, generator_weight_entry]
    · calc ∑ j, |(extend_weight_by_zero K dep τ (.inr (β, false), j) : ℝ) -
              generator_weight_entry K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) := by
              gcongr with j
              simpa [extend_weight_by_zero, generator_weight_entry] using coordinate_pair_weight_le_1 (n := n) (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) 0 j
        _ = _ := by simp
    · simp [extend_weight_by_zero, generator_weight_entry]
  · have hsum : ∑ α : residue_data K dep,
        (Sum.elim (fun _ => (0 : ℝ)) (fun x : NormalizedWeightCoordinates dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (FilteredNilpotentGenerators dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsum]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.prime_sum_constant ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (FilteredNilpotentGenerators dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.prime_sum_constant ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) := by
          refine mul_le_mul h.level_parameter_bound_1 ?_ (by positivity) (by positivity)
          have := h.nat_cast_le_parameter
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant) ^ 2 := by nlinarith [h4]

theorem extended_weight_sum_le (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) :
    K.prime_sum_constant_3 * meromorphic_valuation_condition_2.prime_cutoff_pairing K.level (extend_weight_by_zero K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 *
        K.prime_sum_constant * K.J / 2 := by
  have hc : (Fintype.card (FilteredNilpotentGenerators dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_filtered_generators_le
  have hM := large_parameter_pow_bound h
  have tangent_size_one_of_height_axioms : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [h.one_le_scale_pow_1 13]
  have hgd : meromorphic_valuation_condition_2.prime_cutoff_pairing K.level (extend_weight_by_zero K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.prime_sum_constant
      / 2 := by
    refine cutoff_dist_le_of_row_bounds K.level _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
      (by have := h.prime_constant_pos; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
        calc ∑ j, |(extend_weight_by_zero K dep τ (.inl (β, i), j) : ℝ) - (0 : ℝ≥0)|
              ≤ ∑ j : Fin n, (coordinate_pair_weight (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) ((i : ℕ) + 1) j : ℝ) := by
                gcongr with j
                rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [extend_weight_by_zero, coordinate_radius]
                split_ifs <;> simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := sum_coordinate_pair_weight_le _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [h.nat_cast_le_parameter]
      · simp [extend_weight_by_zero]
    · have hsum : ∑ α : residue_data K dep,
          (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) (fun _ : NormalizedWeightCoordinates dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (FilteredNilpotentGenerators dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod]
      rw [hsum]
      have h_loc_10309 : 0 ≤ (K.Q : ℝ) ^ 41 * K.prime_sum_constant ^ 2 := by positivity
      calc n * K.level.κ * (Fintype.card (FilteredNilpotentGenerators dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.prime_sum_constant ^ 2) *
              (K.Q * (2 * (K.Q : ℝ) ^ 13) * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
            refine mul_le_mul h.level_parameter_bound_1 ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((K.Q : ℝ) ^ 21 * K.prime_sum_constant / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 h.hundred_le_q) h_loc_10309]
  calc K.prime_sum_constant_3 * meromorphic_valuation_condition_2.prime_cutoff_pairing K.level (extend_weight_by_zero K dep τ) 0
      ≤ K.prime_sum_constant_3 * ((K.Q : ℝ) ^ 21 * K.prime_sum_constant / 2) := by
        gcongr; exact h.prime_sum_constant_pos.le
    _ = (K.Q : ℝ) ^ 13 * K.prime_sum_constant_3 * ((K.Q : ℝ) ^ 8 * K.prime_sum_constant / 2) := by ring
    _ = _ := by rw [h.power_mul_prime_sum_constant_eq_target]; ring

theorem coeff_pairing_zero_le (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (ω : ι → ℝ≥0) :
    meromorphic_valuation_condition_2.prime_cutoff_pairing K.level (normalized_weight_family K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 *
        K.prime_sum_constant := by
  have hc : (Fintype.card (FilteredNilpotentGenerators dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_filtered_generators_le
  have hM := large_parameter_pow_bound h
  refine cutoff_dist_le_of_row_bounds K.level _ _ (fun x : NormalizedWeightCoordinates dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0)
    ?_ (by have := h.prime_constant_pos; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [normalized_weight_family]
    · have hr : (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (residue_index_bounds hs (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1
      calc ∑ j, |(normalized_weight_family K dep τ ω ((β, true), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (coordinate_pair_weight (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) j : ℝ) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [normalized_weight_family]
              split_ifs <;> simp
        _ ≤ (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) + n := sum_coordinate_pair_weight_le _ _
        _ ≤ _ := by simp only [↓reduceIte]; linarith [h.nat_cast_le_parameter]
  · rw [sum_bool_indicator_sq]
    have h_loc_20446 : 0 ≤ (K.Q : ℝ) ^ 28 * K.prime_sum_constant ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (FilteredNilpotentGenerators dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.prime_sum_constant ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
          refine mul_le_mul h.level_parameter_bound_1 ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.prime_sum_constant) ^ 2 := by nlinarith [h_loc_20446]

theorem weighted_matrix_average_le (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    meromorphic_valuation_condition_2.prime_cutoff_pairing K.level (normalized_weight_family K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0
        fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant := by
  have hc : (Fintype.card (FilteredNilpotentGenerators dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_filtered_generators_le
  refine cutoff_dist_le_of_row_bounds K.level _ _ (fun x : NormalizedWeightCoordinates dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := h.prime_constant_pos; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [normalized_weight_family, G.wt]
    · refine sum_le_constant_add_card (by norm_num) (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) _ fun j => ?_
      simp only [normalized_weight_family, G.wt, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      by_cases hτ : ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
      · obtain ⟨-, -, h1, h2⟩ := residue_index_bounds hs (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
        by_cases hj : (j : ℕ) = G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β
        · simp only [hτ, hj, coordinate_pair_weight, ↓reduceIte]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, coordinate_pair_weight, ↓reduceIte, mul_zero]
          split_ifs <;> simp
      · simp only [hτ, ↓reduceIte]
        rw [(hω _).resolve_left hτ]
        split_ifs <;> norm_num
  · rw [sum_bool_indicator_sq]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.prime_sum_constant ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [h.nat_cast_le_parameter, h.hundred_le_q]
    calc n * K.level.κ * (Fintype.card (FilteredNilpotentGenerators dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.prime_sum_constant ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ)) ^ 2) := by
          refine mul_le_mul h.level_parameter_bound_1 ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant) ^ 2 := by nlinarith [h4]

theorem prime_cutoff_weight_bounds (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (N : ℕ) (s t : FilteredNilpotentGenerators dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    meromorphic_valuation_condition_2.prime_cutoff_pairing K.level ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.prime_sum_constant)
        ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hc : (Fintype.card (FilteredNilpotentGenerators dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_filtered_generators_le
  have hcard : ∑ _x : NormalizedWeightCoordinates dep, (1 : ℝ) = 2 * Fintype.card (FilteredNilpotentGenerators dep) := by
    simp [Fintype.card_prod]
    ring
  constructor
  · refine cutoff_dist_le_of_row_bounds K.level _ _ (fun _ : NormalizedWeightCoordinates dep => (N : ℝ)) ?_
      (by have := h.prime_constant_pos; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (N : ℝ) * (if (j : ℕ) = G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β then 1 else 0) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              gcongr
              exact weight_le_coordinate_indicator hst β b j
        _ ≤ N := by simpa using sum_single_index_le (n := n) N.cast_nonneg (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β)
    · have hsum : ∑ _x : NormalizedWeightCoordinates dep, (N : ℝ) ^ 2 = 2 * Fintype.card (FilteredNilpotentGenerators dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hsum]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant ^ 2 := by positivity
      calc n * K.level.κ * (2 * Fintype.card (FilteredNilpotentGenerators dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.prime_sum_constant ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) := by
            refine mul_le_mul h.level_parameter_bound_1 ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.prime_sum_constant)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ)
          = ∑ α : NormalizedWeightCoordinates dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α : NormalizedWeightCoordinates dep, (1 : ℝ) := by
          gcongr with α
          exact (Finset.sum_le_sum fun j _ => weight_le_coordinate_indicator hst α.1 α.2 j).trans
            (sum_single_index_le zero_le_one _)
      _ = 2 * Fintype.card (FilteredNilpotentGenerators dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end ExplicitBounds_1.RationalUltrascale

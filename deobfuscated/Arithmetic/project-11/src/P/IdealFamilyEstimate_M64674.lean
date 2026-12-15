import P.FinitePlaceSumLe_M19065
import P.FinitePlaceVectorValueNonneg_M30612
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

def ideal_count_bound_2 (n q : ℕ) : ℕ := 2 * (n + 1).factorial * q ^ (n + 2)

private theorem logarithmic_factorial_estimate {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) {h : ℝ} (hh : 0 ≤ h) :
    ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) +
      ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) +
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
    (ideal_count_bound_2 n q : ℝ) * (1 + h) := by
  have hm : ((q - n : ℕ) : ℝ) = q - n := Nat.cast_sub hnq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast hn.trans hnq
  have h_loc_18470 : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have h_loc_3705 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ tangent_size_one_of_height_axioms
  have h_loc_16669 : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hF : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  set F : ℝ := ((n + 1).factorial : ℝ) with h_loc_13165
  set Q : ℝ := (q : ℝ) ^ n with h_loc_22225
  have hC : (ideal_count_bound_2 n q : ℝ) = 2 * F * (Q * (q : ℝ) ^ 2) := by
    simp only [ideal_count_bound_2, h_loc_13165, h_loc_22225]
    push_cast
    ring
  have h_loc_12245 : (n : ℝ) + 1 ≤ F := by rw [hF]; nlinarith
  have h_loc_860 : (n : ℝ) ≤ F := by linarith
  have h_inj_66 : (n.factorial : ℝ) ≤ F := by rw [hF]; nlinarith
  have h_loc_9524 : (n : ℝ) * n.factorial ≤ F := by rw [hF]; nlinarith
  have hF0 : 0 ≤ F := by linarith
  have level_ne_one : Real.log ((n : ℝ) * n.factorial) ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * n.factorial)
    linarith
  have h_le_5284 : 0 ≤ Real.log ((n : ℝ) * n.factorial) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hn1 h_loc_16669)
  have exc_100 : Real.log n.factorial ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have h_loc_11107 : 0 ≤ Real.log n.factorial := Real.log_nonneg h_loc_16669
  have hm0 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have parabolic_lie_automorphism_iff_real : ((q - n : ℕ) : ℝ) ≤ q := by rw [hm]; linarith
  have hlo_172 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have h_le_3097 : 0 ≤ (q : ℝ) * h := mul_nonneg (by linarith) hh
  have hQq : (q : ℝ) ≤ Q * (q : ℝ) ^ 2 := by nlinarith
  have pol_110 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) ≤ F * (Q * (q : ℝ) ^
      2) * h := by
    have ha : (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ q * ((n : ℝ) + 1) := by
        rw [hm]; nlinarith
    have h_loc_19373 : (n : ℝ) + 1 ≤ F * Q := by nlinarith
    calc _ ≤ (q * ((n : ℝ) + 1)) * (q * h) := mul_le_mul_of_nonneg_right ha h_le_3097
      _ = ((n : ℝ) + 1) * ((q : ℝ) ^ 2 * h) := by ring
      _ ≤ (F * Q) * ((q : ℝ) ^ 2 * h) := mul_le_mul_of_nonneg_right h_loc_19373 (mul_nonneg (sq_nonneg _)
          hh)
      _ = F * (Q * (q : ℝ) ^ 2) * h := by ring
  have polynomial_relation_iff : ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) ≤ F * (Q * (q : ℝ) ^ 2) := by
    calc _ ≤ (q : ℝ) * F := mul_le_mul parabolic_lie_automorphism_iff_real level_ne_one h_le_5284 (by linarith)
      _ = F * q := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hQq hF0
  have combined_bound_eq : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
      F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
    have combine_arithmetic_bounds : Real.log n.factorial + n * (q * h) ≤ F + F * (q * h) :=
      add_le_add exc_100 (mul_le_mul_of_nonneg_right h_loc_860 h_le_3097)
    have h_loc_2407 : 0 ≤ Real.log n.factorial + n * (q * h) := add_nonneg h_loc_11107 (mul_nonneg (by
        linarith) h_le_3097)
    calc _ ≤ (q : ℝ) * (Q * (F + F * (q * h))) :=
          mul_le_mul parabolic_lie_automorphism_iff_real (mul_le_mul_of_nonneg_left combine_arithmetic_bounds (by linarith)) (mul_nonneg (by linarith)
              h_loc_2407) (by linarith)
      _ = F * (Q * q) + F * (Q * q ^ 2) * h := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
          have : Q * q ≤ Q * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hlo_172 (by linarith)
          nlinarith
  rw [hC]
  nlinarith

theorem ideal_family_estimate : finite_family_bound_condition ideal_count_bound_2 := by
  classical
  intro K _ _ n q L hn hnq hgen x hx h_le_2899
  have has_matrix_derivative_at_ratio : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_le_8809 : n ≤ q := le_of_lt hnq
  have h_lt_325 : ∀ j, L j ≠ 0 := fun j h => h_le_2899 j (by rw [h, zero_dotProduct])
  have h_loc_2456 : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have dif_105 : ∀ s : Fin n → Fin q, Function.Injective s → (Matrix.of fun i j => L (s i)
      j).det ≠ 0 := by
    intro s hs
    have h : IsUnit (Matrix.of fun i j => L (s i) j) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp (hgen s hs)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  set E : Finset K := Finset.univ.image x ∪ Finset.univ.image (fun p : Fin q × Fin n => L p.1 p.2) ∪
    Finset.univ.image (fun j => L j ⬝ᵥ x) ∪
    Finset.univ.image (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det) with hE
  have h_mem_1007 : (⋃ z ∈ ((E.filter (· ≠ 0) : Finset K) : Set K),
      Function.mulSupport fun v : FinitePlace K => v z).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun z hz =>
      FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  set U : Finset (FinitePlace K) := h_mem_1007.toFinset with hU
  have h_mem_1709 : ∀ z ∈ E, z ≠ 0 → ∀ v, v ∉ U → v z = 1 := by
    intro z hz h_loc_8439 v wed_100
    by_contra h
    exact wed_100 (h_mem_1007.mem_toFinset.mpr
      (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, h_loc_8439⟩)) h))
  have hUx : ∀ i, x i ≠ 0 → ∀ v, v ∉ U → v (x i) = 1 := fun i =>
    h_mem_1709 _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem x (Finset.mem_univ i)))))
  have h_loc_21316 : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1 := fun j i =>
    h_mem_1709 _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Fin q × Fin n => L p.1 p.2) (Finset.mem_univ (j, i))))))
  have h_loc_24700 : ∀ j, ∀ v, v ∉ U → v (L j ⬝ᵥ x) = 1 := fun j =>
    h_mem_1709 _ (by rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => L j ⬝ᵥ x) (Finset.mem_univ j)))) (h_le_2899 j)
  have pairwise_disjoint_1 : ∀ s : Fin n → Fin q, (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U →
      v (Matrix.of fun i j => L (s i) j).det = 1 := fun s =>
    h_mem_1709 _ (by
      rw [hE]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det)
          (Finset.mem_univ s)))
  have h_loc_17369 : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ w : InfinitePlace K, 0 < infiniteNorm_1 w y := by
    intro m y hy w
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (InfinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => w (y
        i))) i)
  have h_loc_440 : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ v : FinitePlace K, 0 < finite_place_vector_value v y := by
    intro m y hy v
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (FinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => v (y
        i))) i)
  have hxU : ∀ v, v ∉ U → finite_place_vector_value v x = 1 := fun v wed_100 =>
    finite_place_vector_value_eq_one hx v fun i h => hUx i h v wed_100
  have hLU : ∀ v, v ∉ U → ∀ j, finite_place_vector_value v (L j) = 1 := fun v wed_100 j =>
    finite_place_vector_value_eq_one (h_lt_325 j) v fun i h => h_loc_21316 j i h v wed_100
  have analytic_polynomial_condition_of_special_linear : ∀ v : FinitePlace K,
      0 ≤ (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
          v.maximalIdeal.ne_bot)))
  have h_loc_13765 : ∀ v, v ∉ U →
      ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)) = 0 := by
    intro v wed_100
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hxU v wed_100, hLU v wed_100 j, h_loc_24700 j v wed_100]
    norm_num
  set T : Finset (FinitePlace K) := U.filter fun v =>
    (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
      ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)) with hT
  have h_le_4595 : linear_forms_height L x * (Module.finrank ℚ K : ℝ) =
      ∑ v ∈ U, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x))) := by
    unfold linear_forms_height
    rw [div_mul_cancel₀ _ has_matrix_derivative_at_ratio.ne']
    refine finsum_eq_sum_of_support_subset _ fun v wed_100 => ?_
    by_contra h
    apply wed_100
    show min _ _ = 0
    rw [h_loc_13765 v fun h' => h (Finset.mem_coe.mpr h'), min_eq_right (analytic_polynomial_condition_of_special_linear v)]
  have h_loc_3903 : Real.log (finite_place_finset_weight T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal :
      ℝ) := by
    unfold finite_place_finset_weight
    exact Real.log_prod fun v _ => Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
        v.maximalIdeal.ne_bot)
  have h_loc_11382 : ∑ v ∈ U, ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)) =
      ∑ v ∈ T, ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)) +
        (linear_forms_height L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (finite_place_finset_weight T)) := by
    rw [h_le_4595, h_loc_3903, Finset.mul_sum]
    have h1 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)))
      (fun v => ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)))
    have h2 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)))
      (fun v => min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x))))
    rw [← hT] at h1 h2
    have h3 : ∑ v ∈ T, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ T, (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_congr rfl fun v wed_100 => by
        rw [hT] at wed_100
        exact min_eq_left (le_of_lt (Finset.mem_filter.mp wed_100).2)
    have h4 : ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)))),
        min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          (∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)))),
          ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)) :=
      Finset.sum_congr rfl fun v wed_100 => min_eq_right (not_lt.mp (Finset.mem_filter.mp wed_100).2)
    linarith
  have h_loc_2255 : ∀ w : InfinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, w (L (fr i) ⬝ᵥ x) ≤ w (L j ⬝ᵥ x) := fun w =>
    exists_injective_le_complement h_le_8809 (fun j => w (L j ⬝ᵥ x))
  have h_loc_19219 : ∀ v : FinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, v (L (fr i) ⬝ᵥ x) ≤ v (L j ⬝ᵥ x) := fun v =>
    exists_injective_le_complement h_le_8809 (fun j => v (L j ⬝ᵥ x))
  choose h_loc_6440 h_arg_3645 h_arg_9472 using h_loc_2255
  choose arithmetic_parameter_bound_3 h_arg_12991 h_arg_6673 using h_loc_19219
  refine ⟨T, h_loc_6440, arithmetic_parameter_bound_3, ⟨fun w => hgen _ (h_arg_3645 w), fun v _ => hgen _ (h_arg_12991 v)⟩, ?_⟩
  have h_loc_19660 : ∀ w : InfinitePlace K,
      ∑ j, Real.log (infiniteNorm_1 w x * infiniteNorm_1 w (L j) / w (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (infiniteNorm_1 w x / w (L (h_loc_6440 w i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm_1 w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (h_loc_6440 w i) j).det)) := fun w =>
    matrix_absolute_value_bound_of_sum_bound w.1 (fun m => (m : ℝ)) (fun m => Nat.cast_nonneg m)
      (fun t f B hB h => absolute_value_sum_le_card_mul w t f B hB h) hn L x hx h_le_2899 (h_loc_6440 w) (h_arg_3645 w) (h_arg_9472 w)
      (InfinitePlace.pos_iff.mpr (dif_105 _ (h_arg_3645 w)))
      (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have h_loc_16404 : ∀ v : FinitePlace K,
      ∑ j, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (finite_place_vector_value v x / v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finite_place_vector_value v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) -
            Real.log (v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det)) := fun v =>
    matrix_absolute_value_bound_of_sum_bound v.1 (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun t f B hB h => finite_place_sum_le v t f B hB h) hn L x hx h_le_2899 (arithmetic_parameter_bound_3 v) (h_arg_12991 v) (h_arg_6673 v)
      (FinitePlace.pos_iff.mpr (dif_105 _ (h_arg_12991 v))) (mul_pos one_pos one_pos)
  have h_loc_14739 : Real.log (relativeLogHeight_1 x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x) +
      ∑ v ∈ U, Real.log (finite_place_vector_value v x) := log_relative_height_eq_sum x U (h_loc_17369 x hx) (h_loc_440 x hx) hxU
  have hG : ∀ j, Real.log (relativeLogHeight_1 x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x * infiniteNorm_1 w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)) := by
    intro j
    have hpf := log_product_formula_of_finite_support (h_le_2899 j) U (h_loc_24700 j)
    have hnn := height_vector_place_formula (h_lt_325 j) U (fun i h v wed_100 => h_loc_21316 j i h v wed_100)
    have even_height_reindex : ∀ w : InfinitePlace K, Real.log (infiniteNorm_1 w x * infiniteNorm_1 w (L j) / w (L j ⬝ᵥ x)) =
        Real.log (infiniteNorm_1 w x) + Real.log (infiniteNorm_1 w (L j)) - Real.log (w (L j ⬝ᵥ x)) := fun w => by
      rw [Real.log_div (mul_pos (h_loc_17369 x hx w) (h_loc_17369 (L j) (h_lt_325 j) w)).ne'
        (InfinitePlace.pos_iff.mpr (h_le_2899 j)).ne', Real.log_mul (h_loc_17369 x hx w).ne' (h_loc_17369 (L j) (h_lt_325
            j) w).ne']
    have upper_half_plane_twist : ∀ v : FinitePlace K, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)) =
        Real.log (finite_place_vector_value v x) + Real.log (finite_place_vector_value v (L j)) - Real.log (v (L j ⬝ᵥ x)) := fun v => by
      rw [Real.log_div (mul_pos (h_loc_440 x hx v) (h_loc_440 (L j) (h_lt_325 j) v)).ne'
        (FinitePlace.pos_iff.mpr (h_le_2899 j)).ne', Real.log_mul (h_loc_440 x hx v).ne' (h_loc_440 (L j) (h_lt_325
            j) v).ne']
    rw [h_loc_14739]
    simp only [even_height_reindex, upper_half_plane_twist, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hA : (q : ℝ) * Real.log (relativeLogHeight_1 x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm_1 w x * infiniteNorm_1 w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)) := by
    calc (q : ℝ) * Real.log (relativeLogHeight_1 x) = ∑ _j : Fin q, Real.log (relativeLogHeight_1 x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x * infiniteNorm_1 w (L j) /
          w (L j ⬝ᵥ x)) +
          ∑ v ∈ U, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x))) := Finset.sum_le_sum fun j _
              => hG j
      _ = _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.mul_sum]
          congr 1 <;> exact Finset.sum_comm
  have hI2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm_1 w x * infiniteNorm_1 w (L j) / w (L j
      ⬝ᵥ x)) ≤
      ∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x / w (L (h_loc_6440 w i) ⬝ᵥ x)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm_1 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (h_loc_6440 w i) j).det))) := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (∑ i, Real.log (infiniteNorm_1 w x / w (L (h_loc_6440 w i) ⬝ᵥ x)) +
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm_1 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (h_loc_6440 w i) j).det)))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [h_loc_19660 w])
              (Nat.cast_nonneg _)
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_add, Finset.mul_sum]
  have dimension_eq_1 : ∑ v ∈ T, ∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)) ≤
      ∑ v ∈ T, ∑ i, Real.log (finite_place_vector_value v x / v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) +
        ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finite_place_vector_value v (L
            j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v
              i) j).det))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [h_loc_16404 v]
  have ha0 : 0 ≤ (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) := by positivity
  have h_le_5363 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_11879 : ∀ w : InfinitePlace K, -Real.log (w (Matrix.of fun i j => L (h_loc_6440 w i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro w
    have h0 := Real.posLog_sub_posLog_inv (x := w (Matrix.of fun i j => L (h_loc_6440 w i) j).det)
    have h1 := Real.posLog_nonneg (x := w (Matrix.of fun i j => L (h_loc_6440 w i) j).det)
    have h2 : Real.posLog (w (Matrix.of fun i j => L (h_loc_6440 w i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (w (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (h_loc_6440 w))
    linarith
  have hDF : ∀ v : FinitePlace K, -Real.log (v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro v
    have h0 := Real.posLog_sub_posLog_inv (x := v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det)
    have h1 := Real.posLog_nonneg (x := v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det)
    have h2 : Real.posLog (v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (v (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (arithmetic_parameter_bound_3 v))
    linarith
  have h_loc_11362 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm_1 w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (h_loc_6440 w i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm_1 w (L j))) +
        ((q - n : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log ((n : ℝ) * n.factorial)) +
        ((q - n : ℕ) : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm_1 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
              ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left (h_loc_11879 w) h_le_5363]) (Nat.cast_nonneg _)
      _ = _ := by
          have e : ∀ w : InfinitePlace K, (w.mult : ℝ) *
              (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm_1 w (L
                  j))) +
                ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) =
              ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ((w.mult : ℝ) * Real.log (max 1 (⨆
                  j, infiniteNorm_1 w (L j)))) +
                ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) * (w.mult : ℝ) +
                ((q - n : ℕ) : ℝ) * ((w.mult : ℝ) *
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i)
                      j).det)⁻¹) := fun w => by ring
          rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h_loc_2456]
          ring
  have h_mem_178 : ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j,
      finite_place_vector_value v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v
              i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ∑ v ∈ U, Real.log (max 1 (⨆ j, finite_place_vector_value v (L
          j))) +
        ((q - n : ℕ) : ℝ) * ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L
            (s i) j).det)⁻¹ := by
    have h_loc_21315 : Real.log ((1 : ℝ) * 1) = 0 := by norm_num
    calc _ ≤ ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finite_place_vector_value
           v (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) :=
          Finset.sum_le_sum fun v _ => by
            rw [h_loc_21315]; linarith [mul_le_mul_of_nonneg_left (hDF v) h_le_5363]
      _ ≤ ∑ v ∈ U, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finite_place_vector_value v
          (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (by
              rw [hT]; exact Finset.filter_subset _ _) fun v _ _ => ?_
          exact add_nonneg (mul_nonneg ha0 (Real.log_nonneg (le_max_left _ _)))
            (mul_nonneg h_le_5363 (Finset.sum_nonneg fun s _ => Real.posLog_nonneg))
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSM := linear_forms_place_sum hn L U h_loc_21316
  have hP : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm_1 w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, finite_place_vector_value v (L j))))) := by
    have hlo_119 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
        ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ =
        ∑ s : Fin n → Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
          ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [hlo_119]
    calc _ ≤ ∑ _s : Fin n → Fin q, ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
          n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm_1 w (L j))) +
            ∑ v ∈ U, Real.log (max 1 (⨆ j, finite_place_vector_value v (L j))))) :=
          Finset.sum_le_sum fun s _ => determinant_place_sum L s U (pairwise_disjoint_1 s)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  obtain ⟨h_arg_12373, hD0, -, -⟩ := fueter_polya_conjecture_holds_3 K n q L ∅
  have hlo_101 := logarithmic_factorial_estimate hn h_le_8809 h_arg_12373
  have h_loc_12741 : 1 + listHeight_1 L ≤ log_height_linear_family L := by unfold log_height_linear_family; linarith
  have analytic_geometry : (0 : ℝ) ≤ ideal_count_bound_2 n q := Nat.cast_nonneg _
  set right_index_finset := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm_1 w (L j))) with hSI
  set SmoothHypersurfaces_1 := ∑ v ∈ U, Real.log (max 1 (⨆ j, finite_place_vector_value v (L j))) with h_mem_130
  have h_le_2313 : 0 ≤ right_index_finset + SmoothHypersurfaces_1 := by
    rw [hSI, h_mem_130]
    exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        (le_max_left _ _)))
      (Finset.sum_nonneg fun v _ => Real.log_nonneg (le_max_left _ _))
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_ne_zero_368 : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
  have h1 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (right_index_finset + SmoothHypersurfaces_1) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * ((Module.finrank ℚ K : ℝ) * listHeight_1 L)) :=
    mul_le_mul_of_nonneg_left hSM ha0
  have h3 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
      n * (right_index_finset + SmoothHypersurfaces_1))) ≤
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (q * ((Module.finrank ℚ K : ℝ) * listHeight_1 L)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hSM form_nonneg_of_mem)) h_ne_zero_368) h_le_5363
  have h2 := mul_le_mul_of_nonneg_left hP h_le_5363
  have h4 := mul_le_mul_of_nonneg_left (hlo_101.trans (mul_le_mul_of_nonneg_left h_loc_12741 analytic_geometry)) has_matrix_derivative_at_ratio.le
  have hlo_102 : (q : ℝ) * Real.log (relativeLogHeight_1 x) ≤
      ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x / w (L (h_loc_6440 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finite_place_vector_value v x / v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x))) +
      linear_forms_height L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (finite_place_finset_weight T) +
      (ideal_count_bound_2 n q : ℝ) * log_height_linear_family L * (Module.finrank ℚ K : ℝ) := by
    linarith [hA, h_loc_11382, hI2, dimension_eq_1, h_loc_11362, h_mem_178, h1, h2, h3, h4]
  have h_diff_20 : (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ has_matrix_derivative_at_ratio.ne'
  show (q : ℝ) * (Real.log (relativeLogHeight_1 x) / (Module.finrank ℚ K : ℝ)) ≤
    ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x / w (L (h_loc_6440 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finite_place_vector_value v x / v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ) +
      linear_forms_height L x - (n.choose 2 : ℝ) * (Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ)) +
      (ideal_count_bound_2 n q : ℝ) * log_height_linear_family L
  calc (q : ℝ) * (Real.log (relativeLogHeight_1 x) / (Module.finrank ℚ K : ℝ)) =
        (q : ℝ) * Real.log (relativeLogHeight_1 x) * (Module.finrank ℚ K : ℝ)⁻¹ := by ring
    _ ≤ (((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x / w (L (h_loc_6440 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finite_place_vector_value v x / v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x))) +
      linear_forms_height L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (finite_place_finset_weight T) +
      (ideal_count_bound_2 n q : ℝ) * log_height_linear_family L * (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hlo_102 (inv_nonneg.mpr has_matrix_derivative_at_ratio.le)
    _ = _ := by
        rw [show ∀ a b c e : ℝ, (a + b * (Module.finrank ℚ K : ℝ) - c + e * (Module.finrank ℚ K :
            ℝ)) *
            (Module.finrank ℚ K : ℝ)⁻¹ = a * (Module.finrank ℚ K : ℝ)⁻¹ +
              b * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) - c * (Module.finrank ℚ
                  K : ℝ)⁻¹ +
              e * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) from fun a b c e => by
                  ring, h_diff_20]
        ring

end ExplicitBounds_1.EffectiveSubspace_1

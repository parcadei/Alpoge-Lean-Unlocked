import P.Kappa40_M96122
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem log_ratio_sum_bound {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ r, 0 < f r)
    (k : Fin (n + 1)) {a c : ℝ} (hc : 0 < c) (ha : f k ≤ c * a) :
    ((n : ℝ) + 1) * Real.log (f k) - ∑ r, Real.log (f r) - n * Real.log c ≤
      ∑ i : Fin n, Real.log (a / f (k.succAbove i)) := by
  have ha0 : 0 < a := pos_of_mul_pos_right ((hf k).trans_le ha) hc.le
  have exh_100 : Real.log (f k) ≤ Real.log c + Real.log a := by
    rw [← Real.log_mul hc.ne' ha0.ne']
    exact Real.log_le_log (hf k) ha
  have hsplit : ∑ r, Real.log (f r) = Real.log (f k) + ∑ i : Fin n, Real.log (f (k.succAbove i)) :=
    Fin.sum_univ_succAbove _ k
  have height_ratio_le : ∑ i : Fin n, Real.log (a / f (k.succAbove i)) =
      n * Real.log a - ∑ i : Fin n, Real.log (f (k.succAbove i)) := by
    rw [Finset.sum_congr rfl fun i _ => Real.log_div ha0.ne' (hf (k.succAbove i)).ne',
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [height_ratio_le, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left exh_100 hn]

omit [NumberField K] in
private theorem linear_independent_successor_vectors (n : ℕ) (k : Fin (n + 1)) :
    LinearIndependent K fun i => successor_vector_family (K := K) n (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, h_loc_16545, h_le_3485⟩ : ∃ G : Fin (n + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • successor_vector_family (K := K) n r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, h_loc_16545, zero_smul, zero_add]
    simpa only [h_le_3485] using hg
  have h_loc_18213 : ∀ j : Fin n, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, successor_vector_family, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ h_loc_16545
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := h_loc_18213 s
      rw [h_loc_16545, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := h_loc_18213 j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← h_le_3485 i]
  exact hG _

omit [NumberField K] in
private theorem successor_dot_tail {n : ℕ} (x : Fin (n + 1) → K) (hx : ∑ i, x i = 0)
    (r : Fin (n + 1)) :
    successor_vector_family n r ⬝ᵥ (fun j : Fin n => x j.succ) = if r = 0 then -x 0 else x r := by
  rw [Fin.sum_univ_succ] at hx
  refine Fin.cases ?_ (fun s => ?_) r
  · simp [dotProduct, successor_vector_family]
    linear_combination hx
  · simp [dotProduct, successor_vector_family, Fin.succ_ne_zero, Fin.succ_inj]

theorem packing_polynomial_condition_holds : packing_polynomial_condition := by
  classical
  intro K _ _ n hn x hsum h_loc_21909
  have hx0 : ∀ r, x r ≠ 0 := by
    intro r
    have h := h_loc_21909 {r} (Finset.singleton_nonempty r) (by
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    simpa using h
  have h_loc_7661 := successor_dot_tail x hsum
  have h_loc_17819 : ∀ (w : InfinitePlace K) r,
      w (successor_vector_family n r ⬝ᵥ (fun j : Fin n => x j.succ)) = w (x r) := by
    intro w r
    rw [h_loc_7661 r]
    split_ifs with h
    · rw [h, InfinitePlace.coe_apply, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have h_loc_15202 : ∀ (v : FinitePlace K) r,
      v (successor_vector_family n r ⬝ᵥ (fun j : Fin n => x j.succ)) = v (x r) := by
    intro v r
    rw [h_loc_7661 r]
    split_ifs with h
    · rw [h, FinitePlace.coe_apply, FinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have h_loc_24398 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hsum
    linear_combination hsum
  have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h_mem_1724 : ∀ w : InfinitePlace K, ∃ k, w (x k) = infiniteNorm_1 w x := fun w => exists_eq_ciSup_of_finite
  have h_loc_4649 : ∀ v : FinitePlace K, ∃ k, v (x k) = finite_place_vector_value v x := fun v => exists_eq_ciSup_of_finite
  choose gram_pairing_constraint h_mem_1724 using h_mem_1724
  choose fintype_matrix_fiber h_loc_4649 using h_loc_4649
  have h_loc_25092 : ∀ w : InfinitePlace K, 0 < infiniteNorm_1 w x := fun w => by
    rw [← h_mem_1724 w]; exact InfinitePlace.pos_iff.mpr (hx0 _)
  have h_loc_12882 : ∀ v : FinitePlace K, 0 < finite_place_vector_value v x := fun v => by
    rw [← h_loc_4649 v]; exact FinitePlace.pos_iff.mpr (hx0 _)
  have finite_point_modification : ∀ w : InfinitePlace K, infiniteNorm_1 w x ≤ n * infiniteNorm_1 w (fun j : Fin n => x j.succ) := by
    intro w
    have hy : ∀ j : Fin n, w (x j.succ) ≤ infiniteNorm_1 w (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => w (x j.succ))) j
    have hy0 : 0 ≤ infiniteNorm_1 w (fun j : Fin n => x j.succ) :=
      (apply_nonneg w _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, w (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => ?_) r
    · change w (x 0) ≤ _
      rw [h_loc_24398, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le _ _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hy j).trans ?_
      simp
    · exact (hy s).trans (le_mul_of_one_le_left hy0 hn1)
  have filtered_interpolant : ∀ v : FinitePlace K, finite_place_vector_value v x ≤ 1 * finite_place_vector_value v (fun j : Fin n => x j.succ) := by
    intro v
    rw [one_mul]
    have hy : ∀ j : Fin n, v (x j.succ) ≤ finite_place_vector_value v (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => v (x j.succ))) j
    have hy0 : 0 ≤ finite_place_vector_value v (fun j : Fin n => x j.succ) :=
      (apply_nonneg v _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, v (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => hy s) r
    change v (x 0) ≤ _
    rw [h_loc_24398, FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
    exact Finset.sum_induction _ (fun z => v z ≤ finite_place_vector_value v (fun j : Fin n => x j.succ))
      (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by simpa using hy0)
      (fun j _ => hy j)
  have hU : (⋃ r, Function.mulSupport fun v : FinitePlace K => v (x r)).Finite :=
    Set.finite_iUnion fun r => FinitePlace.hasFiniteMulSupport (hx0 r)
  set U := hU.toFinset
  have h_loc_7582 : ∀ r, Function.mulSupport (fun v : FinitePlace K => v (x r)) ⊆ (U : Set (FinitePlace
      K)) :=
    fun r v wed_100 => Finset.mem_coe.mpr (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨r, wed_100⟩))
  have h_loc_22485 : ∀ v, v ∉ U → ∀ r, v (x r) = 1 := by
    intro v wed_100 r
    by_contra h
    exact wed_100 (Finset.mem_coe.mp (h_loc_7582 r (Function.mem_mulSupport.mpr h)))
  set P : FinitePlace K → Prop := fun v => ∃ i j, v (x i) ≠ v (x j) with h_loc_20177
  have h_le_6114 : ∀ v, ¬ P v → ∀ r, finite_place_vector_value v x = v (x r) := by
    intro v wed_100 r
    simp only [h_loc_20177, not_exists, not_not] at wed_100
    unfold finite_place_vector_value
    rw [show (fun i => v (x i)) = fun _ => v (x r) from funext fun i => wed_100 i r]
    exact ciSup_const
  have h_loc_16544 : ∀ v, P v → v ∈ U := by
    intro v wed_100
    by_contra h
    obtain ⟨i, j, hij⟩ := wed_100
    exact hij (by rw [h_loc_22485 v h i, h_loc_22485 v h j])
  set T := U.filter P with h_arg_14208
  refine ⟨T, fun w => (gram_pairing_constraint w).succAbove, fun v => (fintype_matrix_fiber v).succAbove,
    And.intro (fun w => linear_independent_successor_vectors n _)
      (fun v _ => linear_independent_successor_vectors n _), ?_, ?_⟩
  ·
    unfold finite_place_finset_weight coordinate_height_2
    congr 1
    rw [Real.log_prod fun v _ => Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)]
    rw [finsum_eq_sum_of_support_subset (s := U), h_arg_14208, Finset.sum_filter]
    intro v wed_100
    rw [Function.mem_support] at wed_100
    refine Finset.mem_coe.mpr (h_loc_16544 v ?_)
    by_contra h
    exact wed_100 (if_neg h)
  ·
    set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
    have has_matrix_derivative_at_ratio : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have h_loc_2456 : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
      rw [hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h_loc_12498 : Function.mulSupport (fun v : FinitePlace K => finite_place_vector_value v x) ⊆ (U : Set (FinitePlace
        K)) := by
      intro v wed_100
      by_contra h
      apply Function.mem_mulSupport.mp wed_100
      have hP : ¬ P v := fun hp => h (Finset.mem_coe.mpr (h_loc_16544 v hp))
      rw [h_le_6114 v hP 0, h_loc_22485 v (fun h' => h (Finset.mem_coe.mpr h')) 0]
    have h_loc_4939 : Real.log (relativeLogHeight_1 x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x) +
        ∑ v ∈ U, Real.log (finite_place_vector_value v x) := by
      unfold relativeLogHeight_1
      rw [finprod_eq_prod_of_mulSupport_subset _ h_loc_12498]
      rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (h_loc_25092 w) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (h_loc_12882 v).ne'),
        Real.log_prod fun w _ => (pow_pos (h_loc_25092 w) _).ne', Real.log_prod fun v _ => (h_loc_12882
            v).ne']
      simp only [Real.log_pow]
    have hpf : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ v ∈ U, Real.log (v (x r)) = 0 := by
      intro r
      have h := prod_abs_eq_one (hx0 r)
      rw [finprod_eq_prod_of_mulSupport_subset _ (h_loc_7582 r)] at h
      have h' := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
          (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'),
        Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne',
        Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'] at h'
      simpa only [Real.log_pow] using h'
    set e : ℝ := ∑ v ∈ U.filter (fun v => ¬ P v), Real.log (finite_place_vector_value v x) with he
    have h_mem_685 : ∑ v ∈ U, Real.log (finite_place_vector_value v x) = ∑ v ∈ T, Real.log (finite_place_vector_value v x) + e := by
      rw [he, h_arg_14208, Finset.sum_filter_add_sum_filter_not]
    have h_mem_2234 : ∀ r, ∑ v ∈ U, Real.log (v (x r)) = ∑ v ∈ T, Real.log (v (x r)) + e := by
      intro r
      rw [← Finset.sum_filter_add_sum_filter_not U P, he, ← h_arg_14208]
      congr 1
      exact Finset.sum_congr rfl fun v wed_100 => by rw [h_le_6114 v (Finset.mem_filter.mp wed_100).2 r]
    have hA : ∀ w : InfinitePlace K, ((n : ℝ) + 1) * Real.log (infiniteNorm_1 w x) -
        ∑ r, Real.log (w (x r)) - n * Real.log n ≤
        ∑ i : Fin n, Real.log (infiniteNorm_1 w (fun j : Fin n => x j.succ) /
          w (successor_vector_family n ((gram_pairing_constraint w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro w
      simp only [h_loc_17819]
      rw [← h_mem_1724 w]
      exact log_ratio_sum_bound (fun r => w (x r)) (fun r => InfinitePlace.pos_iff.mpr (hx0 r))
        (gram_pairing_constraint w) form_nonneg_of_mem (by show w (x (gram_pairing_constraint w)) ≤ _; rw [h_mem_1724 w]; exact finite_point_modification w)
    have hB : ∀ v : FinitePlace K, ((n : ℝ) + 1) * Real.log (finite_place_vector_value v x) - ∑ r, Real.log (v (x r)) ≤
        ∑ i : Fin n, Real.log (finite_place_vector_value v (fun j : Fin n => x j.succ) /
          v (successor_vector_family n ((fintype_matrix_fiber v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro v
      simp only [h_loc_15202]
      rw [← h_loc_4649 v]
      have := log_ratio_sum_bound (fun r => v (x r)) (fun r => FinitePlace.pos_iff.mpr (hx0 r))
        (fintype_matrix_fiber v) one_pos (by show v (x (fintype_matrix_fiber v)) ≤ _; rw [h_loc_4649 v]; exact filtered_interpolant v)
      simpa only [Real.log_one, mul_zero, sub_zero] using this
    have h_loc_16862 : ((n : ℝ) + 1) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x) -
        ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) - d * (n * Real.log n) ≤
        ∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) *
          Real.log (infiniteNorm_1 w (fun j : Fin n => x j.succ) /
            w (successor_vector_family n ((gram_pairing_constraint w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      have hle := Finset.sum_le_sum fun (w : InfinitePlace K) (_ : w ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hA w) (Nat.cast_nonneg (w.mult))
      refine le_of_eq_of_le ?_ (hle.trans_eq (Finset.sum_congr rfl fun w _ => by
          rw [Finset.mul_sum]))
      rw [← h_loc_2456, Finset.mul_sum, Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum]
      ring
    have h_loc_18543 : ((n : ℝ) + 1) * ∑ v ∈ T, Real.log (finite_place_vector_value v x) - ∑ r, ∑ v ∈ T, Real.log (v (x r)) ≤
        ∑ v ∈ T, ∑ i : Fin n, Real.log (finite_place_vector_value v (fun j : Fin n => x j.succ) /
          v (successor_vector_family n ((fintype_matrix_fiber v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun v (_ : v ∈ T) => hB v)
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    have h_loc_1428 : ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ r, ∑ v ∈ T, Real.log (v (x r)) = -(((n : ℝ) + 1) * e) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
          ∑ v ∈ T, Real.log (v (x r)) = -e := fun r => by linarith [hpf r, h_mem_2234 r]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    unfold linear_forms_place_weight affineHeight_1
    beta_reduce
    rw [← hd, le_div_iff₀ has_matrix_derivative_at_ratio]
    have hgoal : (((n : ℝ) + 1) * (Real.log (relativeLogHeight_1 x) / d) - n * Real.log n) * d =
        ((n : ℝ) + 1) * Real.log (relativeLogHeight_1 x) - d * (n * Real.log n) := by
      first | (field_simp; ring) | field_simp
    rw [hgoal, h_loc_4939, h_mem_685]
    linarith [h_loc_16862, h_loc_18543, h_loc_1428]

end ExplicitBounds_1.EffectiveSubspace_1

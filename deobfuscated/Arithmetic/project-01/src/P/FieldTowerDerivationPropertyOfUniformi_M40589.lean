import P.NormKroneckerEqMul_M86950
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.ValuedLinearMap
open NumberField Height ValuedFieldExtensions_6 E291425 Real
open Module (finrank)
theorem field_tower_derivation_property_of_uniformity {E : Type} [Field E] [NumberField E] (w : FinitePlace E) {x y : E} (n : x ≠ 0) (h : w x < w y) :
    log (E291425.isi_100 w) + log (w x) ≤ log (w y) := by
  have a : 0 < w x := FinitePlace.pos_iff.2 n
  have b := a.trans h
  have c := finite_place_le_inv_of_lt_one w (show w (x / y) < 1 by rwa [map_div₀, div_lt_one b])
  rw [map_div₀] at c
  have := log_le_log (div_pos a b) c
  rw [log_div a.ne' b.ne', log_inv] at this
  linarith
theorem integral_submodule_comparison : coordinate_height_bound_of_place_estimates := by
  intro E ι ι' ι'' B κ _ _ _ _ _ _ _ γ s b j v e N C e0 hN hs h0 hi hf hb hc
  classical
  have := Fintype.ofFinite B
  have := Fintype.ofFinite κ
  have d0 := AlgebraicCoordinates_1.number_field_finrank_pos E
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) ≤ e := e.cast_nonneg
  by_cases ha : γ = 0
  · rw [ha, AlgebraicCoordinates_1.lie_hom_map_zero, mul_zero]
    exact add_nonneg (AlgebraicCoordinates_1.integer_invariant_nonneg _) (mul_nonneg tendsto_inv_pow_at_top_zero (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => AlgebraicCoordinates_1.integer_invariant_nonneg _)
      (le_max_right _ _)) (by positivity)))
  have : Nonempty ι := let ⟨i, _⟩ := Function.ne_iff.1 ha; ⟨i⟩
  have is_compatible_lie_extension : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have le : ∀ {σ : Type} [Fintype σ] (w : E → ℝ) (x : σ → E) i, w (x i) ≤ ⨆ i, w (x i) := fun w x i =>
    le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) i
  have t0 : ∀ w : E → ℝ, w 1 = 1 → ∀ l, 0 ≤ log (⨆ i, w (![1, b l] i)) := fun w o l => log_nonneg (o.ge.trans (le w ![1, b l] 0))
  have key : ∀ w : FinitePlace E, ∃ β, e * log (⨆ i, w (γ i)) ≤ log (⨆ i, w (s i)) + e * (log (w (j β)) -
      if ∃ i, w (v β i) ≠ 1 then log (E291425.isi_100 w) else 0) - (e + 1) * log (w N) + e * ∑ l, log (⨆ i, w (![1, b l] i)) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => FinitePlace.pos_iff.2
    have pa := iSup_weight_pos w p ha
    have pb := iSup_weight_pos w p hs
    obtain ⟨i, m⟩ : ∃ i, w (γ i) = ⨆ i, w (γ i) := exists_eq_ciSup_of_finite
    obtain ⟨β, k, h1, h2⟩ := hf w i
    rw [← m] at pa ⊢
    have eventually_eq_of_equal_invariants := p _ (h0 β).1
    have u := mul_le_mul_of_nonneg_left (le w s k) (pow_pos eventually_eq_of_equal_invariants e).le
    have g1 := log_le_log (mul_pos (p _ is_compatible_lie_extension) (pow_pos pa e)) (h1.trans u)
    rw [log_mul (p _ is_compatible_lie_extension).ne' (pow_pos pa e).ne', log_mul (pow_pos eventually_eq_of_equal_invariants e).ne' pb.ne', log_pow, log_pow] at g1
    have height_one_prime_weight := mul_le_mul_of_nonneg_left (log_nonpos (p _ is_compatible_lie_extension).le (finite_place_nat_le_one w N)) tendsto_inv_pow_at_top_zero
    have exists_subst_hom_preserving_constant := mul_nonneg tendsto_inv_pow_at_top_zero (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => t0 w (map_one w) l)
    refine ⟨β, ?_⟩
    split_ifs with c
    swap
    · linarith
    by_cases c1 : w N = 1
    swap
    · have := mul_le_mul_of_nonneg_left (field_tower_derivation_property_of_uniformity w is_compatible_lie_extension (y := 1) (((finite_place_nat_le_one w N).lt_of_ne c1).trans_eq (map_one w).symm)) tendsto_inv_pow_at_top_zero
      rw [map_one, log_one] at this
      linarith
    by_cases c2 : ∀ l, w (b l) ≤ 1
    · obtain ⟨ξ, x⟩ := hb w c2
      have q := ((h2 c1).resolve_left fun a => c.elim fun l n => n (a l)).trans_le u
      rw [x] at pb q ⊢
      rw [← mul_pow, ← map_mul] at q
      have := mul_le_mul_of_nonneg_left (field_tower_derivation_property_of_uniformity w (FinitePlace.pos_iff.1 pa) (lt_of_pow_lt_pow_left₀ e (apply_nonneg w _) q)) tendsto_inv_pow_at_top_zero
      rw [map_mul, log_mul eventually_eq_of_equal_invariants.ne' ((pow_ne_zero_iff e0.ne').1 pb.ne')] at this
      rw [log_pow, c1, log_one]
      linarith
    · obtain ⟨l, n⟩ := not_forall.1 c2
      have a := field_tower_derivation_property_of_uniformity w one_ne_zero (y := b l) ((map_one w).trans_lt (not_le.1 n))
      rw [map_one, log_one, add_zero] at a
      have := mul_le_mul_of_nonneg_left (a.trans ((log_le_log (one_pos.trans (not_le.1 n)) (le w ![1, b l] 1)).trans
        (Finset.single_le_sum (fun l _ => t0 w (map_one w) l) (Finset.mem_univ l)))) tendsto_inv_pow_at_top_zero
      linarith
  have inf : ∀ w : InfinitePlace E, ∃ β, e * (w.mult * log (⨆ i, w (γ i))) ≤ w.mult * log N + e * (w.mult * log (w (j β))) +
      w.mult * log (⨆ i, w (s i)) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => InfinitePlace.pos_iff.2
    have pa := iSup_weight_pos w p ha
    have pb := iSup_weight_pos w p hs
    obtain ⟨i, m⟩ : ∃ i, w (γ i) = ⨆ i, w (γ i) := exists_eq_ciSup_of_finite
    obtain ⟨β, k, h⟩ := hi w i
    rw [← m] at pa ⊢
    have eventually_eq_of_equal_invariants := p _ (h0 β).1
    have g := log_le_log (pow_pos pa e) (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le w s k) (pow_pos eventually_eq_of_equal_invariants e).le)
      N.cast_nonneg))
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) pb.ne', log_pow, log_pow] at g
    exact ⟨β, by linarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg w.mult)]⟩
  choose β hβ using key
  choose α hα using inf
  obtain ⟨fa, complex_linear_part_basis⟩ := log_height_place_expansion ha
  obtain ⟨fb, antilinear_part_eq⟩ := log_height_place_expansion hs
  have trace_mul_nilpotent_eq_zero := fun l => log_height_place_expansion (x := ![1, b l]) fun z => one_ne_zero (congrFun z 0)
  have fj := Filter.eventually_cofinite.1 (eventually_finite_place_eq_one_3 j v h0)
  obtain ⟨S, hS⟩ := (((fa.union fb).union (fj.union (finite_valuation_ne_one_1 is_compatible_lie_extension))).union (Set.finite_iUnion fun l => (trace_mul_nilpotent_eq_zero l).1)).exists_finset
  have lie_adjoint_matrix := log_product_formula_1 is_compatible_lie_extension
  have period_pairing_sequence := hc α β
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inl h)))] at complex_linear_part_basis
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inr h)))] at antilinear_part_eq
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inr fun e => h (by
    simp only [e, log_one]))))] at lie_adjoint_matrix
  rw [pointwise_sum_mem, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inl fun e => h (by
    simp [e]))))] at period_pairing_sequence
  replace period_pairing_sequence : ∑ w : InfinitePlace E, w.mult * log (w (j (α w))) +
    ∑ w ∈ S, (log (w (j (β w))) - if ∃ i, w (v (β w) i) ≠ 1 then log (E291425.isi_100 w) else 0) ≤ finrank ℚ E * C := by convert period_pairing_sequence
  have aeval_tower_eq_eval_map : ∑ w ∈ S, ∑ l, log (⨆ i, w (![1, b l] i)) ≤ ∑ l, logHeight ![1, b l] := Finset.sum_comm.trans_le (Finset.sum_le_sum fun l _ => by
    rw [(trace_mul_nilpotent_eq_zero l).2, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inr (Set.mem_iUnion.2 ⟨l, h⟩))]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (t0 w (map_one w) l)))
  have s1 := Finset.sum_le_sum (s := S) fun w _ => hβ w
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun w _ => hα w
  have mul_vec_eq_zero_of_det_ne_zero : ∑ w : InfinitePlace E, (w.mult : ℝ) = finrank ℚ E := by rw [← InfinitePlace.sum_mult_eq]; push_cast; rfl
  have infinite_place_nat_cast_5 : ∀ w : InfinitePlace E, w N = N := fun w => by rw [← w.norm_embedding_eq]; simp
  simp only [infinite_place_nat_cast_5] at lie_adjoint_matrix
  rw [← Finset.sum_mul, mul_vec_eq_zero_of_det_ne_zero, add_eq_zero_iff_neg_eq] at lie_adjoint_matrix
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← lie_adjoint_matrix] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, mul_vec_eq_zero_of_det_ne_zero] at s2
  simp only [AlgebraicCoordinates_1.lie_hom_of_commutator]
  rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ d0, add_mul, mul_assoc, add_mul, add_mul, div_mul_cancel₀ _ d0.ne',
    div_mul_cancel₀ _ d0.ne', complex_linear_part_basis, antilinear_part_eq]
  linarith [mul_le_mul_of_nonneg_left period_pairing_sequence tendsto_inv_pow_at_top_zero, mul_le_mul_of_nonneg_left aeval_tower_eq_eval_map tendsto_inv_pow_at_top_zero,
    mul_le_mul_of_nonneg_left (le_max_left C 0) (mul_nonneg tendsto_inv_pow_at_top_zero d0.le),
    mul_le_mul_of_nonneg_left (log_le_self N.cast_nonneg) (mul_nonneg (add_nonneg tendsto_inv_pow_at_top_zero zero_le_two) d0.le),
    mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 e0 : (1 : ℝ) ≤ e) (mul_nonneg d0.le N.cast_nonneg)]
end ValuedPolynomialAlgebra.ValuedLinearMap

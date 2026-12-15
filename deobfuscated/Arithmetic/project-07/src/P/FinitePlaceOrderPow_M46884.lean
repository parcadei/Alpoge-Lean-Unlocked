module
public import P.ExceptionalPrimeWeightBoundOfPowerRati_M52396
public import P.FinitePlacePosLogEqOrderFormula_M77049
public import P.HeightOnePrimeSpec_M53020
public import P.IntermediateFieldPolynomialConditionHo_M50059
public import P.FinitePlaceOrderEstimate_M00611

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound

open NumberField Height IsDedekindDomain Real Module w_arith.IntegralWeierstrassModels_2

private def index_pairs_2 (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

private lemma card_pairs_eq_choose_two (n : ℕ) : (index_pairs_2 n).card = n.choose 2 := by
  classical
  set P := index_pairs_2 n
  have hswap : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card = P.card := by
    refine Finset.card_bij (fun p _ => p.swap) (by simp [P, index_pairs_2]) (by simp) ?_
    intro p hp
    exact ⟨p.swap, by simpa [P, index_pairs_2] using hp, by simp⟩
  have hunion : P ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp only [P, index_pairs_2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_eq]
    omega
  have hdisj : Disjoint P (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, index_pairs_2, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega
  have h2 : P.card * 2 = n * (n - 1) := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, hswap, Finset.card_univ, Fintype.card_fin] at this
    rw [Nat.mul_sub, mul_one]
    omega
  rw [Nat.choose_two_right, ← h2, Nat.mul_div_cancel _ two_pos]

section siegel_scale_bounds

variable {L : Type} [Field L] {n : ℕ}

private lemma weighted_evaluation_bound (v : AbsoluteValue L ℝ) {c : ℝ} (hc : 0 ≤ c)
    (wed_100 : ∀ s t : L, v (s - t) ≤ c * max (v s) (v t)) (β : Fin n → L) {M : ℝ} (first_period_eq : 0 ≤ M)
    (hM : ∀ a, v (β a) ≤ M) :
    v ((∏ a, β a) * ∏ p ∈ index_pairs_2 n, (β p.1 - β p.2)) ≤
      c ^ (index_pairs_2 n).card * M ^ (n + (index_pairs_2 n).card) := by
  rw [map_mul, map_prod, map_prod]
  calc (∏ a, v (β a)) * ∏ p ∈ index_pairs_2 n, v (β p.1 - β p.2)
      ≤ (∏ _a : Fin n, M) * ∏ _p ∈ index_pairs_2 n, c * M := by
        gcongr with a _ p _
        · exact hM a
        · exact (wed_100 _ _).trans (by gcongr; exact max_le (hM _) (hM _))
    _ = c ^ (index_pairs_2 n).card * M ^ (n + (index_pairs_2 n).card) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_add]
        ring

private lemma sup_scaled_pow_eq_at_max (v : AbsoluteValue L ℝ) (β : Fin n → L) (Q : L) (E : ℕ) (a₀ : Fin n)
    (h₀ : ∀ a, v (β a) ≤ v (β a₀)) :
    ⨆ a, v ((Q⁻¹ • β ^ E) a) = v (Q⁻¹ * β a₀ ^ E) := by
  have : Nonempty (Fin n) := ⟨a₀⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_pow]
    gcongr
    exact h₀ a
  · exact le_ciSup_of_le (Finite.bddAbove_range _) a₀ (by simp)

end siegel_scale_bounds

section MarkedSubalgebraFamily

variable {L : Type} [Field L] [NumberField L]

private lemma log_height_eq_sum_of_units_outside {n : ℕ} (y : Fin n → L) (a₀ : Fin n) (hy : ∀ a, y a ≠ 0) :
    logHeight y = ∑ w : InfinitePlace L, (w.mult : ℝ) * log (⨆ a, w (y a)) +
      ∑ᶠ v : FinitePlace L, log (⨆ a, v (y a)) := by
  have hy0 : y ≠ 0 := fun h => hy a₀ (by simp [h])
  have hinf : ∀ w : InfinitePlace L, 0 < ⨆ a, w (y a) := fun w =>
    lt_of_lt_of_le (InfinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => w (y a)) (Finite.bddAbove_range _) a₀)
  have hfin : ∀ v : FinitePlace L, 0 < ⨆ a, v (y a) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => v (y a)) (Finite.bddAbove_range _) a₀)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => (pow_pos (hinf w) _).ne')
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) hfin).ne',
    Real.log_prod fun w _ => (pow_pos (hinf w) _).ne', log_finprod hfin]
  simp only [Real.log_pow]

private lemma log_finite_place_1 (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) :
    log (FinitePlace.mk v z) = -(finite_place_order v z : ℝ) * log_residue_norm v := by
  have hinv : FinitePlace.mk v z⁻¹ = (FinitePlace.mk v z)⁻¹ := by
    rw [FinitePlace.coe_apply, map_inv₀]; rfl
  rw [← Real.posLog_sub_posLog_inv, ← hinv, finite_place_pos_log_eq_order_formula L v z hz,
    finite_place_pos_log_eq_order_formula L v z⁻¹ (inv_ne_zero hz), height_one_prime_spec L v z]
  push_cast
  rw [neg_neg]
  rcases le_total 0 (finite_place_order v z : ℝ) with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

private lemma log_residue_norm_pos (v : HeightOneSpectrum (𝓞 L)) : 0 < log_residue_norm v :=
  Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)

private lemma finite_place_order_pow_3 (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) (e : ℕ) :
    finite_place_order v (z ^ e) = e * finite_place_order v z := by
  induction e with
  | zero => simp [finite_place_order]
  | succ e ih => rw [pow_succ, intermediate_field_polynomial_condition_holds_6 L v _ _ (pow_ne_zero _ hz) hz, ih]; push_cast; ring

end MarkedSubalgebraFamily

section Local

variable {L : Type} [Field L] [NumberField L] {n : ℕ}

private lemma exists_finite_place_extremum [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (h_loc_23490 : Q = (∏ a, β a) * ∏ p ∈ index_pairs_2 n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (index_pairs_2 n).card) (v : HeightOneSpectrum (𝓞 L)) :
    ∃ a₀, (∀ a, finite_place_order v (β a₀) ≤ finite_place_order v (β a)) ∧
      log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) =
        ((finite_place_order v Q - E * finite_place_order v (β a₀) : ℤ) : ℝ) * log_residue_norm v ∧
      0 ≤ log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) := by
  set V := (FinitePlace.mk v).val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) :=
    sup_scaled_pow_eq_at_max V β Q E a₀ ha₀
  have hy : Q⁻¹ * β a₀ ^ E ≠ 0 := mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀))
  refine ⟨a₀, fun a => ?_, ?_, ?_⟩
  · have h := Real.log_le_log (FinitePlace.pos_iff.2 (hβ a)) (ha₀ a)
    change log (FinitePlace.mk v (β a)) ≤ log (FinitePlace.mk v (β a₀)) at h
    rw [log_finite_place_1 v (hβ a), log_finite_place_1 v (hβ a₀)] at h
    have h' : (finite_place_order v (β a₀) : ℝ) ≤ finite_place_order v (β a) := by nlinarith [log_residue_norm_pos v]
    exact_mod_cast h'
  · rw [hsup]
    change log (FinitePlace.mk v (Q⁻¹ * β a₀ ^ E)) = _
    rw [log_finite_place_1 v hy, intermediate_field_polynomial_condition_holds_6 L v _ _ (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀)), height_one_prime_spec L v Q,
      finite_place_order_pow_3 v (hβ a₀)]
    push_cast
    ring
  · rw [hsup]
    have wed_100 : ∀ s t : L, V (s - t) ≤ 1 * max (V s) (V t) := fun s t => by
      rw [one_mul, sub_eq_add_neg]
      have h := FinitePlace.add_le (FinitePlace.mk v) s (-t)
      simpa only [FinitePlace.coe_apply, map_neg_eq_map] using h
    have h_mem_608 := weighted_evaluation_bound V zero_le_one wed_100 β (V.nonneg _) ha₀
    rw [← h_loc_23490, one_pow, one_mul, ← hE] at h_mem_608
    have h_lt_421 : 0 < V Q := V.pos hQ
    apply Real.log_nonneg
    rw [map_mul, map_inv₀, map_pow, inv_mul_eq_div, le_div_iff₀ h_lt_421, one_mul]
    exact h_mem_608

omit [NumberField L] in
private lemma infinite_place_log_lower_bound [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (h_loc_23490 : Q = (∏ a, β a) * ∏ p ∈ index_pairs_2 n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (index_pairs_2 n).card) (w : InfinitePlace L) :
    -((index_pairs_2 n).card * log 2) ≤ log (⨆ a, w ((Q⁻¹ • β ^ E) a)) := by
  set V := w.val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, w ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) := sup_scaled_pow_eq_at_max V β Q E a₀ ha₀
  have wed_100 : ∀ s t : L, V (s - t) ≤ 2 * max (V s) (V t) := fun s t => by
    rw [sub_eq_add_neg]
    have h := V.add_le s (-t)
    rw [V.map_neg] at h
    linarith [le_max_left (V s) (V t), le_max_right (V s) (V t)]
  have h_mem_608 := weighted_evaluation_bound V zero_le_two wed_100 β (V.nonneg _) ha₀
  rw [← h_loc_23490, ← hE] at h_mem_608
  have h_lt_421 : 0 < V Q := V.pos hQ
  have hM : 0 < V (β a₀) := V.pos (hβ a₀)
  have exh_100 := Real.log_le_log h_lt_421 h_mem_608
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at exh_100
  rw [hsup, map_mul, map_inv₀, map_pow, Real.log_mul (by positivity) (by positivity), Real.log_inv,
    Real.log_pow]
  linarith

end Local

private lemma reciprocal_difference_formula {L : Type} [Field L] {k : ℕ} (ρ : Fin (k + 1) → L) (x : L) :
    tuple_eval_1 ρ x = (∏ a, (x - integral_family_over_fraction_field ρ a)⁻¹) *
      ∏ p ∈ index_pairs_2 (k + 2), ((x - integral_family_over_fraction_field ρ p.1)⁻¹ - (x - integral_family_over_fraction_field ρ p.2)⁻¹) := rfl

private lemma curve_cover_derivation_estimate (k : ℕ) : k + 2 + (index_pairs_2 (k + 2)).card = (k + 3).choose 2 := by
  rw [card_pairs_eq_choose_two, Nat.choose_succ_succ (k + 2) 1, Nat.choose_one_right]

theorem height_one_place_property : number_field_prime_condition_62 := by
  intro L _ _ k ρ x T w hρ hx hw
  set β : Fin (k + 2) → L := fun a => (x - integral_family_over_fraction_field ρ a)⁻¹
  set Q := tuple_eval_1 ρ x
  set P := (index_pairs_2 (k + 2)).card with h_loc_20177
  set E := k + 2 + P
  have hβ : ∀ a, β a ≠ 0 := fun a =>
    inv_ne_zero fun h => hx (Finset.prod_eq_zero (Finset.mem_univ a) h)
  have h_loc_23490 : Q = (∏ a, β a) * ∏ p ∈ index_pairs_2 (k + 2), (β p.1 - β p.2) := reciprocal_difference_formula ρ x
  have hQ : Q ≠ 0 := by
    rw [h_loc_23490]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hβ a)
      (Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h => ?_)
    exact (Finset.mem_filter.1 hp).2.ne (hρ.2 (sub_right_injective (inv_injective h)))
  set y : Fin (k + 2) → L := Q⁻¹ • β ^ E with h_arg_2900
  have hy : ∀ a, y a ≠ 0 := fun a => by
    simp only [y, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a))
  set D : HeightOneSpectrum (𝓞 L) → ℝ := fun v => log (⨆ a, FinitePlace.mk v (y a))
  have hH : logHeight y = E * tuple_local_size ρ x := by
    rw [h_arg_2900, logHeight_smul_eq_logHeight _ (inv_ne_zero hQ), logHeight_pow]
    rfl
  have hsum : logHeight y = ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) + ∑ᶠ v, D v := by
    rw [log_height_eq_sum_of_units_outside y 0 hy]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : FinitePlace L => log (⨆ a, v (y a)))).symm
  have h_loc_1904 : -(P * log 2) * finrank ℚ L ≤
      ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (infinite_place_log_lower_bound β hβ hQ h_loc_23490 rfl v) (Nat.cast_nonneg _)
  have hloc := fun v => exists_finite_place_extremum β hβ hQ h_loc_23490 (E := E) rfl v
  have hD0 : ∀ v, 0 ≤ D v := fun v => (hloc v).choose_spec.2.2
  have h_le_1648 : ∀ v ∈ T, (w v : ℝ) * log_residue_norm v ≤ D v := by
    intro v wed_100
    obtain ⟨a₀, stable_subspace_of_commuting_span, com_102, -⟩ := hloc v
    have hwv := hw v wed_100 (finite_place_order v (β a₀)) stable_subspace_of_commuting_span
    rw [← curve_cover_derivation_estimate k] at hwv
    change log (⨆ a, FinitePlace.mk v (y a)) ≥ _
    rw [com_102]
    refine mul_le_mul_of_nonneg_right ?_ (log_residue_norm_pos v).le
    exact_mod_cast hwv
  have h_loc_23468 : (Function.support D).Finite := by
    refine ((finite_place_order_estimate L Q hQ).union
      (Set.finite_iUnion fun a => finite_place_order_estimate L (β a) (hβ a))).subset fun v wed_100 => ?_
    obtain ⟨a₀, -, com_102, -⟩ := hloc v
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at hnot
    apply wed_100
    change log (⨆ a, FinitePlace.mk v (y a)) = 0
    rw [com_102, hnot.1, hnot.2 a₀]
    simp
  have hT : ∑ᶠ v ∈ T, (w v : ℝ) * log_residue_norm v ≤ ∑ᶠ v, D v := by
    rw [finsum_mem_def]
    refine finsum_le_finsum (h_loc_23468.subset fun v wed_100 => ?_) h_loc_23468 fun v => ?_
    · by_cases h_loc_17048 : v ∈ T
      · rw [Function.mem_support, Set.indicator_of_mem h_loc_17048] at wed_100
        have h0 : 0 ≤ (w v : ℝ) * log_residue_norm v := mul_nonneg (Nat.cast_nonneg _) (log_residue_norm_pos v).le
        exact ((lt_of_le_of_ne h0 (Ne.symm wed_100)).trans_le (h_le_1648 v h_loc_17048)).ne'
      · exact absurd (Set.indicator_of_notMem h_loc_17048 _) wed_100
    · by_cases h_loc_17048 : v ∈ T
      · rw [Set.indicator_of_mem h_loc_17048]
        exact h_le_1648 v h_loc_17048
      · rw [Set.indicator_of_notMem h_loc_17048]
        exact hD0 v
  have exists_weighted_homogeneous_monic_relation : ((k + 3).choose 2 : ℝ) = E := by rw [← curve_cover_derivation_estimate k]
  have hP : ((k + 2).choose 2 : ℝ) = P := by rw [h_loc_20177, card_pairs_eq_choose_two]
  rw [exists_weighted_homogeneous_monic_relation, hP]
  linarith

end w_arith.quadratic_field_conjugate_height_bound

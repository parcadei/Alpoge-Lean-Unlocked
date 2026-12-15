module

public import P.ExistsApproxOfDecompositionInvariant_M80240
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.ObservableRelationPrimePowerZeroOne_M72875

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ResiduePermutation

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} [NeZero (p ^ n)] {ν Θ D : Type} [Fintype ν] [DecidableEq ν]
  [Fintype Θ] [Fintype D] [DecidableEq D] {q₁ : ℕ} [NeZero q₁]

theorem trace_log_card_bound {W : prime_measure_space_2 p} {S : ℝ} (hS : 100 ≤ S) (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (X : Fin (r + 1) × ν → characteristic_locus → D → ZMod q₁) {T : characteristic_locus → Θ} (hU : siegel_uniformization_1 (exi_114 (fun o x => X x o) T))
    (exh_100 : Real.log (Fintype.card ((Fin (r + 1) × ν → D → ZMod q₁) × Θ)) ≤ S ^ 2)
    (F₀ : Fin (r + 1) × ν → characteristic_locus → D → ZMod (p ^ n)) (Q : Fin (r + 1) × ν → characteristic_locus → D → Fin (q₁ / p ^ n))
    (h_loc_3372 : siegel_uniformization_1 (exi_114 (exi_114 (fun o x => F₀ x o) fun o x => Q x o) T))
    (hpr : thi_100 (fun o => ∃ x j, X x o j ≠ exists_approx_of_decomposition_invariant (p ^ n) q₁ (F₀ x o j) (Q x o j)) ≤ S ^ (-78 : ℝ))
    (l : Fin (r + 1)) :
    dist (witt_lift_matrix_condition W (exi_114 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
      (witt_lift_matrix_condition W (exi_114 T (exi_114 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
        fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))) ≤ S ^ (-14 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hp0 : 0 < p ^ n := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_mem_1416 : ∀ f f' : ZMod (p ^ n), ∀ q q' : Fin (q₁ / p ^ n),
      exists_approx_of_decomposition_invariant (p ^ n) q₁ f q = exists_approx_of_decomposition_invariant (p ^ n) q₁ f' q' → f = f' ∧ q = q' := by
    intro f f' q q' h
    have hlt : ∀ (g : ZMod (p ^ n)) (s : Fin (q₁ / p ^ n)), g.val + p ^ n * (s : ℕ) < q₁ := by
      intro g s
      have h1 : g.val < p ^ n := ZMod.val_lt _
      have h2 : (s : ℕ) + 1 ≤ q₁ / p ^ n := s.isLt
      have h3 : p ^ n * (q₁ / p ^ n) ≤ q₁ := Nat.mul_div_le q₁ (p ^ n)
      nlinarith
    have wed_100 := congrArg ZMod.val h
    simp only [exists_approx_of_decomposition_invariant, ZMod.val_natCast_of_lt (hlt _ _)] at wed_100
    have hm := congrArg (· % p ^ n) wed_100
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    have hf : f = f' := ZMod.val_injective _ hm
    refine ⟨hf, Fin.ext ?_⟩
    rw [hm] at wed_100
    have := Nat.add_left_cancel wed_100
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  set lie_functional_bound : characteristic_locus → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁) :=
    exi_114 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o with h_loc_18142
  set IntegralMatrixRealization : characteristic_locus → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁) :=
    fun o => (T o, fun x j => exists_approx_of_decomposition_invariant (p ^ n) q₁ (F₀ x o j) (Q x o j)) with h_diff_52
  have exists_det_difference_representation : Setoid.ker (exi_114 T (exi_114 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o)) = Setoid.ker IntegralMatrixRealization := by
    ext a c
    change (T a, ((fun x : {x : Fin (r + 1) × ν // x.1 < l} => F₀ x a), fun x : {x : Fin (r + 1) × ν // x.1 < l} => Q x a)) =
      (T c, ((fun x : {x : Fin (r + 1) × ν // x.1 < l} => F₀ x c), fun x : {x : Fin (r + 1) × ν // x.1 < l} => Q x c)) ↔
        IntegralMatrixRealization a = IntegralMatrixRealization c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, spe_100⟩ := e
      simp only [h_diff_52, e1, Prod.mk.injEq, true_and]
      funext x j
      rw [congrFun (congrFun e2 x) j, congrFun (congrFun spe_100 x) j]
    · intro e
      simp only [h_diff_52, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have hh : ∀ (x : {x : Fin (r + 1) × ν // x.1 < l}) (j : D), F₀ x a j = F₀ x c j ∧ Q x a j = Q x c j := fun x j =>
        h_mem_1416 _ _ _ _ (congrFun (congrFun e2 x) j)
      simp only [Prod.mk.injEq, e1, true_and]
      exact ⟨funext fun x => funext fun j => (hh x j).1, funext fun x => funext fun j => (hh x j).2⟩
  have h_loc_17884 : witt_lift_matrix_condition W (exi_114 T (exi_114 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o)) = witt_lift_matrix_condition W IntegralMatrixRealization := by
    unfold witt_lift_matrix_condition
    rw [exists_det_difference_representation]
  rw [h_loc_17884]
  have h_le_352 : Loc lie_functional_bound := hU.1.comp fun z => (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1)
  have h_loc_13903 : Loc IntegralMatrixRealization := h_loc_3372.1.comp fun z =>
    (z.2, fun (x : {x : Fin (r + 1) × ν // x.1 < l}) j => exists_approx_of_decomposition_invariant (p ^ n) q₁ (z.1.1 x.1 j) (z.1.2 x.1 j))
  have hr : ∀ Y : characteristic_locus → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁),
      (Set.range Y).ncard ≤ Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have h_le_4907 : (0 : ℝ) ≤ S ^ (-78 : ℝ) := by positivity
  have hτ1 : S ^ (-78 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  have hτ : thi_100 (fun o => lie_functional_bound o ≠ IntegralMatrixRealization o) ≤ S ^ (-78 : ℝ) := by
    refine le_trans (ModularMeasure_3.event_functional_mono fun o ho => ?_) hpr
    by_contra hc
    push_neg at hc
    apply ho
    simp only [h_loc_18142, h_diff_52, exi_114]
    congr 1
    funext x j
    exact hc x j
  refine le_trans (com_125.normalized_action_comparison _ h_le_352 h_loc_13903 (hr _) (hr _) h_le_4907 hτ1 hτ) ?_
  have h_le_5243 : Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ) ≤ S ^ 2 := by
    have hcle : Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) ≤
        Fintype.card ((Fin (r + 1) × ν → D → ZMod q₁) × Θ) := by
      rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ (by
        simp only [Fintype.card_fun]
        exact Nat.pow_le_pow_right (pow_pos (Fintype.card_pos (α := ZMod q₁)) _) (Fintype.card_subtype_le fun x : Fin (r + 1) × ν => x.1 < l))
    rcases Nat.eq_zero_or_pos (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁))) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      positivity
    · exact (Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hcle)).trans exh_100
  have hle_124 : 0 ≤ Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ) :=
    Real.log_natCast_nonneg _
  set a : ℝ := S ^ (-14 : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have h_le_3017 : a ≤ 1 / 16 := by
    have h1 : a ≤ S ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have : S⁻¹ ≤ 1 / 16 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h_loc_10333 : S ^ (-42 : ℝ) = a ^ 3 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]
    norm_num
  have h_loc_20735 : (S ^ (-78 : ℝ)) ^ ((3 : ℝ) / 4) ≤ a ^ 3 := by
    rw [← h_loc_10333, ← Real.rpow_mul hS0.le]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have h_cont_91 : S ^ (-78 : ℝ) * Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ)
      ≤ a ^ 3 := by
    have h_loc_16263 : S ^ (-78 : ℝ) * S ^ 2 = S ^ (-76 : ℝ) := by
      rw [← Real.rpow_natCast S 2, ← Real.rpow_add hS0]
      norm_num
    calc _ ≤ S ^ (-78 : ℝ) * S ^ 2 := mul_le_mul_of_nonneg_left h_le_5243 h_le_4907
      _ = S ^ (-76 : ℝ) := h_loc_16263
      _ ≤ S ^ (-42 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = a ^ 3 := h_loc_10333
  unfold com_125.int_to_lex_product
  have hsq : √(3 * (S ^ (-78 : ℝ)) ^ ((3 : ℝ) / 4) + S ^ (-78 : ℝ) *
      Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ)) ≤ a / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  push_cast at hsq ⊢
  linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ResiduePermutation

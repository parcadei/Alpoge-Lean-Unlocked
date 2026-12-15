import P.RadicalMapMaximalIdealOfReducedFibers_M83655
import P.MajorantIterateMono_M58209

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open w_arith.RelativeForm_1.polynomial_height_condition_37 finite_place_coordinate_bound
open AbcStatement_1 (ht)
open Fintype (card)

namespace has_projective_point_1
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg_of_number_field (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem height_zero : ht (0 : F) = 0 := by simp [ht]

theorem height_singleton_le : ht (1 : F) = 0 := by simp [ht]

theorem height_axioms_inv (x : F) : ht x⁻¹ = ht x := by rw [ht, ht, Height.logHeight₁_inv]

theorem height_neg (x : F) : ht (-x) = ht x := by rw [ht, ht, Height.logHeight₁_neg]

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem height_mul_le_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem height_div_le_2 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← height_axioms_inv y]
  exact height_mul_le_2 x y⁻¹

theorem ht_add_le (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem hei_108 {ι : Type} (t : Finset ι) (f : ι → F) :
    ht (∑ i ∈ t, f i) ≤ ∑ i ∈ t, ht (f i) + t.card * Real.log 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [height_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := ht_add_le (f a) (∑ i ∈ t, f i)
    push_cast
    linarith

theorem height_zpow_le (x : F) (m : ℤ) : ht (x ^ m) ≤ m.natAbs * ht x := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simp [ht_pow]
  · simp [height_axioms_inv, ht_pow]

theorem ht_nat_cast_le_log (n : ℕ) : ht (n : F) ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  induction n with
  | zero => simp [height_zero]
  | succ n ih =>
    push_cast
    have := ht_add_le (n : F) 1
    rw [height_singleton_le] at this
    linarith

theorem height_int_cast_le_log (n : ℤ) : ht (n : F) ≤ n.natAbs := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using ht_nat_cast_le_log (F := F) m
  · simpa [height_neg] using ht_nat_cast_le_log (F := F) m

theorem height_nat_cast_le_log (n : ℕ) : ht (n : F) ≤ Real.log n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    simpa using finite_prime_value_le_one w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  have wed_100 (v : InfinitePlace F) : v (n : F) = n := by simp
  simp only [hfin, finsum_zero, add_zero, wed_100, Real.log_of_nat_eq_posLog]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ hd.ne']

theorem pos_log_max_one {a : ℝ} (ha : 0 ≤ a) : Real.posLog (max 1 a) = Real.posLog a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, Real.posLog_one, eq_comm, Real.posLog_eq_zero_iff, abs_of_nonneg ha]
    exact h
  · rw [max_eq_right h]

theorem height_le_of_place_bounds {x u : F} {B : ℝ} (hu : u ≠ 0) (hB : 0 ≤ B)
    (hinf : ∀ w : InfinitePlace F, w x ≤ Real.exp B)
    (hfin : ∀ w : FinitePlace F, w x ≤ max 1 (w u⁻¹)) : ht x ≤ B + ht u := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) ≤ finrank ℚ F * B := by
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * B :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            ((Real.posLog_le_posLog (by linarith [apply_nonneg v x]) (hinf v)).trans
              (by rw [Real.posLog_eq_log
                    (by rw [abs_of_pos (Real.exp_pos B)]; exact Real.one_le_exp hB),
                Real.log_exp])) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, hsum]
  have hle : ∀ w : FinitePlace F, Real.posLog (w x) ≤ Real.posLog (w u⁻¹) := fun w =>
    (Real.posLog_le_posLog (by linarith [apply_nonneg w x]) (hfin w)).trans
      (le_of_eq (pos_log_max_one (apply_nonneg w _)))
  have hg : (fun w : FinitePlace F => Real.posLog (w u⁻¹)).HasFiniteSupport := by
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero hu)).subset fun w hw => ?_
    intro h1
    apply hw
    simp only [h1, Real.posLog_one]
  have hf : (fun w : FinitePlace F => Real.posLog (w x)).HasFiniteSupport := by
    refine hg.subset fun w hw => ?_
    intro h0
    apply hw
    exact le_antisymm (h0 ▸ hle w) Real.posLog_nonneg
  have hF := finsum_le_finsum hf hg hle
  have hU : ∑ᶠ w : FinitePlace F, Real.posLog (w u⁻¹) ≤ Height.logHeight₁ u⁻¹ := by
    rw [NumberField.logHeight₁_eq]
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v u⁻¹) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    linarith
  rw [← height_axioms_inv u, ht, ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne',
    NumberField.logHeight₁_eq]
  linarith

theorem iterated_power_growth_bound (hF : siegel_generator_iteration_bounds) (g : ℕ) :
    1000 ≤ (power_growth_bound 0)^[10] g ∧ g ≤ (power_growth_bound 0)^[10] g ∧ hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) ≤ (power_growth_bound 0)^[10] g ∧
      ((power_growth_bound 0)^[10] g) ^ 16 ≤ hom_congruence_of_trace_nondegenerate 0 2 g := by
  obtain ⟨h_le_3110, -, h_loc_11455⟩ := hF 0
  obtain ⟨hmono, ten_101, hmul, -⟩ := h_loc_11455 (power_growth_bound 0) h_le_3110
  have hQ : ∀ i j, i ≤ j → (power_growth_bound 0)^[i] g ≤ (power_growth_bound 0)^[j] g := fun i j h =>
    hmono i j g g h le_rfl
  have hsq : ∀ i x, x ≤ (power_growth_bound 0)^[i] g → x ^ 2 ≤ (power_growth_bound 0)^[i + 1] g := fun i x hx => by
    have h := (hmul i g x x hx hx).1
    have : x ^ 2 ≤ 1000 * (x + x + x * x + 1) := by nlinarith
    exact this.trans h
  have h_loc_21473 : 1000 ≤ (power_growth_bound 0)^[1] g := by
    have h := (hmul 0 g 0 0 (Nat.zero_le _) (Nat.zero_le _)).1
    have e : 1000 * (0 + 0 + 0 * 0 + 1) = 1000 := by norm_num
    rw [e] at h
    exact h
  have h_loc_14487 : (g + 1) ^ 3 ≤ (power_growth_bound 0)^[1] g := by
    refine ten_101 0 g (g + 1) 3 ?_ (by norm_num)
    rw [Function.iterate_zero, id]
    omega
  have hH : hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) ≤ (power_growth_bound 0)^[10] g := by
    calc hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) = (power_growth_bound 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (power_growth_bound 0)^[9] ((power_growth_bound 0)^[1] g) := hmono _ _ _ _ le_rfl h_loc_14487
      _ = (power_growth_bound 0)^[9 + 1] g := (Function.iterate_add_apply _ 9 1 g).symm
  refine ⟨h_loc_21473.trans (hQ 1 10 (by norm_num)), hQ 0 10 (by norm_num), hH, ?_⟩
  have h_lt_382 := hsq 13 _ (hsq 12 _ (hsq 11 _ (hsq 10 _ le_rfl)))
  have e : ((power_growth_bound 0)^[10] g) ^ 16 = (((((power_growth_bound 0)^[10] g) ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  exact h_lt_382.trans (hQ 14 81 (by norm_num))

omit [NumberField F] in
theorem ceil_div_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (⌈a / b⌉₊ : ℝ) * b ≤ a + b := by
  rcases hb.eq_or_lt with h | h
  · subst h; simp [ha]
  · have := Nat.ceil_lt_add_one (div_nonneg ha hb)
    calc (⌈a / b⌉₊ : ℝ) * b ≤ (a / b + 1) * b := mul_le_mul_of_nonneg_right this.le hb
      _ = a + b := by field_simp

theorem coordinate_height_estimate (hQ : quot_of_size_height_bound (hom_congruence_of_trace_nondegenerate 0 1)) (h_arg_9445 : absolute_value_comparison_1) {n : ℕ} {ι : Type}
    [Fintype ι] (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ l k, ht (M l k) ≤ B) :
    (∀ l i, ht ((valuation_cover_of_finite_data M τ).1 l i) ≤ hom_congruence_of_trace_nondegenerate 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B) ∧
      ∀ i k, ht ((valuation_cover_of_finite_data M τ).2 i k) ≤ hom_congruence_of_trace_nondegenerate 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := by
  have hG : (0 : ℝ) ≤ hom_congruence_of_trace_nondegenerate 0 1 ((n + 1) ^ 2) := Nat.cast_nonneg _
  have hsum : ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ card ι * n * B := by
    calc ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ ∑ _q : ι × Fin n, B :=
          Finset.sum_le_sum fun q _ => hM q.1 q.2
      _ = card ι * n * B := by simp [Fintype.card_prod]
  have hquot : ∀ x : F, Quo_100 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) x →
      ht x ≤ hom_congruence_of_trace_nondegenerate 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := fun x hx =>
    ((hQ _ F (ι × Fin n) _ x hx).trans (mul_le_mul_of_nonneg_left (by linarith) hG)).trans
      (le_add_of_nonneg_right hB)
  have h_loc_13642 : (0 : ℝ) ≤ 1 + card ι * n * B := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card ι)) (Nat.cast_nonneg n)) hB
    linarith
  have hei_109 : ∀ x : F, ht x ≤ B → ht x ≤ hom_congruence_of_trace_nondegenerate 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B :=
    fun x hx => hx.trans (le_add_of_nonneg_left (mul_nonneg hG h_loc_13642))
  unfold valuation_cover_of_finite_data
  split_ifs with h
  · obtain ⟨Y, B', h_loc_22259⟩ := h_arg_9445 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
      matrix_factorization_condition M τ p.1 p.2) ⟨(Y, B'), h_loc_22259⟩
    exact ⟨fun l i => hquot _ (hF.2.2.2.1 l i), fun i k => hquot _ (hF.2.2.2.2.1 i k)⟩
  · refine ⟨fun l i => hei_109 _ (hM l i), fun i k => hei_109 _ ?_⟩
    change ht ((1 : Matrix (Fin n) (Fin n) F) i k) ≤ B
    rw [Matrix.one_apply]
    split_ifs <;> simp [height_singleton_le, height_zero, hB]

theorem height_valuative_matrix_le {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ValuativeRankOneBounds ι} {u : F} {W : ℕ}
    (hu : u ≠ 0) (h_loc_1720 : κ.valuation_weight_bound W) (a b : ι) : ht (valuative_matrix κ u a b) ≤ ht u + 2 * W := by
  have hu0 := ht_nonneg_of_number_field u
  have he : ∀ l, ht (κ.e l : F) ≤ W := fun l =>
    (height_int_cast_le_log _).trans (by exact_mod_cast h_loc_1720.1 l)
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have bounded_field_representation_one : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ ht u + 2 * W := by
    rintro x (rfl | rfl) <;> simp [height_zero, height_singleton_le] <;> positivity
  by_cases hk : κ.kind = 1
  · have hM := weighted_coordinate_left_inverse (Int.cast_ne_zero.2 (h_loc_1720.2.2 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [valuative_matrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, weighted_coordinate_matrix,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · linarith [height_div_le_2 u (κ.e κ.i₀ : F), he κ.i₀]
    · linarith [height_div_le_2 (-(κ.e a : F)) (κ.e κ.i₀ : F), height_neg (κ.e a : F), he a, he κ.i₀]
    · rw [Matrix.one_apply]
      exact bounded_field_representation_one _ (by split_ifs <;> simp)
  · simp only [valuative_matrix, hk, ↓reduceIte, Matrix.one_apply]
    exact bounded_field_representation_one _ (by split_ifs <;> simp)

variable {s r : ℕ} {φ : Type}

theorem absolute_value_constant_bounds (d : NumberFieldBoundParameters F s r) (blo_104 : 0 ≤ d.J) (h_le_363 : 1 ≤ 10 * (d.K : ℝ) * d.T) :
    0 ≤ d.absolute_value_constant ∧ d.absolute_value_constant ≤ d.J + Real.log 2 := by
  have hy0 : 0 ≤ d.J / (10 * d.K * d.T) := div_nonneg blo_104 (by linarith)
  have h_le_870 : d.J / (10 * d.K * d.T) ≤ d.J := div_le_self blo_104 h_le_363
  have hpos : 0 < d.eval_weighted_homogeneous_scale := Nat.ceil_pos.2 (Real.exp_pos _)
  have hle : (d.eval_weighted_homogeneous_scale : ℝ) ≤ 2 * Real.exp (d.J / (10 * d.K * d.T)) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (d.J / (10 * d.K * d.T))).le
    have h2 := Real.one_le_exp hy0
    unfold NumberFieldBoundParameters.eval_weighted_homogeneous_scale
    linarith
  refine ⟨Real.log_natCast_nonneg _, ?_⟩
  unfold NumberFieldBoundParameters.absolute_value_constant
  calc Real.log d.eval_weighted_homogeneous_scale ≤ Real.log (2 * Real.exp (d.J / (10 * d.K * d.T))) :=
        Real.log_le_log (by exact_mod_cast hpos) hle
    _ = Real.log 2 + d.J / (10 * d.K * d.T) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ d.J + Real.log 2 := by linarith

theorem height_scalar_power_le (d : NumberFieldBoundParameters F s r) (b : Bool) (j : ℕ) (k : Fin (s + r)) {Λ : ℝ}
    (hΛ : ∀ a, d.L a ≤ Λ) (h_le_3902 : 0 ≤ Λ) (hS : 0 ≤ d.absolute_value_constant) :
    ht (d.bool_scalar b ^ d.size j k) ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.absolute_value_constant := by
  have exc_100 : 0 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  cases b
  · simp only [NumberFieldBoundParameters.bool_scalar, Bool.false_eq_true, ↓reduceIte, one_pow, height_singleton_le]
    linarith
  · simp only [NumberFieldBoundParameters.bool_scalar, ↓reduceIte]
    rw [ht_pow, height_axioms_inv]
    have aev_102 : ht (d.eval_weighted_homogeneous_scale : F) ≤ d.absolute_value_constant := height_nat_cast_le_log (F := F) d.eval_weighted_homogeneous_scale
    have log_height_le_of_size_bound : (d.size j k : ℝ) * d.absolute_value_constant ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.absolute_value_constant := by
      unfold NumberFieldBoundParameters.size
      split_ifs with h
      · refine (ceil_div_mul_le_add (add_nonneg (le_max_right _ _) exc_100) hS).trans ?_
        have := max_le (hΛ ⟨k, h.2⟩) h_le_3902
        linarith
      · exact (ceil_div_mul_le_add exc_100 hS).trans (by linarith)
    calc (d.size j k : ℝ) * ht (d.eval_weighted_homogeneous_scale : F) ≤ d.size j k * d.absolute_value_constant :=
          mul_le_mul_of_nonneg_left aev_102 (Nat.cast_nonneg _)
      _ ≤ _ := log_height_le_of_size_bound

theorem height_linear_form_le_1 (d : NumberFieldBoundParameters F s r) (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hν : ∀ l a, ht (d.ν l a) ≤ B) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.valuation_comparison_of_linear_forms π j l k) ≤ B := by
  unfold NumberFieldBoundParameters.valuation_comparison_of_linear_forms
  split_ifs
  · exact hν _ _
  · rwa [height_singleton_le]
  · rwa [height_zero]

theorem valuative_height_bound_of_entries (d : NumberFieldBoundParameters F s r) (ch : OrderedIndexShapes s r φ)
    (κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)) (j : ℕ) {AnalyticParametrization h_arg_12419 coordinate_scale_bound : ℝ} (h_loc_14206 : 0 ≤ h_arg_12419)
    (hs : ∀ a b, ht (valuative_matrix κ (d.u κ.real) a b) ≤ AnalyticParametrization) (hν : ∀ l a, ht (d.ν l a) ≤ h_arg_12419)
    (wed_100 : ∀ k, ht (d.bool_scalar κ.real ^ d.size j k) ≤ coordinate_scale_bound) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.indexed_valuation_matrix ch κ j l k) ≤ (s + r) * (AnalyticParametrization + h_arg_12419 + Real.log 2) + coordinate_scale_bound := by
  unfold NumberFieldBoundParameters.indexed_valuation_matrix
  rw [Matrix.mul_diagonal]
  refine (height_mul_le_2 _ _).trans (add_le_add ?_ (wed_100 k))
  rw [Matrix.mul_apply]
  refine (hei_108 _ _).trans ?_
  have h : ∑ m, ht (valuative_matrix κ (d.u κ.real) l m * d.valuation_comparison_of_linear_forms (ch.π j) j m k) ≤
      ∑ _m : Fin s ⊕ Fin r, (AnalyticParametrization + h_arg_12419) := Finset.sum_le_sum fun m _ =>
    (height_mul_le_2 _ _).trans (add_le_add (hs l m) (height_linear_form_le_1 d _ j h_loc_14206 hν m k))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul] at h ⊢
  push_cast at h ⊢
  linarith

theorem rank_one_valuation_estimate {ι : Type} [Fintype ι] [DecidableEq ι] {m K D W : ℕ} {x : ι → F} {J : ℝ}
    {u : Bool → F} {infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι} {κ₁ : FinitePlace F → ValuativeRankOneBounds ι}
    {S : Finset (FinitePlace F)} {V : Matrix (Fin m) ι F} {ν : Matrix ι (Fin m) F}
    {L : Fin m → ℝ} (hK : local_polynomial_height_conditions K D W x J u infinite_place_bounds_1 κ₁ S)
    (hMin : finite_place_matrix_bounds x V (fun w => valuative_matrix (κ₁ w) (u false)) ν L) (hL : ∀ a, 0 ≤ L a)
    (l : ι) (a : Fin m) : ht (ν l a) ≤ L a + ht (u false) := by
  obtain ⟨hu, -, hfin, -⟩ := hK
  have hu0 := (hu false).1
  refine height_le_of_place_bounds hu0 (hL a) (fun w => (hMin.2.2.1 l a).2 w) fun w => ?_
  obtain ⟨h_loc_1720, -, -, -, -, -⟩ := hfin w
  have hΦ : ∀ i, w ((valuative_matrix (κ₁ w) (u false) * ν) i a) ≤ 1 := fun i => (hMin.2.2.1 i a).1 w
  by_cases hk : (κ₁ w).kind = 1
  · have hM := weighted_coordinate_left_inverse
      (Int.cast_ne_zero.2 (h_loc_1720.2.2 hk) : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0) hu0
    have hs : valuative_matrix (κ₁ w) (u false) = weighted_coordinate_matrix (κ₁ w).i₀ (κ₁ w).e (u false) := by
      simp only [valuative_matrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    rw [hs] at hΦ
    have hν : ν = Matrix.updateCol 1 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) *
        (weighted_coordinate_matrix (κ₁ w).i₀ (κ₁ w).e (u false) * ν) := by
      rw [← Matrix.mul_assoc, hM, Matrix.one_mul]
    have hl : ν l a = (if l = (κ₁ w).i₀ then 0 else
        (weighted_coordinate_matrix (κ₁ w).i₀ (κ₁ w).e (u false) * ν) l a) +
        ((κ₁ w).e l : F) / u false * (weighted_coordinate_matrix (κ₁ w).i₀ (κ₁ w).e (u false) * ν)
            (κ₁ w).i₀ a := by
      conv_lhs => rw [hν]
      exact update_col_one_mul_vec _ _ (fun i =>
          (weighted_coordinate_matrix (κ₁ w).i₀ (κ₁ w).e (u false) * ν) i a) l
    rw [hl]
    refine (w.add_le _ _).trans (max_le_max ?_ ?_)
    · split_ifs
      · simp
      · exact hΦ l
    · rw [map_mul, map_div₀, div_eq_mul_inv, ← map_inv₀]
      calc w ((κ₁ w).e l : F) * w (u false)⁻¹ *
            w ((weighted_coordinate_matrix (κ₁ w).i₀ (κ₁ w).e (u false) * ν) (κ₁ w).i₀ a)
          ≤ 1 * w (u false)⁻¹ * 1 := by
            gcongr
            · exact finite_prime_value_le_one w _
            · exact hΦ _
        _ = w (u false)⁻¹ := by ring
  · have hs : valuative_matrix (κ₁ w) (u false) = 1 := by simp [valuative_matrix, hk]
    rw [hs] at hΦ
    simpa using (hΦ l).trans (le_max_left _ _)

omit [NumberField F] in
theorem gram_form_fin_cons {N J : ℝ} (hN : 1000 ≤ N) (blo_104 : 0 ≤ J) (a : ℕ) :
    1000 * (N ^ a * J) ≤ N ^ (a + 1) * J := by
  have h0 : 0 ≤ N ^ a * J := mul_nonneg (pow_nonneg (by linarith) a) blo_104
  rw [pow_succ, mul_comm (N ^ a) N, mul_assoc]
  exact mul_le_mul_of_nonneg_right hN h0

end has_projective_point_1
open has_projective_point_1

theorem exists_projective_point_1 : has_projective_point_1 := by
  intro hF hQ h_arg_9445 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨hk, hs, -, hK, h_loc_10976, -, hKW, -, -, h_le_8422, -, -, blo_104, hsum, -, h_loc_1771, h_arg_835, hMin, hL, -⟩ := hP
  obtain ⟨h_loc_21473, h_loc_11898, hHN, h_loc_18399⟩ := iterated_power_growth_bound hF g
  generalize (power_growth_bound 0)^[10] g = bounded_range_condition at h_loc_21473 h_loc_11898 hHN h_loc_18399
  obtain ⟨N, h_loc_22791⟩ : ∃ N : ℝ, N = bounded_range_condition := ⟨_, rfl⟩
  have hN : (1000 : ℝ) ≤ N := by rw [h_loc_22791]; exact_mod_cast h_loc_21473
  have lie_103 : (0 : ℝ) ≤ N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hG : N ^ 16 ≤ (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) := by rw [h_loc_22791]; exact_mod_cast h_loc_18399
  have h_le_2524 : d.K ≤ g := (Nat.lt_pow_self (by omega : 1 < d.K + 1)).le.trans (hKW.trans h_le_8422)
  have hKN : (d.K : ℝ) ≤ N := by rw [h_loc_22791]; exact_mod_cast h_le_2524.trans h_loc_11898
  have h_loc_14161 : (d.W : ℝ) ≤ N := by rw [h_loc_22791]; exact_mod_cast h_le_8422.trans h_loc_11898
  have hnN : (s : ℝ) + r ≤ N := by rw [h_loc_22791]; exact_mod_cast (hK.trans h_le_2524).trans h_loc_11898
  have form_nonneg_of_mem : (0 : ℝ) ≤ s + r := add_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg r)
  have hsN : (s : ℝ) ≤ N := by
    have : (s : ℝ) ≤ s + r := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith
  have h_loc_2071 : (hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) : ℝ) ≤ N := by rw [h_loc_22791]; exact_mod_cast hHN
  have h_loc_5194 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfe : 0 ≤ logarithmic_field_height F := by
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have h2 : 0 ≤ log_discriminant F := div_nonneg (Real.log_nonneg hD') (Nat.cast_nonneg _)
    unfold logarithmic_field_height
    positivity
  have hc1 : 1 ≤ height_1 c := by
    have h : 0 ≤ ∑ i, ht (c i) := Finset.sum_nonneg fun i _ => ht_nonneg_of_number_field (c i)
    unfold height_1
    linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ hom_congruence_of_trace_nondegenerate 0 2 g := le_trans (one_le_pow₀ hN1) hG
  have h_loc_7048 : height_1 c + logarithmic_field_height F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) continuous_matrix_eq) blo_104
  have hJ1 : 1 ≤ d.J := by linarith
  have h_loc_16021 : 0 ≤ d.J := by linarith
  have hst : ∀ a b : ℕ, a + 1 = b → 1000 * (N ^ a * d.J) ≤ N ^ b * d.J := fun a b h =>
    h ▸ gram_form_fin_cons hN h_loc_16021 a
  have hmo : ∀ {a b : ℕ}, a ≤ b → N ^ a * d.J ≤ N ^ b * d.J := fun h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 h) h_loc_16021
  have hP0 : ∀ a : ℕ, 0 ≤ N ^ a * d.J := fun a => mul_nonneg (pow_nonneg lie_103 a) h_loc_16021
  have h_le_7274 : ∀ a : ℕ, d.J ≤ N ^ a * d.J := fun a => by simpa using hmo (Nat.zero_le a)
  have hxs : ∑ l, ht (d.x l) ≤ N ^ 1 * d.J :=
    hsum.trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_right hKN h_loc_16021)
  have hx : ∀ l, ht (d.x l) ≤ N ^ 1 * d.J := fun l =>
    (Finset.single_le_sum (fun i _ => ht_nonneg_of_number_field (d.x i)) (Finset.mem_univ l)).trans hxs
  have hu : ∀ a, ht (d.u a) ≤ N ^ 2 * d.J := by
    intro a
    have h := (h_arg_835.1 a).2
    have abv_100 := mul_le_mul_of_nonneg_right hKN h_loc_16021
    have e : (6 * (d.K : ℝ) + 1) * d.J = 6 * (d.K * d.J) + d.J := by ring
    linarith [hst 1 2 rfl, hP0 1, h_le_7274 1]
  have h_le_2148 : ∀ a l, ht (V a l) ≤ N ^ 3 * d.J := by
    intro a l
    have hq := hQ _ F _ _ _ (h_loc_1771 a l)
    rw [Fintype.sum_sum_type] at hq
    simp only [Sum.elim_inl, Sum.elim_inr] at hq
    have hc : 1 + ∑ i, ht (c i) ≤ d.J := by unfold height_1 at h_loc_7048; linarith
    have hB : 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) ≤ N ^ 1 * d.J + N ^ 1 * d.J := by
      linarith [h_le_7274 1]
    have h0 : 0 ≤ 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg_of_number_field (c i),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg_of_number_field (d.x i)]
    have h1 := mul_le_mul h_loc_2071 hB h0 lie_103
    have h2 : N * (N ^ 1 * d.J + N ^ 1 * d.J) = 2 * (N ^ 2 * d.J) := by ring
    linarith [hst 2 3 rfl, hP0 2]
  have hlc : ∀ l b, ht (weighted_transpose d.x V l b) ≤ N ^ 4 * d.J := fun l b => by
    have := height_div_le_2 (V b l) (d.x l)
    unfold weighted_transpose
    linarith [h_le_2148 b l, hx l, hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hP0 3]
  have h_lt_325 : ∀ a, 0 ≤ d.L a := fun a =>
    le_trans (div_nonneg h_loc_16021 (Nat.cast_nonneg k)) (hL a).le
  have h_ne_zero_1086 : ∀ a, d.L a ≤ N ^ 7 * d.J := by
    intro a
    have h := hMin.2.2.2.1 a
    have hs1 : ∀ l, ∑ b, ht (weighted_transpose d.x V l b) ≤ N * (N ^ 4 * d.J) := fun l =>
      (Finset.sum_le_sum fun b _ => hlc l b).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hsN (hP0 4))
    have det_eq_weight_two_minor : ∑ l, ∑ b, ht (weighted_transpose d.x V l b) ≤ N * (N * (N ^ 4 * d.J)) :=
      (Finset.sum_le_sum fun l _ => hs1 l).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        exact mul_le_mul_of_nonneg_right hnN (mul_nonneg lie_103 (hP0 4)))
    have eval_zero_combination_eq_sq : N * (N * (N ^ 4 * d.J)) = N ^ 6 * d.J := by ring
    linarith [hst 6 7 rfl, h_le_7274 6, hP0 6]
  have hν : ∀ l a, ht (d.ν l a) ≤ N ^ 8 * d.J := fun l a => by
    have := rank_one_valuation_estimate h_arg_835 hMin h_lt_325 l a
    linarith [h_ne_zero_1086 a, hu false, hmo (show 2 ≤ 7 by norm_num), hst 7 8 rfl, hP0 7]
  have h_le_363 : 1 ≤ 10 * (d.K : ℝ) * d.T := by
    have h1 : (1 : ℝ) ≤ d.K := by exact_mod_cast (show 1 ≤ d.K by omega)
    have h2 : (1 : ℝ) ≤ d.T := by exact_mod_cast (show 1 ≤ d.T by omega)
    have := mul_le_mul h1 h2 zero_le_one (by linarith)
    linarith
  obtain ⟨hS0, hS1⟩ := absolute_value_constant_bounds d h_loc_16021 h_le_363
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have wed_100 : ∀ b, ht (d.bool_scalar b) ≤ N ^ 1 * d.J := by
    intro b
    cases b
    · simp only [NumberFieldBoundParameters.bool_scalar, Bool.false_eq_true, ↓reduceIte, height_singleton_le]; exact hP0 1
    · simp only [NumberFieldBoundParameters.bool_scalar, ↓reduceIte, height_axioms_inv]
      have := height_nat_cast_le_log (F := F) d.eval_weighted_homogeneous_scale
      have : Real.log d.eval_weighted_homogeneous_scale = d.absolute_value_constant := rfl
      linarith [h_le_7274 0, hst 0 1 rfl, hP0 0]
  have hvp : ∀ b j transfer_of_algebraic_independent_images, ht (d.bool_scalar b ^ d.size j transfer_of_algebraic_independent_images) ≤ N ^ 8 * d.J := by
    intro b j transfer_of_algebraic_independent_images
    have h := height_scalar_power_le d b j transfer_of_algebraic_independent_images h_ne_zero_1086 (hP0 7) hS0
    have hsq : (((s + r) ^ 2 : ℕ) : ℝ) ≤ N ^ 2 := by
      push_cast; exact pow_le_pow_left₀ form_nonneg_of_mem hnN 2
    have h2 : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ N ^ 2 * d.J :=
      mul_le_mul hsq (exc_100.trans hJ1) (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hmo (show 2 ≤ 7 by norm_num), h_le_7274 7, hst 7 8 rfl, hP0 7]
  have hsF : ∀ f a b, ht (valuative_matrix (ch.shape f) (d.u (ch.shape f).real) a b) ≤ N ^ 3 * d.J := by
    intro f a b
    have := height_valuative_matrix_le (h_arg_835.1 (ch.shape f).real).1 (hC.1 f) a b
    have polynomial_compatibility_6 : 2 * (d.W : ℝ) ≤ 2 * (N ^ 1 * d.J) := by
      have h := mul_le_mul_of_nonneg_right h_loc_14161 h_loc_16021
      have h' : (d.W : ℝ) ≤ d.W * d.J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
      linarith
    linarith [hu (ch.shape f).real, hmo (show 1 ≤ 2 by norm_num), hst 2 3 rfl, hP0 2]
  have hM : ∀ f j l transfer_of_algebraic_independent_images, ht (d.indexed_valuation_matrix ch (ch.shape f) j l transfer_of_algebraic_independent_images) ≤ N ^ 10 * d.J := by
    intro f j l transfer_of_algebraic_independent_images
    have h := valuative_height_bound_of_entries d ch (ch.shape f) j (hP0 8) (hsF f) hν (hvp _ j) l transfer_of_algebraic_independent_images
    have hB : N ^ 3 * d.J + N ^ 8 * d.J + Real.log 2 ≤ 3 * (N ^ 8 * d.J) := by
      linarith [hmo (show 3 ≤ 8 by norm_num), h_le_7274 8]
    have h1 := mul_le_mul hnN hB (by linarith [hP0 3, hP0 8, h_loc_5194]) lie_103
    have field_condition_of_matrix_valuation : N * (3 * (N ^ 8 * d.J)) = 3 * (N ^ 9 * d.J) := by ring
    linarith [hmo (show 8 ≤ 9 by norm_num), hst 9 10 rfl, hP0 9]
  have hfac : ∀ f (j : ℕ), (∀ l i, ht ((d.chart_matrix_pair ch f j).1 l i) ≤ N ^ 14 * d.J) ∧
      ∀ i transfer_of_algebraic_independent_images, ht ((d.chart_matrix_pair ch f j).2 i transfer_of_algebraic_independent_images) ≤ N ^ 14 * d.J := by
    intro f j
    have h := coordinate_height_estimate hQ h_arg_9445 (d.indexed_valuation_matrix ch (ch.shape f) j)
      (ch.order f (Fin.ofNat _ j)) (hP0 10) (hM f j)
    have hlv : (hom_congruence_of_trace_nondegenerate 0 1 ((s + r + 1) ^ 2) : ℝ) ≤ N := by
      refine le_trans ?_ h_loc_2071
      have : (s + r + 1) ^ 2 ≤ (g + 1) ^ 3 := by
        have h1 : s + r + 1 ≤ g + 1 := by omega
        calc (s + r + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact_mod_cast ((hF 0).2.2 (power_growth_bound 0) (hF 0).1).1 (9 ^ 1) (9 ^ 1) _ _ le_rfl this
    have hcard : (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
        N ^ 12 * d.J := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      have := mul_le_mul (mul_le_mul hnN hnN form_nonneg_of_mem lie_103) (le_refl (N ^ 10 * d.J))
        (hP0 10) (mul_nonneg lie_103 lie_103)
      have e : N * N * (N ^ 10 * d.J) = N ^ 12 * d.J := by ring
      linarith
    have hB : (hom_congruence_of_trace_nondegenerate 0 1 ((s + r + 1) ^ 2) : ℝ) *
        (1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J)) + N ^ 10 * d.J ≤
        N ^ 14 * d.J := by
      have h1 : 1 + (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
          2 * (N ^ 12 * d.J) := by linarith [h_le_7274 12, hP0 12]
      have hc0 : (0 : ℝ) ≤ 1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) := by
        have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card (Fin s ⊕ Fin r)))
          (Nat.cast_nonneg (s + r))) (hP0 10)
        linarith
      have h2 := mul_le_mul hlv h1 hc0 lie_103
      have e : N * (2 * (N ^ 12 * d.J)) = 2 * (N ^ 13 * d.J) := by ring
      linarith [hmo (show 10 ≤ 13 by norm_num), hst 13 14 rfl, hP0 13]
    unfold NumberFieldBoundParameters.chart_matrix_pair
    exact ⟨fun l i => (h.1 l i).trans hB, fun i transfer_of_algebraic_independent_images => (h.2 i transfer_of_algebraic_independent_images).trans hB⟩
  have key : ∀ a : ℕ, a ≤ 14 → ∀ y : F, ht y ≤ N ^ a * d.J → ht y ≤ hom_congruence_of_trace_nondegenerate 0 2 g * d.J :=
    fun a ha y hy => hy.trans ((hmo (ha.trans (by norm_num : 14 ≤ 16))).trans
      (mul_le_mul_of_nonneg_right hG h_loc_16021))
  refine ⟨fun l => ⟨key 1 (by norm_num) _ (hx l), fun transfer_of_algebraic_independent_images => key 8 (by norm_num) _ (hν l transfer_of_algebraic_independent_images)⟩,
    fun a => ⟨key 2 (by norm_num) _ (hu a), key 1 (by norm_num) _ (wed_100 a)⟩, fun j f i => ?_⟩
  have h_loc_1720 := hC.1 f
  have hu' : ∀ l, ht (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)) ≤ N ^ 4 * d.J := by
    intro l
    have h1 := height_mul_le_2 (d.x l) (d.u (ch.shape f).real ^ (-(ch.shape f).e l))
    have h2 := height_zpow_le (d.u (ch.shape f).real) (-(ch.shape f).e l)
    have h3 : ((-(ch.shape f).e l).natAbs : ℝ) ≤ N := by
      rw [Int.natAbs_neg]; exact le_trans (by exact_mod_cast h_loc_1720.1 l) h_loc_14161
    have h4 := mul_le_mul h3 (hu (ch.shape f).real) (ht_nonneg_of_number_field _) lie_103
    have spe_100 : N * (N ^ 2 * d.J) = N ^ 3 * d.J := by ring
    linarith [hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hx l, hP0 3]
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · refine key 2 (by norm_num) _ ?_
    simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point] using hu (ch.shape f).real
  · refine key 4 (by norm_num) _ ?_
    simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point] using hu' l
  · refine key 5 (by norm_num) _ ?_
    simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, Sum.elim_inl, Sum.elim_inr]
    refine (height_div_le_2 _ _).trans ?_
    have h1 : ht (d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0)) ≤
        N ^ 2 * d.J := by
      split_ifs
      · rw [pow_one]; exact hu _
      · rw [pow_zero, height_singleton_le]; exact hP0 2
    linarith [hu' l, hmo (show 2 ≤ 4 by norm_num), hst 4 5 rfl, hP0 4]
  · refine key 14 le_rfl _ ?_
    simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · exact (hfac f _).1 _ _
    · rw [height_zero]; exact hP0 14
  · refine key 14 le_rfl _ ?_
    simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · rw [height_zero]; exact hP0 14
    · exact (hfac f _).1 _ _
  · refine key 1 (by norm_num) _ ?_
    simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point] using wed_100 (ch.shape f).real
  · refine key 14 le_rfl _ ?_
    simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point] using (hfac f _).2 q.1 q.2

end w_arith.FixedDegree_1

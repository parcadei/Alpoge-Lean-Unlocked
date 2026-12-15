import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

namespace finite_abs_bound

lemma nat_cast_le_one_of_nonarchimedean_2 {F : Type} [Field F] [NumberField F] (l : FinitePlace F) (n : ℕ) :
    l (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (l.add_le _ _).trans (max_le ih (by simp))

lemma infinite_place_nat_cast_6 {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) (n : ℕ) :
    v (n : F) = n := by
  rw [← v.mk_embedding, InfinitePlace.apply, map_natCast, Complex.norm_natCast]

lemma finprod_le_one_1 {α : Type} (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ∏ᶠ a, f a ≤ 1 := by
  by_cases hs : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hs]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hs]

lemma num_100 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (w : ι → F)
    (hw : w ≠ 0) (B : ℝ) (hB : 0 < B) (hfin : ∀ (l : FinitePlace F) i, l (w i) ≤ 1)
    (hinf : ∀ (v : InfinitePlace F) i, v (w i) ≤ B) :
    Height.logHeight w ≤ finrank ℚ F * Real.log B := by
  have eva_108 : Nonempty ι := (Function.ne_iff.mp hw).nonempty
  have h1 : (∏ v : InfinitePlace F, (⨆ i, v (w i)) ^ v.mult) ≤ B ^ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => ?_) (fun v _ => ?_)
    · exact pow_nonneg (Real.iSup_nonneg fun i => by positivity) _
    · exact pow_le_pow_left₀ (Real.iSup_nonneg fun i => by positivity) (ciSup_le (hinf v)) _
  have h2 : ∏ᶠ v : FinitePlace F, ⨆ i, v (w i) ≤ 1 :=
    finprod_le_one_1 _ (fun v => Real.iSup_nonneg fun i => by positivity)
      (fun v => ciSup_le (hfin v))
  have h3 : Height.mulHeight w ≤ B ^ finrank ℚ F := by
    rw [NumberField.mulHeight_eq hw]
    calc _ ≤ B ^ finrank ℚ F * 1 := by
          refine mul_le_mul h1 h2 ?_ (by positivity)
          exact finprod_nonneg fun v => Real.iSup_nonneg fun i => by positivity
      _ = _ := mul_one _
  rw [Height.logHeight_eq_log_mulHeight, ← Real.log_pow]
  exact Real.log_le_log (Height.mulHeight_pos w) h3

end finite_abs_bound

namespace finite_abs_bound

lemma prime_power_exp_bounds {F : Type} [Field F] [NumberField F] (P : FinitePlaceParameters F) (l : FinitePlace F) (κ : ℝ)
    (hκ : 0 ≤ κ) :
    l ((P.p l : F) ^ (⌊κ / Real.log (P.p l)⌋₊ + 1)) < Real.exp (-κ) ∧
      ((⌊κ / Real.log (P.p l)⌋₊ + 1 : ℕ) : ℝ) * Real.log (P.p l) ≤ κ + sum_sq_norm_inner_matrix_mul_vec_eq l := by
  have hp1 : (1 : ℝ) < P.p l := by exact_mod_cast (P.prime l).one_lt
  have exh_100 : 0 < Real.log (P.p l) := Real.log_pos hp1
  set k := ⌊κ / Real.log (P.p l)⌋₊ + 1 with hk
  have hlt : κ < k * Real.log (P.p l) := by
    rw [← div_lt_iff₀ exh_100, hk]
    push_cast
    exact Nat.lt_floor_add_one _
  constructor
  · have hle : l (P.p l : F) ≤ Real.exp (-Real.log (P.p l)) := by
      calc l (P.p l : F) ≤ l (P.π l) := P.top l _ (P.lt l)
        _ = Real.exp (-sum_sq_norm_inner_matrix_mul_vec_eq l) := P.size l
        _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg (P.le l))
    rw [map_pow]
    calc l (P.p l : F) ^ k ≤ Real.exp (-Real.log (P.p l)) ^ k :=
          pow_le_pow_left₀ (by positivity) hle _
      _ = Real.exp (-(k * Real.log (P.p l))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ < Real.exp (-κ) := Real.exp_lt_exp.2 (neg_lt_neg hlt)
  · have hfl : (⌊κ / Real.log (P.p l)⌋₊ : ℝ) ≤ κ / Real.log (P.p l) :=
      Nat.floor_le (div_nonneg hκ exh_100.le)
    rw [hk]
    push_cast
    calc ((⌊κ / Real.log (P.p l)⌋₊ : ℝ) + 1) * Real.log (P.p l)
        ≤ (κ / Real.log (P.p l) + 1) * Real.log (P.p l) := by gcongr
      _ = κ + Real.log (P.p l) := by field_simp
      _ ≤ κ + sum_sq_norm_inner_matrix_mul_vec_eq l := by linarith [P.le l]

end finite_abs_bound

theorem finite_abs_bound : arithmetic_norm_condition := by
  intro h_loc_4938 lattice_period_condition_holds h_loc_13394 h_loc_12862 d
  obtain ⟨CA, hCA⟩ := h_loc_12862 d
  refine ⟨2 + |CA|, by positivity, ?_⟩
  intro F _ _ _ hd ι _ S t κ hS
  obtain ⟨P⟩ := h_loc_13394 F
  have h_diff_61 : 0 ≤ algebraic_dependence_over_tower F := (h_loc_4938 F).2.2.2.1
  set k : FinitePlace F → ℕ := fun l => ⌊κ l / Real.log (P.p l)⌋₊ + 1 with hk
  set Q : ℕ := ∏ l ∈ S, P.p l ^ k l with hQ
  have h_ne_zero_368 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (P.prime l).ne_zero
  have hQF : (Q : F) ≠ 0 := Nat.cast_ne_zero.2 h_ne_zero_368
  have h_lt_421 : ∀ l : FinitePlace F, 0 < l (Q : F) := fun l => FinitePlace.pos_iff.2 hQF
  have hQl : ∀ l ∈ S, l (Q : F) < Real.exp (-κ l) := by
    intro l hl
    have hsplit : l (Q : F) =
        l ((P.p l : F) ^ k l) * ∏ l' ∈ S.erase l, l ((P.p l' : F) ^ k l') := by
      rw [hQ, Nat.cast_prod, map_prod, ← Finset.mul_prod_erase S _ hl]
      push_cast
      rfl
    rw [hsplit]
    have h_mem_588 : ∏ l' ∈ S.erase l, l ((P.p l' : F) ^ k l') ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ => by positivity) (fun l' _ => ?_)
      rw [map_pow]
      exact pow_le_one₀ (by positivity) (finite_abs_bound.nat_cast_le_one_of_nonarchimedean_2 l _)
    calc _ ≤ l ((P.p l : F) ^ k l) * 1 := mul_le_mul_of_nonneg_left h_mem_588 (by positivity)
      _ = _ := mul_one _
      _ < _ := (finite_abs_bound.prime_power_exp_bounds P l (κ l) (hS l hl).1).1
  have hT : ∀ i, ∀ l ∈ S, l ((Q : F) * t l i) ≤ 1 := by
    intro i l hl
    rw [map_mul]
    calc l (Q : F) * l (t l i) ≤ Real.exp (-κ l) * Real.exp (κ l) :=
          mul_le_mul (hQl l hl).le ((hS l hl).2 i) (by positivity) (by positivity)
      _ = 1 := by rw [← Real.exp_add]; simp
  choose z' h_loc_14061 h_arg_7600 h_arg_1183 using fun i =>
    hCA F hd S (fun l => (Q : F) * t l i) (Q ^ 2) (pow_ne_zero 2 h_ne_zero_368) (hT i)
  refine ⟨fun i => z' i / Q, ?_, ?_⟩
  · intro l hl i
    have he : z' i / Q - t l i = (z' i - Q * t l i) / Q := by field_simp
    rw [he, map_div₀, div_lt_iff₀ (h_lt_421 l)]
    have h1 := h_arg_7600 i l hl
    push_cast at h1
    rw [map_pow] at h1
    calc l (z' i - Q * t l i) ≤ l (Q : F) ^ 2 := h1
      _ = l (Q : F) * l (Q : F) := sq _
      _ < Real.exp (-κ l) * l (Q : F) := mul_lt_mul_of_pos_right (hQl l hl) (h_lt_421 l)
  · set n : ℝ := (finrank ℚ F : ℝ) with hn
    have hnpos : 0 < n := by rw [hn]; exact_mod_cast Module.finrank_pos
    set a : Option ι → F := fun o => o.elim 1 (fun i => z' i / Q) with ha
    set w : Option ι → F := fun o => o.elim (Q : F) z' with hw
    have haw : a = (Q : F)⁻¹ • w := by
      funext o
      cases o with
      | none => simp [a, w, hQF]
      | some i => simp [a, w, div_eq_inv_mul]
    have hw0 : w ≠ 0 := fun h => hQF (by simpa [w] using congrFun h none)
    have height_linear_forms_le : (fun o => up (a o)) = fun o : Option ι => o.elim 1 (fun i => up (z' i / Q)) := by
      funext o
      cases o <;> simp [a, up]
    have hrel := lattice_period_condition_holds F (Option ι) a
    rw [height_linear_forms_le] at hrel
    have h_loc_19600 : ht (fun i => up (z' i / (Q : F))) = Height.logHeight w / n := by
      have h_loc_20566 : Height.logHeight a = Height.logHeight w := by
        rw [haw, Height.logHeight_eq_log_mulHeight, Height.mulHeight_smul_eq_mulHeight _
          (inv_ne_zero hQF), ← Height.logHeight_eq_log_mulHeight]
      rw [ht, ← h_loc_20566, hrel, ← hn, mul_div_cancel_left₀ _ hnpos.ne']
    set B : ℝ := (Q : ℝ) ^ 2 * Real.exp (|CA| * (algebraic_dependence_over_tower F + 1)) with hB
    have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h_ne_zero_368
    have number_field_polynomial_4 : 1 ≤ Real.exp (|CA| * (algebraic_dependence_over_tower F + 1)) := Real.one_le_exp (by positivity)
    have h_lt_849 : 0 < B := by positivity
    have hwB : Height.logHeight w ≤ n * Real.log B := by
      refine finite_abs_bound.num_100 w hw0 B h_lt_849 (fun l o => ?_) (fun v o => ?_)
      · cases o with
        | none => exact finite_abs_bound.nat_cast_le_one_of_nonarchimedean_2 l Q
        | some i => exact h_loc_14061 i l
      · cases o with
        | none =>
          show v (Q : F) ≤ B
          rw [finite_abs_bound.infinite_place_nat_cast_6]
          nlinarith
        | some i =>
          show v (z' i) ≤ B
          refine (h_arg_1183 i v).trans ?_
          push_cast
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_right (le_abs_self CA) (by linarith))) (by nlinarith [h_loc_3705])
    have h_loc_2990 : Real.log Q ≤ ∑ l ∈ S, (κ l + sum_sq_norm_inner_matrix_mul_vec_eq l) := by
      rw [hQ, Nat.cast_prod, Real.log_prod (fun l _ => by simp [(P.prime l).ne_zero])]
      refine Finset.sum_le_sum fun l hl => ?_
      push_cast
      rw [Real.log_pow]
      exact (finite_abs_bound.prime_power_exp_bounds P l (κ l) (hS l hl).1).2
    have hsum : 0 ≤ ∑ l ∈ S, (κ l + sum_sq_norm_inner_matrix_mul_vec_eq l) := by
      refine Finset.sum_nonneg fun l hl => ?_
      have hp1 : (1 : ℝ) < P.p l := by exact_mod_cast (P.prime l).one_lt
      linarith [(hS l hl).1, P.le l, Real.log_pos hp1]
    have h_le_7457 : Real.log B = 2 * Real.log Q + |CA| * (algebraic_dependence_over_tower F + 1) := by
      rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
      push_cast
      ring
    rw [h_loc_19600, div_le_iff₀ hnpos]
    have hfin : Real.log B ≤ (2 + |CA|) * (∑ l ∈ S, (κ l + sum_sq_norm_inner_matrix_mul_vec_eq l) + algebraic_dependence_over_tower F + 1) := by
      rw [h_le_7457]
      nlinarith [abs_nonneg CA, mul_nonneg (abs_nonneg CA) hsum]
    calc Height.logHeight w ≤ n * Real.log B := hwB
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfin hnpos.le

end w_arith.ValuedFieldExtensions_5.valued_extension_condition

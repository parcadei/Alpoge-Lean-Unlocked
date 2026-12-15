module
public import P.ExistsInvariantLeftIdentity_M93393

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open w_arith.exists_symplectic_action_with_shift.Core NumberField

section ideal_growth_bound
variable {L : Type} [Field L] [NumberField L] {w : IntegralFieldRealization L} {q : ℕ}

theorem invariant_one_eq_zero (hR : arithmetic_integrality_condition) (hw : Over w q) : exists_invariant_of_bounded_degree w q 1 = 0 := by
  have h := (hR L w q hw).1 1 one_ne_zero
  simpa using h

theorem invariant_inv (hR : arithmetic_integrality_condition) (hw : Over w q) {y : L} (hy : y ≠ 0) :
    exists_invariant_of_bounded_degree w q y⁻¹ = -exists_invariant_of_bounded_degree w q y := by
  have h := (hR L w q hw).2.1 y⁻¹ y (inv_ne_zero hy) hy
  rw [inv_mul_cancel₀ hy, invariant_one_eq_zero hR hw] at h
  linarith

theorem local_exponent_pow (hR : arithmetic_integrality_condition) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℕ) :
    exists_invariant_of_bounded_degree w q (y ^ n) = n * exists_invariant_of_bounded_degree w q y := by
  induction n with
  | zero => simp [invariant_one_eq_zero hR hw]
  | succ n ih =>
    rw [pow_succ, (hR L w q hw).2.1 _ _ (pow_ne_zero n hy) hy, ih]
    push_cast
    ring

theorem local_order_zpow (hR : arithmetic_integrality_condition) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℤ) :
    exists_invariant_of_bounded_degree w q (y ^ n) = n * exists_invariant_of_bounded_degree w q y := by
  cases n with
  | ofNat m => simp [local_exponent_pow hR hw hy]
  | negSucc m =>
    rw [zpow_negSucc, invariant_inv hR hw (pow_ne_zero _ hy), local_exponent_pow hR hw hy, Int.cast_negSucc]
    push_cast
    ring

theorem local_order_div (hR : arithmetic_integrality_condition) (hw : Over w q) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    exists_invariant_of_bounded_degree w q (y / z) = exists_invariant_of_bounded_degree w q y - exists_invariant_of_bounded_degree w q z := by
  rw [div_eq_mul_inv, (hR L w q hw).2.1 _ _ hy (inv_ne_zero hz), invariant_inv hR hw hz]
  ring

end ideal_growth_bound

open Classical in
theorem galois_integral_frame_estimate (hFI : galois_descent_condition_2) (h_mem_1786 : valuation_bound_of_integral_scaled_inverses) (h_loc_17684 : arithmetic_integrality_condition) (h_loc_13804 : number_field_integral_condition_2)
    {Φ B : Type} {s A l c W D₀ has_scaled_derivative_denominators δ : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {x : Φ → L} {inv : Φ → Φ} (fr : B → Fin s → Φ) (normalized_coordinate_ratio : B → Φ) {β₀ : B} {w : IntegralFieldRealization L} {q : ℕ} {v E : ℤ}
    (hs : 0 < s) (hW : 0 < W) (hA : W + has_scaled_derivative_denominators ≤ A) (wed_100 : v ≠ 0) (hw : Over w q)
    (hx : ∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a))
    (h_loc_23147 : ¬ (q : ℤ) ∣ E → ∀ i, mem_and_fixed_by_compatible_automorphisms w (x (fr β₀ i))) :
    ∃ (f : FramedExponentData B s A) (k : ℕ), (q : ℤ) ∣ v → f.1 = β₀ ∧ k ≤ 2 * padicValInt q v ∧ f.2.1 ≠ 2 ∧
      (f.2.1 = 0 → δ < q ∧ ¬ (q : ℤ) ∣ E) ∧ (f.2.1 ≠ 0 → A < padicValInt q v ∨ (q : ℤ) ∣ E ∨ q ≤ δ) ∧
      ∀ u : ℚ, u ≠ 0 → padicValRat q u = k →
        ((∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1) ∧ w.valuation L ((v : ℚ) : L) ≤ 1 ∧
          w.valuation L (u : L) ≤ 1 ∧
          ∀ i, w.valuation L ((u : L) ^ (f.witt_root_ceiling_bounds i + f.exi_112) * x (inv (fr f.1 i))) ≤ 1 ∧
            w.valuation L (x (fr f.1 i) * (u : L) ^ (-f.witt_root_ceiling_bounds i)) ≤ 1) ∧
        (l : ℝ) * (exists_invariant_of_bounded_degree w q (x (normalized_coordinate_ratio β₀)) - if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) -
            (D₀ + s + c + 1) * (padicValInt q v : ℝ) - (if f.2.1 = 0 then 0 else (A : ℝ)) ≤
          exists_invariant_of_bounded_degree w q (x (normalized_coordinate_ratio f.1) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ f.framed_exponent_bound_1 l c W)) - 1 -
            if f.2.1 = 0 then 0 else (has_scaled_derivative_denominators : ℝ) := by
  by_cases hqv : (q : ℤ) ∣ v
  swap
  · exact ⟨(β₀, 0, fun _ => ⟨0, by simp⟩), 0, fun h => absurd h hqv⟩
  obtain ⟨h1, h2, h3⟩ := h_loc_17684 L w q hw
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  have hinv : ∀ a, exists_invariant_of_bounded_degree w q (x (inv a)) = -exists_invariant_of_bounded_degree w q (x a) := by
    intro a
    have h := h2 _ _ (hx0 a) (hx0 (inv a))
    rw [(hx a).1, invariant_one_eq_zero h_loc_17684 hw] at h
    linarith
  have noe_100 : ∀ a, |exists_invariant_of_bounded_degree w q (x a)| ≤ padicValInt q v := fun a =>
    h_mem_1786 L w q v (x a) (x (inv a)) hw wed_100 (hx a).1 (hx a).2 (hx (inv a)).2
  have hn1 : 1 ≤ padicValInt q v := by
    have : Fact q.Prime := ⟨hw.1⟩
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 wed_100) (Int.ofNat_dvd_left.1 hqv)
  have hP0 : ((v : ℚ) : L) ≠ 0 := by exact_mod_cast wed_100
  have h_loc_10913 : exists_invariant_of_bounded_degree w q ((v : ℚ) : L) = padicValInt q v := by
    rw [h1 _ (by exact_mod_cast wed_100), padicValRat.of_int]
    norm_cast
  have h_loc_8646 : (1 : ℝ) ≤ padicValInt q v := by exact_mod_cast hn1
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hsn : (padicValInt q v : ℝ) ≤ s * padicValInt q v := le_mul_of_one_le_left (by positivity) hsr
  have uniform_point_valuation_bound : (c : ℝ) ≤ c * padicValInt q v := le_mul_of_one_le_right hc0 h_loc_8646
  have com_102 : ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ exists_invariant_of_bounded_degree w q y) := fun y hy => (h3 y hy).1
  have h_loc_23737 : (0 : ℝ) ≤ (l : ℝ) * (if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) := by
    apply mul_nonneg (Nat.cast_nonneg l)
    split_ifs <;> norm_num
  have hb : ∀ (u : ℚ) (N : ℕ), u ≠ 0 → exists_invariant_of_bounded_degree w q (x (normalized_coordinate_ratio β₀) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ N)) =
      l * exists_invariant_of_bounded_degree w q (x (normalized_coordinate_ratio β₀)) - (D₀ * padicValInt q v + N * padicValRat q u) := by
    intro u N hu
    have h_loc_10578 : (u : L) ≠ 0 := by exact_mod_cast hu
    rw [local_order_div h_loc_17684 hw (pow_ne_zero _ (hx0 _)) (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ h_loc_10578)),
      h2 _ _ (pow_ne_zero _ hP0) (pow_ne_zero _ h_loc_10578), local_exponent_pow h_loc_17684 hw (hx0 _),
      local_exponent_pow h_loc_17684 hw hP0, local_exponent_pow h_loc_17684 hw h_loc_10578, h_loc_10913, h1 u hu]
  have hPx : ∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1 := by
    intro y
    rw [com_102 _ (mul_ne_zero hP0 (hx0 y)), h2 _ _ hP0 (hx0 y), h_loc_10913]
    linarith [(abs_le.1 (noe_100 y)).1]
  have h_mem_1051 : w.valuation L ((v : ℚ) : L) ≤ 1 := by
    rw [com_102 _ hP0, h_loc_10913]
    positivity
  by_cases h_cont_47 : padicValInt q v ≤ A ∧ ¬ (q : ℤ) ∣ E ∧ δ < q
  · have hint : ∀ i, ∃ m : ℤ, exists_invariant_of_bounded_degree w q (x (fr β₀ i)) = m := fun i => hFI L w q _ hw (h_loc_23147 h_cont_47.2.1 i)
    choose e he using hint
    have smo_100 : ∀ i, |e i| ≤ (padicValInt q v : ℤ) := by
      intro i
      have hb' := noe_100 (fr β₀ i)
      rw [he i] at hb'
      exact_mod_cast hb'
    have h_mem_1801 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (smo_100 i)
      have hA' := h_cont_47.1
      constructor <;> omega
    obtain ⟨f, hf1, h_lt_674, hfe⟩ : ∃ f : FramedExponentData B s A, f.2.1 = 0 ∧ f.1 = β₀ ∧ ∀ i, f.witt_root_ceiling_bounds i = e i :=
      ⟨(β₀, 0, fun i => ⟨e i, h_mem_1801 i⟩), rfl, rfl, fun _ => rfl⟩
    have h_loc_21080 : f.exi_112 = 0 := by rw [FramedExponentData.exi_112, ite_eq_left hf1]
    refine ⟨f, 1, fun _ => ⟨h_lt_674, by omega, by rw [hf1]; decide, fun _ => ⟨h_cont_47.2.2, h_cont_47.2.1⟩,
      fun h => absurd hf1 h, ?_⟩⟩
    subst h_lt_674
    intro u hu hku
    have h_loc_10578 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : exists_invariant_of_bounded_degree w q (u : L) = 1 := by
      rw [h1 u hu, hku]
      norm_num
    refine ⟨⟨hPx, h_mem_1051, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [com_102 _ h_loc_10578, hUo]
      norm_num
    · rw [h_loc_21080, hfe i, com_102 _ (mul_ne_zero (zpow_ne_zero _ h_loc_10578) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ h_loc_10578) (hx0 _), local_order_zpow h_loc_17684 hw h_loc_10578, hUo, hinv, he i]
      push_cast
      linarith
    · rw [hfe i, com_102 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ h_loc_10578)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ h_loc_10578), local_order_zpow h_loc_17684 hw h_loc_10578, hUo, he i]
      push_cast
      linarith
    · rw [ite_eq_left hf1, ite_eq_left hf1, hb u _ hu, hku]
      by_cases hz : f.witt_root_ceiling_bounds = 0
      · have height_linear_forms_le : f.framed_exponent_bound_1 l c W = 0 := by rw [FramedExponentData.framed_exponent_bound_1, ite_eq_left hf1, ite_eq_left hz]
        rw [height_linear_forms_le]
        push_cast
        linarith
      · have eva_108 : ¬ ∀ i, w.valuation L (x (fr f.1 i)) = 1 := by
          intro szp_100
          apply hz
          funext i
          have h0 := (h3 _ (hx0 _)).2.1 (szp_100 i)
          rw [he i] at h0
          rw [hfe i, Pi.zero_apply]
          exact_mod_cast h0
        have hsum : ∑ i, (f.witt_root_ceiling_bounds i).natAbs ≤ s * padicValInt q v := by
          have hle : ∀ i ∈ Finset.univ, (f.witt_root_ceiling_bounds i).natAbs ≤ padicValInt q v := fun i _ => by
            have h := smo_100 i
            rw [← hfe i, Int.abs_eq_natAbs] at h
            exact_mod_cast h
          simpa using Finset.sum_le_card_nsmul _ _ _ hle
        have height_linear_forms_le : f.framed_exponent_bound_1 l c W ≤ l + c + s * padicValInt q v := by
          rw [FramedExponentData.framed_exponent_bound_1, ite_eq_left hf1, ite_eq_right hz]
          exact (min_le_left _ _).trans (by omega)
        have h_le_4783 : (f.framed_exponent_bound_1 l c W : ℝ) ≤ l + c + s * padicValInt q v := by exact_mod_cast height_linear_forms_le
        rw [ite_eq_right eva_108]
        push_cast
        linarith
  · obtain ⟨k, hk⟩ : ∃ k, k = padicValInt q v / W + 1 := ⟨_, rfl⟩
    have h_loc_1877 : padicValInt q v < W * k := hk ▸ Nat.lt_mul_div_succ _ hW
    have h_le_3509 : W * k ≤ padicValInt q v + W := by
      rw [hk, mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) W
    have valuation_condition_of_analytic_hypotheses : k ≤ 2 * padicValInt q v := by
      have := Nat.div_le_self (padicValInt q v) W
      omega
    have h_loc_19368 : ∀ i, ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ exists_invariant_of_bounded_degree w q (x (fr β₀ i)) - e * k ∧
        exists_invariant_of_bounded_degree w q (x (fr β₀ i)) - e * k < k :=
      fun i => h_loc_13804 _ _ _ W hW (noe_100 _) (by exact_mod_cast h_loc_1877)
    choose e he1 intertwine_transformed_operator h_loc_4200 using h_loc_19368
    have h_mem_1801 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (he1 i)
      constructor <;> omega
    obtain ⟨f, hf1, h_lt_674, hfe⟩ : ∃ f : FramedExponentData B s A, f.2.1 = 1 ∧ f.1 = β₀ ∧ ∀ i, f.witt_root_ceiling_bounds i = e i :=
      ⟨(β₀, 1, fun i => ⟨e i, h_mem_1801 i⟩), rfl, rfl, fun _ => rfl⟩
    have eq_zero_of_rat_mul_integral : f.2.1 ≠ 0 := by rw [hf1]; decide
    have h_loc_21080 : f.exi_112 = 1 := by rw [FramedExponentData.exi_112, ite_eq_right eq_zero_of_rat_mul_integral]
    refine ⟨f, k, fun _ => ⟨h_lt_674, valuation_condition_of_analytic_hypotheses, by rw [hf1]; decide, fun h => absurd h eq_zero_of_rat_mul_integral, fun _ => ?_, ?_⟩⟩
    · by_contra hc
      push Not at hc
      exact h_cont_47 ⟨hc.1, hc.2.1, hc.2.2⟩
    subst h_lt_674
    intro u hu hku
    have h_loc_10578 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : exists_invariant_of_bounded_degree w q (u : L) = k := by
      rw [h1 u hu, hku]
      norm_cast
    have h_le_2487 : (W : ℝ) * k ≤ padicValInt q v + W := by exact_mod_cast h_le_3509
    have hA' : (W : ℝ) + has_scaled_derivative_denominators ≤ A := by exact_mod_cast hA
    refine ⟨⟨hPx, h_mem_1051, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [com_102 _ h_loc_10578, hUo]
      positivity
    · rw [h_loc_21080, hfe i, com_102 _ (mul_ne_zero (zpow_ne_zero _ h_loc_10578) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ h_loc_10578) (hx0 _), local_order_zpow h_loc_17684 hw h_loc_10578, hUo, hinv]
      push_cast
      linarith [h_loc_4200 i]
    · rw [hfe i, com_102 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ h_loc_10578)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ h_loc_10578), local_order_zpow h_loc_17684 hw h_loc_10578, hUo]
      push_cast
      linarith [intertwine_transformed_operator i]
    · have height_linear_forms_le : f.framed_exponent_bound_1 l c W = W := by rw [FramedExponentData.framed_exponent_bound_1, ite_eq_right eq_zero_of_rat_mul_integral]
      rw [ite_eq_right eq_zero_of_rat_mul_integral, ite_eq_right    eq_zero_of_rat_mul_integral, hb u _ hu, height_linear_forms_le, hku]
      push_cast
      linarith

theorem weighted_sum_comparison {ι : Type} (Ps : Finset ι) (X R Y n g : ι → ℝ) (l D₀ c s A W H Λ T T' block_sum_equiv : ℝ)
    (h_loc_5629 : ∀ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q ≤ R q * g q)
    (hn : ∑ q ∈ Ps, n q * g q = Λ) (hY : ∑ q ∈ Ps, Y q * g q ≤ Λ + A * block_sum_equiv) (hΛ : Λ ≤ H)
    (hK : 0 ≤ D₀ + s + c + 2) (hinf : -(l * T) - D₀ * (H + 1) - H - W ≤ -T') :
    l * ((∑ q ∈ Ps, X q * g q) - T) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * block_sum_equiv ≤
      (∑ q ∈ Ps, R q * g q) - T' := by
  have h := Finset.sum_le_sum h_loc_5629
  have e : ∑ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q =
      l * ∑ q ∈ Ps, X q * g q - (D₀ + s + c + 1) * ∑ q ∈ Ps, n q * g q - ∑ q ∈ Ps, Y q * g q := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, hn] at h
  have hm := mul_le_mul_of_nonneg_left hΛ hK
  linarith

theorem absolute_value_comparison_condition_holds : archimedean_bound_of_absolute_value_conditions := by
  intro hFI h_mem_1786 h_loc_17684 h_loc_13804 h_loc_8730 hCF h_le_1228
  unfold archimedean_bound_4
  intro Φ B _ s A l c W D₀ has_scaled_derivative_denominators δ L _ _ _ x inv fr normalized_coordinate_ratio w β τ βi v E H hs hW hA wed_100 hE h_mem_40 hx hwq
  classical
  have mul_map_div_of_fixed : 0 ≤ derivation_finset_prod v := Real.log_nonneg (le_max_left _ _)
  have hH : 0 ≤ H := mul_map_div_of_fixed.trans h_mem_40
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  obtain ⟨h_loc_11538, h_arg_8324, even_height_reindex, h_mem_1432, h_mem_2515, h_arg_7762, h_arg_10510, heI, h_integrable_69, h_arg_14354, h_loc_15040, h_mem_1009, h_loc_22080⟩ :=
    h_le_1228 Φ s W D₀ l L x inv (fr βi) (normalized_coordinate_ratio βi) τ H hW hH fun a => ⟨(hx a).1, (hx a).2.2⟩
  have h_mem_235 : ∀ i, even_height_reindex i ∈ Set.Icc (-(A : ℤ)) A := by
    intro i
    have := abs_le.1 (heI i)
    constructor <;> omega
  obtain ⟨group_action_of_lie_data, h_arg_6230, h_arg_2183, h_arg_8536⟩ : ∃ group_action_of_lie_data : FramedExponentData B s A, group_action_of_lie_data.1 = βi ∧ group_action_of_lie_data.2.1 = 2 ∧ ∀ i, group_action_of_lie_data.witt_root_ceiling_bounds i = even_height_reindex i :=
    ⟨(βi, 2, fun i => ⟨even_height_reindex i, h_mem_235 i⟩), rfl, rfl, fun _ => rfl⟩
  have h_ne_zero_1 : group_action_of_lie_data.2.1 ≠ 0 := by rw [h_arg_2183]; decide
  have key := fun q : Nat.Primes => galois_integral_frame_estimate hFI h_mem_1786 h_loc_17684 h_loc_13804 (l := l) (c := c) (D₀ := D₀)
    (δ := δ) fr normalized_coordinate_ratio hs hW hA wed_100 (hwq q).1 (fun a => ⟨(hx a).1, (hx a).2.1⟩) (hwq q).2
  choose cls triple_iterate_le_of_ack_bound h_mem_1036 using key
  obtain ⟨Ps, lattice_span_locus_mono, hPs, hsum, hum, com_102⟩ :=
    h_loc_8730 (FramedExponentData B s A) v cls triple_iterate_le_of_ack_bound wed_100 fun q hq => (h_mem_1036 q hq).2.1
  obtain ⟨U, h_arg_7999, hUo⟩ : ∃ U : FramedExponentData B s A → ℚ, U group_action_of_lie_data = h_loc_11538 ∧ ∀ f, f ≠ group_action_of_lie_data → U f = lattice_span_locus_mono f :=
    ⟨fun f => if f = group_action_of_lie_data then h_loc_11538 else lattice_span_locus_mono f, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  obtain ⟨P, h_arg_2141, h_loc_10913⟩ : ∃ P : FramedExponentData B s A → ℚ, P group_action_of_lie_data = h_arg_8324 ∧ ∀ f, f ≠ group_action_of_lie_data → P f = v :=
    ⟨fun f => if f = group_action_of_lie_data then h_arg_8324 else v, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  have eva_108 : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → cls q ≠ group_action_of_lie_data := fun q hq h =>
    (h_mem_1036 q hq).2.2.1 (by rw [h]; exact h_arg_2183)
  have hloc : ∀ q ∈ Ps, _ := fun q hq => ((h_mem_1036 q ((hPs q).1 hq)).2.2.2.2.2 (lattice_span_locus_mono (cls q))
    (by exact_mod_cast (hum (cls q)).1.ne') (by rw [padicValRat.of_nat, com_102 q hq]))
  refine ⟨fun n => cond n.2 (P n.1) (U n.1), Ps, cls, group_action_of_lie_data, ?_⟩
  dsimp only [Bool.cond_true, Bool.cond_false]
  refine ⟨?_, hPs, ?_, ?_, ?_⟩
  · rintro ⟨f, _ | _⟩
    · simp only [Bool.cond_false]
      by_cases hf : f = group_action_of_lie_data
      · rw [hf, h_arg_7999]
        exact ⟨h_mem_1432, h_arg_7762⟩
      · rw [hUo f hf]
        have h1 : 1 ≤ lattice_span_locus_mono f := (hum f).1
        have h_loc_19600 : Height.logHeight₁ ((lattice_span_locus_mono f : ℕ) : ℚ) = Real.log (lattice_span_locus_mono f) := by
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_eq_left h1]
        refine ⟨by exact_mod_cast (hum f).1.ne', ?_⟩
        rw [h_loc_19600]
        linarith [(hum f).2]
    · simp only [Bool.cond_true]
      by_cases hf : f = group_action_of_lie_data
      · rw [hf, h_arg_2141]
        exact ⟨h_mem_2515, h_arg_10510⟩
      · rw [h_loc_10913 f hf]
        have h_loc_19600 : Height.logHeight₁ ((v : ℤ) : ℚ) = derivation_finset_prod v := by
          show _ = Real.log (max 1 |(v : ℝ)|)
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_comm]
        refine ⟨by exact_mod_cast wed_100, ?_⟩
        rw [h_loc_19600]
        linarith
  · intro q hq
    have hqv := (hPs q).1 hq
    rw [hUo _ (eva_108 q hqv), h_loc_10913 _ (eva_108 q hqv)]
    exact ⟨(h_mem_1036 q hqv).1, (hloc q hq).1, (h_mem_1036 q hqv).2.2.2.1⟩
  · rw [h_arg_7999, h_arg_2141, h_arg_6230]
    refine ⟨h_integrable_69, h_arg_14354, h_loc_15040, fun i => ?_⟩
    have h_loc_19159 : group_action_of_lie_data.exi_112 = 1 := by rw [FramedExponentData.exi_112, ite_eq_right h_ne_zero_1]
    rw [h_arg_8536 i, h_loc_19159, Nat.cast_one]
    exact h_mem_1009 i
  · rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
    swap
    · intro q hq
      by_contra h_loc_17231
      apply hq
      have hqv : ¬ ((q : ℕ) : ℤ) ∣ v := fun h => h_loc_17231 ((hPs q).2 h)
      have hR := h_loc_17684 L (w q) q (hwq q).1
      have h0 : ∀ a, exists_invariant_of_bounded_degree (w q) q (x a) = 0 := fun a => by
        have hb := h_mem_1786 L (w q) q v (x a) (x (inv a)) (hwq q).1 wed_100 (hx a).1 (hx a).2.1 (hx (inv a)).2.1
        rw [padicValInt.eq_zero_of_not_dvd hqv] at hb
        simpa using hb
      have h1 : ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 := fun i =>
        ((hR.2.2 _ (hx0 _)).2).2 (h0 _)
      simp [h0, h1]
    have h_loc_16214 : group_action_of_lie_data.framed_exponent_bound_1 l c W = W := by rw [FramedExponentData.framed_exponent_bound_1, ite_eq_right h_ne_zero_1]
    rw [h_arg_7999, h_arg_2141, h_arg_6230, h_loc_16214]
    refine weighted_sum_comparison Ps _ _ (fun q => if (cls q).2.1 = 0 then 0 else (A : ℝ))
      (fun q => (padicValInt q v : ℝ)) _ _ _ _ _ _ _ _ _ _ _ _ ?_ hsum ?_ h_mem_40 ?_ h_loc_22080
    · intro q hq
      have hqv := (hPs q).1 hq
      rw [hUo _ (eva_108 q hqv), h_loc_10913 _ (eva_108 q hqv)]
      exact mul_le_mul_of_nonneg_right (hloc q hq).2
        (Real.log_nonneg (by exact_mod_cast q.2.one_lt.le))
    · have h_ne_zero_861 : 0 < A := by omega
      have h_loc_16502 := hCF v E A δ (Ps.filter fun q => (cls q).2.1 ≠ 0) wed_100 hE h_ne_zero_861 (by
        intro q hq
        rw [Finset.mem_filter]    at hq
        exact (h_mem_1036 q ((hPs q).1 hq.1)).2.2.2.2.1 hq.2)
      have e : ∑ q ∈ Ps, (if (cls q).2.1 = 0 then 0 else (A : ℝ)) * Real.log (q : ℕ) =
          A * ∑ q ∈ Ps.filter fun q => (cls q).2.1 ≠ 0, Real.log (q : ℕ) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : (cls q).2.1 = 0 <;> simp [h]
      rw [e]
      have h_le_3989 : (0 : ℝ) < A := by exact_mod_cast h_ne_zero_861
      have h_loc_21468 : (A : ℝ) ≠ 0 := h_le_3989.ne'
      have height_ratio_le : (A : ℝ) * (derivation_finset_prod v / A) = derivation_finset_prod v := by field_simp
      have hm := mul_le_mul_of_nonneg_left h_loc_16502 h_le_3989.le
      rw [mul_add, mul_add, height_ratio_le] at hm
      linarith
    · positivity

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness

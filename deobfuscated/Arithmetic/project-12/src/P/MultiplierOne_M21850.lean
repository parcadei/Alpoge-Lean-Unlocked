import P.SeparatingFormFamily_M29179

noncomputable section

namespace w_arith.distance_configuration_condition

open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1
open Equiv

namespace valued_field_condition_holds_2

theorem lto_106 {a b : Γ} (hb : b ≠ 0) (h : eta_100 a < eta_100 b) : a < b := by
  by_cases ha : a = 0
  · subst ha; exact zero_lt_iff.2 hb
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
    unfold eta_100 at h
    simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
    rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
    exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem value_ext_of_ne_zero {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : eta_100 a = eta_100 b) (h2 : sum_109 a = sum_109 b) :
    a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold eta_100 at h1
  unfold sum_109 at h2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 h2
  have h : ofLex (Multiplicative.toAdd x) = ofLex (Multiplicative.toAdd y) := Prod.ext h1 h2
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem sum_direction_orders_eq_zero {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (g : F) (h : ∀ d, 0 ≤ sum_109 (S.w d g)) (d : S.Dir) : sum_109 (S.w d g) = 0 := by
  have hsum := S.sum g
  rw [finsum_eq_sum_of_support_subset_of_finite _ (s := {d | sum_109 (S.w d g) ≠ 0})
    (fun x hx => hx) (S.fin g)] at hsum
  by_contra hd
  exact hd ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).1 hsum d (by simpa using hd))

theorem weight_add_eq_of_small_perturbation {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (d : S.Dir) {g e : F} (hg : g ≠ 0) (h : eta_100 (S.wei_121 e) < eta_100 (S.wei_121 g)) :
    S.w d (g + e) = S.w d g := by
  apply Valuation.map_eq_of_sub_lt
  rw [add_sub_cancel_left]
  apply lto_106 ((Valuation.ne_zero_iff _).2 hg)
  rw [S.size, S.size]
  exact h

theorem order_tuple_swap_pairs {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w (exi_116 u) = exi_116 (ordered_tuple_of_valuation_lt w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h3 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [ordered_tuple_of_valuation_lt, exi_116, h1, h3, Equiv.swap_apply_def]

theorem multiplier_one : eta_100 (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold eta_100
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem order_one_of_is_big_o : sum_109 (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold sum_109
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem fir_103 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : sum_109 a = sum_109 b) (h : a < b) :
    eta_100 a < eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold eta_100
  unfold sum_109 at h1
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact absurd h1 (ne_of_lt h)

theorem log_neg_of_lt_one {a : Γ} (ha : a ≠ 0) (ho : sum_109 a = 0) (h : a < 1) : eta_100 a < 0 := by
  have h' := fir_103 ha one_ne_zero (by rw [ho, order_one_of_is_big_o]) h
  rwa [multiplier_one] at h'

theorem exists_common_max_coordinate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ TranslatedFrame u S) :
    ∃ i, S.wei_121 (u i) = n746359 S.wei_121 u ∧ ∀ d, n746359 (S.w d) u = S.w d (u i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.wei_121 (u i))
  have hi' : S.wei_121 (u i) = n746359 S.wei_121 u := hi.symm
  refine ⟨i, hi', fun d => le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup (f :=
    fun i => S.w d (u i)) (Finset.mem_univ i))⟩
  have hui : S.wei_121 (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  by_cases hj : S.wei_121 (u j) = n746359 S.wei_121 u
  · simp only [TranslatedFrame, not_exists, not_and, not_forall, not_not] at hm
    obtain ⟨c, hc⟩ := hm i j hi'
    set q := u j / u i with hq
    have tangent_size_one_of_height_axioms : S.wei_121 q = 1 := by
      rw [hq, map_div₀, hj, ← hi', div_self hui]
    have hc1 : S.wei_121 (algebraMap K F c) = 1 := by
      rw [← tangent_size_one_of_height_axioms]; apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap, tangent_size_one_of_height_axioms]; exact hc
    have hdc : S.w d (algebraMap K F c) = 1 := by
      apply value_ext_of_ne_zero _ one_ne_zero
      · rw [S.size, hc1]
      · rw [S.const, order_one_of_is_big_o]
      · intro h0
        have := S.size d (algebraMap K F c)
        rw [h0, hc1, multiplier_one] at this
        rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
        exact zero_ne_one hc1
    have hdi_100 : S.w d q = 1 := by
      rw [← hdc]
      by_cases hqc : q - algebraMap K F c = 0
      · rw [sub_eq_zero.1 hqc]
      · apply Valuation.map_eq_of_sub_lt
        rw [Valuation.map_sub_swap]
        apply lto_106 (by rw [hdc]; exact one_ne_zero)
        rw [S.size, S.size, hc1, multiplier_one]
        have h0 := fir_103 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
          (by rw [S.sum_compl_eq_zero_1, order_one_of_is_big_o]) hc
        rw [Valuation.map_sub_swap]
        rwa [multiplier_one] at h0
    have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
    rw [this, map_mul, hdi_100, one_mul]
  · have hlt : S.wei_121 (u j) < S.wei_121 (u i) := by
      rw [hi']; exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.wei_121 (u i))
        (Finset.mem_univ j)) hj
    apply le_of_lt
    apply lto_106 ((Valuation.ne_zero_iff _).2 (hu i))
    rw [S.size, S.size]
    exact fir_103 ((Valuation.ne_zero_iff _).2 (hu j)) hui (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hlt

theorem order_antitone_of_equal_weight_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : eta_100 a = eta_100 b) (h : a ≤ b) :
    sum_109 b ≤ sum_109 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold eta_100 at h1
  unfold sum_109
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h1 ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd h1 (ne_of_lt h)
  · exact neg_le_neg h

theorem directional_value_eq_base {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {G : F} (hG : G ≠ 0)
    (h : ∀ d, S.w d G ≤ S.wei_121 G) (d : S.Dir) : S.w d G = S.wei_121 G := by
  have eva_108 : ∀ d, S.w d G ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hG
  have h0 : S.wei_121 G ≠ 0 := (Valuation.ne_zero_iff _).2 hG
  have finite_criterion_of_specialization : ∀ d, 0 ≤ sum_109 (S.w d G) := fun d => by
    have := order_antitone_of_equal_weight_1 (eva_108 d) h0 (S.size d G) (h d)
    rwa [S.sum_compl_eq_zero_1] at this
  exact value_ext_of_ne_zero (eva_108 d) h0 (S.size d G) (by rw [sum_direction_orders_eq_zero S G finite_criterion_of_specialization d, S.sum_compl_eq_zero_1])

theorem height_le_of_range_subset {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : n746359 w a ≤ n746359 w b := by
  unfold n746359
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨j, hj⟩ := h i
  rw [hj]
  exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ j)

theorem tuple_max_comp_two_perms {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ τ : Perm (Fin 4)) : n746359 w (u ∘ σ ∘ τ) = n746359 w u := by
  apply le_antisymm
  · exact height_le_of_range_subset w _ _ fun i => ⟨σ (τ i), rfl⟩
  · exact height_le_of_range_subset w _ _ fun i => ⟨τ.symm (σ.symm i), by simp⟩

theorem tuple_max_ordered_eq {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hb : b ∈ [u, exi_116 u]) :
    n746359 w (ordered_tuple_of_valuation_lt w b) = n746359 w u := by
  have hs : n746359 w (ordered_tuple_of_valuation_lt w b) = n746359 w b := tuple_max_comp_two_perms w b _ _
  rw [hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · rfl
  · apply le_antisymm
    · apply height_le_of_range_subset
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    · apply height_le_of_range_subset
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

theorem maximal_coordinate_direction_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ TranslatedFrame u S) {i j : Fin 4}
    (hi : S.wei_121 (u i) = n746359 S.wei_121 u) (hj : S.wei_121 (u j) = n746359 S.wei_121 u) (d : S.Dir) :
    S.w d (u j) = S.w d (u i) := by
  have hui : S.wei_121 (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  simp only [TranslatedFrame, not_exists, not_and, not_forall, not_not] at hm
  obtain ⟨c, hc⟩ := hm i j hi
  set q := u j / u i with hq
  have tangent_size_one_of_height_axioms : S.wei_121 q = 1 := by
    rw [hq, map_div₀, hj, ← hi, div_self hui]
  have hc1 : S.wei_121 (algebraMap K F c) = 1 := by
    rw [← tangent_size_one_of_height_axioms]; apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, tangent_size_one_of_height_axioms]; exact hc
  have hdc : S.w d (algebraMap K F c) = 1 := by
    apply value_ext_of_ne_zero _ one_ne_zero
    · rw [S.size, hc1]
    · rw [S.const, order_one_of_is_big_o]
    · intro h0
      have := S.size d (algebraMap K F c)
      rw [h0, hc1, multiplier_one] at this
      rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
      exact zero_ne_one hc1
  have hdi_100 : S.w d q = 1 := by
    rw [← hdc]
    by_cases hqc : q - algebraMap K F c = 0
    · rw [sub_eq_zero.1 hqc]
    · apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap]
      apply lto_106 (by rw [hdc]; exact one_ne_zero)
      rw [S.size, S.size, hc1, multiplier_one]
      have h0 := fir_103 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
        (by rw [S.sum_compl_eq_zero_1, order_one_of_is_big_o]) hc
      rw [Valuation.map_sub_swap]
      rwa [multiplier_one] at h0
  have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
  rw [this, map_mul, hdi_100, one_mul]

theorem directional_lt_of_base_lt_9 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.wei_121 x < S.wei_121 y) : S.w d x < S.w d y := by
  apply lto_106 ((Valuation.ne_zero_iff _).2 hy)
  rw [S.size, S.size]
  exact fir_103 ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h

theorem both_eq_of_add_lt {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hxy : w (x + y) < N) (h : w y = N ∨ w x = N) :
    w x = N ∧ w y = N := by
  by_contra eva_108
  have hd : w x ≠ w y := by
    intro heq
    rcases h with h | h
    · exact eva_108 ⟨heq.trans h, h⟩
    · exact eva_108 ⟨h, heq.symm.trans h⟩
  have hm := (Valuation.map_add_of_distinct_val _ hd) ▸ hxy
  rcases h with h | h
  · exact (lt_of_le_of_lt (le_max_right _ _) hm).ne h
  · exact (lt_of_le_of_lt (le_max_left _ _) hm).ne h

theorem frame_interpolation_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hY : value_group_condition_2 u S Θ) (hM : ¬ TranslatedFrame u S) {b : Fin 4 → F}
    (hb : b ∈ [u, exi_116 u]) (hmax : distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u) (d : S.Dir)
        (h3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u) :
    ordered_tuple_of_valuation_lt (S.w d) b = ordered_tuple_of_valuation_lt S.wei_121 b ∨ (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) = S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) ∧
      S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 1) < S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0) ∧
      ordered_tuple_of_valuation_lt (S.w d) b = ordered_tuple_of_valuation_lt S.wei_121 b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) := by
  have hnb : ∀ k, b k ≠ 0 := by
    intro k
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne k
    · rw [List.mem_singleton.1 h]; fin_cases k <;> simp [exi_116, hu.ne]
  have hei_103 : S.wei_121 (u 0 + u 1) < n746359 S.wei_121 u := hN.2.2.2.2.2.1.2.1
  have h_loc_24669 : S.wei_121 (b 3) = n746359 S.wei_121 u ∨ S.wei_121 (b 2) = n746359 S.wei_121 u := by
    unfold ordered_tuple_of_valuation_lt at h3
    by_cases h1 : S.wei_121 (b 1) < S.wei_121 (b 0) <;> by_cases h2 : S.wei_121 (b 3) < S.wei_121 (b 2) <;>
      simp [h1, h2, Equiv.swap_apply_def] at h3 <;> tauto
  have key : S.wei_121 (b 2) = S.wei_121 (b 3) ∧ S.w d (b 2) = S.w d (b 3) := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h] at h_loc_24669 ⊢
      have hsum : u 2 + u 3 = -(u 0 + u 1) := by
        have := hu.eq
        rw [Fin.sum_univ_four] at this
        linear_combination this
      obtain ⟨h2, h3⟩ := both_eq_of_add_lt S.wei_121
        (by rw [hsum, Valuation.map_neg]; exact hei_103) h_loc_24669
      exact ⟨h2.trans h3.symm, (maximal_coordinate_direction_bound S u hu.ne hM h2 h3 d).symm⟩
    · rw [List.mem_singleton.1 h] at h_loc_24669 ⊢
      have h_le_2177 : S.wei_121 (u 1) = n746359 S.wei_121 u ∨ S.wei_121 (u 0) = n746359 S.wei_121 u := h_loc_24669
      obtain ⟨h0, h1⟩ := both_eq_of_add_lt S.wei_121 hei_103 h_le_2177
      exact ⟨h0.trans h1.symm, (maximal_coordinate_direction_bound S u hu.ne hM h0 h1 d).symm⟩
  have nor_101 : ¬ S.wei_121 (b 3) < S.wei_121 (b 2) := by rw [key.1]; exact lt_irrefl _
  have has_deriv_at_linear_mul_difference : ¬ S.w d (b 3) < S.w d (b 2) := by rw [key.2]; exact lt_irrefl _
  by_cases hA : S.wei_121 (b 1) < S.wei_121 (b 0)
  · left
    unfold ordered_tuple_of_valuation_lt
    simp only [hA, directional_lt_of_base_lt_9 S d (hnb 1) (hnb 0) hA, nor_101, has_deriv_at_linear_mul_difference, ↓reduceIte]
  · by_cases hB : S.wei_121 (b 0) < S.wei_121 (b 1)
    · left
      unfold ordered_tuple_of_valuation_lt
      simp only [hA, lt_asymm (directional_lt_of_base_lt_9 S d (hnb 0) (hnb 1) hB), nor_101, has_deriv_at_linear_mul_difference, ↓reduceIte]
    · have h_exists_3 : S.wei_121 (b 0) = S.wei_121 (b 1) := le_antisymm (not_lt.1 hA) (not_lt.1 hB)
      by_cases h_le_1245 : S.w d (b 1) < S.w d (b 0)
      · right
        unfold ordered_tuple_of_valuation_lt
        simp only [hA, h_le_1245, nor_101, has_deriv_at_linear_mul_difference, ↓reduceIte, Equiv.Perm.coe_one, Function.comp_id,
          Function.comp_apply, id, and_true]
        exact h_exists_3
      · left
        unfold ordered_tuple_of_valuation_lt
        simp only [hA, h_le_1245, nor_101, has_deriv_at_linear_mul_difference, ↓reduceIte]

theorem directional_log_gap_estimate {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (d : S.Dir) (x Y pol_105 : F) (hx : x ≠ 0) (h_mem_1528 : pol_105 ≠ 0)
    (h : eta_100 (S.wei_121 (Y - pol_105)) < eta_100 (S.wei_121 pol_105)) : S.w d (x * Y ^ 4) = S.w d (x * pol_105 ^ 4) := by
  by_cases h0 : Y - pol_105 = 0
  · rw [sub_eq_zero.1 h0]
  have h_loc_17823 : S.wei_121 pol_105 ≠ 0 := (Valuation.ne_zero_iff _).2 h_mem_1528
  have hlt : S.wei_121 (Y - pol_105) < S.wei_121 pol_105 := lto_106 h_loc_17823 h
  have hY : S.wei_121 Y = S.wei_121 pol_105 := Valuation.map_eq_of_sub_lt _ hlt
  have h_mem_608 : S.wei_121 (Y ^ 3 + Y ^ 2 * pol_105 + Y * pol_105 ^ 2 + pol_105 ^ 3) ≤ S.wei_121 pol_105 ^ 3 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_ <;>
      simp only [map_mul, map_pow, hY] <;>
      first
        | exact le_rfl
        | exact le_of_eq (pow_succ _ 2).symm
        | exact le_of_eq (pow_succ' _ 2).symm
  have he : x * Y ^ 4 =
      x * pol_105 ^ 4 + x * ((Y - pol_105) * (Y ^ 3 + Y ^ 2 * pol_105 + Y * pol_105 ^ 2 + pol_105 ^ 3)) := by
    ring
  rw [he]
  have hg : x * pol_105 ^ 4 ≠ 0 := mul_ne_zero hx (pow_ne_zero 4 h_mem_1528)
  by_cases he0 : x * ((Y - pol_105) * (Y ^ 3 + Y ^ 2 * pol_105 + Y * pol_105 ^ 2 + pol_105 ^ 3)) = 0
  · rw [he0, add_zero]
  apply weight_add_eq_of_small_perturbation S d hg
  apply fir_103 ((Valuation.ne_zero_iff _).2 he0) ((Valuation.ne_zero_iff _).2 hg)
    (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
  rw [map_mul, map_mul, map_mul, map_pow]
  have hx0 : 0 < S.wei_121 x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  apply mul_lt_mul_of_pos_left _ hx0
  calc S.wei_121 (Y - pol_105) * S.wei_121 (Y ^ 3 + Y ^ 2 * pol_105 + Y * pol_105 ^ 2 + pol_105 ^ 3)
        ≤ S.wei_121 (Y - pol_105) * S.wei_121 pol_105 ^ 3 := by gcongr
    _ < S.wei_121 pol_105 * S.wei_121 pol_105 ^ 3 := mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.2 h_loc_17823) 3)
    _ = S.wei_121 pol_105 ^ 4 := (pow_succ' _ 3).symm


theorem ratio_multiplier_mul_eq_add {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold eta_100
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem weight_inv {a : Γ} (ha : a ≠ 0) : eta_100 a⁻¹ = -eta_100 a := by
  have h := ratio_multiplier_mul_eq_add ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, multiplier_one] at h
  linarith

theorem value_log_div {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a / b) = eta_100 a - eta_100 b := by
  rw [div_eq_mul_inv, ratio_multiplier_mul_eq_add ha (inv_ne_zero hb), weight_inv hb]
  ring

theorem first_coordinate_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [multiplier_one]
  | succ n ih =>
    rw [pow_succ, ratio_multiplier_mul_eq_add (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem second_coordinate_mul_eq_zero {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) : sum_109 (a * b) = 0 := by
  by_cases h0 : a = 0
  · rw [h0, zero_mul]; exact ha ▸ h0 ▸ rfl
  by_cases h1 : b = 0
  · rw [h1, mul_zero]; exact hb ▸ h1 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 h1
  rw [← WithZero.coe_mul]
  unfold sum_109 at ha hb ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha hb ⊢
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = 0
  linarith

theorem inv_order_zero {a : Γ} (ha : sum_109 a = 0) : sum_109 a⁻¹ = 0 := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]; exact ha ▸ h0 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  rw [← WithZero.coe_inv]
  unfold sum_109 at ha ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha ⊢
  show -(-(ofLex (Multiplicative.toAdd x)).2) = 0
  linarith

theorem order_div_eq_zero {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) : sum_109 (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact second_coordinate_mul_eq_zero ha (inv_order_zero hb)

theorem second_coordinate_pow_eq_zero {a : Γ} (ha : sum_109 a = 0) (n : ℕ) : sum_109 (a ^ n) = 0 := by
  induction n with
  | zero => simpa using order_one_of_is_big_o
  | succ n ih => rw [pow_succ]; exact second_coordinate_mul_eq_zero ih ha

theorem primary_value_mono {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_le_4113 : sum_109 a = 0) (h_loc_25128 : sum_109 b = 0) :
    a ≤ b ↔ eta_100 a ≤ eta_100 b := by
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · rw [h]
    · exact le_of_lt (fir_103 ha hb (h_le_4113.trans h_loc_25128.symm) h)
  · intro h
    by_contra h'
    have := fir_103 hb ha (h_loc_25128.trans h_le_4113.symm) (not_le.1 h')
    linarith

theorem lt_iff_weight_lt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_le_4113 : sum_109 a = 0) (h_loc_25128 : sum_109 b = 0) :
    a < b ↔ eta_100 a < eta_100 b := by
  rw [← not_le, ← not_le, primary_value_mono hb ha h_loc_25128 h_le_4113]

theorem derivation_expansion_shift {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (h_le_8259 δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) :
    derivation_expansion_with_integral_remainder D h_le_8259 a c - derivation_expansion_with_integral_remainder D δ0 a c =
      (h_le_8259 (is_term_binary_apply D a) - δ0 (is_term_binary_apply D a) - φ * D (is_term_binary_apply D a)) -
      (h_le_8259 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) *
        (D (is_term_binary_apply D a) / lam D a) +
      c * is_term_binary_apply D a * ((h_le_8259 (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (h_le_8259 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * is_term_binary_apply D a) := by
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have hT : D (a 0 / a 1) = is_term_binary_apply D a * lam D a * (a 0 / a 1) := by
    unfold is_term_binary_apply; rw [div_mul_cancel₀ _ hl]; unfold exists_integral_adjoint_separator; field_simp
  have hL : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    unfold lam exists_integral_adjoint_separator; field_simp
  unfold derivation_expansion_with_integral_remainder eval_to_adjoin sec_103 symbol
  rw [hT, hL]
  generalize D (is_term_binary_apply D a) = X at *
  generalize is_term_binary_apply D a = T at *
  generalize lam D a = l at *
  generalize a 0 / a 1 = g at *
  generalize a 1 / a 3 = h at *
  field_simp
  ring

theorem derivation_expansion_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (h_le_8259 δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (h3 : a 3 ≠ 0) (h2 : (2 : F) ≠ 0) (he : ∀ g, w (h_le_8259 g - δ0 g - φ * D g) ≤ w 2 * w g)
    (hc : w c ≤ 1) (ht : w (is_term_binary_apply D a) ≤ 1) :
    w (derivation_expansion_with_integral_remainder D h_le_8259 a c - derivation_expansion_with_integral_remainder D δ0 a c) ≤ w 2 * max (w (is_term_binary_apply D a)) (w (D (is_term_binary_apply D a) / lam D a)) := by
  by_cases hl : lam D a = 0
  · have hT : is_term_binary_apply D a = 0 := by unfold is_term_binary_apply; rw [hl, div_zero]
    have hd : derivation_expansion_with_integral_remainder D h_le_8259 a c - derivation_expansion_with_integral_remainder D δ0 a c = h_le_8259 0 - δ0 0 - φ * D 0 := by
      unfold derivation_expansion_with_integral_remainder; rw [hT, hl]; simp
    rw [hd]
    refine le_trans (he 0) ?_
    rw [map_zero, mul_zero]
    exact zero_le
  rw [derivation_expansion_shift D h_le_8259 δ0 φ c a h0 h1 h3 hl h2]
  have hE : ∀ g, g ≠ 0 → w ((h_le_8259 g - δ0 g - φ * D g) / g) ≤ w 2 := by
    intro g hg
    have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc w (h_le_8259 g - δ0 g - φ * D g) * (w g)⁻¹ ≤ w 2 * w g * (w g)⁻¹ :=
          mul_le_mul' (he g) le_rfl
      _ = w 2 := mul_inv_cancel_right₀ hw _
  have h_loc_13119 := hE _ (div_ne_zero h1 h3)
  have h_le_943 := hE _ (div_ne_zero h0 h1)
  set M := max (w (is_term_binary_apply D a)) (w (D (is_term_binary_apply D a) / lam D a)) with hM
  have h_le_1485 : w (is_term_binary_apply D a) ≤ M := le_max_left _ _
  have h_le_1633 : w (D (is_term_binary_apply D a) / lam D a) ≤ M := le_max_right _ _
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact le_trans (he _) (mul_le_mul' le_rfl h_le_1485)
    · rw [map_mul]; exact mul_le_mul' h_loc_13119 h_le_1633
  · have combine_arithmetic_bounds : w ((h_le_8259 (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (h_le_8259 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * is_term_binary_apply D a) ≤ w 2 := by
      apply Valuation.map_sub_le _ h_le_943
      rw [map_mul]
      calc _ ≤ w 2 * 1 := mul_le_mul' h_loc_13119 ht
        _ = w 2 := mul_one _
    rw [map_mul, map_mul]
    calc w c * w (is_term_binary_apply D a) * _ ≤ 1 * M * w 2 := mul_le_mul' (mul_le_mul' hc h_le_1485) combine_arithmetic_bounds
      _ = w 2 * M := by rw [one_mul, mul_comm]

theorem ordered_pair_le {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (ordered_tuple_of_valuation_lt w b 0) ≤ w (ordered_tuple_of_valuation_lt w b 1) := by
  unfold ordered_tuple_of_valuation_lt
  split_ifs with h1 h2 <;> simp [Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1

theorem ordered_tail_sum {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w b 2 + ordered_tuple_of_valuation_lt w b 3 = b 2 + b 3 := by
  unfold ordered_tuple_of_valuation_lt
  split_ifs <;> simp [Equiv.swap_apply_def] <;> ring

theorem valuation_pair_estimate_5 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hY : value_group_condition_2 u S Θ) (hM : ¬ TranslatedFrame u S) {b : Fin 4 → F}
    (hb : b ∈ [u, exi_116 u]) (hmax : distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u) (d : S.Dir)
        (h3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u) (hz : adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b))
    (ht : S.wei_121 (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b)) ≤ 1) (c : F) (hc : c = 0 ∨ c = 1 / 7) (eva_108 : derivation_expansion_with_integral_remainder D (S.δ d)
        (ordered_tuple_of_valuation_lt S.wei_121 b) c ≠ derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) c) :
    eta_100 (S.wei_121 (derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt S.wei_121 b) c - derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) c)) <
      eta_100 (S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
               (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then 1 / 7 else 0))) := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [exi_116, hu.ne]
  have hbs : S.wei_121 (b 2 + b 3) = S.wei_121 (u 0 + u 1) := by
    rcases List.mem_cons.1 hb with h | h
    · have h4 := hu.eq
      rw [Fin.sum_univ_four] at h4
      have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
      rw [h, this, Valuation.map_neg]
    · rw [List.mem_singleton.1 h]; simp [exi_116]
  have h_loc_1661 := ordered_tail_sum S.wei_121 b
  have hei_103 := ordered_pair_le S.wei_121 b
  have h_mem_1609 : n746359 S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) = S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) := (tuple_max_ordered_eq S.wei_121 u b hb).trans h3.symm
  obtain ⟨-, eval2_smul_of_is_homogeneous, hle_101, hle_122⟩ := hN.2.2.2.2.2.1
  have h_loc_4524 : GradedOperatorExpansion D S.wei_121 S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hle_101
    · rw [List.mem_singleton.1 h, order_tuple_swap_pairs]; exact hle_122
  have h_le_928 : S.wei_121 2 ^ 4 * Θ ^ 2 ≤ distinguished_value_2 D S.wei_121 S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) := by
    have := hY.1; rw [← hmax] at this; exact this
  have h_loc_18142 : four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) ≤ S.wei_121 2 ^ 4 * Θ ^ 2 := by rw [← hz]; exact int_109.1
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have exists_norm_reduction : S.wei_121 2 < 1 := by have := S.small; simpa using this
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hθ := hN.2.2.1
  have h_loc_96 := hN.2.2.2.1
  have h_loc_6551 := hN.2.2.2.2.1
  set a := ordered_tuple_of_valuation_lt S.wei_121 b with h_arg_1638
  have ha : ∀ i, a i ≠ 0 := fun i => hb' _
  obtain ⟨-, -, hc3, -, -⟩ := h_loc_4524 h_mem_1609.symm
  have h13 : S.wei_121 (a 1) ≤ S.wei_121 (a 3) := by
    rw [← h_mem_1609]; exact Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ 1)
  have h_le_4343 : S.wei_121 (a 2) = S.wei_121 (a 3) := by
    have hs : S.wei_121 (a 2 + a 3) < S.wei_121 (a 3) := by rw [h_loc_1661, hbs, h3]; exact eval2_smul_of_is_homogeneous
    have he : a 2 = (a 2 + a 3) - a 3 := by ring
    conv_lhs => rw [he]
    exact Valuation.map_sub_eq_of_lt_right _ hs
  have h_loc_199 : S.wei_121 (3 : F) = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]; exact Valuation.map_one_add_of_lt _ exists_norm_reduction
  have h_loc_12294 : S.wei_121 (7 : F) = 1 := by
    rw [show (7 : F) = 1 + 2 * 3 by norm_num]
    apply Valuation.map_one_add_of_lt
    rw [map_mul, h_loc_199, mul_one]; exact exists_norm_reduction
  have h_loc_8932 : S.wei_121 c ≤ 1 := by
    rcases hc with h | h <;> rw [h]
    · simp
    · rw [map_div₀, map_one, h_loc_12294, div_one]
  have he : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := hφ
  have hB := derivation_expansion_error_bound D S.wei_121 (S.δ d) S.δ0 φ c a (ha 0) (ha 1) (ha 3) h_loc_7101 he h_loc_8932 ht
  set c' : F := if S.wei_121 (a 0) < S.wei_121 (a 1) then 1 / 7 else 1 with hc'
  have h_le_322 : S.wei_121 c' ≤ 1 := by
    rw [hc']; split_ifs
    · rw [map_div₀, map_one, h_loc_12294, div_one]
    · rw [map_one]
  have hQ : S.wei_121 (D (is_term_binary_apply D a) / lam D a) ≤ max (S.wei_121 (local_parameter D a c')) (S.wei_121 (is_term_binary_apply D a)) := by
    have hq : D (is_term_binary_apply D a) / lam D a = local_parameter D a c' - is_term_binary_apply D a - c' * is_term_binary_apply D a ^ 2 := by unfold local_parameter; ring
    rw [hq]
    apply Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_max_left _ _) (le_max_right _ _))
    rw [map_mul, map_pow, pow_two]
    calc S.wei_121 c' * (S.wei_121 (is_term_binary_apply D a) * S.wei_121 (is_term_binary_apply D a)) ≤ 1 * (S.wei_121 (is_term_binary_apply D a) * 1) :=
          mul_le_mul' h_le_322 (mul_le_mul' le_rfl ht)
      _ = S.wei_121 (is_term_binary_apply D a) := by rw [one_mul, mul_one]
      _ ≤ _ := le_max_right _ _

  set c0 : F := if S.wei_121 (a 0) < S.wei_121 (a 1) then 1 / 7 else 0 with hc0
  have h_le_5252 : S.wei_121 2 ^ 4 * Θ ^ 2 ≤
      S.wei_121 (a 0) * S.wei_121 (a 1) * S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a c0) ^ 4 / S.wei_121 (a 3) ^ 2 := by
    have := h_le_928; unfold distinguished_value_2 at this; rw [h_mem_1609, map_mul, map_mul, map_pow] at this; exact this
  have h_ne_zero_524 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_7101
  have hwa : ∀ i, S.wei_121 (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (ha i)
  have h_ne_zero_551 : derivation_expansion_with_integral_remainder D S.δ0 a c0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow (by norm_num), mul_zero, zero_div] at h_le_5252
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_524) (pow_ne_zero _ hθ) (le_antisymm h_le_5252 zero_le)
  have hwy : S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a c0) ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_551
  have h_loc_7352 := (primary_value_mono (by simp [h_ne_zero_524, hθ]) (by simp [hwa, hwy])
    (second_coordinate_mul_eq_zero (second_coordinate_pow_eq_zero (S.sum_compl_eq_zero_1 _) _) (second_coordinate_pow_eq_zero h_loc_96 _))
    (order_div_eq_zero (second_coordinate_mul_eq_zero (second_coordinate_mul_eq_zero (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _))
      (second_coordinate_pow_eq_zero (S.sum_compl_eq_zero_1 _) _)) (second_coordinate_pow_eq_zero (S.sum_compl_eq_zero_1 _) _))).1 h_le_5252
  rw [ratio_multiplier_mul_eq_add (pow_ne_zero _ h_ne_zero_524) (pow_ne_zero _ hθ), first_coordinate_pow h_ne_zero_524,
    first_coordinate_pow hθ, value_log_div (by simp [hwa, hwy]) (pow_ne_zero _ (hwa 3)),
    ratio_multiplier_mul_eq_add (by simp [hwa]) (pow_ne_zero _ hwy), ratio_multiplier_mul_eq_add (hwa 0) (hwa 1),
    first_coordinate_pow hwy, first_coordinate_pow (hwa 3)] at h_loc_7352
  have height_pair_one : eta_100 (S.wei_121 2) < 0 := by
    have := (lt_iff_weight_lt h_ne_zero_524 one_ne_zero (S.sum_compl_eq_zero_1 _) order_one_of_is_big_o).1 exists_norm_reduction
    rwa [multiplier_one] at this
  have h_loc_9489 : eta_100 Θ < 0 := log_neg_of_lt_one hθ h_loc_96 h_loc_6551
  have h_le_8354 : eta_100 (S.wei_121 (a 0)) ≤ eta_100 (S.wei_121 (a 1)) :=
    (primary_value_mono (hwa 0) (hwa 1) (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _)).1 hei_103
  have h_le_3046 : eta_100 (S.wei_121 (a 1)) ≤ eta_100 (S.wei_121 (a 3)) :=
    (primary_value_mono (hwa 1) (hwa 3) (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _)).1 h13
  have hK2 : S.wei_121 2 * S.wei_121 (local_parameter D a c') < S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a c0) := by
    by_cases h_loc_8439 : local_parameter D a c' = 0
    · rw [h_loc_8439, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwz : S.wei_121 (local_parameter D a c') ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_8439
    have hZ' : S.wei_121 (a 0) * S.wei_121 (a 1) * S.wei_121 (a 3) * S.wei_121 (local_parameter D a c') ^ 4 / S.wei_121 (a 3) ^ 3 ≤
        S.wei_121 2 ^ 4 * Θ ^ 2 := by
      have := h_loc_18142; unfold four_tuple_coordinates at this
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, h_le_4343] at this
      exact this
    have h_loc_15986 := (primary_value_mono (by simp [hwa, hwz])
      (mul_ne_zero (pow_ne_zero _ h_ne_zero_524) (pow_ne_zero _ hθ))
      (order_div_eq_zero (second_coordinate_mul_eq_zero (second_coordinate_mul_eq_zero (second_coordinate_mul_eq_zero (S.sum_compl_eq_zero_1 _)
        (S.sum_compl_eq_zero_1 _)) (S.sum_compl_eq_zero_1 _)) (second_coordinate_pow_eq_zero (S.sum_compl_eq_zero_1 _) _)) (second_coordinate_pow_eq_zero (S.sum_compl_eq_zero_1 _) _))
      (second_coordinate_mul_eq_zero (second_coordinate_pow_eq_zero (S.sum_compl_eq_zero_1 _) _)
        (second_coordinate_pow_eq_zero h_loc_96 _))).1 hZ'
    rw [value_log_div (by simp [hwa, hwz]) (pow_ne_zero _ (hwa 3)),
      ratio_multiplier_mul_eq_add (by simp [hwa]) (pow_ne_zero _ hwz),
      ratio_multiplier_mul_eq_add (by simp [hwa]) (hwa 3), ratio_multiplier_mul_eq_add (hwa 0) (hwa 1),
      first_coordinate_pow hwz, first_coordinate_pow (hwa 3),
      ratio_multiplier_mul_eq_add (pow_ne_zero _ h_ne_zero_524) (pow_ne_zero _ hθ),
      first_coordinate_pow h_ne_zero_524, first_coordinate_pow hθ] at h_loc_15986
    rw [lt_iff_weight_lt (mul_ne_zero h_ne_zero_524 hwz) hwy (second_coordinate_mul_eq_zero (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _))
      (S.sum_compl_eq_zero_1 _), ratio_multiplier_mul_eq_add h_ne_zero_524 hwz]
    push_cast at h_loc_7352 h_loc_15986
    nlinarith
  have hK1 : S.wei_121 2 * S.wei_121 (is_term_binary_apply D a) < S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a c0) := by
    by_cases exc_101 : is_term_binary_apply D a = 0
    · rw [exc_101, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwt : S.wei_121 (is_term_binary_apply D a) ≠ 0 := (Valuation.ne_zero_iff _).2 exc_101
    have adj_101 : eta_100 (S.wei_121 (is_term_binary_apply D a)) ≤ 0 := by
      have := (primary_value_mono hwt one_ne_zero (S.sum_compl_eq_zero_1 _) order_one_of_is_big_o).1 ht
      rwa [multiplier_one] at this
    rw [map_mul, map_div₀, map_pow, map_div₀] at hc3
    have hL : eta_100 (S.wei_121 (a 0) / S.wei_121 (a 1) * S.wei_121 (is_term_binary_apply D a) ^ 7) =
        eta_100 (S.wei_121 (a 0)) - eta_100 (S.wei_121 (a 1)) + 7 * eta_100 (S.wei_121 (is_term_binary_apply D a)) := by
      rw [ratio_multiplier_mul_eq_add (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt),
        value_log_div (hwa 0) (hwa 1), first_coordinate_pow hwt]
      push_cast; ring
    have h_loc_14323 : sum_109 (S.wei_121 (a 0) / S.wei_121 (a 1) * S.wei_121 (is_term_binary_apply D a) ^ 7) = 0 :=
      second_coordinate_mul_eq_zero (order_div_eq_zero (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _)) (second_coordinate_pow_eq_zero (S.sum_compl_eq_zero_1 _) _)
    have four_mul_sq_le_size : S.wei_121 (a 0) / S.wei_121 (a 1) * S.wei_121 (is_term_binary_apply D a) ^ 7 ≠ 0 :=
      mul_ne_zero (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt)
    have h_mem_2233 : eta_100 (S.wei_121 (a 0)) - eta_100 (S.wei_121 (a 1)) + 7 * eta_100 (S.wei_121 (is_term_binary_apply D a)) ≤
        7 * eta_100 (S.wei_121 2) + 4 * eta_100 Θ - 3 * (eta_100 (S.wei_121 (a 1)) - eta_100 (S.wei_121 (a 3))) ∨
        eta_100 (S.wei_121 (a 0)) - eta_100 (S.wei_121 (a 1)) + 7 * eta_100 (S.wei_121 (is_term_binary_apply D a)) ≤ 7 * eta_100 Θ := by
      rcases le_max_iff.1 hc3 with h | h
      · left
        have hx : S.wei_121 (a 1) / S.wei_121 (a 3) ≠ 0 := div_ne_zero (hwa 1) (hwa 3)
        have hr : S.wei_121 2 ^ 7 * Θ ^ 4 / (S.wei_121 (a 1) / S.wei_121 (a 3)) ^ 3 ≠ 0 :=
          div_ne_zero (mul_ne_zero (pow_ne_zero _ h_ne_zero_524) (pow_ne_zero _ hθ)) (pow_ne_zero _ hx)
        have hg := (primary_value_mono four_mul_sq_le_size hr h_loc_14323 (order_div_eq_zero (second_coordinate_mul_eq_zero
          (second_coordinate_pow_eq_zero (S.sum_compl_eq_zero_1 _) _) (second_coordinate_pow_eq_zero h_loc_96 _))
          (second_coordinate_pow_eq_zero (order_div_eq_zero (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _)) _))).1 h
        rw [hL, value_log_div (mul_ne_zero (pow_ne_zero _ h_ne_zero_524) (pow_ne_zero _ hθ))
          (pow_ne_zero _ hx), ratio_multiplier_mul_eq_add (pow_ne_zero _ h_ne_zero_524) (pow_ne_zero _ hθ),
          first_coordinate_pow h_ne_zero_524, first_coordinate_pow hθ, first_coordinate_pow hx,
          value_log_div (hwa 1) (hwa 3)] at hg
        push_cast at hg
        linarith
      · right
        have hg := (primary_value_mono four_mul_sq_le_size (pow_ne_zero _ hθ) h_loc_14323 (second_coordinate_pow_eq_zero h_loc_96 _)).1 h
        rw [hL, first_coordinate_pow hθ] at hg
        push_cast at hg
        linarith
    rw [lt_iff_weight_lt (mul_ne_zero h_ne_zero_524 hwt) hwy (second_coordinate_mul_eq_zero (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _))
      (S.sum_compl_eq_zero_1 _), ratio_multiplier_mul_eq_add h_ne_zero_524 hwt]
    push_cast at h_loc_7352
    rcases h_mem_2233 with h | h <;> nlinarith
  have hlt : ∀ x, x ≤ max (S.wei_121 (local_parameter D a c')) (S.wei_121 (is_term_binary_apply D a)) →
      S.wei_121 2 * x < S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a c0) := fun x hx => by
    rcases le_max_iff.1 hx with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK2
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK1
  have hdiff := lt_of_le_of_lt hB (hlt _ (max_le (le_max_right _ _) hQ))
  exact fir_103 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 eva_108)) hwy
    (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hdiff

theorem frame_variant_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) {b : Fin 4 → F} (hb : b ∈ [u, exi_116 u]) :
    ∀ j, b j ≠ 0 := by
  rcases List.mem_cons.1 hb with h | h
  · rw [h]; exact hu.ne
  · rw [List.mem_singleton.1 h]
    intro j
    fin_cases j <;> simp [exi_116, hu.ne]

theorem frame_interpolation_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hY : value_group_condition_2 u S Θ) (hM : ¬ TranslatedFrame u S) {b : Fin 4 → F}
    (hb : b ∈ [u, exi_116 u]) (hmax : distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u) (d : S.Dir)
        (h3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u) (hz : adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b))
    (hs : ordered_tuple_of_valuation_lt (S.w d) b = ordered_tuple_of_valuation_lt S.wei_121 b)
        (hc : (S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 1) ↔ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b
        1)))
    (ht : S.wei_121 (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b)) ≤ 1) :
    S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 * ordered_tuple_of_valuation_lt (S.w d) b 1 * derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b)
      (if S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0) < S.w d (ordered_tuple_of_valuation_lt (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then 1 / 7 else 0) ^ 4) := by
  have hB : ∀ j, ordered_tuple_of_valuation_lt S.wei_121 b j ≠ 0 := fun j => by unfold ordered_tuple_of_valuation_lt; exact frame_variant_ne_zero hu hb _
  rw [hs]
  have hif : (if S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 1) then (1 / 7 : F) else 0) =
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then (1 / 7 : F) else 0) := by
    exact if_congr hc rfl rfl
  rw [hif]
  have hc' : (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then (1 / 7 : F) else 0) = 0 ∨
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then (1 / 7 : F) else 0) = 1 / 7 := by
    split_ifs <;> simp
  by_cases h_ne_zero_207 : derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt S.wei_121 b)
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then (1 / 7 : F) else 0) =
      derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then (1 / 7 : F) else 0)
  · rw [h_ne_zero_207]
  have hD := valuation_pair_estimate_5 hu S hN int_109 hY hM hb hmax d h3 hz ht _ hc' h_ne_zero_207
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_mem_1528 : derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then (1 / 7 : F) else 0) ≠ 0 := by
    intro h0
    have h1 := hY.1
    rw [← hmax] at h1
    unfold distinguished_group_element distinguished_value_2 at h1
    rw [h0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero,
      zero_div] at h1
    have h2 : S.wei_121 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 h_loc_7101)) (pow_ne_zero _ hN.2.2.1)
    exact h2 (le_antisymm h1 zero_le)
  exact directional_log_gap_estimate S d _ _ _ (mul_ne_zero (hB 0) (hB 1)) h_mem_1528 hD

theorem primary_value_mul {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold eta_100
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem first_coordinate_pow_of_ne_zero {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [multiplier_one]
  | succ n ih =>
    rw [pow_succ, primary_value_mul (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem weight_div {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a / b) = eta_100 a - eta_100 b := by
  have h := primary_value_mul (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem log_value_mono_3 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  by_contra h'
  exact absurd h (not_le.2 (lto_106 ha (not_le.1 h')))

theorem ordered_coordinate_ne_zero {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hu : ∀ i, u i ≠ 0) (hb : b ∈ [u, exi_116 u]) (i : Fin 4) : ordered_tuple_of_valuation_lt w b i ≠ 0 := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [exi_116, hu]
  unfold ordered_tuple_of_valuation_lt
  simp only [Function.comp_apply]
  exact hb' _

theorem ordered_first_le_second {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (ordered_tuple_of_valuation_lt w b 0) ≤ w (ordered_tuple_of_valuation_lt w b 1) := by
  unfold ordered_tuple_of_valuation_lt
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [h1, h3, Equiv.swap_apply_def]
  all_goals first | exact le_of_lt h1 | exact not_lt.1 h1

theorem valuation_seven_of_two_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have h3 : w 3 = 1 := by
    have h : (3 : F) = 1 + 2 := by norm_num
    rw [h]; exact Valuation.map_one_add_of_lt w h2
  have abv_100 : w 6 < 1 := by
    have h : (6 : F) = 2 * 3 := by norm_num
    rw [h, map_mul, h3, mul_one]; exact h2
  have h : (7 : F) = 1 + 6 := by norm_num
  rw [h]; exact Valuation.map_one_add_of_lt w abv_100


theorem frame_interpolation_relation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hY : value_group_condition_2 u S Θ) (hM : ¬ TranslatedFrame u S) {b : Fin 4 → F}
    (hb : b ∈ [u, exi_116 u]) (hmax : distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u) (d : S.Dir)
        (h3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u) (hz : adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b))
    (hs : ordered_tuple_of_valuation_lt (S.w d) b = ordered_tuple_of_valuation_lt S.wei_121 b)
        (hc : ¬ (S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 1) ↔ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121
        b 1))) :
    S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 * ordered_tuple_of_valuation_lt (S.w d) b 1 * derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b)
      (if S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0) < S.w d (ordered_tuple_of_valuation_lt (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then 1 / 7 else 0) ^ 4) := by
  have eva_108 : ∀ i, ordered_tuple_of_valuation_lt S.wei_121 b i ≠ 0 := ordered_coordinate_ne_zero S.wei_121 hu.ne hb
  have wed_100 : ∀ i, S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (eva_108 i)
  have h_le_5681 := ordered_first_le_second S.wei_121 b
  have h_exists_3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) = S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) := by
    by_contra h
    have hlt := lt_of_le_of_ne h_le_5681 h
    have h_lt_486 : S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 1) := by
      apply lto_106 ((Valuation.ne_zero_iff _).2 (eva_108 1))
      rw [S.size, S.size]
      exact fir_103 (wed_100 0) (wed_100 1) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hlt
    exact hc ⟨fun _ => hlt, fun _ => h_lt_486⟩
  have form_nonneg_of_mem : ¬ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) := by rw [h_exists_3]; exact lt_irrefl _
  have h_lt_486 : S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 1) := by
    by_contra h
    exact hc ⟨fun h' => absurd h' h, fun h' => absurd h' form_nonneg_of_mem⟩
  rw [hs, ite_eq_left h_lt_486, ite_eq_right form_nonneg_of_mem]
  have hnA : n746359 S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) = n746359 S.wei_121 u := tuple_max_ordered_eq S.wei_121 u b hb
  have h_le_6051 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) := by rw [hnA]; exact h3
  have h_loc_4524 : GradedOperatorExpansion D S.wei_121 S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) Θ := by
    have h_ne_79 := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact h_ne_79.2.2.1
    · rw [List.mem_singleton.1 h, order_tuple_swap_pairs]; exact h_ne_79.2.2.2
  obtain ⟨hc1, -, hc3, hlo_110, -⟩ := h_loc_4524 h_le_6051
  have field_condition_of_dehomogenization_1 : S.wei_121 2 ^ 4 * Θ ^ 2 ≤
      S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0 ^ 4) /
        n746359 S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) ^ 2 := by
    have h := hY.1
    rw [← hmax] at h
    unfold distinguished_group_element distinguished_value_2 at h
    rwa [ite_eq_right form_nonneg_of_mem] at h
  have h2 : S.wei_121 2 < 1 := by
    have h := S.small
    simpa using h
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_le_6587 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_7101
  have hΘ : Θ ≠ 0 := hN.2.2.1
  have h7 : S.wei_121 7 = 1 := valuation_seven_of_two_lt_one S.wei_121 h2
  have h_mem_1528 : derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0 ≠ 0 := by
    intro h0
    have h_loc_23187 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0 ^ 4) /
        n746359 S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) ^ 2 = 0 := by
      rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div]
    rw [h_loc_23187] at field_condition_of_dehomogenization_1
    exact mul_ne_zero (pow_ne_zero _ h_le_6587) (pow_ne_zero _ hΘ) (le_antisymm field_condition_of_dehomogenization_1 zero_le)
  have h_ne_zero_337 : S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0) ≠ 0 := (Valuation.ne_zero_iff _).2 h_mem_1528
  have hr1 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0 / ordered_tuple_of_valuation_lt S.wei_121 b 1) = 1 := by rw [map_div₀, h_exists_3, div_self (wed_100 1)]
  have hx0 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1 / ordered_tuple_of_valuation_lt S.wei_121 b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (eva_108 1) (eva_108 3))
  have h_lt_1006 : eta_100 (S.wei_121 2) < 0 := by
    have h := fir_103 h_le_6587 one_ne_zero (by rw [S.sum_compl_eq_zero_1, order_one_of_is_big_o]) h2
    rwa [multiplier_one] at h
  have h_lt_111 : eta_100 Θ < 0 := log_neg_of_lt_one hΘ hN.2.2.2.1 hN.2.2.2.2.1
  have h_le_1472 : eta_100 Θ ≤ eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1 / ordered_tuple_of_valuation_lt S.wei_121 b 3)) := log_value_mono_3 hΘ hc1
  have matrix_height_and_paired_bounds : eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1 / ordered_tuple_of_valuation_lt S.wei_121 b 3)) =
      eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1)) - eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3)) := by
    rw [map_div₀, weight_div (wed_100 1) (wed_100 3)]
  have average_norm_continuous_polynomial_condition : eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1)) ≤ eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3)) := by
    apply log_value_mono_3 (wed_100 1)
    rw [h_le_6051]
    exact Finset.le_sup (f := fun i => S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b i)) (Finset.mem_univ 1)
  have h_loc_13696 : eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0)) = eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1)) := by rw [h_exists_3]
  have NondegenerateAdjointRepresentation : 4 * eta_100 (S.wei_121 2) + 2 * eta_100 Θ ≤ eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0)) + eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1)) +
      4 * eta_100 (S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0)) - 2 * eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3)) := by
    rw [← h_le_6051, map_mul, map_mul, map_pow] at field_condition_of_dehomogenization_1
    have L := log_value_mono_3 (mul_ne_zero (pow_ne_zero 4 h_le_6587) (pow_ne_zero 2 hΘ)) field_condition_of_dehomogenization_1
    rw [primary_value_mul (pow_ne_zero 4 h_le_6587) (pow_ne_zero 2 hΘ), first_coordinate_pow_of_ne_zero h_le_6587,
      first_coordinate_pow_of_ne_zero hΘ, weight_div (mul_ne_zero (mul_ne_zero (wed_100 0) (wed_100 1))
      (pow_ne_zero 4 h_ne_zero_337)) (pow_ne_zero 2 (wed_100 3)), primary_value_mul (mul_ne_zero (wed_100 0) (wed_100 1))
      (pow_ne_zero 4 h_ne_zero_337), primary_value_mul (wed_100 0) (wed_100 1), first_coordinate_pow_of_ne_zero h_ne_zero_337,
      first_coordinate_pow_of_ne_zero (wed_100 3)] at L
    push_cast at L
    linarith
  rw [map_mul, hr1, one_mul, map_pow] at hc3
  rw [map_mul, map_pow, hr1, one_pow, one_mul, map_pow] at hlo_110
  have Lt : is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b) ≠ 0 →
      2 * eta_100 (S.wei_121 (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b))) + eta_100 (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1 / ordered_tuple_of_valuation_lt S.wei_121 b 3)) < eta_100 Θ ∧
      eta_100 (S.wei_121 (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b))) < 0 := by
    intro hT
    have hT' : S.wei_121 (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    rcases le_max_iff.1 hc3 with h | h
    · have L := log_value_mono_3 (pow_ne_zero 7 hT') h
      rw [first_coordinate_pow_of_ne_zero hT', weight_div (mul_ne_zero (pow_ne_zero _ h_le_6587)
        (pow_ne_zero _ hΘ)) (pow_ne_zero _ hx0), primary_value_mul (pow_ne_zero _ h_le_6587)
        (pow_ne_zero _ hΘ), first_coordinate_pow_of_ne_zero h_le_6587, first_coordinate_pow_of_ne_zero hΘ,
        first_coordinate_pow_of_ne_zero hx0] at L
      push_cast at L
      constructor <;> linarith
    · have L := log_value_mono_3 (pow_ne_zero 7 hT') h
      rw [first_coordinate_pow_of_ne_zero hT', first_coordinate_pow_of_ne_zero hΘ] at L
      push_cast at L
      constructor <;> linarith
  have ht : S.wei_121 (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b)) ≤ 1 := by
    by_cases hT : is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b) = 0
    · rw [hT, map_zero]; exact zero_le
    apply le_of_lt
    apply lto_106 one_ne_zero
    rw [multiplier_one]
    exact (Lt hT).2
  have hX2 : S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7) - derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0) <
      S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0) := by
    have he : derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7) - derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0 =
        2 / 7 * (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b) * eval_to_adjoin D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)) := by
      unfold derivation_expansion_with_integral_remainder; ring
    rw [he]
    by_cases hT : is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b) = 0
    · rw [hT, zero_mul, mul_zero, map_zero]; exact zero_lt_iff.2 h_ne_zero_337
    by_cases blo_104 : eval_to_adjoin D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) = 0
    · rw [blo_104, mul_zero, mul_zero, map_zero]; exact zero_lt_iff.2 h_ne_zero_337
    have hT' : S.wei_121 (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    have hJ' : S.wei_121 (eval_to_adjoin D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 blo_104
    have h_le_3440 : eta_100 (S.wei_121 (eval_to_adjoin D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b))) ≤ 0 := by
      rcases le_max_iff.1 hlo_110 with h | h
      · have L := log_value_mono_3 (pow_ne_zero 14 hJ') h
        rw [first_coordinate_pow_of_ne_zero hJ', first_coordinate_pow_of_ne_zero h_le_6587] at L
        push_cast at L
        linarith
      · have L := log_value_mono_3 (pow_ne_zero 14 hJ') h
        rw [first_coordinate_pow_of_ne_zero hJ', multiplier_one] at L
        push_cast at L
        linarith
    have h_loc_14733 := (Lt hT).1
    apply lto_106 h_ne_zero_337
    rw [map_mul, map_div₀, h7, div_one, map_mul, primary_value_mul h_le_6587 (mul_ne_zero hT' hJ'),
      primary_value_mul hT' hJ']
    linarith
  have hD := fun h_ne_zero_207 => valuation_pair_estimate_5 hu S hN int_109 hY hM hb hmax d h3 hz ht (1 / 7) (Or.inr rfl) h_ne_zero_207
  rw [ite_eq_right form_nonneg_of_mem] at hD
  have hX1 : S.wei_121 (derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7) - derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7)) <
      S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0) := by
    by_cases h_ne_zero_207 : derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7) = derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7)
    · rw [h_ne_zero_207, sub_self, map_zero]; exact zero_lt_iff.2 h_ne_zero_337
    · exact lto_106 h_ne_zero_337 (hD h_ne_zero_207)
  by_cases h_loc_7458 : derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7) - derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0 = 0
  · rw [sub_eq_zero.1 h_loc_7458]
  have hsum : derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7) - derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0 =
      (derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7) - derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7)) +
      (derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7) - derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0) := by ring
  have hlt : S.wei_121 (derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt S.wei_121 b) (1 / 7) - derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0) <
      S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0) := by
    rw [hsum]
    exact Valuation.map_add_lt _ hX1 hX2
  exact directional_log_gap_estimate S d _ _ _ (mul_ne_zero (eva_108 0) (eva_108 1)) h_mem_1528
    (fir_103 ((Valuation.ne_zero_iff _).2 h_loc_7458) h_ne_zero_337 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hlt)

theorem lex_first_mul_of_ne_zero {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold eta_100
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem weight_inv_eq_neg {a : Γ} (ha : a ≠ 0) : eta_100 a⁻¹ = -eta_100 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold eta_100
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem real_coord_div {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a / b) = eta_100 a - eta_100 b := by
  rw [div_eq_mul_inv, lex_first_mul_of_ne_zero ha (inv_ne_zero hb), weight_inv_eq_neg hb, sub_eq_add_neg]

theorem value_log_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [multiplier_one]
  | succ n ih =>
    rw [pow_succ, lex_first_mul_of_ne_zero (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem log_projection_monotone {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  have hb : b ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 ha) h).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold eta_100
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem lambda_swap_first {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0)
    (ht : 1 + is_term_binary_apply D a ≠ 0) :
    lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + is_term_binary_apply D a) ∧
    is_term_binary_apply D (a ∘ swap (0 : Fin 4) 1) = -is_term_binary_apply D a / (1 + is_term_binary_apply D a) ∧
    D (is_term_binary_apply D (a ∘ swap (0 : Fin 4) 1)) = -D (is_term_binary_apply D a) / (1 + is_term_binary_apply D a) ^ 2 := by
  have h_loc_17854 : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    simp only [lam, exists_integral_adjoint_separator]; field_simp
  have h_loc_2606 : D (a 0 / a 1) = is_term_binary_apply D a * lam D a * (a 0 / a 1) := by
    simp only [is_term_binary_apply, exists_integral_adjoint_separator]; field_simp
  have e1 : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 = a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have e0 : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by
    simp
  have hl' : lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + is_term_binary_apply D a) := by
    rw [show lam D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 1 /
      (a ∘ swap (0 : Fin 4) 1) 3) / ((a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3)
      from rfl, e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_loc_17854, h_loc_2606]
    field_simp
  have ht' : is_term_binary_apply D (a ∘ swap (0 : Fin 4) 1) = -is_term_binary_apply D a / (1 + is_term_binary_apply D a) := by
    rw [show is_term_binary_apply D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 0 /
      (a ∘ swap (0 : Fin 4) 1) 1) / ((a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1) /
      lam D (a ∘ swap (0 : Fin 4) 1) from rfl, e0, hl', Derivation.leibniz_inv, smul_eq_mul, h_loc_2606]
    field_simp
  refine ⟨hl', ht', ?_⟩
  rw [ht', neg_div, map_neg, Derivation.leibniz_div, map_add, Derivation.map_one_eq_zero,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem derivation_perturbation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hε : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (h0 : c 0 ≠ 0)
    (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) (hl : lam D c ≠ 0) (h2 : (2 : F) ≠ 0) (k : F) (hk : w k ≤ 1)
    (ht : w (is_term_binary_apply D c) ≤ 1) :
    w (derivation_expansion_with_integral_remainder D δ' c k - derivation_expansion_with_integral_remainder D δ c k) ≤ w 2 * max (w (is_term_binary_apply D c)) (w (D (is_term_binary_apply D c) / lam D c)) := by
  obtain ⟨e, he, hb⟩ : ∃ e : F → F, (∀ y, δ' y = δ y + φ * D y + e y) ∧
      ∀ y, w (e y) ≤ w 2 * w y :=
    ⟨fun y => δ' y - δ y - φ * D y, fun y => by ring, hε⟩
  have h_loc_17854 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    simp only [lam, exists_integral_adjoint_separator]; field_simp
  have h_loc_2606 : D (c 0 / c 1) = is_term_binary_apply D c * lam D c * (c 0 / c 1) := by
    simp only [is_term_binary_apply, exists_integral_adjoint_separator]; field_simp
  have hg : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : derivation_expansion_with_integral_remainder D δ' c k - derivation_expansion_with_integral_remainder D δ c k = e (is_term_binary_apply D c) - e (c 1 / c 3) / (c 1 / c 3) *
      (D (is_term_binary_apply D c) / lam D c) + k * is_term_binary_apply D c * (e (c 0 / c 1) / (c 0 / c 1) -
      e (c 1 / c 3) / (c 1 / c 3) * is_term_binary_apply D c) := by
    simp only [derivation_expansion_with_integral_remainder, eval_to_adjoin, sec_103, symbol, he, h_loc_17854, h_loc_2606]
    field_simp
    ring
  rw [key]
  have valuation_div_two_le : w (e (c 1 / c 3) / (c 1 / c 3)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh))]; exact hb _
  have definable_vector_combination : w (e (c 0 / c 1) / (c 0 / c 1)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg))]; exact hb _
  have hT : w 2 * w (is_term_binary_apply D c) ≤ w 2 * max (w (is_term_binary_apply D c)) (w (D (is_term_binary_apply D c) / lam D c)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact (hb _).trans hT
    · rw [map_mul]; exact mul_le_mul' valuation_div_two_le (le_max_right _ _)
  · rw [map_mul, map_mul]
    have hs : w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * is_term_binary_apply D c) ≤ w 2 :=
      Valuation.map_sub_le _ definable_vector_combination (by
        rw [map_mul]; exact (mul_le_mul' valuation_div_two_le ht).trans (le_of_eq (mul_one _)))
    calc w k * w (is_term_binary_apply D c) * w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * is_term_binary_apply D c)
        ≤ 1 * w (is_term_binary_apply D c) * w 2 := mul_le_mul' (mul_le_mul' hk le_rfl) hs
      _ = w 2 * w (is_term_binary_apply D c) := by rw [one_mul, mul_comm]
      _ ≤ _ := hT

theorem lambda_expansion_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (a : Fin 4 → F) (h0 : a 0 ≠ 0)
    (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) (exists_norm_reduction : w 2 < 1)
    (h_le_321 : w 7 = 1) (hT : w (is_term_binary_apply D a) < 1) (blo_104 : w (eval_to_adjoin D δ a) ≤ 1) :
    w (derivation_expansion_with_integral_remainder D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + derivation_expansion_with_integral_remainder D δ a 0) ≤
      max (w (derivation_expansion_with_integral_remainder D δ a 0) * w (is_term_binary_apply D a)) (w 2 * max (w (is_term_binary_apply D a)) (w (D (is_term_binary_apply D a) / lam D a))) := by
  have hX1 : w (1 + is_term_binary_apply D a) = 1 := Valuation.map_one_add_of_lt _ hT
  have h_loc_24386 : 1 + is_term_binary_apply D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := lambda_swap_first D a h0 h1 h3 hl h_loc_24386
  have h7 : (7 : F) ≠ 0 := by intro h; rw [h, map_zero] at h_le_321; exact zero_ne_one h_le_321
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have h_loc_17854 : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by simp only [lam, exists_integral_adjoint_separator]; field_simp
  have h_loc_2606 : D (a 0 / a 1) = is_term_binary_apply D a * lam D a * (a 0 / a 1) := by
    simp only [is_term_binary_apply, exists_integral_adjoint_separator]; field_simp
  have log_height_add_le_of_finrank_le := hδ.add
  have hmul := hδ.mul
  simp only [Nat.cast_ofNat] at log_height_add_le_of_finrank_le hmul
  have prime_bound_le : δ 0 = 0 := by
    have h' := log_height_add_le_of_finrank_le 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h' := hmul 1 1
    simp only [mul_one, one_mul, map_one] at h'
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h'
  obtain ⟨e1, he1, hb1⟩ : ∃ e1, δ (-is_term_binary_apply D a / (1 + is_term_binary_apply D a)) =
      e1 - δ (is_term_binary_apply D a) / (1 + is_term_binary_apply D a) ^ 2 ∧ w e1 ≤ w 2 * w (is_term_binary_apply D a) := by
    have hwy : w (-is_term_binary_apply D a / (1 + is_term_binary_apply D a)) = w (is_term_binary_apply D a) := by
      rw [map_div₀, Valuation.map_neg, hX1, div_one]
    have h_loc_20036 : -is_term_binary_apply D a / (1 + is_term_binary_apply D a) * (1 + is_term_binary_apply D a) = -is_term_binary_apply D a := by field_simp
    have m1 := hmul (-is_term_binary_apply D a / (1 + is_term_binary_apply D a)) (1 + is_term_binary_apply D a)
    have a1 := log_height_add_le_of_finrank_le (is_term_binary_apply D a) (-is_term_binary_apply D a)
    have a2 := log_height_add_le_of_finrank_le 1 (is_term_binary_apply D a)
    rw [h_loc_20036, hwy, hX1, mul_one] at m1
    rw [add_neg_cancel, prime_bound_le, Valuation.map_neg, max_self] at a1
    rw [map_one, max_eq_left hT.le, mul_one] at a2
    refine ⟨δ (-is_term_binary_apply D a / (1 + is_term_binary_apply D a)) + δ (is_term_binary_apply D a) / (1 + is_term_binary_apply D a) ^ 2, by ring, ?_⟩
    generalize δ (-is_term_binary_apply D a / (1 + is_term_binary_apply D a)) = exists_gl_of_dyadic_inverse at m1 ⊢
    generalize δ (-is_term_binary_apply D a) = mollify_support_and_fderiv at m1 a1 ⊢
    generalize δ (1 + is_term_binary_apply D a) = h_arg_7711 at m1 a2 ⊢
    generalize δ (is_term_binary_apply D a) = dX at a1 a2 ⊢
    generalize δ 1 = d1 at a2 hδ1 ⊢
    have key : exists_gl_of_dyadic_inverse + dX / (1 + is_term_binary_apply D a) ^ 2 = -((0 - dX - mollify_support_and_fderiv) + -is_term_binary_apply D a / (1 + is_term_binary_apply D a) * d1 +
        -is_term_binary_apply D a / (1 + is_term_binary_apply D a) * (h_arg_7711 - d1 - dX) + (mollify_support_and_fderiv - -is_term_binary_apply D a / (1 + is_term_binary_apply D a) * h_arg_7711 -
        (1 + is_term_binary_apply D a) * exists_gl_of_dyadic_inverse)) / (1 + is_term_binary_apply D a) := by
      field_simp; ring
    rw [key, map_div₀, hX1, div_one, Valuation.map_neg]
    have hB : w 2 * w (is_term_binary_apply D a) = w (is_term_binary_apply D a) * w 2 := mul_comm _ _
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact a1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl hδ1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl a2
    · exact m1
  obtain ⟨e2, intertwine_transformed_operator, hb2⟩ : ∃ e2, δ (a 0 / a 1 * (a 1 / a 3)) = (e2 + δ (a 0 / a 1) / (a 0 / a 1) +
      δ (a 1 / a 3) / (a 1 / a 3)) * (a 0 / a 1 * (a 1 / a 3)) ∧ w e2 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 1 / a 3)
    refine ⟨(δ (a 0 / a 1 * (a 1 / a 3)) - a 0 / a 1 * δ (a 1 / a 3) -
      a 1 / a 3 * δ (a 0 / a 1)) / (a 0 / a 1 * (a 1 / a 3)), by field_simp; ring, ?_⟩
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh))),
      map_mul, mul_comm (w 2)]
    exact m.trans (le_of_eq (mul_comm _ _))
  obtain ⟨spe_100, h_loc_4200, h_mem_2364⟩ : ∃ spe_100, δ (a 0 / a 1)⁻¹ = (spe_100 - δ (a 0 / a 1) / (a 0 / a 1)) *
      (a 0 / a 1)⁻¹ ∧ w spe_100 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 0 / a 1)⁻¹
    rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hg),
      mul_one] at m
    refine ⟨δ 1 - (δ 1 - a 0 / a 1 * δ (a 0 / a 1)⁻¹ - (a 0 / a 1)⁻¹ * δ (a 0 / a 1)),
      by field_simp; ring, ?_⟩
    exact Valuation.map_sub_le _ hδ1 m
  have h_loc_19995 : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 =
      a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have h_loc_5979 : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by simp
  have hyc : derivation_expansion_with_integral_remainder D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) = δ (is_term_binary_apply D (a ∘ swap (0 : Fin 4) 1)) -
      δ (a 0 / a 1 * (a 1 / a 3)) / (a 0 / a 1 * (a 1 / a 3)) * D (is_term_binary_apply D (a ∘ swap (0 : Fin 4) 1)) /
      lam D (a ∘ swap (0 : Fin 4) 1) + 1 / 7 * is_term_binary_apply D (a ∘ swap (0 : Fin 4) 1) * 2 *
      (symbol D δ (a 0 / a 1)⁻¹ (a 0 / a 1 * (a 1 / a 3)) / 2 /
        lam D (a ∘ swap (0 : Fin 4) 1)) := by
    simp only [derivation_expansion_with_integral_remainder, eval_to_adjoin, sec_103]; rw [h_loc_19995, h_loc_5979]
  have key : derivation_expansion_with_integral_remainder D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + derivation_expansion_with_integral_remainder D δ a 0 =
      derivation_expansion_with_integral_remainder D δ a 0 * (is_term_binary_apply D a * (2 + is_term_binary_apply D a) / (1 + is_term_binary_apply D a) ^ 2) +
      2 * eval_to_adjoin D δ a * (D (is_term_binary_apply D a) / lam D a / (1 + is_term_binary_apply D a) + is_term_binary_apply D a / 7) / (1 + is_term_binary_apply D a) ^ 2 +
      (e1 + e2 * (D (is_term_binary_apply D a) / lam D a) / (1 + is_term_binary_apply D a) ^ 3 +
        1 / 7 * (-is_term_binary_apply D a / (1 + is_term_binary_apply D a)) * (spe_100 + e2 * is_term_binary_apply D a / (1 + is_term_binary_apply D a))) := by
    rw [hyc]
    simp only [symbol]
    rw [hD', ht', hl', he1, intertwine_transformed_operator, h_loc_4200, Derivation.leibniz, Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    rw [h_loc_17854, h_loc_2606]
    simp only [derivation_expansion_with_integral_remainder, eval_to_adjoin, sec_103, symbol, h_loc_17854, h_loc_2606]
    field_simp
    ring
  rw [key]
  have hw1 : ∀ n : ℕ, w ((1 + is_term_binary_apply D a) ^ n) = 1 := fun n => by rw [map_pow, hX1, one_pow]
  have hB : w 2 * w (is_term_binary_apply D a) ≤ w 2 * max (w (is_term_binary_apply D a)) (w (D (is_term_binary_apply D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  have h_loc_22689 : w 2 * w (D (is_term_binary_apply D a) / lam D a) ≤
      w 2 * max (w (is_term_binary_apply D a)) (w (D (is_term_binary_apply D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have h_loc_7572 : w (1 / 7 : F) = 1 := by rw [map_div₀, map_one, h_le_321, div_one]
  have h_mem_1673 : w (-is_term_binary_apply D a / (1 + is_term_binary_apply D a)) = w (is_term_binary_apply D a) := by
    rw [map_div₀, Valuation.map_neg, hX1, div_one]
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · apply le_max_of_le_left
    rw [map_mul, map_div₀, map_mul, hw1, div_one]
    exact mul_le_mul' le_rfl (mul_le_of_le_one_right' (Valuation.map_add_le _ exists_norm_reduction.le hT.le))
  · apply le_max_of_le_right
    rw [map_div₀, hw1, div_one, map_mul, map_mul]
    have hs : w (D (is_term_binary_apply D a) / lam D a / (1 + is_term_binary_apply D a) + is_term_binary_apply D a / 7) ≤
        max (w (is_term_binary_apply D a)) (w (D (is_term_binary_apply D a) / lam D a)) := by
      apply Valuation.map_add_le
      · rw [map_div₀, hX1, div_one]; exact le_max_right _ _
      · rw [map_div₀, h_le_321, div_one]; exact le_max_left _ _
    exact (mul_le_mul' (mul_le_mul' le_rfl blo_104) hs).trans (le_of_eq (by rw [mul_one]))
  · apply le_max_of_le_right
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact hb1.trans hB
    · rw [map_div₀, hw1, div_one, map_mul]; exact (mul_le_mul' hb2 le_rfl).trans h_loc_22689
    · rw [map_mul, map_mul, h_loc_7572, one_mul, h_mem_1673]
      have hs : w (spe_100 + e2 * is_term_binary_apply D a / (1 + is_term_binary_apply D a)) ≤ w 2 := Valuation.map_add_le _ h_mem_2364 (by
        rw [map_div₀, hX1, div_one, map_mul]
        exact (mul_le_mul' hb2 hT.le).trans (le_of_eq (mul_one _)))
      exact ((mul_le_mul' le_rfl hs).trans (le_of_eq (mul_comm _ _))).trans hB

theorem interpolated_frame_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hY : value_group_condition_2 u S Θ) (hM : ¬ TranslatedFrame u S) {b : Fin 4 → F}
    (hb : b ∈ [u, exi_116 u]) (hmax : distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u) (d : S.Dir)
        (h3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u) (hz : adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b))
    (h_exists_3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) = S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1))
    (hlt : S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 1) < S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0))
    (hs : ordered_tuple_of_valuation_lt (S.w d) b = ordered_tuple_of_valuation_lt S.wei_121 b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) :
    S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 * ordered_tuple_of_valuation_lt (S.w d) b 1 * derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b)
      (if S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0) < S.w d (ordered_tuple_of_valuation_lt (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then 1 / 7 else 0) ^ 4) := by
  generalize ha : ordered_tuple_of_valuation_lt S.wei_121 b = a at hs h_exists_3 hlt h3 hz ⊢
  have hnt : ¬ S.wei_121 (a 0) < S.wei_121 (a 1) := by rw [h_exists_3]; exact lt_irrefl _
  rw [hs]
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
  rw [if_pos hlt, if_neg hnt]
  have admissible_forms_criterion : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [exi_116, hu.ne]
  have han : ∀ i, a i ≠ 0 := by
    intro i; rw [← ha]; simp only [ordered_tuple_of_valuation_lt, Function.comp_apply]; exact admissible_forms_criterion _
  have hwn : ∀ x : F, x ≠ 0 → S.wei_121 x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hnA : n746359 S.wei_121 a = S.wei_121 (a 3) := by
    have h' := tuple_max_ordered_eq S.wei_121 u b hb
    rw [ha] at h'
    exact h'.trans h3.symm
  have h_loc_17431 : ∀ i, S.wei_121 (a i) ≤ S.wei_121 (a 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ i)
  have h_ne_79 := hN.2.2.2.2.2.1
  have h_loc_4524 : GradedOperatorExpansion D S.wei_121 S.δ0 a Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [← ha, h]; exact h_ne_79.2.2.1
    · rw [← ha, List.mem_singleton.1 h, order_tuple_swap_pairs]; exact h_ne_79.2.2.2
  obtain ⟨hle_101, -, h_le_447, h_loc_12807, -⟩ := h_loc_4524 hnA.symm
  have hr : S.wei_121 (a 0 / a 1) = 1 := by rw [map_div₀, h_exists_3, div_self (hwn _ (han 1))]
  have exists_norm_reduction : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_loc_20949 := hwn 2 h_loc_7101
  have h_loc_14296 : S.wei_121 8 = S.wei_121 2 ^ 3 := by rw [← map_pow]; norm_num
  have h_le_321 : S.wei_121 7 = 1 := by
    rw [show (7 : F) = -1 + 8 by norm_num, Valuation.map_add_eq_of_lt_left, Valuation.map_neg,
      map_one]
    rw [Valuation.map_neg, map_one, h_loc_14296]; exact pow_lt_one' exists_norm_reduction (by norm_num)
  have blo_104 : S.wei_121 (eval_to_adjoin D S.δ0 a) ≤ 1 := by
    rw [map_mul, map_pow, hr, one_pow, one_mul, map_pow,
      max_eq_right (pow_le_one' exists_norm_reduction.le 7)] at h_loc_12807
    exact (pow_le_one_iff (by norm_num)).1 h_loc_12807
  rw [map_mul, hr, one_mul, map_pow] at h_le_447
  have h_le_928 : S.wei_121 2 ^ 4 * Θ ^ 2 ≤ S.wei_121 (a 0 * a 1 * derivation_expansion_with_integral_remainder D S.δ0 a 0 ^ 4) / S.wei_121 (a 3) ^ 2 := by
    have h' := hY.1
    rw [← hmax] at h'
    simp only [distinguished_group_element, distinguished_value_2] at h'
    rw [ha] at h'
    rwa [if_neg hnt, hnA] at h'
  have h_loc_18142 : S.wei_121 (a 0 * a 1 * a 3 * local_parameter D a 1 ^ 4 / a 2 ^ 3) ≤ S.wei_121 2 ^ 4 * Θ ^ 2 := by
    have h' := int_109.1
    rw [hz] at h'
    simp only [four_tuple_coordinates] at h'
    rwa [if_neg hnt] at h'
  have hΘ := hN.2.2.1
  have h_le_1350 := hN.2.2.2.2.1
  have h_mem_1528 : derivation_expansion_with_integral_remainder D S.δ0 a 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at h_le_928
    exact mul_ne_zero (pow_ne_zero _ h_loc_20949) (pow_ne_zero _ hΘ) (le_antisymm h_le_928 zero_le)
  have prime_bound_le : S.δ0 0 = 0 := by
    have h' := S.mul_vec_projection.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : S.δ0 0 - S.δ0 0 - S.δ0 0 = 0 :=
      (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hl : lam D a ≠ 0 := by
    intro h0
    apply h_mem_1528
    simp only [derivation_expansion_with_integral_remainder, is_term_binary_apply, h0, div_zero, map_zero, zero_mul, mul_zero, add_zero, sub_zero, prime_bound_le]
  have exists_square_decomposition_of_quartic : eta_100 (S.wei_121 2) < 0 := by
    have h' := fir_103 h_loc_20949 one_ne_zero (by rw [S.sum_compl_eq_zero_1, order_one_of_is_big_o]) exists_norm_reduction
    rwa [multiplier_one] at h'
  have h_lt_567 : eta_100 Θ < 0 := log_neg_of_lt_one hΘ hN.2.2.2.1 h_le_1350
  have kappa9_1 : eta_100 Θ ≤ eta_100 (S.wei_121 (a 1)) - eta_100 (S.wei_121 (a 3)) := by
    have h' := log_projection_monotone hΘ hle_101
    rwa [map_div₀, real_coord_div (hwn _ (han 1)) (hwn _ (han 3))] at h'
  have h_loc_22444 : eta_100 (S.wei_121 (a 1)) ≤ eta_100 (S.wei_121 (a 3)) := log_projection_monotone (hwn _ (han 1)) (h_loc_17431 1)
  have l23 : eta_100 (S.wei_121 (a 2)) ≤ eta_100 (S.wei_121 (a 3)) := log_projection_monotone (hwn _ (han 2)) (h_loc_17431 2)
  have h_loc_8311 : eta_100 (S.wei_121 (a 0)) = eta_100 (S.wei_121 (a 1)) := by rw [h_exists_3]
  have prime_exponent : 4 * eta_100 (S.wei_121 2) + 2 * eta_100 Θ ≤ eta_100 (S.wei_121 (a 0)) + eta_100 (S.wei_121 (a 1)) +
      4 * eta_100 (S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a 0)) - 2 * eta_100 (S.wei_121 (a 3)) := by
    have h' := log_projection_monotone (mul_ne_zero (pow_ne_zero _ h_loc_20949) (pow_ne_zero _ hΘ)) h_le_928
    simp (disch := simp [h_loc_20949, hΘ, han, h_mem_1528, Valuation.zero_iff, h_loc_7101]) only [map_mul,
      map_pow, lex_first_mul_of_ne_zero, real_coord_div, value_log_pow] at h'
    push_cast at h'; linarith
  have h_le_7708 : is_term_binary_apply D a ≠ 0 → (7 * eta_100 (S.wei_121 (is_term_binary_apply D a)) ≤ 7 * eta_100 (S.wei_121 2) + 4 * eta_100 Θ -
      3 * (eta_100 (S.wei_121 (a 1)) - eta_100 (S.wei_121 (a 3))) ∨ 7 * eta_100 (S.wei_121 (is_term_binary_apply D a)) ≤ 7 * eta_100 Θ) := by
    intro adj_101
    rcases le_total (S.wei_121 2 ^ 7 * Θ ^ 4 / S.wei_121 (a 1 / a 3) ^ 3) (Θ ^ 7) with h | h
    · rw [max_eq_right h] at h_le_447
      right
      have h' := log_projection_monotone (pow_ne_zero _ (hwn _ adj_101)) h_le_447
      rw [value_log_pow (hwn _ adj_101), value_log_pow hΘ] at h'
      push_cast at h'; linarith
    · rw [max_eq_left h] at h_le_447
      left
      have h' := log_projection_monotone (pow_ne_zero _ (hwn _ adj_101)) h_le_447
      simp (disch := simp [h_loc_20949, hΘ, han, adj_101, Valuation.zero_iff, h_loc_7101]) only [map_div₀,
        lex_first_mul_of_ne_zero, real_coord_div, value_log_pow] at h'
      push_cast at h'; linarith
  have h_iff_20 : S.wei_121 (is_term_binary_apply D a) < 1 := by
    by_cases adj_101 : is_term_binary_apply D a = 0
    · rw [adj_101, map_zero]; exact zero_lt_one
    · apply lto_106 one_ne_zero
      rw [multiplier_one]
      rcases h_le_7708 adj_101 with h | h <;> linarith
  have hTY : S.wei_121 2 * S.wei_121 (is_term_binary_apply D a) < S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a 0) := by
    by_cases adj_101 : is_term_binary_apply D a = 0
    · rw [adj_101, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ h_mem_1528)
    · apply lto_106 (hwn _ h_mem_1528)
      rw [lex_first_mul_of_ne_zero h_loc_20949 (hwn _ adj_101)]
      rcases h_le_7708 adj_101 with h | h <;> linarith
  have h_le_5853 : S.wei_121 2 * S.wei_121 (local_parameter D a 1) < S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a 0) := by
    by_cases h_diff : local_parameter D a 1 = 0
    · rw [h_diff, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ h_mem_1528)
    · apply lto_106 (hwn _ h_mem_1528)
      rw [lex_first_mul_of_ne_zero h_loc_20949 (hwn _ h_diff)]
      have h' := log_projection_monotone (hwn _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (han 0) (han 1)) (han 3)) (pow_ne_zero _ h_diff)) (pow_ne_zero _ (han 2)))) h_loc_18142
      simp (disch := simp [h_loc_20949, hΘ, han, h_diff, Valuation.zero_iff, h_loc_7101]) only [map_mul, map_div₀,
        map_pow, lex_first_mul_of_ne_zero, real_coord_div, value_log_pow] at h'
      push_cast at h'; linarith
  have hQ : S.wei_121 (D (is_term_binary_apply D a) / lam D a) ≤ max (S.wei_121 (local_parameter D a 1)) (S.wei_121 (is_term_binary_apply D a)) := by
    have e : D (is_term_binary_apply D a) / lam D a = local_parameter D a 1 - is_term_binary_apply D a - is_term_binary_apply D a ^ 2 := by simp only [local_parameter]; ring
    rw [e]
    apply Valuation.map_sub_le
    apply Valuation.map_sub_le
    · exact le_max_left _ _
    · exact le_max_right _ _
    · rw [map_pow, pow_two]
      exact (mul_le_of_le_one_right' h_iff_20.le).trans (le_max_right _ _)
  have scale_eq : S.wei_121 2 * max (S.wei_121 (is_term_binary_apply D a)) (S.wei_121 (D (is_term_binary_apply D a) / lam D a)) <
      S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a 0) := by
    rcases le_total (S.wei_121 (is_term_binary_apply D a)) (S.wei_121 (D (is_term_binary_apply D a) / lam D a)) with h | h
    · rw [max_eq_right h]
      refine lt_of_le_of_lt (mul_le_mul' le_rfl hQ) ?_
      rcases le_total (S.wei_121 (local_parameter D a 1)) (S.wei_121 (is_term_binary_apply D a)) with h' | h'
      · rw [max_eq_right h']; exact hTY
      · rw [max_eq_left h']; exact h_le_5853
    · rw [max_eq_left h]; exact hTY
  have h_loc_12477 : S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a 0) * S.wei_121 (is_term_binary_apply D a) < S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a 0) :=
    mul_lt_of_lt_one_right (zero_lt_iff.2 (hwn _ h_mem_1528)) h_iff_20
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hX1 : S.wei_121 (1 + is_term_binary_apply D a) = 1 := Valuation.map_one_add_of_lt _ h_iff_20
  have h_loc_24386 : 1 + is_term_binary_apply D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := lambda_swap_first D a (han 0) (han 1) (han 3) hl h_loc_24386
  have hT'' : S.wei_121 (is_term_binary_apply D (a ∘ swap (0 : Fin 4) 1)) = S.wei_121 (is_term_binary_apply D a) := by
    rw [ht', map_div₀, Valuation.map_neg, hX1, div_one]
  have h_ne_zero_353 : S.wei_121 (D (is_term_binary_apply D (a ∘ swap (0 : Fin 4) 1)) / lam D (a ∘ swap (0 : Fin 4) 1)) =
      S.wei_121 (D (is_term_binary_apply D a) / lam D a) := by
    rw [hD', hl', map_div₀, map_div₀, map_mul, map_div₀, Valuation.map_neg, map_pow, hX1, one_pow,
      div_one, mul_one]
  have hc := derivation_perturbation_estimate S.wei_121 S.δ0 (S.δ d) φ hφ (a ∘ swap (0 : Fin 4) 1) (by simpa using han 1)
    (by simpa using han 0) (by simpa [swap_apply_of_ne_of_ne] using han 3)
    (by rw [hl']; exact mul_ne_zero hl h_loc_24386) h_loc_7101 (1 / 7) (by rw [map_div₀, map_one, h_le_321, div_one])
    (by rw [hT'']; exact h_iff_20.le)
  rw [hT'', h_ne_zero_353] at hc
  have hm := lambda_expansion_identity D S.wei_121 S.δ0 S.mul_vec_projection a (han 0) (han 1) (han 3) hl h_loc_7101 exists_norm_reduction h_le_321 h_iff_20 blo_104
  have hsum : S.wei_121 (derivation_expansion_with_integral_remainder D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + derivation_expansion_with_integral_remainder D S.δ0 a 0) <
      S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 a 0) := by
    rw [show derivation_expansion_with_integral_remainder D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + derivation_expansion_with_integral_remainder D S.δ0 a 0 =
      (derivation_expansion_with_integral_remainder D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) - derivation_expansion_with_integral_remainder D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7)) +
      (derivation_expansion_with_integral_remainder D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7) + derivation_expansion_with_integral_remainder D S.δ0 a 0) by ring]
    exact Valuation.map_add_lt _ (lt_of_le_of_lt hc scale_eq) (lt_of_le_of_lt hm (max_lt h_loc_12477 scale_eq))
  rw [mul_comm (a 1) (a 0)]
  by_cases hE : derivation_expansion_with_integral_remainder D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + derivation_expansion_with_integral_remainder D S.δ0 a 0 = 0
  · rw [eq_neg_of_add_eq_zero_left hE]; congr 1; ring
  · rw [directional_log_gap_estimate S d (a 0 * a 1) _ (-derivation_expansion_with_integral_remainder D S.δ0 a 0) (mul_ne_zero (han 0) (han 1))
      (neg_ne_zero.2 h_mem_1528) ?_]
    · congr 1; ring
    · rw [sub_neg_eq_add, Valuation.map_neg]
      exact fir_103 ((Valuation.ne_zero_iff _).2 hE) (hwn _ h_mem_1528) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hsum

theorem first_coordinate_mul {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold eta_100
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem inv_weight {a : Γ} (ha : a ≠ 0) : eta_100 a⁻¹ = -eta_100 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold eta_100
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem bounded_ratio_multiplier_div {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a / b) = eta_100 a - eta_100 b := by
  rw [div_eq_mul_inv, first_coordinate_mul ha (inv_ne_zero hb), inv_weight hb, sub_eq_add_neg]

theorem first_coordinate_pow_nat {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [multiplier_one]
  | succ n ih =>
    rw [pow_succ, first_coordinate_mul (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem first_coordinate_mono_2 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  by_contra h'
  exact absurd h (not_le.2 (lto_106 ha (lt_of_not_ge h')))

theorem derivation_expansion_at_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (h_le_8259 δ0 : F → F) (φ : F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hg : u 0 / u 1 ≠ 0)
    (hh : u 1 / u 3 ≠ 0) (hl : lam D u ≠ 0) :
    derivation_expansion_with_integral_remainder D h_le_8259 u (1 / 7) - derivation_expansion_with_integral_remainder D δ0 u (1 / 7) =
      (h_le_8259 (is_term_binary_apply D u) - δ0 (is_term_binary_apply D u) - φ * D (is_term_binary_apply D u)) -
      (h_le_8259 (u 1 / u 3) - δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
        (local_parameter D u (1 / 7) - is_term_binary_apply D u) +
      1 / 7 * is_term_binary_apply D u * ((h_le_8259 (u 0 / u 1) - δ0 (u 0 / u 1) - φ * D (u 0 / u 1)) / (u 0 / u 1)) := by
  have h_loc_17854 : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl, div_mul_cancel₀ _ hh]
  have h_loc_2606 : D (u 0 / u 1) = is_term_binary_apply D u * lam D u * (u 0 / u 1) := by
    rw [show is_term_binary_apply D u = D (u 0 / u 1) / (u 0 / u 1) / lam D u from rfl, div_mul_cancel₀ _ hl,
      div_mul_cancel₀ _ hg]
  simp only [derivation_expansion_with_integral_remainder, local_parameter, eval_to_adjoin, sec_103, symbol]
  rw [h_loc_17854, h_loc_2606]
  generalize u 0 / u 1 = g at *
  generalize u 1 / u 3 = h at *
  field_simp
  ring

theorem interpolated_frame_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hY : value_group_condition_2 u S Θ) (hM : ¬ TranslatedFrame u S) {b : Fin 4 → F}
    (hb : b ∈ [u, exi_116 u]) (hmax : distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u) (d : S.Dir)
        (h3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u) (hz : adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b))
    (hs : ordered_tuple_of_valuation_lt (S.w d) b = ordered_tuple_of_valuation_lt S.wei_121 b)
        (hc : (S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 1) ↔ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b
        1)))
    (ht : ¬ S.wei_121 (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b)) ≤ 1) :
    S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 * ordered_tuple_of_valuation_lt (S.w d) b 1 * derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b)
      (if S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0) < S.w d (ordered_tuple_of_valuation_lt (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then 1 / 7 else 0) ^ 4) := by
  set c := ordered_tuple_of_valuation_lt S.wei_121 b with h_arg_12545
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hne_101 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [exi_116, hu.ne]
  have h_loc_1941 : ∀ i, c i ≠ 0 := fun i => by
    simp only [h_arg_12545, ordered_tuple_of_valuation_lt, Function.comp]; exact hne_101 _
  have hw : ∀ i, S.wei_121 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (h_loc_1941 i)
  have hnA : n746359 S.wei_121 c = S.wei_121 (c 3) := by
    have hA := tuple_max_ordered_eq S.wei_121 u b hb
    rw [← h_arg_12545] at hA
    rw [hA, h3]
  have h_loc_17431 : ∀ i, S.wei_121 (c i) ≤ S.wei_121 (c 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.wei_121 (c i)) (Finset.mem_univ i)
  have h_loc_4524 : GradedOperatorExpansion D S.wei_121 S.δ0 c Θ := by
    have h_ne_79 := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h_arg_12545, h]; exact h_ne_79.2.2.1
    · rw [h_arg_12545, List.mem_singleton.1 h, order_tuple_swap_pairs]; exact h_ne_79.2.2.2
  obtain ⟨hx, -, h7, -⟩ := h_loc_4524 hnA.symm
  have h_loc_9568 : S.wei_121 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_7101
  have eval2_smul_of_is_homogeneous : S.wei_121 (2 : F) < 1 := by
    have h := S.small
    simpa only [Nat.cast_ofNat] using h
  have hL2 : eta_100 (S.wei_121 2) < 0 := by
    have h := fir_103 h_loc_9568 one_ne_zero (by rw [S.sum_compl_eq_zero_1, order_one_of_is_big_o]) eval2_smul_of_is_homogeneous
    rwa [multiplier_one] at h
  have h_le_3767 : Θ ≠ 0 := hN.2.2.1
  have h_lt_858 : eta_100 Θ < 0 := log_neg_of_lt_one h_le_3767 hN.2.2.2.1 hN.2.2.2.2.1
  set t := is_term_binary_apply D c with h_arg_10601
  have h_lt_299 : 1 < S.wei_121 t := lt_of_not_ge ht
  have htne : t ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_lt_299; exact absurd h_lt_299 (not_lt.2 zero_le)
  have hlo_166 : S.wei_121 t ≠ 0 := (Valuation.ne_zero_iff _).2 htne
  have hat : 0 < eta_100 (S.wei_121 t) := by
    have h := fir_103 one_ne_zero hlo_166 (by rw [S.sum_compl_eq_zero_1, order_one_of_is_big_o]) h_lt_299
    rwa [multiplier_one] at h
  have hl : lam D c ≠ 0 := by
    intro h0; apply htne; rw [h_arg_10601, is_term_binary_apply, h0, div_zero]
  have hxl : eta_100 Θ ≤ eta_100 (S.wei_121 (c 1)) - eta_100 (S.wei_121 (c 3)) := by
    have h := first_coordinate_mono_2 h_le_3767 hx
    rwa [map_div₀, bounded_ratio_multiplier_div (hw 1) (hw 3)] at h
  have h13 : eta_100 (S.wei_121 (c 1)) ≤ eta_100 (S.wei_121 (c 3)) := first_coordinate_mono_2 (hw 1) (h_loc_17431 1)
  have h23 : eta_100 (S.wei_121 (c 2)) ≤ eta_100 (S.wei_121 (c 3)) := first_coordinate_mono_2 (hw 2) (h_loc_17431 2)
  have hq : S.wei_121 (c 1) / S.wei_121 (c 3) ≠ 0 := div_ne_zero (hw 1) (hw 3)
  have h_loc_9734 : eta_100 (S.wei_121 (c 0)) - eta_100 (S.wei_121 (c 1)) + 7 * eta_100 (S.wei_121 t) ≤
        7 * eta_100 (S.wei_121 2) + 4 * eta_100 Θ - 3 * (eta_100 (S.wei_121 (c 1)) - eta_100 (S.wei_121 (c 3))) ∨
      eta_100 (S.wei_121 (c 0)) - eta_100 (S.wei_121 (c 1)) + 7 * eta_100 (S.wei_121 t) ≤ 7 * eta_100 Θ := by
    have hlo_200 : S.wei_121 (c 0 / c 1 * t ^ 7) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero (div_ne_zero (h_loc_1941 0) (h_loc_1941 1)) (pow_ne_zero _ htne))
    have hL : eta_100 (S.wei_121 (c 0 / c 1 * t ^ 7)) =
        eta_100 (S.wei_121 (c 0)) - eta_100 (S.wei_121 (c 1)) + 7 * eta_100 (S.wei_121 t) := by
      rw [map_mul, map_div₀, map_pow,
        first_coordinate_mul (div_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ hlo_166),
        bounded_ratio_multiplier_div (hw 0) (hw 1), first_coordinate_pow_nat hlo_166]
      push_cast; ring
    rcases le_max_iff.1 h7 with h | h
    · left
      have h' := first_coordinate_mono_2 hlo_200 h
      rw [hL, map_div₀, bounded_ratio_multiplier_div (mul_ne_zero (pow_ne_zero _ h_loc_9568) (pow_ne_zero _ h_le_3767))
        (pow_ne_zero _ hq), first_coordinate_mul (pow_ne_zero _ h_loc_9568) (pow_ne_zero _ h_le_3767),
        first_coordinate_pow_nat h_loc_9568, first_coordinate_pow_nat h_le_3767, first_coordinate_pow_nat hq,
        bounded_ratio_multiplier_div (hw 1) (hw 3)] at h'
      push_cast at h'; linarith
    · right
      have h' := first_coordinate_mono_2 hlo_200 h
      rw [hL, first_coordinate_pow_nat h_le_3767] at h'
      push_cast at h'; linarith
  have h_loc_15186 : S.wei_121 (c 0) < S.wei_121 (c 1) :=
    lto_106 (hw 1) (by rcases h_loc_9734 with h | h <;> linarith)
  have h_le_6454 := hY.1
  rw [← hmax] at h_le_6454
  simp only [distinguished_group_element, distinguished_value_2, ← h_arg_12545] at h_le_6454
  rw [if_pos h_loc_15186, hnA] at h_le_6454
  set frame_residual := derivation_expansion_with_integral_remainder D S.δ0 c (1 / 7) with h_arg_1240
  have hy0 : frame_residual ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at h_le_6454
    exact (mul_ne_zero (pow_ne_zero _ h_loc_9568) (pow_ne_zero _ h_le_3767)) (le_antisymm h_le_6454 zero_le)
  have h_ne_zero_859 : S.wei_121 frame_residual ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have h_le_928 : 4 * eta_100 (S.wei_121 2) + 2 * eta_100 Θ ≤ eta_100 (S.wei_121 (c 0)) + eta_100 (S.wei_121 (c 1)) + 4 * eta_100 (S.wei_121 frame_residual) -
      2 * eta_100 (S.wei_121 (c 3)) := by
    have eva_108 : S.wei_121 2 ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_loc_9568) (pow_ne_zero _ h_le_3767)
    have h' := first_coordinate_mono_2 eva_108 h_le_6454
    rw [map_mul, map_mul, map_pow,
      bounded_ratio_multiplier_div (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ h_ne_zero_859))
        (pow_ne_zero _ (hw 3)),
      first_coordinate_mul (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ h_ne_zero_859),
      first_coordinate_mul (hw 0) (hw 1), first_coordinate_pow_nat h_ne_zero_859, first_coordinate_pow_nat (hw 3),
      first_coordinate_mul (pow_ne_zero _ h_loc_9568) (pow_ne_zero _ h_le_3767), first_coordinate_pow_nat h_loc_9568,
      first_coordinate_pow_nat h_le_3767] at h'
    push_cast at h'; linarith
  have map_zeta_ratio := int_109.1
  rw [hz] at map_zeta_ratio
  simp only [four_tuple_coordinates] at map_zeta_ratio
  rw [if_pos h_loc_15186] at map_zeta_ratio
  set z := local_parameter D c (1 / 7) with h_arg_1171
  have h_loc_9582 : S.wei_121 (8 : F) = S.wei_121 2 ^ 3 := by
    rw [← map_pow]; norm_num
  have h_loc_18142 : z ≠ 0 → eta_100 (S.wei_121 (c 0)) + eta_100 (S.wei_121 (c 1)) + eta_100 (S.wei_121 (c 3)) + 4 * eta_100 (S.wei_121 z) -
      3 * eta_100 (S.wei_121 (c 2)) ≤ 4 * eta_100 (S.wei_121 2) + 2 * eta_100 Θ := by
    intro h_loc_8439
    have hzw : S.wei_121 z ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_8439
    have eva_108 : S.wei_121 (c 0 * c 1 * c 3 * z ^ 4 / c 2 ^ 3) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h_loc_1941 0)
        (h_loc_1941 1)) (h_loc_1941 3)) (pow_ne_zero _ h_loc_8439)) (pow_ne_zero _ (h_loc_1941 2)))
    have h' := first_coordinate_mono_2 eva_108 map_zeta_ratio
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow,
      bounded_ratio_multiplier_div (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3))
        (pow_ne_zero _ hzw)) (pow_ne_zero _ (hw 2)),
      first_coordinate_mul (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3)) (pow_ne_zero _ hzw),
      first_coordinate_mul (mul_ne_zero (hw 0) (hw 1)) (hw 3), first_coordinate_mul (hw 0) (hw 1),
      first_coordinate_pow_nat hzw, first_coordinate_pow_nat (hw 2),
      first_coordinate_mul (pow_ne_zero _ h_loc_9568) (pow_ne_zero _ h_le_3767),
      first_coordinate_pow_nat h_loc_9568, first_coordinate_pow_nat h_le_3767] at h'
    push_cast at h'; linarith
  have hA : S.wei_121 2 * S.wei_121 t < S.wei_121 frame_residual := by
    apply lto_106 h_ne_zero_859
    rw [first_coordinate_mul h_loc_9568 hlo_166]
    rcases h_loc_9734 with h | h <;> linarith
  have hB : S.wei_121 2 * S.wei_121 z < S.wei_121 frame_residual := by
    by_cases h_loc_8439 : z = 0
    · rw [h_loc_8439, map_zero, mul_zero]; exact lt_of_le_of_ne zero_le (Ne.symm h_ne_zero_859)
    · have hzw : S.wei_121 z ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_8439
      apply lto_106 h_ne_zero_859
      rw [first_coordinate_mul h_loc_9568 hzw]
      have := h_loc_18142 h_loc_8439
      linarith
  have h_loc_24416 : S.wei_121 2 * max (S.wei_121 t) (S.wei_121 z) < S.wei_121 frame_residual := by
    rcases max_choice (S.wei_121 t) (S.wei_121 z) with h | h <;> rw [h]
    · exact hA
    · exact hB
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := by
    intro g; have h := hφ g; simpa only [Nat.cast_ofNat] using h
  have hquot : ∀ g, g ≠ 0 → S.wei_121 ((S.δ d g - S.δ0 g - φ * D g) / g) ≤ S.wei_121 2 := by
    intro g hg
    have h_loc_18451 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc S.wei_121 (S.δ d g - S.δ0 g - φ * D g) * (S.wei_121 g)⁻¹
        ≤ S.wei_121 2 * S.wei_121 g * (S.wei_121 g)⁻¹ := mul_le_mul' (hφ' g) le_rfl
      _ = S.wei_121 2 := mul_inv_cancel_right₀ h_loc_18451 _
  have h_loc_23002 : S.wei_121 (1 / 7 : F) = 1 := by
    have h_loc_18887 : (7 : F) = 8 + (-1) := by norm_num
    have h_loc_1696 : S.wei_121 (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
    have h_loc_3030 : S.wei_121 (7 : F) = 1 := by
      rw [h_loc_18887, Valuation.map_add_eq_of_lt_right, h_loc_1696]
      rw [h_loc_1696, h_loc_9582]
      exact pow_lt_one₀ zero_le eval2_smul_of_is_homogeneous (by norm_num)
    rw [map_div₀, map_one, h_loc_3030, div_one]
  have hg0 : c 0 / c 1 ≠ 0 := div_ne_zero (h_loc_1941 0) (h_loc_1941 1)
  have log_height_linear_family : c 1 / c 3 ≠ 0 := div_ne_zero (h_loc_1941 1) (h_loc_1941 3)
  have hbound : S.wei_121 (derivation_expansion_with_integral_remainder D (S.δ d) c (1 / 7) - frame_residual) ≤ S.wei_121 2 * max (S.wei_121 t) (S.wei_121 z) := by
    rw [h_arg_1240, derivation_expansion_at_ratio D (S.δ d) S.δ0 φ c h_loc_7101 hg0 log_height_linear_family hl, ← h_arg_10601, ← h_arg_1171]
    have pol_110 : S.wei_121 (S.δ d t - S.δ0 t - φ * D t) ≤ S.wei_121 2 * max (S.wei_121 t) (S.wei_121 z) :=
      (hφ' t).trans (mul_le_mul' le_rfl (le_max_left _ _))
    have polynomial_relation_iff : S.wei_121 ((S.δ d (c 1 / c 3) - S.δ0 (c 1 / c 3) - φ * D (c 1 / c 3)) / (c 1 / c 3) *
        (z - t)) ≤ S.wei_121 2 * max (S.wei_121 t) (S.wei_121 z) := by
      rw [map_mul, max_comm]
      exact mul_le_mul' (hquot _ log_height_linear_family) (Valuation.map_sub _ _ _)
    have combined_bound_eq : S.wei_121 (1 / 7 * t * ((S.δ d (c 0 / c 1) - S.δ0 (c 0 / c 1) - φ * D (c 0 / c 1)) /
        (c 0 / c 1))) ≤ S.wei_121 2 * max (S.wei_121 t) (S.wei_121 z) := by
      rw [map_mul, map_mul, h_loc_23002, one_mul, mul_comm]
      exact mul_le_mul' (hquot _ hg0) (le_max_left _ _)
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le pol_110 polynomial_relation_iff)) combined_bound_eq)
  rw [hs, if_pos (hc.2 h_loc_15186), if_pos h_loc_15186]
  by_cases hE : derivation_expansion_with_integral_remainder D (S.δ d) c (1 / 7) - frame_residual = 0
  · rw [sub_eq_zero.1 hE]
  · have h_loc_23993 : S.wei_121 (derivation_expansion_with_integral_remainder D (S.δ d) c (1 / 7) - frame_residual) ≠ 0 := (Valuation.ne_zero_iff _).2 hE
    have key : eta_100 (S.wei_121 (derivation_expansion_with_integral_remainder D (S.δ d) c (1 / 7) - frame_residual)) < eta_100 (S.wei_121 frame_residual) :=
      fir_103 h_loc_23993 h_ne_zero_859 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) (hbound.trans_lt h_loc_24416)
    have hd := weight_add_eq_of_small_perturbation S d hy0 key
    rw [add_sub_cancel] at hd
    rw [← h_arg_1240]
    simp only [map_mul, map_pow, hd]

theorem derivation_div_of_ne_zero_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (hb : b ≠ 0) : D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem ordered_last_pair_cases {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((ordered_tuple_of_valuation_lt w v 0 = v 0 ∧ ordered_tuple_of_valuation_lt w v 1 = v 1) ∨ (ordered_tuple_of_valuation_lt w v 0 = v 1 ∧ ordered_tuple_of_valuation_lt w v 1 = v 0)) ∧
    ((ordered_tuple_of_valuation_lt w v 2 = v 2 ∧ ordered_tuple_of_valuation_lt w v 3 = v 3) ∨ (ordered_tuple_of_valuation_lt w v 2 = v 3 ∧ ordered_tuple_of_valuation_lt w v 3 = v 2)) := by
  unfold ordered_tuple_of_valuation_lt
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem lambda_cube_local_parameter {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) (h3 : v 3 ≠ 0) (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * lam D v ^ 3 * local_parameter D v 1 =
      -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) := by
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [derivation_div_of_ne_zero_1 D _ _ h3, h, zero_div]
  have homogeneous_pred : lam D v = (D (v 1) * v 3 - v 1 * D (v 3)) / (v 1 * v 3) := by
    unfold lam exists_integral_adjoint_separator; rw [derivation_div_of_ne_zero_1 D _ _ h3]; field_simp
  have hM : v 0 * (D (v 1) * v 3 - v 1 * D (v 3)) ≠ 0 := mul_ne_zero h0 hq
  have htA : is_term_binary_apply D v = (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 /
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) := by
    unfold is_term_binary_apply; rw [homogeneous_pred]; unfold exists_integral_adjoint_separator; rw [derivation_div_of_ne_zero_1 D _ _ h1]; field_simp
  have h_loc_13573 : D (is_term_binary_apply D v) = (D ((D (v 0) * v 1 - v 0 * D (v 1)) * v 3) *
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) - (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 *
      D (v 0 * (D (v 1) * v 3 - v 1 * D (v 3)))) / (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) ^ 2 := by
    rw [htA, derivation_div_of_ne_zero_1 D _ _ hM]
  have hq' : v 3 * D (v 1) - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hq; linear_combination h
  unfold local_parameter
  rw [h_loc_13573, htA, homogeneous_pred]
  simp only [Derivation.leibniz, map_sub, smul_eq_mul]
  field_simp [hq']
  ring

theorem local_parameter_fourth_power_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hs : v 0 + v 1 + v 2 + v 3 = 0) (eva_108 : ∀ i, v i ≠ 0)
    (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * local_parameter D v 1 ^ 4 / v 2 ^ 3 =
      exi_116 v 0 * exi_116 v 1 * exi_116 v 3 * local_parameter D (exi_116 v) 1 ^ 4 / exi_116 v 2 ^ 3 := by
  have a0 : exi_116 v 0 = v 2 := rfl
  have a1 : exi_116 v 1 = v 3 := rfl
  have a2 : exi_116 v 2 = v 0 := rfl
  have a3 : exi_116 v 3 = v 1 := rfl
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [derivation_div_of_ne_zero_1 D _ _ (eva_108 3), h, zero_div]
  have hl' : D (exi_116 v 1 / exi_116 v 3) ≠ 0 := by
    rw [a1, a3, derivation_div_of_ne_zero_1 D _ _ (eva_108 1)]
    refine div_ne_zero ?_ (pow_ne_zero _ (eva_108 1))
    intro h; apply hq; linear_combination -h
  have homogeneous_pred : lam D v ≠ 0 := by
    unfold lam exists_integral_adjoint_separator; exact div_ne_zero hl (div_ne_zero (eva_108 1) (eva_108 3))
  have h_lt_96 : lam D (exi_116 v) = -lam D v := by
    unfold lam exists_integral_adjoint_separator
    rw [a1, a3, derivation_div_of_ne_zero_1 D _ _ (eva_108 1), derivation_div_of_ne_zero_1 D _ _ (eva_108 3)]
    field_simp
    ring
  have e1 := lambda_cube_local_parameter D v (eva_108 0) (eva_108 1) (eva_108 3) hl
  have e2 := lambda_cube_local_parameter D (exi_116 v) (eva_108 2) (eva_108 3) (eva_108 1) hl'
  rw [a0, a1, a3] at e2
  have polynomial_span_condition_holds : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hs
  have analytic_norm_bound_eq : D (v 2) = -(D (v 0) + D (v 1) + D (v 3)) := by
    rw [polynomial_span_condition_holds]; simp only [map_neg, map_add]
  have h_loc_2837 : D (D (v 2)) = -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) := by
    rw [analytic_norm_bound_eq]; simp only [map_neg, map_add]
  rw [h_loc_2837, analytic_norm_bound_eq] at e2
  have coordinate_height_bound_one : local_parameter D v 1 = -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) /
      (v 0 * v 1 * v 3 * lam D v ^ 3) := by
    rw [← e1]; field_simp [eva_108 0, eva_108 1, eva_108 3, homogeneous_pred]
  have hz2 : local_parameter D (exi_116 v) 1 = -(v 2 * (D (v 3) * D (D (v 1)) - D (D (v 3)) * D (v 1))
        - v 3 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 1))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 1))
        + v 1 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 3))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 3))) /
      (v 2 * v 3 * v 1 * lam D (exi_116 v) ^ 3) := by
    rw [← e2, h_lt_96]; field_simp [eva_108 2, eva_108 1, eva_108 3, homogeneous_pred]
  rw [coordinate_height_bound_one, hz2, a0, a1, a2, a3, h_lt_96]
  rw [polynomial_span_condition_holds]
  have h2' : -(v 0 + v 1 + v 3) ≠ 0 := polynomial_span_condition_holds ▸ eva_108 2
  field_simp [eva_108 0, eva_108 1, eva_108 3, homogeneous_pred, h2']
  ring

theorem interpolated_frame_relation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hY : value_group_condition_2 u S Θ) (hM : ¬ TranslatedFrame u S) {b : Fin 4 → F}
    (hb : b ∈ [u, exi_116 u]) (hmax : distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u) (d : S.Dir)
        (h3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u)
    (hz : ¬ adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b)) :
    S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 * ordered_tuple_of_valuation_lt (S.w d) b 1 * derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b)
      (if S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0) < S.w d (ordered_tuple_of_valuation_lt (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then 1 / 7 else 0) ^ 4) := by
  exfalso
  have hO := hN.2.2.2.2.2.1
  have eva_108 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq; simpa [Fin.sum_univ_four] using h
  have h_lt_1181 : S.wei_121 (b 2 + b 3) < n746359 S.wei_121 u := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
      exact hO.2.1
    · rw [List.mem_singleton.1 h]; exact hO.2.1
  have h_exists_3 : S.wei_121 (b 2) = S.wei_121 (b 3) := by
    by_contra h23
    have log_height_add_le_of_finrank_le := Valuation.map_add_of_distinct_val S.wei_121 h23
    rw [log_height_add_le_of_finrank_le] at h_lt_1181
    rcases (ordered_last_pair_cases S.wei_121 b).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h3 <;> rw [← h3] at h_lt_1181
    · exact absurd (le_max_right _ _) (not_le.2 h_lt_1181)
    · exact absurd (le_max_left _ _) (not_le.2 h_lt_1181)
  rcases List.mem_cons.1 hb with hbu | hbu
  · subst hbu
    unfold adjoint_conjugate_bracket_coordinates at hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true h_exists_3)] at hz
    exact hz rfl
  · rw [List.mem_singleton.1 hbu] at hz h_exists_3
    have hei_103 : S.wei_121 (u 0) = S.wei_121 (u 1) := h_exists_3
    unfold adjoint_conjugate_bracket_coordinates at hz
    rw [order_tuple_swap_pairs] at hz
    split_ifs at hz with h23
    · apply hz
      set s := ordered_tuple_of_valuation_lt S.wei_121 u with h_arg_579
      have h_loc_1661 := ordered_last_pair_cases S.wei_121 u
      rw [← h_arg_579] at h_loc_1661
      have hs0 : ¬ S.wei_121 (s 0) < S.wei_121 (s 1) := by
        rcases h_loc_1661.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, hei_103] <;> exact lt_irrefl _
      have det_eq_weight_two_minor : ¬ S.wei_121 (exi_116 s 0) < S.wei_121 (exi_116 s 1) := by
        show ¬ S.wei_121 (s 2) < S.wei_121 (s 3)
        rcases h_loc_1661.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, h23] <;> exact lt_irrefl _
      have hss : s 0 + s 1 + s 2 + s 3 = 0 := by
        rcases h_loc_1661.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h_loc_1661.2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          rw [h0, h1, h2, h3] <;> linear_combination hsum
      have hsn : ∀ i, s i ≠ 0 := by
        intro i
        rw [h_arg_579]
        simp only [ordered_tuple_of_valuation_lt, Function.comp_apply]
        exact eva_108 _
      have hl : D (s 1 / s 3) ≠ 0 := by
        intro h0
        have h_loc_8439 : lam D s = 0 := by unfold lam exists_integral_adjoint_separator; rw [h0, zero_div]
        apply hN.1
        rw [← hO.1, ← h_arg_579, h_loc_8439, map_zero]
      unfold four_tuple_coordinates
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_right_of_eq_false _ _ (eq_false det_eq_weight_two_minor)]
      exact congrArg S.wei_121 (local_parameter_fourth_power_identity D s hss hsn hl)
    · exact hz rfl

theorem ordered_tuple_sum_eq_zero {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, exi_116 u]) : ∑ i, ordered_tuple_of_valuation_lt w b i = 0 := by
  have analytic_polynomial_condition_of_special_linear : b 0 + b 1 + b 2 + b 3 = 0 := by
    rw [Fin.sum_univ_four] at hu
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; simp only [exi_116]
      simp; linear_combination hu
  unfold ordered_tuple_of_valuation_lt
  rw [Fin.sum_univ_four]
  split_ifs <;> simp [Equiv.swap_apply_def] <;> linear_combination analytic_polynomial_condition_of_special_linear

theorem ordered_tuple_pair_bounds_1 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (ordered_tuple_of_valuation_lt w b 0) ≤ w (ordered_tuple_of_valuation_lt w b 1) ∧ w (ordered_tuple_of_valuation_lt w b 2) ≤ w (ordered_tuple_of_valuation_lt w b 3) := by
  unfold ordered_tuple_of_valuation_lt
  split_ifs with h1 h2 h2 <;> simp [Equiv.swap_apply_def] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1 | exact le_of_lt h2 | exact not_lt.1 h2

theorem valuation_le_tuple_height {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) :
    w (a i) ≤ n746359 w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

theorem ordered_tuple_height_eq {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, exi_116 u]) (h3 : ¬ w (ordered_tuple_of_valuation_lt w b 3) = n746359 w u) :
    w (ordered_tuple_of_valuation_lt w b 0) = n746359 w u ∧ w (ordered_tuple_of_valuation_lt w b 1) = n746359 w u ∧ w (ordered_tuple_of_valuation_lt w b 2) < n746359 w u ∧
      w (ordered_tuple_of_valuation_lt w b 3) < n746359 w u := by
  set s := ordered_tuple_of_valuation_lt w b with hs
  have hA : n746359 w s = n746359 w u := tuple_max_ordered_eq w u b hb
  have hle : ∀ i, w (s i) ≤ n746359 w u := fun i => hA ▸ valuation_le_tuple_height w s i
  obtain ⟨hei_103, h23⟩ := ordered_tuple_pair_bounds_1 w b
  rw [← hs] at hei_103 h23
  have h_loc_8445 : w (s 3) < n746359 w u := lt_of_le_of_ne (hle 3) h3
  have h_loc_12698 : w (s 2) < n746359 w u := lt_of_le_of_lt h23 h_loc_8445
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (s i))
  have hi' : w (s i) = n746359 w u := by rw [← hA]; exact hi.symm
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := ordered_tuple_sum_eq_zero w u b hu hb
    rwa [Fin.sum_univ_four] at this
  have h1 : w (s 1) = n746359 w u := by
    fin_cases i
    · exact le_antisymm (hle 1) (hi' ▸ hei_103)
    · exact hi'
    · exact absurd hi' (ne_of_lt h_loc_12698)
    · exact absurd hi' (ne_of_lt h_loc_8445)
  have h0 : w (s 0) = n746359 w u := by
    by_contra h0
    have h_loc_23187 : w (s 0) < n746359 w u := lt_of_le_of_ne (hle 0) h0
    have he : s 1 = -(s 0 + s 2 + s 3) := by linear_combination hsum
    have : w (s 1) < n746359 w u := by
      rw [he, Valuation.map_neg]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h_loc_23187 h_loc_12698)) h_loc_8445)
    exact ne_of_lt this h1
  exact ⟨h0, h1, h_loc_12698, h_loc_8445⟩

theorem ordered_frame_dichotomy {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, exi_116 u])
    (eva_108 : ∀ i, u i ≠ 0) (h3 : ¬ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u) (d : S.Dir) :
    S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0) = S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 1) := by
  set s := ordered_tuple_of_valuation_lt S.wei_121 b with hs
  obtain ⟨h0, h1, h2, h_loc_24669⟩ := ordered_tuple_height_eq S.wei_121 u b hu hb h3
  rw [← hs] at h0 h1 h2 h_loc_24669
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := ordered_tuple_sum_eq_zero S.wei_121 u b hu hb
    rwa [Fin.sum_univ_four] at this
  have hnA : n746359 S.wei_121 u ≠ 0 := by
    intro h
    have := valuation_le_tuple_height S.wei_121 u 0
    rw [h] at this
    exact eva_108 0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hs1 : s 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact hnA h1.symm
  have hlt : S.wei_121 (-(s 2 + s 3)) < S.wei_121 (-s 1) := by
    rw [Valuation.map_neg, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 h_loc_24669)
  have he : s 0 = -s 1 + -(s 2 + s 3) := by linear_combination hsum
  rw [he]
  by_cases hz : -(s 2 + s 3) = 0
  · rw [hz, add_zero, Valuation.map_neg]
  · rw [weight_add_eq_of_small_perturbation S d (neg_ne_zero.2 hs1)
      (fir_103 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hs1)) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hlt), Valuation.map_neg]

theorem base_ordered_tuple_bounds {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, exi_116 u])
    (eva_108 : ∀ i, u i ≠ 0) (h3 : ¬ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u) (d : S.Dir) :
    ordered_tuple_of_valuation_lt (S.w d) b 0 = ordered_tuple_of_valuation_lt S.wei_121 b 0 ∧ ordered_tuple_of_valuation_lt (S.w d) b 1 = ordered_tuple_of_valuation_lt S.wei_121 b 1 ∧
      ¬ S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0) < S.w d (ordered_tuple_of_valuation_lt (S.w d) b 1) ∧
      ¬ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) := by
  obtain ⟨h0, h1, -, -⟩ := ordered_tuple_height_eq S.wei_121 u b hu hb h3
  have ht := ordered_frame_dichotomy S u b hu hb eva_108 h3 d
  have hb01 : S.wei_121 (b 0) = S.wei_121 (b 1) := by
    unfold ordered_tuple_of_valuation_lt at h0 h1
    split_ifs at h0 h1 <;> simp [Equiv.swap_apply_def] at h0 h1 <;> rw [h0, h1]
  have noe_100 : S.w d (b 0) = S.w d (b 1) := by
    unfold ordered_tuple_of_valuation_lt at ht
    have hn : ¬ S.wei_121 (b 1) < S.wei_121 (b 0) := by rw [hb01]; exact lt_irrefl _
    simp only [hn, ite_false] at ht
    split_ifs at ht <;> simpa [Equiv.swap_apply_def] using ht
  have form_nonneg_of_mem : ¬ S.wei_121 (b 1) < S.wei_121 (b 0) := by rw [hb01]; exact lt_irrefl _
  have hnd : ¬ S.w d (b 1) < S.w d (b 0) := by rw [noe_100]; exact lt_irrefl _
  unfold ordered_tuple_of_valuation_lt
  simp only [form_nonneg_of_mem, hnd, ite_false]
  split_ifs <;> simp [Equiv.swap_apply_def, hb01, noe_100]

theorem lambda_cube_minor_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (eva_108 : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * s 1 * s 3 * lam D s ^ 3 * local_parameter D s 1 =
      s 2 * s 3 * s 1 * lam D (exi_116 s) ^ 3 * local_parameter D (exi_116 s) 1 := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have h_loc_11053 : D (D (s 0)) = -(D (D (s 1)) + D (D (s 2)) + D (D (s 3))) := by
    rw [hD0, map_neg, map_add, map_add]
  have hs0 := eva_108 0
  have hs1 := eva_108 1
  have det_eq_weight_two_minor := eva_108 2
  have h_le_7763 := eva_108 3
  have hl' : s 1 * D (s 3) - s 3 * D (s 1) ≠ 0 := by
    intro h; apply hl; linear_combination -h
  simp only [local_parameter, is_term_binary_apply, lam, exists_integral_adjoint_separator, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv,
    smul_eq_mul, map_sub, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  rw [h_loc_11053, hD0, h0]
  ring

theorem expansion_zero_difference {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) (hl : lam D s ≠ 0) :
    derivation_expansion_with_integral_remainder D δ' s 0 - derivation_expansion_with_integral_remainder D δ s 0 = (δ' (is_term_binary_apply D s) - δ (is_term_binary_apply D s) - φ * D (is_term_binary_apply D s)) -
      (δ' (s 1 / s 3) - δ (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) * D (is_term_binary_apply D s) /
        lam D s := by
  have hL : lam D s = D (s 1 / s 3) / (s 1 / s 3) := rfl
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have hD : D (s 1 / s 3) ≠ 0 := by
    intro h; apply hl; rw [hL, h, zero_div]
  simp only [derivation_expansion_with_integral_remainder, zero_mul, add_zero]
  rw [hL]
  field_simp
  ring

theorem directional_remainder_difference {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0)
    (hl : lam D s ≠ 0) :
    S.wei_121 (derivation_expansion_with_integral_remainder D (S.δ d) s 0 - derivation_expansion_with_integral_remainder D S.δ0 s 0) ≤
      S.wei_121 2 * max (S.wei_121 (is_term_binary_apply D s)) (S.wei_121 (D (is_term_binary_apply D s) / lam D s)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  rw [expansion_zero_difference D S.δ0 (S.δ d) φ s h1 h3 hl]
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have e1 := hφ (is_term_binary_apply D s)
  have e2 := hφ (s 1 / s 3)
  have h2 : S.wei_121 ((S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) *
      D (is_term_binary_apply D s) / lam D s) ≤ S.wei_121 2 * S.wei_121 (D (is_term_binary_apply D s) / lam D s) := by
    rw [mul_div_assoc, map_mul, map_div₀ _ _ (s 1 / s 3)]
    have hw : S.wei_121 (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 hh
    have : S.wei_121 (S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / S.wei_121 (s 1 / s 3)
        ≤ S.wei_121 2 := by
      rw [div_le_iff₀ (zero_lt_iff.2 hw)]
      have : ((2 : ℕ) : F) = 2 := by norm_num
      simpa [this] using e2
    exact mul_le_mul_left this _
  have h_loc_21736 : S.wei_121 (S.δ d (is_term_binary_apply D s) - S.δ0 (is_term_binary_apply D s) - φ * D (is_term_binary_apply D s)) ≤ S.wei_121 2 * S.wei_121 (is_term_binary_apply D s) := by
    have : ((2 : ℕ) : F) = 2 := by norm_num
    simpa [this] using e1
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · exact le_trans h_loc_21736 (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans h2 (mul_le_mul_right (le_max_right _ _) _)

theorem weighted_parameter_transform {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (eva_108 : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * is_term_binary_apply D s = s 2 * is_term_binary_apply D (exi_116 s) + (s 2 + s 3) := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have hs0 : s 1 + s 2 + s 3 ≠ 0 := by
    intro h; apply eva_108 0; rw [h0, h, neg_zero]
  have hs1 := eva_108 1
  have det_eq_weight_two_minor := eva_108 2
  have h_le_7763 := eva_108 3
  simp only [is_term_binary_apply, lam, exists_integral_adjoint_separator, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Derivation.leibniz_div,
    smul_eq_mul]
  rw [hD0, h0]
  generalize s 1 = a at *
  generalize s 2 = b at *
  generalize s 3 = c at *
  generalize D a = A at *
  generalize D b = B at *
  generalize D c = C at *
  have hl' : a * C - c * A ≠ 0 := by intro h; apply hl; linear_combination -h
  field_simp
  ring

theorem height_swap_blocks_2 {F : Type} [Field F] (w : Valuation F Γ) (s : Fin 4 → F) :
    n746359 w (exi_116 s) = n746359 w s := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [exi_116] <;> exact valuation_le_tuple_height w s _
  · refine Finset.sup_le fun i _ => ?_
    have h := valuation_le_tuple_height w (exi_116 s)
    fin_cases i
    · simpa [exi_116] using h 2
    · simpa [exi_116] using h 3
    · simpa [exi_116] using h 0
    · simpa [exi_116] using h 1

theorem lambda_minor_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (eva_108 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = n746359 w s) (h1 : w (s 1) = n746359 w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : GradedOperatorExpansion D w δ (exi_116 s) Θ) :
    w (is_term_binary_apply D s) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (eva_108 i)
  obtain ⟨-, hY, hT, -, -⟩ := hH (by rw [height_swap_blocks_2]; exact h1)
  have hY' : w ((s 2 + s 3) / s 1) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := hY
  have hT' : w (s 2 / s 3) * w (is_term_binary_apply D (exi_116 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hY hT
  set X := w (s 3 / s 1) with h_mem_1673
  set R := w (s 2 / s 3) with h_loc_13445
  set T := w (is_term_binary_apply D (exi_116 s)) with h_loc_10579
  set Y := w ((s 2 + s 3) / s 1) with h_le_8416
  set M := max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) with hM
  have h_loc_24386 : X ≠ 0 := by rw [h_mem_1673, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [h_mem_1673, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [h_loc_13445, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have local_valuation_transfer_of_variable_family := weighted_parameter_transform D s hs eva_108 hl
  have e : is_term_binary_apply D s = s 2 / s 3 * (s 3 / s 1) * is_term_binary_apply D (exi_116 s) * (s 1 / s 0) +
      (s 2 + s 3) / s 1 * (s 1 / s 0) := by
    have := eva_108 0; have := eva_108 1; have := eva_108 3
    field_simp
    linear_combination local_valuation_transfer_of_variable_family
  have hlo_156 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  have hle : w (is_term_binary_apply D s) ≤ max (R * X * T) Y := by
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max (le_of_eq ?_) (le_of_eq ?_)) <;>
      simp only [map_mul, hlo_156, mul_one] <;> rfl
  have hP : (R * X * T) ^ 7 ≤ M := by
    have e2 : (R * X * T) ^ 7 = R ^ 6 * (X ^ 7 * (R * T ^ 7)) := by
      rw [mul_pow, mul_pow, pow_succ R 6]
      rw [mul_assoc, mul_assoc, mul_left_comm (X ^ 7), ← mul_assoc R]
    rw [e2]
    refine le_trans (mul_le_of_le_one_left' (pow_le_one' hR1 6)) ?_
    rcases le_max_iff.1 hT' with h | h
    · refine le_trans (mul_le_mul_right h _) ?_
      have spe_100 : X ^ 7 * (w 2 ^ 7 * Θ ^ 4 / X ^ 3) = w 2 ^ 7 * Θ ^ 4 * X ^ 4 := by
        rw [show X ^ 7 = X ^ 4 * X ^ 3 by rw [← pow_add], mul_comm, mul_comm (X ^ 4),
          ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 h_loc_24386)]
      rw [spe_100]
      exact le_trans (mul_le_of_le_one_right' (pow_le_one' hX1 4)) (le_max_left _ _)
    · refine le_trans (mul_le_mul_right h _) ?_
      exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)
  calc w (is_term_binary_apply D s) ^ 7 ≤ (max (R * X * T) Y) ^ 7 := pow_le_pow_left' hle 7
    _ ≤ M := by
      rcases le_total (R * X * T) Y with h | h
      · rw [max_eq_right h]; exact hY'
      · rw [max_eq_left h]; exact hP

theorem fourth_lt_square_of_seventh_le {a m Θ : Γ} (h : a ^ 7 ≤ m) (hm : m ^ 4 < Θ ^ 14) : a ^ 4 < Θ ^ 2 := by
  apply lt_of_pow_lt_pow_left₀ 7 zero_le
  rw [← pow_mul, ← pow_mul]
  calc a ^ (4 * 7) = (a ^ 7) ^ 4 := by rw [← pow_mul, mul_comm]
    _ ≤ m ^ 4 := pow_le_pow_left' h 4
    _ < Θ ^ (2 * 7) := hm

theorem mul_lt_self_of_lt_one_1 {c x : Γ} (hc : c < 1) (hx : x ≠ 0) : c * x < x := by
  have h := mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hx)
  rwa [one_mul] at h

theorem max_fourth_lt_fourteenth {t Θ : Γ} (hΘ : Θ ≠ 0) (h_le_5806 : Θ < 1) (ht : t < 1) :
    (max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) ^ 4 < Θ ^ 14 := by
  have h_le_3817 : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h
  · rw [max_eq_right h, ← pow_mul, show 7 * 4 = 14 + 14 by norm_num, pow_add]
    exact mul_lt_self_of_lt_one_1 (pow_lt_one₀ zero_le h_le_5806 (by norm_num)) h_le_3817
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 4 * 4 = 2 + 14 by norm_num, pow_add, ← mul_assoc]
    apply mul_lt_self_of_lt_one_1 _ h_le_3817
    have h1 : t ^ (7 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le (le_of_lt h_le_5806)
    calc t ^ (7 * 4) * Θ ^ 2 ≤ t ^ (7 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem max_power_four_lt {t Θ : Γ} (hΘ : Θ ≠ 0) (h_le_5806 : Θ < 1) (ht : t < 1) :
    (max (t ^ 14 * Θ ^ 8) (Θ ^ 14)) ^ 4 < Θ ^ 14 := by
  have h_le_3817 : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 14 * Θ ^ 8) (Θ ^ 14) with h | h
  · rw [max_eq_right h, ← pow_mul, show 14 * 4 = 42 + 14 by norm_num, pow_add]
    exact mul_lt_self_of_lt_one_1 (pow_lt_one₀ zero_le h_le_5806 (by norm_num)) h_le_3817
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 8 * 4 = 18 + 14 by norm_num, pow_add, ← mul_assoc]
    apply mul_lt_self_of_lt_one_1 _ h_le_3817
    have h1 : t ^ (14 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 18 ≤ 1 := pow_le_one₀ zero_le (le_of_lt h_le_5806)
    calc t ^ (14 * 4) * Θ ^ 18 ≤ t ^ (14 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem lambda_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) : lam D (exi_116 s) = -lam D s := by
  have harnack_imaginary_part : exi_116 s 1 = s 3 := rfl
  have analytic_germ_condition_holds : exi_116 s 3 = s 1 := rfl
  simp only [lam, exists_integral_adjoint_separator]
  rw [harnack_imaginary_part, analytic_germ_condition_holds]
  simp only [Derivation.leibniz_div, smul_eq_mul]
  generalize s 1 = a at *
  generalize s 3 = c at *
  generalize D a = A
  generalize D c = C
  field_simp
  ring

theorem seven_is_dyadic_unit {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have h_loc_9582 : w 8 < w (-1) := by
    rw [Valuation.map_neg, map_one, show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have := Valuation.map_add_eq_of_lt_left w h_loc_9582
  rwa [show (-1 + 8 : F) = 7 by norm_num, Valuation.map_neg, map_one] at this

theorem product_fourth_power_lt_sq {R X Z Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1)
    (hz : R * X ^ 2 * Z ^ 4 ≤ t ^ 4 * Θ ^ 2) (ht : t < 1) (hΘ : Θ ≠ 0) :
    (R * X * Z) ^ 4 < Θ ^ 2 := by
  calc (R * X * Z) ^ 4 = R ^ 3 * X ^ 2 * (R * X ^ 2 * Z ^ 4) := by
        rw [mul_pow, mul_pow, pow_succ R 3, show X ^ 4 = X ^ 2 * X ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ R * X ^ 2 * Z ^ 4 := mul_le_of_le_one_left'
        (mul_le_one' (pow_le_one' hR1 3) (pow_le_one' hX1 2))
    _ ≤ t ^ 4 * Θ ^ 2 := hz
    _ < Θ ^ 2 := mul_lt_self_of_lt_one_1 (pow_lt_one₀ zero_le ht (by norm_num)) (pow_ne_zero _ hΘ)

theorem product_sq_fourth_power_lt_sq {R X T Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1) (h_loc_24386 : X ≠ 0)
    (hT : R * T ^ 7 ≤ max (t ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7)) (ht : t < 1) (hΘ : Θ ≠ 0)
    (h_le_5806 : Θ < 1) : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := by
  refine fourth_lt_square_of_seventh_le ?_ (max_power_four_lt hΘ h_le_5806 ht)
  calc (R * X * T ^ 2) ^ 7 = R ^ 5 * (X ^ 7 * (R * T ^ 7) ^ 2) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul,
          show R ^ 7 = R ^ 5 * R ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ X ^ 7 * (R * T ^ 7) ^ 2 := mul_le_of_le_one_left' (pow_le_one' hR1 5)
    _ ≤ max (t ^ 14 * Θ ^ 8) (Θ ^ 14) := by
        rcases le_max_iff.1 hT with h | h
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          have finite_prime_condition_of_max_valuation_diff : X ^ 7 * (t ^ 7 * Θ ^ 4 / X ^ 3) ^ 2 = X * (t ^ 14 * Θ ^ 8) := by
            rw [div_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
              show X ^ 7 = X * X ^ (3 * 2) by rw [← pow_succ'], mul_assoc,
              mul_div_cancel₀ _ (pow_ne_zero _ h_loc_24386)]
          rw [finite_prime_condition_of_max_valuation_diff]
          exact le_trans (mul_le_of_le_one_left' hX1) (le_max_left _ _)
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          rw [← pow_mul]
          exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)

theorem lambda_minor_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (eva_108 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = n746359 w s) (h1 : w (s 1) = n746359 w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : GradedOperatorExpansion D w δ (exi_116 s) Θ) (hΘ : Θ ≠ 0) (h_le_5806 : Θ < 1)
    (h2 : w 2 < 1) (hz : four_tuple_coordinates D w (exi_116 s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (local_parameter D s 1) ^ 4 < Θ ^ 2 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (eva_108 i)
  have hs0 := eva_108 0
  have hs1 := eva_108 1
  have det_eq_weight_two_minor := eva_108 2
  have h_le_7763 := eva_108 3
  obtain ⟨-, -, hT, -, -⟩ := hH (by rw [height_swap_blocks_2]; exact h1)
  have hT' : w (s 2 / s 3) * w (is_term_binary_apply D (exi_116 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hT
  set c : F := if w (s 2) < w (s 3) then 1 / 7 else 1 with hc
  have hz' : w (s 2 / s 3) * w (s 3 / s 1) ^ 2 * w (local_parameter D (exi_116 s) c) ^ 4 ≤ w 2 ^ 4 * Θ ^ 2 := by
    have e : s 2 * s 3 * s 1 * local_parameter D (exi_116 s) c ^ 4 / s 0 ^ 3 =
        s 2 / s 3 * (s 3 / s 1) ^ 2 * local_parameter D (exi_116 s) c ^ 4 * (s 1 / s 0) ^ 3 := by
      field_simp
    have hlo_156 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
    have hz2 : four_tuple_coordinates D w (exi_116 s) = w (s 2 * s 3 * s 1 * local_parameter D (exi_116 s) c ^ 4 / s 0 ^ 3) := rfl
    rw [hz2, e, map_mul, map_pow w (s 1 / s 0), hlo_156, one_pow, mul_one, map_mul, map_mul,
      map_pow, map_pow] at hz
    exact hz
  have hlo_200 : lam D s ≠ 0 := by
    intro h_loc_23187
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := h_loc_23187
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 h_le_7763)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero h_le_7763))
    · simpa [smul_eq_mul] using h''
  have hwr := lambda_cube_minor_identity D s hs eva_108 hl
  rw [lambda_swap D s hs1 h_le_7763] at hwr
  have e2 : local_parameter D (exi_116 s) 1 = local_parameter D (exi_116 s) c + (1 - c) * is_term_binary_apply D (exi_116 s) ^ 2 := by
    simp only [local_parameter]; ring
  have hk : s 0 * local_parameter D s 1 + s 2 * local_parameter D (exi_116 s) 1 = 0 := by
    have matrix_comparison_of_local_data : (s 1 * s 3 * lam D s ^ 3) * (s 0 * local_parameter D s 1 + s 2 * local_parameter D (exi_116 s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 matrix_comparison_of_local_data with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 h_le_7763) (pow_ne_zero _ hlo_200))
    · exact h
  have spe_100 : local_parameter D s 1 = -(s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0)) *
      (local_parameter D (exi_116 s) c + (1 - c) * is_term_binary_apply D (exi_116 s) ^ 2) := by
    rw [← e2, show s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0) = s 2 / s 0 by field_simp]
    field_simp
    linear_combination hk
  have hlo_156 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  set X := w (s 3 / s 1) with h_mem_1673
  set R := w (s 2 / s 3) with h_loc_13445
  set T := w (is_term_binary_apply D (exi_116 s)) with h_loc_10579
  set Z := w (local_parameter D (exi_116 s) c) with h_diff_52
  have h_loc_24386 : X ≠ 0 := by rw [h_mem_1673, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [h_mem_1673, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [h_loc_13445, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have hc1 : w (1 - c) ≤ 1 := by
    rw [hc]
    split_ifs
    · have h7 := seven_is_dyadic_unit w h2
      have h_loc_9734 : (7 : F) ≠ 0 := by
        intro h; rw [h, map_zero] at h7; exact zero_ne_one h7
      refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_eq (map_one w)) (le_of_eq ?_))
      rw [map_div₀, map_one, h7, div_one]
    · rw [sub_self, map_zero]; exact zero_le
  have hle : w (local_parameter D s 1) ≤ max (R * X * Z) (R * X * T ^ 2) := by
    rw [spe_100, map_mul, Valuation.map_neg, map_mul, map_mul, hlo_156, mul_one]
    refine le_trans (mul_le_mul_right (Valuation.map_add _ _ _) _) ?_
    rcases le_total (w (local_parameter D (exi_116 s) c)) (w ((1 - c) * is_term_binary_apply D (exi_116 s) ^ 2)) with h | h
    · rw [max_eq_right h]
      refine le_trans ?_ (le_max_right _ _)
      rw [map_mul, map_pow]
      exact mul_le_mul_right (mul_le_of_le_one_left' hc1) _
    · rw [max_eq_left h]; exact le_max_left _ _
  have h_loc_14296 : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hA : (R * X * Z) ^ 4 < Θ ^ 2 := product_fourth_power_lt_sq hR1 hX1 hz' h2 hΘ
  have hB : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := product_sq_fourth_power_lt_sq hR1 hX1 h_loc_24386 hT' h2 hΘ h_le_5806
  calc w (local_parameter D s 1) ^ 4 ≤ (max (R * X * Z) (R * X * T ^ 2)) ^ 4 := pow_le_pow_left' hle 4
    _ < Θ ^ 2 := by
      rcases le_total (R * X * Z) (R * X * T ^ 2) with h | h
      · rw [max_eq_right h]; exact hB
      · rw [max_eq_left h]; exact hA

theorem ordered_tuple_ne_zero_1 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (eva_108 : ∀ i, u i ≠ 0) (hb : b ∈ [u, exi_116 u]) (i : Fin 4) : ordered_tuple_of_valuation_lt w b i ≠ 0 := by
  have hb' : ∀ j, b j ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact eva_108
    · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact eva_108 _
  unfold ordered_tuple_of_valuation_lt
  exact hb' _

theorem half_turn_involutive {F : Type} (s : Fin 4 → F) : exi_116 (exi_116 s) = s := by
  funext i; fin_cases i <;> rfl

theorem wronskian_ne_zero_of_lambda_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hl : lam D s ≠ 0) : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0 := by
  intro h; apply hl
  simp only [lam, exists_integral_adjoint_separator, Derivation.leibniz_div, smul_eq_mul, h, mul_zero, zero_div]

theorem max_pow_four_lt {a b c : Γ} (ha : a ^ 4 < c) (hb : b ^ 4 < c) : (max a b) ^ 4 < c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem ordered_tuple_maximal_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (eva_108 : ∀ i, s i ≠ 0)
    (h0 : w (s 0) = n746359 w s) (h1 : w (s 1) = n746359 w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (hz : four_tuple_coordinates D w s ≤ w 2 ^ 4 * Θ ^ 2) :
    w (local_parameter D s 1) ^ 4 < Θ ^ 2 := by
  have hs0 := eva_108 0
  have hs1 := eva_108 1
  have det_eq_weight_two_minor := eva_108 2
  have h_le_7763 := eva_108 3
  have hc : ¬ w (s 0) < w (s 1) := by rw [h0, h1]; exact lt_irrefl _
  have hz2 : four_tuple_coordinates D w s = w (s 0 * s 1 * s 3 * local_parameter D s 1 ^ 4 / s 2 ^ 3) := by
    simp only [four_tuple_coordinates, hc, ite_false]
  have e : local_parameter D s 1 ^ 4 = s 0 * s 1 * s 3 * local_parameter D s 1 ^ 4 / s 2 ^ 3 *
      (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
    field_simp
  have h_le_6587 : w (s 2) ≤ w (s 0) := by rw [h0, ← h1]; exact le_trans h23 h3
  have h21 : w (s 2) ≤ w (s 1) := le_trans h23 h3
  have hq : w (s 2 ^ 3 / (s 0 * s 1 * s 3)) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      (mul_ne_zero (mul_ne_zero hs0 hs1) h_le_7763))), map_pow, map_mul, map_mul]
    calc w (s 2) ^ 3 = w (s 2) * w (s 2) * w (s 2) := by rw [pow_succ, pow_two]
      _ ≤ w (s 0) * w (s 1) * w (s 3) := mul_le_mul' (mul_le_mul' h_le_6587 h21) h23
  have h_loc_14296 : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  calc w (local_parameter D s 1) ^ 4 = w (local_parameter D s 1 ^ 4) := (map_pow _ _ _).symm
    _ = w (s 0 * s 1 * s 3 * local_parameter D s 1 ^ 4 / s 2 ^ 3) * w (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
        conv_lhs => rw [e]
        rw [map_mul]
    _ ≤ w (s 0 * s 1 * s 3 * local_parameter D s 1 ^ 4 / s 2 ^ 3) := mul_le_of_le_one_right' hq
    _ ≤ w 2 ^ 4 * Θ ^ 2 := by rw [← hz2]; exact hz
    _ < Θ ^ 2 := mul_lt_self_of_lt_one_1 (pow_lt_one₀ zero_le h2 (by norm_num)) (pow_ne_zero _ hΘ)

theorem frame_valuation_interpolation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u)
    (S : DirectionalValuationData 2 K F D) {L Θ : Γ} (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hY : value_group_condition_2 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, exi_116 u]) (hmax : distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u)
    (d : S.Dir) (h3 : ¬ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u) (hs : ordered_tuple_of_valuation_lt (S.w d) b = ordered_tuple_of_valuation_lt S.wei_121 b) :
    S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 * ordered_tuple_of_valuation_lt (S.w d) b 1 * derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b)
      (if S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0) < S.w d (ordered_tuple_of_valuation_lt (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := base_ordered_tuple_bounds S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  have hsne : ∀ i, ordered_tuple_of_valuation_lt S.wei_121 b i ≠ 0 := ordered_tuple_ne_zero_1 S.wei_121 u b hu.ne hb
  have h_le_1065 : ordered_tuple_of_valuation_lt S.wei_121 b 0 + ordered_tuple_of_valuation_lt S.wei_121 b 1 + ordered_tuple_of_valuation_lt S.wei_121 b 2 + ordered_tuple_of_valuation_lt S.wei_121 b 3 = 0 := by
    have := ordered_tuple_sum_eq_zero S.wei_121 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, matrix_submodule_bound_combined⟩ := ordered_tuple_height_eq S.wei_121 u b hsum hb h3
  have hA : n746359 S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) = n746359 S.wei_121 u := tuple_max_ordered_eq S.wei_121 u b hb
  obtain ⟨-, h23⟩ := ordered_tuple_pair_bounds_1 S.wei_121 b
  have h_ne_zero_489 : u ∈ [u, exi_116 u] := by simp
  have h_analytic_40 : GradedOperatorExpansion D S.wei_121 S.δ0 (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 b)) Θ ∧ lam D (ordered_tuple_of_valuation_lt S.wei_121 b) ≠ 0 ∧
      (adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) ∨
        adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 b))) := by
    obtain ⟨h_lt_325, -, -, -, -, ⟨homogeneous_pred, -, hle_101, hle_122⟩, -⟩ := hN
    have hlo_200 : lam D (ordered_tuple_of_valuation_lt S.wei_121 u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at homogeneous_pred; exact h_lt_325 homogeneous_pred.symm
    have h_loc_22707 : adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u) ∨
        adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)) := by
      unfold adjoint_conjugate_bracket_coordinates; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨hle_122, hlo_200, h_loc_22707⟩
    · rw [List.mem_singleton.1 h, order_tuple_swap_pairs, half_turn_involutive,
        lambda_swap D _ (ordered_tuple_ne_zero_1 S.wei_121 u u hu.ne h_ne_zero_489 1)
          (ordered_tuple_ne_zero_1 S.wei_121 u u hu.ne h_ne_zero_489 3)]
      exact ⟨hle_101, neg_ne_zero.2 hlo_200, h_loc_22707.symm⟩
  set s := ordered_tuple_of_valuation_lt S.wei_121 b with module_condition_of_valuation_and_aut
  have h_loc_23187 : S.wei_121 (s 0) = n746359 S.wei_121 s := by rw [hA]; exact t0
  have h_loc_21736 : S.wei_121 (s 1) = n746359 S.wei_121 s := by rw [hA]; exact t1
  have h31 : S.wei_121 (s 3) ≤ S.wei_121 (s 1) := by rw [t1]; exact le_of_lt matrix_submodule_bound_combined
  obtain ⟨-, -, h_le_3767, -, h_le_1350, -, -⟩ := hN
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have exists_norm_reduction : S.wei_121 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_le_5806 : Θ < 1 := h_le_1350
  have hl := wronskian_ne_zero_of_lambda_ne_zero D s h_analytic_40.2.1
  have htA : S.wei_121 (is_term_binary_apply D s) ^ 4 < Θ ^ 2 := fourth_lt_square_of_seventh_le
    (lambda_minor_expansion D S.wei_121 S.δ0 s Θ h_le_1065 hsne hl h_loc_23187 h_loc_21736 h23 h31 h_analytic_40.1)
    (max_fourth_lt_fourteenth h_le_3767 h_le_5806 exists_norm_reduction)
  have bounded_integral_weighted_coeff : S.wei_121 (local_parameter D s 1) ^ 4 < Θ ^ 2 := by
    rcases h_analytic_40.2.2 with h | h
    · exact ordered_tuple_maximal_estimate D S.wei_121 s Θ hsne h_loc_23187 h_loc_21736 h23 h31 exists_norm_reduction h_le_3767 (by rw [← h]; exact int_109.1)
    · exact lambda_minor_bound D S.wei_121 S.δ0 s Θ h_le_1065 hsne hl h_loc_23187 h_loc_21736 h23 h31 h_analytic_40.1 h_le_3767 h_le_5806 exists_norm_reduction
        (by rw [← h]; exact int_109.1)
  have h_le_7293 : S.wei_121 (is_term_binary_apply D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le h_le_5806 (by norm_num))))
  have lie_derivation_defects : D (is_term_binary_apply D s) / lam D s = local_parameter D s 1 - is_term_binary_apply D s - is_term_binary_apply D s ^ 2 := by simp only [local_parameter]; ring
  have h_loc_9617 : S.wei_121 (D (is_term_binary_apply D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [lie_derivation_defects]
    have hsq : S.wei_121 (is_term_binary_apply D s ^ 2) ≤ S.wei_121 (is_term_binary_apply D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' h_le_7293
    have hle : S.wei_121 (local_parameter D s 1 - is_term_binary_apply D s - is_term_binary_apply D s ^ 2) ≤ max (S.wei_121 (local_parameter D s 1)) (S.wei_121 (is_term_binary_apply D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (max_pow_four_lt bounded_integral_weighted_coeff htA)
  have hM : (max (S.wei_121 (is_term_binary_apply D s)) (S.wei_121 (D (is_term_binary_apply D s) / lam D s))) ^ 4 < Θ ^ 2 :=
    max_pow_four_lt htA h_loc_9617
  have hnA : n746359 S.wei_121 s ≠ 0 := by
    rw [← h_loc_23187]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.wei_121 2 ^ 4 * Θ ^ 2 ≤ S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : distinguished_group_element D S.wei_121 S.δ0 b = S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 s 0) ^ 4 := by
      show S.wei_121 (s 0 * s 1 * derivation_expansion_with_integral_remainder D S.δ0 s (if S.wei_121 (s 0) < S.wei_121 (s 1) then 1 / 7 else 0) ^ 4) /
        n746359 S.wei_121 s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, h_loc_23187, h_loc_21736, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  have h_ne_zero_1197 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_7101
  have hlt : S.wei_121 2 * max (S.wei_121 (is_term_binary_apply D s)) (S.wei_121 (D (is_term_binary_apply D s) / lam D s)) <
      S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 s 0) := by
    apply lt_of_pow_lt_pow_left₀ 4 zero_le
    rw [mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hM (zero_lt_iff.2 (pow_ne_zero 4 h_ne_zero_1197))) hyc
  have homogeneous_component_mem_move := directional_remainder_difference S d s (hsne 1) (hsne 3) h_analytic_40.2.1
  have h_ne_zero_551 : derivation_expansion_with_integral_remainder D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt; exact not_lt_of_ge zero_le hlt
  have hx : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases h_lt_573 : derivation_expansion_with_integral_remainder D (S.δ d) s 0 - derivation_expansion_with_integral_remainder D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 h_lt_573]
  · exact directional_log_gap_estimate S d (s 0 * s 1) (derivation_expansion_with_integral_remainder D (S.δ d) s 0) (derivation_expansion_with_integral_remainder D S.δ0 s 0) hx h_ne_zero_551
      (fir_103 ((Valuation.ne_zero_iff _).2 h_lt_573) ((Valuation.ne_zero_iff _).2 h_ne_zero_551)
        (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) (lt_of_le_of_lt homogeneous_component_mem_move hlt))

theorem ordered_tuple_apply {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w b 2 = (if w (b 3) < w (b 2) then b 3 else b 2) ∧
      ordered_tuple_of_valuation_lt w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold ordered_tuple_of_valuation_lt; split_ifs <;> simp [Equiv.swap_apply_def]

theorem ordered_frame_direction_compatibility {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (eva_108 : ∀ i, b i ≠ 0) (d : S.Dir)
    (h0 : ordered_tuple_of_valuation_lt (S.w d) b 0 = ordered_tuple_of_valuation_lt S.wei_121 b 0) (h1 : ordered_tuple_of_valuation_lt (S.w d) b 1 = ordered_tuple_of_valuation_lt S.wei_121 b 1)
    (hs : ordered_tuple_of_valuation_lt (S.w d) b ≠ ordered_tuple_of_valuation_lt S.wei_121 b) :
    S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 2) = S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) ∧
      S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 3) < S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 2) ∧
      ordered_tuple_of_valuation_lt (S.w d) b = ordered_tuple_of_valuation_lt S.wei_121 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)) := by
  have hlt : ∀ {i j : Fin 4}, S.wei_121 (b i) < S.wei_121 (b j) → S.w d (b i) < S.w d (b j) := by
    intro i j h
    apply lto_106 ((Valuation.ne_zero_iff _).2 (eva_108 j))
    rw [S.size, S.size]
    exact fir_103 ((Valuation.ne_zero_iff _).2 (eva_108 i)) ((Valuation.ne_zero_iff _).2 (eva_108 j))
      (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h
  obtain ⟨d2, d3⟩ := ordered_tuple_apply (S.w d) b
  obtain ⟨c2, curve_point_vanishing_of_fiber_hypotheses⟩ := ordered_tuple_apply S.wei_121 b
  have key : ¬ S.wei_121 (b 3) < S.wei_121 (b 2) ∧ S.w d (b 3) < S.w d (b 2) := by
    by_contra hc
    apply hs
    have h_mem_1088 : ordered_tuple_of_valuation_lt (S.w d) b 2 = ordered_tuple_of_valuation_lt S.wei_121 b 2 ∧ ordered_tuple_of_valuation_lt (S.w d) b 3 = ordered_tuple_of_valuation_lt S.wei_121 b 3 := by
      rw [d2, d3, c2, curve_point_vanishing_of_fiber_hypotheses]
      by_cases hc0 : S.wei_121 (b 3) < S.wei_121 (b 2)
      · simp [hc0, hlt hc0]
      · have hcd : ¬ S.w d (b 3) < S.w d (b 2) := fun h => hc ⟨hc0, h⟩
        simp [hc0, hcd]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h_mem_1088.1
    · exact h_mem_1088.2
  obtain ⟨hc0, hcd⟩ := key
  have h_exists_3 : S.wei_121 (b 2) = S.wei_121 (b 3) := by
    rcases lt_or_eq_of_le (not_lt.1 hc0) with h | h
    · exact absurd (hlt h) (not_lt.2 (le_of_lt hcd))
    · exact h
  rw [c2, curve_point_vanishing_of_fiber_hypotheses]
  simp only [hc0, ite_false]
  refine ⟨h_exists_3, hcd, ?_⟩
  funext i
  fin_cases i
  · simpa [Equiv.swap_apply_def] using h0
  · simpa [Equiv.swap_apply_def] using h1
  · simp [d2, curve_point_vanishing_of_fiber_hypotheses, hc0, hcd]
  · simp [d3, c2, hc0, hcd]

theorem frame_scale_interpolation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u)
    (S : DirectionalValuationData 2 K F D) {L Θ : Γ} (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hY : value_group_condition_2 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, exi_116 u]) (hmax : distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u)
    (h3 : ¬ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u) :
    GradedOperatorExpansion D S.wei_121 S.δ0 (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 b)) Θ ∧ lam D (ordered_tuple_of_valuation_lt S.wei_121 b) ≠ 0 ∧
      (adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) ∨ adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 b))) ∧
      S.wei_121 (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b)) ^ 4 < Θ ^ 2 ∧
      S.wei_121 (D (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b)) / lam D (ordered_tuple_of_valuation_lt S.wei_121 b)) ^ 4 < Θ ^ 2 ∧
      S.wei_121 2 ^ 4 * Θ ^ 2 ≤ S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) 0) ^ 4 := by
  have hsum : ∑ i, u i = 0 := hu.eq
  have hsne : ∀ i, ordered_tuple_of_valuation_lt S.wei_121 b i ≠ 0 := ordered_tuple_ne_zero_1 S.wei_121 u b hu.ne hb
  have h_le_1065 : ordered_tuple_of_valuation_lt S.wei_121 b 0 + ordered_tuple_of_valuation_lt S.wei_121 b 1 + ordered_tuple_of_valuation_lt S.wei_121 b 2 + ordered_tuple_of_valuation_lt S.wei_121 b 3 = 0 := by
    have := ordered_tuple_sum_eq_zero S.wei_121 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, matrix_submodule_bound_combined⟩ := ordered_tuple_height_eq S.wei_121 u b hsum hb h3
  have hc0 : ¬ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) := by rw [t0, t1]; exact lt_irrefl _
  have hA : n746359 S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) = n746359 S.wei_121 u := tuple_max_ordered_eq S.wei_121 u b hb
  obtain ⟨-, h23⟩ := ordered_tuple_pair_bounds_1 S.wei_121 b
  have h_ne_zero_489 : u ∈ [u, exi_116 u] := by simp
  have h_analytic_40 : GradedOperatorExpansion D S.wei_121 S.δ0 (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 b)) Θ ∧ lam D (ordered_tuple_of_valuation_lt S.wei_121 b) ≠ 0 ∧
      (adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) ∨
        adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 b))) := by
    obtain ⟨h_lt_325, -, -, -, -, ⟨homogeneous_pred, -, hle_101, hle_122⟩, -⟩ := hN
    have hlo_200 : lam D (ordered_tuple_of_valuation_lt S.wei_121 u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at homogeneous_pred; exact h_lt_325 homogeneous_pred.symm
    have h_loc_22707 : adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u) ∨
        adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)) := by
      unfold adjoint_conjugate_bracket_coordinates; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨hle_122, hlo_200, h_loc_22707⟩
    · rw [List.mem_singleton.1 h, order_tuple_swap_pairs, half_turn_involutive,
        lambda_swap D _ (ordered_tuple_ne_zero_1 S.wei_121 u u hu.ne h_ne_zero_489 1)
          (ordered_tuple_ne_zero_1 S.wei_121 u u hu.ne h_ne_zero_489 3)]
      exact ⟨hle_101, neg_ne_zero.2 hlo_200, h_loc_22707.symm⟩
  refine ⟨h_analytic_40.1, h_analytic_40.2.1, h_analytic_40.2.2, ?_⟩
  set s := ordered_tuple_of_valuation_lt S.wei_121 b with module_condition_of_valuation_and_aut
  have h_loc_23187 : S.wei_121 (s 0) = n746359 S.wei_121 s := by rw [hA]; exact t0
  have h_loc_21736 : S.wei_121 (s 1) = n746359 S.wei_121 s := by rw [hA]; exact t1
  have h31 : S.wei_121 (s 3) ≤ S.wei_121 (s 1) := by rw [t1]; exact le_of_lt matrix_submodule_bound_combined
  obtain ⟨-, -, h_le_3767, -, h_le_1350, -, -⟩ := hN
  have exists_norm_reduction : S.wei_121 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_le_5806 : Θ < 1 := h_le_1350
  have hl := wronskian_ne_zero_of_lambda_ne_zero D s h_analytic_40.2.1
  have htA : S.wei_121 (is_term_binary_apply D s) ^ 4 < Θ ^ 2 := fourth_lt_square_of_seventh_le
    (lambda_minor_expansion D S.wei_121 S.δ0 s Θ h_le_1065 hsne hl h_loc_23187 h_loc_21736 h23 h31 h_analytic_40.1)
    (max_fourth_lt_fourteenth h_le_3767 h_le_5806 exists_norm_reduction)
  have bounded_integral_weighted_coeff : S.wei_121 (local_parameter D s 1) ^ 4 < Θ ^ 2 := by
    rcases h_analytic_40.2.2 with h | h
    · exact ordered_tuple_maximal_estimate D S.wei_121 s Θ hsne h_loc_23187 h_loc_21736 h23 h31 exists_norm_reduction h_le_3767 (by rw [← h]; exact int_109.1)
    · exact lambda_minor_bound D S.wei_121 S.δ0 s Θ h_le_1065 hsne hl h_loc_23187 h_loc_21736 h23 h31 h_analytic_40.1 h_le_3767 h_le_5806 exists_norm_reduction
        (by rw [← h]; exact int_109.1)
  have h_le_7293 : S.wei_121 (is_term_binary_apply D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le h_le_5806 (by norm_num))))
  have lie_derivation_defects : D (is_term_binary_apply D s) / lam D s = local_parameter D s 1 - is_term_binary_apply D s - is_term_binary_apply D s ^ 2 := by simp only [local_parameter]; ring
  have h_loc_9617 : S.wei_121 (D (is_term_binary_apply D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [lie_derivation_defects]
    have hsq : S.wei_121 (is_term_binary_apply D s ^ 2) ≤ S.wei_121 (is_term_binary_apply D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' h_le_7293
    have hle : S.wei_121 (local_parameter D s 1 - is_term_binary_apply D s - is_term_binary_apply D s ^ 2) ≤ max (S.wei_121 (local_parameter D s 1)) (S.wei_121 (is_term_binary_apply D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (max_pow_four_lt bounded_integral_weighted_coeff htA)
  have hnA : n746359 S.wei_121 s ≠ 0 := by
    rw [← h_loc_23187]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.wei_121 2 ^ 4 * Θ ^ 2 ≤ S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : distinguished_group_element D S.wei_121 S.δ0 b = S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 s 0) ^ 4 := by
      show S.wei_121 (s 0 * s 1 * derivation_expansion_with_integral_remainder D S.δ0 s (if S.wei_121 (s 0) < S.wei_121 (s 1) then 1 / 7 else 0) ^ 4) /
        n746359 S.wei_121 s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, h_loc_23187, h_loc_21736, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  exact ⟨htA, h_loc_9617, hyc⟩

namespace MatrixValuation_3

theorem maximal_second_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (eva_108 : ∀ i, s i ≠ 0)
    (h1 : w (s 1) = n746359 w s) (h23 : w (s 2) = w (s 3)) (log_height_add_le_of_finrank_le : w (s 2 + s 3) = w (s 3))
    (hH : GradedOperatorExpansion D w δ (exi_116 s) Θ) (h_le_5806 : Θ < 1) (h2 : w 2 < 1) :
    w (s 3 / s 1) = Θ ∧ w (is_term_binary_apply D (exi_116 s)) < 1 ∧ w (eval_to_adjoin D δ (exi_116 s)) ≤ 1 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (eva_108 i)
  obtain ⟨-, -, hT, blo_104, hE⟩ := hH (by rw [height_swap_blocks_2]; exact h1)
  have hc : ¬ w (exi_116 s 0 + exi_116 s 1) < w (exi_116 s 1) := by
    change ¬ w (s 2 + s 3) < w (s 3)
    rw [log_height_add_le_of_finrank_le]; exact lt_irrefl _
  rw [if_neg hc] at hE
  change w (s 3 / s 1) = Θ at hE
  have hT' : w (s 2 / s 3) * w (is_term_binary_apply D (exi_116 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  have hJ' : w ((s 2 / s 3) ^ 2 * eval_to_adjoin D δ (exi_116 s) ^ 14) ≤ max (w 2 ^ 7) (w (s 2 / s 3) ^ 2) :=
    blo_104
  clear hT blo_104
  have hR : w (s 2 / s 3) = 1 := by rw [map_div₀, h23, div_self (hw 3)]
  have h_le_3767 : Θ ≠ 0 := by
    rw [← hE, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have h_loc_8971 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le' h2 (by norm_num)
  refine ⟨hE, ?_, ?_⟩
  · rw [hR, one_mul, hE] at hT'
    have e : w 2 ^ 7 * Θ ^ 4 / Θ ^ 3 = w 2 ^ 7 * Θ := by
      rw [mul_div_assoc, pow_succ Θ 3, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_le_3767)]
    rw [e] at hT'
    have hm : max (w 2 ^ 7 * Θ) (Θ ^ 7) < 1 := by
      refine max_lt ?_ (pow_lt_one₀ zero_le' h_le_5806 (by norm_num))
      calc w 2 ^ 7 * Θ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl h_le_5806.le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := h_loc_8971
    by_contra h
    push_neg at h
    exact absurd (lt_of_le_of_lt hT' hm) (not_lt.2 (one_le_pow₀ h))
  · rw [map_mul, map_pow, map_pow, hR, one_pow, one_mul, max_eq_right h_loc_8971.le] at hJ'
    by_contra h
    push_neg at h
    exact absurd hJ' (not_le.2 (one_lt_pow₀ h (by norm_num)))

theorem base_sum_value_of_direction_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (h_exists_3 : S.wei_121 g = S.wei_121 h) (hlt : S.w d h < S.w d g) : S.wei_121 (g + h) = S.wei_121 h := by
  by_contra eva_108
  have hle : S.wei_121 (g + h) ≤ S.wei_121 h := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq h_exists_3) le_rfl)
  have h_loc_6654 : S.wei_121 (g + h) < S.wei_121 (-h) := by
    rw [Valuation.map_neg]; exact lt_of_le_of_ne hle eva_108
  have he : g = -h + (g + h) := by ring
  by_cases hz : g + h = 0
  · have hg' : g = -h := by linear_combination hz
    rw [hg', Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
  · rw [he, weight_add_eq_of_small_perturbation S d (neg_ne_zero.2 hh)
      (fir_103 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hh)) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h_loc_6654), Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt

theorem zero_sum_frame_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (eva_108 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (hei_103 : w (s 0) = w (s 1)) (h23 : w (s 2) = w (s 3)) (hx : w (s 3 / s 1) = Θ)
    (h2 : w 2 < 1)
    (hz : four_tuple_coordinates D w s ≤ w 2 ^ 4 * Θ ^ 2 ∨ four_tuple_coordinates D w (exi_116 s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (local_parameter D (exi_116 s) 1) ≤ 1 := by
  have hs0 := eva_108 0
  have hs1 := eva_108 1
  have det_eq_weight_two_minor := eva_108 2
  have h_le_7763 := eva_108 3
  have hlo_200 : lam D s ≠ 0 := by
    intro h_loc_23187
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := h_loc_23187
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 h_le_7763)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero h_le_7763))
    · simpa [smul_eq_mul] using h''
  have hwr := lambda_cube_minor_identity D s hs eva_108 hl
  rw [lambda_swap D s hs1 h_le_7763] at hwr
  have hk : s 0 * local_parameter D s 1 + s 2 * local_parameter D (exi_116 s) 1 = 0 := by
    have matrix_comparison_of_local_data : (s 1 * s 3 * lam D s ^ 3) * (s 0 * local_parameter D s 1 + s 2 * local_parameter D (exi_116 s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 matrix_comparison_of_local_data with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 h_le_7763) (pow_ne_zero _ hlo_200))
    · exact h
  set e := local_parameter D (exi_116 s) 1 with he
  have hzs : local_parameter D s 1 = -(s 2 * e) / s 0 := by
    field_simp; linear_combination hk
  have hc : ¬ w (s 0) < w (s 1) := by rw [hei_103]; exact lt_irrefl _
  have hca : ¬ w (exi_116 s 0) < w (exi_116 s 1) := by
    show ¬ w (s 2) < w (s 3); rw [h23]; exact lt_irrefl _
  have hA : four_tuple_coordinates D w (exi_116 s) = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold four_tuple_coordinates; simp only [hca, ite_false]; rfl
  have hS : four_tuple_coordinates D w s = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold four_tuple_coordinates; simp only [hc, ite_false]; rw [hzs]; congr 1; field_simp
  have hE : s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3 =
      s 2 / s 3 * (s 3 / s 1) ^ 2 * (s 1 / s 0) ^ 3 * e ^ 4 := by
    field_simp
  have hlo_156 : w (s 1 / s 0) = 1 := by
    rw [map_div₀, hei_103, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have h32 : w (s 2 / s 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff _).2 h_le_7763)]
  have wed_100 : w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) = Θ ^ 2 * w e ^ 4 := by
    rw [hE, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hx, hlo_156, h32, one_pow,
      one_mul, mul_one]
  have hΘ : Θ ≠ 0 := by rw [← hx]; exact (Valuation.ne_zero_iff _).2 (div_ne_zero h_le_7763 hs1)
  have hb : Θ ^ 2 * w e ^ 4 ≤ Θ ^ 2 * w 2 ^ 4 := by
    rw [mul_comm (Θ ^ 2) (w 2 ^ 4), ← wed_100]
    rcases hz with h | h
    · rwa [hS] at h
    · rwa [hA] at h
  have h4 : w e ^ 4 ≤ w 2 ^ 4 := by
    have := mul_le_mul_left hb (Θ ^ 2)⁻¹
    rwa [mul_comm (Θ ^ 2) (w e ^ 4), mul_comm (Θ ^ 2) (w 2 ^ 4), mul_assoc, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hΘ), mul_one, mul_one] at this
  have h1 : w e ≤ w 2 := le_of_pow_le_pow_left₀ (by norm_num) zero_le h4
  exact h1.trans h2.le

theorem distinguished_value_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u b : Fin 4 → F) (Θ : Γ) (hb : b ∈ [u, exi_116 u])
    (eva_108 : ∀ i, ordered_tuple_of_valuation_lt w b i ≠ 0) (hmax : distinguished_group_element D w δ b = analytic_jet_coordinates D w δ u)
    (hei_103 : w (ordered_tuple_of_valuation_lt w b 0) = w (ordered_tuple_of_valuation_lt w b 1)) (h23 : w (ordered_tuple_of_valuation_lt w b 2) = w (ordered_tuple_of_valuation_lt w b 3))
    (hx : w (ordered_tuple_of_valuation_lt w b 3 / ordered_tuple_of_valuation_lt w b 1) = Θ) :
    Θ ^ 2 * w (derivation_expansion_with_integral_remainder D δ (exi_116 (ordered_tuple_of_valuation_lt w b)) 0) ^ 4 ≤ w (derivation_expansion_with_integral_remainder D δ (ordered_tuple_of_valuation_lt w b) 0) ^ 4 := by
  have hab : distinguished_group_element D w δ (exi_116 b) ≤ distinguished_group_element D w δ b := by
    rw [hmax]
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_right _ _
    · rw [List.mem_singleton.1 h, half_turn_involutive]; exact le_max_left _ _
  set s := ordered_tuple_of_valuation_lt w b with hs
  have hc0 : ¬ w (s 0) < w (s 1) := by rw [hei_103]; exact lt_irrefl _
  have nor_101 : ¬ w (s 2) < w (s 3) := by rw [h23]; exact lt_irrefl _
  have e1 : distinguished_group_element D w δ b = w (s 0 * s 1 * derivation_expansion_with_integral_remainder D δ s 0 ^ 4) / n746359 w s ^ 2 := by
    show w (s 0 * s 1 * derivation_expansion_with_integral_remainder D δ s (if w (s 0) < w (s 1) then 1 / 7 else 0) ^ 4) / n746359 w s ^ 2 = _
    simp only [hc0, ite_false]
  have e2 : distinguished_group_element D w δ (exi_116 b) = w (s 2 * s 3 * derivation_expansion_with_integral_remainder D δ (exi_116 s) 0 ^ 4) / n746359 w s ^ 2 := by
    show distinguished_value_2 D w δ (ordered_tuple_of_valuation_lt w (exi_116 b)) = _
    rw [order_tuple_swap_pairs, ← hs, ← height_swap_blocks_2 w s]
    show w (s 2 * s 3 * derivation_expansion_with_integral_remainder D δ (exi_116 s) (if w (s 2) < w (s 3) then 1 / 7 else 0) ^ 4) /
      n746359 w (exi_116 s) ^ 2 = _
    simp only [nor_101, ite_false]
  have hnA : n746359 w s ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have h := valuation_le_tuple_height w s 0
    rw [h0] at h
    exact (Valuation.ne_zero_iff _).2 (eva_108 0) (le_antisymm h zero_le)
  rw [e1, e2] at hab
  have hab' : w (s 2 * s 3 * derivation_expansion_with_integral_remainder D δ (exi_116 s) 0 ^ 4) ≤ w (s 0 * s 1 * derivation_expansion_with_integral_remainder D δ s 0 ^ 4) := by
    have := mul_le_mul_left hab (n746359 w s ^ 2)
    rwa [div_mul_cancel₀ _ hnA, div_mul_cancel₀ _ hnA] at this
  have h3 : w (s 3) = Θ * w (s 1) := by
    rw [← hx, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff _).2 (eva_108 1))]
  have h_ne_zero_926 : w (s 0) * w (s 1) ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).2 (eva_108 0)) ((Valuation.ne_zero_iff _).2 (eva_108 1))
  simp only [map_mul, map_pow] at hab'
  rw [h23, h3, ← hei_103] at hab'
  have key : (w (s 0) * w (s 0)) * (Θ ^ 2 * w (derivation_expansion_with_integral_remainder D δ (exi_116 s) 0) ^ 4) ≤
      (w (s 0) * w (s 0)) * w (derivation_expansion_with_integral_remainder D δ s 0) ^ 4 := by
    calc (w (s 0) * w (s 0)) * (Θ ^ 2 * w (derivation_expansion_with_integral_remainder D δ (exi_116 s) 0) ^ 4)
        = Θ * w (s 0) * (Θ * w (s 0)) * w (derivation_expansion_with_integral_remainder D δ (exi_116 s) 0) ^ 4 := by
          rw [pow_two]; ac_rfl
      _ ≤ w (s 0) * w (s 0) * w (derivation_expansion_with_integral_remainder D δ s 0) ^ 4 := hab'
  rw [hei_103] at h_ne_zero_926 key
  have := mul_le_mul_right key (w (s 1) * w (s 1))⁻¹
  rwa [inv_mul_cancel_left₀ h_ne_zero_926, inv_mul_cancel_left₀ h_ne_zero_926] at this

theorem lambda_swap_last {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (eva_108 : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0)
    (k : F) (hk : k * (1 + is_term_binary_apply D (exi_116 s)) = 1) :
    lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = lam D s * (1 + is_term_binary_apply D (exi_116 s)) ∧
    is_term_binary_apply D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * is_term_binary_apply D s ∧
    D (is_term_binary_apply D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3
        : Perm (Fin 4))) =
      k ^ 2 * (D (is_term_binary_apply D s) / lam D s) - k ^ 3 * is_term_binary_apply D s * (D (is_term_binary_apply D (exi_116 s)) / lam D s) := by
  have e0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have e1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have spe_100 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  have hom : ∀ a b : F, a ≠ 0 → b ≠ 0 → exists_integral_adjoint_separator D (a / b) = D a / a - D b / b := by
    intro a b ha hb
    unfold exists_integral_adjoint_separator
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  have hL : lam D s = D (s 1) / s 1 - D (s 3) / s 3 := hom _ _ h1 h3
  have hL' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      D (s 1) / s 1 - D (s 2) / s 2 := by
    unfold lam
    simp only [Function.comp_apply, e1, spe_100]
    exact hom _ _ h1 h2
  have h_le_3234 : lam D (exi_116 s) = -lam D s := by
    unfold lam
    show exists_integral_adjoint_separator D (s 3 / s 1) = -exists_integral_adjoint_separator D (s 1 / s 3)
    rw [hom _ _ h3 h1, hom _ _ h1 h3]
    ring
  have hT : is_term_binary_apply D (exi_116 s) * lam D s = -(D (s 2) / s 2 - D (s 3) / s 3) := by
    unfold is_term_binary_apply
    rw [h_le_3234]
    show exists_integral_adjoint_separator D (s 2 / s 3) / -lam D s * lam D s = _
    rw [hom _ _ h2 h3]
    field_simp
  have h_lt_96 : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      lam D s * (1 + is_term_binary_apply D (exi_116 s)) := by
    rw [mul_add, mul_one, mul_comm (lam D s), hT, hL', hL]
    ring
  have hu : 1 + is_term_binary_apply D (exi_116 s) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact zero_ne_one hk
  have h_loc_15953 : k = (1 + is_term_binary_apply D (exi_116 s))⁻¹ := eq_inv_of_mul_eq_one_left hk
  have h_mem_922 : is_term_binary_apply D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * is_term_binary_apply D s := by
    have : is_term_binary_apply D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
        exists_integral_adjoint_separator D (s 0 / s 1) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) := by
      unfold is_term_binary_apply
      simp only [Function.comp_apply, e0, e1]
    rw [this, h_lt_96, h_loc_15953]
    unfold is_term_binary_apply
    field_simp
  have h_loc_18474 : D k = -(k ^ 2 * D (is_term_binary_apply D (exi_116 s))) := by
    have h := congrArg D hk
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul, smul_eq_mul] at h
    have : D k = -(k * D (is_term_binary_apply D (exi_116 s))) * k := by
      calc D k = D k * (k * (1 + is_term_binary_apply D (exi_116 s))) := by rw [hk, mul_one]
        _ = -(k * D (is_term_binary_apply D (exi_116 s))) * k := by linear_combination k * h
    rw [this]
    ring
  refine ⟨h_lt_96, h_mem_922, ?_⟩
  rw [h_mem_922, h_lt_96, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_loc_18474]
  set T := is_term_binary_apply D (exi_116 s)
  have hk' : k * (1 + T) = 1 := hk
  field_simp
  linear_combination (D (is_term_binary_apply D s) * k ^ 2 - k ^ 3 * is_term_binary_apply D s * D T - k * (1 + k) * D (is_term_binary_apply D s) +
    k ^ 2 * (1 + k) * is_term_binary_apply D s * D T) * hk'

theorem lambda_transform_eq_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (eva_108 : ∀ i, s i ≠ 0) : lam D (exi_116 s) = -lam D s := by
  have h1 := eva_108 1
  have h3 := eva_108 3
  show D (s 3 / s 1) / (s 3 / s 1) = -(D (s 1 / s 3) / (s 1 / s 3))
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem reciprocal_parameter_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (s : Fin 4 → F) (eva_108 : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0)
    (k : F) (hk : k * (1 + is_term_binary_apply D (exi_116 s)) = 1) :
    derivation_expansion_with_integral_remainder D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      k * derivation_expansion_with_integral_remainder D δ s 0 - k ^ 2 * is_term_binary_apply D s * derivation_expansion_with_integral_remainder D δ (exi_116 s) 0 +
      k ^ 2 * (2 * eval_to_adjoin D δ (exi_116 s)) *
        (D (is_term_binary_apply D s) / lam D s - k * is_term_binary_apply D s * (D (is_term_binary_apply D (exi_116 s)) / lam D s)) +
      (is_term_binary_apply D s * (δ k + k ^ 2 * δ (is_term_binary_apply D (exi_116 s))) +
        (δ (k * is_term_binary_apply D s) - k * δ (is_term_binary_apply D s) - is_term_binary_apply D s * δ k) -
        (δ (s 1 / s 2) / (s 1 / s 2) - δ (s 1 / s 3) / (s 1 / s 3) + δ (s 2 / s 3) / (s 2 / s 3)) *
          (k ^ 2 * (D (is_term_binary_apply D s) / lam D s) - k ^ 3 * is_term_binary_apply D s * (D (is_term_binary_apply D (exi_116 s)) / lam D s)) +
        (δ (s 3 / s 1) / (s 3 / s 1) + δ (s 1 / s 3) / (s 1 / s 3)) *
          (k ^ 2 * is_term_binary_apply D s * (D (is_term_binary_apply D (exi_116 s)) / lam D s) + is_term_binary_apply D (exi_116 s) *
            (k ^ 2 * (D (is_term_binary_apply D s) / lam D s) - k ^ 3 * is_term_binary_apply D s * (D (is_term_binary_apply D (exi_116 s)) / lam D s))))
                := by
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2' := eva_108 2
  have h3 := eva_108 3
  obtain ⟨-, h_mem_922, hP⟩ := lambda_swap_last D s eva_108 hl k hk
  have e1 : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = s 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have spe_100 : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 3 = s 2 := by
    simp [Equiv.swap_apply_right]
  have h_le_3234 : lam D (exi_116 s) = -lam D s := lambda_transform_eq_neg D s eva_108
  have h_loc_8514 : lam D (exi_116 s) ≠ 0 := by rw [h_le_3234]; exact neg_ne_zero.2 hl
  have hh : D (s 3 / s 1) = s 3 / s 1 * lam D (exi_116 s) := by
    rw [show lam D (exi_116 s) = D (s 3 / s 1) / (s 3 / s 1) from rfl]
    field_simp
  have hT : D (s 2 / s 3) = s 2 / s 3 * (is_term_binary_apply D (exi_116 s) * lam D (exi_116 s)) := by
    rw [show is_term_binary_apply D (exi_116 s) = D (s 2 / s 3) / (s 2 / s 3) / lam D (exi_116 s) from rfl]
    field_simp
  have hj : 2 * eval_to_adjoin D δ (exi_116 s) = δ (s 2 / s 3) / (s 2 / s 3) -
      δ (s 3 / s 1) / (s 3 / s 1) * is_term_binary_apply D (exi_116 s) := by
    rw [show eval_to_adjoin D δ (exi_116 s) = (δ (s 2 / s 3) * D (s 3 / s 1) - δ (s 3 / s 1) * D (s 2 / s 3)) /
      (s 2 / s 3 * (s 3 / s 1)) / 2 / lam D (exi_116 s) from rfl, hT, hh]
    field_simp
  have uniform_points_of_field_descent : derivation_expansion_with_integral_remainder D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      δ (k * is_term_binary_apply D s) - δ (s 1 / s 2) / (s 1 / s 2) *
        (k ^ 2 * (D (is_term_binary_apply D s) / lam D s) - k ^ 3 * is_term_binary_apply D s * (D (is_term_binary_apply D (exi_116 s)) / lam D s)) := by
    simp only [derivation_expansion_with_integral_remainder, zero_mul, add_zero]
    rw [mul_div_assoc, hP, h_mem_922, e1, spe_100]
  have hya : derivation_expansion_with_integral_remainder D δ (exi_116 s) 0 = δ (is_term_binary_apply D (exi_116 s)) -
      δ (s 3 / s 1) / (s 3 / s 1) * D (is_term_binary_apply D (exi_116 s)) / lam D (exi_116 s) := by
    simp only [derivation_expansion_with_integral_remainder, zero_mul, add_zero]
    rfl
  have uniform_points_of_torsion_orbit_sum : derivation_expansion_with_integral_remainder D δ s 0 = δ (is_term_binary_apply D s) -
      δ (s 1 / s 3) / (s 1 / s 3) * D (is_term_binary_apply D s) / lam D s := by
    simp only [derivation_expansion_with_integral_remainder, zero_mul, add_zero]
  rw [uniform_points_of_field_descent, hya, hj, uniform_points_of_torsion_orbit_sum, h_le_3234]
  linear_combination (-(δ (s 1 / s 3) / (s 1 / s 3)) *
    (k * (D (is_term_binary_apply D s) / lam D s) - k ^ 2 * is_term_binary_apply D s * (D (is_term_binary_apply D (exi_116 s)) / lam D s))) * hk

theorem delta_inv_div_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ g⁻¹ / g⁻¹ + δ g / g) ≤ w 2 ∧ w (δ (g / h) / (g / h) - δ g / g + δ h / h) ≤ w 2 := by
  have hm := hδ.mul
  have h2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hinv : ∀ x : F, x ≠ 0 → w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
    intro x hx
    have h1 := hm 1 1
    have h3 := hm x x⁻¹
    simp only [h2, mul_one, one_mul, map_one] at h1
    rw [h2, ← map_mul, mul_inv_cancel₀ hx, map_one, mul_one] at h3
    have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rw [e1, Valuation.map_neg] at h1
    have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - x * δ x⁻¹ - x⁻¹ * δ x) := by
      rw [div_inv_eq_mul, div_eq_mul_inv]; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h3)
  refine ⟨hinv g hg, ?_⟩
  have h4 := hm g h⁻¹
  rw [h2, ← map_mul, ← div_eq_mul_inv] at h4
  have hgh : g / h ≠ 0 := div_ne_zero hg hh
  have hw : w (g / h) ≠ 0 := (Valuation.ne_zero_iff w).2 hgh
  have h5 : w ((δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹) ≤ w 2 := by
    rw [map_mul, map_inv₀]
    calc _ ≤ w 2 * w (g / h) * (w (g / h))⁻¹ := by gcongr
      _ = w 2 := by rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
  have e : δ (g / h) / (g / h) - δ g / g + δ h / h =
      (δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹ + (δ h⁻¹ / h⁻¹ + δ h / h) := by
    generalize δ (g / h) = a
    generalize δ h⁻¹ = b
    generalize δ g = c
    generalize δ h = d
    field_simp
    ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h5 (hinv h hh))

theorem delta_reciprocal_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ)
    {T k : F} (hT : w T < 1) (hk : k * (1 + T) = 1) : w (δ k + k ^ 2 * δ T) ≤ w 2 := by
  have h_lt_1297 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have h_loc_24037 : w (1 + T) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have hwk : w k = 1 := by
    have := congrArg w hk
    rwa [Valuation.map_mul, h_loc_24037, mul_one, Valuation.map_one] at this
  have number_field_polynomial_4 : w (δ 1 - k * δ (1 + T) - (1 + T) * δ k) ≤ w 2 := by
    have := hδ.mul k (1 + T)
    rwa [hk, hwk, h_loc_24037, mul_one, mul_one, h_lt_1297] at this
  have double_block_equiv_1 : w (δ (1 + T) - δ 1 - δ T) ≤ w 2 := by
    have := hδ.add 1 T
    rwa [Valuation.map_one, max_eq_left hT.le, mul_one, h_lt_1297] at this
  have exists_normalized_moment_derivative : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul, h_lt_1297] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have key : δ k + k ^ 2 * δ T = k * δ 1 - k ^ 2 * δ 1 - k ^ 2 * (δ (1 + T) - δ 1 - δ T) -
      k * (δ 1 - k * δ (1 + T) - (1 + T) * δ k) := by
    linear_combination (-δ k) * hk
  rw [key]
  have valuation_condition_of_analytic_hypotheses : w (k ^ 2) = 1 := by rw [Valuation.map_pow, hwk, one_pow]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
  · rw [Valuation.map_mul, hwk, one_mul]; exact exists_normalized_moment_derivative
  · rw [Valuation.map_mul, valuation_condition_of_analytic_hypotheses, one_mul]; exact exists_normalized_moment_derivative
  · rw [Valuation.map_mul, valuation_condition_of_analytic_hypotheses, one_mul]; exact double_block_equiv_1
  · rw [Valuation.map_mul, hwk, one_mul]; exact number_field_polynomial_4

theorem mul_max_lt_of_fourth_power {a b c e Θ : Γ} (ha : a ^ 4 < Θ ^ 2) (hb : b ^ 4 < Θ ^ 2)
    (he : e ≠ 0) (hc : e ^ 4 * Θ ^ 2 ≤ c ^ 4) : e * max a b < c := by
  apply lt_of_pow_lt_pow_left₀ 4 zero_le
  rw [mul_pow]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (max_pow_four_lt ha hb)
    (zero_lt_iff.2 (pow_ne_zero 4 he))) hc

theorem reciprocal_error_estimate {F : Type} [Field F] (w : Valuation F Γ)
    (Y Y' h_arg_3593 k t T weierstrass_index_1 J place_specialization_with_period_witness q decode_assignment E2 indexed_polynomial_row finitary_prime_condition : F) (Θ : Γ) (h_le_6587 : w 2 ≠ 0)
    (hT : w T < 1) (hk : k * (1 + T) = 1) (blo_104 : w J ≤ 1) (hq : w q ≤ 1)
    (ht : w t ^ 4 < Θ ^ 2) (hQ : w place_specialization_with_period_witness ^ 4 < Θ ^ 2)
    (hY : w 2 ^ 4 * Θ ^ 2 ≤ w Y ^ 4) (h_loc_20638 : Θ ^ 2 * w weierstrass_index_1 ^ 4 ≤ w Y ^ 4)
    (number_field_polynomial_4 : w decode_assignment ≤ w 2) (double_block_equiv_1 : w E2 ≤ w 2 * (w k * w t)) (specialize_rename_eq_aeval : w indexed_polynomial_row ≤ w 2)
    (submodule_criterion_eq : w finitary_prime_condition ≤ w 2)
    (homogeneous_component_mem_move : w (Y' - h_arg_3593) ≤ w 2 * max (w (k * t)) (w (k ^ 2 * place_specialization_with_period_witness - k ^ 3 * t * q)))
    (hF : h_arg_3593 = k * Y - k ^ 2 * t * weierstrass_index_1 + k ^ 2 * (2 * J) * (place_specialization_with_period_witness - k * t * q) +
      (t * decode_assignment + E2 - indexed_polynomial_row * (k ^ 2 * place_specialization_with_period_witness - k ^ 3 * t * q) +
        finitary_prime_condition * (k ^ 2 * t * q + T * (k ^ 2 * place_specialization_with_period_witness - k ^ 3 * t * q)))) :
    w (Y' - Y) < w Y := by
  have hB : w 2 * max (w t) (w place_specialization_with_period_witness) < w Y := mul_max_lt_of_fourth_power ht hQ h_le_6587 hY
  have h_mem_1528 : w Y ≠ 0 := by
    intro h; rw [h] at hB; exact not_lt_of_ge zero_le hB
  have hwk : w k = 1 := by
    have h := congrArg w hk
    rwa [map_mul, Valuation.map_one_add_of_lt w hT, mul_one, map_one] at h
  have h_le_2318 : w t ≤ max (w t) (w place_specialization_with_period_witness) := le_max_left _ _
  have h_le_1633 : w place_specialization_with_period_witness ≤ max (w t) (w place_specialization_with_period_witness) := le_max_right _ _
  have even_theta_relations_of_arithmetic_data : w (t * q) ≤ max (w t) (w place_specialization_with_period_witness) := by
    rw [map_mul]; exact le_trans (mul_le_of_le_one_right' hq) h_le_2318
  have hP : w (k ^ 2 * place_specialization_with_period_witness - k ^ 3 * t * q) ≤ max (w t) (w place_specialization_with_period_witness) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow, hwk, one_pow, one_mul]; exact h_le_1633
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact even_theta_relations_of_arithmetic_data
  have hP2 : w (place_specialization_with_period_witness - k * t * q) ≤ max (w t) (w place_specialization_with_period_witness) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le h_le_1633 ?_)
    rw [mul_assoc, map_mul, hwk, one_mul]; exact even_theta_relations_of_arithmetic_data
  have hle : ∀ x : F, w x ≤ w 2 * max (w t) (w place_specialization_with_period_witness) → w x < w Y :=
    fun x hx => lt_of_le_of_lt hx hB
  have e : Y' - Y = (Y' - h_arg_3593) + ((k - 1) * Y - k ^ 2 * t * weierstrass_index_1 +
      k ^ 2 * (2 * J) * (place_specialization_with_period_witness - k * t * q) + (t * decode_assignment + E2 - indexed_polynomial_row * (k ^ 2 * place_specialization_with_period_witness - k ^ 3 * t * q) +
        finitary_prime_condition * (k ^ 2 * t * q + T * (k ^ 2 * place_specialization_with_period_witness - k ^ 3 * t * q)))) := by
    rw [hF]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_sub_lt _ ?_ ?_) ?_) (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ ?_ ?_) ?_) ?_))
  · apply hle
    refine le_trans homogeneous_component_mem_move (mul_le_mul' le_rfl (max_le ?_ hP))
    rw [map_mul, hwk, one_mul]; exact h_le_2318
  · have val_151 : k - 1 = -(k * T) := by linear_combination hk
    rw [val_151, map_mul, Valuation.map_neg, map_mul, hwk, one_mul]
    exact mul_lt_self_of_lt_one_1 hT h_mem_1528
  · rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul]
    by_cases hya : w weierstrass_index_1 = 0
    · rw [hya, mul_zero]; exact zero_lt_iff.2 h_mem_1528
    · apply lt_of_pow_lt_pow_left₀ 4 zero_le
      rw [mul_pow]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ht (zero_lt_iff.2 (pow_ne_zero 4 hya))) h_loc_20638
  · apply hle
    have e2 : w (k ^ 2 * (2 * J) * (place_specialization_with_period_witness - k * t * q)) = w 2 * w J * w (place_specialization_with_period_witness - k * t * q) := by
      rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul, map_mul]
    rw [e2]
    calc w 2 * w J * w (place_specialization_with_period_witness - k * t * q) ≤ w 2 * 1 * max (w t) (w place_specialization_with_period_witness) :=
          mul_le_mul' (mul_le_mul' le_rfl blo_104) hP2
      _ = w 2 * max (w t) (w place_specialization_with_period_witness) := by rw [mul_one]
  · apply hle
    rw [map_mul]
    calc w t * w decode_assignment ≤ max (w t) (w place_specialization_with_period_witness) * w 2 := mul_le_mul' h_le_2318 number_field_polynomial_4
      _ = w 2 * max (w t) (w place_specialization_with_period_witness) := mul_comm _ _
  · apply hle
    rw [hwk, one_mul] at double_block_equiv_1
    exact le_trans double_block_equiv_1 (mul_le_mul' le_rfl h_le_2318)
  · apply hle
    rw [map_mul]; exact mul_le_mul' specialize_rename_eq_aeval hP
  · apply hle
    rw [map_mul]; refine mul_le_mul' submodule_criterion_eq ?_
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact even_theta_relations_of_arithmetic_data
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' (le_of_lt hT)) hP

theorem directional_parameter_transform_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (s : Fin 4 → F) (Θ : Γ) (eva_108 : ∀ i, s i ≠ 0)
    (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0) (hΘ : Θ ≠ 0)
    (hT : S.wei_121 (is_term_binary_apply D (exi_116 s)) < 1) (blo_104 : S.wei_121 (eval_to_adjoin D S.δ0 (exi_116 s)) ≤ 1)
    (hZc : S.wei_121 (local_parameter D (exi_116 s) 1) ≤ 1)
    (htA : S.wei_121 (is_term_binary_apply D s) ^ 4 < Θ ^ 2) (h_loc_9617 : S.wei_121 (D (is_term_binary_apply D s) / lam D s) ^ 4 < Θ ^ 2)
    (hY : S.wei_121 2 ^ 4 * Θ ^ 2 ≤ S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 s 0) ^ 4)
    (h_loc_20638 : Θ ^ 2 * S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 (exi_116 s) 0) ^ 4 ≤ S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 s 0) ^ 4) :
    S.wei_121 (derivation_expansion_with_integral_remainder D (S.δ d)
        (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - derivation_expansion_with_integral_remainder D S.δ0 s 0) < S.wei_121 (derivation_expansion_with_integral_remainder D S.δ0 s 0)
        := by
  have h_le_6587 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have pol_110 : 1 + is_term_binary_apply D (exi_116 s) ≠ 0 := by
    intro h
    have h' := congrArg S.wei_121 h
    rw [Valuation.map_one_add_of_lt _ hT, map_zero] at h'
    exact one_ne_zero h'
  have hk : (1 + is_term_binary_apply D (exi_116 s))⁻¹ * (1 + is_term_binary_apply D (exi_116 s)) = 1 := inv_mul_cancel₀ pol_110
  obtain ⟨eL, exists_unique_adic_variable_lift, lie_derivation_defects⟩ := lambda_swap_last D s eva_108 hl _ hk
  have hF := reciprocal_parameter_identity D S.δ0 s eva_108 hl h2 _ hk
  have hl' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) ≠ 0 := by
    rw [eL]; exact mul_ne_zero hl pol_110
  have homogeneous_component_mem_move := directional_remainder_difference S d (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))
    (by simpa [Equiv.swap_apply_def] using eva_108 1) (by simpa [Equiv.swap_apply_def] using eva_108 2) hl'
  rw [lie_derivation_defects, exists_unique_adic_variable_lift] at homogeneous_component_mem_move
  have hq : S.wei_121 (D (is_term_binary_apply D (exi_116 s)) / lam D s) ≤ 1 := by
    have e : D (is_term_binary_apply D (exi_116 s)) / lam D s =
        -(local_parameter D (exi_116 s) 1 - is_term_binary_apply D (exi_116 s) - 1 * is_term_binary_apply D (exi_116 s) ^ 2) := by
      simp only [local_parameter, lambda_swap D s (eva_108 1) (eva_108 3), div_neg]; ring
    rw [e, Valuation.map_neg]
    refine le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le hZc hT.le)) ?_)
    rw [one_mul, map_pow]; exact pow_le_one₀ zero_le hT.le
  have number_field_polynomial_4 := delta_reciprocal_error_le S.wei_121 S.δ0 S.mul_vec_projection hT hk
  have double_block_equiv_1 := S.mul_vec_projection.mul (1 + is_term_binary_apply D (exi_116 s))⁻¹ (is_term_binary_apply D s)
  rw [Nat.cast_ofNat] at double_block_equiv_1
  have h13 : s 1 / s 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have h23 : s 2 / s 3 ≠ 0 := div_ne_zero (eva_108 2) (eva_108 3)
  obtain ⟨submodule_criterion_eq, -⟩ := delta_inv_div_error S.wei_121 S.δ0 S.mul_vec_projection h13 h23
  obtain ⟨-, specialize_rename_eq_aeval⟩ := delta_inv_div_error S.wei_121 S.δ0 S.mul_vec_projection h13 h23
  rw [inv_div] at submodule_criterion_eq
  have h_loc_20796 : s 1 / s 3 / (s 2 / s 3) = s 1 / s 2 := by
    rw [div_div_div_cancel_right₀ (eva_108 3)]
  rw [h_loc_20796] at specialize_rename_eq_aeval
  exact reciprocal_error_estimate S.wei_121 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Θ h_le_6587 hT hk blo_104 hq htA h_loc_9617 hY h_loc_20638
    number_field_polynomial_4 double_block_equiv_1 specialize_rename_eq_aeval submodule_criterion_eq homogeneous_component_mem_move hF

end MatrixValuation_3

theorem frame_interpolation_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u)
    (S : DirectionalValuationData 2 K F D) {L Θ : Γ} (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hY : value_group_condition_2 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, exi_116 u])
    (hmax : distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u)
    (h_exists_3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 2) = S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3))
    (hlt : S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 3) < S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 2))
    (hs : ordered_tuple_of_valuation_lt (S.w d) b = ordered_tuple_of_valuation_lt S.wei_121 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) :
    S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 * ordered_tuple_of_valuation_lt (S.w d) b 1 * derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b)
      (if S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0) < S.w d (ordered_tuple_of_valuation_lt (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := base_ordered_tuple_bounds S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  obtain ⟨h_analytic_40, hl, h_loc_20426, htA, h_loc_9617, hyc⟩ := frame_scale_interpolation hu S hN int_109 hY hb hmax h3
  have hsne : ∀ i, ordered_tuple_of_valuation_lt S.wei_121 b i ≠ 0 := ordered_tuple_ne_zero_1 S.wei_121 u b hu.ne hb
  have h_le_1065 : ordered_tuple_of_valuation_lt S.wei_121 b 0 + ordered_tuple_of_valuation_lt S.wei_121 b 1 + ordered_tuple_of_valuation_lt S.wei_121 b 2 + ordered_tuple_of_valuation_lt S.wei_121 b 3 = 0 := by
    have := ordered_tuple_sum_eq_zero S.wei_121 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, -⟩ := ordered_tuple_height_eq S.wei_121 u b hsum hb h3
  have h_loc_20638 := MatrixValuation_3.distinguished_value_eq D S.wei_121 S.δ0 u b Θ hb hsne hmax (by rw [t0, t1]) h_exists_3
  have hA : n746359 S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) = n746359 S.wei_121 u := tuple_max_ordered_eq S.wei_121 u b hb
  have e0 : (ordered_tuple_of_valuation_lt S.wei_121 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 = ordered_tuple_of_valuation_lt S.wei_121 b 0 := by simp
      [Equiv.swap_apply_def]
  have e1 : (ordered_tuple_of_valuation_lt S.wei_121 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = ordered_tuple_of_valuation_lt S.wei_121 b 1 := by simp
      [Equiv.swap_apply_def]
  rw [e0, e1]
  set s := ordered_tuple_of_valuation_lt S.wei_121 b with module_condition_of_valuation_and_aut
  have h_loc_21736 : S.wei_121 (s 1) = n746359 S.wei_121 s := by rw [hA]; exact t1
  have log_height_add_le_of_finrank_le : S.wei_121 (s 2 + s 3) = S.wei_121 (s 3) :=
    MatrixValuation_3.base_sum_value_of_direction_lt S d (hsne 2) (hsne 3) h_exists_3 hlt
  obtain ⟨-, -, h_le_3767, -, h_le_1350, -, -⟩ := hN
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have exists_norm_reduction : S.wei_121 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_le_5806 : Θ < 1 := h_le_1350
  obtain ⟨hx, hT, blo_104⟩ := MatrixValuation_3.maximal_second_coordinate_bound D S.wei_121 S.δ0 s Θ hsne h_loc_21736 h_exists_3 log_height_add_le_of_finrank_le h_analytic_40 h_le_5806 exists_norm_reduction
  have hZc : S.wei_121 (local_parameter D (exi_116 s) 1) ≤ 1 :=
    MatrixValuation_3.zero_sum_frame_estimate D S.wei_121 s Θ h_le_1065 hsne (wronskian_ne_zero_of_lambda_ne_zero D s hl) (by rw [t0, t1]) h_exists_3 hx
      exists_norm_reduction (by
        rcases h_loc_20426 with h | h
        · left; rw [← h]; exact int_109.1
        · right; rw [← h]; exact int_109.1)
  have hlt' := MatrixValuation_3.directional_parameter_transform_bound S d s Θ hsne hl h_loc_7101 h_le_3767 hT blo_104 hZc htA h_loc_9617 hyc (h_loc_20638 hx)
  have h_ne_zero_551 : derivation_expansion_with_integral_remainder D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt'; exact not_lt_of_ge zero_le hlt'
  have hx' : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases h_lt_573 : derivation_expansion_with_integral_remainder D (S.δ d) (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - derivation_expansion_with_integral_remainder D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 h_lt_573]
  · exact directional_log_gap_estimate S d (s 0 * s 1) _ _ hx' h_ne_zero_551
      (fir_103 ((Valuation.ne_zero_iff _).2 h_lt_573) ((Valuation.ne_zero_iff _).2 h_ne_zero_551)
        (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hlt')

theorem frame_interpolation_criterion {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hY : value_group_condition_2 u S Θ) (hM : ¬ TranslatedFrame u S) {b : Fin 4 → F}
    (hb : b ∈ [u, exi_116 u]) (hmax : distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u) :
    S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 * ordered_tuple_of_valuation_lt (S.w d) b 1 * derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b)
      (if S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0) < S.w d (ordered_tuple_of_valuation_lt (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then 1 / 7 else 0) ^ 4) := by
  by_cases hs : ordered_tuple_of_valuation_lt (S.w d) b = ordered_tuple_of_valuation_lt S.wei_121 b
  · exact frame_valuation_interpolation hu S hN int_109 hY hb hmax d h3 hs
  · obtain ⟨h0, h1, -, -⟩ := base_ordered_tuple_bounds S u b hu.eq hb hu.ne h3 d
    have hne_101 : ∀ i, b i ≠ 0 := by
      rcases List.mem_cons.1 hb with h | h
      · rw [h]; exact hu.ne
      · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact hu.ne _
    obtain ⟨h_exists_3, hlt, hlo_119⟩ := ordered_frame_direction_compatibility S b hne_101 d h0 h1 hs
    exact frame_interpolation_comparison hu S hN int_109 hY hb hmax d h3 h_exists_3 hlt hlo_119

end valued_field_condition_holds_2

theorem valued_field_condition_holds_2 : directional_group_element_eq_analytic_jet := by
  intro K F _ _ _ _ _ D u hu S L Θ hN int_109 hY hM b hb hmax
  obtain ⟨i, mul_vec_mem_kernel, local_valuation_transfer_of_variable_family⟩ := valued_field_condition_holds_2.exists_common_max_coordinate S u hu.ne hM
  have h_loc_23616 : ∀ d : S.Dir, S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 * ordered_tuple_of_valuation_lt (S.w d) b 1 * derivation_expansion_with_integral_remainder D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b)
      (if S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0) < S.w d (ordered_tuple_of_valuation_lt (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
      (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then 1 / 7 else 0) ^ 4) := by
    intro d
    by_cases h3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 3) = n746359 S.wei_121 u
    · by_cases hz : adjoint_conjugate_bracket_coordinates D S.wei_121 u = four_tuple_coordinates D S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b)
      · rcases valued_field_condition_holds_2.frame_interpolation_bound hu S hN int_109 hY hM hb hmax d h3 with hs | ⟨h_exists_3, hlt, hs⟩
        · by_cases hc : (S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.w d (ordered_tuple_of_valuation_lt S.wei_121 b 1) ↔ S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121
            (ordered_tuple_of_valuation_lt S.wei_121 b 1))
          · by_cases ht : S.wei_121 (is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 b)) ≤ 1
            · exact valued_field_condition_holds_2.frame_interpolation_estimate hu S hN int_109 hY hM hb hmax d h3 hz hs hc ht
            · exact valued_field_condition_holds_2.interpolated_frame_estimate hu S hN int_109 hY hM hb hmax d h3 hz hs hc ht
          · exact valued_field_condition_holds_2.frame_interpolation_relation hu S hN int_109 hY hM hb hmax d h3 hz hs hc
        · exact valued_field_condition_holds_2.interpolated_frame_bound hu S hN int_109 hY hM hb hmax d h3 hz h_exists_3 hlt hs
      · exact valued_field_condition_holds_2.interpolated_frame_relation hu S hN int_109 hY hM hb hmax d h3 hz
    · exact valued_field_condition_holds_2.frame_interpolation_criterion hu S hN int_109 hY hM hb hmax d h3
  set inverse_matrix_relations := ordered_tuple_of_valuation_lt S.wei_121 b 0 * ordered_tuple_of_valuation_lt S.wei_121 b 1 * derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
    (if S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 0) < S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b 1) then 1 / 7 else 0) ^ 4 with h_loc_1940
  have hya : ∀ d, distinguished_group_element D (S.w d) (S.δ d) b = S.w d (inverse_matrix_relations / u i ^ 2) := by
    intro d
    rw [map_div₀, map_pow, ← local_valuation_transfer_of_variable_family d, ← valued_field_condition_holds_2.tuple_max_ordered_eq (S.w d) u b hb, ← h_loc_23616 d]
    rfl
  have h_loc_23705 : distinguished_group_element D S.wei_121 S.δ0 b = S.wei_121 (inverse_matrix_relations / u i ^ 2) := by
    rw [map_div₀, map_pow, mul_vec_mem_kernel, ← valued_field_condition_holds_2.tuple_max_ordered_eq S.wei_121 u b hb]
    rfl
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hG : inverse_matrix_relations / u i ^ 2 ≠ 0 := by
    intro h0
    have h1 : S.wei_121 2 ^ 4 * Θ ^ 2 ≤ S.wei_121 (inverse_matrix_relations / u i ^ 2) := by rw [← h_loc_23705, hmax]; exact hY.1
    have h2 : S.wei_121 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 h_loc_7101)) (pow_ne_zero _ hN.2.2.1)
    rw [h0, map_zero] at h1
    exact h2 (le_antisymm h1 zero_le)
  have hle : ∀ d, S.w d (inverse_matrix_relations / u i ^ 2) ≤ S.wei_121 (inverse_matrix_relations / u i ^ 2) := by
    intro d
    rw [← hya d, ← h_loc_23705, hmax]
    refine le_trans ?_ (hY.2 d)
    unfold analytic_jet_coordinates
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_left _ _
    · rw [List.mem_singleton.1 h]; exact le_max_right _ _
  intro d
  rw [hya d, valued_field_condition_holds_2.directional_value_eq_base S hG hle d, ← h_loc_23705, hmax]

end w_arith.distance_configuration_condition

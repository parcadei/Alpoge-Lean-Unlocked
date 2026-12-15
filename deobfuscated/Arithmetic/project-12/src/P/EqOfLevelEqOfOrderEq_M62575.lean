import P.SeparatingFormFamily_M29179

noncomputable section

namespace w_arith.distance_configuration_condition

open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1
open Equiv

namespace exists_admissible_direction

theorem eqo_102 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ') (ho : sum_109 γ = sum_109 γ') :
    γ = γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem order_antitone_of_equal_weight_1 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ') (hle : γ ≤ γ') :
    sum_109 γ' ≤ sum_109 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe] at hle
  have := Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_le_neg h2

theorem flat {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (g : F) (hg : g ≠ 0) (hle : ∀ d, S.w d g ≤ S.wei_121 g) :
    ∀ d, S.w d g = S.wei_121 g := by
  have h0 : ∀ d, 0 ≤ sum_109 (S.w d g) := fun d => by
    have := order_antitone_of_equal_weight_1 ((S.w d).ne_zero_iff.mpr hg) (S.wei_121.ne_zero_iff.mpr hg) (S.size d g) (hle d)
    rw [S.sum_compl_eq_zero_1] at this
    exact this
  have hz : ∀ d, sum_109 (S.w d g) = 0 := by
    intro d
    have hs := S.sum g
    have hfin := S.fin g
    rw [finsum_eq_sum _ hfin] at hs
    by_contra eva_108
    have hmem : d ∈ hfin.toFinset := by simpa using eva_108
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp hs d hmem
    exact eva_108 this
  intro d
  exact eqo_102 ((S.w d).ne_zero_iff.mpr hg) (S.wei_121.ne_zero_iff.mpr hg) (S.size d g)
    (by rw [hz, S.sum_compl_eq_zero_1])

theorem order_lt_of_lt_level_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ') (hlt : γ < γ') :
    sum_109 γ' < sum_109 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_lt_coe] at hlt
  have := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_lt_neg h2

theorem exists_directions_opposite_orders {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (g : F) (hg1 : S.wei_121 g ≤ 1)
    (hc : ∀ c : K, ¬ S.wei_121 (g - algebraMap K F c) < 1) :
    (∃ d, sum_109 (S.w d g) < 0) ∧ ∃ d, 0 < sum_109 (S.w d g) := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have h_loc_23654 : ∃ d, sum_109 (S.w d g) < 0 := by
    by_contra hno
    push Not at hno
    have hreg : ∀ d, S.w d g ≤ 1 := by
      intro d
      by_contra hgt
      push Not at hgt
      have := order_lt_of_lt_level_eq (S.wei_121.ne_zero_iff.mpr hg) ((S.w d).ne_zero_iff.mpr hg)
        (S.size d g).symm (lt_of_le_of_lt hg1 hgt)
      rw [S.sum_compl_eq_zero_1] at this
      exact absurd (hno d) (not_le.mpr this)
    obtain ⟨c, hc'⟩ := S.regular g hreg
    exact hc c hc'
  refine ⟨h_loc_23654, ?_⟩
  obtain ⟨d0, has_matrix_derivative_at_ratio⟩ := h_loc_23654
  by_contra hno
  push Not at hno
  have hs := S.sum g
  have hfin := S.fin g
  rw [finsum_eq_sum _ hfin] at hs
  have hmem : d0 ∈ hfin.toFinset := by simpa using has_matrix_derivative_at_ratio.ne
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hno i)).mp hs d0 hmem
  exact has_matrix_derivative_at_ratio.ne this

theorem valuation_div_lt_one {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w a < w b) : w (a / b) < 1 := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))]
  exact h

theorem ratio_close_neg_one_of_sum_lt {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (h : w (a + b) < w a) : w (b / a - algebraMap K F (-1)) < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have e : b / a - algebraMap K F (-1) = (a + b) / a := by
    rw [map_neg, map_one]
    field_simp
    ring
  rw [e]
  exact valuation_div_lt_one w ha h

theorem ratio_close_to_zero {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (ha : a ≠ 0) (h : w b < w a) : w (b / a - algebraMap K F 0) < 1 := by
  rw [map_zero, sub_zero]
  exact valuation_div_lt_one w ha h

theorem self_ratio_close_to_one {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a : F} (ha : a ≠ 0) : w (a / a - algebraMap K F 1) < 1 := by
  rw [map_one, div_self ha, sub_self, map_zero]
  exact zero_lt_one

theorem valuation_div_congr {F : Type} [Field F] (w : Valuation F Γ) {a b A B : F} (ha : w a ≤ 1)
    (hb : w b = 1) (hA : w (a - A) < 1) (hB : w (b - B) < 1) : w (a / b - A / B) < 1 := by
  have hB1 : w B = 1 := by
    have h := Valuation.map_sub_eq_of_lt_left w (x := b) (y := b - B) (by rw [hb]; exact hB)
    rwa [sub_sub_cancel, hb] at h
  have hA1 : w A ≤ 1 := by
    have h := Valuation.map_sub w a (a - A)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le ha hA.le)
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rw [← w.ne_zero_iff, hb]
    exact one_ne_zero
  have hB0 : B ≠ 0 := by
    rw [← w.ne_zero_iff, hB1]
    exact one_ne_zero
  have e : a / b - A / B = (B * (a - A) - A * (b - B)) / (b * B) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hb, hB1, mul_one, div_one]
  apply Valuation.map_sub_lt
  · rw [map_mul, hB1, one_mul]
    exact hA
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hA1) hB

theorem quotient_valuation_and_directional_comparisons {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hT : value_group_condition_2 u S Θ) (hM : TranslatedFrame u S) :
    S.wei_121 (u 1 / u 3) = 1 ∧ (∀ c : K, ¬ S.wei_121 ((u 1 / u 3) - algebraMap K F c) < 1) ∧
    ∀ d, (S.w d (u 1) < S.w d (u 3) ↔ S.w d (u 1 / u 3) < 1) ∧ (S.w d (u 3) < S.w d (u 1) ↔ 1 < S.w
      d (u 1 / u 3)) := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    exact h
  have hle : ∀ i, S.wei_121 (u i) ≤ n746359 S.wei_121 u := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ i)
  have hei_103 : S.wei_121 (u 0 + u 1) < n746359 S.wei_121 u := hN.2.2.2.2.2.1.2.1
  have h23 : S.wei_121 (u 2 + u 3) < n746359 S.wei_121 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact hei_103
  have hlo_156 : S.wei_121 (u 1 + u 0) < n746359 S.wei_121 u := by rw [add_comm]; exact hei_103
  have h32 : S.wei_121 (u 3 + u 2) < n746359 S.wei_121 u := by rw [add_comm]; exact h23
  have pair : ∀ a b : F, S.wei_121 (a + b) < n746359 S.wei_121 u → S.wei_121 a = n746359 S.wei_121 u → S.wei_121 b = n746359 S.wei_121 u := by
    intro a b hab ha
    have h := Valuation.map_sub_eq_of_lt_right S.wei_121 (x := a + b) (y := a) (by rw [ha]; exact hab)
    rwa [add_sub_cancel_left, ha] at h
  have h13 : S.wei_121 (u 1) = S.wei_121 (u 3) := by
    by_contra h_arg_4012
    have H : (S.wei_121 (u 0) < n746359 S.wei_121 u ∧ S.wei_121 (u 1) < n746359 S.wei_121 u) ∨
        (S.wei_121 (u 2) < n746359 S.wei_121 u ∧ S.wei_121 (u 3) < n746359 S.wei_121 u) := by
      rcases (hle 1).lt_or_eq with h1 | h1
      · left
        refine ⟨?_, h1⟩
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ hei_103 h0) h1.ne
      · rcases (hle 3).lt_or_eq with h3 | h3
        · right
          refine ⟨?_, h3⟩
          rcases (hle 2).lt_or_eq with h2 | h2
          · exact h2
          · exact absurd (pair _ _ h23 h2) h3.ne
        · exact absurd (h1.trans h3.symm) h_arg_4012
    obtain ⟨i, j, hi, hj⟩ := hM
    obtain ⟨c, hc⟩ : ∃ c : K, S.wei_121 (u j / u i - algebraMap K F c) < 1 := by
      rcases H with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hi (ne_of_lt ha)
        | exact absurd hi (ne_of_lt hb)
        | exact ⟨1, self_ratio_close_to_one S.wei_121 (hu.ne _)⟩
        | exact ⟨-1, ratio_close_neg_one_of_sum_lt S.wei_121 (lt_of_lt_of_eq hei_103 hi.symm)⟩
        | exact ⟨-1, ratio_close_neg_one_of_sum_lt S.wei_121 (lt_of_lt_of_eq hlo_156 hi.symm)⟩
        | exact ⟨-1, ratio_close_neg_one_of_sum_lt S.wei_121 (lt_of_lt_of_eq h23 hi.symm)⟩
        | exact ⟨-1, ratio_close_neg_one_of_sum_lt S.wei_121 (lt_of_lt_of_eq h32 hi.symm)⟩
        | exact ⟨0, ratio_close_to_zero S.wei_121 (hu.ne _) (lt_of_lt_of_eq ha hi.symm)⟩
        | exact ⟨0, ratio_close_to_zero S.wei_121 (hu.ne _) (lt_of_lt_of_eq hb hi.symm)⟩
    exact hj c hc
  have hpos : ∀ i, S.wei_121 (u i) ≠ 0 := fun i => (S.wei_121.ne_zero_iff).mpr (hu.ne i)
  have h1 : S.wei_121 (u 1 / u 3) = 1 := by
    rw [map_div₀, h13, div_self (hpos 3)]
  have h_loc_2275 : S.wei_121 (u 3) = n746359 S.wei_121 u := by
    rcases (hle 3).lt_or_eq with h3 | h3
    · exfalso
      have h_loc_21736 : S.wei_121 (u 1) < n746359 S.wei_121 u := h13 ▸ h3
      have h0 : S.wei_121 (u 0) < n746359 S.wei_121 u := by
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ hei_103 h0) h_loc_21736.ne
      have h2 : S.wei_121 (u 2) < n746359 S.wei_121 u := by
        rcases (hle 2).lt_or_eq with h2 | h2
        · exact h2
        · exact absurd (pair _ _ h23 h2) h3.ne
      obtain ⟨k, -, hk⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.wei_121 (u i))
      have hk' : n746359 S.wei_121 u = S.wei_121 (u k) := hk
      fin_cases k
      · exact absurd hk' (ne_of_gt h0)
      · exact absurd hk' (ne_of_gt h_loc_21736)
      · exact absurd hk' (ne_of_gt h2)
      · exact absurd hk' (ne_of_gt h3)
    · exact h3
  have h_le_1119 : 0 < n746359 S.wei_121 u := by
    rw [← h_loc_2275]
    exact zero_lt_iff.mpr (hpos 3)
  refine ⟨h1, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, j, hi, hj⟩ := hM
    have e0 : S.wei_121 (u 0 / u 3 - algebraMap K F (-c)) < 1 := by
      have e : u 0 / u 3 - algebraMap K F (-c) =
          (u 0 + u 1) / u 3 - (u 1 / u 3 - algebraMap K F c) := by
        rw [map_neg]
        ring
      rw [e]
      exact Valuation.map_sub_lt S.wei_121
        (valuation_div_lt_one S.wei_121 (hu.ne 3) (lt_of_lt_of_eq hei_103 h_loc_2275.symm)) hc
    have e2 : S.wei_121 (u 2 / u 3 - algebraMap K F (-1)) < 1 :=
      ratio_close_neg_one_of_sum_lt S.wei_121 (lt_of_lt_of_eq h32 h_loc_2275.symm)
    have spe_100 : S.wei_121 (u 3 / u 3 - algebraMap K F 1) < 1 := self_ratio_close_to_one S.wei_121 (hu.ne 3)
    have hk : ∀ k, ∃ e : K, S.wei_121 (u k / u 3 - algebraMap K F e) < 1 := by
      intro k
      fin_cases k
      exacts [⟨-c, e0⟩, ⟨c, hc⟩, ⟨-1, e2⟩, ⟨1, spe_100⟩]
    obtain ⟨embed_doubled_index, five_dimensional_bracket⟩ := hk i
    obtain ⟨period_pairing_sequence, h_loc_24662⟩ := hk j
    have ha : S.wei_121 (u j / u 3) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (hpos 3)), h_loc_2275]
      exact hle j
    have hb : S.wei_121 (u i / u 3) = 1 := by
      rw [map_div₀, hi, h_loc_2275, div_self h_le_1119.ne']
    have hq := valuation_div_congr S.wei_121 ha hb h_loc_24662 five_dimensional_bracket
    apply hj (period_pairing_sequence / embed_doubled_index)
    have e : u j / u i = u j / u 3 / (u i / u 3) := by
      have := hu.ne 3
      have := hu.ne i
      field_simp
    rw [e, map_div₀]
    exact hq
  · intro d
    have hp : 0 < S.w d (u 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr (hu.ne 3))
    rw [map_div₀, div_lt_one₀ hp, one_lt_div₀ hp]
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem lt_one_of_log_comparison {γ γ' : Γ} (h : γ ≠ 0) (h0 : sum_109 γ = 0) (hl : eta_100 γ' = eta_100 γ)
    (hlt : γ < 1) : γ' < 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rcases eq_or_ne γ' 0 with rfl | h'
  · exact WithZero.zero_lt_coe 1
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl h0
  rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hlt ⊢
  have ha := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  apply Multiplicative.toAdd_lt.mp
  apply Prod.Lex.lt_iff.mpr
  simp only [toAdd_one] at ha ⊢
  left
  rcases ha with h1 | ⟨h1, h2⟩
  · rw [hl]; exact h1
  · exfalso
    rw [h0] at h2
    exact lt_irrefl _ h2

theorem valuation_eq_of_add_div_lt_one {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w ((a + b) / b) < 1) : w a = w b := by
  have hb' : (0 : Γ) < w b := zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)
  rw [Valuation.map_div, div_lt_one₀ hb'] at h
  have e : a = (a + b) + -b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem ordered_tuple_eq_self {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hei_103 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : ordered_tuple_of_valuation_lt w u = u := by
  simp [ordered_tuple_of_valuation_lt, hei_103, h23]

theorem quad_norm_eq_max_of_pairwise_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hei_103 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : n746359 w u = max (w (u 1)) (w (u 3)) := by
  simp only [n746359]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by rfl]
  simp [Finset.sup_insert, hei_103, h23]

theorem scaled_ratio_fourth_power (a b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    a * a * Y ^ 4 / (b * m) ^ 2 * (a / b) ^ 2 * m ^ 2 = (a / b * Y) ^ 4 := by
  field_simp

theorem cancel_scale_fourth_power (b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    b * b * Y ^ 4 / (b * m) ^ 2 * m ^ 2 = Y ^ 4 := by
  field_simp

theorem distinguished_value_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h3 : u 3 ≠ 0)
    (hei_103 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) :
    distinguished_group_element D w δ u * w (u 1 / u 3) ^ 2 * max 1 (w (u 1 / u 3)) ^ 2 =
        w (-(u 1 / u 3 * derivation_expansion_with_integral_remainder D δ u 0)) ^ 4 ∧
      distinguished_group_element D w δ (exi_116 u) * max 1 (w (u 1 / u 3)) ^ 2 = w (derivation_expansion_with_integral_remainder D δ (exi_116 u) 0) ^ 4 := by
  have hb : w (u 3) ≠ 0 := w.ne_zero_iff.mpr h3
  have hb' : (0 : Γ) < w (u 3) := zero_lt_iff.mpr hb
  have hn : n746359 w u = w (u 3) * max 1 (w (u 1 / u 3)) := by
    rw [quad_norm_eq_max_of_pairwise_eq w u hei_103 h23, Valuation.map_div]
    rcases le_total (w (u 1)) (w (u 3)) with h | h
    · rw [max_eq_right h, max_eq_left ((div_le_one₀ hb').mpr h), mul_one]
    · rw [max_eq_left h, max_eq_right ((one_le_div₀ hb').mpr h)]
      field_simp
  have hna : n746359 w (exi_116 u) = n746359 w u := by
    rw [quad_norm_eq_max_of_pairwise_eq w u hei_103 h23,
      quad_norm_eq_max_of_pairwise_eq w (exi_116 u) (by simpa [exi_116] using h23) (by simpa [exi_116] using hei_103)]
    simp [exi_116, max_comm]
  have hs' : ordered_tuple_of_valuation_lt w (exi_116 u) = exi_116 u :=
    ordered_tuple_eq_self w (exi_116 u) (by simpa [exi_116] using h23) (by simpa [exi_116] using hei_103)
  have hc : ¬ w (exi_116 u 0) < w (exi_116 u 1) := by simp [exi_116, h23]
  have ha0 : exi_116 u 0 = u 2 := rfl
  have harnack_imaginary_part : exi_116 u 1 = u 3 := rfl
  generalize h_le_3771 : max 1 (w (u 1 / u 3)) = m at hn
  have hm : m ≠ 0 := by
    rw [← h_le_3771]
    exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  refine ⟨?_, ?_⟩
  · simp only [distinguished_group_element, distinguished_value_2, ordered_tuple_eq_self w u hei_103 h23, hei_103, lt_irrefl, ite_false, hn]
    simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_div, hei_103]
    exact scaled_ratio_fourth_power _ _ _ _ hb hm
  · simp only [distinguished_group_element, distinguished_value_2, hs', hc, ite_false, hna, hn]
    rw [ha0, harnack_imaginary_part]
    simp only [Valuation.map_mul, Valuation.map_pow, h23]
    exact cancel_scale_fourth_power _ _ _ hb hm

theorem presentation_pair_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hT : value_group_condition_2 u S Θ) (hM : TranslatedFrame u S) :
    distinguished_group_element D S.wei_121 S.δ0 u = S.wei_121 (-(u 1 / u 3 * derivation_expansion_with_integral_remainder D S.δ0 u 0)) ^ 4 ∧ distinguished_group_element D S.wei_121 S.δ0 (exi_116 u) = S.wei_121
      (derivation_expansion_with_integral_remainder D S.δ0 (exi_116 u) 0) ^ 4 ∧
    ∀ d, distinguished_group_element D (S.w d) (S.δ d) u * S.w d (u 1 / u 3) ^ 2 * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (-(u
      1 / u 3 * derivation_expansion_with_integral_remainder D (S.δ d) u 0)) ^ 4 ∧
      distinguished_group_element D (S.w d) (S.δ d) (exi_116 u) * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (derivation_expansion_with_integral_remainder D (S.δ d) (exi_116
        u) 0) ^ 4 := by
  have hA := (quotient_valuation_and_directional_comparisons hu S hN int_109 hT hM).1
  have eva_108 := hu.ne
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have h_loc_23291 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hlt : S.wei_121 (u 0 + u 1) < n746359 S.wei_121 u := hN.2.2.2.2.2.1.2.1
  have h13 : S.wei_121 (u 1) = S.wei_121 (u 3) := by
    rw [Valuation.map_div, div_eq_one_iff_eq (S.wei_121.ne_zero_iff.mpr (eva_108 3))] at hA
    exact hA
  have hc0 : S.wei_121 (u 0 + u 1) < S.wei_121 (u 1) := by
    by_contra hc
    rw [not_lt] at hc
    have level_ne_one : S.wei_121 (u 1) < n746359 S.wei_121 u := lt_of_le_of_lt hc hlt
    have symmetric_shear_conjugation : S.wei_121 (u 0) < n746359 S.wei_121 u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.wei_121 _ _) (max_lt hlt level_ne_one)
    have g2 : S.wei_121 (u 2) < n746359 S.wei_121 u := by
      have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination h4
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.wei_121 _ _)
        (max_lt (by rwa [Valuation.map_neg]) (h13 ▸ level_ne_one))
    have lift_compatibility_of_intertwining : S.wei_121 (u 3) < n746359 S.wei_121 u := h13 ▸ level_ne_one
    have szp_100 : ∀ i, S.wei_121 (u i) < n746359 S.wei_121 u := by
      intro i
      fin_cases i
      · exact symmetric_shear_conjugation
      · exact level_ne_one
      · exact g2
      · exact lift_compatibility_of_intertwining
    exact lt_irrefl _ ((Finset.sup_lt_iff (lt_of_le_of_lt bot_le hlt)).mpr fun i _ => szp_100 i)
  have h_le_6229 : S.wei_121 ((u 0 + u 1) / u 1) < 1 := by
    rw [Valuation.map_div, div_lt_one₀ (zero_lt_iff.mpr (S.wei_121.ne_zero_iff.mpr (eva_108 1)))]
    exact hc0
  have h_le_6513 : S.wei_121 ((u 2 + u 3) / u 3) < 1 := by
    rw [h_loc_23291, Valuation.map_div, Valuation.map_neg,
      div_lt_one₀ (zero_lt_iff.mpr (S.wei_121.ne_zero_iff.mpr (eva_108 3))), ← h13]
    exact hc0
  have hd : ∀ d, S.w d ((u 0 + u 1) / u 1) < 1 ∧ S.w d ((u 2 + u 3) / u 3) < 1 := fun d =>
    ⟨lt_one_of_log_comparison (S.wei_121.ne_zero_iff.mpr (div_ne_zero hoff (eva_108 1))) (S.sum_compl_eq_zero_1 _)
        (S.size d _) h_le_6229,
      lt_one_of_log_comparison (S.wei_121.ne_zero_iff.mpr (div_ne_zero (hu.off 2 3 (by decide)) (eva_108 3)))
        (S.sum_compl_eq_zero_1 _) (S.size d _) h_le_6513⟩
  have e0 := distinguished_value_ratio_identity (D := D) S.wei_121 S.δ0 u (eva_108 3) (valuation_eq_of_add_div_lt_one S.wei_121 (eva_108 1) h_le_6229)
    (valuation_eq_of_add_div_lt_one S.wei_121 (eva_108 3) h_le_6513)
  rw [hA] at e0
  refine ⟨?_, ?_, fun d => distinguished_value_ratio_identity (D := D) (S.w d) (S.δ d) u (eva_108 3)
    (valuation_eq_of_add_div_lt_one _ (eva_108 1) (hd d).1) (valuation_eq_of_add_div_lt_one _ (eva_108 3) (hd d).2)⟩
  · simpa using e0.1
  · simpa using e0.2

theorem valuation_add_sq_lt_1 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y + z) ^ 2 < Θ := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add y z) 2) ?_
  rcases max_choice (w y) (w z) with h | h <;> rw [h] <;> assumption

theorem valuation_sub_square_lt {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y - z) ^ 2 < Θ := by
  rw [sub_eq_add_neg]
  exact valuation_add_sq_lt_1 w hy (by rwa [Valuation.map_neg])

theorem valuation_mul_sq_lt {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ≤ 1) : w (y * z) ^ 2 < Θ := by
  rw [map_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_of_le_one_right zero_le hz) 2) hy

theorem valuation_lt_one_of_sq_lt {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y : F}
    (hy : w y ^ 2 < Θ) (hΘ : Θ < 1) : w y < 1 :=
  (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp (hy.trans hΘ)

theorem square_lt_of_seventh_power_bound {x Θ t : Γ} (h_le_3767 : Θ ≠ 0) (h_le_5806 : Θ < 1) (ht : t < 1)
    (hx : x ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) : x ^ 2 < Θ := by
  have hpos : 0 < Θ := zero_lt_iff.mpr h_le_3767
  by_contra hc
  push Not at hc
  have h1 : Θ ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7) ^ 2 := by
    calc Θ ^ 7 ≤ (x ^ 2) ^ 7 := pow_le_pow_left₀ zero_le hc 7
      _ = (x ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ zero_le hx 2
  rcases max_choice (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h <;> rw [h] at h1
  · have h_loc_21588 : t ^ 14 * Θ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le h_le_5806.le) (pow_lt_one₀ zero_le ht (by norm_num))
    have e : (t ^ 7 * Θ ^ 4) ^ 2 = (t ^ 14 * Θ) * Θ ^ 7 := by
      rw [mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul]
    rw [e] at h1
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left (pow_pos hpos 7) h_loc_21588))
  · rw [← pow_mul] at h1
    exact absurd h1 (not_le.mpr (pow_lt_pow_right_of_lt_one₀ hpos h_le_5806 (by norm_num)))

theorem valuation_eq_of_add_lt_of_eq {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {a c : F}
    (hc : w c ≤ N) (hs : w (a + c) < N) : w a = N → w c = N := by
  intro h
  by_contra hc'
  have hlt : w c < w a := h ▸ lt_of_le_of_ne hc hc'
  rw [w.map_add_eq_of_lt_left hlt, h] at hs
  exact lt_irrefl _ hs

theorem normalized_derivative_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x : F) (hx : x ≠ 0) (hne_103 : D x ≠ 0) (hbx : b - x ≠ 0) :
    D b / (D x / x) = b + D ((b - x) / x) / ((b - x) / x) / (D x / x) * (b - x) := by
  rw [Derivation.leibniz_div, map_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem normalized_second_derivative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x t : F) (hx : x ≠ 0) (hne_103 : D x ≠ 0) (hβ : D b / (D x / x) = b + t * (b - x)) :
    D (D b / (D x / x)) / (D x / x) =
      D b / (D x / x) + D t / (D x / x) * (b - x) + t * (D b / (D x / x) - x) := by
  have e : D (D b / (D x / x)) = D (b + t * (b - x)) := by rw [hβ]
  rw [e, map_add, Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem valuation_sq_lt_of_translated_frame {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hT : value_group_condition_2 u S Θ) (hM : TranslatedFrame u S) :
    S.wei_121 ((u 0 + u 1) / u 3) ^ 2 < Θ ∧ S.wei_121 (is_term_binary_apply D u) ^ 2 < Θ ∧ S.wei_121 (D ((u 0 + u 1) / u 3) / lam D
      u) ^ 2 < Θ ∧
    S.wei_121 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ^ 2 < Θ := by
  obtain ⟨hx1, -, -⟩ := quotient_valuation_and_directional_comparisons hu S hN int_109 hT hM
  unfold valuation_pair_condition_1 at hN
  obtain ⟨h_lt_325, -, h_le_3767, -, h_le_1350, h_ne_79, -⟩ := hN
  unfold LevelSeven_1.One at h_ne_79
  obtain ⟨hL, hlt, hH, -⟩ := h_ne_79
  have eva_108 := hu.ne
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_le_5806 : Θ < 1 := h_le_1350
  have hpos : 0 < Θ := zero_lt_iff.mpr h_le_3767
  have hle : ∀ i, S.wei_121 (u i) ≤ n746359 S.wei_121 u := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ i)
  have h23 : S.wei_121 (u 2 + u 3) < n746359 S.wei_121 u := by
    have hs := hu.eq
    rw [Fin.sum_univ_four] at hs
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
    rw [this, Valuation.map_neg]
    exact hlt
  have h_loc_12645 : S.wei_121 (u 1) = S.wei_121 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq ((S.wei_121.ne_zero_iff).mpr (eva_108 3))).mp hx1
  have shifted_commutator_sandwich_eq_zero : S.wei_121 (u 1) = n746359 S.wei_121 u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (u i))
    have hk' : S.wei_121 (u k) = n746359 S.wei_121 u := hk.symm
    fin_cases k
    · exact valuation_eq_of_add_lt_of_eq S.wei_121 (hle 1) hlt hk'
    · exact hk'
    · exact h_loc_12645.trans (valuation_eq_of_add_lt_of_eq S.wei_121 (hle 3) h23 hk')
    · exact h_loc_12645.trans hk'
  have com_109 : S.wei_121 (u 0) = n746359 S.wei_121 u :=
    valuation_eq_of_add_lt_of_eq S.wei_121 (hle 0) (by rwa [add_comm]) shifted_commutator_sandwich_eq_zero
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : S.wei_121 (u 3) = n746359 S.wei_121 u := h_loc_12645.symm.trans shifted_commutator_sandwich_eq_zero
  have mul_106 : S.wei_121 (u 2) = n746359 S.wei_121 u :=
    valuation_eq_of_add_lt_of_eq S.wei_121 (hle 2) (by rwa [add_comm]) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have lie_103 : n746359 S.wei_121 u ≠ 0 := shifted_commutator_sandwich_eq_zero ▸ (S.wei_121.ne_zero_iff).mpr (eva_108 1)
  have h_loc_1661 : ordered_tuple_of_valuation_lt S.wei_121 u = u := by
    unfold ordered_tuple_of_valuation_lt
    simp [com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]
  rw [h_loc_1661] at hL hH
  unfold GradedOperatorExpansion at hH
  obtain ⟨-, h_le_5509, h_le_3556, -, -⟩ := hH ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have hb : S.wei_121 ((u 0 + u 1) / u 3) ^ 2 < Θ := square_lt_of_seventh_power_bound h_le_3767 h_le_5806 h2 h_le_5509
  have h_loc_17818 : S.wei_121 (u 0 / u 1) = 1 := by rw [map_div₀, com_109, shifted_commutator_sandwich_eq_zero, div_self lie_103]
  have htA : S.wei_121 (is_term_binary_apply D u) ^ 2 < Θ := by
    rw [map_mul, h_loc_17818, one_mul, map_pow, hx1, one_pow, div_one] at h_le_3556
    exact square_lt_of_seventh_power_bound h_le_3767 h_le_5806 h2 h_le_3556
  have homogeneous_pred : lam D u = D (u 1 / u 3) / (u 1 / u 3) := rfl
  have h_loc_24386 : u 1 / u 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have h_le_6593 : lam D u ≠ 0 := fun h => h_lt_325 (by rw [← hL, h, map_zero])
  have hDX : D (u 1 / u 3) ≠ 0 := by
    intro h
    apply h_le_6593
    rw [homogeneous_pred, h, zero_div]
  have hb1 : S.wei_121 ((u 0 + u 1) / u 3) < 1 := valuation_lt_one_of_sq_lt S.wei_121 hb h_le_5806
  have h_le_7293 : S.wei_121 (is_term_binary_apply D u) < 1 := valuation_lt_one_of_sq_lt S.wei_121 htA h_le_5806
  have hbx : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, hx1] at hb1
    exact lt_irrefl _ hb1
  have h_le_3239 : S.wei_121 ((u 0 + u 1) / u 3 - u 1 / u 3) ≤ 1 :=
    (S.wei_121.map_sub _ _).trans (max_le hb1.le hx1.le)
  have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
    field_simp [eva_108 1, eva_108 3]
    ring
  have h_loc_2919 : is_term_binary_apply D u = D (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) /
      (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) / (D (u 1 / u 3) / (u 1 / u 3)) := by
    unfold is_term_binary_apply exists_integral_adjoint_separator lam exists_integral_adjoint_separator
    rw [hq]
  have h_le_2881 : D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) =
      (u 0 + u 1) / u 3 + is_term_binary_apply D u * ((u 0 + u 1) / u 3 - u 1 / u 3) := by
    rw [h_loc_2919]
    exact normalized_derivative_expansion D _ _ h_loc_24386 hDX hbx
  have hβ : S.wei_121 (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [h_le_2881]
    exact valuation_add_sq_lt_1 S.wei_121 hb (valuation_mul_sq_lt S.wei_121 htA h_le_3239)
  have h_le_1699 : S.wei_121 (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) - u 1 / u 3) ≤ 1 :=
    (S.wei_121.map_sub _ _).trans (max_le (valuation_lt_one_of_sq_lt S.wei_121 hβ h_le_5806).le hx1.le)
  have bounded_integral_weighted_coeff : S.wei_121 (local_parameter D u 1) ^ 2 < Θ := by
    have hz := int_109.1
    unfold adjoint_conjugate_bracket_coordinates at hz
    rw [if_pos (mul_106.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm), h_loc_1661] at hz
    unfold four_tuple_coordinates at hz
    rw [if_neg (by rw [com_109, shifted_commutator_sandwich_eq_zero]; exact lt_irrefl _)] at hz
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_comm,
      mul_div_assoc, ← pow_three', div_self (pow_ne_zero 3 lie_103), mul_one] at hz
    have hsq : (S.wei_121 (local_parameter D u 1) ^ 2) ^ 2 ≤ (S.wei_121 2 ^ 2 * Θ) ^ 2 := by
      rw [← pow_mul, mul_pow, ← pow_mul]
      exact hz
    have := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
    exact lt_of_le_of_lt this (mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le h2 two_ne_zero))
  have h_loc_10697 : D (is_term_binary_apply D u) / (D (u 1 / u 3) / (u 1 / u 3)) = local_parameter D u 1 - is_term_binary_apply D u - is_term_binary_apply D u ^ 2 := by
    unfold local_parameter
    rw [homogeneous_pred]
    ring
  have h_loc_13573 : S.wei_121 (D (is_term_binary_apply D u) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [h_loc_10697, pow_two (is_term_binary_apply D u)]
    exact valuation_sub_square_lt S.wei_121 (valuation_sub_square_lt S.wei_121 bounded_integral_weighted_coeff htA) (valuation_mul_sq_lt S.wei_121 htA h_le_7293.le)
  rw [homogeneous_pred]
  refine ⟨hb, htA, hβ, ?_⟩
  rw [normalized_second_derivative D _ _ _ h_loc_24386 hDX h_le_2881]
  exact valuation_add_sq_lt_1 S.wei_121 (valuation_add_sq_lt_1 S.wei_121 hβ (valuation_mul_sq_lt S.wei_121 h_loc_13573 h_le_3239))
    (valuation_mul_sq_lt S.wei_121 htA h_le_1699)

theorem fourth_power_lt_of_scaled_bound {twm_100 t m Θ Y : Γ} (exists_norm_reduction : twm_100 ≠ 0) (ht : t ≤ twm_100 * m) (hm : m ^ 2 < Θ)
    (hY : twm_100 ^ 4 * Θ ^ 2 ≤ Y) : t ^ 4 < Y := by
  calc t ^ 4 ≤ (twm_100 * m) ^ 4 := pow_le_pow_left₀ zero_le ht 4
    _ = twm_100 ^ 4 * (m ^ 2) ^ 2 := by rw [mul_pow, ← pow_mul]
    _ < twm_100 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hm zero_le two_ne_zero)
          (pow_pos (zero_lt_iff.mpr exists_norm_reduction) 4)
    _ ≤ Y := hY

theorem max_sq_lt {a c Θ : Γ} (ha : a ^ 2 < Θ) (hc : c ^ 2 < Θ) : max a c ^ 2 < Θ := by
  rcases le_total a c with h | h
  · rw [max_eq_right h]; exact hc
  · rw [max_eq_left h]; exact ha

theorem lt_one_of_sq_lt_lt_one {a Θ : Γ} (ha : a ^ 2 < Θ) (hΘ : Θ < 1) : a < 1 := by
  by_contra hc
  push Not at hc
  exact absurd (lt_of_le_of_lt (one_le_pow₀ hc) (ha.trans hΘ)) (lt_irrefl _)

theorem log_deriv_relative_difference {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β : F) (hx : x ≠ 0) (hbx : b - x ≠ 0) (hl : l ≠ 0) (hne_103 : D x = l * x)
    (h_loc_20842 : D b = l * β) : exists_integral_adjoint_separator D ((b - x) / x) / l = (β - b) / (b - x) := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz_div, smul_eq_mul, map_sub, hne_103, h_loc_20842]
  field_simp
  ring

theorem derivative_difference_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β y : F) (hbx : b - x ≠ 0) (hl : l ≠ 0) (hne_103 : D x = l * x) (h_loc_20842 : D b = l * β)
    (h_loc_12926 : D β = l * y) :
    D ((β - b) / (b - x)) / l = ((y - β) * (b - x) - (β - b) * (β - x)) / (b - x) ^ 2 := by
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, hne_103, h_loc_20842, h_loc_12926]
  field_simp

theorem valuation_pair_derivative_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hT : value_group_condition_2 u S Θ) (hM : TranslatedFrame u S) :
    ∀ d, S.wei_121 ((-(u 1 / u 3 * derivation_expansion_with_integral_remainder D (S.δ d) u 0)) - (-(u 1 / u 3 * derivation_expansion_with_integral_remainder D S.δ0 u 0))) ^ 4 < analytic_jet_coordinates D S.wei_121
      S.δ0 u ∧
    S.wei_121 ((2 * (u 1 * distinguished_field_element_5 D (S.δ d) u / lam D u)) - (2 * (u 1 * distinguished_field_element_5 D S.δ0 u / lam D u))) ^ 4 < analytic_jet_coordinates D
      S.wei_121 S.δ0 u := by
  intro d
  have eva_108 := hu.ne
  have h1 : u 1 ≠ 0 := eva_108 1
  have h3 : u 3 ≠ 0 := eva_108 3
  have hei_103 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_loc_7101 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  obtain ⟨hx1, -, -⟩ := quotient_valuation_and_directional_comparisons hu S hN int_109 hT hM
  obtain ⟨hb, htA, hβ, hy⟩ := valuation_sq_lt_of_translated_frame hu S hN int_109 hT hM
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := by
    intro g
    have := hφ g
    simpa using this
  have exists_norm_reduction : S.wei_121 (2 : F) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact h_loc_7101
  have eval2_smul_of_is_homogeneous : S.wei_121 (2 : F) < 1 := by
    have := S.small
    simpa using this
  have h_le_5806 : Θ < 1 := hN.2.2.2.2.1
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have hne_103 : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [lam, exists_integral_adjoint_separator, div_mul_cancel₀ _ hx0]
  have par_101 : max (max (S.wei_121 ((u 0 + u 1) / u 3)) (S.wei_121 (is_term_binary_apply D u)))
      (max (S.wei_121 (D ((u 0 + u 1) / u 3) / lam D u))
        (S.wei_121 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) ^ 2 < Θ :=
    max_sq_lt (max_sq_lt hb htA) (max_sq_lt hβ hy)
  set m := max (max (S.wei_121 ((u 0 + u 1) / u 3)) (S.wei_121 (is_term_binary_apply D u)))
      (max (S.wei_121 (D ((u 0 + u 1) / u 3) / lam D u))
        (S.wei_121 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) with hm
  have dedekind_bound_of_eliminant : S.wei_121 ((u 0 + u 1) / u 3) ≤ m := le_max_of_le_left (le_max_left _ _)
  have htm : S.wei_121 (is_term_binary_apply D u) ≤ m := le_max_of_le_left (le_max_right _ _)
  have h_mem_307 : S.wei_121 (D ((u 0 + u 1) / u 3) / lam D u) ≤ m := le_max_of_le_right (le_max_left _ _)
  have h_loc_22616 : S.wei_121 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ≤ m :=
    le_max_of_le_right (le_max_right _ _)
  have hb1 := lt_one_of_sq_lt_lt_one hb h_le_5806
  have h_le_1699 := lt_one_of_sq_lt_lt_one hβ h_le_5806
  have hTm : S.wei_121 (D (is_term_binary_apply D u) / lam D u) ≤ m := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have hbx : S.wei_121 ((u 0 + u 1) / u 3 - u 1 / u 3) = 1 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hx1]; exact hb1)]
      exact hx1
    have h_ne_zero_1070 : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
      intro h
      rw [h, map_zero] at hbx
      exact zero_ne_one hbx
    have h_loc_20842 : D ((u 0 + u 1) / u 3) = lam D u * (D ((u 0 + u 1) / u 3) / lam D u) := by
      rw [mul_div_assoc']
      exact (mul_div_cancel_left₀ _ hl).symm
    have h_loc_12926 : D (D ((u 0 + u 1) / u 3) / lam D u) =
        lam D u * (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) := by
      field_simp
    have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
      field_simp
      ring
    have h_mem_922 : is_term_binary_apply D u = (D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3) /
        ((u 0 + u 1) / u 3 - u 1 / u 3) := by
      rw [is_term_binary_apply, hq]
      exact log_deriv_relative_difference D _ _ _ _ hx0 h_ne_zero_1070 hl hne_103 h_loc_20842
    rw [h_mem_922, derivative_difference_ratio D _ _ _ _ _ h_ne_zero_1070 hl hne_103 h_loc_20842 h_loc_12926, map_div₀, map_pow, hbx, one_pow,
      div_one]
    apply Valuation.map_sub_le
    · rw [map_mul, hbx, mul_one]
      exact Valuation.map_sub_le _ h_loc_22616 h_mem_307
    · rw [map_mul, ← mul_one m]
      exact mul_le_mul' (Valuation.map_sub_le _ h_mem_307 dedekind_bound_of_eliminant)
        (Valuation.map_sub_le _ h_le_1699.le hx1.le)
  have hK : φ * D (is_term_binary_apply D u) = φ * D (u 1 / u 3) / (u 1 / u 3) * (D (is_term_binary_apply D u) / lam D u) := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [is_term_binary_apply, hl]
    · rw [hne_103]
      field_simp
  refine ⟨fourth_power_lt_of_scaled_bound exists_norm_reduction ?_ par_101 hT.1, fourth_power_lt_of_scaled_bound exists_norm_reduction ?_ par_101 hT.1⟩
  · have local_valuation_transfer_of_variable_family : (-(u 1 / u 3 * derivation_expansion_with_integral_remainder D (S.δ d) u 0)) - (-(u 1 / u 3 * derivation_expansion_with_integral_remainder D S.δ0 u 0)) =
        -(u 1 / u 3) * ((S.δ d (is_term_binary_apply D u) - S.δ0 (is_term_binary_apply D u) - φ * D (is_term_binary_apply D u)) -
          (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
            (D (is_term_binary_apply D u) / lam D u)) := by
      simp only [derivation_expansion_with_integral_remainder, zero_mul, add_zero]
      linear_combination (-(u 1 / u 3)) * hK
    rw [local_valuation_transfer_of_variable_family, map_mul, Valuation.map_neg, hx1, one_mul]
    apply Valuation.map_sub_le
    · exact (he _).trans (mul_le_mul' le_rfl htm)
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) hTm
  · rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have local_valuation_transfer_of_variable_family : (2 * (u 1 * distinguished_field_element_5 D (S.δ d) u / lam D u)) - (2 * (u 1 * distinguished_field_element_5 D S.δ0 u / lam D u)) =
        (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
          (D ((u 0 + u 1) / u 3) / lam D u) -
        (S.δ d ((u 0 + u 1) / u 3) - S.δ0 ((u 0 + u 1) / u 3) - φ * D ((u 0 + u 1) / u 3)) := by
      simp only [distinguished_field_element_5, sec_103, symbol]
      rw [hne_103]
      field_simp
      ring
    rw [local_valuation_transfer_of_variable_family]
    apply Valuation.map_sub_le
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) h_mem_307
    · exact (he _).trans (mul_le_mul' le_rfl dedekind_bound_of_eliminant)

theorem fourth_lt_sq_of_sq_lt {a b : Γ} (h : a ^ 2 < b) : a ^ 4 < b ^ 2 := by
  have h' : (a ^ 2) ^ 2 < b ^ 2 := pow_lt_pow_left₀ h zero_le two_ne_zero
  rwa [← pow_mul] at h'

theorem lam_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (exi_116 u) = -lam D u := by
  have he : (exi_116 u) 1 / (exi_116 u) 3 = (u 1 / u 3)⁻¹ := by
    simp [exi_116, inv_div]
  simp only [lam, exists_integral_adjoint_separator, he, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem normalized_derivative_reindex {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (hb : 1 + (u 0 + u 1) / u 3 ≠ 0) :
    is_term_binary_apply D (exi_116 u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
  have h3 := hu.ne 3
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : (exi_116 u) 0 / (exi_116 u) 1 = -(1 + (u 0 + u 1) / u 3) := by
    simp only [exi_116]
    simp
    field_simp
    linear_combination hs
  rw [is_term_binary_apply, h23, lam_swap_pairs (hu.ne 1) h3]
  have hb' : -(1 + (u 0 + u 1) / u 3) ≠ 0 := neg_ne_zero.mpr hb
  simp only [exists_integral_adjoint_separator, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
  by_cases hl : lam D u = 0
  · simp [hl]
  · field_simp

theorem valuation_pair_ratio_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hT : value_group_condition_2 u S Θ) (hM : TranslatedFrame u S) :
    ∀ d, S.wei_121 ((derivation_expansion_with_integral_remainder D (S.δ d) (exi_116 u) 0) - (derivation_expansion_with_integral_remainder D S.δ0 (exi_116 u) 0)) ^ 4 < analytic_jet_coordinates D S.wei_121 S.δ0 u := by
  intro d
  obtain ⟨h_le_654, -, h_arg_9368, h_arg_9651⟩ := valuation_sq_lt_of_translated_frame hu S hN int_109 hT hM
  obtain ⟨-, -, h_le_3767, -, h_le_1350, -⟩ := hN
  have h_loc_7969 := hT.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hφ' : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := by
    intro g
    simpa using hφ g
  have h_le_4976 : S.wei_121 2 ≤ 1 := by
    have := S.wei_121.map_add 1 1
    rwa [one_add_one_eq_two, S.wei_121.map_one, max_self] at this
  have h_le_6587 : S.wei_121 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have h_le_5806 : Θ ≤ 1 := h_le_1350.le
  have h_lt_299 : ∀ a : Γ, a ^ 2 < Θ → a < 1 := by
    intro a ha
    by_contra hc
    push Not at hc
    exact absurd (ha.trans_le h_le_5806) (not_lt.mpr (one_le_pow₀ hc))
  have hb1 : S.wei_121 (1 + (u 0 + u 1) / u 3) = 1 := Valuation.map_one_add_of_lt _ (h_lt_299 _ h_le_654)
  have analytic_polynomial_condition_of_special_linear : 1 + (u 0 + u 1) / u 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hb1
    exact zero_ne_one hb1
  have h_loc_9423 := normalized_derivative_reindex (K := K) (D := D) hu analytic_polynomial_condition_of_special_linear
  have homogeneous_pred := lam_swap_pairs (K := K) (D := D) h1 h3
  set map_polynomial_family_comp := (u 0 + u 1) / u 3 with h_ne_zero_1195
  set β := D map_polynomial_family_comp / lam D u with hβ
  set γ := D β / lam D u with hγ
  set span_pow_le_derivation_filtration := is_term_binary_apply D (exi_116 u) with h_arg_3128
  set x' := (exi_116 u) 1 / (exi_116 u) 3 with hx'
  have h_le_2045 : x' ≠ 0 := by simp [x', exi_116, h1, h3]
  set h_loc_10776 := lam D (exi_116 u) with h_loc_2077
  set E := D span_pow_le_derivation_filtration / h_loc_10776 with hE
  have h_loc_15349 : E = γ / (1 + map_polynomial_family_comp) - β ^ 2 / (1 + map_polynomial_family_comp) ^ 2 := by
    rw [hE, h_loc_9423, homogeneous_pred]
    by_cases hl : lam D u = 0
    · simp [hβ, hγ, hl]
    · have h_loc_20842 : D map_polynomial_family_comp = β * lam D u := by rw [hβ]; field_simp
      have h_loc_12926 : D β = γ * lam D u := by rw     [hγ]; field_simp
      rw [Derivation.leibniz_div, map_neg,          map_add, Derivation.map_one_eq_zero, zero_add, h_loc_20842, h_loc_12926]
      simp only [smul_eq_mul]
      field_simp
      ring
  have key : D span_pow_le_derivation_filtration = h_loc_10776 * E := by
    by_cases hl : h_loc_10776 = 0
    · have : span_pow_le_derivation_filtration = 0 := by
        simp only [span_pow_le_derivation_filtration, is_term_binary_apply]
        rw [show lam D (exi_116 u) = 0 from hl, div_zero]
      rw [this, D.map_zero, hl, zero_mul]
    · rw [hE]
      field_simp
  have hyc : derivation_expansion_with_integral_remainder D (S.δ d) (exi_116 u) 0 - derivation_expansion_with_integral_remainder D S.δ0 (exi_116 u) 0 =
      (S.δ d span_pow_le_derivation_filtration - S.δ0 span_pow_le_derivation_filtration - φ * D span_pow_le_derivation_filtration) - (S.δ d x' - S.δ0 x' - φ * D x') / x' * E +
        φ * (D span_pow_le_derivation_filtration - D x' / x' * E) := by
    show (S.δ d span_pow_le_derivation_filtration - S.δ d x' / x' * D span_pow_le_derivation_filtration / h_loc_10776 + 0 * span_pow_le_derivation_filtration * 2 * eval_to_adjoin D (S.δ d) (exi_116 u)) -
      (S.δ0 span_pow_le_derivation_filtration - S.δ0 x' / x' * D span_pow_le_derivation_filtration / h_loc_10776 + 0 * span_pow_le_derivation_filtration * 2 * eval_to_adjoin D S.δ0 (exi_116 u)) = _
    rw [hE]
    ring
  have hz : D span_pow_le_derivation_filtration - D x' / x' * E = 0 := sub_eq_zero.mpr key
  rw [hyc, hz, mul_zero, add_zero]
  set M := max (S.wei_121 β) (max (S.wei_121 γ) (S.wei_121 β ^ 2)) with h_arg_5284
  have h_loc_12836 : S.wei_121 span_pow_le_derivation_filtration = S.wei_121 β := by
    rw [h_loc_9423, map_div₀, Valuation.map_neg, hb1, div_one]
  have h_le_923 : S.wei_121 E ≤ max (S.wei_121 γ) (S.wei_121 β ^ 2) := by
    rw [h_loc_15349]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_div₀, hb1, div_one]
    · rw [map_div₀, map_pow, map_pow, hb1, one_pow, div_one]
  have intertwine_transformed_operator : S.wei_121 ((S.δ d x' - S.δ0 x' - φ * D x') / x') ≤ S.wei_121 2 := by
    have hx0 : S.wei_121 x' ≠ 0 := (Valuation.ne_zero_iff _).mpr h_le_2045
    rw [map_div₀]
    calc S.wei_121 (S.δ d x' - S.δ0 x' - φ * D x') / S.wei_121 x' ≤ S.wei_121 2 * S.wei_121 x' / S.wei_121 x' := by
          gcongr <;> first | exact hφ' x' | exact zero_le
      _ = S.wei_121 2 := by field_simp
  have hdiff : S.wei_121 ((S.δ d span_pow_le_derivation_filtration - S.δ0 span_pow_le_derivation_filtration - φ * D span_pow_le_derivation_filtration) -
      (S.δ d x' - S.δ0 x' - φ * D x') / x' * E) ≤ S.wei_121 2 * M := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hφ' span_pow_le_derivation_filtration).trans ?_
      rw [h_loc_12836]
      gcongr
      exact le_max_left _ _
    · rw [map_mul]
      calc _ ≤ S.wei_121 2 * S.wei_121 E := by gcongr
        _ ≤ S.wei_121 2 * M := by
          gcongr
          exact h_le_923.trans (le_max_right     _ _)
  have hM2 : M ^ 2 < Θ := by
    have h_le_1699 : S.wei_121 β ^ 2 ≤ 1 := (h_arg_9368.trans_le h_le_5806).le
    have h_lt_1299 : (S.wei_121 β ^ 2) ^ 2 < Θ :=
      lt_of_le_of_lt (pow_le_of_le_one zero_le h_le_1699 two_ne_zero) h_arg_9368
    rcases max_choice (S.wei_121 β) (max (S.wei_121 γ) (S.wei_121 β ^ 2)) with h | h <;> rw [h_arg_5284, h]
    · exact h_arg_9368
    · rcases max_choice (S.wei_121 γ) (S.wei_121 β ^ 2) with h' | h' <;> rw [h']
      · exact h_arg_9651
      · exact h_lt_1299
  calc _ ≤ (S.wei_121 2 * M) ^ 4 := pow_le_pow_left₀ zero_le hdiff 4
    _ = S.wei_121 2 ^ 4 * M ^ 4 := mul_pow _ _ _
    _ < S.wei_121 2 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (fourth_lt_sq_of_sq_lt hM2) (pow_pos (zero_lt_iff.mpr h_le_6587) 4)
    _ ≤ _ := h_loc_7969

theorem lt_of_log_lt_7 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.toAdd_lt.mp (Prod.Lex.lt_iff.mpr (Or.inl hl))

theorem level_lt_of_order_comparison {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : sum_109 γ = sum_109 γ')
    (hlt : γ < γ') : eta_100 γ < eta_100 γ' := by
  rcases lt_trichotomy (eta_100 γ) (eta_100 γ') with hl | hl | hl
  · exact hl
  · exact absurd (eqo_102 h h' hl ho) hlt.ne
  · exact absurd (lt_of_log_lt_7 h' h hl) (not_lt.mpr hlt.le)

theorem ordered_eq_self_and_last_max {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (hei_103 : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) ≤ w (u 3)) :
    ordered_tuple_of_valuation_lt w u = u ∧ w (u 3) = n746359 w u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have h_loc_20288 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have hlo_156 : ¬ w (u 1) < w (u 0) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at hei_103
    exact absurd (hei_103.trans h) (lt_irrefl _)
  have h32 : ¬ w (u 3) < w (u 2) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at h_loc_20288
    rw [h_loc_20288] at h
    exact absurd ((h.trans hei_103).trans_le h13) (lt_irrefl _)
  have h2' : ¬ w (u 2) < w (u 3) := by
    intro h
    have := w.map_add_eq_of_lt_right h
    rw [this] at h_loc_20288
    rw [← h_loc_20288] at hei_103
    exact absurd (hei_103.trans_le h13) (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · funext i
    simp [ordered_tuple_of_valuation_lt, hlo_156, h32]
  · refine le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact (not_lt.mp hlo_156).trans h13
    · exact h13
    · exact not_lt.mp h32
    · exact le_rfl

theorem valuation_sum_lt_entry {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (h13 : w (u 1) = w (u 3)) (hlt : w (u 0 + u 1) < n746359 w u) :
    w (u 0 + u 1) < w (u 1) := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have h_loc_20288 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have hle : w (u 1) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  rcases hle.lt_or_eq with h1 | h1
  · exfalso
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    change n746359 w u = w (u i) at hi
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rw [hi] at h1 hlt
      rw [w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.mk_one] at hi
      rw [hi] at h1
      exact lt_irrefl _ h1
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      rw [hi, ← h_loc_20288, w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      exact lt_irrefl _ h1
  · rw [h1]
    exact hlt

theorem directional_pair_estimate_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hT : value_group_condition_2 u S Θ) (hM : TranslatedFrame u S) :
    S.wei_121 (2 * (u 1 * distinguished_field_element_5 D S.δ0 u / lam D u)) ^ 4 ≤ analytic_jet_coordinates D S.wei_121 S.δ0 u ∧ ∀ d, S.w d (u 1 / u 3) < 1 →
    S.w d (2 * (u 1 * distinguished_field_element_5 D (S.δ d) u / lam D u)) ^ 2 = S.wei_121 (2 * (u 1 * distinguished_field_element_5 D S.δ0 u / lam D u)) ^
      2 * S.w d (u 1 / u 3) := by
  have h_loc_9568 : S.wei_121 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hx1 : S.wei_121 (u 1 / u 3) = 1 := (quotient_valuation_and_directional_comparisons hu S hN int_109 hT hM).1
  have h_loc_15913 : S.wei_121 (u 3) ≠ 0 := (S.wei_121.ne_zero_iff).mpr (hu.ne 3)
  have h13 : S.wei_121 (u 1) = S.wei_121 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq h_loc_15913).mp hx1
  obtain ⟨-, h_loc_6654, h_ne_zero_173, -⟩ := hN.2.2.2.2.2.1
  have hei_103 : S.wei_121 (u 0 + u 1) < S.wei_121 (u 1) := valuation_sum_lt_entry S.wei_121 hu.eq h13 h_loc_6654
  obtain ⟨h_arg_13374, form_nonneg_of_mem⟩ := ordered_eq_self_and_last_max S.wei_121 hu.eq hei_103 h13.le
  rw [h_arg_13374] at h_ne_zero_173
  have h_loc_16021 := (h_ne_zero_173 form_nonneg_of_mem).2.2.2.2
  simp only [hei_103, ↓reduceIte, hx1, mul_one] at h_loc_16021
  refine ⟨?_, ?_⟩
  · rw [map_mul, mul_pow, show S.wei_121 (u 1 * distinguished_field_element_5 D S.δ0 u / lam D u) ^ 4 =
      (S.wei_121 (u 1 * distinguished_field_element_5 D S.δ0 u / lam D u) ^ 2) ^ 2 by rw [← pow_mul], h_loc_16021]
    exact hT.1
  · intro d hd
    have h_ne_zero_977 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
    have hlg : eta_100 (S.wei_121 (u 0 + u 1)) < eta_100 (S.wei_121 (u 1)) :=
      level_lt_of_order_comparison ((S.wei_121.ne_zero_iff).mpr h_ne_zero_977) ((S.wei_121.ne_zero_iff).mpr (hu.ne 1))
        (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hei_103
    have h_lt_874 : S.w d (u 0 + u 1) < S.w d (u 1) := by
      apply lt_of_log_lt_7 ((S.w d).ne_zero_iff.mpr h_ne_zero_977) ((S.w d).ne_zero_iff.mpr (hu.ne 1))
      rw [S.size, S.size]
      exact hlg
    have h_ne_zero_455 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (hu.ne 3)
    have h_le_8305 : S.w d (u 1) ≤ S.w d (u 3) := by
      rw [map_div₀] at hd
      have := (div_lt_one₀ (zero_lt_iff.mpr h_ne_zero_455)).mp hd
      exact this.le
    obtain ⟨-, -, h_loc_20960, -⟩ := hN.2.2.2.2.2.2 d
    obtain ⟨h_arg_4201, hnd⟩ := ordered_eq_self_and_last_max (S.w d) hu.eq h_lt_874 h_le_8305
    rw [h_arg_4201] at h_loc_20960
    have h_loc_12285 := (h_loc_20960 hnd).2.2.2.2
    simp only [h_lt_874, ↓reduceIte] at h_loc_12285
    have h_loc_17252 : S.w d 2 = S.wei_121 2 := by
      have h_ne_zero_87 : S.w d 2 ≠ 0 := by
        rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
        exact two_ne_zero
      refine eqo_102 h_ne_zero_87 h_loc_9568 (S.size d 2) ?_
      rw [S.sum_compl_eq_zero_1, ← map_ofNat (algebraMap K F) 2]
      exact S.const d 2
    rw [map_mul, map_mul, mul_pow, mul_pow, h_loc_12285, h_loc_16021, h_loc_17252]
    exact (mul_assoc _ _ _).symm

theorem directional_order_eq_twice_1 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (g h : F) (hle : ∀ d, sum_109 (S.w d h) ≤ 2 * sum_109 (S.w d g)) :
    ∀ d, sum_109 (S.w d h) = 2 * sum_109 (S.w d g) := by
  intro d
  classical
  set T : Finset S.Dir := ((S.fin g).union (S.fin h)).toFinset with hT
  have hg : ∑ᶠ e, sum_109 (S.w e g) = ∑ e ∈ T, sum_109 (S.w e g) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inl he
  have hh : ∑ᶠ e, sum_109 (S.w e h) = ∑ e ∈ T, sum_109 (S.w e h) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inr he
  have hs : ∑ e ∈ T, (2 * sum_109 (S.w e g) - sum_109 (S.w e h)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hg, ← hh, S.sum g, S.sum h]
    simp
  have hnn : ∀ e, 0 ≤ 2 * sum_109 (S.w e g) - sum_109 (S.w e h) := fun e => by linarith [hle e]
  by_contra eva_108
  have hmem : d ∈ T := by
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_union]
    by_contra hc
    apply eva_108
    simp only [not_or, Set.mem_ofPred_eq, not_not] at hc
    rw [hc.1, hc.2]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hmem
  omega

theorem valuation_add_sq_lt {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a + b) ^ 2 < C := by
  rcases le_total (w a) (w b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le h le_rfl)) 2) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le le_rfl h)) 2) ha

theorem valuation_sub_sq_lt {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a - b) ^ 2 < C := by
  rw [sub_eq_add_neg]
  exact valuation_add_sq_lt w ha (by rwa [Valuation.map_neg])

theorem valuation_sq_lt_scaled_1 {F : Type} [Field F] (w : Valuation F Γ) {e : F} {c m Θ : Γ} (hc : c ≠ 0)
    (he : w e ≤ c * m) (hm : m ^ 2 < Θ) : w e ^ 2 < c ^ 2 * Θ := by
  calc w e ^ 2 ≤ (c * m) ^ 2 := pow_le_pow_left₀ zero_le he 2
    _ = c ^ 2 * m ^ 2 := mul_pow _ _ _
    _ < c ^ 2 * Θ := mul_lt_mul_of_pos_left hm (pow_pos (zero_lt_iff.mpr hc) 2)

theorem max_sq_lt_1 {a b Θ : Γ} (ha : a ^ 2 < Θ) (hb : b ^ 2 < Θ) : max a b ^ 2 < Θ := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem weighted_fiber_map_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 := (Valuation.zero_iff w).mp (le_antisymm h1 zero_le)
  linear_combination -h2

theorem valuation_delta_neg_add {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : WeightedFiberEstimate 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w 2 * w g := by
  have h1 := h.add g (-g)
  rw [add_neg_cancel, weighted_fiber_map_zero h, Valuation.map_neg, max_self, Nat.cast_ofNat] at h1
  have h2 : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rwa [h2, Valuation.map_neg]

theorem add_defect_sub_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g + h) - δ x * D (g + h) / D x) - (δ g - δ x * D g / D x) - (δ h - δ x * D h / D x) =
      δ (g + h) - δ g - δ h := by
  rw [map_add]; ring

theorem neg_defect_sub_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g : F) :
    (δ (-g) - δ x * D (-g) / D x) + (δ g - δ x * D g / D x) = δ (-g) + δ g := by
  rw [map_neg]; ring

theorem adjusted_product_defect {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g * h) - δ x * D (g * h) / D x) - g * (δ h - δ x * D h / D x) -
      h * (δ g - δ x * D g / D x) = δ (g * h) - g * δ h - h * δ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem valuation_pair_weighted_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hT : value_group_condition_2 u S Θ) (hM : TranslatedFrame u S) :
    S.wei_121 ((-(u 1 / u 3 * derivation_expansion_with_integral_remainder D S.δ0 u 0)) - (u 1 / u 3) * ((S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) -
      S.δ0 (u 1 / u 3) * D (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) - (S.δ0 ((u 0 + u 1) /
      u 3) - S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3))) / ((u 1 / u 3) - ((u 0 + u
      1) / u 3))) ^ 4 < analytic_jet_coordinates D S.wei_121 S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := quotient_valuation_and_directional_comparisons hu S hN int_109 hT hM
  obtain ⟨hb, htA, hβ, -⟩ := valuation_sq_lt_of_translated_frame hu S hN int_109 hT hM
  have hTop := hT.1
  obtain ⟨-, -, h_le_3767, -, h_le_1350, h_ne_79, -⟩ := hN
  obtain ⟨-, hlt, h_loc_4524, -⟩ := h_ne_79
  have eva_108 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have h_le_4175 : S.wei_121 (u 3) ≠ 0 := (S.wei_121.ne_zero_iff).mpr (eva_108 3)
  have h_loc_15914 : S.wei_121 (u 1) = S.wei_121 (u 3) := by
    have h := hx1; rwa [map_div₀, div_eq_one_iff_eq h_le_4175] at h
  have hle : ∀ i, S.wei_121 (u i) ≤ n746359 S.wei_121 u := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ i)
  have hM1 : S.wei_121 (u 1) = n746359 S.wei_121 u := by
    refine le_antisymm (hle 1) (not_lt.mp fun h => ?_)
    have h3 : S.wei_121 (u 3) < n746359 S.wei_121 u := by rw [← h_loc_15914]; exact h
    have h23 : S.wei_121 (u 2 + u 3) < n746359 S.wei_121 u := by
      have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
      rw [e, Valuation.map_neg]; exact hlt
    have h0 : S.wei_121 (u 0) < n746359 S.wei_121 u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]; exact S.wei_121.map_sub_lt hlt h
    have h2 : S.wei_121 (u 2) < n746359 S.wei_121 u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact S.wei_121.map_sub_lt h23 h3
    have key : ∀ j, S.wei_121 (u j) < n746359 S.wei_121 u := by
      intro j; fin_cases j
      exacts [h0, h, h2, h3]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (u i))
    exact (key i).ne hi.symm
  have h_lt_875 : S.wei_121 (u 3) = n746359 S.wei_121 u := h_loc_15914.symm.trans hM1
  have h_lt_299 : S.wei_121 (u 0 + u 1) < S.wei_121 (u 1) := hlt.trans_eq hM1.symm
  have h_loc_1661 : ordered_tuple_of_valuation_lt S.wei_121 u = u := by
    have n1 : ¬ S.wei_121 (u 1) < S.wei_121 (u 0) := not_lt.mpr ((hle 0).trans hM1.ge)
    have power_growth_estimate_of_le_pow : ¬ S.wei_121 (u 3) < S.wei_121 (u 2) := not_lt.mpr ((hle 2).trans h_lt_875.ge)
    unfold ordered_tuple_of_valuation_lt; simp only [n1, power_growth_estimate_of_le_pow, ↓reduceIte]; rfl
  rw [h_loc_1661] at h_loc_4524
  have blo_104 := (h_loc_4524 h_lt_875).2.2.2.2
  simp only [h_lt_299, ↓reduceIte] at blo_104
  rw [hx1, mul_one] at blo_104
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have analytic_polynomial_condition_of_special_linear : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_zero_207 := eva_108 0
  have hne1 := eva_108 1
  have h_loc_8920 := eva_108 3
  have hne_103 : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hl : lam D u = 0 := by simp only [lam, exists_integral_adjoint_separator, h0, zero_div]
    rw [hl, div_zero, map_zero, zero_pow two_ne_zero] at blo_104
    exact h_le_3767 blo_104.symm
  have h_loc_7101 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have nor_101 : S.wei_121 2 ≠ 0 := (S.wei_121.ne_zero_iff).mpr h_loc_7101
  have h_lt_940 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_le_2509 : u 1 * distinguished_field_element_5 D S.δ0 u / lam D u = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) / 2 := by
    simp only [distinguished_field_element_5, sec_103, symbol, lam, exists_integral_adjoint_separator]
    field_simp
    ring
  have h_loc_5749 : S.wei_121 (S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) ^ 2 = S.wei_121 2 ^ 2 * Θ := by
    rw [h_le_2509, map_div₀, Valuation.map_neg, div_pow, div_eq_iff (pow_ne_zero 2 nor_101)] at blo_104
    rw [blo_104, mul_comm]
  have h_loc_16898 : is_term_binary_apply D u * ((u 0 + u 1) / u 3 - u 1 / u 3) =
      D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3 := by
    have hy : u 0 / u 1 * (u 1 / u 3) = (u 0 + u 1) / u 3 - u 1 / u 3 := by
      field_simp; ring
    have hlo_117 := congrArg D hy
    rw [Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul] at hlo_117
    have hY : D (u 0 / u 1) = (D ((u 0 + u 1) / u 3) - D (u 1 / u 3) -
        u 0 / u 1 * D (u 1 / u 3)) / (u 1 / u 3) := by
      rw [eq_div_iff hx0]; linear_combination hlo_117
    simp only [is_term_binary_apply, lam, exists_integral_adjoint_separator]
    rw [hY]
    field_simp
    ring
  have hyc : derivation_expansion_with_integral_remainder D S.δ0 u 0 = S.δ0 (is_term_binary_apply D u) - S.δ0 (u 1 / u 3) * D (is_term_binary_apply D u) / D (u 1 / u 3) := by
    simp only [derivation_expansion_with_integral_remainder, zero_mul, add_zero]
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl]
    field_simp
  rw [hyc]
  have h_le_5806 : Θ < 1 := h_le_1350
  have h_le_7972 : ∀ γ : Γ, γ ^ 2 < Θ → γ < 1 := fun γ h =>
    lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [one_pow]; exact h.trans h_le_5806)
  set x := u 1 / u 3 with hxd
  set b := (u 0 + u 1) / u 3 with noe_100
  set t := is_term_binary_apply D u with htd
  set β := D b / lam D u with h_loc_17078
  obtain ⟨N, hN⟩ : ∃ N : F → F, N = fun h => S.δ0 h - S.δ0 x * D h / D x := ⟨_, rfl⟩
  have lie_adjoint_matrix : ∀ h, S.δ0 h - S.δ0 x * D h / D x = N h := fun h => by rw [hN]
  rw [lie_adjoint_matrix t, lie_adjoint_matrix β, lie_adjoint_matrix b]
  rw [lie_adjoint_matrix b] at h_loc_5749
  have hb1 : S.wei_121 b < 1 := h_le_7972 _ hb
  have h_loc_5051 : S.wei_121 (x - b) = 1 := by rw [S.wei_121.map_sub_eq_of_lt_left (hb1.trans_eq hx1.symm), hx1]
  have h_loc_15344 : S.wei_121 (b - x) = 1 := by rw [S.wei_121.map_sub_swap, h_loc_5051]
  have h_ne_zero_1150 : x - b ≠ 0 := (S.wei_121.ne_zero_iff).mp (by rw [h_loc_5051]; exact one_ne_zero)
  have h_le_1682 : S.wei_121 (-x) = 1 := by rw [Valuation.map_neg, hx1]
  have h_le_3333 : N x = 0 := by rw [hN]; simp only; rw [mul_div_assoc, div_self hne_103, mul_one, sub_self]
  have log_height_add_le_of_finrank_le : ∀ g h, S.wei_121 (S.δ0 (g + h) - S.δ0 g - S.δ0 h) ≤ S.wei_121 2 * max (S.wei_121 g) (S.wei_121 h) :=
    fun g h => by have := S.mul_vec_projection.add g h; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ g h, S.wei_121 (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) ≤
      S.wei_121 2 * (S.wei_121 g * S.wei_121 h) :=
    fun g h => by have := S.mul_vec_projection.mul g h; rwa [Nat.cast_ofNat] at this
  have hneg := valuation_delta_neg_add S.mul_vec_projection
  have decode_assignment : S.wei_121 (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    have e : N (t * (b - x)) - t * N (b - x) - (b - x) * N t =
        S.δ0 (t * (b - x)) - t * S.δ0 (b - x) - (b - x) * S.δ0 t := by
      rw [hN]; exact adjusted_product_defect D S.δ0 x t (b - x)
    rw [e]
    refine valuation_sq_lt_scaled_1 S.wei_121 nor_101 ?_ htA
    have := hmul t (b - x); rwa [h_loc_15344, mul_one] at this
  have E2 : S.wei_121 (N (β + -b) - N β - N (-b)) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    have e : N (β + -b) - N β - N (-b) = S.δ0 (β + -b) - S.δ0 β - S.δ0 (-b) := by
      rw [hN]; exact add_defect_sub_derivation D S.δ0 x β (-b)
    rw [e]
    refine valuation_sq_lt_scaled_1 S.wei_121 nor_101 (log_height_add_le_of_finrank_le β (-b)) (max_sq_lt_1 hβ ?_)
    rwa [Valuation.map_neg]
  have indexed_polynomial_row : S.wei_121 (N (-b) + N b) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    have e : N (-b) + N b = S.δ0 (-b) + S.δ0 b := by
      rw [hN]; exact neg_defect_sub_derivation D S.δ0 x b
    rw [e]
    exact valuation_sq_lt_scaled_1 S.wei_121 nor_101 (hneg b) hb
  have finitary_prime_condition : S.wei_121 (t * (N (b + -x) - N b - N (-x))) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    have e : N (b + -x) - N b - N (-x) = S.δ0 (b + -x) - S.δ0 b - S.δ0 (-x) := by
      rw [hN]; exact add_defect_sub_derivation D S.δ0 x b (-x)
    rw [e]
    refine valuation_sq_lt_scaled_1 S.wei_121 nor_101 ?_ htA
    have h1 := log_height_add_le_of_finrank_le b (-x)
    rw [h_le_1682, max_eq_right hb1.le, mul_one] at h1
    rw [map_mul, mul_comm (S.wei_121 2)]
    exact mul_le_mul' le_rfl h1
  have integral_polynomial_hypothesis : S.wei_121 (t * (N (-x) + N x)) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    have e : N (-x) + N x = S.δ0 (-x) + S.δ0 x := by
      rw [hN]; exact neg_defect_sub_derivation D S.δ0 x x
    rw [e]
    refine valuation_sq_lt_scaled_1 S.wei_121 nor_101 ?_ htA
    have h1 := hneg x
    rw [hx1, mul_one] at h1
    rw [map_mul, mul_comm (S.wei_121 2)]
    exact mul_le_mul' le_rfl h1
  have E6 : S.wei_121 (t * N b) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    rw [map_mul, mul_pow, h_loc_5749]
    refine mul_lt_of_lt_one_left ?_ (htA.trans h_le_5806)
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 nor_101) h_le_3767)
  have h1 : N (t * (b - x)) = N (β + -b) := by rw [h_loc_16898, sub_eq_add_neg]
  have h2 : N (b - x) = N (b + -x) := by rw [sub_eq_add_neg]
  have h_loc_21275 : (b - x) * N t - (N β - N b) =
      (N (β + -b) - N β - N (-b)) + (N (-b) + N b) - t * N b - t * (N (-x) + N x) -
        t * (N (b + -x) - N b - N (-x)) - (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) := by
    linear_combination h1 - t * h2 + t * h_le_3333
  have hR : S.wei_121 ((b - x) * N t - (N β - N b)) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    rw [h_loc_21275]
    exact valuation_sub_sq_lt _ (valuation_sub_sq_lt _ (valuation_sub_sq_lt _ (valuation_sub_sq_lt _
      (valuation_add_sq_lt _ E2 indexed_polynomial_row) E6) integral_polynomial_hypothesis) finitary_prime_condition) decode_assignment
  have hgoal : -(x * N t) - x * (N β - N b) / (x - b) =
      x / (x - b) * ((b - x) * N t - (N β - N b)) := by
    field_simp; ring
  rw [hgoal, map_mul, map_div₀, hx1, h_loc_5051, div_one, one_mul]
  calc S.wei_121 ((b - x) * N t - (N β - N b)) ^ 4
        = (S.wei_121 ((b - x) * N t - (N β - N b)) ^ 2) ^ 2 := by rw [← pow_mul]
    _ < (S.wei_121 2 ^ 2 * Θ) ^ 2 := pow_lt_pow_left₀ hR zero_le two_ne_zero
    _ = S.wei_121 2 ^ 4 * Θ ^ 2 := by rw [mul_pow, ← pow_mul]
    _ ≤ analytic_jet_coordinates D S.wei_121 S.δ0 u := hTop

theorem valuation_add_sq_lt_2 {F : Type} [Field F] (w : Valuation F Γ) {a c : F} {T : Γ}
    (ha : w a ^ 2 < T) (hc : w c ^ 2 < T) : w (a + c) ^ 2 < T := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add a c) 2) ?_
  rcases max_choice (w a) (w c) with h | h <;> rw [h] <;> assumption

theorem valuation_sq_lt_scaled {F : Type} [Field F] (w : Valuation F Γ) {a : F} {e s Θ : Γ}
    (he : e ≠ 0) (ha : w a ≤ e * s) (hs : s ^ 2 < Θ) : w a ^ 2 < e ^ 2 * Θ := by
  calc w a ^ 2 ≤ (e * s) ^ 2 := pow_le_pow_left₀ zero_le ha 2
    _ = e ^ 2 * s ^ 2 := mul_pow e s 2
    _ < e ^ 2 * Θ := mul_lt_mul_of_pos_left hs (zero_lt_iff.mpr (pow_ne_zero 2 he))

theorem valuation_le_of_sub_sub_le_1 {F : Type} [Field F] (w : Valuation F Γ) {A B C : F} {e : Γ}
    (h : w (A - B - C) ≤ e) (hA : w A ≤ e) (hB : w B ≤ e) : w C ≤ e := by
  have : C = A - B - (A - B - C) := by ring
  rw [this]
  exact w.map_sub_le (w.map_sub_le hA hB) h

theorem delta_zero_of_weighted_estimate {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)

theorem valuation_delta_one_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  simpa using h

theorem normalized_leibniz_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : WeightedFiberEstimate 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a * c) - a * N c - c * N a) ≤ w 2 * (w a * w c) := by
  have e : N (a * c) - a * N c - c * N a = δ (a * c) - a * δ c - c * δ a := by
    simp only [hN, Derivation.leibniz, smul_eq_mul]; ring
  rw [e]
  simpa using hap.mul a c

theorem normalized_additivity_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : WeightedFiberEstimate 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a + c) - N a - N c) ≤ w 2 * max (w a) (w c) := by
  have e : N (a + c) - N a - N c = δ (a + c) - δ a - δ c := by
    simp only [hN, map_add]; ring
  rw [e]
  simpa using hap.add a c

theorem log_deriv_inv_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (hne_103 : D x ≠ 0) (hb : 1 + b ≠ 0) :
    exists_integral_adjoint_separator D (-(1 + b)) / exists_integral_adjoint_separator D x⁻¹ = -(D b / exists_integral_adjoint_separator D x) / (1 + b) := by
  have hb' : -(1 + b) ≠ 0 := neg_ne_zero.mpr hb
  simp only [exists_integral_adjoint_separator, map_neg, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
    smul_eq_mul]
  field_simp

theorem derivation_correction_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x t j : F) (hx : x ≠ 0) (hne_103 : D x ≠ 0) :
    δ t - δ x⁻¹ / x⁻¹ * D t / exists_integral_adjoint_separator D x⁻¹ + 0 * t * 2 * j =
      (δ t - δ x * D t / D x) + (δ x / x + x * δ x⁻¹) * (D t / exists_integral_adjoint_separator D x) := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz_inv, smul_eq_mul, zero_mul, add_zero]
  field_simp
  ring

theorem normalized_derivative_neg_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (β h l : F) (hh : h ≠ 0) (hl : l ≠ 0) (hD : D h = β * l) :
    D (-β / h) / l = -(D β / l) / h + β ^ 2 / h ^ 2 := by
  rw [Derivation.leibniz_div, map_neg, hD]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem valuation_sq_error_bound {F : Type} [Field F] (w : Valuation F Γ) {T : Γ}
    (mul_le_small_rpow nb complex_norm_square_expansion arithmetic_lie_lift n1 h_loc_2667 span_pow_le_derivation_filtration h E dt : F) (hh : h ≠ 0) (hw : w h = 1)
    (h1 : w (complex_norm_square_expansion - span_pow_le_derivation_filtration * arithmetic_lie_lift - h * mul_le_small_rpow) ^ 2 < T) (h2 : w (nb + complex_norm_square_expansion) ^ 2 < T)
    (h3 : w (span_pow_le_derivation_filtration * (arithmetic_lie_lift - n1 - h_loc_2667)) ^ 2 < T) (h4 : w (span_pow_le_derivation_filtration * n1) ^ 2 < T)
    (h5 : w (span_pow_le_derivation_filtration * h_loc_2667) ^ 2 < T) (abv_100 : w (E * dt) ^ 2 < T) :
    w (mul_le_small_rpow + E * dt + nb / h) ^ 2 < T := by
  have e : mul_le_small_rpow + E * dt + nb / h = -(complex_norm_square_expansion - span_pow_le_derivation_filtration * arithmetic_lie_lift - h * mul_le_small_rpow) / h + (nb + complex_norm_square_expansion) / h +
      -(span_pow_le_derivation_filtration * (arithmetic_lie_lift - n1 - h_loc_2667)) / h + -(span_pow_le_derivation_filtration * n1) / h + -(span_pow_le_derivation_filtration * h_loc_2667) / h + E * dt := by
    field_simp
    ring
  have hd : ∀ a : F, w (-a / h) = w a := fun a => by
    rw [Valuation.map_div, Valuation.map_neg, hw, div_one]
  have hd' : ∀ a : F, w (a / h) = w a := fun a => by
    rw [Valuation.map_div, hw, div_one]
  rw [e]
  refine valuation_add_sq_lt_2 w (valuation_add_sq_lt_2 w (valuation_add_sq_lt_2 w
    (valuation_add_sq_lt_2 w (valuation_add_sq_lt_2 w ?_ ?_) ?_) ?_) ?_) abv_100
  · rwa [hd]
  · rwa [hd']
  · rwa [hd]
  · rwa [hd]
  · rwa [hd]

theorem valuation_pair_square_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hT : value_group_condition_2 u S Θ) (hM : TranslatedFrame u S) :
    S.wei_121 ((derivation_expansion_with_integral_remainder D S.δ0 (exi_116 u) 0) + (S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) - S.δ0 (u 1 / u 3) * D
      (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) / (1 + ((u 0 + u 1) / u 3))) ^ 4 < analytic_jet_coordinates D
      S.wei_121 S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := quotient_valuation_and_directional_comparisons hu S hN int_109 hT hM
  obtain ⟨hb2, -, h_loc_2926, h_arg_5371⟩ := valuation_sq_lt_of_translated_frame hu S hN int_109 hT hM
  have h_loc_7969 := hT.1
  obtain ⟨h_lt_325, -, h_le_3767, -, h_le_1350, h_ne_79, -⟩ := hN
  have ap := S.mul_vec_projection
  have eval2_smul_of_is_homogeneous : S.wei_121 2 < 1 := by simpa using S.small
  have h_ne_zero_1197 : S.wei_121 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have h_le_5806 : Θ ≤ 1 := h_le_1350.le
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h_le_4175 : S.wei_121 (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h3
  have hw1 : S.wei_121 (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hb1 : S.wei_121 ((u 0 + u 1) / u 3) < 1 := by
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le hb2 h_le_5806) (not_lt.mpr (one_le_pow₀ hc))
  have h_loc_12901 : S.wei_121 (u 1) = S.wei_121 (u 3) := by
    have e := hx1
    rw [Valuation.map_div, div_eq_one_iff_eq h_le_4175] at e
    exact e
  have h_lt_484 : S.wei_121 (u 0 + u 1) < S.wei_121 (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ h3).symm
    rw [e, Valuation.map_mul]
    calc _ < 1 * S.wei_121 (u 3) := mul_lt_mul_of_pos_right hb1 (zero_lt_iff.mpr h_le_4175)
      _ = _ := one_mul _
  have hw0 : S.wei_121 (u 0) = S.wei_121 (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h_loc_12901]; exact h_lt_484),
      Valuation.map_neg]
  have exists_norm_reduction : S.wei_121 (u 2) = S.wei_121 (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact h_lt_484), Valuation.map_neg]
  have hnA : n746359 S.wei_121 u = S.wei_121 (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (hw0.trans h_loc_12901).le
      · exact h_loc_12901.le
      · exact exists_norm_reduction.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ 3)
  have h_loc_1661 : ordered_tuple_of_valuation_lt S.wei_121 u = u := by
    have c1 : ¬ S.wei_121 (u 1) < S.wei_121 (u 0) := by rw [hw0]; exact lt_irrefl _
    have c2 : ¬ S.wei_121 (u 3) < S.wei_121 (u 2) := by rw [exists_norm_reduction]; exact lt_irrefl _
    simp only [ordered_tuple_of_valuation_lt, if_neg c1, if_neg c2, Equiv.Perm.coe_one, Function.comp_id]
  obtain ⟨hL, -, h_loc_4524, -⟩ := h_ne_79
  rw [h_loc_1661] at hL h_loc_4524
  have homogeneous_pred : lam D u ≠ 0 := fun h => h_lt_325 (by rw [← hL, h, map_zero])
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hne_103 : D (u 1 / u 3) ≠ 0 := fun h => homogeneous_pred (by simp only [lam, exists_integral_adjoint_separator, h, zero_div])
  have h4 := (h_loc_4524 (by rw [hnA])).2.2.2.1
  have h_loc_18496 : S.wei_121 (u 0 / u 1) = 1 := by rw [Valuation.map_div, hw0, div_self hw1]
  rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h_loc_18496, one_pow, one_mul,
    max_eq_right (pow_le_one₀ zero_le eval2_smul_of_is_homogeneous.le)] at h4
  have h_inj_43 : S.wei_121 (eval_to_adjoin D S.δ0 u) ≤ 1 := by
    by_contra hc
    push Not at hc
    exact absurd h4 (not_le.mpr (one_lt_pow₀ hc (by norm_num)))
  obtain ⟨N, hN⟩ : ∃ N : F → F, ∀ a, N a = S.δ0 a - S.δ0 (u 1 / u 3) * D a / D (u 1 / u 3) :=
    ⟨_, fun a => rfl⟩
  have h_le_6587 : (2 : F) ≠ 0 := fun h => h_ne_zero_1197 (by rw [h, map_zero])
  have hg0 : u 0 / u 1 ≠ 0 := div_ne_zero h0 h1
  have h_loc_19305 : N (u 0 / u 1) = 2 * (u 0 / u 1) * eval_to_adjoin D S.δ0 u := by
    rw [hN]
    simp only [eval_to_adjoin, sec_103, symbol, lam, exists_integral_adjoint_separator]
    field_simp
  have h_le_2702 : S.wei_121 (N (u 0 / u 1)) ≤ S.wei_121 2 := by
    rw [h_loc_19305, Valuation.map_mul, Valuation.map_mul, h_loc_18496, mul_one]
    exact mul_le_of_le_one_right' h_inj_43
  have hN1 : N 1 = S.δ0 1 := by rw [hN, Derivation.map_one_eq_zero]; simp
  have h_le_1580 : S.wei_121 (N 1) ≤ S.wei_121 2 := hN1 ▸ valuation_delta_one_le_two ap
  have lie_103 : N 0 = 0 := by rw [hN, delta_zero_of_weighted_estimate ap, map_zero]; simp
  have h_le_3333 : N (u 1 / u 3) = 0 := by rw [hN, mul_div_assoc, div_self hne_103, mul_one, sub_self]
  have hX : u 1 / u 3 * (u 3 / u 1) = 1 := by field_simp
  have h_mem_432 : S.wei_121 (u 3 / u 1) = 1 := by rw [Valuation.map_div, h_loc_12901, div_self h_le_4175]
  have h_le_1112 : S.wei_121 (N (u 3 / u 1)) ≤ S.wei_121 2 := by
    have hm := normalized_leibniz_error_bound D ap (u 1 / u 3) N hN (u 1 / u 3) (u 3 / u 1)
    rw [hX, h_le_3333, mul_zero, sub_zero, hx1, h_mem_432, mul_one, mul_one] at hm
    have e : u 1 / u 3 * N (u 3 / u 1) = N 1 - (N 1 - u 1 / u 3 * N (u 3 / u 1)) := by ring
    have := S.wei_121.map_sub_le h_le_1580 hm
    rw [← e, Valuation.map_mul, hx1, one_mul] at this
    exact this
  have hI0 : u 0 / u 1 + 1 = (u 0 + u 1) / u 3 * (u 3 / u 1) := by field_simp
  have h_le_183 : S.wei_121 (N ((u 0 + u 1) / u 3 * (u 3 / u 1))) ≤ S.wei_121 2 := by
    have ha := normalized_additivity_error_bound D ap (u 1 / u 3) N hN (u 0 / u 1) 1
    rw [h_loc_18496, map_one, max_self, mul_one, hI0] at ha
    have e : N ((u 0 + u 1) / u 3 * (u 3 / u 1)) = (N ((u 0 + u 1) / u 3 * (u 3 / u 1)) -
        N (u 0 / u 1) - N 1) + N (u 0 / u 1) + N 1 := by ring
    rw [e]
    exact S.wei_121.map_add_le (S.wei_121.map_add_le ha h_le_2702) h_le_1580
  have h_le_5880 : S.wei_121 (N ((u 0 + u 1) / u 3)) ≤ S.wei_121 2 := by
    have hm := normalized_leibniz_error_bound D ap (u 1 / u 3) N hN ((u 0 + u 1) / u 3) (u 3 / u 1)
    rw [h_mem_432, mul_one] at hm
    have hB : S.wei_121 ((u 0 + u 1) / u 3 * N (u 3 / u 1)) ≤ S.wei_121 2 := by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' hb1.le).trans h_le_1112
    have := valuation_le_of_sub_sub_le_1 S.wei_121 (hm.trans (mul_le_of_le_one_right' hb1.le)) h_le_183 hB
    rwa [Valuation.map_mul, h_mem_432, one_mul] at this
  have h_loc_5972 : u 3 / u 1 = (u 1 / u 3)⁻¹ := (inv_div _ _).symm
  have h_loc_7383 : S.wei_121 (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have analytic_polynomial_condition_of_special_linear : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_loc_7383
    exact zero_ne_one h_loc_7383
  have h_le_2624 : u 2 / u 3 = -(1 + (u 0 + u 1) / u 3) := by
    rw [show u 2 = -(u 0 + u 1 + u 3) by linear_combination hsum]
    field_simp
    ring
  have h_loc_9423 : is_term_binary_apply D (exi_116 u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
    have := log_deriv_inv_ratio D (u 1 / u 3) ((u 0 + u 1) / u 3) hx0 hne_103 analytic_polynomial_condition_of_special_linear
    rw [← h_le_2624, ← h_loc_5972] at this
    exact this
  have hg : derivation_expansion_with_integral_remainder D S.δ0 (exi_116 u) 0 = N (is_term_binary_apply D (exi_116 u)) +
      (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
        (D (is_term_binary_apply D (exi_116 u)) / lam D u) := by
    have := derivation_correction_identity D S.δ0 (u 1 / u 3) (is_term_binary_apply D (exi_116 u)) (eval_to_adjoin D S.δ0 (exi_116 u)) hx0 hne_103
    rw [← h_loc_5972, ← hN] at this
    exact this
  have hE : S.wei_121 (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) ≤ S.wei_121 2 := by
    have hm := ap.mul (u 1 / u 3) (u 3 / u 1)
    rw [hX, hx1, h_mem_432, mul_one, mul_one] at hm
    have e : S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1) = S.δ0 1 -
        (S.δ0 1 - u 1 / u 3 * S.δ0 (u 3 / u 1) - u 3 / u 1 * S.δ0 (u 1 / u 3)) := by
      rw [h_loc_5972]
      field_simp
      ring
    rw [e]
    exact S.wei_121.map_sub_le (valuation_delta_one_le_two ap) (by simpa using hm)
  rw [← hN, hg, h_loc_9423]
  set b := (u 0 + u 1) / u 3 with noe_100
  set β := D b / lam D u with h_loc_17078
  set h := 1 + b with h_le_545
  have h_loc_21954 : S.wei_121 (-β / h) = S.wei_121 β := by rw [Valuation.map_div, Valuation.map_neg, h_loc_7383, div_one]
  have h_loc_10236 : -β / h * h = -β := div_mul_cancel₀ _ analytic_polynomial_condition_of_special_linear
  have hdt := normalized_derivative_neg_div D β h (lam D u) analytic_polynomial_condition_of_special_linear homogeneous_pred
    (by rw [h_le_545, map_add, Derivation.map_one_eq_zero, zero_add, h_loc_17078, div_mul_cancel₀ _ homogeneous_pred])
  have h_le_1699 : S.wei_121 β ^ 2 ≤ 1 := h_loc_2926.le.trans h_le_5806
  have h_lt_588 : S.wei_121 (D (-β / h) / lam D u) ^ 2 < Θ := by
    rw [hdt]
    refine valuation_add_sq_lt_2 S.wei_121 ?_ ?_
    · rwa [Valuation.map_div, Valuation.map_neg, h_loc_7383, div_one]
    · rw [Valuation.map_div, Valuation.map_pow, Valuation.map_pow, h_loc_7383, one_pow, div_one]
      exact lt_of_le_of_lt (by rw [sq (S.wei_121 β ^ 2)]; exact mul_le_of_le_one_right' h_le_1699) h_loc_2926
  have shifted_commutator_sandwich_eq_zero : S.wei_121 (N (-β) - -β / h * N h - h * N (-β / h)) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    have hm := normalized_leibniz_error_bound D ap (u 1 / u 3) N hN (-β / h) h
    rw [h_loc_10236, h_loc_21954, h_loc_7383, mul_one] at hm
    exact valuation_sq_lt_scaled S.wei_121 h_ne_zero_1197 hm h_loc_2926
  have mul_106 : S.wei_121 (N β + N (-β)) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    have ha := normalized_additivity_error_bound D ap (u 1 / u 3) N hN β (-β)
    rw [add_neg_cancel, lie_103, Valuation.map_neg, max_self] at ha
    have e : N β + N (-β) = -(0 - N β - N (-β)) := by ring
    rw [e, Valuation.map_neg]
    exact valuation_sq_lt_scaled S.wei_121 h_ne_zero_1197 ha h_loc_2926
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : S.wei_121 (-β / h * (N h - N 1 - N b)) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    have ha := normalized_additivity_error_bound D ap (u 1 / u 3) N hN 1 b
    rw [map_one, max_eq_left hb1.le, mul_one] at ha
    refine valuation_sq_lt_scaled S.wei_121 h_ne_zero_1197 ?_ h_loc_2926
    rw [Valuation.map_mul, h_loc_21954, mul_comm]
    exact mul_le_mul_of_nonneg_right ha zero_le
  have scaled_product_le_scaled_sq : S.wei_121 (-β / h * N 1) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    refine valuation_sq_lt_scaled S.wei_121 h_ne_zero_1197 ?_ h_loc_2926
    rw [Valuation.map_mul, h_loc_21954, mul_comm]
    exact mul_le_mul_of_nonneg_right h_le_1580 zero_le
  have connected_invariant_open_comparison : S.wei_121 (-β / h * N b) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    refine valuation_sq_lt_scaled S.wei_121 h_ne_zero_1197 ?_ h_loc_2926
    rw [Valuation.map_mul, h_loc_21954, mul_comm]
    exact mul_le_mul_of_nonneg_right h_le_5880 zero_le
  have card_orthogonal_set_le : S.wei_121 ((S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
      (D (-β / h) / lam D u)) ^ 2 < S.wei_121 2 ^ 2 * Θ := by
    refine valuation_sq_lt_scaled S.wei_121 h_ne_zero_1197 ?_ h_lt_588
    rw [Valuation.map_mul]
    exact mul_le_mul_of_nonneg_right hE zero_le
  have key := valuation_sq_error_bound S.wei_121 (N (-β / h)) (N β) (N (-β)) (N h) (N 1) (N b) (-β / h) h
    (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) (D (-β / h) / lam D u)
    analytic_polynomial_condition_of_special_linear h_loc_7383 shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison card_orthogonal_set_le
  refine lt_of_lt_of_le ?_ h_loc_7969
  have finite_prime_condition_of_max_valuation_diff : ∀ a : Γ, a ^ 4 = (a ^ 2) ^ 2 := fun a => by rw [← pow_mul]
  rw [finite_prime_condition_of_max_valuation_diff, finite_prime_condition_of_max_valuation_diff, ← mul_pow]
  exact pow_lt_pow_left₀ key zero_le two_ne_zero

theorem double_product_expansion {F : Type} [Field F] (u0 u1 triple_sub_one_mul_eq_zero h_loc_12760 h_arg_5566 transform_bivariate representation_bound : F) (h1 : u1 ≠ 0)
    (h3 : triple_sub_one_mul_eq_zero ≠ 0) (hs : u0 + u1 ≠ 0) (hD : transform_bivariate ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (u1 * ((u0 + u1) * ((h_loc_12760 * representation_bound - h_arg_5566 * transform_bivariate) / (u1 / triple_sub_one_mul_eq_zero * ((u0 + u1) / triple_sub_one_mul_eq_zero)) / 2) / (u1 * triple_sub_one_mul_eq_zero))
      / (transform_bivariate / (u1 / triple_sub_one_mul_eq_zero))) = -(h_arg_5566 - h_loc_12760 * representation_bound / transform_bivariate) := by
  field_simp
  ring

theorem valuation_add_fourth_le {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 ≤ Y) (hc : w c ^ 4 ≤ Y) : w (a + c) ^ 4 ≤ Y := by
  rcases le_total (w a) (w c) with h | h
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4).trans hc
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4).trans ha

theorem valuation_add_fourth_pow_lt {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 < Y) (hc : w c ^ 4 < Y) : w (a + c) ^ 4 < Y := by
  rcases le_total (w a) (w c) with h | h
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4) hc
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4) ha

theorem valuation_fourth_power_estimate {F : Type} [Field F] (w : Valuation F Γ) (x b ScaleDominates h_arg_9175 f g J : F) (Y : Γ)
    (hY : Y ≠ 0) (hx : w x = 1) (hb : w b < 1) (blo_104 : J = -ScaleDominates) (hf : w f ^ 4 ≤ Y)
    (hJY : w J ^ 4 ≤ Y) (hG : w (f - x * (h_arg_9175 - ScaleDominates) / (x - b)) ^ 4 < Y)
    (hH : w (g + h_arg_9175 / (1 + b)) ^ 4 < Y) : w (f + g - J) ^ 4 < Y := by
  have hxb : w (x - b) = 1 := by rw [w.map_sub_eq_of_lt_left (by rw [hx]; exact hb), hx]
  have h1b : w (1 + b) = 1 := by
    rw [w.map_add_eq_of_lt_left (by rw [w.map_one]; exact hb), w.map_one]
  have h_ne_zero_1150 : x - b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at hxb
    exact zero_ne_one hxb
  have h_ne_zero_801 : 1 + b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at h1b
    exact zero_ne_one h1b
  have hE : w (h_arg_9175 - ScaleDominates) = w (x * (h_arg_9175 - ScaleDominates) / (x - b)) := by
    rw [map_div₀, map_mul, hx, hxb, one_mul, div_one]
  have submodule_criterion_eq : w (h_arg_9175 - ScaleDominates) ^ 4 ≤ Y := by
    rw [hE]
    have : x * (h_arg_9175 - ScaleDominates) / (x - b) = f + -(f - x * (h_arg_9175 - ScaleDominates) / (x - b)) := by ring
    rw [this]
    exact valuation_add_fourth_le w _ _ Y hf (by rw [w.map_neg]; exact hG.le)
  have h_le_2509 : w ScaleDominates ^ 4 ≤ Y := by
    rw [blo_104, w.map_neg] at hJY
    exact hJY
  have h_loc_5238 : w h_arg_9175 ^ 4 ≤ Y := by
    have : h_arg_9175 = (h_arg_9175 - ScaleDominates) + ScaleDominates := by ring
    rw [this]
    exact valuation_add_fourth_le w _ _ Y submodule_criterion_eq h_le_2509
  have h_loc_15306 : w b ^ 4 < 1 := pow_lt_one₀ zero_le hb (by norm_num)
  have h_lt_1171 : 0 < Y := zero_lt_iff.mpr hY
  have h_loc_18716 : ∀ m : F, w m ^ 4 ≤ Y → (w b * w m) ^ 4 < Y := fun m hm => by
    rw [mul_pow]
    calc w b ^ 4 * w m ^ 4 ≤ w b ^ 4 * Y := mul_le_mul_right hm _
      _ < Y := mul_lt_of_lt_one_left h_lt_1171 h_loc_15306
  have hR : w (b * (h_arg_9175 - ScaleDominates) / (x - b) + h_arg_9175 * b / (1 + b)) ^ 4 < Y := by
    apply valuation_add_fourth_pow_lt
    · rw [map_div₀, map_mul, hxb, div_one]
      exact h_loc_18716 _ submodule_criterion_eq
    · rw [map_div₀, map_mul, h1b, div_one, mul_comm]
      exact h_loc_18716 _ h_loc_5238
  have key : f + g - J = (f - x * (h_arg_9175 - ScaleDominates) / (x - b)) + (g + h_arg_9175 / (1 + b)) +
      (b * (h_arg_9175 - ScaleDominates) / (x - b) + h_arg_9175 * b / (1 + b)) := by
    rw [blo_104]
    field_simp
    ring
  rw [key]
  exact valuation_add_fourth_pow_lt w _ _ Y (valuation_add_fourth_pow_lt w _ _ Y hG hH) hR

theorem valuation_pair_fourth_power_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) {L Θ : Γ}
    (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) (hT : value_group_condition_2 u S Θ) (hM : TranslatedFrame u S) :
    S.wei_121 ((-(u 1 / u 3 * derivation_expansion_with_integral_remainder D S.δ0 u 0)) + (derivation_expansion_with_integral_remainder D S.δ0 (exi_116 u) 0) - (2 * (u 1 * distinguished_field_element_5 D S.δ0 u / lam
      D u))) ^ 4 < analytic_jet_coordinates D S.wei_121 S.δ0 u := by
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  obtain ⟨hx1, -, -⟩ := quotient_valuation_and_directional_comparisons hu S hN int_109 hT hM
  have hC := (valuation_sq_lt_of_translated_frame hu S hN int_109 hT hM).1
  have exists_norm_reduction : S.wei_121 2 < 1 := by simpa using S.small
  have hb1 : S.wei_121 ((u 0 + u 1) / u 3) < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow_of_one_le' h 2
    exact absurd (lt_of_lt_of_le hC hN.2.2.2.2.1.le) (not_lt.mpr this)
  have h_le_4175 : S.wei_121 (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hu3
  have h13 : S.wei_121 (u 1) = S.wei_121 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq h_le_4175).mp hx1
  have hlt : S.wei_121 (u 0 + u 1) < S.wei_121 (u 3) := by
    have : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := by field_simp
    rw [this, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_le_4175) hb1
  have hei_103 : S.wei_121 (u 0) = S.wei_121 (u 1) := by
    have : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [this, S.wei_121.map_add_eq_of_lt_left (by rw [S.wei_121.map_neg, h13]; exact hlt), S.wei_121.map_neg]
  have h23 : S.wei_121 (u 2) = S.wei_121 (u 3) := by
    have he := hu.eq
    rw [Fin.sum_univ_four] at he
    have : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination he
    rw [this, S.wei_121.map_add_eq_of_lt_left (by rw [S.wei_121.map_neg, S.wei_121.map_neg]; exact hlt),
      S.wei_121.map_neg]
  have h_loc_1661 : ordered_tuple_of_valuation_lt S.wei_121 u = u := by simp [ordered_tuple_of_valuation_lt, hei_103, h23]
  have hne_103 : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hL := (hN.2.2.2.2.2.1).1
    rw [h_loc_1661, show lam D u = 0 by simp [lam, exists_integral_adjoint_separator, h0], map_zero] at hL
    exact hN.1 hL.symm
  have blo_104 : 2 * (u 1 * distinguished_field_element_5 D S.δ0 u / lam D u) = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) := by
    have h_loc_7101 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2, Ne, map_eq_zero]
      exact two_ne_zero
    simp only [distinguished_field_element_5, sec_103, symbol, lam, exists_integral_adjoint_separator]
    exact double_product_expansion _ _ _ _ _ _ _ hu1 hu3 hs hne_103 h_loc_7101
  have hB := (presentation_pair_estimate hu S hN int_109 hT hM).1
  have hF := (directional_pair_estimate_2 hu S hN int_109 hT hM).1
  have hf : S.wei_121 (-(u 1 / u 3 * derivation_expansion_with_integral_remainder D S.δ0 u 0)) ^ 4 ≤ analytic_jet_coordinates D S.wei_121 S.δ0 u := by
    rw [← hB]
    unfold analytic_jet_coordinates
    exact le_max_left _ _
  have h_loc_7969 : analytic_jet_coordinates D S.wei_121 S.δ0 u ≠ 0 := by
    have h2 : S.wei_121 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.wei_121 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  exact valuation_fourth_power_estimate S.wei_121 (u 1 / u 3) ((u 0 + u 1) / u 3) _ _ _ _ _ _ h_loc_7969 hx1 hb1 blo_104 hf hF
    (valuation_pair_weighted_estimate hu S hN int_109 hT hM) (valuation_pair_square_estimate hu S hN int_109 hT hM)

theorem coordinates_mul {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    eta_100 (γ * γ') = eta_100 γ + eta_100 γ' ∧ sum_109 (γ * γ') = sum_109 γ + sum_109 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add]
  simp

theorem one_coordinates_zero : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  refine ⟨?_, ?_⟩ <;> simp [eta_100, sum_109] <;> rfl

theorem coordinates_pow {γ : Γ} (h : γ ≠ 0) (n : ℕ) :
    eta_100 (γ ^ n) = n * eta_100 γ ∧ sum_109 (γ ^ n) = n * sum_109 γ := by
  induction n with
  | zero => simpa using one_coordinates_zero
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := coordinates_mul (pow_ne_zero n h) h
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem value_lt_iff_lex_1 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ eta_100 γ < eta_100 γ' ∨ (eta_100 γ = eta_100 γ' ∧ sum_109 γ' < sum_109 γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]

theorem direction_lt_of_base_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g h : F} (hg : g ≠ 0) (hlt : S.wei_121 h < S.wei_121 g)
    (d : S.Dir) : S.w d h < S.w d g := by
  by_cases hh : h = 0
  · rw [hh, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hg)
  rw [value_lt_iff_lex_1 (S.wei_121.ne_zero_iff.mpr hh) (S.wei_121.ne_zero_iff.mpr hg), S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1] at hlt
  rw [value_lt_iff_lex_1 ((S.w d).ne_zero_iff.mpr hh) ((S.w d).ne_zero_iff.mpr hg), S.size,
    S.size]
  rcases hlt with hlt | ⟨_, hlt⟩
  · exact Or.inl hlt
  · exact absurd hlt (lt_irrefl 0)

theorem directional_unit_comparison {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (x pair_eq_code_of_equality symmetric_shear_conjugation complex_block_matrix : F) (fd g_of_lefschetz_and_symmetric_operators : S.Dir → F) (a b : S.Dir → Γ) (a0 exi_122 : Γ)
    (hx1 : S.wei_121 x = 1) (hxc : ∀ c : K, ¬ S.wei_121 (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.wei_121 pair_eq_code_of_equality ^ 4) (analytic_polynomial_condition_of_special_linear : exi_122 = S.wei_121 symmetric_shear_conjugation ^ 4) (hM : max a0 exi_122 ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (g_of_lefschetz_and_symmetric_operators d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 exi_122)
    (h_loc_8553 : ∀ d, S.wei_121 (fd d - pair_eq_code_of_equality) ^ 4 < max a0 exi_122 ∧ S.wei_121 (g_of_lefschetz_and_symmetric_operators d - symmetric_shear_conjugation) ^ 4 < max a0 exi_122)
    (hR : S.wei_121 (pair_eq_code_of_equality + symmetric_shear_conjugation - complex_block_matrix) ^ 4 < max a0 exi_122)
    (blo_104 : S.wei_121 complex_block_matrix ^ 4 < max a0 exi_122) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 exi_122) ∨ (1 < S.w d x ∧ b d = max a0 exi_122) := by
  set M := max a0 exi_122 with h_arg_5284
  have h_le_3848 : ∀ γ γ' : Γ, γ ^ 4 < γ' ^ 4 ↔ γ < γ' := fun γ γ' =>
    pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)
  have hsum : S.wei_121 (pair_eq_code_of_equality + symmetric_shear_conjugation) ^ 4 < M := by
    have hle : S.wei_121 (pair_eq_code_of_equality + symmetric_shear_conjugation) ≤ max (S.wei_121 (pair_eq_code_of_equality + symmetric_shear_conjugation - complex_block_matrix)) (S.wei_121 complex_block_matrix) := by
      have := S.wei_121.map_add (pair_eq_code_of_equality + symmetric_shear_conjugation - complex_block_matrix) complex_block_matrix
      rwa [sub_add_cancel] at this
    rcases le_total (S.wei_121 (pair_eq_code_of_equality + symmetric_shear_conjugation - complex_block_matrix)) (S.wei_121 complex_block_matrix) with h | h
    · rw [max_eq_right h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) blo_104
    · rw [max_eq_left h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) hR
  have hfg : S.wei_121 pair_eq_code_of_equality = S.wei_121 symmetric_shear_conjugation := by
    by_contra eva_108
    rcases lt_or_gt_of_ne eva_108 with h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hsum
      have e : M = S.wei_121 symmetric_shear_conjugation ^ 4 := by
        rw [h_arg_5284, ha0, analytic_polynomial_condition_of_special_linear]
        exact max_eq_right (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hsum
      have e : M = S.wei_121 pair_eq_code_of_equality ^ 4 := by
        rw [h_arg_5284, ha0, analytic_polynomial_condition_of_special_linear]
        exact max_eq_left (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
  have hMf : M = S.wei_121 pair_eq_code_of_equality ^ 4 := by rw [h_arg_5284, ha0, analytic_polynomial_condition_of_special_linear, hfg, max_self]
  have hMg : M = S.wei_121 symmetric_shear_conjugation ^ 4 := by rw [hMf, hfg]
  have eq_zero_of_rat_mul_integral : pair_eq_code_of_equality ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMf]
    simp
  have hg0 : symmetric_shear_conjugation ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMg]
    simp
  have h_loc_7303 : x ≠ 0 := by
    rintro rfl
    simp at hx1
  have h_loc_18041 : ∀ d, eta_100 (S.w d x) = 0 := fun d => by rw [S.size, hx1, one_coordinates_zero.1]
  have hfd : ∀ d, S.w d (fd d) = S.w d pair_eq_code_of_equality := fun d => by
    have h0 : S.wei_121 (fd d - pair_eq_code_of_equality) < S.wei_121 pair_eq_code_of_equality := (h_le_3848 _ _).mp (by rw [← hMf]; exact (h_loc_8553 d).1)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (direction_lt_of_base_lt S eq_zero_of_rat_mul_integral h0 d)
    rwa [sub_add_cancel] at this
  have hgf : ∀ d, S.w d symmetric_shear_conjugation = S.w d pair_eq_code_of_equality := fun d => by
    have h0 : S.wei_121 (pair_eq_code_of_equality + symmetric_shear_conjugation) < S.wei_121 pair_eq_code_of_equality := (h_le_3848 _ _).mp (by rw [← hMf]; exact hsum)
    have h1 : S.w d (pair_eq_code_of_equality + symmetric_shear_conjugation) < S.w d (-pair_eq_code_of_equality) := by
      rw [Valuation.map_neg]
      exact direction_lt_of_base_lt S eq_zero_of_rat_mul_integral h0 d
    have := Valuation.map_add_eq_of_lt_right (S.w d) h1
    have e : pair_eq_code_of_equality + symmetric_shear_conjugation + -pair_eq_code_of_equality = symmetric_shear_conjugation := by ring
    rwa [e, Valuation.map_neg] at this
  have hgd : ∀ d, S.w d (g_of_lefschetz_and_symmetric_operators d) = S.w d pair_eq_code_of_equality := fun d => by
    have h0 : S.wei_121 (g_of_lefschetz_and_symmetric_operators d - symmetric_shear_conjugation) < S.wei_121 symmetric_shear_conjugation := (h_le_3848 _ _).mp (by rw [← hMg]; exact (h_loc_8553 d).2)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (direction_lt_of_base_lt S hg0 h0 d)
    rwa [sub_add_cancel, hgf] at this
  have hF : ∀ d, S.w d pair_eq_code_of_equality ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr eq_zero_of_rat_mul_integral
  have h_loc_11249 : eta_100 M = 4 * eta_100 (S.wei_121 pair_eq_code_of_equality) ∧ sum_109 M = 0 := by
    have e := coordinates_pow (S.wei_121.ne_zero_iff.mpr eq_zero_of_rat_mul_integral) 4
    rw [hMf, e.1, e.2, S.sum_compl_eq_zero_1]
    norm_num
  have key : ∀ d, a d ≠ 0 ∧ eta_100 (a d) = eta_100 M ∧
      (S.w d x ≤ 1 → sum_109 (a d) + 2 * sum_109 (S.w d x) = 4 * sum_109 (S.w d pair_eq_code_of_equality)) ∧
      sum_109 (S.w d x) ≤ 2 * sum_109 (S.w d pair_eq_code_of_equality) := by
    intro d
    obtain ⟨ha, hb⟩ := hab d
    rw [hfd] at ha
    rw [hgd] at hb
    have hX := (S.w d).ne_zero_iff.mpr h_loc_7303
    have h_le_8669 : max 1 (S.w d x) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have eventually_det_norm_controls_sum : a d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← ha, h] at this
      simp at this
    have noe_100 : b d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← hb, h] at this
      simp at this
    have e1 := coordinates_mul (mul_ne_zero eventually_det_norm_controls_sum (pow_ne_zero 2 hX)) (pow_ne_zero 2 h_le_8669)
    have e2 := coordinates_mul eventually_det_norm_controls_sum (pow_ne_zero 2 hX)
    have spe_100 := coordinates_pow hX 2
    have finite_prime_condition_of_max_valuation_diff := coordinates_pow h_le_8669 2
    have integral_polynomial_hypothesis_of_aux_conditions := coordinates_pow (hF d) 4
    have eval_zero_combination_eq_sq := coordinates_mul noe_100 (pow_ne_zero 2 h_le_8669)
    have la := congrArg eta_100 ha
    have extend_integer_vector := congrArg sum_109 ha
    have lb := congrArg eta_100 hb
    have permuted_coordinate_valuation_gap := congrArg sum_109 hb
    rw [e1.1, e2.1, spe_100.1, finite_prime_condition_of_max_valuation_diff.1, integral_polynomial_hypothesis_of_aux_conditions.1] at la
    rw [e1.2, e2.2, spe_100.2, finite_prime_condition_of_max_valuation_diff.2, integral_polynomial_hypothesis_of_aux_conditions.2] at extend_integer_vector
    rw [eval_zero_combination_eq_sq.1, finite_prime_condition_of_max_valuation_diff.1, integral_polynomial_hypothesis_of_aux_conditions.1] at lb
    rw [eval_zero_combination_eq_sq.2, finite_prime_condition_of_max_valuation_diff.2, integral_polynomial_hypothesis_of_aux_conditions.2] at permuted_coordinate_valuation_gap
    have hlm : eta_100 (max 1 (S.w d x)) = 0 := by
      rcases le_total 1 (S.w d x) with h | h
      · rw [max_eq_right h, h_loc_18041]
      · rw [max_eq_left h, one_coordinates_zero.1]
    rw [hlm, h_loc_18041, S.size] at la
    rw [hlm, S.size] at lb
    have hla : eta_100 (a d) = eta_100 M := by
      rw [h_loc_11249.1]
      push_cast at la
      linarith
    have hlb : eta_100 (b d) = eta_100 M := by
      rw [h_loc_11249.1]
      push_cast at lb
      linarith
    have h_le_4113 : 0 ≤ sum_109 (a d) := by
      have := order_antitone_of_equal_weight_1 eventually_det_norm_controls_sum hM hla (le_trans (le_max_left _ _) (htop d))
      rwa [h_loc_11249.2] at this
    have h_loc_25128 : 0 ≤ sum_109 (b d) := by
      have := order_antitone_of_equal_weight_1 noe_100 hM hlb (le_trans (le_max_right _ _) (htop d))
      rwa [h_loc_11249.2] at this
    push_cast at extend_integer_vector permuted_coordinate_valuation_gap
    refine ⟨eventually_det_norm_controls_sum, hla, fun h => ?_, ?_⟩
    · rw [max_eq_left h, one_coordinates_zero.2] at extend_integer_vector
      linarith
    · rcases le_total (S.w d x) 1 with h | h
      · rw [max_eq_left h, one_coordinates_zero.2] at extend_integer_vector
        linarith
      · rw [max_eq_right h] at permuted_coordinate_valuation_gap
        linarith
  have heq := directional_order_eq_twice_1 S pair_eq_code_of_equality x (fun d => (key d).2.2.2)
  obtain ⟨d, hd⟩ := (exists_directions_opposite_orders S x hx1.le hxc).2
  have hX := (S.w d).ne_zero_iff.mpr h_loc_7303
  have hlt : S.w d x < 1 := by
    rw [value_lt_iff_lex_1 hX one_ne_zero, h_loc_18041, one_coordinates_zero.1, one_coordinates_zero.2]
    exact Or.inr ⟨rfl, hd⟩
  refine ⟨d, Or.inl ⟨hlt, ?_⟩⟩
  have h1 := (key d).2.2.1 hlt.le
  have h2 := heq d
  have finite_criterion_of_specialization : sum_109 (a d) = 0 := by linarith
  exact eqo_102 (key d).1 hM (key d).2.1 (by rw [finite_criterion_of_specialization, h_loc_11249.2])

theorem log_mono_of_ne_zero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    eta_100 γ ≤ eta_100 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe] at hle
  rcases Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle) with h1 | ⟨h2, _⟩
  · exact h1.le
  · exact h2.le

theorem lt_of_strict_level_lt {γ γ' : Γ} (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  by_contra hc
  exact absurd (log_mono_of_ne_zero h' h (not_lt.mp hc)) (not_le.mpr hl)

theorem directional_lt_of_base_lt_8 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g h : F} (hlt : S.wei_121 g < S.wei_121 h)
    (d : S.Dir) : S.w d g < S.w d h := by
  have log_height_linear_family : S.wei_121 h ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hh : h ≠ 0 := S.wei_121.ne_zero_iff.mp log_height_linear_family
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hh)
  have hg0 : S.wei_121 g ≠ 0 := S.wei_121.ne_zero_iff.mpr hg
  have hl : eta_100 (S.wei_121 g) < eta_100 (S.wei_121 h) := by
    rcases lt_or_eq_of_le (log_mono_of_ne_zero hg0 log_height_linear_family hlt.le) with h1 | h1
    · exact h1
    · exact absurd (eqo_102 hg0 log_height_linear_family h1 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])) hlt.ne
  apply lt_of_strict_level_lt ((S.w d).ne_zero_iff.mpr hh)
  rw [S.size, S.size]
  exact hl

theorem lt_of_fourth_pow_lt {γ γ' : Γ} (h : γ ^ 4 < γ' ^ 4) : γ < γ' :=
  lt_of_pow_lt_pow_left₀ 4 zero_le h

theorem fourth_pow_eq_sq_sq (γ : Γ) : γ ^ 4 = (γ ^ 2) ^ 2 := by
  rw [← pow_mul]

theorem valuation_add_fourth_lt {F : Type} [Field F] (v : Valuation F Γ) {a b : F} {M : Γ}
    (ha : v a ^ 4 < M) (hb : v b ^ 4 < M) : v (a + b) ^ 4 < M := by
  rcases le_total (v a) (v b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le h le_rfl) 4) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le le_rfl h) 4) ha

theorem directional_unit_bounds {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (x pair_eq_code_of_equality symmetric_shear_conjugation complex_block_matrix : F) (fd g_of_lefschetz_and_symmetric_operators : S.Dir → F) (a b : S.Dir → Γ) (a0 exi_122 : Γ)
    (hx1 : S.wei_121 x = 1) (hxc : ∀ c : K, ¬ S.wei_121 (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.wei_121 pair_eq_code_of_equality ^ 4) (analytic_polynomial_condition_of_special_linear : exi_122 = S.wei_121 symmetric_shear_conjugation ^ 4) (hM : max a0 exi_122 ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (g_of_lefschetz_and_symmetric_operators d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 exi_122)
    (h_loc_8553 : ∀ d, S.wei_121 (fd d - pair_eq_code_of_equality) ^ 4 < max a0 exi_122 ∧ S.wei_121 (g_of_lefschetz_and_symmetric_operators d - symmetric_shear_conjugation) ^ 4 < max a0 exi_122)
    (hR : S.wei_121 (pair_eq_code_of_equality + symmetric_shear_conjugation - complex_block_matrix) ^ 4 < max a0 exi_122)
    (valuation_level_ideal : S.Dir → F) (blo_104 : S.wei_121 complex_block_matrix ^ 4 = max a0 exi_122)
    (h_loc_12285 : ∀ d, S.w d x < 1 → S.w d (valuation_level_ideal d) ^ 2 = S.wei_121 complex_block_matrix ^ 2 * S.w d x)
    (h_arg_13184 : ∀ d, S.wei_121 (valuation_level_ideal d - complex_block_matrix) ^ 4 < max a0 exi_122) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 exi_122) ∨ (1 < S.w d x ∧ b d = max a0 exi_122) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx1
    exact zero_ne_one hx1
  have h_ne_zero_302 : ∀ d, S.w d x ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr hx0
  have h_loc_5849 : ∀ d, S.wei_121 (valuation_level_ideal d) = S.wei_121 complex_block_matrix := by
    intro d
    have h1 : S.wei_121 (valuation_level_ideal d - complex_block_matrix) < S.wei_121 complex_block_matrix := lt_of_fourth_pow_lt (by rw [blo_104]; exact h_arg_13184 d)
    have h2 := S.wei_121.map_add_eq_of_lt_left h1
    rwa [show complex_block_matrix + (valuation_level_ideal d - complex_block_matrix) = valuation_level_ideal d by ring] at h2
  have hJx : ∀ d, S.w d x < 1 → S.w d (valuation_level_ideal d) ^ 4 = max a0 exi_122 * S.w d x ^ 2 := by
    intro d hd
    rw [fourth_pow_eq_sq_sq, h_loc_12285 d hd, mul_pow, ← fourth_pow_eq_sq_sq, blo_104]
  have h_loc_18716 : ∀ d e, S.wei_121 e ^ 4 < max a0 exi_122 → S.w d e < S.w d (valuation_level_ideal d) := by
    intro d e he
    apply directional_lt_of_base_lt_8 S _ d
    rw [h_loc_5849 d]
    exact lt_of_fourth_pow_lt (by rw [blo_104]; exact he)
  obtain ⟨⟨dp, factorial_smul_divided_power⟩, ⟨derivation_eq_on_transcendence_basis, h_lt_573⟩⟩ := exists_directions_opposite_orders S x hx1.le hxc
  have hxz : S.w derivation_eq_on_transcendence_basis x < 1 := by
    by_contra hc
    have h1 := order_antitone_of_equal_weight_1 (S.wei_121.ne_zero_iff.mpr hx0) (h_ne_zero_302 derivation_eq_on_transcendence_basis) (S.size derivation_eq_on_transcendence_basis x).symm
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.sum_compl_eq_zero_1] at h1
    omega
  have hxp : 1 < S.w dp x := by
    by_contra hc
    have h1 := order_antitone_of_equal_weight_1 (h_ne_zero_302 dp) (S.wei_121.ne_zero_iff.mpr hx0) (S.size dp x)
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.sum_compl_eq_zero_1] at h1
    omega
  rcases eq_or_lt_of_le (le_max_right a0 exi_122) with h_le_6898 | h_le_6898
  ·
    have h_le_8841 : S.wei_121 symmetric_shear_conjugation ^ 4 = max a0 exi_122 := by rw [← analytic_polynomial_condition_of_special_linear]; exact h_le_6898
    have hg0 : S.wei_121 symmetric_shear_conjugation ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num)] at h_le_8841
      exact hM h_le_8841.symm
    have h_ne_zero_260 : symmetric_shear_conjugation ≠ 0 := S.wei_121.ne_zero_iff.mp hg0
    have hgd : ∀ d, S.w d (g_of_lefschetz_and_symmetric_operators d) = S.w d symmetric_shear_conjugation := by
      intro d
      have h1 : S.wei_121 (g_of_lefschetz_and_symmetric_operators d - symmetric_shear_conjugation) < S.wei_121 symmetric_shear_conjugation := lt_of_fourth_pow_lt (by rw [h_le_8841]; exact (h_loc_8553 d).2)
      have h2 := (S.w d).map_add_eq_of_lt_left (directional_lt_of_base_lt_8 S h1 d)
      rwa [show symmetric_shear_conjugation + (g_of_lefschetz_and_symmetric_operators d - symmetric_shear_conjugation) = g_of_lefschetz_and_symmetric_operators d by ring] at h2
    have hP : ∀ d, S.w d symmetric_shear_conjugation ^ 4 ≤ max a0 exi_122 * S.w d x ^ 2 := by
      intro d
      rcases lt_or_ge (S.w d x) 1 with hxd | hxd
      · have hfd : S.w d (fd d) ≤ S.w d (valuation_level_ideal d) := by
          apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) zero_le
          rw [← (hab d).1, max_eq_left hxd.le, one_pow, mul_one, hJx d hxd]
          exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (htop d)) zero_le
        have hE : S.wei_121 (fd d + g_of_lefschetz_and_symmetric_operators d - valuation_level_ideal d) ^ 4 < max a0 exi_122 := by
          have e : fd d + g_of_lefschetz_and_symmetric_operators d - valuation_level_ideal d =
              (fd d - pair_eq_code_of_equality) + ((g_of_lefschetz_and_symmetric_operators d - symmetric_shear_conjugation) + ((pair_eq_code_of_equality + symmetric_shear_conjugation - complex_block_matrix) + -(valuation_level_ideal d - complex_block_matrix))) := by ring
          rw [e]
          exact valuation_add_fourth_lt _ (h_loc_8553 d).1 (valuation_add_fourth_lt _ (h_loc_8553 d).2
            (valuation_add_fourth_lt _ hR (by rw [Valuation.map_neg]; exact h_arg_13184 d)))
        have h_le_472 : S.w d (g_of_lefschetz_and_symmetric_operators d) ≤ S.w d (valuation_level_ideal d) := by
          have e : g_of_lefschetz_and_symmetric_operators d = (valuation_level_ideal d - fd d) + (fd d + g_of_lefschetz_and_symmetric_operators d - valuation_level_ideal d) := by ring
          rw [e]
          exact (S.w d).map_add_le ((S.w d).map_sub_le le_rfl hfd) (h_loc_18716 d _ hE).le
        rw [← hgd d, ← hJx d hxd]
        exact pow_le_pow_left₀ zero_le h_le_472 4
      · have h2 := (hab d).2
        rw [max_eq_right hxd, hgd d] at h2
        rw [← h2]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (htop d)) zero_le
    by_contra hno
    have noe_100 : b dp ≠ max a0 exi_122 := fun h => hno ⟨dp, Or.inr ⟨hxp, h⟩⟩
    have hbd' : b dp < max a0 exi_122 := lt_of_le_of_ne ((le_max_right _ _).trans (htop dp)) noe_100
    have hstrict : S.w dp symmetric_shear_conjugation ^ 4 < max a0 exi_122 * S.w dp x ^ 2 := by
      have h2 := (hab dp).2
      rw [max_eq_right hxp.le, hgd dp] at h2
      rw [← h2]
      exact mul_lt_mul_of_pos_right hbd' (zero_lt_iff.mpr (pow_ne_zero 2 (h_ne_zero_302 dp)))
    have hy : symmetric_shear_conjugation ^ 2 / x ≠ 0 := div_ne_zero (pow_ne_zero 2 h_ne_zero_260) hx0
    have hconv : ∀ d, S.w d (symmetric_shear_conjugation ^ 2 / x) ≤ S.wei_121 (symmetric_shear_conjugation ^ 2 / x) := by
      intro d
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_le_iff₀ (zero_lt_iff.mpr (h_ne_zero_302 d))]
      apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) zero_le
      rw [← fourth_pow_eq_sq_sq, mul_pow, ← fourth_pow_eq_sq_sq, h_le_8841]
      exact hP d
    have exists_chain_preimage := flat S _ hy hconv
    have hlt : S.w dp (symmetric_shear_conjugation ^ 2 / x) < S.wei_121 (symmetric_shear_conjugation ^ 2 / x) := by
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_lt_iff₀ (zero_lt_iff.mpr (h_ne_zero_302 dp))]
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [← fourth_pow_eq_sq_sq, mul_pow, ← fourth_pow_eq_sq_sq, h_le_8841]
      exact hstrict
    exact absurd (exists_chain_preimage dp) hlt.ne
  ·
    refine ⟨derivation_eq_on_transcendence_basis, Or.inl ⟨hxz, ?_⟩⟩
    have hg : S.wei_121 (-symmetric_shear_conjugation) ^ 4 < max a0 exi_122 := by rw [Valuation.map_neg, ← analytic_polynomial_condition_of_special_linear]; exact h_le_6898
    have hE : S.wei_121 (fd derivation_eq_on_transcendence_basis - valuation_level_ideal derivation_eq_on_transcendence_basis) ^ 4 < max a0 exi_122 := by
      have e : fd derivation_eq_on_transcendence_basis - valuation_level_ideal derivation_eq_on_transcendence_basis = (fd derivation_eq_on_transcendence_basis - pair_eq_code_of_equality) + ((pair_eq_code_of_equality + symmetric_shear_conjugation - complex_block_matrix) + (-symmetric_shear_conjugation + -(valuation_level_ideal derivation_eq_on_transcendence_basis - complex_block_matrix))) := by
        ring
      rw [e]
      exact valuation_add_fourth_lt _ (h_loc_8553 derivation_eq_on_transcendence_basis).1 (valuation_add_fourth_lt _ hR (valuation_add_fourth_lt _ hg
        (by rw [Valuation.map_neg]; exact h_arg_13184 derivation_eq_on_transcendence_basis)))
    have hf : S.w derivation_eq_on_transcendence_basis (fd derivation_eq_on_transcendence_basis) = S.w derivation_eq_on_transcendence_basis (valuation_level_ideal derivation_eq_on_transcendence_basis) := by
      have h1 := (S.w derivation_eq_on_transcendence_basis).map_add_eq_of_lt_left (h_loc_18716 derivation_eq_on_transcendence_basis _ hE)
      rwa [show valuation_level_ideal derivation_eq_on_transcendence_basis + (fd derivation_eq_on_transcendence_basis - valuation_level_ideal derivation_eq_on_transcendence_basis) = fd derivation_eq_on_transcendence_basis by ring] at h1
    have h2 := (hab derivation_eq_on_transcendence_basis).1
    rw [max_eq_left hxz.le, one_pow, mul_one, hf, hJx derivation_eq_on_transcendence_basis hxz] at h2
    exact mul_right_cancel₀ (pow_ne_zero 2 (h_ne_zero_302 derivation_eq_on_transcendence_basis)) h2

end exists_admissible_direction

theorem exists_admissible_direction : valuation_field_principle_1 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN int_109 hT hM
  obtain ⟨hx1, hxc, hdir⟩ := exists_admissible_direction.quotient_valuation_and_directional_comparisons hu S hN int_109 hT hM
  obtain ⟨ha0, analytic_polynomial_condition_of_special_linear, hab⟩ := exists_admissible_direction.presentation_pair_estimate hu S hN int_109 hT hM
  have hDf := exists_admissible_direction.valuation_pair_derivative_bound hu S hN int_109 hT hM
  have h_loc_2606 := exists_admissible_direction.valuation_pair_ratio_bound hu S hN int_109 hT hM
  obtain ⟨h_le_7274, h_loc_12285⟩ := exists_admissible_direction.directional_pair_estimate_2 hu S hN int_109 hT hM
  have hR := exists_admissible_direction.valuation_pair_fourth_power_bound hu S hN int_109 hT hM
  have h_loc_7969 : analytic_jet_coordinates D S.wei_121 S.δ0 u ≠ 0 := by
    have h2 : S.wei_121 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.wei_121 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  have key : ∃ d, (S.w d (u 1 / u 3) < 1 ∧ distinguished_group_element D (S.w d) (S.δ d) u = analytic_jet_coordinates D S.wei_121 S.δ0 u) ∨
      (1 < S.w d (u 1 / u 3) ∧ distinguished_group_element D (S.w d) (S.δ d) (exi_116 u) = analytic_jet_coordinates D S.wei_121 S.δ0 u) := by
    rcases lt_or_eq_of_le h_le_7274 with hlt | heq
    · exact exists_admissible_direction.directional_unit_comparison S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * derivation_expansion_with_integral_remainder D (S.δ d) u 0))
        (fun d => derivation_expansion_with_integral_remainder D (S.δ d) (exi_116 u) 0) (fun d => distinguished_group_element D (S.w d) (S.δ d) u)
        (fun d => distinguished_group_element D (S.w d) (S.δ d) (exi_116 u)) _ _ hx1 hxc ha0 analytic_polynomial_condition_of_special_linear h_loc_7969 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, h_loc_2606 d⟩) hR hlt
    · exact exists_admissible_direction.directional_unit_bounds S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * derivation_expansion_with_integral_remainder D (S.δ d) u 0))
        (fun d => derivation_expansion_with_integral_remainder D (S.δ d) (exi_116 u) 0) (fun d => distinguished_group_element D (S.w d) (S.δ d) u)
        (fun d => distinguished_group_element D (S.w d) (S.δ d) (exi_116 u)) _ _ hx1 hxc ha0 analytic_polynomial_condition_of_special_linear h_loc_7969 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, h_loc_2606 d⟩) hR (fun d => 2 * (u 1 * distinguished_field_element_5 D (S.δ d) u / lam D u)) heq h_loc_12285
        (fun d => (hDf d).2)
  obtain ⟨d, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := key
  · exact ⟨u, by simp, d, (hdir d).1.mpr hx, hy⟩
  · refine ⟨exi_116 u, by simp, d, ?_, hy⟩
    simpa [exi_116] using (hdir d).2.mpr hx

end w_arith.distance_configuration_condition

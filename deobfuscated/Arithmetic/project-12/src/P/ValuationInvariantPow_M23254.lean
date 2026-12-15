import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField


namespace fermionic_vacuum_relations_3

def derivation_expression_on_quadruple_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6

theorem order_antitone_of_equal_log {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ')
    (hle : γ ≤ γ') : sum_109 γ' ≤ sum_109 γ := by
  unfold eta_100 at hl
  unfold sum_109
  rw [dif_neg h0] at hl ⊢
  rw [dif_neg h1] at hl ⊢
  have h := (WithZero.unzero_le_unzero h0 h1).2 hle
  have h' : Multiplicative.toAdd (WithZero.unzero h0) ≤
      Multiplicative.toAdd (WithZero.unzero h1) := Multiplicative.toAdd_le.2 h
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h2)
  · linarith

theorem eq_of_log_order_eq {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ')
    (ho : sum_109 γ = sum_109 γ') : γ = γ' := by
  unfold eta_100 at hl
  unfold sum_109 at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem directional_eq_base {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (g : F) (h : ∀ d, S.w d g ≤ S.wei_121 g) : ∀ d, S.w d g = S.wei_121 g := by
  intro d
  by_cases hg : g = 0
  · subst hg
    simp
  have hn : ∀ e, S.w e g ≠ 0 := fun e => (Valuation.ne_zero_iff _).2 hg
  have form_nonneg_of_mem : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hpos : ∀ e, 0 ≤ sum_109 (S.w e g) := by
    intro e
    have := order_antitone_of_equal_log (hn e) form_nonneg_of_mem (S.size e g) (h e)
    rw [S.sum_compl_eq_zero_1 g] at this
    exact this
  have hfin : Function.HasFiniteSupport fun e => sum_109 (S.w e g) := S.fin g
  have house_zero_2 : sum_109 (S.w d g) = 0 := by
    have h1 := single_le_finsum d hfin hpos
    rw [S.sum g] at h1
    exact le_antisymm h1 (hpos d)
  exact eq_of_log_order_eq (hn d) form_nonneg_of_mem (S.size d g) (by rw [house_zero_2, S.sum_compl_eq_zero_1 g])

theorem lt_one_of_log_neg_1 {γ : Γ} (h : eta_100 γ < 0) : γ < 1 := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    simp [eta_100] at h
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : eta_100 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [eta_100, h0]
  rw [hl] at h
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  left
  simpa using h

theorem log_neg_of_order_zero {γ : Γ} (h0 : γ ≠ 0) (finite_criterion_of_specialization : sum_109 γ = 0) (h : γ < 1) : eta_100 γ < 0 := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : eta_100 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [eta_100, h0]
  have ho : (ofLex (Multiplicative.toAdd m)).2 = 0 := by
    have e : sum_109 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
      simp [sum_109, h0]
    rw [e] at finite_criterion_of_specialization
    exact neg_eq_zero.mp finite_criterion_of_specialization
  rw [hl]
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · simpa using h
  · simp [ho] at h

theorem directional_valuation_lt_of_base_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {x y : F} (h : S.wei_121 x < S.wei_121 y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hy0 : 0 < S.wei_121 y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have h_loc_14963 : 0 < S.w d y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  by_cases hx : x = 0
  · simpa [hx] using h_loc_14963
  have hg : S.wei_121 (x / y) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ hy0).mpr h
  have hg0 : S.wei_121 (x / y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (div_ne_zero hx hy)
  have hlg := log_neg_of_order_zero hg0 (S.sum_compl_eq_zero_1 _) hg
  rw [← S.size d] at hlg
  have hd := lt_one_of_log_neg_1 hlg
  rw [Valuation.map_div] at hd
  exact (div_lt_one₀ h_loc_14963).mp hd

theorem tuple_height_eq_max_1 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  refine le_antisymm (Finset.sup_le fun k _ => ?_) ?_
  · fin_cases k <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem directional_scales_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hem : e721402 S.wei_121 c < 1) :
    e721402 (S.w d) c < 1 ∧ e721402 (S.w d) (exi_116 c) = 1 := by
  have lie_103 : 0 < n746359 S.wei_121 c := by
    rw [tuple_height_eq_max_1]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hei_103 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < max (S.wei_121 (c 2)) (S.wei_121 (c 3)) := by
    have h : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < n746359 S.wei_121 c := (div_lt_one₀ lie_103).mp hem
    rw [tuple_height_eq_max_1] at h
    by_contra h'
    rw [max_eq_left (not_lt.mp h')] at h
    exact lt_irrefl _ h
  obtain ⟨j, hj, h_le_535⟩ : ∃ j, S.wei_121 (c j) = max (S.wei_121 (c 2)) (S.wei_121 (c 3)) ∧
      ∀ v : Valuation F Γ, v (c j) ≤ max (v (c 2)) (v (c 3)) := by
    rcases le_total (S.wei_121 (c 2)) (S.wei_121 (c 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have has_matrix_derivative_at_ratio := directional_valuation_lt_of_base_lt S d (x := c 0) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_left _ _) hei_103)
  have exists_normalized_moment_derivative := directional_valuation_lt_of_base_lt S d (x := c 1) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_right _ _) hei_103)
  have hlt : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) :=
    lt_of_lt_of_le (max_lt has_matrix_derivative_at_ratio exists_normalized_moment_derivative) (h_le_535 _)
  have h_loc_1758 : n746359 (S.w d) c = max (S.w d (c 2)) (S.w d (c 3)) := by
    rw [tuple_height_eq_max_1, max_eq_right hlt.le]
  have hpos : 0 < max (S.w d (c 2)) (S.w d (c 3)) := lt_of_le_of_lt zero_le hlt
  constructor
  · unfold e721402
    rw [h_loc_1758]
    exact (div_lt_one₀ hpos).mpr hlt
  · have h_loc_13543 : n746359 (S.w d) (exi_116 c) = n746359 (S.w d) c := by
      rw [tuple_height_eq_max_1, tuple_height_eq_max_1 (S.w d) c, max_comm]
      simp [exi_116]
    unfold e721402
    rw [h_loc_13543, h_loc_1758]
    simp only [exi_116]
    exact div_self hpos.ne'


theorem generic_tuple_transform_condition (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (i : Fin 3) (s : Bool)
    (hs : measure_regular_on D S.wei_121 S.δ0 (max_101 s (pro_100 (algebraMap K F z) i a))) (d : S.Dir) :
    S.w d 2 < 1 ∧ ∃ s', measure_regular_on D (S.w d) (S.δ d) (max_101 s' (pro_100 (algebraMap K F z) i a)) ∧
      valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) =
        distinguished_value_1 D (S.w d) (S.δ d) (max_101 s' (pro_100 (algebraMap K F z) i a)) ∧
      zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) =
        valuation_threshold D (S.w d) (S.δ d) (max_101 s' (pro_100 (algebraMap K F z) i a)) ∧
      (e721402 S.wei_121 (max_101 s (pro_100 (algebraMap K F z) i a)) < 1 → s' = s) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw0 : S.wei_121 2 < 1 := by simpa using S.small
  have hw : S.w d 2 < 1 := by
    have h := directional_valuation_lt_of_base_lt S d (x := 2) (y := 1) (by simpa using S.small)
    simpa using h
  obtain ⟨s', hs'⟩ := ((hT K F D S a z 1 hz ha).2 d).2.2 i ⟨s, hs⟩
  obtain ⟨hxi, smo_100, -⟩ :=
    (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hw (S.ap d) hζ ha (i, s')).2 hs'
  refine ⟨hw, s', hs', hxi, smo_100, fun hem => ?_⟩
  by_contra eva_108
  have hacc : ∀ b : Fin 4 → F, exi_116 (exi_116 b) = b := by
    intro b
    funext j
    fin_cases j <;> rfl
  have h_exists_14 : max_101 s' (pro_100 (algebraMap K F z) i a) =
      exi_116 (max_101 s (pro_100 (algebraMap K F z) i a)) := by
    cases s <;> cases s' <;> simp [max_101, hacc] at eva_108 ⊢
  have hme_100 := (hC K F D S.wei_121 S.δ0 a (algebraMap K F z) hw0 S.mul_vec_projection hζ ha (i, s)).1
  obtain ⟨hlt, heq⟩ := directional_scales_lt_one S d (max_101 s (pro_100 (algebraMap K F z) i a)) hme_100.ne hem
  have hR : measure_regular_on D (S.w d) (S.δ d) (exi_116 (max_101 s (pro_100 (algebraMap K F z) i a))) := by
    rw [← h_exists_14]; exact hs'
  unfold measure_regular_on at hR
  split_ifs at hR with h
  · rw [heq] at h
    exact lt_irrefl _ h
  · rw [hacc] at hR
    rw [hR.1] at hlt
    exact lt_irrefl _ hlt

theorem real_coordinate_coe_3 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold eta_100; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem order_coe_1 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold sum_109; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem lt_of_log_lt_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : eta_100 x < eta_100 y) : x < y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [real_coordinate_coe_3, real_coordinate_coe_3] at h
  rw [WithZero.coe_lt_coe]
  show Multiplicative.toAdd u < Multiplicative.toAdd v
  exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem real_part_le_of_le {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [real_coordinate_coe_3, real_coordinate_coe_3]
  rw [WithZero.coe_le_coe] at h
  change Multiplicative.toAdd u ≤ Multiplicative.toAdd v at h
  rcases Prod.Lex.le_iff.1 h with h' | h'
  · exact h'.le
  · exact h'.1.le

theorem log_lt_of_lt_of_order_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : sum_109 x = sum_109 y) (h : x < y) :
    eta_100 x < eta_100 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [real_coordinate_coe_3, real_coordinate_coe_3]
  rw [order_coe_1, order_coe_1, neg_inj] at ho
  rw [WithZero.coe_lt_coe] at h
  change Multiplicative.toAdd u < Multiplicative.toAdd v at h
  rcases Prod.Lex.lt_iff.1 h with h' | h'
  · exact h'
  · exact absurd h'.2 (by rw [ho]; exact lt_irrefl _)

theorem log_mul_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x * y) = eta_100 x + eta_100 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, real_coordinate_coe_3, real_coordinate_coe_3, real_coordinate_coe_3,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem log_pow_3 {x : Γ} (hx : x ≠ 0) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, real_coordinate_coe_3]
    rfl
  | succ n ih =>
    rw [pow_succ, log_mul_1 (pow_ne_zero n hx) hx, ih]
    push_cast; ring

theorem log_value_max_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (max x y) = max (eta_100 x) (eta_100 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (real_part_le_of_le hx hy h)]
  · rw [max_eq_left h, max_eq_left (real_part_le_of_le hy hx h)]

theorem log_min_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (min x y) = min (eta_100 x) (eta_100 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (real_part_le_of_le hx hy h)]
  · rw [min_eq_right h, min_eq_right (real_part_le_of_le hy hx h)]

theorem min_block_max_pos {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    0 < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) :=
  lt_min (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0))) (le_max_left _ _))
    (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 2))) (le_max_left _ _))

theorem statistic_lt_pair_max_pow {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    o097893 w b < scaled_from_cols_weight_le w b ^ 8 ↔
      w (loc_100 b) < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 := by
  have hA : 0 < n746359 w b :=
    lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0)))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  unfold o097893 scaled_from_cols_weight_le
  rw [div_pow]
  exact div_lt_div_iff_of_pos_right (pow_pos hA 8)

theorem log_pair_max_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    eta_100 (min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3)))) =
      min (max (eta_100 (w (b 0))) (eta_100 (w (b 1)))) (max (eta_100 (w (b 2))) (eta_100 (w (b 3)))) := by
  have h : ∀ j, w (b j) ≠ 0 := fun j => (map_ne_zero w).2 (hb j)
  rw [log_min_1, log_value_max_eq (h 0) (h 1), log_value_max_eq (h 2) (h 3)]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem directional_statistic_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0) (h : o097893 S.wei_121 b < scaled_from_cols_weight_le S.wei_121 b ^ 8)
    (d : S.Dir) : o097893 (S.w d) b < scaled_from_cols_weight_le (S.w d) b ^ 8 := by
  have hM : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 ≠ 0 :=
    fun w => pow_ne_zero 8 (ne_of_gt (min_block_max_pos w b hb))
  rw [statistic_lt_pair_max_pow _ b hb] at h ⊢
  by_cases hbe : loc_100 b = 0
  · rw [hbe, map_zero]
    exact zero_lt_iff.2 (hM _)
  have h0 : S.wei_121 (loc_100 b) ≠ 0 := (map_ne_zero _).2 hbe
  have hd : S.w d (loc_100 b) ≠ 0 := (map_ne_zero _).2 hbe
  obtain ⟨i, hi⟩ : ∃ i, min (max (S.wei_121 (b 0)) (S.wei_121 (b 1))) (max (S.wei_121 (b 2)) (S.wei_121 (b 3))) =
      S.wei_121 (b i) := by
    rcases max_choice (S.wei_121 (b 0)) (S.wei_121 (b 1)) with h1 | h1 <;>
    rcases max_choice (S.wei_121 (b 2)) (S.wei_121 (b 3)) with h2 | h2 <;>
    rcases min_choice (max (S.wei_121 (b 0)) (S.wei_121 (b 1))) (max (S.wei_121 (b 2)) (S.wei_121 (b 3))) with
      h3 | h3 <;> rw [h3] <;>
    first | exact ⟨0, h1⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2⟩ | exact ⟨3, h2⟩
  have ho : sum_109 (S.wei_121 (loc_100 b)) =
      sum_109 (min (max (S.wei_121 (b 0)) (S.wei_121 (b 1))) (max (S.wei_121 (b 2)) (S.wei_121 (b 3))) ^ 8) := by
    rw [hi, ← map_pow, S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]
  have first_period_eq : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ≠ 0 :=
    fun w => ne_of_gt (min_block_max_pos w b hb)
  have hl := log_lt_of_lt_of_order_eq h0 (hM _) ho h
  apply lt_of_log_lt_1 hd (hM _)
  rw [log_pow_3 (first_period_eq _), log_pair_max_bound _ b hb] at hl ⊢
  simp only [S.size]
  exact hl

theorem lt_of_log_value_lt_1 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [eta_100, eta_100, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem log_value_strict_comparison_2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : sum_109 γ = sum_109 γ')
    (hlt : γ < γ') : eta_100 γ < eta_100 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [sum_109, sum_109, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at ho
  rw [eta_100, eta_100, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd (neg_injective ho) hlt.ne

theorem directional_strict_mono {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.wei_121 x < S.wei_121 y) (d : S.Dir) : S.w d x < S.w d y := by
  apply lt_of_log_value_lt_1 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy)
  rw [S.size, S.size]
  exact log_value_strict_comparison_2 (S.wei_121.ne_zero_iff.mpr hx) (S.wei_121.ne_zero_iff.mpr hy)
    ((S.sum_compl_eq_zero_1 x).trans (S.sum_compl_eq_zero_1 y).symm) h

theorem last_pair_eq_of_first_lt {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : v (c 0) < max (v (c 2)) (v (c 3)))
    (h1 : v (c 1) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have key : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hb : v (c 2 ^ 8 - c 3 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    rw [key]
    calc v (c 0 ^ 8 - c 1 ^ 8) ≤ max (v (c 0 ^ 8)) (v (c 1 ^ 8)) := v.map_sub _ _
      _ < _ := by
        rw [v.map_pow, v.map_pow]
        exact max_lt (pow_lt_pow_left₀ h0 zero_le' (by norm_num))
          (pow_lt_pow_left₀ h1 zero_le' (by norm_num))
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h_loc_9582 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_right h_loc_9582, v.map_pow, max_eq_right h.le] at hb
    exact lt_irrefl _ hb
  · exact h
  · exfalso
    have h_loc_9582 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_left h_loc_9582, v.map_pow, max_eq_left h.le] at hb
    exact lt_irrefl _ hb

theorem directional_scale_bound_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : e721402 S.wei_121 c < 1) (d : S.Dir) :
    S.w d (c 3) = n746359 (S.w d) c ∧ S.w d (c 2) = S.w d (c 3) := by
  have hx : ∀ j, S.wei_121 (c j) ≠ 0 := fun j => S.wei_121.ne_zero_iff.mpr (hc j)
  have hnA : 0 < n746359 S.wei_121 c := lt_of_lt_of_le (zero_lt_iff.mpr (hx 3))
    (Finset.le_sup (f := fun i => S.wei_121 (c i)) (Finset.mem_univ 3))
  have hm : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < n746359 S.wei_121 c := by
    have h := hem
    rw [e721402] at h
    exact lt_of_not_ge fun h' => (not_le.mpr h) ((one_le_div₀ hnA).mpr h')
  have hsup : n746359 S.wei_121 c ≤
      max (max (S.wei_121 (c 0)) (S.wei_121 (c 1))) (max (S.wei_121 (c 2)) (S.wei_121 (c 3))) := by
    unfold n746359
    apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  have h23 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < max (S.wei_121 (c 2)) (S.wei_121 (c 3)) := by
    have h := lt_of_lt_of_le hm hsup
    rcases le_total (max (S.wei_121 (c 0)) (S.wei_121 (c 1))) (max (S.wei_121 (c 2)) (S.wei_121 (c 3))) with h' | h'
    · rwa [max_eq_right h'] at h
    · rw [max_eq_left h'] at h
      exact absurd h (lt_irrefl _)
  have e0 := last_pair_eq_of_first_lt S.wei_121 c heq (lt_of_le_of_lt (le_max_left _ _) h23)
    (lt_of_le_of_lt (le_max_right _ _) h23)
  rw [e0, max_self] at h23
  have analytic_at_of_local_condition : S.w d (c 0) < S.w d (c 3) :=
    directional_strict_mono S (hc 0) (hc 3) (lt_of_le_of_lt (le_max_left _ _) h23) d
  have l1 : S.w d (c 1) < S.w d (c 3) :=
    directional_strict_mono S (hc 1) (hc 3) (lt_of_le_of_lt (le_max_right _ _) h23) d
  have e := last_pair_eq_of_first_lt (S.w d) c heq (lt_of_lt_of_le analytic_at_of_local_condition (le_max_right _ _))
    (lt_of_lt_of_le l1 (le_max_right _ _))
  refine ⟨le_antisymm (Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ 3)) ?_, e⟩
  apply Finset.sup_le
  intro j _
  fin_cases j
  · exact analytic_at_of_local_condition.le
  · exact l1.le
  · exact e.le
  · exact le_rfl

theorem exists_lex_unit_of_ne_zero {γ : Γ} (h : γ ≠ 0) : ∃ u : Multiplicative (ℝ ×ₗ ℤ), γ = u := by
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨u, hu.symm⟩

theorem first_coordinate_unit (u : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold eta_100
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem secondary_value_coe (u : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem log_projection_mul {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    eta_100 (γ * γ') = eta_100 γ + eta_100 γ' := by
  obtain ⟨u, rfl⟩ := exists_lex_unit_of_ne_zero h
  obtain ⟨v, rfl⟩ := exists_lex_unit_of_ne_zero h'
  rw [← WithZero.coe_mul, first_coordinate_unit, first_coordinate_unit, first_coordinate_unit,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem log_inv_1 {γ : Γ} (h : γ ≠ 0) : eta_100 γ⁻¹ = -eta_100 γ := by
  obtain ⟨u, rfl⟩ := exists_lex_unit_of_ne_zero h
  rw [← WithZero.coe_inv, first_coordinate_unit, first_coordinate_unit, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem primary_value_div {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    eta_100 (γ / γ') = eta_100 γ - eta_100 γ' := by
  rw [div_eq_mul_inv, log_projection_mul h (inv_ne_zero h'), log_inv_1 h',
    sub_eq_add_neg]

theorem real_coordinate_pow_2 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : eta_100 (γ ^ n) = n * eta_100 γ := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [← WithZero.coe_one, first_coordinate_unit]
    rfl
  | succ n ih =>
    rw [pow_succ, log_projection_mul (pow_ne_zero n h) h, ih]
    push_cast
    ring

theorem primary_value_le {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    eta_100 γ ≤ eta_100 γ' := by
  obtain ⟨u, rfl⟩ := exists_lex_unit_of_ne_zero h
  obtain ⟨v, rfl⟩ := exists_lex_unit_of_ne_zero h'
  rw [first_coordinate_unit, first_coordinate_unit]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at hl
  rcases hl with hl | hl
  · exact hl.le
  · exact hl.1.le

theorem lt_of_real_coordinate_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  obtain ⟨u, rfl⟩ := exists_lex_unit_of_ne_zero h
  obtain ⟨v, rfl⟩ := exists_lex_unit_of_ne_zero h'
  rw [first_coordinate_unit, first_coordinate_unit] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem log_lt_of_order_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : sum_109 γ = sum_109 γ')
    (hl : γ < γ') : eta_100 γ < eta_100 γ' := by
  obtain ⟨u, rfl⟩ := exists_lex_unit_of_ne_zero h
  obtain ⟨v, rfl⟩ := exists_lex_unit_of_ne_zero h'
  rw [first_coordinate_unit, first_coordinate_unit]
  rw [secondary_value_coe, secondary_value_coe, neg_inj] at ho
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hl
  rcases hl with hl | hl
  · exact hl
  · exact absurd ho (ne_of_lt hl.2)

theorem primary_value_max {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    eta_100 (max γ γ') = max (eta_100 γ) (eta_100 γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [max_eq_right hl, max_eq_right (primary_value_le h h' hl)]
  · rw [max_eq_left hl, max_eq_left (primary_value_le h' h hl)]

theorem log_value_min {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    eta_100 (min γ γ') = min (eta_100 γ) (eta_100 γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [min_eq_left hl, min_eq_left (primary_value_le h h' hl)]
  · rw [min_eq_right hl, min_eq_right (primary_value_le h' h hl)]

theorem value_log_one : eta_100 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, first_coordinate_unit]
  rfl

theorem order_one_1 : sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, secondary_value_coe]
  rfl

theorem order_product_4 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    sum_109 (γ * γ') = sum_109 γ + sum_109 γ' := by
  obtain ⟨u, rfl⟩ := exists_lex_unit_of_ne_zero h
  obtain ⟨v, rfl⟩ := exists_lex_unit_of_ne_zero h'
  rw [← WithZero.coe_mul, secondary_value_coe, secondary_value_coe, secondary_value_coe,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem order_inv_4 {γ : Γ} (h : γ ≠ 0) : sum_109 γ⁻¹ = -sum_109 γ := by
  obtain ⟨u, rfl⟩ := exists_lex_unit_of_ne_zero h
  rw [← WithZero.coe_inv, secondary_value_coe, secondary_value_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem order_div_eq_zero_2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : sum_109 γ = 0)
    (ho' : sum_109 γ' = 0) : sum_109 (γ / γ') = 0 := by
  rw [div_eq_mul_inv, order_product_4 h (inv_ne_zero h'), order_inv_4 h', ho, ho']
  rfl

theorem order_pow_eq_zero {γ : Γ} (h : γ ≠ 0) (ho : sum_109 γ = 0) (n : ℕ) : sum_109 (γ ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, order_one_1]
  | succ n ih => rw [pow_succ, order_product_4 (pow_ne_zero n h) h, ih, ho]; rfl

theorem sum_compl_coordinates_max_eq_zero {γ γ' : Γ} (ho : sum_109 γ = 0) (ho' : sum_109 γ' = 0) :
    sum_109 (max γ γ') = 0 := by
  rcases max_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem order_min_eq_zero_1 {γ γ' : Γ} (ho : sum_109 γ = 0) (ho' : sum_109 γ' = 0) :
    sum_109 (min γ γ') = 0 := by
  rcases min_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem max_ne_zero_of_left {γ γ' : Γ} (h : γ ≠ 0) : max γ γ' ≠ 0 := by
  intro h'
  have := le_max_left γ γ'
  rw [h'] at this
  exact h (le_antisymm this zero_le)

theorem min_ne_zero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : min γ γ' ≠ 0 := by
  rcases min_choice γ γ' with e | e <;> rw [e] <;> assumption

theorem valuation_log_mul_1 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : eta_100 (w (x * y)) = eta_100 (w x) + eta_100 (w y) := by
  rw [map_mul, log_projection_mul ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem valuation_log_div {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : eta_100 (w (x / y)) = eta_100 (w x) - eta_100 (w y) := by
  rw [map_div₀, primary_value_div ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem valuation_invariant_pow {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0)
    (n : ℕ) : eta_100 (w (x ^ n)) = n * eta_100 (w x) := by
  rw [map_pow, real_coordinate_pow_2 ((Valuation.ne_zero_iff w).2 hx)]

theorem height_four_eq_pair_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]
  rw [max_assoc]
  try rfl

theorem tuple_height_swap {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (exi_116 c) = n746359 w c := by
  rw [height_four_eq_pair_max, height_four_eq_pair_max]
  exact max_comm _ _

theorem derivation_pow_eight {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  simp only [Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  try ring

theorem log_deriv_ratio_eq_lambda_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  unfold lam exi_101
  field_simp
  try ring

theorem log_deriv_statistic_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0) :
    D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8) =
      2 ^ 3 * (c 0 ^ 7 * exi_101 D c 1 0 / (c 1 * loc_100 c)) + 2 ^ 3 * (exi_101 D c 3 1 / (c 1 * c 3)) := by
  unfold loc_100
  rw [Derivation.leibniz_div, map_sub, derivation_pow_eight, derivation_pow_eight,
    derivation_pow_eight]
  simp only [smul_eq_mul]
  unfold exi_101
  field_simp
  try ring

theorem log_deriv_statistic_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h3 : c 3 ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hbe : loc_100 c ≠ 0) :
    D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8) = 2 ^ 3 * c 2 ^ 7 * exi_101 D c 3 2 / (c 3 * loc_100 c) := by
  have e : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by unfold loc_100; linear_combination heq
  rw [e] at hbe ⊢
  rw [Derivation.leibniz_div, map_sub, derivation_pow_eight, derivation_pow_eight]
  simp only [smul_eq_mul]
  unfold exi_101
  field_simp
  try ring

theorem symbol_sub_symbol {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ' g h - symbol D δ g h =
      (δ' g - δ g - φ * D g) / g * (D h / h) - (δ' h - δ h - φ * D h) / h * (D g / g) := by
  unfold symbol
  field_simp
  try ring

theorem valuation_relative_error_le {F : Type} [Field F] (w : Valuation F Γ) (P ex x Z : F) (hx : x ≠ 0)
    (he : w ex ≤ w 2 * w x) : w (P * (ex / x * Z)) ≤ w (P * 2 * Z) := by
  have hx' : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  have h1 : w ex / w x ≤ w 2 := by
    calc w ex / w x ≤ w 2 * w x / w x := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' he le_rfl
      _ = w 2 := by rw [mul_div_assoc, div_self hx', mul_one]
  rw [map_mul, map_mul, map_div₀, map_mul, map_mul]
  calc w P * (w ex / w x * w Z) ≤ w P * (w 2 * w Z) :=
        mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
    _ = w P * w 2 * w Z := by rw [mul_assoc]

theorem dyadic_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0) (h2 : (2 : F) ≠ 0) (exists_norm_reduction : w 2 < 1) (hc : ∀ j, c j ≠ 0)
    (hbe : loc_100 c ≠ 0) (hp : exi_101 D c 0 1 ≠ 0) (hp' : exi_101 D c 2 3 ≠ 0) (hX : X ≠ 0)
    (hR : measure_regular_on D w δ c) (hz : distinguished_value_1 D w δ c = X ^ 2) (hI : o097893 w c < scaled_from_cols_weight_le w c ^ 8) :
    ∃ E : Γ, E ≠ 0 ∧ (∀ i j, w (exi_101 D c i j) ≤ E) ∧
      max (eta_100 (w (exi_101 D c 0 1))) (eta_100 (w (exi_101 D c 2 3))) + eta_100 E - 4 * eta_100 (n746359 w c) ≤ eta_100 X ∧
      2 * eta_100 E + eta_100 (w (loc_100 c)) - 6 * eta_100 (n746359 w c) -
        6 * min (max (eta_100 (w (c 0))) (eta_100 (w (c 1)))) (max (eta_100 (w (c 2))) (eta_100 (w (c 3)))) <
        eta_100 X ∧
      eta_100 (w (loc_100 c)) <
        8 * min (max (eta_100 (w (c 0))) (eta_100 (w (c 1)))) (max (eta_100 (w (c 2))) (eta_100 (w (c 3)))) := by
  have wed_100 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2) :=
    ⟨_, rfl⟩
  have h_le_4664 : ∀ i j, w (exi_101 D c i j) ≤ E := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_loc_1940 : E ≠ 0 := by
    intro h
    have := h_le_4664 0 1
    rw [h] at this
    exact wed_100 hp (le_antisymm this zero_le)
  have first_period_eq : max (w (c 0)) (w (c 1)) ≠ 0 := max_ne_zero_of_left (wed_100 (hc 0))
  have lie_103 : max (w (c 2)) (w (c 3)) ≠ 0 := max_ne_zero_of_left (wed_100 (hc 2))
  have h_loc_14709 : eta_100 (max (w (c 0)) (w (c 1))) = max (eta_100 (w (c 0))) (eta_100 (w (c 1))) :=
    primary_value_max (wed_100 (hc 0)) (wed_100 (hc 1))
  have h_loc_13660 : eta_100 (max (w (c 2)) (w (c 3))) = max (eta_100 (w (c 2))) (eta_100 (w (c 3))) :=
    primary_value_max (wed_100 (hc 2)) (wed_100 (hc 3))
  have h_loc_189 : sum_109 (max (w (c 0)) (w (c 1))) = 0 := sum_compl_coordinates_max_eq_zero (finite_criterion_of_specialization _) (finite_criterion_of_specialization _)
  have h_loc_4955 : sum_109 (max (w (c 2)) (w (c 3))) = 0 := sum_compl_coordinates_max_eq_zero (finite_criterion_of_specialization _) (finite_criterion_of_specialization _)
  have hT : n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
    height_four_eq_pair_max w c
  have adj_101 : n746359 w c ≠ 0 := by rw [hT]; exact max_ne_zero_of_left first_period_eq
  have h_loc_3358 : sum_109 (n746359 w c) = 0 := by rw [hT]; exact sum_compl_coordinates_max_eq_zero h_loc_189 h_loc_4955
  have h_loc_5498 : eta_100 (n746359 w c) = max (max (eta_100 (w (c 0))) (eta_100 (w (c 1))))
      (max (eta_100 (w (c 2))) (eta_100 (w (c 3)))) := by
    rw [hT, primary_value_max first_period_eq lie_103, h_loc_14709, h_loc_13660]
  have h_lt_475 : f670928 D w c ≠ 0 := by
    unfold f670928; rw [← hE]; exact div_ne_zero h_loc_1940 (pow_ne_zero _ adj_101)
  have hep : eta_100 (f670928 D w c) = eta_100 E - 2 * eta_100 (n746359 w c) := by
    unfold f670928
    rw [← hE, primary_value_div h_loc_1940 (pow_ne_zero _ adj_101), real_coordinate_pow_2 adj_101]
    push_cast; ring
  have h_loc_4778 : o153732 D w c ≠ 0 := by
    unfold o153732; exact div_ne_zero (max_ne_zero_of_left (wed_100 hp)) (pow_ne_zero _ adj_101)
  have hnn : eta_100 (o153732 D w c) =
      max (eta_100 (w (exi_101 D c 0 1))) (eta_100 (w (exi_101 D c 2 3))) - 2 * eta_100 (n746359 w c) := by
    unfold o153732
    rw [primary_value_div (max_ne_zero_of_left (wed_100 hp)) (pow_ne_zero _ adj_101),
      primary_value_max (wed_100 hp) (wed_100 hp'), real_coordinate_pow_2 adj_101]
    push_cast; ring
  have h_ne_zero_1225 : o097893 w c ≠ 0 := by unfold o097893; exact div_ne_zero (wed_100 hbe) (pow_ne_zero _ adj_101)
  have hnb : eta_100 (o097893 w c) = eta_100 (w (loc_100 c)) - 8 * eta_100 (n746359 w c) := by
    unfold o097893
    rw [primary_value_div (wed_100 hbe) (pow_ne_zero _ adj_101), real_coordinate_pow_2 adj_101]
    push_cast; ring
  have h_loc_13861 : sum_109 (o097893 w c) = 0 := by
    unfold o097893
    exact order_div_eq_zero_2 (wed_100 hbe) (pow_ne_zero _ adj_101) (finite_criterion_of_specialization _)
      (order_pow_eq_zero adj_101 h_loc_3358 _)
  have hne_108 : scaled_from_cols_weight_le w c ≠ 0 := by
    unfold scaled_from_cols_weight_le; exact div_ne_zero (min_ne_zero first_period_eq lie_103) adj_101
  have h_loc_737 : sum_109 (scaled_from_cols_weight_le w c) = 0 := by
    unfold scaled_from_cols_weight_le
    exact order_div_eq_zero_2 (min_ne_zero first_period_eq lie_103) adj_101
      (order_min_eq_zero_1 h_loc_189 h_loc_4955) h_loc_3358
  have aev_102 : eta_100 (scaled_from_cols_weight_le w c) = min (max (eta_100 (w (c 0))) (eta_100 (w (c 1))))
      (max (eta_100 (w (c 2))) (eta_100 (w (c 3)))) - eta_100 (n746359 w c) := by
    unfold scaled_from_cols_weight_le
    rw [primary_value_div (min_ne_zero first_period_eq lie_103) adj_101,
      log_value_min first_period_eq lie_103, h_loc_14709, h_loc_13660]
  have h_ne_zero_364 : e721402 w c ≠ 0 := by unfold e721402; exact div_ne_zero first_period_eq adj_101
  have h_loc_25151 : sum_109 (e721402 w c) = 0 := by unfold e721402; exact order_div_eq_zero_2 first_period_eq adj_101 h_loc_189 h_loc_3358
  have h_loc_21282 : eta_100 (e721402 w c) = max (eta_100 (w (c 0))) (eta_100 (w (c 1))) - eta_100 (n746359 w c) := by
    unfold e721402; rw [primary_value_div first_period_eq adj_101, h_loc_14709]
  have hem : eta_100 (e721402 w c) = eta_100 (scaled_from_cols_weight_le w c) := by
    unfold measure_regular_on at hR
    split_ifs at hR with h
    · have h1 := log_lt_of_order_eq h_ne_zero_364 one_ne_zero (by rw [h_loc_25151, order_one_1]) h
      rw [value_log_one, h_loc_21282, h_loc_5498] at h1
      rw [h_loc_21282, aev_102, h_loc_5498]
      rcases le_total (max (eta_100 (w (c 0))) (eta_100 (w (c 1))))
        (max (eta_100 (w (c 2))) (eta_100 (w (c 3)))) with hh | hh
      · rw [min_eq_left hh]
      · rw [max_eq_left hh] at h1; linarith
    · have h1 : 1 ≤ e721402 w c := not_lt.1 h
      have h_loc_21736 := primary_value_le one_ne_zero h_ne_zero_364 h1
      rw [value_log_one, h_loc_21282, h_loc_5498] at h_loc_21736
      have h_loc_7203 : e721402 w (exi_116 c) = max (w (c 2)) (w (c 3)) / n746359 w c := by
        unfold e721402; rw [tuple_height_swap]; rfl
      have h3 := congrArg eta_100 (hR.1)
      rw [h_loc_7203, value_log_one, primary_value_div lie_103 adj_101, h_loc_13660, h_loc_5498] at h3
      rw [h_loc_21282, aev_102, h_loc_5498]
      have hAB : max (eta_100 (w (c 0))) (eta_100 (w (c 1))) ≤ max (eta_100 (w (c 2))) (eta_100 (w (c 3))) := by
        have := le_max_left (max (eta_100 (w (c 0))) (eta_100 (w (c 1))))
          (max (eta_100 (w (c 2))) (eta_100 (w (c 3))))
        linarith
      rw [min_eq_left hAB]
  have h_loc_24386 : X ^ 2 ≠ 0 := pow_ne_zero _ hX
  have h_le_3549 : (o153732 D w c * f670928 D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz]; unfold distinguished_value_1; exact le_max_of_le_left (le_max_left _ _)
  have h_loc_10168 : p531163 D w c ≤ X ^ 2 := by
    rw [← hz]; unfold distinguished_value_1; exact le_max_of_le_left (le_max_right _ _)
  have ist_101 := primary_value_le (pow_ne_zero 2 (mul_ne_zero h_loc_4778 h_lt_475)) h_loc_24386 h_le_3549
  rw [real_coordinate_pow_2 (mul_ne_zero h_loc_4778 h_lt_475), real_coordinate_pow_2 hX,
    log_projection_mul h_loc_4778 h_lt_475, hnn, hep] at ist_101
  have h_ne_zero_401 : w 4 ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]; exact wed_100 (pow_ne_zero _ h2)
  have h_lt_1215 : eta_100 (w 2) < 0 := by
    have := log_lt_of_order_eq (wed_100 h2) one_ne_zero (by rw [finite_criterion_of_specialization, order_one_1]) exists_norm_reduction
    rwa [value_log_one] at this
  have h_loc_11733 : eta_100 (w 4) = 2 * eta_100 (w 2) := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, valuation_invariant_pow w h2]; push_cast; ring
  have tan_101 : w 4 * e721402 w c ^ 8 ≠ 0 := mul_ne_zero h_ne_zero_401 (pow_ne_zero _ h_ne_zero_364)
  have hI' := log_lt_of_order_eq h_ne_zero_1225 (pow_ne_zero 8 hne_108)
    (by rw [h_loc_13861, order_pow_eq_zero hne_108 h_loc_737]) hI
  rw [real_coordinate_pow_2 hne_108] at hI'
  push_cast at hI'
  have h_le_8669 : eta_100 (max (o097893 w c) (w 4 * e721402 w c ^ 8)) < 8 * eta_100 (scaled_from_cols_weight_le w c) := by
    rw [primary_value_max h_ne_zero_1225 tan_101, log_projection_mul h_ne_zero_401 (pow_ne_zero _ h_ne_zero_364),
      real_coordinate_pow_2 h_ne_zero_364, hem, h_loc_11733]
    push_cast
    exact max_lt hI' (by linarith)
  have hp0 : p531163 D w c ≠ 0 := by
    unfold p531163
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h_lt_475) (pow_ne_zero _ h_ne_zero_1225))
      (mul_ne_zero (pow_ne_zero _ h_ne_zero_364) (max_ne_zero_of_left h_ne_zero_1225))
  have ite_101 := primary_value_le hp0 h_loc_24386 h_loc_10168
  unfold p531163 at ite_101
  rw [primary_value_div (mul_ne_zero (pow_ne_zero _ h_lt_475) (pow_ne_zero _ h_ne_zero_1225))
      (mul_ne_zero (pow_ne_zero _ h_ne_zero_364) (max_ne_zero_of_left h_ne_zero_1225)),
    log_projection_mul (pow_ne_zero _ h_lt_475) (pow_ne_zero _ h_ne_zero_1225),
    log_projection_mul (pow_ne_zero _ h_ne_zero_364) (max_ne_zero_of_left h_ne_zero_1225),
    real_coordinate_pow_2 h_lt_475, real_coordinate_pow_2 h_ne_zero_1225, real_coordinate_pow_2 h_ne_zero_364,
    real_coordinate_pow_2 hX, hem, hep, hnb] at ite_101
  rw [aev_102] at h_le_8669 hI'
  rw [aev_102] at ite_101
  rw [hnb] at hI'
  push_cast at ist_101 ite_101
  refine ⟨E, h_loc_1940, h_le_4664, by linarith, by linarith, by linarith⟩

theorem eighth_root_transform_bound (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = pro_100 (algebraMap K F z) i a) (h_loc_12449 : Full_1 D S.wei_121 S.δ0 b X)
    (hI : o097893 S.wei_121 b < scaled_from_cols_weight_le S.wei_121 b ^ 8) (d : S.Dir) :
    S.w d (valuation_center_1 D (S.δ d) b - valuation_center_1 D S.δ0 b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have exists_norm_reduction : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_loc_22023 : Com_101 D b := by
    rw [hb]; exact (hC K F D S.wei_121 S.δ0 a (algebraMap K F z) exists_norm_reduction S.mul_vec_projection hz' ha (i, false)).1
  obtain ⟨heq, eva_108, hoff, h_loc_3923⟩ := h_loc_22023
  have hbe : loc_100 b ≠ 0 := sub_ne_zero.mpr hoff.1
  have h2 : (2 : F) ≠ 0 := by
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have hX : X ≠ 0 := htop.1.1
  have h_loc_23015 : sum_109 X = 0 := htop.1.2.1
  have wed_100 : ∀ {x : F}, x ≠ 0 → S.wei_121 x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).2 hx
  have finite_criterion_of_specialization := S.sum_compl_eq_zero_1
  have h_lt_1215 : eta_100 (S.wei_121 2) < 0 := by
    have := log_lt_of_order_eq (wed_100 h2) one_ne_zero (by rw [finite_criterion_of_specialization, order_one_1]) exists_norm_reduction
    rwa [value_log_one] at this
  have h_loc_22746 : ∃ E : Γ, E ≠ 0 ∧ S.wei_121 (exi_101 D b 3 1) ≤ E ∧
      max (eta_100 (S.wei_121 (exi_101 D b 0 1))) (eta_100 (S.wei_121 (exi_101 D b 2 3))) + eta_100 E - 4 * eta_100 (n746359 S.wei_121 b) ≤
        eta_100 X ∧
      2 * eta_100 E + eta_100 (S.wei_121 (loc_100 b)) - 6 * eta_100 (n746359 S.wei_121 b) -
        6 * min (max (eta_100 (S.wei_121 (b 0))) (eta_100 (S.wei_121 (b 1))))
          (max (eta_100 (S.wei_121 (b 2))) (eta_100 (S.wei_121 (b 3)))) < eta_100 X ∧
      eta_100 (S.wei_121 (loc_100 b)) < 8 * min (max (eta_100 (S.wei_121 (b 0))) (eta_100 (S.wei_121 (b 1))))
               (max (eta_100 (S.wei_121 (b 2))) (eta_100 (S.wei_121 (b 3)))) := by
    obtain ⟨s, hRs, h_le_7113, -⟩ := h_loc_12449.1
    cases s
    · obtain ⟨E, h_loc_1940, h_le_4664, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := dyadic_coordinate_estimate D S.wei_121 S.δ0 b X finite_criterion_of_specialization h2 exists_norm_reduction eva_108 hbe
        (h_loc_3923 0 1 (by decide)) (h_loc_3923 2 3 (by decide)) hX hRs h_le_7113 hI
      exact ⟨E, h_loc_1940, h_le_4664 3 1, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩
    · have h_loc_11816 : loc_100 (exi_116 b) = loc_100 b := by
        show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
        linear_combination (-1 : F) * heq
      have h_loc_1486 : o097893 S.wei_121 (exi_116 b) = o097893 S.wei_121 b := by
        unfold o097893; rw [h_loc_11816, tuple_height_swap]
      have h_loc_17612 : scaled_from_cols_weight_le S.wei_121 (exi_116 b) = scaled_from_cols_weight_le S.wei_121 b := by
        unfold scaled_from_cols_weight_le; rw [tuple_height_swap, min_comm]; rfl
      obtain ⟨E, h_loc_1940, h_le_4664, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := dyadic_coordinate_estimate D S.wei_121 S.δ0 (exi_116 b) X finite_criterion_of_specialization h2
        exists_norm_reduction (fun j => by fin_cases j <;> exact eva_108 _) (h_loc_11816 ▸ hbe)
        (h_loc_3923 2 3 (by decide)) (h_loc_3923 0 1 (by decide)) hX hRs h_le_7113
        (by rw [h_loc_1486, h_loc_17612]; exact hI)
      have e1 : max (eta_100 (S.wei_121 (exi_101 D (exi_116 b) 0 1))) (eta_100 (S.wei_121 (exi_101 D (exi_116 b) 2 3))) =
          max (eta_100 (S.wei_121 (exi_101 D b 0 1))) (eta_100 (S.wei_121 (exi_101 D b 2 3))) := max_comm _ _
      have e2 : min (max (eta_100 (S.wei_121 (exi_116 b 0))) (eta_100 (S.wei_121 (exi_116 b 1))))
          (max (eta_100 (S.wei_121 (exi_116 b 2))) (eta_100 (S.wei_121 (exi_116 b 3)))) =
          min (max (eta_100 (S.wei_121 (b 0))) (eta_100 (S.wei_121 (b 1))))
            (max (eta_100 (S.wei_121 (b 2))) (eta_100 (S.wei_121 (b 3)))) := min_comm _ _
      rw [e1, tuple_height_swap] at c1
      rw [e2, tuple_height_swap, h_loc_11816] at c2
      rw [e2, h_loc_11816] at curve_point_vanishing_of_fiber_hypotheses
      exact ⟨E, h_loc_1940, h_le_4664 1 3, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩
  obtain ⟨E, h_loc_1940, h_arg_5591, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := h_loc_22746
  have h_loc_12253 : eta_100 (S.wei_121 (b 0)) = eta_100 (S.wei_121 (b 1)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.wei_121 (b 0 ^ 8) < S.wei_121 (b 1 ^ 8) :=
        lt_of_real_coordinate_lt (wed_100 (pow_ne_zero _ (eva_108 0))) (wed_100 (pow_ne_zero _ (eva_108 1)))
          (by rw [valuation_invariant_pow _ (eva_108 0), valuation_invariant_pow _ (eva_108 1)]; push_cast
              linarith)
      have e := congrArg eta_100 (Valuation.map_sub_eq_of_lt_right S.wei_121 hw)
      rw [valuation_invariant_pow _ (eva_108 1)] at e
      push_cast at e
      have hm := min_le_left (max (eta_100 (S.wei_121 (b 0))) (eta_100 (S.wei_121 (b 1))))
        (max (eta_100 (S.wei_121 (b 2))) (eta_100 (S.wei_121 (b 3))))
      have h_le_8669 := max_eq_right hlt.le
      have : eta_100 (S.wei_121 (loc_100 b)) = 8 * eta_100 (S.wei_121 (b 1)) := e
      linarith
    · have hw : S.wei_121 (b 1 ^ 8) < S.wei_121 (b 0 ^ 8) :=
        lt_of_real_coordinate_lt (wed_100 (pow_ne_zero _ (eva_108 1))) (wed_100 (pow_ne_zero _ (eva_108 0)))
          (by rw [valuation_invariant_pow _ (eva_108 0), valuation_invariant_pow _ (eva_108 1)]; push_cast
              linarith)
      have e := congrArg eta_100 (Valuation.map_sub_eq_of_lt_left S.wei_121 hw)
      rw [valuation_invariant_pow _ (eva_108 0)] at e
      push_cast at e
      have hm := min_le_left (max (eta_100 (S.wei_121 (b 0))) (eta_100 (S.wei_121 (b 1))))
        (max (eta_100 (S.wei_121 (b 2))) (eta_100 (S.wei_121 (b 3))))
      have h_le_8669 := max_eq_left hlt.le
      have : eta_100 (S.wei_121 (loc_100 b)) = 8 * eta_100 (S.wei_121 (b 0)) := e
      linarith
  have h_loc_19545 : loc_100 b = b 2 ^ 8 - b 3 ^ 8 := by unfold loc_100; linear_combination heq
  have h_loc_14974 : eta_100 (S.wei_121 (b 2)) = eta_100 (S.wei_121 (b 3)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.wei_121 (b 2 ^ 8) < S.wei_121 (b 3 ^ 8) :=
        lt_of_real_coordinate_lt (wed_100 (pow_ne_zero _ (eva_108 2))) (wed_100 (pow_ne_zero _ (eva_108 3)))
          (by rw [valuation_invariant_pow _ (eva_108 2), valuation_invariant_pow _ (eva_108 3)]; push_cast
              linarith)
      have e := congrArg eta_100 (Valuation.map_sub_eq_of_lt_right S.wei_121 hw)
      rw [valuation_invariant_pow _ (eva_108 3), ← h_loc_19545] at e
      push_cast at e
      have hm := min_le_right (max (eta_100 (S.wei_121 (b 0))) (eta_100 (S.wei_121 (b 1))))
        (max (eta_100 (S.wei_121 (b 2))) (eta_100 (S.wei_121 (b 3))))
      have h_le_8669 := max_eq_right hlt.le
      linarith
    · have hw : S.wei_121 (b 3 ^ 8) < S.wei_121 (b 2 ^ 8) :=
        lt_of_real_coordinate_lt (wed_100 (pow_ne_zero _ (eva_108 3))) (wed_100 (pow_ne_zero _ (eva_108 2)))
          (by rw [valuation_invariant_pow _ (eva_108 2), valuation_invariant_pow _ (eva_108 3)]; push_cast
              linarith)
      have e := congrArg eta_100 (Valuation.map_sub_eq_of_lt_left S.wei_121 hw)
      rw [valuation_invariant_pow _ (eva_108 2), ← h_loc_19545] at e
      push_cast at e
      have hm := min_le_right (max (eta_100 (S.wei_121 (b 0))) (eta_100 (S.wei_121 (b 1))))
        (max (eta_100 (S.wei_121 (b 2))) (eta_100 (S.wei_121 (b 3))))
      have h_le_8669 := max_eq_left hlt.le
      linarith
  have hτ : eta_100 (n746359 S.wei_121 b) = max (eta_100 (S.wei_121 (b 1))) (eta_100 (S.wei_121 (b 3))) := by
    rw [height_four_eq_pair_max, primary_value_max (max_ne_zero_of_left (wed_100 (eva_108 0)))
      (max_ne_zero_of_left (wed_100 (eva_108 2))), primary_value_max (wed_100 (eva_108 0)) (wed_100 (eva_108 1)),
      primary_value_max (wed_100 (eva_108 2)) (wed_100 (eva_108 3)), h_loc_12253, h_loc_14974, max_self, max_self]
  rw [h_loc_12253, h_loc_14974, max_self, max_self] at c2
  rw [hτ] at c1 c2
  have hmm := min_add_max (eta_100 (S.wei_121 (b 1))) (eta_100 (S.wei_121 (b 3)))
  have hε : eta_100 (S.wei_121 (exi_101 D b 3 1)) ≤ eta_100 E :=
    primary_value_le (wed_100 (h_loc_3923 3 1 (by decide))) h_loc_1940 h_arg_5591
  have h_loc_6044 : eta_100 (S.wei_121 (exi_101 D b 2 3)) = eta_100 (S.wei_121 (exi_101 D b 3 2)) := by
    rw [show exi_101 D b 2 3 = -exi_101 D b 3 2 by unfold exi_101; ring, Valuation.map_neg]
  have h_loc_11664 : eta_100 (S.wei_121 (exi_101 D b 1 0)) = eta_100 (S.wei_121 (exi_101 D b 0 1)) := by
    rw [show exi_101 D b 1 0 = -exi_101 D b 0 1 by unfold exi_101; ring, Valuation.map_neg]
  have h_le_6593 : lam D b ≠ 0 := by
    unfold lam; exact div_ne_zero (h_loc_3923 3 1 (by decide)) (mul_ne_zero (eva_108 1) (eva_108 3))
  have homogeneous_pred : eta_100 (S.wei_121 (lam D b)) =
      eta_100 (S.wei_121 (exi_101 D b 3 1)) - eta_100 (S.wei_121 (b 1)) - eta_100 (S.wei_121 (b 3)) := by
    unfold lam
    rw [valuation_log_div _ (h_loc_3923 3 1 (by decide)) (mul_ne_zero (eva_108 1) (eva_108 3)),
      valuation_log_mul_1 _ (eva_108 1) (eva_108 3)]
    ring
  have hm1 := le_max_left (eta_100 (S.wei_121 (exi_101 D b 0 1))) (eta_100 (S.wei_121 (exi_101 D b 2 3)))
  have par_101 := le_max_right (eta_100 (S.wei_121 (exi_101 D b 0 1))) (eta_100 (S.wei_121 (exi_101 D b 2 3)))
  have analytic_polynomial_condition_of_special_linear := eva_108 0
  have hb1 := eva_108 1
  have hb2 := eva_108 2
  have h_mem_2364 := eva_108 3
  have h_loc_10206 := h_loc_3923 3 1 (by decide)
  have h_loc_7850 := h_loc_3923 3 2 (by decide)
  have h_loc_2356 := h_loc_3923 1 0 (by decide)
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ x, S.wei_121 (S.δ d x - S.δ0 x - φ * D x) ≤ S.wei_121 2 * S.wei_121 x := fun x => by
    have := hφ x; rwa [Nat.cast_ofNat] at this
  have hg : loc_100 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h_mem_2364)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_mem_2364
  have hdiff : valuation_center_1 D (S.δ d) b - valuation_center_1 D S.δ0 b =
      loc_100 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (loc_100 b / b 3 ^ 8) - S.δ0 (loc_100 b / b 3 ^ 8) - φ * D (loc_100 b / b 3 ^ 8)) /
          (loc_100 b / b 3 ^ 8) * (D (b 1 / b 3) / (b 1 / b 3))) -
      loc_100 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
          (D (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8))) := by
    have e : valuation_center_1 D (S.δ d) b - valuation_center_1 D S.δ0 b = loc_100 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        (symbol D (S.δ d) (loc_100 b / b 3 ^ 8) (b 1 / b 3) -
          symbol D S.δ0 (loc_100 b / b 3 ^ 8) (b 1 / b 3)) := by
      unfold valuation_center_1; ring
    rw [e, symbol_sub_symbol D S.δ0 (S.δ d) φ _ _ hg hh, mul_sub]
  have h_loc_3471 : S.wei_121 (valuation_center_1 D (S.δ d) b - valuation_center_1 D S.δ0 b) < X := by
    rw [hdiff]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (valuation_relative_error_le _ _ _ _ _ hg (he _)) ?_
      rw [log_deriv_ratio_eq_lambda_1 D b hb1 h_mem_2364]
      apply lt_of_real_coordinate_lt (wed_100 (by simp [hbe, h_le_6593, h2, hb1, h_mem_2364])) hX
      simp (disch := simp [hbe, h_le_6593, h2, hb1, h_mem_2364]) only [valuation_log_mul_1,
        valuation_log_div, valuation_invariant_pow]
      push_cast
      linarith
    · rcases le_total (eta_100 (S.wei_121 (b 3))) (eta_100 (S.wei_121 (b 1))) with hle | hle
      · have h_loc_3132 := max_eq_left hle
        rw [max_eq_left hle] at c1 c2
        rw [log_deriv_statistic_formula D b h_mem_2364 heq hbe]
        refine lt_of_le_of_lt (valuation_relative_error_le _ _ _ _ _ hh (he _)) ?_
        apply lt_of_real_coordinate_lt (wed_100 (by simp [hbe, h_le_6593, h2, hb1, h_mem_2364, hb2, h_loc_7850])) hX
        simp (disch := simp [hbe, h_le_6593, h2, hb1, h_mem_2364, hb2, h_loc_7850]) only [valuation_log_mul_1,
          valuation_log_div, valuation_invariant_pow]
        push_cast
        linarith
      · have h_loc_3132 := max_eq_right hle
        rw [max_eq_right hle] at c1 c2
        rw [log_deriv_statistic_expand D b hb1 h_mem_2364 hbe, mul_add, mul_add]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (valuation_relative_error_le _ _ _ _ _ hh (he _)) ?_
          apply lt_of_real_coordinate_lt (wed_100 (by simp [hbe, h_le_6593, h2, hb1, h_mem_2364, analytic_polynomial_condition_of_special_linear, h_loc_2356])) hX
          simp (disch := simp [hbe, h_le_6593, h2, hb1, h_mem_2364, analytic_polynomial_condition_of_special_linear, h_loc_2356]) only
            [valuation_log_mul_1, valuation_log_div, valuation_invariant_pow]
          push_cast
          linarith
        · refine lt_of_le_of_lt (valuation_relative_error_le _ _ _ _ _ hh (he _)) ?_
          apply lt_of_real_coordinate_lt (wed_100 (by simp [hbe, h_le_6593, h2, hb1, h_mem_2364, h_loc_10206])) hX
          simp (disch := simp [hbe, h_le_6593, h2, hb1, h_mem_2364, h_loc_10206]) only
            [valuation_log_mul_1, valuation_log_div, valuation_invariant_pow]
          push_cast
          linarith
  by_cases has_matrix_derivative_at_ratio : valuation_center_1 D (S.δ d) b - valuation_center_1 D S.δ0 b = 0
  · rw [has_matrix_derivative_at_ratio, map_zero]; exact zero_lt_iff.2 hX
  · apply lt_of_real_coordinate_lt ((Valuation.ne_zero_iff _).2 has_matrix_derivative_at_ratio) hX
    rw [S.size]
    exact log_lt_of_order_eq (wed_100 has_matrix_derivative_at_ratio) hX (by rw [finite_criterion_of_specialization, h_loc_23015]) h_loc_3471

theorem first_coordinate_coe (a : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  unfold eta_100
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem order_eq_neg_snd (a : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem first_coordinate_mul_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x * y) = eta_100 x + eta_100 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, first_coordinate_coe, first_coordinate_coe, first_coordinate_coe, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem log_value_inv_1 {x : Γ} (hx : x ≠ 0) : eta_100 x⁻¹ = -eta_100 x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, first_coordinate_coe, first_coordinate_coe, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem log_value_div_eq_sub {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x / y) = eta_100 x - eta_100 y := by
  rw [div_eq_mul_inv, first_coordinate_mul_2 hx (inv_ne_zero hy), log_value_inv_1 hy]; ring

theorem log_weight_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x := by
  induction n with
  | zero =>
    have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [pow_zero, this, first_coordinate_coe]; simp
  | succ n ih =>
    rw [pow_succ, first_coordinate_mul_2 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem value_log_mono {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [first_coordinate_coe, first_coordinate_coe]
  have h' := Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h)
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨h2, _⟩
  · exact h2.le
  · exact h2.le

theorem value_lt_of_weight_lt {x y : Γ} (hy : y ≠ 0) (h : eta_100 x < eta_100 y) : x < y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_lt_iff.2 hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [first_coordinate_coe, first_coordinate_coe] at h
  exact WithZero.coe_lt_coe.2 (Multiplicative.toAdd_lt.1 (Prod.Lex.lt_iff.2 (Or.inl h)))

theorem strict_weight_comparison_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : sum_109 x = sum_109 y) (h : x < y) :
    eta_100 x < eta_100 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [first_coordinate_coe, first_coordinate_coe]
  rw [order_eq_neg_snd, order_eq_neg_snd] at ho
  have h' := Multiplicative.toAdd_lt.2 (WithZero.coe_lt_coe.1 h)
  rcases Prod.Lex.lt_iff.1 h' with h2 | ⟨_, h2⟩
  · exact h2
  · omega

theorem log_delta_mul_error {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : WeightedFiberEstimate 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h = (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hw : 0 < w (g * h) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ hw, map_mul]
  exact ap.mul g h

theorem delta_one_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := ap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -(δ 1) := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  exact h

theorem log_power_error_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : WeightedFiberEstimate 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using delta_one_bound ap
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (log_delta_mul_error ap (pow_ne_zero _ hh) hh) ih

theorem symbol_inverse_pair_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g1 h1 h2 : F} (hg : g1 ≠ 0) (h_loc_17953 : h1 ≠ 0) (h2n : h2 ≠ 0) (hm : h2 * h1 = 1) :
    symbol D δ (g1 * h2 ^ 8) h2 + symbol D δ g1 h1 =
      D h1 / h1 * (δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)) -
        D g1 / g1 * (δ h1 / h1 + δ h2 / h2) := by
  have e1 : D h2 = -h2 ^ 2 * D h1 := by
    rw [Derivation.leibniz_of_mul_eq_one D hm, smul_eq_mul]
  have e2 : D (g1 * h2 ^ 8) = g1 * (8 * h2 ^ 7 * D h2) + h2 ^ 8 * D g1 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have h_loc_7839 : h1 = 1 / h2 := by field_simp; linear_combination hm
  unfold symbol
  rw [e2, e1]
  subst h_loc_7839
  field_simp
  ring

theorem statistic_of_eighth_power_relation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : WeightedFiberEstimate 2 w δ) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : loc_100 b ≠ 0) (htwo : (2 : F) ≠ 0) :
    w (valuation_center_1 D δ (exi_116 b) - valuation_center_1 D δ b) ≤
      max (w (loc_100 b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4)))
        (w (loc_100 b * lam D b * (D (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4))) := by
  have evr_100 := hb 1
  have def_100 := hb 3
  have h_loc_12263 : loc_100 (exi_116 b) = loc_100 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * heq
  have h_le_1116 : lam D (exi_116 b) = -lam D b := by
    show (b 1 * D (b 3) - b 3 * D (b 1)) / (b 3 * b 1) =
      -((b 3 * D (b 1) - b 1 * D (b 3)) / (b 1 * b 3))
    field_simp; ring
  have hg1 : loc_100 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ def_100)
  have h_loc_17953 : b 1 / b 3 ≠ 0 := div_ne_zero evr_100 def_100
  have h2n : b 3 / b 1 ≠ 0 := div_ne_zero def_100 evr_100
  have hm : b 3 / b 1 * (b 1 / b 3) = 1 := by field_simp
  have hg2 : loc_100 b / b 1 ^ 8 = loc_100 b / b 3 ^ 8 * (b 3 / b 1) ^ 8 := by field_simp
  have eA : valuation_center_1 D δ (exi_116 b) = loc_100 b * (-lam D b) *
      symbol D δ (loc_100 b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    show loc_100 (exi_116 b) * lam D (exi_116 b) * symbol D δ (loc_100 (exi_116 b) / b 1 ^ 8) (b 3 / b 1) /
      (2 * b 3 ^ 4 * b 1 ^ 4) = _
    rw [h_loc_12263, h_le_1116, hg2]
  have eB : valuation_center_1 D δ b = loc_100 b * lam D b * symbol D δ (loc_100 b / b 3 ^ 8) (b 1 / b 3) /
      (2 * b 1 ^ 4 * b 3 ^ 4) := rfl
  have key : valuation_center_1 D δ (exi_116 b) - valuation_center_1 D δ b = -(loc_100 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) *
      (symbol D δ (loc_100 b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) +
        symbol D δ (loc_100 b / b 3 ^ 8) (b 1 / b 3)) := by
    rw [eA, eB]; ring
  rw [key, symbol_inverse_pair_sum D δ hg1 h_loc_17953 h2n hm]
  set g1 := loc_100 b / b 3 ^ 8
  set h1 := b 1 / b 3
  set h2 := b 3 / b 1
  set e1 := δ h1 / h1 + δ h2 / h2
  set e2 := δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)
  set T1 := loc_100 b * lam D b * (D h1 / h1) / (b 1 ^ 4 * b 3 ^ 4)
  set adjoint_translation_formula := loc_100 b * lam D b * (D g1 / g1) / (b 1 ^ 4 * b 3 ^ 4)
  have he1 : w e1 ≤ w 2 := by
    have e : e1 = -(δ (h2 * h1) / (h2 * h1) - δ h2 / h2 - δ h1 / h1) + δ 1 := by
      rw [hm]; simp only [div_one, e1]; ring
    rw [e]
    exact Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact log_delta_mul_error ap h2n h_loc_17953)
      (delta_one_bound ap)
  have intertwine_transformed_operator : w e2 ≤ w 2 := by
    have e : e2 = -(δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) - δ g1 / g1 - δ (h2 ^ 8) / h2 ^ 8) +
        -(δ (h2 ^ 8) / h2 ^ 8 - ((8 : ℕ) : F) * (δ h2 / h2)) := by
      simp only [e2]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _
      (by rw [Valuation.map_neg]; exact log_delta_mul_error ap hg1 (pow_ne_zero _ h2n))
      (by rw [Valuation.map_neg]; exact log_power_error_le ap h2n 8)
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff _).2 htwo
  have e : -(loc_100 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * (D h1 / h1 * e2 - D g1 / g1 * e1) =
      -(T1 * (e2 / 2) - adjoint_translation_formula * (e1 / 2)) := by
    simp only [T1, adjoint_translation_formula]; field_simp
  have hq : ∀ e : F, w e ≤ w 2 → w (e / 2) ≤ 1 := by
    intro e he
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction), one_mul]; exact he
  rw [e, Valuation.map_neg]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ intertwine_transformed_operator)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ he1)

theorem statistic_swap_blocks {F : Type} [Field F] (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : loc_100 (exi_116 b) = loc_100 b := by
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq

theorem log_one_1 : eta_100 (1 : Γ) = 0 := by
  have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, first_coordinate_coe]; simp

theorem log_valuation_mul {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : eta_100 (w (g * h)) = eta_100 (w g) + eta_100 (w h) := by
  rw [map_mul]
  exact first_coordinate_mul_2 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem log_valuation_div {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : eta_100 (w (g / h)) = eta_100 (w g) - eta_100 (w h) := by
  rw [map_div₀]
  exact log_value_div_eq_sub ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem log_valuation_pow_1 {F : Type} [Field F] (w : Valuation F Γ) {g : F} (hg : g ≠ 0)
    (n : ℕ) : eta_100 (w (g ^ n)) = n * eta_100 (w g) := by
  rw [map_pow]
  exact log_weight_pow ((Valuation.ne_zero_iff _).2 hg) n

theorem sup_value_four {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem directional_lt_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h :=
  value_lt_of_weight_lt ((Valuation.ne_zero_iff _).2 hh) (by
    rw [S.size, S.size]
    exact strict_weight_comparison_1 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hlt)

theorem block_ratio_cases {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) :
    (max (w (c 0)) (w (c 1)) < max (w (c 2)) (w (c 3)) → e721402 w c < 1) ∧
    (max (w (c 2)) (w (c 3)) ≤ max (w (c 0)) (w (c 1)) → e721402 w c = 1) := by
  have h0 : max (w (c 0)) (w (c 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)) (le_max_left _ _))
  unfold e721402
  rw [sup_value_four]
  constructor
  · intro h
    rw [max_eq_right h.le, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
    exact h
  · intro h
    rw [max_eq_left h, div_self h0]

theorem eighth_root_frame_bound (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = pro_100 (algebraMap K F z) i a) (h_loc_12449 : Full_1 D S.wei_121 S.δ0 b X)
    (hI : o097893 S.wei_121 b < scaled_from_cols_weight_le S.wei_121 b ^ 8) (d : S.Dir) (hd : measure_regular_on D (S.w d) (S.δ d) (exi_116 b)) :
    S.w d (valuation_center_1 D (S.δ d) (exi_116 b) - valuation_center_1 D (S.δ d) b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hme_100 : Com_101 D b := by
    have h := (hC K F D S.wei_121 S.δ0 a (algebraMap K F z) S.small S.mul_vec_projection hz' ha (i, false)).1
    rw [hb]; simpa [exi_103, max_101] using h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have htwo : (2 : F) ≠ 0 := two_ne_zero
  have admissible_forms_criterion := hme_100.ne
  have heq := hme_100.eq
  have hbe : loc_100 b ≠ 0 := sub_ne_zero.2 hme_100.off.1
  have h_loc_24386 : X ≠ 0 := htop.1.1
  have eva_108 : ∀ {v : Valuation F Γ} {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun h => (Valuation.ne_zero_iff _).2 h
  have h_ne_zero_1195 : exi_116 (exi_116 b) = b := by funext j; fin_cases j <;> rfl
  by_cases hem : e721402 S.wei_121 b < 1
  · exfalso
    have h1 : max (S.wei_121 (b 0)) (S.wei_121 (b 1)) < max (S.wei_121 (b 2)) (S.wei_121 (b 3)) := by
      by_contra hc
      rw [(block_ratio_cases S.wei_121 b (admissible_forms_criterion 0)).2 (not_lt.1 hc)] at hem
      exact lt_irrefl _ hem
    have exists_normalized_moment_derivative : max (S.w d (b 0)) (S.w d (b 1)) < max (S.w d (b 2)) (S.w d (b 3)) := by
      rcases le_total (S.wei_121 (b 2)) (S.wei_121 (b 3)) with h23 | h23
      · rw [max_eq_right h23] at h1
        exact lt_of_lt_of_le (max_lt
          (directional_lt_of_nonzero S d (admissible_forms_criterion 0) (admissible_forms_criterion 3) (lt_of_le_of_lt (le_max_left _ _) h1))
          (directional_lt_of_nonzero S d (admissible_forms_criterion 1) (admissible_forms_criterion 3) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_right _ _)
      · rw [max_eq_left h23] at h1
        exact lt_of_lt_of_le (max_lt
          (directional_lt_of_nonzero S d (admissible_forms_criterion 0) (admissible_forms_criterion 2) (lt_of_le_of_lt (le_max_left _ _) h1))
          (directional_lt_of_nonzero S d (admissible_forms_criterion 1) (admissible_forms_criterion 2) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_left _ _)
    have hA : e721402 (S.w d) (exi_116 b) = 1 := (block_ratio_cases (S.w d) (exi_116 b) (admissible_forms_criterion 2)).2 exists_normalized_moment_derivative.le
    have hB : e721402 (S.w d) b < 1 := (block_ratio_cases (S.w d) b (admissible_forms_criterion 0)).1 exists_normalized_moment_derivative
    unfold measure_regular_on at hd
    rw [if_neg (by rw [hA]; exact lt_irrefl 1), h_ne_zero_1195] at hd
    rw [hd.1] at hB
    exact lt_irrefl _ hB

  have h_loc_13050 : ∀ {γ : Γ}, γ ≠ 0 → γ ^ 2 ≤ X ^ 2 → eta_100 γ ≤ eta_100 X := by
    intro γ hγ h
    have h' := value_log_mono (pow_ne_zero 2 hγ) (pow_ne_zero 2 h_loc_24386) h
    rw [log_weight_pow hγ, log_weight_pow h_loc_24386] at h'
    push_cast at h'; linarith
  have h_le_8518 : max (S.wei_121 (b 2)) (S.wei_121 (b 3)) ≤ max (S.wei_121 (b 0)) (S.wei_121 (b 1)) := by
    by_contra hc; exact hem ((block_ratio_cases S.wei_121 b (admissible_forms_criterion 0)).1 (not_le.1 hc))
  have hnA : n746359 S.wei_121 b = max (S.wei_121 (b 0)) (S.wei_121 (b 1)) := by
    rw [sup_value_four, max_eq_left h_le_8518]
  have h_lt_527 : 0 < max (S.wei_121 (b 0)) (S.wei_121 (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (eva_108 (admissible_forms_criterion 0))) (le_max_left _ _)
  have h_lt_219 : S.wei_121 (loc_100 b) < max (S.wei_121 (b 2)) (S.wei_121 (b 3)) ^ 8 := by
    have h := hI
    unfold o097893 scaled_from_cols_weight_le at h
    rw [hnA, min_eq_right h_le_8518, div_pow, div_lt_div_iff_of_pos_right (pow_pos h_lt_527 8)] at h
    exact h
  have h_loc_19545 : loc_100 b = b 2 ^ 8 - b 3 ^ 8 := by unfold loc_100; linear_combination heq
  have h23 : S.wei_121 (b 2) = S.wei_121 (b 3) := by
    rcases lt_trichotomy (S.wei_121 (b 2)) (S.wei_121 (b 3)) with h | h | h
    · exfalso
      have e : S.wei_121 (loc_100 b) = S.wei_121 (b 3) ^ 8 := by
        rw [h_loc_19545, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at h_lt_219; exact lt_irrefl _ h_lt_219
    · exact h
    · exfalso
      have e : S.wei_121 (loc_100 b) = S.wei_121 (b 2) ^ 8 := by
        rw [h_loc_19545, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at h_lt_219; exact lt_irrefl _ h_lt_219
  have hei_103 : S.wei_121 (b 0) = S.wei_121 (b 1) := by
    have has_independent_restrictions : max (S.wei_121 (b 2)) (S.wei_121 (b 3)) ^ 8 ≤ max (S.wei_121 (b 0)) (S.wei_121 (b 1)) ^ 8 :=
      pow_le_pow_left₀ zero_le h_le_8518 8
    rcases lt_trichotomy (S.wei_121 (b 0)) (S.wei_121 (b 1)) with h | h | h
    · exfalso
      have e : S.wei_121 (loc_100 b) = S.wei_121 (b 1) ^ 8 := by
        unfold loc_100
        rw [Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, ← e] at has_independent_restrictions; exact lt_irrefl _ (lt_of_lt_of_le h_lt_219 has_independent_restrictions)
    · exact h
    · exfalso
      have e : S.wei_121 (loc_100 b) = S.wei_121 (b 0) ^ 8 := by
        unfold loc_100
        rw [Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, ← e] at has_independent_restrictions; exact lt_irrefl _ (lt_of_lt_of_le h_lt_219 has_independent_restrictions)
  rw [hei_103, max_self] at hnA h_le_8518
  rw [h23, max_self] at h_le_8518 h_lt_219
  have h_ne_zero_964 : exi_101 D b 3 1 ≠ 0 := hme_100.mat_109 3 1 (by decide)
  have h_ne_zero_191 : exi_101 D b 2 3 ≠ 0 := hme_100.mat_109 2 3 (by decide)
  have h_ne_zero_186 : exi_101 D b 3 2 ≠ 0 := hme_100.mat_109 3 2 (by decide)
  have hm : eta_100 (S.wei_121 (b 3)) ≤ eta_100 (S.wei_121 (b 1)) :=
    value_log_mono (eva_108 (admissible_forms_criterion 3)) (eva_108 (admissible_forms_criterion 1)) h_le_8518
  have hβ : eta_100 (S.wei_121 (loc_100 b)) < 8 * eta_100 (S.wei_121 (b 3)) := by
    rw [← map_pow] at h_lt_219
    have h := strict_weight_comparison_1 (eva_108 hbe) (eva_108 (pow_ne_zero 8 (admissible_forms_criterion 3)))
      (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h_lt_219
    rw [log_valuation_pow_1 _ (admissible_forms_criterion 3)] at h
    push_cast at h; exact h
  have h_loc_18716 : ∀ n : ℕ, n ≠ 0 → eta_100 (S.wei_121 (2 ^ n)) < 0 := by
    intro n hn
    have h : S.wei_121 (2 ^ n) < S.wei_121 1 := by
      rw [map_pow, map_one]; exact pow_lt_one₀ zero_le S.small hn
    have h' := strict_weight_comparison_1 (eva_108 (pow_ne_zero n htwo)) (eva_108 one_ne_zero)
      (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h
    rwa [map_one, log_one_1] at h'
  have exists_affine_fourth_power_repr : eta_100 (S.wei_121 4) < 0 := by have := h_loc_18716 2 (by norm_num); norm_num at this; exact this
  have h_loc_10482 : eta_100 (S.wei_121 8) < 0 := by have := h_loc_18716 3 (by norm_num); norm_num at this; exact this

  obtain ⟨s, hs, hz2, -⟩ := h_loc_12449.1
  have hN : S.wei_121 (b 1) ≠ 0 := eva_108 (admissible_forms_criterion 1)
  have hM : S.wei_121 (b 3) ≠ 0 := eva_108 (admissible_forms_criterion 3)
  have h_le_8100 : n746359 S.wei_121 (max_101 s b) = S.wei_121 (b 1) ∧
      e721402 S.wei_121 (max_101 s b) = S.wei_121 (b 3) / S.wei_121 (b 1) ∧
      o097893 S.wei_121 (max_101 s b) = S.wei_121 (loc_100 b) / S.wei_121 (b 1) ^ 8 ∧
      S.wei_121 (exi_101 D b 3 1) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D (max_101 s b) q.1 q.2)) ∧
      S.wei_121 (exi_101 D b 2 3) ≤ max (S.wei_121 (exi_101 D (max_101 s b) 0 1)) (S.wei_121 (exi_101 D (max_101 s b) 2 3)) := by
    cases s
    · rw [show max_101 false b = b from rfl] at hs ⊢
      have hMN : S.wei_121 (b 3) = S.wei_121 (b 1) := by
        unfold measure_regular_on at hs
        rw [if_neg hem] at hs
        have h := hs.1
        unfold e721402 at h
        rw [sup_value_four] at h
        change max (S.wei_121 (b 2)) (S.wei_121 (b 3)) / max (max (S.wei_121 (b 2)) (S.wei_121 (b 3)))
          (max (S.wei_121 (b 0)) (S.wei_121 (b 1))) = 1 at h
        rw [h23, hei_103, max_self, max_self, max_eq_right h_le_8518] at h
        exact (div_eq_one_iff_eq hN).1 h
      refine ⟨hnA, ?_, ?_, Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D b q.1 q.2))
        (Finset.mem_univ (3, 1)), le_max_right _ _⟩
      · unfold e721402; rw [hnA, hei_103, max_self, hMN]
      · unfold o097893; rw [hnA]
    · rw [show max_101 true b = exi_116 b from rfl] at hs ⊢
      have hA : n746359 S.wei_121 (exi_116 b) = S.wei_121 (b 1) := by
        rw [sup_value_four]
        change max (max (S.wei_121 (b 2)) (S.wei_121 (b 3))) (max (S.wei_121 (b 0)) (S.wei_121 (b 1))) = _
        rw [h23, hei_103, max_self, max_self, max_eq_right h_le_8518]
      refine ⟨hA, ?_, ?_,
        Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D (exi_116 b) q.1 q.2))
        (Finset.mem_univ (1, 3)), le_max_left _ _⟩
      · unfold e721402; rw [hA]
        change max (S.wei_121 (b 2)) (S.wei_121 (b 3)) / _ = _
        rw [h23, max_self]
      · unfold o097893; rw [hA, statistic_swap_blocks b heq]
  obtain ⟨h_loc_24499, h_arg_6211, h_arg_3850, h_arg_10743, h_le_4142⟩ := h_le_8100
  set c := max_101 s b
  set h_loc_5127 := Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
  set coordinate_linear_map_2 := max (S.wei_121 (exi_101 D c 0 1)) (S.wei_121 (exi_101 D c 2 3))
  have h_ne_zero_712 : h_loc_5127 ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (eva_108 h_ne_zero_964)) h_arg_10743)
  have hNN : coordinate_linear_map_2 ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (eva_108 h_ne_zero_191)) h_le_4142)
  have hep : f670928 D S.wei_121 c = h_loc_5127 / S.wei_121 (b 1) ^ 2 := by unfold f670928; rw [h_loc_24499]
  have hnn : o153732 D S.wei_121 c = coordinate_linear_map_2 / S.wei_121 (b 1) ^ 2 := by unfold o153732; rw [h_loc_24499]
  have h_le_6250 : eta_100 (S.wei_121 (exi_101 D b 3 1)) ≤ eta_100 h_loc_5127 := value_log_mono (eva_108 h_ne_zero_964) h_ne_zero_712 h_arg_10743
  have h_le_2968 : eta_100 (S.wei_121 (exi_101 D b 2 3)) ≤ eta_100 coordinate_linear_map_2 := value_log_mono (eva_108 h_ne_zero_191) hNN h_le_4142
  have h_lt_475 : f670928 D S.wei_121 c ≠ 0 := by rw [hep]; exact div_ne_zero h_ne_zero_712 (pow_ne_zero _ hN)
  have h_loc_4778 : o153732 D S.wei_121 c ≠ 0 := by rw [hnn]; exact div_ne_zero hNN (pow_ne_zero _ hN)
  have h_ne_zero_1225 : o097893 S.wei_121 c ≠ 0 := by rw [h_arg_3850]; exact div_ne_zero (eva_108 hbe) (pow_ne_zero _ hN)
  have h_ne_zero_364 : e721402 S.wei_121 c ≠ 0 := by rw [h_arg_6211]; exact div_ne_zero hM hN
  have pow_le_pow_of_two_le : eta_100 (f670928 D S.wei_121 c) = eta_100 h_loc_5127 - 2 * eta_100 (S.wei_121 (b 1)) := by
    rw [hep, log_value_div_eq_sub h_ne_zero_712 (pow_ne_zero _ hN), log_weight_pow hN]; push_cast; ring
  have h_loc_12883 : eta_100 (o153732 D S.wei_121 c) = eta_100 coordinate_linear_map_2 - 2 * eta_100 (S.wei_121 (b 1)) := by
    rw [hnn, log_value_div_eq_sub hNN (pow_ne_zero _ hN), log_weight_pow hN]; push_cast; ring
  have h_le_3002 : eta_100 (o097893 S.wei_121 c) = eta_100 (S.wei_121 (loc_100 b)) - 8 * eta_100 (S.wei_121 (b 1)) := by
    rw [h_arg_3850, log_value_div_eq_sub (eva_108 hbe) (pow_ne_zero _ hN), log_weight_pow hN]
    push_cast; ring
  have lem : eta_100 (e721402 S.wei_121 c) = eta_100 (S.wei_121 (b 3)) - eta_100 (S.wei_121 (b 1)) := by
    rw [h_arg_6211, log_value_div_eq_sub hM hN]
  have h_le_6525 : max (o097893 S.wei_121 c) (S.wei_121 4 * e721402 S.wei_121 c ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_ne_zero_1225) (le_max_left _ _))
  have h_lt_208 : eta_100 (max (o097893 S.wei_121 c) (S.wei_121 4 * e721402 S.wei_121 c ^ 8)) <
      8 * (eta_100 (S.wei_121 (b 3)) - eta_100 (S.wei_121 (b 1))) := by
    rcases max_choice (o097893 S.wei_121 c) (S.wei_121 4 * e721402 S.wei_121 c ^ 8) with h | h <;> rw [h]
    · rw [h_le_3002]; linarith
    · have h4 : S.wei_121 4 ≠ 0 := eva_108 (by norm_num)
      rw [first_coordinate_mul_2 h4 (pow_ne_zero _ h_ne_zero_364), log_weight_pow h_ne_zero_364, lem]
      push_cast; linarith
  have hpos : p531163 D S.wei_121 c ≤ X ^ 2 := by
    rw [← hz2]; unfold distinguished_value_1; exact le_max_of_le_left (le_max_right _ _)
  have h_le_2085 : (o153732 D S.wei_121 c * f670928 D S.wei_121 c) ^ 2 ≤ X ^ 2 := by
    rw [← hz2]; unfold distinguished_value_1; exact le_max_of_le_left (le_max_left _ _)
  have hp1 : f670928 D S.wei_121 c ^ 4 * o097893 S.wei_121 c ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_lt_475) (pow_ne_zero _ h_ne_zero_1225)
  have hp2 : e721402 S.wei_121 c ^ 4 * max (o097893 S.wei_121 c) (S.wei_121 4 * e721402 S.wei_121 c ^ 8) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_ne_zero_364) h_le_6525
  have h_le_5 : eta_100 (p531163 D S.wei_121 c) ≤ 2 * eta_100 X := by
    have hp0 : p531163 D S.wei_121 c ≠ 0 := by unfold p531163; exact div_ne_zero hp1 hp2
    have h := value_log_mono hp0 (pow_ne_zero 2 h_loc_24386) hpos
    rw [log_weight_pow h_loc_24386] at h; push_cast at h; exact h
  have h_loc_6476 : eta_100 (p531163 D S.wei_121 c) = 4 * eta_100 (f670928 D S.wei_121 c) + 2 * eta_100 (o097893 S.wei_121 c) -
      (4 * eta_100 (e721402 S.wei_121 c) + eta_100 (max (o097893 S.wei_121 c) (S.wei_121 4 * e721402 S.wei_121 c ^ 8))) := by
    unfold p531163
    rw [log_value_div_eq_sub hp1 hp2,
      first_coordinate_mul_2 (pow_ne_zero _ h_lt_475) (pow_ne_zero _ h_ne_zero_1225),
      first_coordinate_mul_2 (pow_ne_zero _ h_ne_zero_364) h_le_6525, log_weight_pow h_lt_475,
      log_weight_pow h_ne_zero_1225, log_weight_pow h_ne_zero_364]
    push_cast; ring
  have h_le_432 : eta_100 (o153732 D S.wei_121 c) + eta_100 (f670928 D S.wei_121 c) ≤ eta_100 X := by
    have h := h_loc_13050 (mul_ne_zero h_loc_4778 h_lt_475) h_le_2085
    rwa [first_coordinate_mul_2 h_loc_4778 h_lt_475] at h
  have h_loc_25174 : loc_100 b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4) =
      loc_100 b * exi_101 D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6) := by
    have evr_100 := admissible_forms_criterion 1
    have def_100 := admissible_forms_criterion 3
    rw [Derivation.leibniz_div]
    unfold lam exi_101
    simp only [smul_eq_mul]
    field_simp
  have h_loc_2465 : loc_100 b * lam D b * (D (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4) =
      8 * exi_101 D b 3 1 * b 2 ^ 7 * exi_101 D b 3 2 / (b 1 ^ 5 * b 3 ^ 6) := by
    have evr_100 := admissible_forms_criterion 1
    have blm_100 := admissible_forms_criterion 2
    have def_100 := admissible_forms_criterion 3
    have h_loc_18397 : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := h_loc_19545 ▸ hbe
    rw [h_loc_19545, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    unfold lam exi_101
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have h_loc_2593 : eta_100 (S.wei_121 (loc_100 b * exi_101 D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6))) = eta_100 (S.wei_121 (loc_100 b)) +
      2 * eta_100 (S.wei_121 (exi_101 D b 3 1)) - (6 * eta_100 (S.wei_121 (b 1)) + 6 * eta_100 (S.wei_121 (b 3))) := by
    rw [log_valuation_div _ (mul_ne_zero hbe (pow_ne_zero _ h_ne_zero_964))
        (mul_ne_zero (pow_ne_zero _ (admissible_forms_criterion 1)) (pow_ne_zero _ (admissible_forms_criterion 3))),
      log_valuation_mul _ hbe (pow_ne_zero _ h_ne_zero_964),
      log_valuation_mul _ (pow_ne_zero _ (admissible_forms_criterion 1)) (pow_ne_zero _ (admissible_forms_criterion 3)),
      log_valuation_pow_1 _ h_ne_zero_964, log_valuation_pow_1 _ (admissible_forms_criterion 1), log_valuation_pow_1 _ (admissible_forms_criterion 3)]
    push_cast; ring
  have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
  have h_loc_23912 : eta_100 (S.wei_121 (8 * exi_101 D b 3 1 * b 2 ^ 7 * exi_101 D b 3 2 / (b 1 ^ 5 * b 3 ^ 6))) =
      eta_100 (S.wei_121 8) + eta_100 (S.wei_121 (exi_101 D b 3 1)) + 7 * eta_100 (S.wei_121 (b 2)) + eta_100 (S.wei_121 (exi_101 D b 3 2)) -
        (5 * eta_100 (S.wei_121 (b 1)) + 6 * eta_100 (S.wei_121 (b 3))) := by
    rw [log_valuation_div _
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h_loc_9582 h_ne_zero_964) (pow_ne_zero _ (admissible_forms_criterion 2))) h_ne_zero_186)
        (mul_ne_zero (pow_ne_zero _ (admissible_forms_criterion 1)) (pow_ne_zero _ (admissible_forms_criterion 3))),
      log_valuation_mul _ (mul_ne_zero (mul_ne_zero h_loc_9582 h_ne_zero_964) (pow_ne_zero _ (admissible_forms_criterion 2))) h_ne_zero_186,
      log_valuation_mul _ (mul_ne_zero h_loc_9582 h_ne_zero_964) (pow_ne_zero _ (admissible_forms_criterion 2)),
      log_valuation_mul _ h_loc_9582 h_ne_zero_964,
      log_valuation_mul _ (pow_ne_zero _ (admissible_forms_criterion 1)) (pow_ne_zero _ (admissible_forms_criterion 3)),
      log_valuation_pow_1 _ (admissible_forms_criterion 2), log_valuation_pow_1 _ (admissible_forms_criterion 1), log_valuation_pow_1 _ (admissible_forms_criterion 3)]
    push_cast; ring
  have h_loc_14974 : eta_100 (S.wei_121 (exi_101 D b 3 2)) = eta_100 (S.wei_121 (exi_101 D b 2 3)) := by
    rw [show exi_101 D b 3 2 = -(exi_101 D b 2 3) by unfold exi_101; ring, Valuation.map_neg]
  refine lt_of_le_of_lt (statistic_of_eighth_power_relation D (S.ap d) b admissible_forms_criterion heq hbe htwo) (max_lt ?_ ?_)
  · refine value_lt_of_weight_lt h_loc_24386 ?_
    rw [S.size, h_loc_25174, h_loc_2593]
    rw [h_loc_6476, pow_le_pow_of_two_le, h_le_3002, lem] at h_le_5
    linarith
  · refine value_lt_of_weight_lt h_loc_24386 ?_
    rw [S.size, h_loc_2465, h_loc_23912, h23, h_loc_14974]
    rw [h_loc_12883, pow_le_pow_of_two_le] at h_le_432
    linarith

theorem tuple_max_expansion {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  have : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [n746359, this, Finset.sup_insert, Finset.sup_singleton]
  exact (max_assoc _ _ _).symm

theorem swap_blocks_height_identities {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    o097893 w (exi_116 c) = o097893 w c ∧ scaled_from_cols_weight_le w (exi_116 c) = scaled_from_cols_weight_le w c := by
  have hA : n746359 w (exi_116 c) = n746359 w c := by
    rw [tuple_max_expansion, tuple_max_expansion]
    simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact max_comm _ _
  have hbe : loc_100 (exi_116 c) = loc_100 c := by
    simp only [loc_100, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -heq
  refine ⟨by rw [o097893, o097893, hA, hbe], ?_⟩
  rw [scaled_from_cols_weight_le, scaled_from_cols_weight_le, hA]
  simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [min_comm]

theorem height_eq_scale_of_regular {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (h : measure_regular_on D w δ c) :
    scaled_from_cols_weight_le w c = e721402 w c := by
  have hA := tuple_max_expansion w c
  have h0 : n746359 w c ≠ 0 := by
    intro h0
    have h1 : w (c 0) ≤ n746359 w c := by rw [hA]; exact le_max_of_le_left (le_max_left _ _)
    rw [h0] at h1
    exact hc 0 ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))
  suffices hle : max (w (c 0)) (w (c 1)) ≤ max (w (c 2)) (w (c 3)) by
    rw [scaled_from_cols_weight_le, e721402, min_eq_left hle]
  unfold measure_regular_on at h
  split_ifs at h with hem
  · by_contra hlt
    push_neg at hlt
    have e1 : n746359 w c = max (w (c 0)) (w (c 1)) := by rw [hA, max_eq_left hlt.le]
    have : e721402 w c = 1 := by rw [e721402, ← e1, div_self h0]
    exact absurd hem (by rw [this]; exact lt_irrefl _)
  · have h1 := h.1
    have hA' : n746359 w (exi_116 c) = n746359 w c := by
      rw [tuple_max_expansion, hA]
      simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact max_comm _ _
    rw [e721402, hA'] at h1
    simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [div_eq_one_iff_eq h0] at h1
    rw [h1, hA]
    exact le_max_left _ _

theorem transformed_entries_ne_zero {F : Type} [Field F] (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (s : Bool) :
    ∀ j, max_101 s c j ≠ 0 := by
  intro j
  cases s
  · simpa [max_101] using hc j
  · fin_cases j <;> simp [max_101, exi_116, hc]

theorem eighth_root_frame_comparison (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = pro_100 (algebraMap K F z) i a) (h_loc_12449 : Full_1 D S.wei_121 S.δ0 b X)
    (hI : o097893 S.wei_121 b < scaled_from_cols_weight_le S.wei_121 b ^ 8) :
    ∀ d, valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧ S.w d (valuation_center_1 D (S.δ d) b) = X := by
  subst hb
  set b := pro_100 (algebraMap K F z) i a with h_arg_12842
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hme_100 : Com_101 D b := by
    have := (hC K F D S.wei_121 S.δ0 a (algebraMap K F z) (by simpa using S.small) S.mul_vec_projection hz' ha
      (i, false)).1
    simpa [exi_103, max_101] using this
  have h_loc_4215 := h_loc_12449
  obtain ⟨⟨s, hs, -, -⟩, exists_linear_derivation_matrix⟩ := h_loc_12449
  have h0 : S.wei_121 (valuation_center_1 D S.δ0 b) = X := exists_linear_derivation_matrix.resolve_left (ne_of_lt hI)
  have step : ∀ d, ∃ s', measure_regular_on D (S.w d) (S.δ d) (max_101 s' b) ∧
      valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = distinguished_value_1 D (S.w d) (S.δ d) (max_101 s' b) ∧
      S.w d (valuation_center_1 D (S.δ d) (max_101 s' b)) ^ 2 ≤ distinguished_value_1 D (S.w d) (S.δ d) (max_101 s' b) ∧
      (s' = true → S.w d (valuation_center_1 D (S.δ d) (exi_116 b) - valuation_center_1 D (S.δ d) b) < X) := by
    intro d
    obtain ⟨-, s', hs', hxi, -, -⟩ := generic_tuple_transform_condition hC hT S a z hz ha i s hs d
    refine ⟨s', hs', hxi, ?_, ?_⟩
    · have aev_102 := height_eq_scale_of_regular D (S.w d) (S.δ d) _ (transformed_entries_ne_zero b hme_100.ne s') hs'
      have hC' := directional_statistic_lt S b hme_100.ne hI d
      have hns : o097893 (S.w d) (max_101 s' b) = o097893 (S.w d) b ∧
          scaled_from_cols_weight_le (S.w d) (max_101 s' b) = scaled_from_cols_weight_le (S.w d) b := by
        cases s'
        · simp [max_101]
        · simpa [max_101] using swap_blocks_height_identities (S.w d) b hme_100.eq
      have hlt : o097893 (S.w d) (max_101 s' b) < e721402 (S.w d) (max_101 s' b) ^ 8 := by
        rw [← aev_102, hns.1, hns.2]; exact hC'
      unfold distinguished_value_1
      rw [if_pos hlt]
      exact le_max_right _ _
    · intro ht
      subst ht
      exact eighth_root_frame_bound hR hC hT S a z X hz ha htop i b rfl h_loc_4215 hI d
        (by simpa [max_101] using hs')
  have hle : ∀ d, S.w d (valuation_center_1 D S.δ0 b) ≤ S.wei_121 (valuation_center_1 D S.δ0 b) := by
    intro d
    rw [h0]
    obtain ⟨s', -, hxi, hsq, hF⟩ := step d
    have h_loc_16777 : distinguished_value_1 D (S.w d) (S.δ d) (max_101 s' b) ≤ X ^ 2 := by
      rw [← hxi]; exact htop.1.2.2.2 d
    have hX : S.w d (valuation_center_1 D (S.δ d) (max_101 s' b)) ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (hsq.trans h_loc_16777)
    have h_le_7290 : S.w d (valuation_center_1 D (S.δ d) b) ≤ X := by
      cases s'
      · simpa [max_101] using hX
      · have e := hF rfl
        have hX' : S.w d (valuation_center_1 D (S.δ d) (exi_116 b)) ≤ X := by simpa [max_101] using hX
        have : valuation_center_1 D (S.δ d) b =
            valuation_center_1 D (S.δ d) (exi_116 b) - (valuation_center_1 D (S.δ d) (exi_116 b) - valuation_center_1 D (S.δ d) b) := by ring
        rw [this]
        exact Valuation.map_sub_le _ hX' e.le
    have hE := eighth_root_transform_bound hR hC hT S a z X hz ha htop i b rfl h_loc_4215 hI d
    have : valuation_center_1 D S.δ0 b = valuation_center_1 D (S.δ d) b - (valuation_center_1 D (S.δ d) b - valuation_center_1 D S.δ0 b) := by ring
    rw [this]
    exact Valuation.map_sub_le _ h_le_7290 hE.le
  have szp_100 := directional_eq_base S (valuation_center_1 D S.δ0 b) hle
  intro d
  have has_matrix_derivative_at_ratio : S.w d (valuation_center_1 D S.δ0 b) = X := (szp_100 d).trans h0
  have hE := eighth_root_transform_bound hR hC hT S a z X hz ha htop i b rfl h_loc_4215 hI d
  have hb' : S.w d (valuation_center_1 D (S.δ d) b) = X := by
    have : valuation_center_1 D (S.δ d) b = (valuation_center_1 D (S.δ d) b - valuation_center_1 D S.δ0 b) + valuation_center_1 D S.δ0 b := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [has_matrix_derivative_at_ratio]; exact hE)]
    exact has_matrix_derivative_at_ratio
  refine ⟨?_, hb'⟩
  obtain ⟨s', -, hxi, hsq, hF⟩ := step d
  have hc' : S.w d (valuation_center_1 D (S.δ d) (max_101 s' b)) = X := by
    cases s'
    · simpa [max_101] using hb'
    · have e := hF rfl
      have : valuation_center_1 D (S.δ d) (exi_116 b) =
          (valuation_center_1 D (S.δ d) (exi_116 b) - valuation_center_1 D (S.δ d) b) + valuation_center_1 D (S.δ d) b := by ring
      simp only [max_101, if_true]
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hb']; exact e)]
      exact hb'
  apply le_antisymm (htop.1.2.2.2 d)
  rw [hxi, ← hc']
  exact hsq

theorem tuple_valuation_eq_max {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    n746359 w x = max (max (w (x 0)) (w (x 1))) (max (w (x 2)) (w (x 3))) := by
  simp [n746359, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem swapped_height_eq {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    n746359 w (exi_116 x) = n746359 w x := by
  rw [tuple_valuation_eq_max, tuple_valuation_eq_max]
  simp [exi_116]
  exact max_comm _ _

theorem swap_blocks_involutive {F : Type} (x : Fin 4 → F) : exi_116 (exi_116 x) = x := by
  funext i; fin_cases i <;> rfl

theorem pair_swap_sup_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_116 y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D y q.1 q.2) := by
  have hy : ∀ i : Fin 4, exi_116 y i = y (i + 2) := by
    intro i; fin_cases i <;> rfl
  refine Finset.sup_le fun q _ => ?_
  refine Finset.le_sup_of_le (Finset.mem_univ (q.1 + 2, q.2 + 2)) (le_of_eq ?_)
  simp only [exi_101, hy]

theorem derivative_norm_swap_blocks {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    f670928 D w (exi_116 x) = f670928 D w x := by
  unfold f670928
  rw [swapped_height_eq]
  congr 1
  refine le_antisymm (pair_swap_sup_le D w x) ?_
  have h := pair_swap_sup_le D w (exi_116 x)
  rwa [swap_blocks_involutive] at h

theorem pair_norm_swap_blocks {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    o153732 D w (exi_116 x) = o153732 D w x := by
  unfold o153732
  rw [swapped_height_eq]
  simp [exi_101, exi_116, max_comm]

theorem height_swap_blocks_1 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    scaled_from_cols_weight_le w (exi_116 x) = scaled_from_cols_weight_le w x := by
  unfold scaled_from_cols_weight_le
  rw [swapped_height_eq]
  simp [exi_116, min_comm]

theorem error_swap_blocks {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : o097893 w (exi_116 x) = o097893 w x := by
  unfold o097893
  rw [swapped_height_eq]
  congr 2
  simp only [loc_100, exi_116]
  simp
  linear_combination -heq

theorem local_statistic_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N M Q B : Γ)
    (h2 : w (a 2) = N) (h3 : w (a 3) = N) (hN : N ≠ 0) (h0 : w (a 0) ≤ M)
    (hbe : w (loc_100 a) ≤ M ^ 8) (h13 : w (exi_101 D a 1 3) ≤ Q) (hB : N * w (dis_108 D δ a) ≤ B) :
    w (exi_101 D a 1 3) * N ^ 9 * w (exi_101 D a 0 1) ≤
      max (B * N ^ 13) (max (M ^ 7 * w (m768693 D δ a 2) ^ 2) (M ^ 9 * Q ^ 2)) := by
  have polynomial_differentiation : a 2 ≠ 0 := by
    intro h; rw [h, map_zero] at h2; exact hN h2.symm
  have key : exi_101 D a 1 3 * (a 2 ^ 8 * a 3 * exi_101 D a 0 1) =
      dis_108 D δ a * a 2 ^ 14 - (a 0 ^ 7 * m768693 D δ a 2 ^ 2 + loc_100 a * a 0 * exi_101 D a 1 3 ^ 2) := by
    unfold dis_108; field_simp; ring
  have e1 : w (exi_101 D a 1 3 * (a 2 ^ 8 * a 3 * exi_101 D a 0 1)) =
      w (exi_101 D a 1 3) * N ^ 9 * w (exi_101 D a 0 1) := by
    simp only [map_mul, map_pow, h2, h3]
    simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  rw [← e1, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul, map_pow, h2]
    calc w (dis_108 D δ a) * N ^ 14 = N * w (dis_108 D δ a) * N ^ 13 := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ ≤ B * N ^ 13 := mul_le_mul_of_nonneg_right hB zero_le
  · refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h0 7) zero_le
    · rw [map_mul, map_mul, map_pow]
      calc w (loc_100 a) * w (a 0) * w (exi_101 D a 1 3) ^ 2 ≤ M ^ 8 * M * Q ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left₀ zero_le h13 2)
        _ = M ^ 9 * Q ^ 2 := by simp only [pow_succ, pow_zero, one_mul]

theorem minor_sq_le_of_group_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N B : Γ)
    (h0 : w (a 0) = N) (hN : N ≠ 0) (hB : N * w (gro_100 D δ a) ≤ B) :
    w (m768693 D δ a 0) ^ 2 ≤ max (B * N ^ 6)
      (w (a 1) * w (a 2) * w (exi_101 D a 1 3) * w (exi_101 D a 2 3)) := by
  have ha0 : a 0 ≠ 0 := by
    intro h; rw [h, map_zero] at h0; exact hN h0.symm
  have key : m768693 D δ a 0 ^ 2 = gro_100 D δ a * a 0 ^ 7 - a 1 * a 2 * exi_101 D a 1 3 * exi_101 D a 2 3 := by
    unfold gro_100; field_simp; ring
  rw [← map_pow, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ (le_of_eq (by simp only [map_mul])))
  rw [map_mul, map_pow, h0]
  calc w (gro_100 D δ a) * N ^ 7 = N * w (gro_100 D δ a) * N ^ 6 := by
         simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ B * N ^ 6 := mul_le_mul_of_nonneg_right hB zero_le

theorem minor_relation_add {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 2 * exi_101 D c 0 3 = c 0 * exi_101 D c 2 3 + c 3 * exi_101 D c 0 2 := by
  simp only [exi_101]; ring

theorem minor_relation_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 3 * exi_101 D c 1 2 = c 2 * exi_101 D c 1 3 - c 1 * exi_101 D c 2 3 := by
  simp only [exi_101]; ring

theorem derivation_eighth_power_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h_loc_9582 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have hD := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  apply mul_left_cancel₀ h_loc_9582
  push_cast at hD
  linear_combination hD

theorem weighted_minor_identity_left {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h_loc_9582 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * c 1 * exi_101 D c 2 3 = c 0 ^ 7 * c 3 * exi_101 D c 0 1 + loc_100 c * exi_101 D c 1 3 := by
  have hD := derivation_eighth_power_relation D c h_loc_9582 heq
  simp only [exi_101, loc_100]
  linear_combination (-(c 1 * D (c 3))) * heq + (c 1 * c 3) * hD

theorem weighted_minor_identity_right {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h_loc_9582 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 3 ^ 7 * c 0 * exi_101 D c 3 2 = c 1 ^ 7 * c 2 * exi_101 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * exi_101 D c 0 2 := by
  have hD := derivation_eighth_power_relation D c h_loc_9582 heq
  simp only [exi_101]
  linear_combination (c 0 * D (c 2)) * heq - (c 0 * c 2) * hD

theorem norm_transform_one_1 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    n746359 w (tra_100 1 x) = n746359 w x := by
  rw [tuple_valuation_eq_max, tuple_valuation_eq_max]
  simp only [tra_100]
  simp
  rw [max_comm (w (x 1)), max_comm (w (x 3))]

theorem norm_transform_three {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    n746359 w (tra_100 3 x) = n746359 w x := by
  rw [tuple_valuation_eq_max, tuple_valuation_eq_max]
  simp only [tra_100]
  simp
  rw [max_comm (max (w (x 3)) _), max_comm (w (x 1)), max_comm (w (x 3))]

theorem transformed_minor_sq_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) :
    m768693 D δ (tra_100 1 x) 2 ^ 2 = m768693 D δ (tra_100 3 x) 0 ^ 2 := by
  simp only [m768693, row_100, tra_100, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem local_value_eq_max_mul {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) ≠ n746359 w a) (h2 : w (a 2) = n746359 w a) :
    val_173 D w δ a = n746359 w a * w (dis_108 D δ a) := by
  simp [val_173, h0, h2]

theorem bound_eq_norm_mul_group_value {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) = n746359 w a) :
    val_173 D w δ a = n746359 w a * w (gro_100 D δ a) := by
  simp [val_173, h0]

theorem product_lt_of_square_bound (N M Q q X : Γ) (h_le_1913 : M < N) (h_lt_1269 : 0 < M) (h_lt_565 : 0 < X)
    (h_le_1119 : 0 < N) (hqb : N ^ 7 * M * q ≤ M ^ 8 * Q) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    q * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have h1 : N ^ 5 * (M * X * N ^ 6) ≤ M ^ 5 * (M * X * N ^ 6) := calc
    N ^ 5 * (M * X * N ^ 6) = N ^ 7 * M * (X * N ^ 4) := by
        simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ N ^ 7 * M * (q * Q) := mul_le_mul_of_nonneg_left hcon zero_le
    _ = (N ^ 7 * M * q) * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (M ^ 8 * Q) * Q := mul_le_mul_of_nonneg_right hqb zero_le
    _ = M ^ 6 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 6 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ = M ^ 5 * (M * X * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (mul_pos (mul_pos h_lt_1269 h_lt_565) (pow_pos h_le_1119 6))
  exact absurd h2 (not_le.2 (pow_lt_pow_left₀ h_le_1913 zero_le (by norm_num)))

theorem weighted_product_lt (N M Q p X m : Γ) (h_le_1913 : M < N) (h_lt_565 : 0 < X) (h_le_1119 : 0 < N)
    (hm : m ≤ (M * Q) ^ 2) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  calc M ^ 7 * m ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left (hm.trans hY) zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_1913 zero_le (by norm_num))
        (mul_pos h_lt_565 (pow_pos h_le_1119 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ Q * N ^ 9 * p := hL

theorem weighted_product_lt_of_max_bound (N M Q p X t m : Γ) (h_le_1913 : M < N) (h_lt_565 : 0 < X) (h_le_1119 : 0 < N)
    (h_lt_421 : 0 < Q) (h_loc_13190 : 0 < p) (ht : t < 1) (hm : m ≤ max (t * X * N ^ 6) (N * M * Q * p)) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm zero_le) ?_
  rcases max_choice (t * X * N ^ 6) (N * M * Q * p) with e | e <;> rw [e]
  · calc M ^ 7 * (t * X * N ^ 6) ≤ N ^ 7 * (t * X * N ^ 6) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h_le_1913.le 7) zero_le
      _ = t * (X * N ^ 13) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < X * N ^ 13 := mul_lt_of_lt_one_left (mul_pos h_lt_565 (pow_pos h_le_1119 13)) ht
      _ ≤ Q * N ^ 9 * p := hL
  · calc M ^ 7 * (N * M * Q * p) = M ^ 8 * (N * Q * p) := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < N ^ 8 * (N * Q * p) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_1913 zero_le (by norm_num))
          (mul_pos (mul_pos h_le_1119 h_lt_421) h_loc_13190)
      _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl

theorem ninth_power_product_bound (N M Q p X t a m : Γ) (h_le_1913 : M < N) (h_le_1119 : 0 < N)
    (h_lt_565 : 0 < X) (ht : t < 1) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) (hQa : Q ≤ a)
    (hC : a * N ^ 9 * p ≤ max (t * X * N ^ 13) (max (M ^ 7 * m) (M ^ 9 * Q ^ 2)))
    (hm : X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p) :
    p * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have hL : X * N ^ 13 ≤ Q * N ^ 9 * p := calc
    X * N ^ 13 = (X * N ^ 4) * N ^ 9 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (p * Q) * N ^ 9 := mul_le_mul_of_nonneg_right hcon zero_le
    _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have polynomial_relation_iff : t * X * N ^ 13 < X * N ^ 13 := by
    rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos h_lt_565 (pow_pos h_le_1119 13)) ht
  have combined_bound_eq : M ^ 9 * Q ^ 2 < X * N ^ 13 := calc
    M ^ 9 * Q ^ 2 = M ^ 7 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_1913 zero_le (by norm_num))
        (mul_pos h_lt_565 (pow_pos h_le_1119 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have hL' : Q * N ^ 9 * p ≤ a * N ^ 9 * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQa zero_le) zero_le
  exact lt_irrefl _ (lt_of_le_of_lt (hL'.trans hC)
    (max_lt (polynomial_relation_iff.trans_le hL) (max_lt (hm hL) (combined_bound_eq.trans_le hL))))

theorem maximal_pair_estimate_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h_le_1119 : 0 < N)
    (hc0 : w (c 0) ≤ N) (hc1 : w (c 1) ≤ N) (nor_101 : w (c 2) = N) (hc3 : w (c 3) = N)
    (hei_103 : w (exi_101 D c 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
    (h23 : w (exi_101 D c 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) ≤ w (exi_101 D c 0 2) ∨
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) ≤ w (exi_101 D c 1 3) := by
  generalize hQ : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) = Q at hei_103 h23 ⊢
  have h_lt_421 : 0 < Q := lt_of_le_of_lt zero_le hei_103
  rcases le_or_gt Q (w (exi_101 D c 0 2)) with h_ne_143 | h_ne_143
  · exact Or.inl h_ne_143
  rcases le_or_gt Q (w (exi_101 D c 1 3)) with h13 | h13
  · exact Or.inr h13
  exfalso
  have hsym : ∀ i j, w (exi_101 D c j i) = w (exi_101 D c i j) := fun i j => by
    rw [show exi_101 D c j i = -exi_101 D c i j by simp only [exi_101]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (exi_101 D c i i) < Q := fun i => by
    rw [show exi_101 D c i i = 0 by simp only [exi_101]; ring, map_zero]; exact h_lt_421
  have h_loc_5483 : w (exi_101 D c 0 3) < Q := by
    have e := congrArg w (minor_relation_add D c)
    rw [map_mul, nor_101] at e
    have h : N * w (exi_101 D c 0 3) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w (c 0) * w (exi_101 D c 2 3) ≤ N * w (exi_101 D c 2 3) :=
              mul_le_mul_of_nonneg_right hc0 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 h_le_1119
      · rw [map_mul, hc3]; exact mul_lt_mul_of_pos_left h_ne_143 h_le_1119
    exact lt_of_mul_lt_mul_left h zero_le
  have h12 : w (exi_101 D c 1 2) < Q := by
    have e := congrArg w (minor_relation_sub D c)
    rw [map_mul, hc3] at e
    have h : N * w (exi_101 D c 1 2) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, nor_101]; exact mul_lt_mul_of_pos_left h13 h_le_1119
      · rw [map_mul]
        calc w (c 1) * w (exi_101 D c 2 3) ≤ N * w (exi_101 D c 2 3) :=
              mul_le_mul_of_nonneg_right hc1 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 h_le_1119
    exact lt_of_mul_lt_mul_left h zero_le
  have szp_100 : ∀ r ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), w (exi_101 D c r.1 r.2) < Q := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | assumption
      | (rw [hsym]; assumption)
  have hlt := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le h_lt_421)).2 szp_100
  rw [hQ] at hlt
  exact lt_irrefl Q hlt

theorem weighted_derivation_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (h_loc_9582 : (8 : F) ≠ 0) (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h_cont_63 : exi_101 D c 0 1 ≠ 0) (hw : w 2 < 1) (hX : X ≠ 0) (h_loc_1568 : measure_regular_on D w δ c)
    (hz2 : distinguished_value_1 D w δ c = X ^ 2) (h_le_7404 : valuation_threshold D w δ c ≤ w 2 * X)
    (aev_102 : scaled_from_cols_weight_le w c ^ 8 ≤ o097893 w c) :
    o153732 D w c * f670928 D w c < X := by
  have wed_100 : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc j))
  have hNe := tuple_valuation_eq_max w c
  have h_loc_10314 := swapped_height_eq w c
  have h_loc_16874 := norm_transform_one_1 w c
  have h_loc_16247 := norm_transform_three w c
  set N := n746359 w c with hN
  set M := max (w (c 0)) (w (c 1)) with hM
  set M' := max (w (c 2)) (w (c 3)) with hM'
  set Q := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2) with hQ
  set p := w (exi_101 D c 0 1) with hp
  set q := w (exi_101 D c 2 3) with hq
  have h_lt_565 : 0 < X := zero_lt_iff.2 hX
  have hMN : M ≤ N := hNe ▸ le_max_left _ _
  have h_le_8293 : M' ≤ N := hNe ▸ le_max_right _ _
  have h_lt_1269 : 0 < M := lt_of_lt_of_le (wed_100 0) (le_max_left _ _)
  have h_le_1119 : 0 < N := lt_of_lt_of_le h_lt_1269 hMN
  have h_loc_13190 : 0 < p := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_cont_63)
  have hle : ∀ i j, w (exi_101 D c i j) ≤ Q := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hpQ : p ≤ Q := hle 0 1
  have h_lt_421 : 0 < Q := lt_of_lt_of_le h_loc_13190 hpQ
  have h_loc_23935 : e721402 w c = M / N := rfl
  have h_loc_18149 : f670928 D w c = Q / N ^ 2 := rfl
  have h_loc_23590 : e721402 w c * f670928 D w c = M * Q / N ^ 3 := by
    rw [h_loc_23935, h_loc_18149, div_mul_div_comm, ← pow_succ']
  by_cases hem : e721402 w c < 1
  swap
  · exfalso
    unfold measure_regular_on at h_loc_1568
    simp only [hem, ↓reduceIte] at h_loc_1568
    obtain ⟨hA, hnb, -, -⟩ := h_loc_1568
    have h1 : M = N := by
      refine le_antisymm hMN (not_lt.1 fun h => hem ?_)
      rw [h_loc_23935]; exact (div_lt_one₀ h_le_1119).2 h
    have h2 : M' = N := by
      have e : e721402 w (exi_116 c) = M' / N := by
        unfold e721402; rw [h_loc_10314]; simp [exi_116, hM']
      rw [e, div_eq_one_iff_eq h_le_1119.ne'] at hA
      exact hA
    have h_loc_20578 : scaled_from_cols_weight_le w c = 1 := by
      have e : scaled_from_cols_weight_le w c = min M M' / N := rfl
      rw [e, h1, h2, min_self]; exact div_self h_le_1119.ne'
    rw [h_loc_20578, one_pow] at aev_102
    exact absurd hnb (not_lt.2 aev_102)
  have h_le_1913 : M < N := (div_lt_one₀ h_le_1119).1 (h_loc_23935 ▸ hem)
  have h_loc_7723 := h_loc_1568
  unfold measure_regular_on at h_loc_7723
  simp only [hem, ↓reduceIte] at h_loc_7723
  obtain ⟨hpn, hmn⟩ := h_loc_7723
  have hR1 : p * N < M * Q := by
    have h : p / N ^ 2 < M * Q / N ^ 3 := h_loc_23590 ▸ hpn
    rw [div_lt_div_iff₀ (pow_pos h_le_1119 2) (pow_pos h_le_1119 3)] at h
    have e2 : p * N ^ 3 = p * N * N ^ 2 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rw [e2] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have h_le_389 : w (m768693 D δ c 2) < M * Q := by
    have h : w (m768693 D δ c 2) / N ^ 3 < M * Q / N ^ 3 := h_loc_23590 ▸ hmn
    rw [div_lt_div_iff₀ (pow_pos h_le_1119 3) (pow_pos h_le_1119 3)] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have h_loc_11489 : M' = N := by
    refine le_antisymm h_le_8293 (not_lt.1 fun h => ?_)
    have h3 := max_lt h_le_1913 h
    rw [← hNe] at h3
    exact lt_irrefl _ h3
  have h_le_5061 : w (loc_100 c) ≤ M ^ 8 := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have h_le_2708 : M ^ 8 ≤ w (loc_100 c) := by
    have e : scaled_from_cols_weight_le w c = M / N := by
      have e' : scaled_from_cols_weight_le w c = min M M' / N := rfl
      rw [e', h_loc_11489, min_eq_left hMN]
    rw [e, div_pow] at aev_102
    have h := (div_le_div_iff₀ (pow_pos h_le_1119 8) (pow_pos h_le_1119 8)).1 aev_102
    exact le_of_mul_le_mul_right h (pow_pos h_le_1119 8)
  have h_loc_3933 : w (loc_100 c) = M ^ 8 := le_antisymm h_le_5061 h_le_2708
  have h_loc_637 : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold loc_100; linear_combination heq
  have h23 : w (c 2) = w (c 3) := by
    by_contra eva_108
    have hlt : w (loc_100 c) < N ^ 8 := h_loc_3933 ▸ pow_lt_pow_left₀ h_le_1913 zero_le (by norm_num)
    rcases lt_or_gt_of_ne eva_108 with h | h
    · have hm : M' = w (c 3) := max_eq_right h.le
      have e : w (loc_100 c) = w (c 3 ^ 8) := by
        rw [h_loc_637]
        exact Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, h_loc_11489] at hlt
      exact lt_irrefl _ hlt
    · have hm : M' = w (c 2) := max_eq_left h.le
      have e : w (loc_100 c) = w (c 2 ^ 8) := by
        rw [h_loc_637]
        exact Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, h_loc_11489] at hlt
      exact lt_irrefl _ hlt
  have nor_101 : w (c 2) = N := by
    rw [← h_loc_11489, hM', h23, max_self]
  have hc3 : w (c 3) = N := h23 ▸ nor_101
  have hc0 : w (c 0) ≤ M := le_max_left _ _
  have hc1 : w (c 1) ≤ M := le_max_right _ _
  have h_ne_zero_401 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have h_ne_zero_1190 : e721402 w c ≠ 0 := by
    rw [h_loc_23935]; exact div_ne_zero h_lt_1269.ne' h_le_1119.ne'
  have hnb : o097893 w c = e721402 w c ^ 8 := by
    have e : o097893 w c = w (loc_100 c) / N ^ 8 := rfl
    rw [e, h_loc_3933, h_loc_23935, div_pow]
  have h_lt_64 : p531163 D w c = (e721402 w c * f670928 D w c) ^ 4 := by
    unfold p531163
    rw [hnb, max_eq_left (mul_le_of_le_one_left zero_le h_ne_zero_401)]
    field_simp
  have hY : (M * Q) ^ 2 ≤ X * N ^ 6 := by
    have h1 : p531163 D w c ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
    rw [h_lt_64, h_loc_23590] at h1
    have h2 : ((M * Q / N ^ 3) ^ 2) ^ 2 ≤ X ^ 2 := by rw [← pow_mul]; exact h1
    have h3 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos h_le_1119 3) 2), ← pow_mul] at h3
    exact h3
  have hgoal : o153732 D w c * f670928 D w c = max p q * Q / N ^ 4 := by
    have e : o153732 D w c = max p q / N ^ 2 := rfl
    rw [e, h_loc_18149, div_mul_div_comm, ← pow_add]
  have hqb : N ^ 7 * M * q ≤ M ^ 8 * Q := by
    have h_loc_18716 : M ^ 7 * N * p < M ^ 8 * Q := by
      calc M ^ 7 * N * p = M ^ 7 * (p * N) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
        _ < M ^ 7 * (M * Q) := mul_lt_mul_of_pos_left hR1 (pow_pos h_lt_1269 7)
        _ = M ^ 8 * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rcases le_total (w (c 0)) (w (c 1)) with hei_103 | hei_103
    · have hm : M = w (c 1) := max_eq_right hei_103
      have e := congrArg w (weighted_minor_identity_left D c h_loc_9582 heq)
      rw [map_mul, map_mul, map_pow, nor_101, ← hm] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_mul, map_pow, hc3]
        calc w (c 0) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc0 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := h_loc_18716.le
      · rw [map_mul]; exact mul_le_mul' h_le_5061 (hle 1 3)
    · have hm : M = w (c 0) := max_eq_left hei_103
      have e := congrArg w (weighted_minor_identity_right D c h_loc_9582 heq)
      have h_loc_18501 : w (exi_101 D c 3 2) = q := by
        rw [hq, show exi_101 D c 3 2 = -exi_101 D c 2 3 by simp only [exi_101]; ring, Valuation.map_neg]
      rw [map_mul, map_mul, map_pow, hc3, ← hm, h_loc_18501] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · have h_loc_4389 : w (exi_101 D c 1 0) = p := by
          rw [hp, show exi_101 D c 1 0 = -exi_101 D c 0 1 by simp only [exi_101]; ring, Valuation.map_neg]
        rw [map_mul, map_mul, map_pow, nor_101, h_loc_4389]
        calc w (c 1) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc1 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := h_loc_18716.le
      · rw [map_mul]
        refine mul_le_mul' ?_ (hle 0 2)
        rw [Valuation.map_sub_swap]; exact h_le_5061

  rw [hgoal, div_lt_iff₀ (pow_pos h_le_1119 4)]
  unfold valuation_threshold at h_le_7404
  split_ifs at h_le_7404 with h_loc_18716
  · have h := lt_of_le_of_lt h_le_7404 (mul_lt_of_lt_one_left h_lt_565 hw)
    rw [hgoal, div_lt_iff₀ (pow_pos h_le_1119 4)] at h
    exact h
  have hle_114 : ∀ k, val_173 D w δ (tra_100 k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k c)) (Finset.mem_univ k)) h_le_7404
  have h_ne_11 : w (c 0) ≠ N := (lt_of_le_of_lt hc0 h_le_1913).ne
  have h_ne_91 : w (c 1) ≠ N := (lt_of_le_of_lt hc1 h_le_1913).ne
  have hB0 : N * w (dis_108 D δ c) ≤ w 2 * X := by
    have h := hle_114 0
    rw [show tra_100 0 c = c from rfl, local_value_eq_max_mul D w δ c h_ne_11 nor_101] at h
    exact h
  have hB1 : N * w (dis_108 D δ (tra_100 1 c)) ≤ w 2 * X := by
    have h := hle_114 1
    rw [local_value_eq_max_mul D w δ (tra_100 1 c) (h_loc_16874 ▸ h_ne_91) (h_loc_16874 ▸ hc3), h_loc_16874] at h
    exact h
  have finite_module_eq : N * w (gro_100 D δ (tra_100 3 c)) ≤ w 2 * X := by
    have h := hle_114 3
    rw [bound_eq_norm_mul_group_value D w δ (tra_100 3 c) (h_loc_16247 ▸ hc3), h_loc_16247] at h
    exact h
  have analytic_geometry := local_statistic_bound D w δ c N M Q (w 2 * X) nor_101 hc3 h_le_1119.ne' hc0 h_le_5061
    (hle 1 3) hB0
  have integral_finset := local_statistic_bound D w δ (tra_100 1 c) N M Q (w 2 * X) hc3 nor_101 h_le_1119.ne' hc1
    (by show w (c 1 ^ 8 - c 0 ^ 8) ≤ M ^ 8; rw [Valuation.map_sub_swap]; exact h_le_5061)
    (hle 0 2) hB1
  have matrix_geometry_identity := minor_sq_le_of_group_bound D w δ (tra_100 3 c) N (w 2 * X) hc3 h_le_1119.ne' finite_module_eq
  have hp1 : w (exi_101 D (tra_100 1 c) 0 1) = p := by
    rw [hp, show exi_101 D (tra_100 1 c) 0 1 = -exi_101 D c 0 1 by simp only [exi_101, tra_100]; simp,
      Valuation.map_neg]
  have h13 : w (exi_101 D (tra_100 1 c) 1 3) = w (exi_101 D c 0 2) := rfl
  rw [hp1, h13, ← map_pow, transformed_minor_sq_eq, map_pow] at integral_finset
  have thr_100 : w (m768693 D δ (tra_100 3 c) 0) ^ 2 ≤ max (w 2 * X * N ^ 6) (N * M * Q * p) := by
    refine matrix_geometry_identity.trans (max_le_max le_rfl ?_)
    have e1 : w (tra_100 3 c 1) = N := nor_101
    have spe_100 : w (exi_101 D (tra_100 3 c) 2 3) = p := by
      rw [hp, show exi_101 D (tra_100 3 c) 2 3 = -exi_101 D c 0 1 by simp only [exi_101, tra_100]; simp,
        Valuation.map_neg]
    have finite_prime_condition_of_max_valuation_diff : w (exi_101 D (tra_100 3 c) 1 3) ≤ Q := by
      rw [show exi_101 D (tra_100 3 c) 1 3 = -exi_101 D c 0 2 by simp only [exi_101, tra_100]; simp,
        Valuation.map_neg]
      exact hle 0 2
    rw [e1, spe_100]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' (mul_le_mul_of_nonneg_left hc1 zero_le) finite_prime_condition_of_max_valuation_diff)
      zero_le

  have h_lt_658 : p < Q := by
    have h : N * p < N * Q := by
      calc N * p = p * N := mul_comm _ _
        _ < M * Q := hR1
        _ ≤ N * Q := mul_le_mul_of_nonneg_right hMN zero_le
    exact lt_of_mul_lt_mul_left h zero_le
  have h_loc_1783 : q < Q := by
    have h : N ^ 7 * M * q < N ^ 7 * M * Q := by
      calc N ^ 7 * M * q ≤ M ^ 8 * Q := hqb
        _ = M ^ 7 * (M * Q) := by rw [pow_succ, mul_assoc]
        _ < N ^ 7 * (M * Q) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_1913 zero_le (by norm_num))
            (mul_pos h_lt_1269 h_lt_421)
        _ = N ^ 7 * M * Q := (mul_assoc _ _ _).symm
    exact lt_of_mul_lt_mul_left h zero_le
  have h_loc_5969 := maximal_pair_estimate_2 D w c N h_le_1119 (hc0.trans hMN) (hc1.trans hMN) nor_101 hc3
    h_lt_658 h_loc_1783
  have h_loc_10759 := product_lt_of_square_bound N M Q q X h_le_1913 h_lt_1269 h_lt_565 h_le_1119 hqb hY
  have h_lt_41 : p * Q < X * N ^ 4 := by
    rcases h_loc_5969 with h_ne_143 | h13
    · exact ninth_power_product_bound N M Q p X (w 2) _ _ h_le_1913 h_le_1119 h_lt_565 hw hY h_ne_143 integral_finset
        (weighted_product_lt_of_max_bound N M Q p X (w 2) _ h_le_1913 h_lt_565 h_le_1119 h_lt_421 h_loc_13190 hw thr_100)
    · exact ninth_power_product_bound N M Q p X (w 2) _ _ h_le_1913 h_le_1119 h_lt_565 hw hY h13 analytic_geometry
        (weighted_product_lt N M Q p X _ h_le_1913 h_lt_565 h_le_1119
          (pow_le_pow_left₀ zero_le h_le_389.le 2) hY)
  rcases max_choice p q with e | e <;> rw [e]
  · exact h_lt_41
  · exact h_loc_10759

theorem eighth_root_frame_estimate (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = pro_100 (algebraMap K F z) i a) (h_loc_12449 : Full_1 D S.wei_121 S.δ0 b X)
    (h_loc_18809 : scaled_from_cols_weight_le S.wei_121 b ^ 8 ≤ o097893 S.wei_121 b) :
    o153732 D S.wei_121 b * f670928 D S.wei_121 b < X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_9582 : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e]; exact (map_ne_zero _).2 (by norm_num)
  have h_loc_18716 : S.wei_121 2 < 1 := by simpa using S.small
  have hX : X ≠ 0 := htop.1.1
  obtain ⟨⟨s, hs, hz2, h_le_7404⟩, -⟩ := h_loc_12449
  have h_loc_19082 : Com_101 D b := by
    have h := (hC K F D S.wei_121 S.δ0 a (algebraMap K F z) h_loc_18716 S.mul_vec_projection hζ ha (i, false)).1
    rw [hb]; exact h
  cases s
  · exact weighted_derivation_relation D S.wei_121 S.δ0 b X h_loc_9582 h_loc_19082.ne h_loc_19082.eq
      (h_loc_19082.mat_109 0 1 (by decide)) h_loc_18716 hX hs hz2 h_le_7404 h_loc_18809
  · have h_loc_15125 : Com_101 D (exi_116 b) := by
      have h := (hC K F D S.wei_121 S.δ0 a (algebraMap K F z) h_loc_18716 S.mul_vec_projection hζ ha (i, true)).1
      rw [hb]; exact h
    have key := weighted_derivation_relation D S.wei_121 S.δ0 (exi_116 b) X h_loc_9582 h_loc_15125.ne h_loc_15125.eq
      (h_loc_15125.mat_109 0 1 (by decide)) h_loc_18716 hX hs hz2 h_le_7404
      (by rw [height_swap_blocks_1, error_swap_blocks _ _ h_loc_19082.eq]; exact h_loc_18809)
    rwa [pair_norm_swap_blocks, derivative_norm_swap_blocks] at key

theorem half_turn_apply_1 {F : Type} (b : Fin 4 → F) (i : Fin 4) :
    exi_116 b i = b (i + 2) := by
  fin_cases i <;> rfl

theorem add_two_twice (i : Fin 4) : i + 2 + 2 = i := by
  fin_cases i <;> rfl

theorem height_swap_blocks {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (exi_116 b) = n746359 w b := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    show w (exi_116 b i) ≤ _
    rw [half_turn_apply_1]
    exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    show w (b i) ≤ _
    calc w (b i) = w (exi_116 b (i + 2)) := by
          rw [half_turn_apply_1, add_two_twice]
      _ ≤ _ := Finset.le_sup (f := fun j => w (exi_116 b j)) (Finset.mem_univ _)

theorem pair_swap_blocks {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (i j : Fin 4) :
    exi_101 D (exi_116 b) i j = exi_101 D b (i + 2) (j + 2) := by
  simp only [exi_101, half_turn_apply_1]

theorem swap_blocks_derivative_norm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    f670928 D w (exi_116 b) = f670928 D w b := by
  unfold f670928
  rw [height_swap_blocks]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    show w (exi_101 D (exi_116 b) q.1 q.2) ≤ _
    rw [pair_swap_blocks]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    show w (exi_101 D b q.1 q.2) ≤ _
    calc w (exi_101 D b q.1 q.2) = w (exi_101 D (exi_116 b) (q.1 + 2) (q.2 + 2)) := by
          rw [pair_swap_blocks, add_two_twice, add_two_twice]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_116 b) q.1 q.2))
          (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem swap_blocks_pair_norm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    o153732 D w (exi_116 b) = o153732 D w b := by
  unfold o153732
  rw [height_swap_blocks, pair_swap_blocks, pair_swap_blocks, max_comm]
  rfl

theorem swap_blocks_height {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    scaled_from_cols_weight_le w (exi_116 b) = scaled_from_cols_weight_le w b := by
  unfold scaled_from_cols_weight_le
  rw [height_swap_blocks, min_comm]
  rfl

theorem swap_blocks_error {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : o097893 w (exi_116 b) = o097893 w b := by
  unfold o097893
  rw [height_swap_blocks]
  congr 2
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq
theorem dyadic_eighth_power_estimate_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hw : w 2 < 1)
    (h_loc_18809 : scaled_from_cols_weight_le w c ^ 8 ≤ o097893 w c) (hG : o153732 D w c * f670928 D w c < X) (hs : measure_regular_on D w δ c)
    (hz2 : distinguished_value_1 D w δ c = X ^ 2) : w (derivation_expression_on_quadruple_1 D c) = X := by
  have hle : ∀ j, w (c j) ≤ n746359 w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have hpos : ∀ j, 0 < w (c j) := fun j => (Valuation.pos_iff w).2 (hc j)
  have lie_103 : 0 < n746359 w c := lt_of_lt_of_le (hpos 0) (hle 0)
  have hm0 : 0 < max (w (c 0)) (w (c 1)) := lt_of_lt_of_le (hpos 0) (le_max_left _ _)
  have hmN : max (w (c 0)) (w (c 1)) ≤ n746359 w c := max_le (hle 0) (hle 1)
  have h_loc_3202 : n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      show w (c j) ≤ _
      fin_cases j <;> simp
    · exact max_le hmN (max_le (hle 2) (hle 3))
  have hem : e721402 w c < 1 := by
    by_contra hcon
    unfold measure_regular_on at hs
    rw [if_neg hcon] at hs
    obtain ⟨h1, h2, -, -⟩ := hs
    have h_loc_16460 : max (w (c 0)) (w (c 1)) = n746359 w c :=
      le_antisymm hmN (not_lt.1 fun h => hcon ((div_lt_one₀ lie_103).2 h))
    have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
      have : e721402 w (exi_116 c) = max (w (c 2)) (w (c 3)) / n746359 w c := by
        unfold e721402; rw [height_swap_blocks]; rfl
      rw [this, div_eq_one_iff_eq lie_103.ne'] at h1
      exact h1
    have h_loc_20578 : scaled_from_cols_weight_le w c = 1 := by
      unfold scaled_from_cols_weight_le; rw [h_loc_16460, h23, min_self, div_self lie_103.ne']
    rw [h_loc_20578, one_pow] at h_loc_18809
    exact absurd (lt_of_le_of_lt h_loc_18809 h2) (lt_irrefl _)
  have h_lt_1267 : max (w (c 0)) (w (c 1)) < n746359 w c := (div_lt_one₀ lie_103).1 hem
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
    · rw [h_loc_3202, max_eq_right h]
    · exfalso; rw [h_loc_3202, max_eq_left h] at h_lt_1267; exact lt_irrefl _ h_lt_1267
  have aev_102 : scaled_from_cols_weight_le w c = e721402 w c := by
    unfold scaled_from_cols_weight_le e721402; rw [h23, min_eq_left hmN]
  have h_ne_zero_364 : e721402 w c ≠ 0 := div_ne_zero hm0.ne' lie_103.ne'
  have hmem : max (w (c 0)) (w (c 1)) = e721402 w c * n746359 w c :=
    (div_mul_cancel₀ _ lie_103.ne').symm
  have h_le_5086 : w (loc_100 c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold loc_100
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have hnb : o097893 w c = e721402 w c ^ 8 := by
    apply le_antisymm
    · unfold o097893 e721402
      rw [div_pow, div_le_iff₀ (pow_pos lie_103 8), div_mul_cancel₀ _ (pow_ne_zero 8 lie_103.ne')]
      exact h_le_5086
    · rw [← aev_102]; exact h_loc_18809
  have hbe : w (loc_100 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb
    unfold o097893 e721402 at this
    rw [div_pow, div_left_inj' (pow_ne_zero 8 lie_103.ne')] at this
    exact this
  have hc3 : w (c 3) = n746359 w c := by
    by_contra h3
    have h_loc_24669 : w (c 3) < n746359 w c := lt_of_le_of_ne (hle 3) h3
    have h2 : w (c 2) = n746359 w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rw [max_eq_left h] at h23; exact h23
    have hdiff : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by unfold loc_100; linear_combination heq
    have wed_100 : w (c 2 ^ 8 - c 3 ^ 8) = n746359 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h2]
      rw [Valuation.map_pow, Valuation.map_pow, h2]
      exact pow_lt_pow_left₀ h_loc_24669 zero_le (by norm_num)
    rw [← hdiff, hbe] at wed_100
    exact absurd wed_100 (pow_lt_pow_left₀ h_lt_1267 zero_le (by norm_num)).ne
  have hsum : w (c 0 + c 1) = max (w (c 0)) (w (c 1)) := by
    have hfac : loc_100 c =
        (c 0 + c 1) * ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) := by
      unfold loc_100; ring
    have det_eq_weight_two_minor : w (c 0 ^ 2 + c 1 ^ 2) ≤ max (w (c 0)) (w (c 1)) ^ 2 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    have h_le_1065 : w (c 0 ^ 4 + c 1 ^ 4) ≤ max (w (c 0)) (w (c 1)) ^ 4 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 4
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 4
    have h_mem_588 : w ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) ≤
        max (w (c 0)) (w (c 1)) ^ 7 := by
      rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ max (w (c 0)) (w (c 1)) *
            (max (w (c 0)) (w (c 1)) ^ 2 * max (w (c 0)) (w (c 1)) ^ 4) :=
            mul_le_mul' (Valuation.map_sub w _ _) (mul_le_mul' det_eq_weight_two_minor h_le_1065)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    refine le_antisymm (Valuation.map_add w _ _) (not_lt.1 fun hlt => ?_)
    have h_lt_193 : w (loc_100 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
      rw [hfac, Valuation.map_mul]
      calc _ ≤ w (c 0 + c 1) * max (w (c 0)) (w (c 1)) ^ 7 := mul_le_mul' le_rfl h_mem_588
        _ < max (w (c 0)) (w (c 1)) * max (w (c 0)) (w (c 1)) ^ 7 :=
            mul_lt_mul_of_pos_right hlt (pow_pos hm0 7)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact absurd hbe h_lt_193.ne
  have h_ne_zero_401 : w 4 ≤ 1 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4, Valuation.map_mul]; exact mul_le_one' hw.le hw.le
  have h_lt_64 : p531163 D w c = (f670928 D w c * e721402 w c) ^ 4 := by
    unfold p531163
    rw [hnb, max_eq_left (mul_le_of_le_one_left' h_ne_zero_401),
      div_eq_iff (mul_ne_zero (pow_ne_zero _ h_ne_zero_364) (pow_ne_zero _ h_ne_zero_364))]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_le_6248 : distinguished_value_1 D w δ c = max ((o153732 D w c * f670928 D w c) ^ 2) ((f670928 D w c * e721402 w c) ^ 4) := by
    unfold distinguished_value_1
    rw [if_neg (by rw [hnb]; exact lt_irrefl _), h_lt_64, max_eq_left zero_le]
  have hX : X = (f670928 D w c * e721402 w c) ^ 2 := by
    have hlt : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
    rw [hz2] at h_le_6248
    have h4 : X ^ 2 = ((f670928 D w c * e721402 w c) ^ 2) ^ 2 := by
      rcases le_total ((o153732 D w c * f670928 D w c) ^ 2) ((f670928 D w c * e721402 w c) ^ 4) with h | h
      · calc X ^ 2 = _ := h_le_6248
          _ = (f670928 D w c * e721402 w c) ^ 4 := max_eq_right h
          _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [max_eq_left h] at h_le_6248; exact absurd h_le_6248 hlt.ne'
    rcases lt_trichotomy X ((f670928 D w c * e721402 w c) ^ 2) with h | h | h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne
    · exact h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne'
  have h_loc_1940 : 0 < f670928 D w c := by
    by_contra h
    have h0 : f670928 D w c = 0 := le_antisymm (not_lt.1 h) zero_le
    rw [h0, zero_mul, zero_pow two_ne_zero] at hX
    rw [hX] at hG
    exact not_lt.2 zero_le hG
  have hnn : o153732 D w c < f670928 D w c * e721402 w c ^ 2 := by
    refine lt_of_mul_lt_mul_right (a := f670928 D w c) ?_ zero_le
    calc o153732 D w c * f670928 D w c < X := hG
      _ = f670928 D w c * e721402 w c ^ 2 * f670928 D w c := by
        rw [hX]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hP : ∀ i j, w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hswap : ∀ i j, w (exi_101 D c j i) = w (exi_101 D c i j) := by
    intro i j; unfold exi_101; exact Valuation.map_sub_swap w _ _
  have h_lt_117 : 0 < f670928 D w c * n746359 w c ^ 2 := mul_pos h_loc_1940 (pow_pos lie_103 2)
  have h_loc_12389 := hs
  unfold measure_regular_on at h_loc_12389
  rw [if_pos hem] at h_loc_12389
  have h_lt_485 : w (exi_101 D c 0 1) < e721402 w c * f670928 D w c * n746359 w c ^ 2 :=
    (div_lt_iff₀ (pow_pos lie_103 2)).1 h_loc_12389.1
  have h_lt_105 : w (exi_101 D c 0 1) < f670928 D w c * n746359 w c ^ 2 :=
    lt_of_lt_of_le h_lt_485 (mul_le_mul' (mul_le_of_le_one_left' hem.le) le_rfl)
  have h_ne_zero_191 : w (exi_101 D c 2 3) < f670928 D w c * n746359 w c ^ 2 := by
    calc w (exi_101 D c 2 3) ≤ max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) := le_max_right _ _
      _ = o153732 D w c * n746359 w c ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 lie_103.ne')).symm
      _ < f670928 D w c * n746359 w c ^ 2 := mul_lt_mul_of_pos_right
          (lt_of_lt_of_le hnn (mul_le_of_le_one_right' (pow_le_one' hem.le 2))) (pow_pos lie_103 2)
  have hQ : max (w (exi_101 D c 3 0)) (w (exi_101 D c 3 1)) = f670928 D w c * n746359 w c ^ 2 := by
    refine le_antisymm (max_le (hP 3 0) (hP 3 1)) (not_lt.1 fun hlt => ?_)
    have h_le_6153 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h31 := lt_of_le_of_lt (le_max_right _ _) hlt
    have h_loc_4741 : ∀ k, w (exi_101 D c 3 k) < f670928 D w c * n746359 w c ^ 2 →
        w (exi_101 D c 2 k) < f670928 D w c * n746359 w c ^ 2 := by
      intro k hk
      have local_valuation_transfer_of_variable_family : c 3 * exi_101 D c 2 k = c 2 * exi_101 D c 3 k + c k * exi_101 D c 2 3 := by unfold exi_101; ring
      refine lt_of_mul_lt_mul_left (a := n746359 w c) ?_ zero_le
      calc n746359 w c * w (exi_101 D c 2 k) = w (c 3 * exi_101 D c 2 k) := by rw [Valuation.map_mul, hc3]
        _ = w (c 2 * exi_101 D c 3 k + c k * exi_101 D c 2 3) := by rw [local_valuation_transfer_of_variable_family]
        _ ≤ max (w (c 2 * exi_101 D c 3 k)) (w (c k * exi_101 D c 2 3)) :=      Valuation.map_add w _ _
        _ < n746359 w c * (f670928 D w c * n746359 w c ^ 2) := by
          rw [Valuation.map_mul, Valuation.map_mul]
          refine max_lt ?_ ?_
          · calc w (c 2) * w (exi_101 D c 3 k) ≤ n746359 w c * w (exi_101 D c 3 k) := mul_le_mul' (hle 2) le_rfl
              _ < _ := mul_lt_mul_of_pos_left hk lie_103
          · calc w (c k) * w (exi_101 D c 2 3) ≤ n746359 w c * w (exi_101 D c 2 3) := mul_le_mul' (hle k) le_rfl
              _ < _ := mul_lt_mul_of_pos_left h_ne_zero_191 lie_103
    have hii : ∀ i, w (exi_101 D c i i) < f670928 D w c * n746359 w c ^ 2 := fun i => by
      unfold exi_101; rw [sub_self, Valuation.map_zero]; exact h_lt_117
    have h_le_6587 := h_loc_4741 0 h_le_6153
    have h21 := h_loc_4741 1 h31
    have h_ne_143 : w (exi_101 D c 0 2) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact h_le_6587
    have h12 : w (exi_101 D c 1 2) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact h21
    have h_loc_5483 : w (exi_101 D c 0 3) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact h_le_6153
    have h13 : w (exi_101 D c 1 3) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact h31
    have hlo_156 : w (exi_101 D c 1 0) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact h_lt_105
    have h32 : w (exi_101 D c 3 2) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact h_ne_zero_191
    have szp_100 : ∀ i j, w (exi_101 D c i j) < f670928 D w c * n746359 w c ^ 2 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
          | exact hii _ | exact h_lt_105 | exact h_ne_143 | exact h_loc_5483 | exact hlo_156 | exact h12
          | exact h13 | exact h_le_6587 | exact h21 | exact h_ne_zero_191 | exact h_le_6153 | exact h31
          | exact h32
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
    have hsup : f670928 D w c * n746359 w c ^ 2 = w (exi_101 D c q.1 q.2) := by
      rw [← hq]; unfold f670928; exact div_mul_cancel₀ _ (pow_ne_zero 2 lie_103.ne')
    exact lt_irrefl _ (hsup ▸ szp_100 q.1 q.2)
  have he : exi_101 D c 3 0 * c 1 - exi_101 D c 3 1 * c 0 = c 3 * exi_101 D c 1 0 := by unfold exi_101; ring
  have exi_115 : w (c 3 * exi_101 D c 1 0) < max (w (c 0)) (w (c 1)) * (f670928 D w c * n746359 w c ^ 2) := by
    rw [Valuation.map_mul, hc3, hswap, hmem]
    calc n746359 w c * w (exi_101 D c 0 1) < n746359 w c * (e721402 w c * f670928 D w c * n746359 w c ^ 2) :=
          mul_lt_mul_of_pos_left h_lt_485 lie_103
      _ = e721402 w c * n746359 w c * (f670928 D w c * n746359 w c ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hlo_102 : w (exi_101 D c 3 0 + exi_101 D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
    rcases le_total (w (c 1)) (w (c 0)) with hei_103 | hei_103
    · rw [max_eq_left hei_103] at exi_115 hsum
      have hu : w (exi_101 D c 3 0) = f670928 D w c * n746359 w c ^ 2 := by
        by_contra hu
        have hu' := lt_of_le_of_ne (hP 3 0) hu
        have wed_100 : w (exi_101 D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
          rcases le_total (w (exi_101 D c 3 0)) (w (exi_101 D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact hQ
          · rw [max_eq_left h] at hQ; exact absurd hQ hu
        have h1 : w (exi_101 D c 3 0 * c 1) = w (exi_101 D c 3 1) * w (c 0) := by
          rw [show exi_101 D c 3 0 * c 1 = exi_101 D c 3 1 * c 0 + c 3 * exi_101 D c 1 0 by rw [← he]; ring]
          rw [Valuation.map_add_eq_of_lt_left, Valuation.map_mul]
          simp only [Valuation.map_mul] at exi_115 ⊢; rw [wed_100]; exact exi_115.trans_eq (mul_comm _ _)
        have h2 : w (exi_101 D c 3 0 * c 1) < w (exi_101 D c 3 1) * w (c 0) := by
          rw [Valuation.map_mul, wed_100]
          calc w (exi_101 D c 3 0) * w (c 1) ≤ w (exi_101 D c 3 0) * w (c 0) := mul_le_mul' le_rfl hei_103
            _ < f670928 D w c * n746359 w c ^ 2 * w (c 0) := mul_lt_mul_of_pos_right hu' (hpos 0)
        exact absurd h1 h2.ne
      have h3 : (exi_101 D c 3 0 + exi_101 D c 3 1) * c 0 = exi_101 D c 3 0 * (c 0 + c 1) - c 3 * exi_101 D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((exi_101 D c 3 0 + exi_101 D c 3 1) * c 0) = f670928 D w c * n746359 w c ^ 2 * w (c 0) := by
        rw [h3, Valuation.map_sub_eq_of_lt_left, Valuation.map_mul, hu, hsum]
        simp only [Valuation.map_mul] at exi_115 ⊢; rw [hu, hsum]
        exact exi_115.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 0).ne' h4
    · rw [max_eq_right hei_103] at exi_115 hsum
      have wed_100 : w (exi_101 D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
        by_contra wed_100
        have hv' := lt_of_le_of_ne (hP 3 1) wed_100
        have hu : w (exi_101 D c 3 0) = f670928 D w c * n746359 w c ^ 2 := by
          rcases le_total (w (exi_101 D c 3 0)) (w (exi_101 D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact absurd hQ wed_100
          · rw [max_eq_left h] at hQ; exact hQ
        have h1 : w (exi_101 D c 3 0 * c 1) = f670928 D w c * n746359 w c ^ 2 * w (c 1) := by
          rw [Valuation.map_mul, hu]
        have h2 : w (exi_101 D c 3 0 * c 1) < f670928 D w c * n746359 w c ^ 2 * w (c 1) := by
          rw [show exi_101 D c 3 0 * c 1 = exi_101 D c 3 1 * c 0 + c 3 * exi_101 D c 1 0 by rw [← he]; ring]
          refine lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_mul]
            calc w (exi_101 D c 3 1) * w (c 0) ≤ w (exi_101 D c 3 1) * w (c 1) := mul_le_mul' le_rfl hei_103
              _ < f670928 D w c * n746359 w c ^ 2 * w (c 1) := mul_lt_mul_of_pos_right hv' (hpos 1)
          · exact exi_115.trans_eq (mul_comm _ _)
        exact absurd h1 h2.ne
      have h3 : (exi_101 D c 3 0 + exi_101 D c 3 1) * c 1 = exi_101 D c 3 1 * (c 0 + c 1) + c 3 * exi_101 D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((exi_101 D c 3 0 + exi_101 D c 3 1) * c 1) = f670928 D w c * n746359 w c ^ 2 * w (c 1) := by
        rw [h3, Valuation.map_add_eq_of_lt_left, Valuation.map_mul, wed_100, hsum]
        simp only [Valuation.map_mul] at exi_115 ⊢; rw [wed_100, hsum]
        exact exi_115.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 1).ne' h4
  have htop : derivation_expression_on_quadruple_1 D c = (exi_101 D c 3 0 + exi_101 D c 3 1) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6 := by
    unfold derivation_expression_on_quadruple_1 exi_101; rw [map_add]; ring
  rw [htop, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, hlo_102, hsum, hc3, hX, hmem, div_eq_iff (pow_ne_zero 6 lie_103.ne')]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem eighth_root_direction_bound (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = pro_100 (algebraMap K F z) i a) (h_loc_12449 : Full_1 D S.wei_121 S.δ0 b X)
    (h_loc_18809 : scaled_from_cols_weight_le S.wei_121 b ^ 8 ≤ o097893 S.wei_121 b) (hG : o153732 D S.wei_121 b * f670928 D S.wei_121 b < X) (s : Bool)
    (hs : measure_regular_on D S.wei_121 S.δ0 (max_101 s b)) (hz2 : distinguished_value_1 D S.wei_121 S.δ0 (max_101 s b) = X ^ 2) :
    S.wei_121 (derivation_expression_on_quadruple_1 D (max_101 s b)) = X := by
  have exists_norm_reduction : S.wei_121 2 < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_3330 := (hC K F D S.wei_121 S.δ0 a (algebraMap K F z) exists_norm_reduction S.mul_vec_projection hz' ha (i, s)).1
  have h_loc_2740 := (hC K F D S.wei_121 S.δ0 a (algebraMap K F z) exists_norm_reduction S.mul_vec_projection hz' ha (i, false)).1
  subst hb
  refine dyadic_eighth_power_estimate_1 D S.wei_121 S.δ0 (max_101 s (pro_100 (algebraMap K F z) i a)) X h_loc_3330.ne
    h_loc_3330.eq exists_norm_reduction ?_ ?_ hs hz2
  · cases s
    · exact h_loc_18809
    · show scaled_from_cols_weight_le S.wei_121 (exi_116 _) ^ 8 ≤ o097893 S.wei_121 (exi_116 _)
      rw [swap_blocks_height,
        swap_blocks_error _ (pro_100 (algebraMap K F z) i a) h_loc_2740.eq]
      exact h_loc_18809
  · cases s
    · exact hG
    · show o153732 D S.wei_121 (exi_116 _) * f670928 D S.wei_121 (exi_116 _) < X
      rw [swap_blocks_pair_norm, swap_blocks_derivative_norm]
      exact hG

theorem derivation_value_of_maximal_entry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hw : w 2 < 1)
    (h3 : w (c 3) = n746359 w c) (hnb : o097893 w c = e721402 w c ^ 8) :
    w (derivation_expression_on_quadruple_1 D c) ^ 2 ≤ p531163 D w c := by
  have lie_103 : n746359 w c ≠ 0 := by rw [← h3]; exact (map_ne_zero w).2 (hc 3)
  have hc0 : w (c 0) ≠ 0 := (map_ne_zero w).2 (hc 0)
  have h_ne_zero_401 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have h_ne_zero_364 : e721402 w c ≠ 0 := by
    rw [e721402]
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hc0) (le_max_left _ _))) lie_103
  have hpos : p531163 D w c = f670928 D w c ^ 4 * e721402 w c ^ 4 := by
    rw [p531163, hnb, max_eq_left (mul_le_of_le_one_left' h_ne_zero_401)]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 h_ne_zero_364) (pow_ne_zero 8 h_ne_zero_364))]
    simp only [← pow_mul, mul_assoc, ← pow_add]
  have hS : w (c 0 + c 1) ≤ e721402 w c * n746359 w c := by
    rw [e721402, div_mul_cancel₀ _ lie_103]; exact Valuation.map_add w _ _
  have hP : w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ≤ f670928 D w c * n746359 w c ^ 2 := by
    have e : c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3) = exi_101 D c 3 0 + exi_101 D c 3 1 := by
      simp only [exi_101, map_add]; ring
    rw [e, f670928, div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
        (Finset.mem_univ (3, 0))
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
        (Finset.mem_univ (3, 1))
  have hT : w (derivation_expression_on_quadruple_1 D c) ≤ f670928 D w c ^ 2 * e721402 w c ^ 2 := by
    rw [derivation_expression_on_quadruple_1, map_div₀, map_mul, map_pow, map_pow, map_pow, h3,
      div_le_iff₀ (pow_pos (zero_lt_iff.2 lie_103) 6)]
    calc w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * w (c 0 + c 1) ^ 2
        ≤ (f670928 D w c * n746359 w c ^ 2) ^ 2 * (e721402 w c * n746359 w c) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' hP 2) (pow_le_pow_left' hS 2)
      _ = f670928 D w c ^ 2 * e721402 w c ^ 2 * n746359 w c ^ 6 := by
          simp only [mul_pow, ← pow_mul, mul_assoc]
          rw [mul_left_comm (n746359 w c ^ (2 * 2)), ← pow_add]
  rw [hpos]
  calc w (derivation_expression_on_quadruple_1 D c) ^ 2 ≤ (f670928 D w c ^ 2 * e721402 w c ^ 2) ^ 2 := pow_le_pow_left' hT 2
    _ = f670928 D w c ^ 4 * e721402 w c ^ 4 := by simp only [mul_pow, ← pow_mul]

theorem value_ext {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y)
    (ho : sum_109 x = sum_109 y) : x = y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe]
    at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem directional_value_two_1 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 ∧ S.wei_121 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have eva_108 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hs := S.small
  push_cast at hs
  refine ⟨value_ext ((Valuation.ne_zero_iff _).mpr eva_108)
    ((Valuation.ne_zero_iff _).mpr eva_108) (S.size d 2) ?_, hs⟩
  rw [S.sum_compl_eq_zero_1, h2]; exact S.const d 2

theorem tuple_max_eq_sup {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = w (c 0) ⊔ (w (c 1) ⊔ (w (c 2) ⊔ w (c 3))) := by
  rw [n746359, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]

theorem half_turn_height_invariants {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    n746359 w (exi_116 c) = n746359 w c ∧ o097893 w (exi_116 c) = o097893 w c ∧ scaled_from_cols_weight_le w (exi_116 c) = scaled_from_cols_weight_le w c := by
  have hA : n746359 w (exi_116 c) = n746359 w c := by
    rw [tuple_max_eq_sup, tuple_max_eq_sup]
    simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ac_rfl
  refine ⟨hA, ?_, ?_⟩
  · have hbe : loc_100 (exi_116 c) = loc_100 c := by
      simp only [loc_100, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -heq
    rw [o097893, o097893, hA, hbe]
  · rw [scaled_from_cols_weight_le, scaled_from_cols_weight_le, hA]
    simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, min_comm]

theorem swap_height_eq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    o097893 w (max_101 s c) = o097893 w c ∧ scaled_from_cols_weight_le w (max_101 s c) = scaled_from_cols_weight_le w c := by
  cases s
  · simp [max_101]
  · simp only [max_101, ↓reduceIte]
    exact (half_turn_height_invariants w c heq).2

theorem height_pow_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (eva_108 : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h_loc_18809 : scaled_from_cols_weight_le w b ^ 8 ≤ o097893 w b) (s : Bool)
    (hs : measure_regular_on D w δ (max_101 s b)) : e721402 w (max_101 s b) < 1 := by
  have module_condition_of_valuation_and_aut := swap_height_eq w b heq s
  have hne' : ∀ j, max_101 s b j ≠ 0 := by
    intro j; cases s
    · simpa [max_101] using eva_108 j
    · fin_cases j <;> simp [max_101, exi_116, eva_108]
  have hpos : 0 < n746359 w (max_101 s b) := by
    rw [tuple_max_eq_sup]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hne' 0))) le_sup_left
  unfold measure_regular_on at hs
  split_ifs at hs with h
  · exact h
  · exfalso
    obtain ⟨h1, h2, -, -⟩ := hs
    have hA := (half_turn_height_invariants w (max_101 s b) (by
      cases s
      · simpa [max_101] using heq
      · simp only [max_101, ↓reduceIte, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination -heq)).1
    rw [not_lt, e721402, le_div_iff₀ hpos, one_mul] at h
    rw [e721402, hA, div_eq_one_iff_eq hpos.ne'] at h1
    simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have aev_102 : 1 ≤ scaled_from_cols_weight_le w (max_101 s b) := by
      rw [scaled_from_cols_weight_le, le_div_iff₀ hpos, one_mul]
      exact le_min h h1.ge
    rw [module_condition_of_valuation_and_aut.1, module_condition_of_valuation_and_aut.2] at *
    have := one_le_pow₀ (n := 8) aev_102
    exact absurd (lt_of_lt_of_le h2 (this.trans h_loc_18809)) (lt_irrefl _)

theorem generic_relations_transform_1 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (i : Fin 3) :
    Com_101 D (pro_100 (algebraMap K F z) i a) := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hs := S.small
  push_cast at hs
  have := (hC K F D S.wei_121 S.δ0 a (algebraMap K F z) hs S.mul_vec_projection hz' ha (i, false)).1
  simpa [exi_103, max_101] using this

theorem eighth_root_coordinate_relation (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : Com_101 D a) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = pro_100 (algebraMap K F z) i a) (h_loc_18809 : scaled_from_cols_weight_le S.wei_121 b ^ 8 ≤ o097893 S.wei_121 b) (s : Bool)
    (hs : measure_regular_on D S.wei_121 S.δ0 (max_101 s b)) (d : S.Dir) :
    e721402 S.wei_121 (max_101 s b) < 1 ∧ measure_regular_on D (S.w d) (S.δ d) (max_101 s b) := by
  subst hb
  have hme_100 := generic_relations_transform_1 hC S a z hz ha i
  have hem := height_pow_comparison D S.wei_121 S.δ0 _ hme_100.ne hme_100.eq h_loc_18809 s hs
  obtain ⟨-, s', hs', -, -, himp⟩ := generic_tuple_transform_condition hC hT S a z hz ha i s hs d
  obtain rfl := himp hem
  exact ⟨hem, hs'⟩

theorem generic_eighth_root_estimate (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = pro_100 (algebraMap K F z) i a) (h_loc_18809 : scaled_from_cols_weight_le S.wei_121 b ^ 8 ≤ o097893 S.wei_121 b) (s : Bool)
    (hs : measure_regular_on D S.wei_121 S.δ0 (max_101 s b)) (d : S.Dir) (h_loc_14014 : o097893 (S.w d) b < scaled_from_cols_weight_le (S.w d) b ^ 8) :
    distinguished_value_1 D (S.w d) (S.δ d) (max_101 s b) ≤ X ^ 2 ∧ o097893 (S.w d) (max_101 s b) < e721402 (S.w d) (max_101 s b) ^ 8 ∧
      S.w d (valuation_center_1 D (S.δ d) (max_101 s b)) ≤ X := by
  have h_loc_1568 := (eighth_root_coordinate_relation hC hT S a z hz ha i b hb h_loc_18809 s hs d).2
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hme_100 := generic_relations_transform_1 hC S a z hz ha i
  rw [← hb] at hme_100
  have hch := (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) ((directional_value_two_1 S d).1 ▸
    (directional_value_two_1 S d).2) (S.ap d) hz' ha (i, s)).2
  have h_loc_9530 : exi_103 a (algebraMap K F z) (i, s) = max_101 s b := by simp [exi_103, hb]
  rw [h_loc_9530] at hch
  have hz2 : distinguished_value_1 D (S.w d) (S.δ d) (max_101 s b) ≤ X ^ 2 := (hch h_loc_1568).1 ▸ htop.1.2.2.2 d
  have module_condition_of_valuation_and_aut := swap_height_eq (S.w d) b hme_100.eq s
  have hlt : o097893 (S.w d) (max_101 s b) < e721402 (S.w d) (max_101 s b) ^ 8 := by
    rw [module_condition_of_valuation_and_aut.1]
    refine lt_of_lt_of_le h_loc_14014 ?_
    rw [← module_condition_of_valuation_and_aut.2]
    refine pow_le_pow_left₀ zero_le ?_ 8
    rw [scaled_from_cols_weight_le, e721402]
    exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le
  refine ⟨hz2, hlt, ?_⟩
  have has_independent_restrictions : S.w d (valuation_center_1 D (S.δ d) (max_101 s b)) ^ 2 ≤ distinguished_value_1 D (S.w d) (S.δ d) (max_101 s b) := by
    rw [distinguished_value_1, ite_eq_left hlt]
    exact le_max_right _ _
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le (has_independent_restrictions.trans hz2)

theorem lt_of_real_coordinate_lt_or_zero {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ eta_100 x < eta_100 y) : x < y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_lt_iff.mpr hy
  rcases h with h | h
  · exact absurd h hx
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd x),
    ← toLex_ofLex (Multiplicative.toAdd y), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem weight_mono {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  by_contra hc
  exact absurd h (not_le.mpr (lt_of_real_coordinate_lt_or_zero hx (Or.inr (not_le.mp hc))))

theorem real_coordinate_mul_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem order_mul_14 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem ratio_close_of_pow_sub_lt {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) (exists_norm_reduction : w 2 < 1)
    (h : w (c 0 ^ 8 - c 1 ^ 8) < max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) ∧ w (c 0 / c 1 - 1) < 1 := by
  have heq : w (c 0) = w (c 1) := by
    by_contra eva_108
    rcases lt_or_gt_of_ne eva_108 with hl | hl
    · have : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_right this, w.map_pow, max_eq_right hl.le] at h
      exact lt_irrefl _ h
    · have : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_left this, w.map_pow, max_eq_left hl.le] at h
      exact lt_irrefl _ h
  refine ⟨heq, ?_⟩
  have hc1 : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h1)
  set A := c 0 / c 1 with h_arg_14139
  have hA : w A = 1 := by rw [h_arg_14139, w.map_div, heq, div_self hc1.ne']
  have h_loc_20418 : w (A ^ 8 - 1) < 1 := by
    have : A ^ 8 - 1 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
      rw [h_arg_14139]; field_simp
    rw [this, w.map_div, w.map_pow, div_lt_one₀ (pow_pos hc1 8)]
    rwa [heq, max_self] at h
  by_contra hn
  have hu : w (A - 1) = 1 :=
    le_antisymm (w.map_sub_le hA.le w.map_one.le) (not_lt.mp hn)
  have step : ∀ x : F, w x = 1 → w (x + 2) = 1 := fun x hx => by
    rw [w.map_add_eq_of_lt_left (hx ▸ exists_norm_reduction)]; exact hx
  have e1 : w (A + 1) = 1 := by
    have := step _ hu; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, w.map_mul, hu, e1, one_mul]
  have spe_100 : w (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, w.map_mul, e2, this, one_mul]
  have finite_prime_condition_of_max_valuation_diff : w (A ^ 8 - 1) = 1 := by
    have := step _ spe_100
    rw [show A ^ 4 - 1 + 2 = A ^ 4 + 1 by ring] at this
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, w.map_mul, spe_100, this, one_mul]
  exact absurd h_loc_20418 (by rw [finite_prime_condition_of_max_valuation_diff]; exact lt_irrefl _)

theorem error_and_height_eq_scale {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (hem : e721402 w c < 1) (h_loc_18809 : scaled_from_cols_weight_le w c ^ 8 ≤ o097893 w c) :
    o097893 w c = e721402 w c ^ 8 ∧ scaled_from_cols_weight_le w c = e721402 w c := by
  have hpos : 0 < n746359 w c := by
    rw [tuple_max_eq_sup]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < n746359 w c := by rwa [e721402, div_lt_one₀ hpos] at hem
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    have e := tuple_max_eq_sup w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have aev_102 : scaled_from_cols_weight_le w c = e721402 w c := by rw [scaled_from_cols_weight_le, e721402, h23, min_eq_left hm.le]
  refine ⟨le_antisymm ?_ (aev_102 ▸ h_loc_18809), aev_102⟩
  rw [o097893, e721402, div_pow]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine (w.map_sub _ _).trans ?_
  rw [w.map_pow, w.map_pow]
  exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

theorem pair_norm_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h_ne_zero_401 : w 4 ≤ 1) (h0 : c 0 ≠ 0)
    (hnb : o097893 w c = e721402 w c ^ 8) (hG : o153732 D w c * f670928 D w c < X)
    (hz2 : distinguished_value_1 D w δ c = X ^ 2) : X = f670928 D w c ^ 2 * e721402 w c ^ 2 := by
  have hpos : 0 < n746359 w c := by
    rw [tuple_max_eq_sup]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have h_ne_zero_364 : e721402 w c ≠ 0 := by
    rw [e721402]
    refine div_ne_zero ?_ hpos.ne'
    exact ((lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0))
      (le_max_left _ _))).ne'
  have h_le_8669 : max (o097893 w c) (w 4 * e721402 w c ^ 8) = e721402 w c ^ 8 := by
    rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le h_ne_zero_401)
  have hp : p531163 D w c = (f670928 D w c ^ 2 * e721402 w c ^ 2) ^ 2 := by
    rw [p531163, h_le_8669, hnb]
    field_simp
  have hz : distinguished_value_1 D w δ c = max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c) := by
    rw [distinguished_value_1, ite_eq_right_iff.mpr (fun h => absurd h (by rw [hnb]; exact lt_irrefl _))]
    exact max_eq_left zero_le
  rw [hz] at hz2
  have hlt : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
  rcases le_total ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c) with hl | hl
  · rw [max_eq_right hl, hp] at hz2
    exact (le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.ge)).symm
  · rw [max_eq_left hl] at hz2
    exact absurd hz2 hlt.ne

theorem swap_derivative_invariants {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    o153732 D w (max_101 s c) = o153732 D w c ∧ f670928 D w (max_101 s c) = f670928 D w c := by
  cases s
  · simp [max_101]
  simp only [max_101, ↓reduceIte]
  have hA := (half_turn_height_invariants w c heq).1
  have hτ : ∀ i, exi_116 c i = c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  have hτ' : ∀ i, c i = exi_116 c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [o153732, o153732, hA]
    simp only [exi_101, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [max_comm]
  · rw [f670928, f670928, hA]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun q _ => ?_
      have : exi_101 D (exi_116 c) q.1 q.2 = exi_101 D c (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [exi_101, hτ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))
    · refine Finset.sup_le fun q _ => ?_
      have : exi_101 D c q.1 q.2 = exi_101 D (exi_116 c) (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [exi_101]; rw [hτ' q.1, hτ' q.2]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_116 c) q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))

theorem generic_eighth_root_comparison (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = pro_100 (algebraMap K F z) i a) (h_loc_18809 : scaled_from_cols_weight_le S.wei_121 b ^ 8 ≤ o097893 S.wei_121 b)
    (hG : o153732 D S.wei_121 b * f670928 D S.wei_121 b < X) (s : Bool) (hs : measure_regular_on D S.wei_121 S.δ0 (max_101 s b))
    (hz2 : distinguished_value_1 D S.wei_121 S.δ0 (max_101 s b) = X ^ 2) (d : S.Dir)
    (h_loc_14014 : o097893 (S.w d) b < scaled_from_cols_weight_le (S.w d) b ^ 8) :
    (∀ j, max_101 s b j ≠ 0) ∧ e721402 S.wei_121 (max_101 s b) < 1 ∧ o097893 S.wei_121 (max_101 s b) = e721402 S.wei_121 (max_101 s b) ^ 8 ∧
      X = f670928 D S.wei_121 (max_101 s b) ^ 2 * e721402 S.wei_121 (max_101 s b) ^ 2 ∧
      measure_regular_on D (S.w d) (S.δ d) (max_101 s b) ∧ distinguished_value_1 D (S.w d) (S.δ d) (max_101 s b) ≤ X ^ 2 ∧
      S.w d (valuation_center_1 D (S.δ d) (max_101 s b)) ≤ X ∧
      S.w d (max_101 s b 0) = S.w d (max_101 s b 1) ∧
      S.w d (max_101 s b 0 / max_101 s b 1 - 1) < 1 := by
  have hme_100 := generic_relations_transform_1 hC S a z hz ha i
  rw [← hb] at hme_100
  have eva_108 : ∀ j, max_101 s b j ≠ 0 := by
    intro j; cases s
    · simpa [max_101] using hme_100.ne j
    · fin_cases j <;> simp [max_101, exi_116, hme_100.ne]
  obtain ⟨hem, h_loc_1568⟩ := eighth_root_coordinate_relation hC hT S a z hz ha i b hb h_loc_18809 s hs d
  have module_condition_of_valuation_and_aut := swap_height_eq S.wei_121 b hme_100.eq s
  have hne' := swap_derivative_invariants D S.wei_121 b hme_100.eq s
  have h_le_57 : scaled_from_cols_weight_le S.wei_121 (max_101 s b) ^ 8 ≤ o097893 S.wei_121 (max_101 s b) := by rwa [module_condition_of_valuation_and_aut.1, module_condition_of_valuation_and_aut.2]
  have hnb := (error_and_height_eq_scale S.wei_121 (max_101 s b) (eva_108 0) hem h_le_57).1
  have exists_norm_reduction := S.small
  push_cast at exists_norm_reduction
  have h_ne_zero_401 : S.wei_121 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.wei_121.map_mul]
    exact mul_le_one' exists_norm_reduction.le exists_norm_reduction.le
  have hX := pair_norm_product_bound D S.wei_121 S.δ0 (max_101 s b) X h_ne_zero_401 (eva_108 0) hnb
    (by rwa [hne'.1, hne'.2]) hz2
  obtain ⟨h_arg_7191, hlt, h_loc_9086⟩ :=
    generic_eighth_root_estimate hC hT S a z X hz ha htop i b hb h_loc_18809 s hs d h_loc_14014
  have hpos : 0 < n746359 (S.w d) (max_101 s b) := by
    rw [tuple_max_eq_sup]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (eva_108 0))) le_sup_left
  have hlt' : S.w d (max_101 s b 0 ^ 8 - max_101 s b 1 ^ 8) <
      max (S.w d (max_101 s b 0)) (S.w d (max_101 s b 1)) ^ 8 := by
    rw [o097893, e721402, div_pow, div_lt_div_iff_of_pos_right (pow_pos hpos 8)] at hlt
    exact hlt
  have h_loc_13709 : S.w d 2 < 1 := (directional_value_two_1 S d).1 ▸ exists_norm_reduction
  obtain ⟨hei_103, hA⟩ := ratio_close_of_pow_sub_lt (S.w d) (max_101 s b) (eva_108 1) h_loc_13709 hlt'
  exact ⟨eva_108, hem, hnb, hX, h_loc_1568, h_arg_7191, h_loc_9086, hei_103, hA⟩

theorem power_rule_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    push_cast at hm
    have key : δ (h ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [← pow_succ']
      push_cast
      ring
    rw [key]
    apply Valuation.map_add_le
    · exact hm.trans_eq (by rw [map_pow, pow_succ' (w h) (n + 1)])
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := by gcongr
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1)]; exact mul_left_comm _ _ _

theorem eighth_power_mul_leibniz_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (h u : F) :
    w (δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h) ≤ w 2 * (w h ^ 8 * w u) := by
  have h_loc_9582 : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
    have := power_rule_error_le w δ hap h 7
    norm_num at this
    exact this
  have hm := hap.mul (h ^ 8) u
  push_cast at hm
  have key : δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h =
      (δ (h ^ 8 * u) - h ^ 8 * δ u - u * δ (h ^ 8)) + u * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
    ring
  rw [key]
  apply Valuation.map_add_le
  · exact hm.trans_eq (by rw [map_pow])
  · rw [map_mul]
    calc w u * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w u * (w 2 * w h ^ 8) := by gcongr
      _ = w 2 * (w h ^ 8 * w u) := by rw [mul_left_comm, mul_comm (w u)]

theorem eighth_power_chain_identity {F : Type} [Field F] (h A is_homogeneous_det_1 dA sh coordinate_row_pairing exists_injective_matrix_extension E : F) (hh : h ≠ 0)
    (hu : A ^ 8 - 1 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * (A ^ 8 - 1) * (is_homogeneous_det_1 / h) *
        (((E + h ^ 8 * exists_injective_matrix_extension + 8 * h ^ 7 * (A ^ 8 - 1) * sh) * is_homogeneous_det_1 -
          sh * (8 * h ^ 7 * (A ^ 8 - 1) * is_homogeneous_det_1 + h ^ 8 * (8 * A ^ 7 * dA))) /
          (h ^ 8 * (A ^ 8 - 1) * h)) / 2 -
      h ^ 4 * (is_homogeneous_det_1 / h) ^ 2 * (A ^ 4 - 1) -
      h ^ 4 * (is_homogeneous_det_1 / h) * A ^ 8 * 4 * ((coordinate_row_pairing * is_homogeneous_det_1 - sh * dA) / (A * h)) =
      h ^ 4 * (is_homogeneous_det_1 / h) ^ 2 * ((exists_injective_matrix_extension / 2 - 4 * A ^ 7 * coordinate_row_pairing - (A ^ 4 - 1)) + E / (2 * h ^ 8)) := by
  field_simp
  ring

theorem dyadic_fiber_estimate (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hbe : loc_100 c ≠ 0)
    (hA : w (c 0 / c 1 - 1) < 1) :
    w (valuation_center_1 D δ c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
        (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (w (2 * ((c 0 / c 1) ^ 2 - 1))) (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    apply two_ne_zero (α := K)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h0
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hrel := (hR K F w δ hw hap).2 (c 0 / c 1) hA
  have hKA := eighth_power_mul_leibniz_error w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have log_height_linear_family : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hu0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := by
    intro h0
    apply hbe
    have h1 : c 0 ^ 8 = c 1 ^ 8 := by
      have := h0
      rw [div_pow, sub_eq_zero, div_eq_one_iff_eq (pow_ne_zero _ (hc 1))] at this
      exact this
    simp [loc_100, h1]
  have h_loc_3933 : loc_100 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    simp only [loc_100]
    field_simp
  have hla : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    simp only [lam, exi_101, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have h_loc_14607 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have h_loc_2606 : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) +
        (c 1 / c 3) ^ 8 * (8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) := by
    rw [Derivation.leibniz, h_loc_14607, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  have h_loc_9086 : valuation_center_1 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) / 2 := by
    rw [valuation_center_1, ← h_loc_3933]
    generalize symbol D δ (loc_100 c / c 3 ^ 8) (c 1 / c 3) = S
    generalize lam D c = L
    simp only [loc_100]
    field_simp
  have hsym : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by ring
  have key := eighth_power_chain_identity (c 1 / c 3) (c 0 / c 1) (D (c 1 / c 3)) (D (c 0 / c 1))
    (δ (c 1 / c 3)) (δ (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1))
    (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) log_height_linear_family hu0 h2
  rw [← hsym, ← h_loc_2606, ← hla] at key
  rw [h_loc_9086]
  simp only [symbol] at key ⊢
  rw [key, Valuation.map_mul]
  gcongr
  apply Valuation.map_add_le _ hrel
  rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
  have hpos : 0 < w 2 * w (c 1 / c 3) ^ 8 := by
    apply mul_pos
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
    · exact pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr log_height_linear_family)) 8
  rw [div_le_iff₀ hpos]
  calc _ ≤ w 2 * (w (c 1 / c 3) ^ 8 * w ((c 0 / c 1) ^ 8 - 1)) := hKA
    _ = w ((c 0 / c 1) ^ 8 - 1) * (w 2 * w (c 1 / c 3) ^ 8) := by ac_rfl
    _ ≤ _ := by
      gcongr
      exact le_max_of_le_right (le_max_right _ _)

theorem derivation_div {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hy : y ≠ 0) : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem minor_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    row_100 D c (δ ∘ c) 2 = δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1)) +
      δ (c 1) * (c 3 * D (c 0) - c 0 * D (c 3)) + δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  simp only [row_100, Matrix.det_fin_three, Matrix.of_apply, h0, h1, h2, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem symbol_minor_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + m768693 D δ c 2 / (c 0 * c 1 * c 3) =
      4 * ((δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 0 / c 1) / (c 0 / c 1)) -
        (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / c 0 *
          (D (c 1 / c 3) / (c 1 / c 3))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h3, m768693, minor_expansion, symbol,
    derivation_div D _ _ h1, derivation_div D _ _ h3]
  field_simp
  ring

theorem symbol_minor_error_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + m768693 D δ c 2 / (c 0 * c 1 * c 3)) ≤
      w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have pos : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc j))
  have e1 := hap.mul (c 0 / c 1) (c 1)
  have e2 := hap.mul (c 1 / c 3) (c 3)
  rw [← map_mul, div_mul_cancel₀ _ h1] at e1
  rw [← map_mul, div_mul_cancel₀ _ h3] at e2
  rw [symbol_minor_identity D δ c hc, map_mul]
  have valuation_eight_eq_mul : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  rw [valuation_eight_eq_mul, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_div₀]
    have : w (δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / w (c 1) ≤ w 2 :=
      (div_le_iff₀ (pos 1)).mpr (by rw [div_mul_cancel₀ _ h3]; exact e2)
    exact mul_le_mul' this (le_max_right _ _)
  · rw [map_mul, map_div₀]
    have : w (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / w (c 0) ≤ w 2 :=
      (div_le_iff₀ (pos 0)).mpr (by rw [div_mul_cancel₀ _ h1]; exact e1)
    exact mul_le_mul' this (le_max_left _ _)

theorem symbol_difference_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g)
    (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ' A h - symbol D δ A h) ≤ w 2 * max (w (D h / h)) (w (D A / A)) := by
  have h_lt_62 : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hA
  have h_loc_7383 : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have key : symbol D δ' A h - symbol D δ A h =
      (δ' A - δ A - φ * D A) / A * (D h / h) - (δ' h - δ h - φ * D h) / h * (D A / A) := by
    simp only [symbol]
    field_simp
    ring
  have h_mem_1801 : w ((δ' A - δ A - φ * D A) / A) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' A - δ A - φ * D A) * (w A)⁻¹ ≤ w 2 * w A * (w A)⁻¹ :=
          mul_le_mul_left (hφ A) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ h_lt_62]
  have h_le_7546 : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' h - δ h - φ * D h) * (w h)⁻¹ ≤ w 2 * w h * (w h)⁻¹ :=
          mul_le_mul_left (hφ h) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ h_loc_7383]
  rw [key]
  apply Valuation.map_sub_le
  · rw [map_mul]
    exact le_trans (mul_le_mul_left h_mem_1801 _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left h_le_7546 _) (mul_le_mul_right (le_max_right _ _) _)

theorem eighth_power_sum_sub_lt {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (N : Γ)
    (hx : w x < N) (hy : w y < N) (hz : w z < N) : w (x ^ 8 + y ^ 8 - z ^ 8) < N ^ 8 := by
  have p : ∀ t : F, w t < N → w (t ^ 8) < N ^ 8 := fun t ht => by
    rw [w.map_pow]; exact pow_lt_pow_left₀ ht zero_le (by norm_num)
  exact lt_of_le_of_lt (w.map_sub _ _)
    (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt (p x hx) (p y hy))) (p z hz))

theorem last_pair_maximal_of_scale_lt_one {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : e721402 w c < 1) :
    w (c 3) = n746359 w c ∧ w (c 2) = n746359 w c := by
  have hpos : 0 < n746359 w c := by
    rw [tuple_max_eq_sup]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 0))) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < n746359 w c := by rwa [e721402, div_lt_one₀ hpos] at hem
  have h0 : w (c 0) < n746359 w c := lt_of_le_of_lt (le_max_left _ _) hm
  have h1 : w (c 1) < n746359 w c := lt_of_le_of_lt (le_max_right _ _) hm
  have hle : ∀ j, w (c j) ≤ n746359 w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    have e := tuple_max_eq_sup w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have h3 : w (c 3) = n746359 w c := by
    by_contra eva_108
    have h_loc_3647 : w (c 3) < n746359 w c := lt_of_le_of_ne (hle 3) eva_108
    have h2 : w (c 2) = n746359 w c := by
      rcases le_total (w (c 2)) (w (c 3)) with hl | hl
      · rw [max_eq_right hl] at h23; exact absurd h23 eva_108
      · rwa [max_eq_left hl] at h23
    have e : c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 := by linear_combination -heq
    have := eighth_power_sum_sub_lt w (c 0) (c 3) (c 1) _ h0 h_loc_3647 h1
    rw [← e, w.map_pow, h2] at this
    exact lt_irrefl _ this
  refine ⟨h3, ?_⟩
  by_contra eva_108
  have h_loc_3173 : w (c 2) < n746359 w c := lt_of_le_of_ne (hle 2) eva_108
  have e : c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 - c 0 ^ 8 := by linear_combination heq
  have := eighth_power_sum_sub_lt w (c 1) (c 2) (c 0) _ h1 h_loc_3173 h0
  rw [← e, w.map_pow, h3] at this
  exact lt_irrefl _ this

theorem equal_value_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : e721402 w c < 1) (hei_103 : w (c 0) = w (c 1))
    (hpn : exists_factorial_unit_bound D w c < e721402 w c * f670928 D w c) (hnn : o153732 D w c < f670928 D w c * e721402 w c ^ 2) :
    w (c 3) = n746359 w c ∧ w (c 2) = n746359 w c ∧ w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2 := by
  obtain ⟨h3, h2⟩ := last_pair_maximal_of_scale_lt_one w c hc heq hem
  refine ⟨h3, h2, ?_⟩
  have hpos : 0 < n746359 w c := by
    rw [← h3]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 3))
  have hM : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 1))
  obtain ⟨P, hP⟩ : ∃ P, Finset.univ.sup (fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) = P :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, n746359 w c = N := ⟨_, rfl⟩
  have hn2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (hN ▸ hpos.ne')
  have h_loc_3235 : e721402 w c * N = w (c 1) := by
    rw [e721402, hei_103, max_self, hN, div_mul_cancel₀ _ (hN ▸ hpos.ne')]
  have h_loc_15919 : exists_factorial_unit_bound D w c * N ^ 2 = w (exi_101 D c 0 1) := by rw [exists_factorial_unit_bound, hN, div_mul_cancel₀ _ hn2]
  have hnn' : o153732 D w c * N ^ 2 = max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) := by
    rw [o153732, hN, div_mul_cancel₀ _ hn2]
  have h_le_3187 : f670928 D w c * N ^ 2 = P := by rw [f670928, hP, hN, div_mul_cancel₀ _ hn2]
  rw [hN, h_le_3187]
  rw [hN] at hpos h3 h2
  have hle : w (exi_101 D c 1 3) ≤ P :=
    hP ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (1, 3))
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h_lt_117 : 0 < P := lt_of_le_of_lt zero_le hlt
  have hMN : w (c 1) ≤ N := by
    rw [← h_loc_3235]; exact mul_le_of_le_one_left zero_le hem.le
  have hQ : o153732 D w c * N ^ 2 < P := by
    rw [← h_le_3187]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hnn (pow_pos hpos 2)) ?_
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hem.le)
  have extract_matrix_block : w (exi_101 D c 0 1) < P := lt_of_le_of_lt (hnn' ▸ le_max_left _ _) hQ
  have analytic_index_matrix : w (exi_101 D c 2 3) < P := lt_of_le_of_lt (hnn' ▸ le_max_right _ _) hQ
  have h_lt_585 : w (c 1) * w (exi_101 D c 2 3) < N * P :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le) (mul_lt_mul_of_pos_left analytic_index_matrix hpos)
  have h_lt_1017 : w (exi_101 D c 0 3) < P := by
    have e : c 1 * exi_101 D c 0 3 = c 3 * exi_101 D c 0 1 + c 0 * exi_101 D c 1 3 := by simp only [exi_101]; ring
    have h := w.map_add (c 3 * exi_101 D c 0 1) (c 0 * exi_101 D c 1 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, hei_103] at h
    have shifted_commutator_sandwich_eq_zero : N * w (exi_101 D c 0 1) < w (c 1) * P := by
      rw [← h_loc_15919, ← h_loc_3235, ← h_le_3187]
      have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpn (pow_pos hpos 2)) hpos
      refine lt_of_lt_of_eq this ?_
      ac_rfl
    have mul_106 : w (c 1) * w (exi_101 D c 1 3) < w (c 1) * P := mul_lt_mul_of_pos_left hlt hM
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h (max_lt shifted_commutator_sandwich_eq_zero mul_106)) zero_le
  have ad_mul_vec_eq_zero_2 : w (exi_101 D c 1 2) < P := by
    have e : c 3 * exi_101 D c 1 2 = c 2 * exi_101 D c 1 3 - c 1 * exi_101 D c 2 3 := by simp only [exi_101]; ring
    have h := w.map_sub (c 2 * exi_101 D c 1 3) (c 1 * exi_101 D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left hlt hpos) h_lt_585)) zero_le
  have h_lt_1223 : w (exi_101 D c 0 2) < P := by
    have e : c 3 * exi_101 D c 0 2 = c 2 * exi_101 D c 0 3 - c 0 * exi_101 D c 2 3 := by simp only [exi_101]; ring
    have h := w.map_sub (c 2 * exi_101 D c 0 3) (c 0 * exi_101 D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2, hei_103] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left h_lt_1017 hpos) h_lt_585)) zero_le
  have hd : ∀ i, w (exi_101 D c i i) < P := fun i => by
    simp only [exi_101, sub_self, map_zero]; exact h_lt_117
  have hs : ∀ i j, w (exi_101 D c i j) < P → w (exi_101 D c j i) < P := fun i j h => by
    rwa [show exi_101 D c j i = -exi_101 D c i j by simp only [exi_101]; ring, w.map_neg]
  have szp_100 : ∀ i j : Fin 4, w (exi_101 D c i j) < P := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hd _ | exact extract_matrix_block | exact h_lt_1223 | exact h_lt_1017 | exact ad_mul_vec_eq_zero_2 | exact hlt | exact analytic_index_matrix
      | exact hs 0 1 extract_matrix_block | exact hs 0 2 h_lt_1223 | exact hs 0 3 h_lt_1017 | exact hs 1 2 ad_mul_vec_eq_zero_2
      | exact hs 1 3 hlt | exact hs 2 3 analytic_index_matrix
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
  rw [hP] at hq
  exact lt_irrefl P (hq ▸ szp_100 q.1 q.2)

theorem inverse_derivative_identity {F : Type} [Field F] (h u la A ana_102 h_arg_12108 h_arg_12292 h_arg_2014 E : F)
    (hh : h ≠ 0) (hu : u ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * u / 2 * (-la) * ((h_arg_12108 * (-h⁻¹ ^ 2 * (la * h)) - h_arg_2014 * (8 * A ^ 7 * ana_102)) / (u * h⁻¹)) -
        h ^ 4 * u / 2 * la * (((E + h ^ 8 * h_arg_12108 + 8 * h ^ 7 * u * h_arg_12292) * (la * h) -
          h_arg_12292 * (h ^ 8 * (8 * A ^ 7 * ana_102) + 8 * h ^ 7 * u * (la * h))) / (h ^ 8 * u * h)) =
      h ^ 4 * la * A ^ 7 * ana_102 * (4 * (h * h_arg_2014 + h⁻¹ * h_arg_12292)) -
        h ^ 4 * la ^ 2 * u * (E / (2 * h ^ 8 * u)) := by
  field_simp
  ring

theorem inverse_rule_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (h : F) (hh : h ≠ 0) :
    w (h * δ h⁻¹ + h⁻¹ * δ h) ≤ w 2 := by
  have m1 := hap.mul h h⁻¹
  have m0 := hap.mul 1 1
  have hu : w h * w h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hh, map_one]
  rw [hu, mul_one, mul_inv_cancel₀ hh] at m1
  simp only [one_mul, mul_one, map_one] at m0
  simp only [Nat.cast_ofNat] at m0 m1
  have h1 : w (δ 1) ≤ w 2 := by
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m0
  rw [show h * δ h⁻¹ + h⁻¹ * δ h = δ 1 - (δ 1 - h * δ h⁻¹ - h⁻¹ * δ h) by ring]
  exact (Valuation.map_sub w _ _).trans (max_le h1 m1)

theorem center_value_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    w (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c) ≤
      max (w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)))
        (w 8 * w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1))) := by
  by_cases h2 : (2 : F) = 0
  · have h0 : ∀ b, valuation_center_1 D δ b = 0 := fun b => by simp [valuation_center_1, h2]
    rw [h0, h0, sub_self, map_zero]
    exact zero_le
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have h_loc_12263 : loc_100 (exi_116 c) = loc_100 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -heq
  have h_le_1116 : lam D (exi_116 c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    ring
  by_cases hu : ((c 0 / c 1) ^ 8 - 1) = 0
  · have hbe : loc_100 c = 0 := by
      have e : loc_100 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [loc_100]
        field_simp
      rw [e, hu, mul_zero]
    have h0 : ∀ b, loc_100 b = 0 → valuation_center_1 D δ b = 0 := fun b hb => by simp [valuation_center_1, hb]
    rw [h0 _ (h_loc_12263 ▸ hbe), h0 _ hbe, sub_self, map_zero]
    exact zero_le
  have log_height_linear_family : (c 1 / c 3) ≠ 0 := div_ne_zero hc1 hc3
  have hbe : loc_100 c / (2 * c 1 ^ 4 * c 3 ^ 4) = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 := by
    rw [loc_100]
    field_simp
    try ring
  have h_loc_12445 : loc_100 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [loc_100]
    field_simp
    try ring
  have h_loc_4416 : loc_100 c / c 1 ^ 8 = ((c 0 / c 1) ^ 8 - 1) := by
    rw [loc_100]
    field_simp
  have e1 : valuation_center_1 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) := by
    rw [valuation_center_1, h_loc_12445, ← hbe]
    ring
  have e2 : valuation_center_1 D δ (exi_116 c) =
      (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * (-lam D c) *
        symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)⁻¹ := by
    rw [valuation_center_1, h_loc_12263, h_le_1116]
    show loc_100 c * -lam D c * symbol D δ (loc_100 c / c 1 ^ 8) (c 3 / c 1) / (2 * c 3 ^ 4 * c 1 ^ 4) = _
    rw [h_loc_4416, show c 3 / c 1 = (c 1 / c 3)⁻¹ by rw [inv_div], ← hbe]
    ring
  have h_loc_17854 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    rw [Derivation.leibniz_div]
    simp only [lam, exi_101, smul_eq_mul]
    field_simp
    try ring
  have h_loc_5362 : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (c 1 / c 3) ^ 8 * D ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have h_loc_14607 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have hKA := eighth_power_mul_leibniz_error w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  obtain ⟨E, h_loc_18443⟩ : ∃ E, E = δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := ⟨_, rfl⟩
  rw [← h_loc_18443] at hKA
  have hδ : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) = E +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by
    rw [h_loc_18443]
    ring
  have key := inverse_derivative_identity (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1) (lam D c) (c 0 / c 1)
    (D (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1)) (δ (c 1 / c 3))
    (δ (c 1 / c 3)⁻¹) E log_height_linear_family hu h2
  have hdiff : valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c =
      (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) *
          (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) -
        (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1) *
          (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) := by
    rw [e1, e2, ← key]
    simp only [symbol, Derivation.leibniz_inv, h_loc_5362, h_loc_14607, h_loc_17854, hδ, smul_eq_mul]
    try ring
  have hy := inverse_rule_error_le w δ hap (c 1 / c 3) log_height_linear_family
  have hE : w (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) ≤ 1 := by
    have int_109 : w (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) ≠ 0 :=
      (Valuation.ne_zero_iff w).mpr (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 8 log_height_linear_family)) hu)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr int_109)]
    simpa [map_mul, map_pow, mul_assoc] using hKA
  rw [hdiff, max_comm]
  refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_)
  · have h4 : w (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) ≤ w 8 := by
      rw [map_mul, show (8 : F) = 4 * 2 by norm_num, map_mul]
      exact mul_le_mul_right hy _
    rw [map_mul, mul_comm (w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)))]
    exact mul_le_mul_left h4 _
  · rw [map_mul]
    calc _ ≤ w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)) * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _

theorem eighth_power_balance_estimate_1 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_loc_24386 : X ≠ 0)
    (hem : e721402 S.wei_121 c < 1) (hnb : o097893 S.wei_121 c = e721402 S.wei_121 c ^ 8)
    (hX : X = f670928 D S.wei_121 c ^ 2 * e721402 S.wei_121 c ^ 2) (h_loc_1568 : measure_regular_on D S.wei_121 S.δ0 c)
    (hG : o153732 D S.wei_121 c * f670928 D S.wei_121 c < X) (d : S.Dir) (hei_103 : S.w d (c 0) = S.w d (c 1)) :
    S.wei_121 (c 0) = S.wei_121 (c 1) ∧ S.wei_121 (c 3) = n746359 S.wei_121 c ∧ S.wei_121 (c 0 / c 1) = 1 ∧
      S.wei_121 (c 0 / c 1 - 1) = 1 ∧ S.wei_121 ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X ∧
      S.wei_121 (D (c 0 / c 1)) < S.wei_121 (lam D c) ∧
      S.wei_121 (m768693 D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.wei_121 (lam D c) := by
  have h_ne_zero_207 : ∀ j, S.wei_121 (c j) ≠ 0 := fun j => (Valuation.ne_zero_iff _).mpr (hc j)
  have h_ne_zero_1021 : S.wei_121 (c 0) = S.wei_121 (c 1) := by
    refine value_ext (h_ne_zero_207 0) (h_ne_zero_207 1) ?_ ?_
    · rw [← S.size d (c 0), ← S.size d (c 1), hei_103]
    · rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]
  have hr : exists_factorial_unit_bound D S.wei_121 c < e721402 S.wei_121 c * f670928 D S.wei_121 c ∧
      exi_136 D S.wei_121 S.δ0 c 2 < e721402 S.wei_121 c * f670928 D S.wei_121 c := by
    have h := h_loc_1568
    unfold measure_regular_on at h
    simpa only [hem, ↓reduceIte] using h
  have hnn : o153732 D S.wei_121 c < f670928 D S.wei_121 c * e721402 S.wei_121 c ^ 2 := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := mul_le_mul_left hle (f670928 D S.wei_121 c)
    have e : f670928 D S.wei_121 c ^ 2 * e721402 S.wei_121 c ^ 2 = f670928 D S.wei_121 c * e721402 S.wei_121 c ^ 2 * f670928 D S.wei_121 c := by
      rw [sq]; ac_rfl
    rw [hX, e] at hG
    exact absurd (lt_of_lt_of_le hG h1) (lt_irrefl _)
  obtain ⟨h3, -, mat_106⟩ := equal_value_pair_estimate D S.wei_121 c hc heq hem h_ne_zero_1021 hr.1 hnn
  have hN : n746359 S.wei_121 c ≠ 0 := h3 ▸ h_ne_zero_207 3
  have hM : S.wei_121 (c 1) ≠ 0 := h_ne_zero_207 1
  have hlo_164 : e721402 S.wei_121 c = S.wei_121 (c 1) / n746359 S.wei_121 c := by rw [e721402, h_ne_zero_1021, max_self]
  have hA1 : S.wei_121 (c 0 / c 1) = 1 := by rw [map_div₀, h_ne_zero_1021, div_self hM]
  have hbe : S.wei_121 (loc_100 c) = S.wei_121 (c 1) ^ 8 := by
    have h := hnb
    rw [o097893, hlo_164, div_pow] at h
    exact (div_left_inj' (pow_ne_zero 8 hN)).mp h
  have h_loc_20418 : S.wei_121 ((c 0 / c 1) ^ 8 - 1) = 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = loc_100 c / c 1 ^ 8 := by
      simp only [loc_100]
      field_simp [hc 1]
    rw [e, map_div₀, hbe, map_pow, div_self (pow_ne_zero 8 hM)]
  have h_loc_7228 : S.wei_121 (c 0 / c 1 - 1) = 1 := by
    set A := c 0 / c 1 with h_arg_14139
    have hle : S.wei_121 (A - 1) ≤ 1 :=
      (S.wei_121.map_sub _ _).trans (by rw [hA1, map_one, max_self])
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hk : ∀ k : ℕ, S.wei_121 (A ^ k + 1) ≤ 1 := fun k =>
      (S.wei_121.map_add _ _).trans (by rw [map_pow, hA1, one_pow, map_one, max_self])
    have hQ : S.wei_121 ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) ≤ 1 := by
      rw [map_mul, map_mul]
      exact mul_le_one' (mul_le_one' (hk 1) (hk 2)) (hk 4)
    have e : A ^ 8 - 1 = (A - 1) * ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) := by ring
    have h_loc_9582 : S.wei_121 (A ^ 8 - 1) < 1 := by
      rw [e, map_mul]
      have h2 := mul_le_mul_right hQ (S.wei_121 (A - 1))
      rw [mul_one] at h2
      exact lt_of_le_of_lt h2 hlt
    rw [h_loc_20418] at h_loc_9582
    exact lt_irrefl _ h_loc_9582
  have h_ne_zero_964 : S.wei_121 (exi_101 D c 3 1) = f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
    rw [show exi_101 D c 3 1 = -exi_101 D c 1 3 by simp only [exi_101]; ring, Valuation.map_neg, mat_106]
  have hla : S.wei_121 (lam D c) =
      f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 / (S.wei_121 (c 1) * n746359 S.wei_121 c) := by
    rw [lam, map_div₀, map_mul, h_ne_zero_964, h3]
  have hD : D (c 0 / c 1) = -exi_101 D c 0 1 / c 1 ^ 2 := by
    rw [Derivation.leibniz_div]
    simp only [exi_101, smul_eq_mul]
    field_simp [hc 1]
    ring
  refine ⟨h_ne_zero_1021, h3, hA1, h_loc_7228, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, map_div₀, hla, h3, hX, hlo_164]
    field_simp
  · have e1 : S.wei_121 (exi_101 D c 0 1) = exists_factorial_unit_bound D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
      rw [exists_factorial_unit_bound, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hpos : 0 < n746359 S.wei_121 c ^ 2 / S.wei_121 (c 1) ^ 2 :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 2 hN) (pow_ne_zero 2 hM))
    rw [hD, map_div₀, Valuation.map_neg, map_pow, e1, hla]
    calc exists_factorial_unit_bound D S.wei_121 c * n746359 S.wei_121 c ^ 2 / S.wei_121 (c 1) ^ 2
        = exists_factorial_unit_bound D S.wei_121 c * (n746359 S.wei_121 c ^ 2 / S.wei_121 (c 1) ^ 2) := mul_div_assoc _ _ _
      _ < e721402 S.wei_121 c * f670928 D S.wei_121 c * (n746359 S.wei_121 c ^ 2 / S.wei_121 (c 1) ^ 2) :=
          mul_lt_mul_of_pos_right hr.1 hpos
      _ = _ := by
          rw [hlo_164]
          field_simp
  · have e1 : S.wei_121 (m768693 D S.δ0 c 2) = exi_136 D S.wei_121 S.δ0 c 2 * n746359 S.wei_121 c ^ 3 := by
      rw [exi_136, div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    have hpos : 0 < n746359 S.wei_121 c ^ 3 / (S.wei_121 (c 1) * S.wei_121 (c 1) * n746359 S.wei_121 c) :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 3 hN) (mul_ne_zero (mul_ne_zero hM hM) hN))
    rw [map_div₀, map_mul, map_mul, e1, h_ne_zero_1021, h3, hla]
    calc exi_136 D S.wei_121 S.δ0 c 2 * n746359 S.wei_121 c ^ 3 / (S.wei_121 (c 1) * S.wei_121 (c 1) * n746359 S.wei_121 c)
        = exi_136 D S.wei_121 S.δ0 c 2 *
            (n746359 S.wei_121 c ^ 3 / (S.wei_121 (c 1) * S.wei_121 (c 1) * n746359 S.wei_121 c)) := mul_div_assoc _ _ _
      _ < e721402 S.wei_121 c * f670928 D S.wei_121 c *
            (n746359 S.wei_121 c ^ 3 / (S.wei_121 (c 1) * S.wei_121 (c 1) * n746359 S.wei_121 c)) :=
          mul_lt_mul_of_pos_right hr.2 hpos
      _ = _ := by
          rw [hlo_164]
          field_simp

theorem log_deriv_eq_lambda {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := hc 1
  have h3 := hc 3
  rw [lam, exi_101, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_strict_bound {x y : Γ} (hx : x ≠ 0) (ho : sum_109 x = sum_109 y) (h : x < y) :
    eta_100 x < eta_100 y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases lt_trichotomy (eta_100 x) (eta_100 y) with h1 | h1 | h1
  · exact h1
  · exact absurd (value_ext hx hy h1 ho) h.ne
  · exact absurd h (not_lt.mpr (lt_of_real_coordinate_lt_or_zero (x := y) (y := x) hx (Or.inr h1)).le)

theorem unit_ratio_derivative_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (d : S.Dir)
    (h_ne_zero_358 : lam D c ≠ 0) (hA1 : S.wei_121 (c 0 / c 1) = 1)
    (hDA : S.wei_121 (D (c 0 / c 1)) < S.wei_121 (lam D c))
    (hmi : S.wei_121 (m768693 D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.wei_121 (lam D c)) :
    S.wei_121 (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < S.wei_121 (lam D c) := by
  have exists_norm_reduction : S.wei_121 2 < 1 := (directional_value_two_1 S d).2
  have h_ne_zero_401 : S.wei_121 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.wei_121.map_mul]
    exact mul_le_one' exists_norm_reduction.le exists_norm_reduction.le
  have h_loc_14296 : S.wei_121 8 = S.wei_121 4 * S.wei_121 2 := by
    rw [← S.wei_121.map_mul]; norm_num
  have h_lt_553 : S.wei_121 8 < 1 := by
    rw [h_loc_14296]; exact lt_of_le_of_lt (mul_le_mul_left h_ne_zero_401 _) (by rw [one_mul]; exact exists_norm_reduction)
  have h_loc_11455 : S.wei_121 (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_358
  have h_ne_zero_421 : c 0 / c 1 ≠ 0 := div_ne_zero (hc 0) (hc 1)
  have h_ne_zero_782 : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hmax : max (S.wei_121 (D (c 1 / c 3) / (c 1 / c 3))) (S.wei_121 (D (c 0 / c 1) / (c 0 / c 1))) =
      S.wei_121 (lam D c) := by
    rw [log_deriv_eq_lambda D c hc, S.wei_121.map_div (D (c 0 / c 1)), hA1, div_one]
    exact max_eq_left hDA.le
  have h_loc_18716 : S.wei_121 8 * S.wei_121 (lam D c) < S.wei_121 (lam D c) := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_loc_11455) h_lt_553
  have hKC := symbol_minor_error_le D S.wei_121 S.δ0 S.mul_vec_projection c hc
  rw [hmax] at hKC
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_le_3709 := symbol_difference_le D S.wei_121 S.δ0 (S.δ d) φ
    (by intro g; have := hφ g; push_cast at this; exact this) (c 0 / c 1) (c 1 / c 3) h_ne_zero_421 h_ne_zero_782
  rw [hmax] at h_le_3709
  have hsplit : 4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) =
      (4 * symbol D S.δ0 (c 0 / c 1) (c 1 / c 3) + m768693 D S.δ0 c 2 / (c 0 * c 1 * c 3)) -
        m768693 D S.δ0 c 2 / (c 0 * c 1 * c 3) +
        4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          symbol D S.δ0 (c 0 / c 1) (c 1 / c 3)) := by
    ring
  have h3 : S.wei_121 (4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
      symbol D S.δ0 (c 0 / c 1) (c 1 / c 3))) ≤ S.wei_121 8 * S.wei_121 (lam D c) := by
    rw [S.wei_121.map_mul, h_loc_14296, mul_assoc]
    exact mul_le_mul_right h_le_3709 _
  rw [hsplit]
  refine lt_of_le_of_lt (S.wei_121.map_add _ _) (max_lt ?_ (h3.trans_lt h_loc_18716))
  exact lt_of_le_of_lt (S.wei_121.map_sub _ _) (max_lt (hKC.trans_lt h_loc_18716) hmi)


theorem nonzero_threshold_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_loc_24386 : X ≠ 0) (h_loc_23015 : sum_109 X = 0)
    (hem : e721402 S.wei_121 c < 1) (hnb : o097893 S.wei_121 c = e721402 S.wei_121 c ^ 8)
    (hX : X = f670928 D S.wei_121 c ^ 2 * e721402 S.wei_121 c ^ 2) (h_loc_1568 : measure_regular_on D S.wei_121 S.δ0 c)
    (hG : o153732 D S.wei_121 c * f670928 D S.wei_121 c < X) (d : S.Dir) (hei_103 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
  obtain ⟨-, -, hA1, -, hX', hDA, hmi⟩ :=
    eighth_power_balance_estimate_1 S c X hc heq h_loc_24386 hem hnb hX h_loc_1568 hG d hei_103
  have h_ne_zero_358 : lam D c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, map_zero] at hX'
    exact h_loc_24386 hX'.symm
  have h_loc_9143 := unit_ratio_derivative_bound S c hc d h_ne_zero_358 hA1 hDA hmi
  have hB : S.wei_121 ((c 1 / c 3) ^ 4 * lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (mul_ne_zero (pow_ne_zero _ (div_ne_zero (hc 1) (hc 3))) h_ne_zero_358)
  have h_loc_1940 : S.wei_121 ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
    have commuting_matrix_polynomial_relation : S.wei_121 ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
        symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) = S.wei_121 ((c 1 / c 3) ^ 4 * lam D c) *
          S.wei_121 (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) := by
      simp only [S.wei_121.map_mul, S.wei_121.map_pow, hA1, one_pow, mul_one]
      ac_rfl
    have hXs : X = S.wei_121 ((c 1 / c 3) ^ 4 * lam D c) * S.wei_121 (lam D c) := by
      rw [← hX', ← S.wei_121.map_mul]; ring_nf
    rw [commuting_matrix_polynomial_relation, hXs]
    exact mul_lt_mul_of_pos_left h_loc_9143 (zero_lt_iff.mpr hB)
  rcases eq_or_ne ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) 0 with h0 | h0
  · rw [h0, map_zero]; exact zero_lt_iff.mpr h_loc_24386
  have eva_108 := (Valuation.ne_zero_iff S.wei_121).mpr h0
  have hlg := log_strict_bound eva_108 (by rw [S.sum_compl_eq_zero_1, h_loc_23015]) h_loc_1940
  rw [← S.size d] at hlg
  exact lt_of_real_coordinate_lt_or_zero h_loc_24386 (Or.inr hlg)

theorem quartic_lambda_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    derivation_expression_on_quadruple_1 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) =
      (c 1 / c 3) ^ 4 * (2 * (lam D c ^ 2 * ((c 0 / c 1 + 1) *
          (2 * (c 0 / c 1) ^ 2 + c 0 / c 1 + 1))) +
        2 * (lam D c * (c 0 / c 1 + 1) ^ 3 * D (c 0 / c 1)) +
        (c 0 / c 1 + 1) ^ 2 * D (c 0 / c 1) ^ 2) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [Derivation.leibniz_div]
  simp only [derivation_expression_on_quadruple_1, lam, exi_101, map_add, smul_eq_mul]
  field_simp
  ring

theorem log_lt_threshold {x X : Γ} (hx : x ≠ 0) (h_loc_24386 : X ≠ 0) (ho : sum_109 x = sum_109 X)
    (h : x < X) : eta_100 x < eta_100 X := by
  rcases lt_trichotomy (eta_100 x) (eta_100 X) with hl | hl | hl
  · exact hl
  · exact absurd (value_ext hx h_loc_24386 hl ho) h.ne
  · exact absurd (lt_of_real_coordinate_lt_or_zero hx (Or.inr hl)) (not_lt.mpr h.le)


theorem directional_eighth_power_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_loc_24386 : X ≠ 0) (h_loc_23015 : sum_109 X = 0)
    (hem : e721402 S.wei_121 c < 1) (hnb : o097893 S.wei_121 c = e721402 S.wei_121 c ^ 8)
    (hX : X = f670928 D S.wei_121 c ^ 2 * e721402 S.wei_121 c ^ 2) (h_loc_1568 : measure_regular_on D S.wei_121 S.δ0 c)
    (hG : o153732 D S.wei_121 c * f670928 D S.wei_121 c < X) (d : S.Dir) (hei_103 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (derivation_expression_on_quadruple_1 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) < X ∧
      S.w d (derivation_expression_on_quadruple_1 D c) = S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by
  have key := quartic_lambda_identity D c hc
  obtain ⟨-, -, hA1, h_measurable_7, hX', hDA, -⟩ :=
    eighth_power_balance_estimate_1 S c X hc heq h_loc_24386 hem hnb hX h_loc_1568 hG d hei_103
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  set A := c 0 / c 1 with h_arg_14139
  set h := c 1 / c 3 with h_arg_10915
  set la := lam D c with h_arg_9200
  have exists_norm_reduction : S.wei_121 2 < 1 := (directional_value_two_1 S d).2
  have step : ∀ x : F, S.wei_121 x = 1 → S.wei_121 (x + 2) = 1 := fun x hx => by
    rw [S.wei_121.map_add_eq_of_lt_left (hx ▸ exists_norm_reduction)]; exact hx
  have e1 : S.wei_121 (A + 1) = 1 := by
    have := step _ h_measurable_7; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : S.wei_121 (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, S.wei_121.map_mul, h_measurable_7, e1, one_mul]
  have spe_100 : S.wei_121 (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, S.wei_121.map_mul, e2, this, one_mul]
  have first_period_eq : S.wei_121 (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) = X := by
    rw [S.wei_121.map_mul, hX', spe_100, mul_one]
  have hu : 0 < S.wei_121 la := lt_of_le_of_lt zero_le hDA
  have hH : 0 < S.wei_121 (h ^ 4) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 4 hh))
  have hA2 : S.wei_121 (2 * A ^ 2 + A + 1) ≤ 1 := by
    refine (S.wei_121.map_add _ _).trans (max_le ((S.wei_121.map_add _ _).trans (max_le ?_ ?_))
      S.wei_121.map_one.le)
    · rw [S.wei_121.map_mul, S.wei_121.map_pow, hA1, one_pow, mul_one]; exact exists_norm_reduction.le
    · exact hA1.le
  have hu2 : S.wei_121 2 * S.wei_121 la ^ 2 < S.wei_121 la ^ 2 := mul_lt_of_lt_one_left (pow_pos hu 2) exists_norm_reduction
  have hS : S.wei_121 (2 * (la ^ 2 * ((A + 1) * (2 * A ^ 2 + A + 1))) +
      2 * (la * (A + 1) ^ 3 * D A) + (A + 1) ^ 2 * D A ^ 2) < S.wei_121 la ^ 2 := by
    refine S.wei_121.map_add_lt (S.wei_121.map_add_lt ?_ ?_) ?_
    · rw [S.wei_121.map_mul, S.wei_121.map_mul, S.wei_121.map_pow, S.wei_121.map_mul, e1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_right' hA2) _) hu2
    · rw [S.wei_121.map_mul, S.wei_121.map_mul, S.wei_121.map_mul, S.wei_121.map_pow, e1, one_pow, mul_one]
      refine lt_of_le_of_lt (mul_le_mul_right (mul_le_mul_right hDA.le _) _) ?_
      rw [← pow_two]; exact hu2
    · rw [S.wei_121.map_mul, S.wei_121.map_pow, S.wei_121.map_pow, e1, one_pow, one_mul]
      exact pow_lt_pow_left₀ hDA zero_le (by norm_num)
  have he0 : S.wei_121 (derivation_expression_on_quadruple_1 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    rw [key, ← hX', S.wei_121.map_mul, S.wei_121.map_mul (h ^ 4)]
    exact mul_lt_mul_of_pos_left (hS.trans_eq (S.wei_121.map_pow la 2).symm) hH
  have h_loc_24394 : h ^ 4 * la ^ 2 * (A ^ 4 - 1) ≠ 0 := fun h0 => h_loc_24386 (by rw [← first_period_eq, h0, map_zero])
  have h_loc_21697 : derivation_expression_on_quadruple_1 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0 ∨
      eta_100 (S.w d (derivation_expression_on_quadruple_1 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))) < eta_100 X := by
    by_cases he : derivation_expression_on_quadruple_1 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0
    · exact Or.inl he
    right
    rw [S.size]
    exact log_lt_threshold ((Valuation.ne_zero_iff _).mpr he) h_loc_24386 (by rw [S.sum_compl_eq_zero_1, h_loc_23015]) he0
  have h_lt_299 : S.w d (derivation_expression_on_quadruple_1 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    apply lt_of_real_coordinate_lt_or_zero h_loc_24386
    rcases h_loc_21697 with he | he
    · left; rw [he, map_zero]
    · exact Or.inr he
  refine ⟨h_lt_299, ?_⟩
  have h_loc_12698 : S.w d (derivation_expression_on_quadruple_1 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) <
      S.w d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) := by
    apply lt_of_real_coordinate_lt_or_zero ((Valuation.ne_zero_iff _).mpr h_loc_24394)
    rcases h_loc_21697 with he | he
    · left; rw [he, map_zero]
    · right; rw [S.size d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)), first_period_eq]; exact he
  rw [show derivation_expression_on_quadruple_1 D c = h ^ 4 * la ^ 2 * (A ^ 4 - 1) + (derivation_expression_on_quadruple_1 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))
    by ring]
  exact (S.w d).map_add_eq_of_lt_left h_loc_12698

theorem log_neg_of_lt_one_2 {x : Γ} (hx : x ≠ 0) (ho : sum_109 x = 0) (h1 : x < 1) :
    eta_100 x < 0 := by
  have level_ne_one : eta_100 (1 : Γ) = 0 := by
    have := real_coordinate_mul_1 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; linarith
  have h_le_1058 : sum_109 (1 : Γ) = 0 := by
    have := order_mul_14 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; omega
  have hle := weight_mono hx h1.le
  rw [level_ne_one] at hle
  rcases hle.lt_or_eq with h | h
  · exact h
  · exact absurd (value_ext hx one_ne_zero (by rw [h, level_ne_one]) (by rw [ho, h_le_1058]))
      h1.ne

theorem log_value_one_2 : eta_100 (1 : Γ) = 0 := by
  have := real_coordinate_mul_1 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [one_mul] at this; linarith

theorem balanced_eighth_power_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_loc_24386 : X ≠ 0) (h_loc_23015 : sum_109 X = 0)
    (hem : e721402 S.wei_121 c < 1) (hnb : o097893 S.wei_121 c = e721402 S.wei_121 c ^ 8)
    (hX : X = f670928 D S.wei_121 c ^ 2 * e721402 S.wei_121 c ^ 2) (h_loc_1568 : measure_regular_on D S.wei_121 S.δ0 c)
    (hG : o153732 D S.wei_121 c * f670928 D S.wei_121 c < X) (d : S.Dir) (hei_103 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (S.w d (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (S.w d 4) (S.w d ((c 0 / c 1) ^ 8 - 1))) <
      max X (S.w d (derivation_expression_on_quadruple_1 D c)) := by
  obtain ⟨-, -, -, hA1, hP, -, -⟩ :=
    eighth_power_balance_estimate_1 S c X hc heq h_loc_24386 hem hnb hX h_loc_1568 hG d hei_103
  have hI := (directional_eighth_power_estimate S c X hc heq h_loc_24386 h_loc_23015 hem hnb hX h_loc_1568 hG d hei_103 hA).2
  obtain ⟨h_loc_17252, h_le_6587⟩ := directional_value_two_1 S d
  set A := c 0 / c 1 with h_arg_14139
  set Q := (c 1 / c 3) ^ 4 * lam D c ^ 2 with hQ
  have hne2 : S.wei_121 (2 : F) ≠ 0 := by
    intro h; rw [h] at h_le_6587
    have h_loc_7101 : (2 : F) ≠ 0 := by
      have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
      rw [this]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
    exact h_loc_7101 ((Valuation.zero_iff _).mp h)
  have h_lt_98 : eta_100 (S.wei_121 2) < 0 := log_neg_of_lt_one_2 hne2 (S.sum_compl_eq_zero_1 2) h_le_6587
  have has_deriv_at_linear_mul_difference : S.w d (2 : F) ≠ 0 := by rw [h_loc_17252]; exact hne2
  have log_height_add_le_of_finrank_le : ∀ g : F, S.w d g ≠ 0 → eta_100 (S.w d g) = 0 → S.w d (g + 2) = S.w d g := by
    intro g hg hl
    apply Valuation.map_add_eq_of_lt_left
    exact lt_of_real_coordinate_lt_or_zero hg (Or.inr (by rw [h_loc_17252, hl]; exact h_lt_98))
  have hu0 : S.w d (A - 1) ≠ 0 := by
    intro h
    have : A - 1 = 0 := (Valuation.zero_iff _).mp h
    rw [this, map_zero] at hA1; exact zero_ne_one hA1
  have hul : eta_100 (S.w d (A - 1)) = 0 := by
    rw [S.size d, hA1]; exact log_value_one_2
  set u := S.w d (A - 1) with hu
  have h_loc_11492 : S.w d (A + 1) = u := by
    rw [show A + 1 = (A - 1) + 2 by ring]; exact log_height_add_le_of_finrank_le _ hu0 hul
  have h_loc_11115 : S.w d (A ^ 2 - 1) = u ^ 2 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h_loc_11492, sq]
  have h_loc_20539 : u ^ 2 ≠ 0 := pow_ne_zero _ hu0
  have h_loc_3552 : eta_100 (u ^ 2) = 0 := by
    rw [sq, real_coordinate_mul_1 hu0 hu0, hul]; simp
  have h_loc_24365 : S.w d (A ^ 2 + 1) = u ^ 2 := by
    rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring, log_height_add_le_of_finrank_le _ (by rw [h_loc_11115]; exact h_loc_20539)
      (by rw [h_loc_11115]; exact h_loc_3552), h_loc_11115]
  have h_loc_244 : S.w d (A ^ 4 - 1) = u ^ 2 * u ^ 2 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, h_loc_11115, h_loc_24365]
  set v := S.w d (A ^ 4 - 1) with wed_100
  have height_cons_one_le_sum : v ≠ 0 := by rw [h_loc_244]; exact mul_ne_zero h_loc_20539 h_loc_20539
  have h_ne_zero_17 : eta_100 v = 0 := by rw [h_loc_244, real_coordinate_mul_1 h_loc_20539 h_loc_20539, h_loc_3552]; simp
  have hv1 : v < 1 := by
    rw [h_loc_244]
    have hu1 : u < 1 := hA
    have h_lt_548 : u ^ 2 < 1 := pow_lt_one₀ zero_le hu1 two_ne_zero
    calc u ^ 2 * u ^ 2 ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right h_lt_548.le zero_le
      _ = u ^ 2 := one_mul _
      _ < 1 := h_lt_548
  have h_loc_15744 : S.w d (A ^ 4 + 1) = v := by
    rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact log_height_add_le_of_finrank_le _ height_cons_one_le_sum h_ne_zero_17
  have h_loc_20418 : S.w d (A ^ 8 - 1) = v * v := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, h_loc_15744]
  have h_ne_zero_368 : Q ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact h_loc_24386 hP.symm
  have h_loc_13041 : S.w d Q ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_368
  have hPl : eta_100 (S.w d Q) = eta_100 X := by rw [S.size d, hP]
  have hT : S.w d (derivation_expression_on_quadruple_1 D c) = S.w d Q * v := by rw [hI, map_mul]
  have h1 : S.w d Q * S.w d (2 * (A ^ 2 - 1)) < max X (S.w d (derivation_expression_on_quadruple_1 D c)) := by
    refine lt_max_of_lt_left (lt_of_real_coordinate_lt_or_zero h_loc_24386 (Or.inr ?_))
    rw [map_mul (S.w d) 2 (A ^ 2 - 1), h_loc_11115, real_coordinate_mul_1 h_loc_13041 (mul_ne_zero has_deriv_at_linear_mul_difference h_loc_20539),
      real_coordinate_mul_1 has_deriv_at_linear_mul_difference h_loc_20539, hPl, h_loc_3552, h_loc_17252]
    linarith
  have h2 : S.w d Q * S.w d 4 < max X (S.w d (derivation_expression_on_quadruple_1 D c)) := by
    refine lt_max_of_lt_left (lt_of_real_coordinate_lt_or_zero h_loc_24386 (Or.inr ?_))
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul (S.w d) 2 2,
      real_coordinate_mul_1 h_loc_13041 (mul_ne_zero has_deriv_at_linear_mul_difference has_deriv_at_linear_mul_difference), real_coordinate_mul_1 has_deriv_at_linear_mul_difference has_deriv_at_linear_mul_difference, hPl, h_loc_17252]
    linarith
  have h3 : S.w d Q * S.w d (A ^ 8 - 1) < max X (S.w d (derivation_expression_on_quadruple_1 D c)) := by
    refine lt_max_of_lt_right ?_
    rw [hT, h_loc_20418]
    have h_loc_23247 : v * v < v := by
      calc v * v < 1 * v := mul_lt_mul_of_pos_right hv1 (zero_lt_iff.mpr height_cons_one_le_sum)
        _ = v := one_mul _
    exact mul_lt_mul_of_pos_left h_loc_23247 (zero_lt_iff.mpr h_loc_13041)
  rcases max_choice (S.w d (2 * (A ^ 2 - 1))) (max (S.w d 4) (S.w d (A ^ 8 - 1))) with h | h <;>
    rw [h]
  · exact h1
  · rcases max_choice (S.w d 4) (S.w d (A ^ 8 - 1)) with h' | h' <;> rw [h']
    · exact h2
    · exact h3

theorem quartic_lambda_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ) (h_loc_24386 : X ≠ 0)
    (hA1 : S.wei_121 (c 0 / c 1) = 1) (hX' : S.wei_121 ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X)
    (hDA : S.wei_121 (D (c 0 / c 1)) < S.wei_121 (lam D c)) (d : S.Dir) :
    S.w d 8 * S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) < X := by
  set g := (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) with hg
  rcases eq_or_ne g 0 with h0 | h0
  · rw [h0, (S.w d).map_zero, mul_zero]; exact zero_lt_iff.mpr h_loc_24386
  have h_loc_9582 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = algebraMap K F 8 from (map_ofNat (algebraMap K F) 8).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr (by norm_num)
  have h2 : (2 : F) ≠ 0 := by
    rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have h_loc_14296 : S.w d 8 ≠ 0 := (Valuation.ne_zero_iff _).mpr h_loc_9582
  have h_loc_7995 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have h_ne_zero_459 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have h_loc_10587 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hw01 : S.wei_121 1 ≠ 0 := by rw [S.wei_121.map_one]; exact one_ne_zero
  have hs := S.small
  push_cast at hs
  have level_ne_one : eta_100 (S.wei_121 1) = 0 := by
    have e := real_coordinate_mul_1 hw01 hw01
    rw [← S.wei_121.map_mul, one_mul] at e
    linarith
  have exc_100 : eta_100 (S.wei_121 2) < eta_100 (S.wei_121 1) := by
    rcases (weight_mono h_loc_10587 (hs.le.trans_eq S.wei_121.map_one.symm)).lt_or_eq with h | h
    · exact h
    · exfalso
      have e := value_ext h_loc_10587 hw01 h (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
      rw [S.wei_121.map_one] at e
      exact hs.ne e
  have h_loc_19093 : eta_100 (S.wei_121 8) = 3 * eta_100 (S.wei_121 2) := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num, S.wei_121.map_mul, S.wei_121.map_mul,
      real_coordinate_mul_1 (mul_ne_zero h_loc_10587 h_loc_10587) h_loc_10587, real_coordinate_mul_1 h_loc_10587 h_loc_10587]
    ring
  have h_le_6348 : S.wei_121 g ≤ X := by
    rw [← hX', hg]
    simp only [map_mul, map_pow, hA1, one_pow, mul_one]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_right hDA.le _
  have hlg : eta_100 (S.wei_121 g) ≤ eta_100 X := weight_mono h_ne_zero_459 h_le_6348
  refine lt_of_real_coordinate_lt_or_zero h_loc_24386 (Or.inr ?_)
  rw [real_coordinate_mul_1 h_loc_14296 h_loc_7995, S.size, S.size, h_loc_19093]
  linarith

theorem nonzero_threshold_comparison {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_loc_24386 : X ≠ 0) (h_loc_23015 : sum_109 X = 0)
    (hem : e721402 S.wei_121 c < 1) (hnb : o097893 S.wei_121 c = e721402 S.wei_121 c ^ 8)
    (hX : X = f670928 D S.wei_121 c ^ 2 * e721402 S.wei_121 c ^ 2) (h_loc_1568 : measure_regular_on D S.wei_121 S.δ0 c)
    (hG : o153732 D S.wei_121 c * f670928 D S.wei_121 c < X) (d : S.Dir) (hei_103 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (valuation_center_1 D (S.δ d) (exi_116 c) - valuation_center_1 D (S.δ d) c) < max X (S.w d (derivation_expression_on_quadruple_1 D c)) := by
  obtain ⟨-, -, hA1, -, hX', hDA, -⟩ :=
    eighth_power_balance_estimate_1 S c X hc heq h_loc_24386 hem hnb hX h_loc_1568 hG d hei_103
  have blo_104 := balanced_eighth_power_bound S c X hc heq h_loc_24386 h_loc_23015 hem hnb hX h_loc_1568 hG d hei_103 hA
  refine lt_of_le_of_lt (center_value_bound D (S.w d) (S.δ d) (S.ap d) c hc heq) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ blo_104
    rw [(S.w d).map_mul]
    exact mul_le_mul_right ((le_max_right _ _).trans (le_max_right _ _)) _
  · exact lt_of_lt_of_le (quartic_lambda_bound S c X h_loc_24386 hA1 hX' hDA d) (le_max_left _ _)

theorem eighth_root_twist_estimate (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = pro_100 (algebraMap K F z) i a) (h_loc_12449 : Full_1 D S.wei_121 S.δ0 b X)
    (h_loc_18809 : scaled_from_cols_weight_le S.wei_121 b ^ 8 ≤ o097893 S.wei_121 b) (hG : o153732 D S.wei_121 b * f670928 D S.wei_121 b < X) (s : Bool)
    (hs : measure_regular_on D S.wei_121 S.δ0 (max_101 s b)) (hz2 : distinguished_value_1 D S.wei_121 S.δ0 (max_101 s b) = X ^ 2) (d : S.Dir)
    (h_loc_14014 : o097893 (S.w d) b < scaled_from_cols_weight_le (S.w d) b ^ 8) :
    S.w d (derivation_expression_on_quadruple_1 D (max_101 s b)) ≤ X ∧ (S.w d (derivation_expression_on_quadruple_1 D (max_101 s b)) = X →
      S.w d (valuation_center_1 D (S.δ d) b) = X ∧ S.w d (valuation_center_1 D (S.δ d) (max_101 s b)) = X) := by
  obtain ⟨eva_108, hem, hnb, hX, -, -, h_loc_9086, hei_103, hA⟩ :=
    generic_eighth_root_comparison hC hT S a z X hz ha htop i b hb h_loc_18809 hG s hs hz2 d h_loc_14014
  have hme_100 := generic_relations_transform_1 hC S a z hz ha i
  rw [← hb] at hme_100
  have h_loc_19610 : max_101 s b 0 ^ 8 + max_101 s b 3 ^ 8 = max_101 s b 1 ^ 8 + max_101 s b 2 ^ 8 := by
    cases s
    · simpa [max_101] using hme_100.eq
    · simp only [max_101, ↓reduceIte, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -hme_100.eq
  have hco_100 : o153732 D S.wei_121 (max_101 s b) * f670928 D S.wei_121 (max_101 s b) < X := by
    rw [(swap_derivative_invariants D S.wei_121 b hme_100.eq s).1, (swap_derivative_invariants D S.wei_121 b hme_100.eq s).2]
    exact hG
  have h_loc_24386 : X ≠ 0 := htop.1.1
  have h_loc_23015 : sum_109 X = 0 := htop.1.2.1
  have hbc : b = max_101 s b ∨ b = exi_116 (max_101 s b) := by
    cases s
    · left; simp [max_101]
    · right; funext j; fin_cases j <;> rfl
  generalize max_101 s b = c at eva_108 hem hnb hX h_loc_9086 hei_103 hA h_loc_19610 hco_100 hs hbc ⊢
  have hbe : loc_100 c ≠ 0 := by
    intro h0
    have hpos : 0 < n746359 S.wei_121 c := by
      rw [tuple_max_eq_sup]
      exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (eva_108 0))) le_sup_left
    have h_ne_zero_364 : e721402 S.wei_121 c ≠ 0 := by
      rw [e721402]
      refine div_ne_zero ?_ hpos.ne'
      exact (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (eva_108 0)))
        (le_max_left _ _)).ne'
    rw [o097893, h0, map_zero, zero_div] at hnb
    exact h_ne_zero_364 (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp hnb.symm)
  have two := directional_value_two_1 S d
  have exists_norm_reduction : S.w d 2 < 1 := two.1 ▸ two.2
  have finite_intersection_property := dyadic_fiber_estimate hR D (S.w d) (S.δ d) exists_norm_reduction (S.ap d) c eva_108 hbe hA
  have trace_projected_ad_mul_ad := nonzero_threshold_estimate S c X eva_108 h_loc_19610 h_loc_24386 h_loc_23015 hem hnb hX hs hco_100 d hei_103 hA
  have gram_pairing_constraint := directional_eighth_power_estimate S c X eva_108 h_loc_19610 h_loc_24386 h_loc_23015 hem hnb hX hs hco_100 d hei_103 hA
  have h_loc_4494 := balanced_eighth_power_bound S c X eva_108 h_loc_19610 h_loc_24386 h_loc_23015 hem hnb hX hs hco_100 d hei_103 hA
  have kK := nonzero_threshold_comparison S c X eva_108 h_loc_19610 h_loc_24386 h_loc_23015 hem hnb hX hs hco_100 d hei_103 hA
  have hle : X ≤ max X (S.w d (derivation_expression_on_quadruple_1 D c)) := le_max_left _ _
  have key : S.w d (valuation_center_1 D (S.δ d) c - derivation_expression_on_quadruple_1 D c) < max X (S.w d (derivation_expression_on_quadruple_1 D c)) := by
    have e : valuation_center_1 D (S.δ d) c - derivation_expression_on_quadruple_1 D c =
        (valuation_center_1 D (S.δ d) c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
          (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        -(derivation_expression_on_quadruple_1 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (lt_of_le_of_lt finite_intersection_property h_loc_4494)
      (lt_of_lt_of_le trace_projected_ad_mul_ad hle)) ?_
    rw [Valuation.map_neg]
    exact lt_of_lt_of_le gram_pairing_constraint.1 hle
  have hsplit : ∀ y : F, y = derivation_expression_on_quadruple_1 D c + (y - derivation_expression_on_quadruple_1 D c) := fun y => by ring
  have h_le_169 : S.w d (derivation_expression_on_quadruple_1 D c) ≤ X := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le] at key
    have : S.w d (valuation_center_1 D (S.δ d) c) = S.w d (derivation_expression_on_quadruple_1 D c) := by
      rw [hsplit (valuation_center_1 D (S.δ d) c)]
      exact Valuation.map_add_eq_of_lt_left _ key
    exact absurd (this ▸ h_loc_9086) (not_le.mpr hgt)
  refine ⟨h_le_169, fun hT => ?_⟩
  rw [hT, max_self] at key kK
  have hc : S.w d (valuation_center_1 D (S.δ d) c) = X := by
    rw [hsplit (valuation_center_1 D (S.δ d) c), Valuation.map_add_eq_of_lt_left _ (hT ▸ key), hT]
  refine ⟨?_, hc⟩
  rcases hbc with rfl | rfl
  · exact hc
  · have e : valuation_center_1 D (S.δ d) (exi_116 c) =
        valuation_center_1 D (S.δ d) c + (valuation_center_1 D (S.δ d) (exi_116 c) - valuation_center_1 D (S.δ d) c) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (hc ▸ kK), hc]

theorem valuation_max_four {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, Finset.sup_singleton, max_assoc]

theorem tuple_sup_swap {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (exi_116 c) = n746359 w c := by
  rw [valuation_max_four, valuation_max_four]
  simp [exi_116, max_comm]

theorem monotone_div_right (n : Γ) : Monotone fun x : Γ => x / n := by
  intro x y h
  simp only [div_eq_mul_inv]
  exact mul_le_mul_left h _

theorem block_height_eq_min {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    scaled_from_cols_weight_le w c = min (e721402 w c) (e721402 w (exi_116 c)) := by
  unfold scaled_from_cols_weight_le e721402
  rw [tuple_sup_swap]
  exact (monotone_div_right (n746359 w c)).map_min

theorem error_le_height_pow {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) : o097893 w c ≤ scaled_from_cols_weight_le w c ^ 8 := by
  have projection_intertwines_matrix : ∀ x y : Γ, max (x ^ 8) (y ^ 8) = max x y ^ 8 := fun x y =>
    ((pow_left_mono 8).map_max).symm
  have h1 : w (loc_100 c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold loc_100
    calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, projection_intertwines_matrix]
  have h2 : w (loc_100 c) ≤ max (w (c 2)) (w (c 3)) ^ 8 := by
    have hb : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by unfold loc_100; linear_combination heq
    rw [hb]
    calc w (c 2 ^ 8 - c 3 ^ 8) ≤ max (w (c 2 ^ 8)) (w (c 3 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, projection_intertwines_matrix]
  have h3 : w (loc_100 c) ≤ min (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) ^ 8 := by
    rw [(pow_left_mono 8).map_min]
    exact le_min h1 h2
  unfold o097893 scaled_from_cols_weight_le
  rw [div_pow]
  exact monotone_div_right _ h3

theorem height_transform {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (s : Bool) :
    o097893 w (max_101 s b) = o097893 w b ∧ scaled_from_cols_weight_le w (max_101 s b) = scaled_from_cols_weight_le w b := by
  cases s
  · exact ⟨rfl, rfl⟩
  · have hbe : loc_100 (exi_116 b) = loc_100 b := by
      simp only [loc_100, exi_116]
      simp
      linear_combination -heq
    refine ⟨?_, ?_⟩
    · simp only [max_101, ite_true]
      unfold o097893
      rw [hbe, tuple_sup_swap]
    · simp only [max_101, ite_true]
      rw [block_height_eq_min, block_height_eq_min w b, min_comm]
      unfold e721402
      rw [tuple_sup_swap, tuple_sup_swap]
      simp [exi_116]

theorem scale_lt_one_of_regular {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hr : measure_regular_on D w δ c) (h : scaled_from_cols_weight_le w c ^ 8 ≤ o097893 w c) : e721402 w c < 1 := by
  by_contra has_independent_restrictions
  unfold measure_regular_on at hr
  rw [if_neg has_independent_restrictions] at hr
  obtain ⟨hac, hnb, -⟩ := hr
  have aev_102 : scaled_from_cols_weight_le w c = 1 := by
    rw [block_height_eq_min, hac]
    exact min_eq_right (not_lt.1 has_independent_restrictions)
  rw [aev_102, one_pow] at h
  exact absurd (lt_of_le_of_lt h hnb) (lt_irrefl _)

theorem height_eq_scale_of_last_maximal {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h3 : w (c 3) = n746359 w c) : scaled_from_cols_weight_le w c = e721402 w c := by
  unfold scaled_from_cols_weight_le e721402
  congr 1
  apply min_eq_left
  calc max (w (c 0)) (w (c 1)) ≤ n746359 w c := by rw [valuation_max_four]; exact le_max_left _ _
    _ = w (c 3) := h3.symm
    _ ≤ _ := le_max_right _ _

theorem eighth_root_threshold_bound (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = pro_100 (algebraMap K F z) i a) (h_loc_12449 : Full_1 D S.wei_121 S.δ0 b X)
    (h_loc_18809 : scaled_from_cols_weight_le S.wei_121 b ^ 8 ≤ o097893 S.wei_121 b) :
    ∀ d, valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (o097893 (S.w d) b = scaled_from_cols_weight_le (S.w d) b ^ 8 ∨ S.w d (valuation_center_1 D (S.δ d) b) = X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  obtain ⟨s, hs, hz2, -⟩ := h_loc_12449.1
  have hG := eighth_root_frame_estimate hR hC hT S a z X hz ha htop i b hb h_loc_12449 h_loc_18809
  have hI := eighth_root_direction_bound hR hC hT S a z X hz ha htop i b hb h_loc_12449 h_loc_18809 hG s hs hz2
  have h_loc_19082 : Com_101 D b := by
    have := (hC K F D S.wei_121 S.δ0 a (algebraMap K F z) h2 S.mul_vec_projection hζ ha (i, false)).1
    rw [hb]; exact this
  have h_loc_11842 : Com_101 D (max_101 s b) := by
    have := (hC K F D S.wei_121 S.δ0 a (algebraMap K F z) h2 S.mul_vec_projection hζ ha (i, s)).1
    rw [hb]; exact this
  have h_le_8100 := fun w => height_transform w b h_loc_19082.eq s
  have h_ne_zero_364 : e721402 S.wei_121 (max_101 s b) < 1 :=
    scale_lt_one_of_regular D S.wei_121 S.δ0 _ hs (by rw [(h_le_8100 _).1, (h_le_8100 _).2]; exact h_loc_18809)
  have hdir : ∀ d, S.w d 2 < 1 ∧
      valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = distinguished_value_1 D (S.w d) (S.δ d) (max_101 s b) ∧
      S.w d (max_101 s b 3) = n746359 (S.w d) (max_101 s b) ∧ scaled_from_cols_weight_le (S.w d) b = e721402 (S.w d) (max_101 s b) := by
    intro d
    have hsB : measure_regular_on D S.wei_121 S.δ0 (max_101 s (pro_100 (algebraMap K F z) i a)) := by rw [← hb]; exact hs
    obtain ⟨hw, s', -, hxi, -, hss⟩ := generic_tuple_transform_condition hC hT S a z hz ha i s hsB d
    rw [← hb] at hxi hss
    rw [hss h_ne_zero_364] at hxi
    obtain ⟨h3, -⟩ := directional_scale_bound_1 S (max_101 s b) h_loc_11842.ne h_loc_11842.eq h_ne_zero_364 d
    refine ⟨hw, hxi, h3, ?_⟩
    rw [← (h_le_8100 _).2]
    exact height_eq_scale_of_last_maximal _ _ h3
  have hbound : ∀ d, valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := htop.1.2.2.2
  have h_mem_2233 : ∀ d, ¬ o097893 (S.w d) b < scaled_from_cols_weight_le (S.w d) b ^ 8 → o097893 (S.w d) b = scaled_from_cols_weight_le (S.w d) b ^ 8 ∧
      S.w d (derivation_expression_on_quadruple_1 D (max_101 s b)) ^ 2 ≤ valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) := by
    intro d h
    have he : o097893 (S.w d) b = scaled_from_cols_weight_le (S.w d) b ^ 8 :=
      le_antisymm (error_le_height_pow _ b h_loc_19082.eq) (not_lt.1 h)
    obtain ⟨hw, hxi, h3, aev_102⟩ := hdir d
    refine ⟨he, ?_⟩
    rw [hxi]
    calc S.w d (derivation_expression_on_quadruple_1 D (max_101 s b)) ^ 2 ≤ p531163 D (S.w d) (max_101 s b) :=
          derivation_value_of_maximal_entry D (S.w d) _ h_loc_11842.ne hw h3 (by rw [(h_le_8100 _).1, he, aev_102])
      _ ≤ distinguished_value_1 D (S.w d) (S.δ d) (max_101 s b) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA := directional_eq_base S (derivation_expression_on_quadruple_1 D (max_101 s b)) (fun d => by
    rw [hI]
    by_cases h : o097893 (S.w d) b < scaled_from_cols_weight_le (S.w d) b ^ 8
    · exact (eighth_root_twist_estimate hR hC hT S a z X hz ha htop i b hb h_loc_12449 h_loc_18809 hG s hs hz2 d h).1
    · exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1
        ((h_mem_2233 d h).2.trans (hbound d)))
  rw [hI] at hA
  intro d
  by_cases h : o097893 (S.w d) b < scaled_from_cols_weight_le (S.w d) b ^ 8
  · obtain ⟨-, hK⟩ := eighth_root_twist_estimate hR hC hT S a z X hz ha htop i b hb h_loc_12449 h_loc_18809 hG s hs hz2 d h
    obtain ⟨he1, intertwine_transformed_operator⟩ := hK (hA d)
    refine ⟨le_antisymm (hbound d) ?_, Or.inr he1⟩
    obtain ⟨-, hxi, -, aev_102⟩ := hdir d
    rw [hxi]
    have hlt : o097893 (S.w d) (max_101 s b) < e721402 (S.w d) (max_101 s b) ^ 8 := by
      rw [(h_le_8100 _).1, ← aev_102]; exact h
    unfold distinguished_value_1
    rw [if_pos hlt, intertwine_transformed_operator]
    exact le_max_right _ _
  · obtain ⟨he, hle⟩ := h_mem_2233 d h
    exact ⟨le_antisymm (hbound d) (by rw [← hA d]; exact hle), Or.inl he⟩

end fermionic_vacuum_relations_3

theorem fermionic_vacuum_relations_3 : FermionicVacuumRelations box_flat_of_top_and_full := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz ha htop i h_loc_12449
  refine ⟨htop.1.1, htop.1.2.1, h_loc_12449, fun d => ?_⟩
  obtain ⟨s, hs, -, -⟩ := h_loc_12449.1
  obtain ⟨-, s', hs', hxi, smo_100, -⟩ := fermionic_vacuum_relations_3.generic_tuple_transform_condition hC hT S a z hz ha i s hs d
  have key : valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (o097893 (S.w d) (pro_100 (algebraMap K F z) i a) = scaled_from_cols_weight_le (S.w d) (pro_100 (algebraMap K F z) i a) ^ 8 ∨
        S.w d (valuation_center_1 D (S.δ d) (pro_100 (algebraMap K F z) i a)) = X) := by
    rcases lt_or_ge (o097893 S.wei_121 (pro_100 (algebraMap K F z) i a)) (scaled_from_cols_weight_le S.wei_121 (pro_100 (algebraMap K F z) i a) ^ 8)
      with h | h
    · have g := fermionic_vacuum_relations_3.eighth_root_frame_comparison hR hC hT S a z X hz ha htop i _ rfl h_loc_12449 h d
      exact ⟨g.1, Or.inr g.2⟩
    · exact fermionic_vacuum_relations_3.eighth_root_threshold_bound hR hC hT S a z X hz ha htop i _ rfl h_loc_12449 h d
  refine ⟨⟨s', hs', ?_, ?_⟩, key.2⟩
  · rw [← hxi]; exact key.1
  · rw [← smo_100]; exact htop.2.2.2 d

end w_arith.ExtValProp

import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace valuation_eq_one_and_power_bound

def NondegenerateAdjointRepresentation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  2 * (a 1 / a 3) ^ 4 * lam D a ^ 2

def exists_bounded_projective_scaling {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  2 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a

def uniform_points_of_uniform_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (exi_101 D a 0 1 / (a 0 * a 1)) * (a 0 / a 1) ^ 8 * (a 1 / a 3) ^ 4

def Q {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  NondegenerateAdjointRepresentation D a * (exists_bounded_projective_scaling D δ a ^ 2 + exists_bounded_projective_scaling D δ a) + uniform_points_of_uniform_bounds D a / 2

theorem log_value_coe_1 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [eta_100]

theorem order_coe_2 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [sum_109]

theorem value_eq_of_coordinates_1 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y) (ho : sum_109 x = sum_109 y) :
    x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [log_value_coe_1, log_value_coe_1] at hl
  rw [order_coe_2, order_coe_2, neg_inj] at ho
  have h : ofLex (Multiplicative.toAdd a) = ofLex (Multiplicative.toAdd b) := Prod.ext hl ho
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem value_coordinates_mul_1 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [← WithZero.coe_mul, log_value_coe_1, log_value_coe_1, log_value_coe_1, order_coe_2, order_coe_2,
    order_coe_2, toAdd_mul]
  exact ⟨rfl, neg_add _ _⟩

theorem value_lt_iff_lex (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y < sum_109 x) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [WithZero.coe_lt_coe, log_value_coe_1, log_value_coe_1, order_coe_2, order_coe_2, neg_lt_neg_iff,
    ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff

theorem value_coordinate_laws (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) :
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y) ∧
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y < sum_109 x))) ∧
    (∀ d g (Y : Γ), sum_109 Y = 0 → (S.wei_121 g < Y → S.w d g < Y) ∧ (Y < S.wei_121 g → Y < S.w d g)) ∧
    (∀ g, g ≠ 0 → (∀ d, S.w d g ≤ S.wei_121 g) →
      ∃ c : K, S.wei_121 (algebraMap K F c) = S.wei_121 g ∧ S.wei_121 (g - algebraMap K F c) < S.wei_121 g) ∧
    ∀ d g h, g ≠ 0 → h ≠ 0 → S.wei_121 (symbol D (S.δ d) g h - symbol D S.δ0 g h) ≤
      S.wei_121 2 * max (S.wei_121 (D g / g)) (S.wei_121 (D h / h)) := by
  refine ⟨value_coordinates_mul_1, value_lt_iff_lex, ?_, ?_, ?_⟩
  · intro d g Y hY
    by_cases hg : g = 0
    · subst hg
      simp only [map_zero]
      exact ⟨id, fun h => absurd h (not_lt_zero)⟩
    have h0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hl := S.size d g
    have ho := S.sum_compl_eq_zero_1 g
    by_cases h_mem_1528 : Y = 0
    · subst h_mem_1528
      exact ⟨fun h => absurd h (not_lt_zero), fun _ => zero_lt_iff.2 hd⟩
    constructor
    · intro h
      rw [value_lt_iff_lex _ _ h0 h_mem_1528, ho, hY] at h
      rw [value_lt_iff_lex _ _ hd h_mem_1528, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
    · intro h
      rw [value_lt_iff_lex _ _ h_mem_1528 h0, ho, hY] at h
      rw [value_lt_iff_lex _ _ h_mem_1528 hd, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
  · intro g hg hle
    obtain ⟨c0, hc0⟩ := S.scale g
    have h0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h_ne_zero_1002 : algebraMap K F c0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hc0
      exact h0 hc0
    have h_loc_22980 : ∀ d, S.w d (algebraMap K F c0) = S.wei_121 g := by
      intro d
      refine value_eq_of_coordinates_1 _ _ ((Valuation.ne_zero_iff _).2 h_ne_zero_1002) h0 ?_ ?_
      · rw [S.size, hc0]
      · rw [S.const, S.sum_compl_eq_zero_1]
    have hreg : ∀ d, S.w d (g / algebraMap K F c0) ≤ 1 := by
      intro d
      rw [map_div₀, h_loc_22980]
      calc S.w d g / S.wei_121 g ≤ S.wei_121 g / S.wei_121 g := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_left (hle d) _
        _ = 1 := div_self h0
    obtain ⟨c1, hc1⟩ := S.regular _ hreg
    have hq : S.wei_121 (g / algebraMap K F c0) = 1 := by
      rw [map_div₀, ← hc0, div_self h0]
    have h_loc_23871 : S.wei_121 (algebraMap K F c1) = 1 := by
      rw [← hq]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap, hq]
      exact hc1
    refine ⟨c0 * c1, ?_, ?_⟩
    · rw [map_mul, map_mul, h_loc_23871, mul_one, hc0]
    · have he : g - algebraMap K F (c0 * c1) =
          algebraMap K F c0 * (g / algebraMap K F c0 - algebraMap K F c1) := by
        rw [map_mul]
        field_simp
      rw [he, map_mul, ← hc0]
      calc S.wei_121 g * S.wei_121 (g / algebraMap K F c0 - algebraMap K F c1) < S.wei_121 g * 1 :=
            mul_lt_mul_of_pos_left hc1 (zero_lt_iff.2 h0)
        _ = S.wei_121 g := mul_one _
  · intro d g h hg hh
    obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : S.wei_121 ((2 : ℕ) : F) = S.wei_121 2 := by norm_num
    have key : symbol D (S.δ d) g h - symbol D S.δ0 g h =
        (S.δ d g - S.δ0 g - φ * D g) / g * (D h / h) -
          (S.δ d h - S.δ0 h - φ * D h) / h * (D g / g) := by
      unfold symbol
      field_simp
      ring
    have norm_sq_mul_pow_le_sum_of_squares : ∀ x : F, x ≠ 0 → S.wei_121 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.wei_121 2 := by
      intro x hx
      have hx0 : S.wei_121 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      rw [map_div₀, div_eq_mul_inv]
      calc S.wei_121 (S.δ d x - S.δ0 x - φ * D x) * (S.wei_121 x)⁻¹ ≤ S.wei_121 2 * S.wei_121 x * (S.wei_121 x)⁻¹ := by
            refine mul_le_mul_left ?_ _
            rw [← h2]
            exact hφ x
        _ = S.wei_121 2 := mul_inv_cancel_right₀ hx0 _
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul_left (norm_sq_mul_pow_le_sum_of_squares g hg) _).trans (mul_le_mul_right (le_max_right _ _) _)
    · rw [map_mul]
      exact (mul_le_mul_left (norm_sq_mul_pow_le_sum_of_squares h hh) _).trans (mul_le_mul_right (le_max_left _ _) _)

theorem coordinates_div
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y)
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x / y) = eta_100 x - eta_100 y ∧ sum_109 (x / y) = sum_109 x - sum_109 y := by
  obtain ⟨h1, h2⟩ := hmul (x / y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h1 h2
  constructor <;> linarith

theorem valuation_coordinates_one
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y) :
    eta_100 1 = 0 ∧ sum_109 1 = 0 := by
  obtain ⟨h1, h2⟩ := hmul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1 h2
  constructor <;> linarith

theorem value_coordinates_pow_1
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y)
    {x : Γ} (hx : x ≠ 0) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x ∧ sum_109 (x ^ n) = n * sum_109 x := by
  induction n with
  | zero => simpa using valuation_coordinates_one hmul
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hmul (x ^ n) x (pow_ne_zero n hx) hx
    rw [pow_succ, h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem lt_of_log_lt_of_lex
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y < sum_109 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : eta_100 x < eta_100 y) : x < y :=
  (hlt x y hx hy).2 (Or.inl h)

theorem real_coord_mono_of_ne_zero
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y < sum_109 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  by_contra h'
  exact absurd h (not_le.2 (lt_of_log_lt_of_lex hlt hy hx (not_le.mp h')))

theorem real_coord_lt_of_order
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y < sum_109 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (finite_criterion_of_specialization : sum_109 x = sum_109 y) (h : x < y) : eta_100 x < eta_100 y := by
  rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
  · exact h'
  · omega

theorem coordinates_injective_of_lex_order
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y < sum_109 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y) (ho : sum_109 x = sum_109 y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega

theorem ratio_multiplier_max_1
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y < sum_109 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (max x y) = max (eta_100 x) (eta_100 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (real_coord_mono_of_ne_zero hlt hx hy h)]
  · rw [max_eq_left h, max_eq_left (real_coord_mono_of_ne_zero hlt hy hx h)]

theorem sum_compl_max_eq_zero {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem sup_fin_four_eq_max_max (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]
  simp [Finset.sup_insert, max_assoc]

theorem block_height_of_ratio_lt_one {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) (h : e721402 v a < 1) : scaled_from_cols_weight_le v a = e721402 v a ∧ e721402 v (exi_116 a) = 1 := by
  have height_cons_one_le_sum : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hnA : n746359 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    sup_fin_four_eq_max_max fun i => v (a i)
  have h23 : max (v (a 2)) (v (a 3)) ≠ 0 := hm _ _ (height_cons_one_le_sum 2) (height_cons_one_le_sum 3)
  have h_lt_299 : max (v (a 0)) (v (a 1)) < max (v (a 2)) (v (a 3)) := by
    by_contra hc
    have he : n746359 v a = max (v (a 0)) (v (a 1)) := by
      rw [hnA]; exact max_eq_left (not_lt.mp hc)
    have hei_103 : max (v (a 0)) (v (a 1)) ≠ 0 := hm _ _ (height_cons_one_le_sum 0) (height_cons_one_le_sum 1)
    have h1 : e721402 v a = 1 := by unfold e721402; rw [he]; exact div_self hei_103
    rw [h1] at h; exact lt_irrefl _ h
  constructor
  · unfold scaled_from_cols_weight_le e721402; rw [min_eq_left (le_of_lt h_lt_299)]
  · have h_le_3333 : n746359 v (exi_116 a) = max (max (v (a 2)) (v (a 3))) (max (v (a 0)) (v (a 1))) :=
      sup_fin_four_eq_max_max fun i => v (exi_116 a i)
    unfold e721402
    rw [h_le_3333, max_eq_left (le_of_lt h_lt_299)]
    exact div_self h23

theorem value_order_coordinates
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y < sum_109 x)))
    {F : Type} [Field F] (v wei_121 : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : loc_100 a ≠ 0) (M N : ℝ) (hM : M = max (eta_100 (wei_121 (a 0))) (eta_100 (wei_121 (a 1))))
    (hN : N = max M (max (eta_100 (wei_121 (a 2))) (eta_100 (wei_121 (a 3)))))
    (wed_100 : ∀ g, eta_100 (v g) = eta_100 (wei_121 g)) :
    n746359 v a ≠ 0 ∧ eta_100 (n746359 v a) = N ∧ e721402 v a ≠ 0 ∧ eta_100 (e721402 v a) = M - N ∧ o097893 v a ≠ 0 ∧
      eta_100 (o097893 v a) = eta_100 (wei_121 (loc_100 a)) - 8 * N := by
  have height_cons_one_le_sum : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hei_103 := hm _ _ (height_cons_one_le_sum 0) (height_cons_one_le_sum 1)
  have h23 := hm _ _ (height_cons_one_le_sum 2) (height_cons_one_le_sum 3)
  have hnA : n746359 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    sup_fin_four_eq_max_max fun i => v (a i)
  have form_nonneg_of_mem : n746359 v a ≠ 0 := by rw [hnA]; exact hm _ _ hei_103 h23
  have h_le_912 : eta_100 (max (v (a 0)) (v (a 1))) = M := by
    rw [ratio_multiplier_max_1 hlt (height_cons_one_le_sum 0) (height_cons_one_le_sum 1), wed_100, wed_100, hM]
  have h_ne_zero_180 : eta_100 (n746359 v a) = N := by
    rw [hnA, ratio_multiplier_max_1 hlt hei_103 h23, h_le_912, ratio_multiplier_max_1 hlt (height_cons_one_le_sum 2) (height_cons_one_le_sum 3), wed_100, wed_100, hN]
  have analytic_polynomial_condition_of_special_linear : v (loc_100 a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have hp0 : n746359 v a ^ 8 ≠ 0 := pow_ne_zero 8 form_nonneg_of_mem
  refine ⟨form_nonneg_of_mem, h_ne_zero_180, div_ne_zero hei_103 form_nonneg_of_mem, ?_, div_ne_zero analytic_polynomial_condition_of_special_linear hp0, ?_⟩
  · unfold e721402; rw [(coordinates_div hmul hei_103 form_nonneg_of_mem).1, h_le_912, h_ne_zero_180]
  · unfold o097893; rw [(coordinates_div hmul analytic_polynomial_condition_of_special_linear hp0).1, wed_100, (value_coordinates_pow_1 hmul form_nonneg_of_mem 8).1, h_ne_zero_180]; norm_num

theorem quadruple_valuation_estimate
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y)
    {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : loc_100 a ≠ 0) (h0 : ∀ g, sum_109 (v g) = 0) : sum_109 (e721402 v a) = 0 ∧ sum_109 (o097893 v a) = 0 := by
  have height_cons_one_le_sum : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hei_103 := hm _ _ (height_cons_one_le_sum 0) (height_cons_one_le_sum 1)
  have hnA : n746359 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    sup_fin_four_eq_max_max fun i => v (a i)
  have form_nonneg_of_mem : n746359 v a ≠ 0 := by rw [hnA]; exact hm _ _ hei_103 (hm _ _ (height_cons_one_le_sum 2) (height_cons_one_le_sum 3))
  have analytic_polynomial_condition_of_special_linear : v (loc_100 a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have h_loc_18313 : sum_109 (max (v (a 0)) (v (a 1))) = 0 := sum_compl_max_eq_zero (h0 _) (h0 _)
  have h_lt_589 : sum_109 (n746359 v a) = 0 := by
    rw [hnA]; exact sum_compl_max_eq_zero h_loc_18313 (sum_compl_max_eq_zero (h0 _) (h0 _))
  constructor
  · unfold e721402; rw [(coordinates_div hmul hei_103 form_nonneg_of_mem).2, h_loc_18313, h_lt_589]; rfl
  · unfold o097893
    rw [(coordinates_div hmul analytic_polynomial_condition_of_special_linear (pow_ne_zero 8 form_nonneg_of_mem)).2, h0, (value_coordinates_pow_1 hmul form_nonneg_of_mem 8).2, h_lt_589]; rfl

theorem full_valuation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (h : e721402 v a < 1) (hf : Full_1 D v δ a X) (hnb : o097893 v a ≠ scaled_from_cols_weight_le v a ^ 8) :
    measure_regular_on D v δ a ∧ distinguished_value_1 D v δ a = X ^ 2 ∧ valuation_threshold D v δ a ≤ v 2 * X ∧ v (valuation_center_1 D δ a) = X := by
  obtain ⟨⟨s, hr, hz, hme_111⟩, exists_linear_derivation_matrix⟩ := hf
  cases s with
  | true =>
    exfalso
    have hs : max_101 true a = exi_116 a := by simp [max_101]
    have hnot : ¬ e721402 v (exi_116 a) < 1 := by rw [(block_height_of_ratio_lt_one v a ha h).2]; exact lt_irrefl 1
    rw [hs] at hr
    simp only [measure_regular_on, hnot, ↓reduceIte] at hr
    have idempotent_1 : exi_116 (exi_116 a) = a := by funext i; fin_cases i <;> rfl
    rw [idempotent_1] at hr
    exact absurd hr.1 (ne_of_lt h)
  | false =>
    have hs : max_101 false a = a := by simp [max_101]
    rw [hs] at hr hz hme_111
    exact ⟨hr, hz, hme_111, exists_linear_derivation_matrix.resolve_left hnb⟩


theorem generic_fiber_flatness_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hme_100 : Com_101 D a) (exists_chain_preimage : Flat S a X) (hst : analytic_local_section_condition_1 S a L) (hem : e721402 S.wei_121 a < 1)
    (form_nonneg_of_mem : ¬ SquareCornerBounds S.wei_121 a) (hn : SquareCornerBounds (S.w d0) a) :
    (∀ d, S.w d 2 < 1 ∧ e721402 (S.w d) a < 1 ∧ measure_regular_on D (S.w d) (S.δ d) a ∧
      distinguished_value_1 D (S.w d) (S.δ d) a = X ^ 2 ∧ valuation_threshold D (S.w d) (S.δ d) a ≤ S.w d 2 * X ∧
      S.w d (valuation_center_1 D (S.δ d) a) = X) ∧
    S.wei_121 (a 0) = S.wei_121 (a 1) ∧ o097893 S.wei_121 a = S.wei_121 4 * e721402 S.wei_121 a ^ 8 ∧ measure_regular_on D S.wei_121 S.δ0 a ∧
      distinguished_value_1 D S.wei_121 S.δ0 a = X ^ 2 ∧ valuation_threshold D S.wei_121 S.δ0 a ≤ S.wei_121 2 * X ∧ S.wei_121 (valuation_center_1 D S.δ0 a) = X := by
  obtain ⟨hmul, hlt, -⟩ := value_coordinate_laws K F D S
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha := hme_100.ne
  have hbe : loc_100 a ≠ 0 := sub_ne_zero.mpr hme_100.off.1
  obtain ⟨M, hM⟩ : ∃ M, M = max (eta_100 (S.wei_121 (a 0))) (eta_100 (S.wei_121 (a 1))) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max M (max (eta_100 (S.wei_121 (a 2))) (eta_100 (S.wei_121 (a 3)))) := ⟨_, rfl⟩
  have log_height_le_of_size_bound := fun (v : Valuation F Γ) (wed_100 : ∀ g, eta_100 (v g) = eta_100 (S.wei_121 g)) =>
    value_order_coordinates hmul hlt v S.wei_121 a ha hbe M N hM hN wed_100
  obtain ⟨-, -, he0, h_le_5681, analytic_polynomial_condition_of_special_linear, h_ne_zero_494⟩ := log_height_le_of_size_bound S.wei_121 fun _ => rfl
  obtain ⟨h_loc_10754, h_loc_25128⟩ := quadruple_valuation_estimate hmul S.wei_121 a ha hbe S.sum_compl_eq_zero_1
  have bounded_field_representation_one := valuation_coordinates_one hmul
  have eval2_smul_of_is_homogeneous : S.wei_121 2 < 1 := by simpa using S.small
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h4 : (4 : F) ≠ 0 := by norm_num
  have exists_norm_reduction : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hL2 : eta_100 (S.wei_121 2) < 0 := by
    have h := real_coord_lt_of_order hlt exists_norm_reduction one_ne_zero (by rw [S.sum_compl_eq_zero_1, bounded_field_representation_one.2]) eval2_smul_of_is_homogeneous
    rwa [bounded_field_representation_one.1] at h
  have exponential_coordinates : eta_100 (S.wei_121 4) < 0 := by
    have h_loc_5346 : (4 : F) = 2 * 2 := by norm_num
    rw [h_loc_5346, map_mul, (hmul _ _ exists_norm_reduction exists_norm_reduction).1]; linarith
  have hMN : M - N < 0 := by
    have h := real_coord_lt_of_order hlt he0 one_ne_zero (by rw [h_loc_10754, bounded_field_representation_one.2]) hem
    rwa [h_le_5681, bounded_field_representation_one.1] at h
  have h_lt_171 : ∀ d, e721402 (S.w d) a < 1 := fun d => by
    obtain ⟨-, -, he, hle, -, -⟩ := log_height_le_of_size_bound (S.w d) (S.size d)
    exact lt_of_log_lt_of_lex hlt he one_ne_zero (by rw [hle, bounded_field_representation_one.1]; exact hMN)
  have noe_100 : ∀ v : Valuation F Γ, (∀ g, eta_100 (v g) = eta_100 (S.wei_121 g)) → e721402 v a < 1 →
      v 4 * scaled_from_cols_weight_le v a ^ 8 ≠ 0 ∧ eta_100 (v 4 * scaled_from_cols_weight_le v a ^ 8) = eta_100 (S.wei_121 4) + 8 * (M - N) := by
    intro v wed_100 h
    obtain ⟨-, -, he, hle, -, -⟩ := log_height_le_of_size_bound v wed_100
    have hlo_139 : v 4 ≠ 0 := (Valuation.ne_zero_iff _).2 h4
    rw [(block_height_of_ratio_lt_one v a ha h).1]
    refine ⟨mul_ne_zero hlo_139 (pow_ne_zero 8 he), ?_⟩
    rw [(hmul _ _ hlo_139 (pow_ne_zero 8 he)).1, (value_coordinates_pow_1 hmul he 8).1, hle, wed_100]; norm_num
  have hlo_102 : eta_100 (S.wei_121 (loc_100 a)) - 8 * N = eta_100 (S.wei_121 4) + 8 * (M - N) := by
    obtain ⟨tan_101, h_lt_1202⟩ := noe_100 S.wei_121 (fun _ => rfl) hem
    obtain ⟨h_loc_3709, h_le_931⟩ := noe_100 (S.w d0) (S.size d0) (h_lt_171 d0)
    obtain ⟨-, -, -, -, h_loc_18012, h_arg_3627⟩ := log_height_le_of_size_bound (S.w d0) (S.size d0)
    have h_loc_4055 : ¬ o097893 S.wei_121 a < S.wei_121 4 * scaled_from_cols_weight_le S.wei_121 a ^ 8 := form_nonneg_of_mem
    have hn' : o097893 (S.w d0) a < S.w d0 4 * scaled_from_cols_weight_le (S.w d0) a ^ 8 := hn
    have ist_101 := real_coord_mono_of_ne_zero hlt tan_101 analytic_polynomial_condition_of_special_linear (not_lt.mp h_loc_4055)
    have ite_101 := real_coord_mono_of_ne_zero hlt h_loc_18012 h_loc_3709 (le_of_lt hn')
    rw [h_lt_1202, h_ne_zero_494] at ist_101
    rw [h_le_931, h_arg_3627] at ite_101
    linarith
  have hnb : ∀ v : Valuation F Γ, (∀ g, eta_100 (v g) = eta_100 (S.wei_121 g)) → e721402 v a < 1 →
      o097893 v a ≠ scaled_from_cols_weight_le v a ^ 8 := by
    intro v wed_100 h heq
    obtain ⟨-, -, he, hle, -, hlb⟩ := log_height_le_of_size_bound v wed_100
    rw [(block_height_of_ratio_lt_one v a ha h).1] at heq
    have hl := congrArg eta_100 heq
    rw [hlb, (value_coordinates_pow_1 hmul he 8).1, hle] at hl
    push_cast at hl
    linarith
  have hc := full_valuation_estimate D S.wei_121 S.δ0 a X ha hem exists_chain_preimage.2.2.1 (hnb S.wei_121 (fun _ => rfl) hem)
  have h_loc_16533 : o097893 S.wei_121 a = S.wei_121 4 * e721402 S.wei_121 a ^ 8 := by
    obtain ⟨tan_101, h_lt_1202⟩ := noe_100 S.wei_121 (fun _ => rfl) hem
    rw [(block_height_of_ratio_lt_one S.wei_121 a ha hem).1] at tan_101 h_lt_1202
    refine coordinates_injective_of_lex_order hlt analytic_polynomial_condition_of_special_linear tan_101 (by rw [h_ne_zero_494, h_lt_1202]; linarith) ?_
    rw [h_loc_25128, (hmul _ _ ((Valuation.ne_zero_iff _).2 h4) (pow_ne_zero 8 he0)).2, S.sum_compl_eq_zero_1,
      (value_coordinates_pow_1 hmul he0 8).2, h_loc_10754]
    simp
  have hei_103 : S.wei_121 (a 0) = S.wei_121 (a 1) := by
    have hx0 : S.wei_121 (a 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 0)
    have hx1 : S.wei_121 (a 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 1)
    have p0 := (value_coordinates_pow_1 hmul hx0 8).1
    have p1 := (value_coordinates_pow_1 hmul hx1 8).1
    by_contra eva_108
    rcases lt_or_gt_of_ne eva_108 with hl | hl
    · have hlg := real_coord_lt_of_order hlt hx0 hx1 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hl
      have h_loc_9582 : S.wei_121 (a 0 ^ 8) < S.wei_121 (a 1 ^ 8) := by
        rw [map_pow, map_pow]
        exact lt_of_log_lt_of_lex hlt (pow_ne_zero 8 hx0) (pow_ne_zero 8 hx1)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.wei_121 (loc_100 a) = S.wei_121 (a 1 ^ 8) := S.wei_121.map_sub_eq_of_lt_right h_loc_9582
      rw [hb, map_pow, p1, hM, max_eq_right (le_of_lt hlg)] at hlo_102
      push_cast at hlo_102
      linarith
    · have hlg := real_coord_lt_of_order hlt hx1 hx0 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hl
      have h_loc_9582 : S.wei_121 (a 1 ^ 8) < S.wei_121 (a 0 ^ 8) := by
        rw [map_pow, map_pow]
        exact lt_of_log_lt_of_lex hlt (pow_ne_zero 8 hx1) (pow_ne_zero 8 hx0)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.wei_121 (loc_100 a) = S.wei_121 (a 0 ^ 8) := S.wei_121.map_sub_eq_of_lt_left h_loc_9582
      rw [hb, map_pow, p0, hM, max_eq_left (le_of_lt hlg)] at hlo_102
      push_cast at hlo_102
      linarith
  refine ⟨fun d => ?_, hei_103, h_loc_16533, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have has_deriv_at_linear_mul_difference : S.w d 2 < 1 := lt_of_log_lt_of_lex hlt ((Valuation.ne_zero_iff _).2 h2) one_ne_zero
    (by rw [S.size, bounded_field_representation_one.1]; exact hL2)
  obtain ⟨r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := full_valuation_estimate D (S.w d) (S.δ d) a X ha (h_lt_171 d) (exists_chain_preimage.2.2.2 d)
    (hnb _ (S.size d) (h_lt_171 d))
  exact ⟨has_deriv_at_linear_mul_difference, h_lt_171 d, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩

theorem real_coord_le_of_left_ne_zero {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  have hy : y ≠ 0 := by
    rintro rfl; exact hx (le_antisymm h zero_le)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := by
    exact_mod_cast h
  exact (Prod.Lex.le_iff'.mp h').1

theorem sum_compl_coordinates_add_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem value_ext_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y) (ho : sum_109 x = sum_109 y) :
    x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem value_coordinates_div {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x / y) = eta_100 x - eta_100 y ∧ sum_109 (x / y) = sum_109 x - sum_109 y := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := sum_compl_coordinates_add_1 hq hy
  rw [div_mul_cancel₀ x hy] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem lex_coordinates_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    eta_100 (x ^ n) = n * eta_100 x ∧ sum_109 (x ^ n) = n * sum_109 x := by
  induction n with
  | zero =>
    have h := sum_compl_coordinates_add_1 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  | succ n ih =>
    rw [pow_succ, (sum_compl_coordinates_add_1 (pow_ne_zero n hx) hx).1,
      (sum_compl_coordinates_add_1 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem sum_compl_mul_eq_zero {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x * y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simpa [h1] using hy
  rw [(sum_compl_coordinates_add_1 h0 h1).2, hx, hy, add_zero]

theorem sum_compl_div_eq_zero {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x / y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simp [h1, sum_109]
  rw [(value_coordinates_div h0 h1).2, hx, hy, sub_zero]

theorem sum_compl_pow_eq_zero_1 {x : Γ} (hx : sum_109 x = 0) (n : ℕ) : sum_109 (x ^ n) = 0 := by
  induction n with
  | zero =>
    by_cases h0 : (1 : Γ) = 0
    · exact absurd h0 one_ne_zero
    have h := (sum_compl_coordinates_add_1 h0 h0).2
    rw [one_mul] at h
    simp only [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact sum_compl_mul_eq_zero ih hx

theorem ratio_multiplier_sup_congr {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (hz : ∀ i, f i = 0 ↔ g i = 0) (hl : ∀ i, eta_100 (f i) = eta_100 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ eta_100 (s.sup f) = eta_100 (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, h_ne_zero_181⟩ := Finset.exists_mem_eq_sup s hs g
  have hb : f j ≤ f i := hfi ▸ Finset.le_sup hj
  have ha : g i ≤ g j := h_ne_zero_181 ▸ Finset.le_sup hi
  rw [hfi, h_ne_zero_181]
  by_cases h0 : f i = 0
  · have h_loc_7991 : f j = 0 := le_antisymm (h0 ▸ hb) zero_le
    have h_ne_zero_197 : g j = 0 := (hz j).mp h_loc_7991
    simp [h0, h_ne_zero_197]
  · have hgi : g i ≠ 0 := fun h => h0 ((hz i).mpr h)
    have h_ne_zero_197 : g j ≠ 0 := fun h => hgi (le_antisymm (h ▸ ha) zero_le)
    have h_loc_7991 : f j ≠ 0 := fun h => h_ne_zero_197 ((hz j).mp h)
    refine ⟨⟨fun h => absurd h h0, fun h => absurd h h_ne_zero_197⟩, ?_⟩
    have h1 := real_coord_le_of_left_ne_zero h_loc_7991 hb
    have h2 := real_coord_le_of_left_ne_zero hgi ha
    rw [hl i] at h1 ⊢; rw [hl j] at h1
    linarith

theorem max_coordinate_congr {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x')
    (hy : (y = 0 ↔ y' = 0) ∧ eta_100 y = eta_100 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ eta_100 (max x y) = eta_100 (max x' y') := by
  have h := ratio_multiplier_sup_congr Finset.univ Finset.univ_nonempty (fun b : Bool => if b then x else y)
    (fun b => if b then x' else y') (by intro b; cases b <;> simp [hx.1, hy.1])
    (by intro b; cases b <;> simp [hx.2, hy.2])
  simpa [Fintype.univ_bool, max_comm] using h

theorem ratio_multiplier_mul_congr {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x')
    (hy : (y = 0 ↔ y' = 0) ∧ eta_100 y = eta_100 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ eta_100 (x * y) = eta_100 (x' * y') := by
  refine ⟨by simp [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have h_loc_23187 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_loc_21736 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(sum_compl_coordinates_add_1 h0 h1).1, (sum_compl_coordinates_add_1 h_loc_23187 h_loc_21736).1, hx.2, hy.2]

theorem first_coordinate_pow_congr {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ eta_100 (x ^ n) = eta_100 (x' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using ratio_multiplier_mul_congr ih hx

theorem first_coordinate_div_congr {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x')
    (hy : (y = 0 ↔ y' = 0) ∧ eta_100 y = eta_100 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ eta_100 (x / y) = eta_100 (x' / y') := by
  refine ⟨by simp [div_eq_zero_iff, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have h_loc_23187 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_loc_21736 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(value_coordinates_div h0 h1).1, (value_coordinates_div h_loc_23187 h_loc_21736).1, hx.2, hy.2]

theorem flat_fiber_direction_bound (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hme_100 : Com_101 D a) (exists_chain_preimage : Flat S a X) (hst : analytic_local_section_condition_1 S a L) (hem : e721402 S.wei_121 a < 1)
    (form_nonneg_of_mem : ¬ SquareCornerBounds S.wei_121 a) (hn : SquareCornerBounds (S.w d0) a)
    (hb : distinguished_value_1 D (S.w d0) (S.δ d0) a ≤ (S.w d0 2 * (e721402 (S.w d0) a * f670928 D (S.w d0) a) ^ 2) ^ 2) :
    X = S.wei_121 2 * e721402 S.wei_121 a ^ 4 * L ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnb, -, h_loc_8439, -, -⟩ := generic_fiber_flatness_estimate K F D S a X L d0 hme_100 exists_chain_preimage hst hem form_nonneg_of_mem hn
  obtain ⟨-, -, -, h_diff_64, -, -⟩ := hdir d0
  obtain ⟨hX, h_loc_23015, -⟩ := exists_chain_preimage
  have hw : ∀ g, (S.w d0 g = 0 ↔ S.wei_121 g = 0) ∧ eta_100 (S.w d0 g) = eta_100 (S.wei_121 g) :=
    fun g => ⟨by simp, S.size d0 g⟩
  have h_loc_4978 := ratio_multiplier_sup_congr Finset.univ Finset.univ_nonempty (fun i => S.w d0 (a i))
    (fun i => S.wei_121 (a i)) (fun i => (hw _).1) (fun i => (hw _).2)
  have h_loc_22050 : (e721402 (S.w d0) a = 0 ↔ e721402 S.wei_121 a = 0) ∧ eta_100 (e721402 (S.w d0) a) = eta_100 (e721402 S.wei_121 a) :=
    first_coordinate_div_congr (max_coordinate_congr (hw _) (hw _)) h_loc_4978
  have h_loc_4793 : (f670928 D (S.w d0) a = 0 ↔ f670928 D S.wei_121 a = 0) ∧ eta_100 (f670928 D (S.w d0) a) = eta_100 (f670928 D S.wei_121 a) :=
    first_coordinate_div_congr (ratio_multiplier_sup_congr Finset.univ Finset.univ_nonempty _ _ (fun q => (hw _).1)
      (fun q => (hw _).2)) (first_coordinate_pow_congr h_loc_4978 2)
  have h_loc_13004 := ratio_multiplier_mul_congr (hw 2) (first_coordinate_pow_congr (ratio_multiplier_mul_congr h_loc_22050 h_loc_4793) 2)
  have ha0 : S.wei_121 (a 0) ≠ 0 := by simpa using hme_100.ne 0
  have hnA : n746359 S.wei_121 a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0)
    (Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ 0)))
  have hM : max (S.wei_121 (a 0)) (S.wei_121 (a 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0) (le_max_left _ _))
  have h_ne_zero_364 : e721402 S.wei_121 a ≠ 0 := div_ne_zero hM hnA
  have mat_106 : S.wei_121 (exi_101 D a 0 1) ≠ 0 := by simpa using hme_100.mat_109 0 1 (by decide)
  have h_lt_475 : f670928 D S.wei_121 a ≠ 0 := by
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr mat_106) ?_)) (pow_ne_zero _ hnA)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
  have hbe : S.wei_121 (loc_100 a) ≠ 0 := by
    simpa [loc_100, sub_eq_zero] using hme_100.off.1
  have h_ne_zero_1225 : o097893 S.wei_121 a ≠ 0 := div_ne_zero hbe (pow_ne_zero _ hnA)
  have h2 : S.wei_121 2 ≠ 0 := by simp
  have aev_102 : scaled_from_cols_weight_le S.wei_121 a = e721402 S.wei_121 a := by
    have hlt : max (S.wei_121 (a 0)) (S.wei_121 (a 1)) < n746359 S.wei_121 a :=
      (div_lt_one₀ (zero_lt_iff.mpr hnA)).mp hem
    unfold scaled_from_cols_weight_le e721402
    rw [min_eq_left]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    have hi' : n746359 S.wei_121 a = S.wei_121 (a i) := hi
    fin_cases i
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_left _ _))
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_right _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_left _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_right _ _))
  have hL : L = f670928 D S.wei_121 a / e721402 S.wei_121 a := by
    rw [← hst.1]; unfold derivation_embedding_entry; rw [aev_102]
  have h_lt_325 : L ≠ 0 := hL ▸ div_ne_zero h_lt_475 h_ne_zero_364
  have h4 : S.wei_121 4 = S.wei_121 2 * S.wei_121 2 := by rw [← map_mul]; norm_num
  have h_loc_18130 : eta_100 L = eta_100 (f670928 D S.wei_121 a) - eta_100 (e721402 S.wei_121 a) := hL ▸ (value_coordinates_div h_lt_475 h_ne_zero_364).1
  have h_loc_3214 : eta_100 (o097893 S.wei_121 a) = 2 * eta_100 (S.wei_121 2) + 8 * eta_100 (e721402 S.wei_121 a) := by
    rw [hnb, h4, (sum_compl_coordinates_add_1 (mul_ne_zero h2 h2) (pow_ne_zero _ h_ne_zero_364)).1,
      (sum_compl_coordinates_add_1 h2 h2).1, (lex_coordinates_pow h_ne_zero_364 8).1]
    push_cast; ring
  have hpos : p531163 D S.wei_121 a ≤ X ^ 2 := by
    rw [← h_loc_8439]; unfold distinguished_value_1; exact le_max_of_le_left (le_max_right _ _)
  have h_loc_9606 : eta_100 (p531163 D S.wei_121 a) = 4 * eta_100 (f670928 D S.wei_121 a) + eta_100 (o097893 S.wei_121 a) -
      4 * eta_100 (e721402 S.wei_121 a) := by
    unfold p531163
    rw [← hnb, max_self,
      (value_coordinates_div (mul_ne_zero (pow_ne_zero _ h_lt_475) (pow_ne_zero _ h_ne_zero_1225))
        (mul_ne_zero (pow_ne_zero _ h_ne_zero_364) h_ne_zero_1225)).1,
      (sum_compl_coordinates_add_1 (pow_ne_zero _ h_lt_475) (pow_ne_zero _ h_ne_zero_1225)).1,
      (sum_compl_coordinates_add_1 (pow_ne_zero _ h_ne_zero_364) h_ne_zero_1225).1, (lex_coordinates_pow h_lt_475 4).1,
      (lex_coordinates_pow h_ne_zero_1225 2).1, (lex_coordinates_pow h_ne_zero_364 4).1]
    push_cast; ring
  have h_loc_17620 : p531163 D S.wei_121 a ≠ 0 := by
    unfold p531163
    rw [← hnb, max_self]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h_lt_475) (pow_ne_zero _ h_ne_zero_1225))
      (mul_ne_zero (pow_ne_zero _ h_ne_zero_364) h_ne_zero_1225)
  have hlo := real_coord_le_of_left_ne_zero h_loc_17620 hpos
  rw [(lex_coordinates_pow hX 2).1, h_loc_9606, h_loc_3214] at hlo
  have height_linear_forms_le := hb
  rw [h_diff_64] at height_linear_forms_le
  have h_ne_zero_699 : S.w d0 2 * (e721402 (S.w d0) a * f670928 D (S.w d0) a) ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at height_linear_forms_le
    exact pow_ne_zero 2 hX (le_antisymm height_linear_forms_le zero_le)
  have hhi := real_coord_le_of_left_ne_zero (pow_ne_zero _ hX) height_linear_forms_le
  rw [(lex_coordinates_pow hX 2).1, (lex_coordinates_pow h_ne_zero_699 2).1, h_loc_13004.2,
    (sum_compl_coordinates_add_1 h2 (pow_ne_zero _ (mul_ne_zero h_ne_zero_364 h_lt_475))).1,
    (lex_coordinates_pow (mul_ne_zero h_ne_zero_364 h_lt_475) 2).1, (sum_compl_coordinates_add_1 h_ne_zero_364 h_lt_475).1] at hhi
  have h_loc_18467 : ∀ {ι : Type} (f : ι → F) (s : Finset ι), sum_109 (s.sup fun i => S.wei_121 (f i)) = 0 := by
    intro ι f s
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs, sum_109]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup s hs (fun i => S.wei_121 (f i))
    rw [hi]; exact S.sum_compl_eq_zero_1 _
  have h_loc_14515 : sum_109 (e721402 S.wei_121 a) = 0 := by
    unfold e721402
    refine sum_compl_div_eq_zero ?_ (h_loc_18467 a Finset.univ)
    rcases max_choice (S.wei_121 (a 0)) (S.wei_121 (a 1)) with h | h <;> rw [h] <;> exact S.sum_compl_eq_zero_1 _
  have h_loc_14090 : sum_109 (f670928 D S.wei_121 a) = 0 := by
    unfold f670928
    exact sum_compl_div_eq_zero (h_loc_18467 (fun q : Fin 4 × Fin 4 => exi_101 D a q.1 q.2) Finset.univ)
      (sum_compl_pow_eq_zero_1 (h_loc_18467 a Finset.univ) 2)
  have h_loc_14323 : sum_109 L = 0 := hL ▸ sum_compl_div_eq_zero h_loc_14090 h_loc_14515
  have h_mem_1528 : S.wei_121 2 * e721402 S.wei_121 a ^ 4 * L ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ h_ne_zero_364)) (pow_ne_zero _ h_lt_325)
  have h_loc_2689 : eta_100 (S.wei_121 2 * e721402 S.wei_121 a ^ 4 * L ^ 2) =
      eta_100 (S.wei_121 2) + 4 * eta_100 (e721402 S.wei_121 a) + 2 * eta_100 L := by
    rw [(sum_compl_coordinates_add_1 (mul_ne_zero h2 (pow_ne_zero _ h_ne_zero_364)) (pow_ne_zero _ h_lt_325)).1,
      (sum_compl_coordinates_add_1 h2 (pow_ne_zero _ h_ne_zero_364)).1, (lex_coordinates_pow h_ne_zero_364 4).1,
      (lex_coordinates_pow h_lt_325 2).1]
    push_cast; ring
  have h_loc_23669 : sum_109 (S.wei_121 2 * e721402 S.wei_121 a ^ 4 * L ^ 2) = 0 :=
    sum_compl_mul_eq_zero (sum_compl_mul_eq_zero (S.sum_compl_eq_zero_1 2) (sum_compl_pow_eq_zero_1 h_loc_14515 4)) (sum_compl_pow_eq_zero_1 h_loc_14323 2)
  refine value_ext_2 hX h_mem_1528 ?_ (by rw [h_loc_23015, h_loc_23669])
  rw [h_loc_2689, h_loc_18130]
  push_cast at hlo hhi
  linarith

theorem local_derivation_estimate (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (hme_100 : Com_101 D a)
    (hem : e721402 w a < 1) (h_loc_1568 : measure_regular_on D w δ a) (hb : o097893 w a < w 2 * e721402 w a ^ 8) :
    w (a 0) = w (a 1) ∧ w (a 2) = n746359 w a ∧ w (a 3) = n746359 w a ∧ w (lam D a) * e721402 w a = f670928 D w a ∧
      w (exi_101 D a 2 3) ≤ max (e721402 w a ^ 6 * w (exi_101 D a 0 1)) (o097893 w a * w (lam D a) * n746359 w a ^ 2) := by
  unfold measure_regular_on at h_loc_1568
  simp only [hem, ↓reduceIte] at h_loc_1568
  have h_le_8055 := h_loc_1568.1
  clear h_loc_1568
  unfold e721402 o097893 at hb ⊢
  unfold e721402 at hem
  unfold exists_factorial_unit_bound e721402 f670928 at h_le_8055
  unfold f670928
  set N := n746359 w a with h_loc_22791
  set T := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2) with h_arg_14208
  have eva_108 := hme_100.ne
  have hle : ∀ i, w (a i) ≤ N := fun i => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (a i) := fun i => (Valuation.pos_iff w).2 (eva_108 i)
  have h_le_1119 : 0 < N := lt_of_lt_of_le (hpos 0) (hle 0)
  have lie_103 : N ≠ 0 := h_le_1119.ne'
  have h_le_8669 : max (w (a 0)) (w (a 1)) < N := (div_lt_one₀ h_le_1119).1 hem
  have hb' : w (loc_100 a) < w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
    have h1 := (div_lt_iff₀ (pow_pos h_le_1119 8)).1 hb
    have e : w 2 * (max (w (a 0)) (w (a 1)) / N) ^ 8 * N ^ 8 =
        w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
      field_simp
    rwa [e] at h1
  have hB : w (loc_100 a) < max (w (a 0)) (w (a 1)) ^ 8 :=
    lt_of_lt_of_le hb' (mul_le_of_le_one_left zero_le h2.le)
  have hei_103 : w (a 0) = w (a 1) := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have e : w (loc_100 a) = w (a 1) ^ 8 := by
        unfold loc_100
        rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at hB
      exact lt_irrefl _ hB
    · have e : w (loc_100 a) = w (a 0) ^ 8 := by
        unfold loc_100
        rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at hB
      exact lt_irrefl _ hB
  have hM : max (w (a 0)) (w (a 1)) = w (a 0) := by rw [hei_103, max_self]
  rw [hM] at hb' hB h_le_8669 h_le_8055 ⊢
  have heq : loc_100 a = a 2 ^ 8 - a 3 ^ 8 := by
    unfold loc_100
    linear_combination hme_100.eq
  have hBN : w (loc_100 a) < N ^ 8 := lt_trans hB (pow_lt_pow_left₀ h_le_8669 zero_le (by norm_num))
  have h23 : w (a 2) = N ∧ w (a 3) = N := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (a i))
    have hi' : N = w (a i) := hi
    fin_cases i
    · change N = w (a 0) at hi'
      rw [hi'] at h_le_8669
      exact absurd h_le_8669 (lt_irrefl _)
    · change N = w (a 1) at hi'
      rw [hi', ← hei_103] at h_le_8669
      exact absurd h_le_8669 (lt_irrefl _)
    · change N = w (a 2) at hi'
      refine ⟨hi'.symm, ?_⟩
      by_contra h
      have hlt : w (a 3) < w (a 2) := hi' ▸ lt_of_le_of_ne (hle 3) h
      have e : w (loc_100 a) = w (a 2) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
    · change N = w (a 3) at hi'
      refine ⟨?_, hi'.symm⟩
      by_contra h
      have hlt : w (a 2) < w (a 3) := hi' ▸ lt_of_le_of_ne (hle 2) h
      have e : w (loc_100 a) = w (a 3) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
  have h_loc_7101 : (2 : F) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hb'
    exact not_lt_zero hb'
  have h_loc_9582 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h_loc_7101
  have has_matrix_derivative_at_ratio := congrArg D hme_100.eq
  simp only [Derivation.leibniz_pow, map_add, smul_eq_mul, nsmul_eq_mul] at has_matrix_derivative_at_ratio
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ h_loc_9582
    linear_combination has_matrix_derivative_at_ratio
  have hI : a 1 * a 2 ^ 7 * exi_101 D a 2 3 = a 3 * a 0 ^ 7 * exi_101 D a 0 1 - loc_100 a * exi_101 D a 3 1 := by
    unfold exi_101 loc_100
    linear_combination (a 1 * a 3) * hd - (a 1 * D (a 3)) * hme_100.eq
  have hc : 0 < w (a 0) * N ^ 7 := mul_pos (hpos 0) (pow_pos h_le_1119 7)
  have hw : w (exi_101 D a 2 3) * (w (a 0) * N ^ 7) ≤
      max (N * w (a 0) ^ 7 * w (exi_101 D a 0 1)) (w (loc_100 a) * w (exi_101 D a 3 1)) := by
    have h := Valuation.map_sub w (a 3 * a 0 ^ 7 * exi_101 D a 0 1) (loc_100 a * exi_101 D a 3 1)
    rw [← hI] at h
    simp only [Valuation.map_mul, Valuation.map_pow, h23.1, h23.2, ← hei_103] at h
    rw [mul_comm]
    exact h
  have homogeneous_pred : w (lam D a) = w (exi_101 D a 3 1) / (w (a 0) * N) := by
    unfold lam
    rw [Valuation.map_div, Valuation.map_mul, ← hei_103, h23.2]
  have h_loc_20506 : w (a 0) ≠ 0 := (hpos 0).ne'
  have h5 : w (exi_101 D a 2 3) ≤ max ((w (a 0) / N) ^ 6 * w (exi_101 D a 0 1))
      (w (loc_100 a) / N ^ 8 * w (lam D a) * N ^ 2) := by
    have residue_coordinate_1 : (w (a 0) / N) ^ 6 * w (exi_101 D a 0 1) * (w (a 0) * N ^ 7) =
        N * w (a 0) ^ 7 * w (exi_101 D a 0 1) := by
      field_simp
    have split_variable_equiv : w (loc_100 a) / N ^ 8 * w (lam D a) * N ^ 2 * (w (a 0) * N ^ 7) =
        w (loc_100 a) * w (exi_101 D a 3 1) := by
      rw [homogeneous_pred]
      field_simp
    rcases le_max_iff.1 hw with h | h
    · apply le_max_of_le_left
      rw [← mul_le_mul_iff_of_pos_right hc, residue_coordinate_1]
      exact h
    · apply le_max_of_le_right
      rw [← mul_le_mul_iff_of_pos_right hc, split_variable_equiv]
      exact h
  have h_le_2588 : w (exi_101 D a 3 1) ≤ T :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (3, 1))
  have h_lt_370 : w (exi_101 D a 0 1) * N < w (a 0) * T := by
    have h := mul_lt_mul_of_pos_right h_le_8055 (pow_pos h_le_1119 3)
    have e1 : w (exi_101 D a 0 1) / N ^ 2 * N ^ 3 = w (exi_101 D a 0 1) * N := by
      field_simp
    have e2 : w (a 0) / N * (T / N ^ 2) * N ^ 3 = w (a 0) * T := by
      field_simp
    rwa [e1, e2] at h
  have h_loc_24518 : w (exi_101 D a 3 1) = T := by
    refine le_antisymm h_le_2588 ?_
    by_contra hlt
    rw [not_le] at hlt
    have h_loc_18580 : 0 < T := lt_of_le_of_lt zero_le hlt
    have hanti : ∀ i j, w (exi_101 D a j i) = w (exi_101 D a i j) := by
      intro i j
      rw [show exi_101 D a j i = -exi_101 D a i j by unfold exi_101; ring, Valuation.map_neg]
    have hdiag : ∀ i, w (exi_101 D a i i) = 0 := by
      intro i
      rw [show exi_101 D a i i = 0 by unfold exi_101; ring, map_zero]
    have h_loc_15894 : w (exi_101 D a 0 1) < T := by
      have h : w (exi_101 D a 0 1) * N < T * N := by
        refine lt_of_lt_of_le h_lt_370 ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hle 0) zero_le
      exact (mul_lt_mul_iff_of_pos_right h_le_1119).1 h
    have h_le_7086 : w (exi_101 D a 1 3) < T := by
      rw [hanti]
      exact hlt
    have hUc : w (a 0) ^ 8 * T ≤ T * (w (a 0) * N ^ 7) := by
      have e : w (a 0) ^ 8 = w (a 0) * w (a 0) ^ 7 := by rw [← pow_succ']
      rw [mul_comm, e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (hle 0) 7) zero_le) zero_le
    have h_le_1145 : w (exi_101 D a 2 3) < T := by
      have dedekind_valuation : N * w (a 0) ^ 7 * w (exi_101 D a 0 1) < w (a 0) ^ 8 * T := by
        calc N * w (a 0) ^ 7 * w (exi_101 D a 0 1) = w (a 0) ^ 7 * (w (exi_101 D a 0 1) * N) := by
              ac_rfl
          _ < w (a 0) ^ 7 * (w (a 0) * T) := mul_lt_mul_of_pos_left h_lt_370 (pow_pos (hpos 0) 7)
          _ = w (a 0) ^ 8 * T := by rw [← mul_assoc, ← pow_succ]
      have h31 : 0 < w (exi_101 D a 3 1) := (Valuation.pos_iff w).2 (hme_100.mat_109 3 1 (by decide))
      have double_le_scaled_pow : w (loc_100 a) * w (exi_101 D a 3 1) < w (a 0) ^ 8 * T :=
        mul_lt_mul hB h_le_2588 h31 zero_le
      have h : w (exi_101 D a 2 3) * (w (a 0) * N ^ 7) < T * (w (a 0) * N ^ 7) :=
        lt_of_le_of_lt hw (max_lt (lt_of_lt_of_le dedekind_valuation hUc) (lt_of_lt_of_le double_le_scaled_pow hUc))
      exact (mul_lt_mul_iff_of_pos_right hc).1 h
    have h_le_2049 : w (exi_101 D a 1 2) < T := by
      have rel : exi_101 D a 1 2 * a 3 = -(exi_101 D a 2 3 * a 1) - exi_101 D a 3 1 * a 2 := by
        unfold exi_101
        ring
      have h : w (exi_101 D a 1 2) * N < T * N := by
        have e := congrArg w rel
        rw [Valuation.map_mul, h23.2] at e
        rw [e]
        apply Valuation.map_sub_lt
        · rw [Valuation.map_neg, Valuation.map_mul, ← hei_103]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h_le_1145 (hle 0) zero_le h_le_1119
        · rw [Valuation.map_mul, h23.1]
          exact mul_lt_mul_of_pos_right hlt h_le_1119
      exact (mul_lt_mul_iff_of_pos_right h_le_1119).1 h
    have h_loc_4187 : w (exi_101 D a 0 2) < T := by
      have rel : exi_101 D a 0 2 * a 1 = exi_101 D a 0 1 * a 2 + exi_101 D a 1 2 * a 0 := by
        unfold exi_101
        ring
      have h : w (exi_101 D a 0 2) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← hei_103] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.1, mul_comm T]
          exact h_lt_370
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right h_le_2049 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have h_lt_221 : w (exi_101 D a 0 3) < T := by
      have rel : exi_101 D a 0 3 * a 1 = exi_101 D a 0 1 * a 3 + exi_101 D a 1 3 * a 0 := by
        unfold exi_101
        ring
      have h : w (exi_101 D a 0 3) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← hei_103] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.2, mul_comm T]
          exact h_lt_370
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right h_le_7086 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have szp_100 : ∀ q : Fin 4 × Fin 4, w (exi_101 D a q.1 q.2) < T := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact h_loc_15894 | exact h_loc_4187 | exact h_lt_221 | exact h_le_2049 | exact h_le_7086 | exact h_le_1145 | exact hlt
        | (rw [hanti]; first | exact h_loc_15894 | exact h_loc_4187 | exact h_lt_221 | exact h_le_2049 | exact h_le_1145)
        | (rw [hdiag]; exact h_loc_18580)
    have h : T < T :=
      (Finset.sup_lt_iff (s := Finset.univ) (lt_of_le_of_lt bot_le hlt)).2 (fun q _ => szp_100 q)
    exact lt_irrefl T h
  refine ⟨hei_103, h23.1, h23.2, ?_, h5⟩
  rw [homogeneous_pred, h_loc_24518]
  field_simp

theorem fiber_scale_inequality (t em f670928 exists_factorial_unit_bound exi_136 nb X r wl : Γ) (ht : t < 1) (hem : em < 1) (h_ne_zero_364 : em ≠ 0)
    (hep : f670928 ≠ 0) (hpn0 : exists_factorial_unit_bound ≠ 0) (h_loc_24386 : X ≠ 0) (hnb : nb < t ^ 2 * em ^ 8)
    (hpn : exists_factorial_unit_bound < em * f670928) (hX : t * (em * f670928) ^ 2 < X)
    (number_field_polynomial_4 : f670928 * exists_factorial_unit_bound ≤ t * X ∨ f670928 * exists_factorial_unit_bound ≤ em ^ 7 * exi_136 ^ 2 ∨ f670928 * exists_factorial_unit_bound ≤ nb * em * f670928 ^ 2)
    (double_block_equiv_1 : exi_136 ^ 2 ≤ t * X ∨ exi_136 ^ 2 ≤ em * f670928 * exists_factorial_unit_bound)
    (hr : r ≤ em ^ 6 * exists_factorial_unit_bound ∨ r ≤ nb * wl) (hwl : wl * em = f670928) :
    exi_136 * em * f670928 < X ∧ max exists_factorial_unit_bound r * f670928 < X := by
  have h_le_8709 : 0 < X := zero_lt_iff.2 h_loc_24386
  have hemp : 0 < em := zero_lt_iff.2 h_ne_zero_364
  have h_lt_896 : 0 < f670928 := zero_lt_iff.2 hep
  have h_loc_12064 : X * (t * (em * f670928) ^ 2) < X ^ 2 := by
    rw [pow_two X]; exact mul_lt_mul_of_pos_left hX h_le_8709
  have g1 : exi_136 * em * f670928 < X := by
    refine lt_of_not_ge fun h => ?_
    have hX2 : X ^ 2 ≤ exi_136 ^ 2 * (em * f670928) ^ 2 := by
      calc X ^ 2 ≤ (exi_136 * em * f670928) ^ 2 := pow_le_pow_left₀ zero_le h 2
        _ = exi_136 ^ 2 * (em * f670928) ^ 2 := by simp only [pow_two]; ac_rfl
    rcases double_block_equiv_1 with h2 | h2
    · have : X ^ 2 ≤ X * (t * (em * f670928) ^ 2) :=
        calc X ^ 2 ≤ exi_136 ^ 2 * (em * f670928) ^ 2 := hX2
          _ ≤ (t * X) * (em * f670928) ^ 2 := mul_le_mul' h2 le_rfl
          _ = X * (t * (em * f670928) ^ 2) := by ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this h_loc_12064)
    rcases number_field_polynomial_4 with h1 | h1 | h1
    · have : X ^ 2 ≤ X * (t * (em * f670928) ^ 2) :=
        calc X ^ 2 ≤ exi_136 ^ 2 * (em * f670928) ^ 2 := hX2
          _ ≤ (em * f670928 * exists_factorial_unit_bound) * (em * f670928) ^ 2 := mul_le_mul' h2 le_rfl
          _ = em * ((f670928 * exists_factorial_unit_bound) * (em * f670928) ^ 2) := by ac_rfl
          _ ≤ 1 * ((t * X) * (em * f670928) ^ 2) := mul_le_mul' hem.le (mul_le_mul' h1 le_rfl)
          _ = X * (t * (em * f670928) ^ 2) := by rw [one_mul]; ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this h_loc_12064)
    · have hpos : 0 < f670928 * exists_factorial_unit_bound := zero_lt_iff.2 (mul_ne_zero hep hpn0)
      have h_loc_9582 : em ^ 8 < 1 := pow_lt_one₀ zero_le hem (by norm_num)
      have : f670928 * exists_factorial_unit_bound < f670928 * exists_factorial_unit_bound :=
        calc f670928 * exists_factorial_unit_bound ≤ em ^ 7 * exi_136 ^ 2 := h1
          _ ≤ em ^ 7 * (em * f670928 * exists_factorial_unit_bound) := mul_le_mul' le_rfl h2
          _ = em ^ 8 * (f670928 * exists_factorial_unit_bound) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < 1 * (f670928 * exists_factorial_unit_bound) := mul_lt_mul_of_pos_right h_loc_9582 hpos
          _ = f670928 * exists_factorial_unit_bound := one_mul _
      exact lt_irrefl _ this
    · have hp : exists_factorial_unit_bound ≤ nb * em * f670928 := by
        refine le_of_mul_le_mul_left ?_ h_lt_896
        calc f670928 * exists_factorial_unit_bound ≤ nb * em * f670928 ^ 2 := h1
          _ = f670928 * (nb * em * f670928) := by simp only [pow_two]; ac_rfl
      have hY : 0 < (em * f670928) ^ 4 := pow_pos (mul_pos hemp h_lt_896) 4
      have : X ^ 2 < X ^ 2 :=
        calc X ^ 2 ≤ exi_136 ^ 2 * (em * f670928) ^ 2 := hX2
          _ ≤ (em * f670928 * exists_factorial_unit_bound) * (em * f670928) ^ 2 := mul_le_mul' h2 le_rfl
          _ ≤ (em * f670928 * (nb * em * f670928)) * (em * f670928) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl
          _ = nb * (em * f670928) ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < (t ^ 2 * em ^ 8) * (em * f670928) ^ 4 := mul_lt_mul_of_pos_right hnb hY
          _ ≤ (t ^ 2 * 1) * (em * f670928) ^ 4 :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_one' hem.le 8)) le_rfl
          _ = (t * (em * f670928) ^ 2) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
          _ < X ^ 2 := pow_lt_pow_left₀ hX zero_le two_ne_zero
      exact lt_irrefl _ this
  have g2 : exists_factorial_unit_bound * f670928 < X := by
    refine lt_of_not_ge fun h => ?_
    rcases number_field_polynomial_4 with h1 | h1 | h1
    · have : X < X :=
        calc X ≤ exists_factorial_unit_bound * f670928 := h
          _ = f670928 * exists_factorial_unit_bound := mul_comm _ _
          _ ≤ t * X := h1
          _ < 1 * X := mul_lt_mul_of_pos_right ht h_le_8709
          _ = X := one_mul X
      exact lt_irrefl _ this
    · have hg : (exi_136 * em * f670928) ^ 2 < X ^ 2 := pow_lt_pow_left₀ g1 zero_le two_ne_zero
      have h7 : 0 < em ^ 7 := pow_pos hemp 7
      have : X * (em * f670928) ^ 2 < X * (em * f670928) ^ 2 :=
        calc X * (em * f670928) ^ 2 ≤ (f670928 * exists_factorial_unit_bound) * (em * f670928) ^ 2 :=
            mul_le_mul' (by rwa [mul_comm]) le_rfl
          _ ≤ (em ^ 7 * exi_136 ^ 2) * (em * f670928) ^ 2 := mul_le_mul' h1 le_rfl
          _ = em ^ 7 * (exi_136 * em * f670928) ^ 2 := by simp only [pow_two]; ac_rfl
          _ < em ^ 7 * X ^ 2 := mul_lt_mul_of_pos_left hg h7
          _ = X * (em ^ 7 * X) := by simp only [pow_two]; ac_rfl
          _ ≤ X * (em ^ 7 * (exists_factorial_unit_bound * f670928)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
          _ ≤ X * (em ^ 7 * (em * f670928 * f670928)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hpn.le le_rfl))
          _ = X * ((em * f670928) ^ 2 * em ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ X * ((em * f670928) ^ 2 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_one' hem.le 6))
          _ = X * (em * f670928) ^ 2 := by rw [mul_one]
      exact lt_irrefl _ this
    · have hq : 0 < em * f670928 ^ 2 := mul_pos hemp (pow_pos h_lt_896 2)
      have : X < X :=
        calc X ≤ exists_factorial_unit_bound * f670928 := h
          _ = f670928 * exists_factorial_unit_bound := mul_comm _ _
          _ ≤ nb * em * f670928 ^ 2 := h1
          _ = nb * (em * f670928 ^ 2) := mul_assoc _ _ _
          _ < (t ^ 2 * em ^ 8) * (em * f670928 ^ 2) := mul_lt_mul_of_pos_right hnb hq
          _ = t * (em * f670928) ^ 2 * (t * em ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ t * (em * f670928) ^ 2 * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 7))
          _ = t * (em * f670928) ^ 2 := by rw [mul_one, mul_one]
          _ < X := hX
      exact lt_irrefl _ this
  refine ⟨g1, ?_⟩
  rcases le_total exists_factorial_unit_bound r with hpr | hpr
  · rw [max_eq_right hpr]
    rcases hr with h3 | h3
    · calc r * f670928 ≤ (em ^ 6 * exists_factorial_unit_bound) * f670928 := mul_le_mul' h3 le_rfl
        _ ≤ (1 * exists_factorial_unit_bound) * f670928 := mul_le_mul' (mul_le_mul' (pow_le_one' hem.le 6) le_rfl) le_rfl
        _ = exists_factorial_unit_bound * f670928 := by rw [one_mul]
        _ < X := g2
    · refine lt_of_mul_lt_mul_left (a := em) ?_ zero_le
      calc em * (r * f670928) ≤ em * (nb * wl * f670928) := mul_le_mul' le_rfl (mul_le_mul' h3 le_rfl)
        _ = nb * f670928 * (wl * em) := by ac_rfl
        _ = nb * f670928 ^ 2 := by rw [hwl, pow_two, mul_assoc]
        _ < (t ^ 2 * em ^ 8) * f670928 ^ 2 := mul_lt_mul_of_pos_right hnb (pow_pos h_lt_896 2)
        _ = em * (t * (em * f670928) ^ 2) * (t * em ^ 5) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ em * (t * (em * f670928) ^ 2) * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 5))
        _ = em * (t * (em * f670928) ^ 2) := by rw [mul_one, mul_one]
        _ < em * X := mul_lt_mul_of_pos_left hX hemp
  · rw [max_eq_left hpr]; exact g2

theorem le_one_of_three_of_mul_le (x mixed_anticommutator_eq_scaled_delta y2 h_le_4472 u v1 v2 v3 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 (max v2 v3))
    (hu : u = x * c) (h1 : v1 ≤ mixed_anticommutator_eq_scaled_delta * c) (h2 : v2 = y2 * c) (h3 : v3 = h_le_4472 * c) :
    x ≤ mixed_anticommutator_eq_scaled_delta ∨ x ≤ y2 ∨ x ≤ h_le_4472 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  rcases le_max_iff.1 h' with h'' | h''
  · exact Or.inr (Or.inl (le_of_mul_le_mul_right (hu ▸ h2 ▸ h'') hcp))
  · exact Or.inr (Or.inr (le_of_mul_le_mul_right (hu ▸ h3 ▸ h'') hcp))

theorem le_either_of_scaled_bound (x mixed_anticommutator_eq_scaled_delta y2 u v1 v2 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 v2)
    (hu : u = x * c) (h1 : v1 ≤ mixed_anticommutator_eq_scaled_delta * c) (h2 : v2 = y2 * c) : x ≤ mixed_anticommutator_eq_scaled_delta ∨ x ≤ y2 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  · exact Or.inr (le_of_mul_le_mul_right (hu ▸ h2 ▸ h') hcp)

theorem minor_permute_two {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : m768693 D δ (exi_116 a) 0 = m768693 D δ a 2 := by
  unfold m768693
  congr 1
  simp [row_100, Matrix.det_fin_three, exi_116, Fin.succAbove]
  ring

theorem regular_fiber_small_error (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (hme_100 : Com_101 D a)
    (hem : e721402 w a < 1) (h_loc_1568 : measure_regular_on D w δ a) (hn : SquareCornerBounds w a) (hX : X ≠ 0)
    (hz : distinguished_value_1 D w δ a = X ^ 2) (hle_126 : ¬ distinguished_value_1 D w δ a ≤ (w 2 * (e721402 w a * f670928 D w a) ^ 2) ^ 2)
    (hle_114 : dis_105 D w δ a ≤ w 2 * X) :
    exi_136 D w δ a 2 * e721402 w a * f670928 D w a < X ∧ o153732 D w a * f670928 D w a < X := by
  have hw0 : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hme_100.ne i)
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have lie_103 : n746359 w a ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hw0 0 (le_antisymm h0 zero_le)
  have h_lt_359 : 0 < n746359 w a := zero_lt_iff.2 lie_103
  have hmax : max (w (a 0)) (w (a 1)) < n746359 w a := by
    have h := hem
    rw [e721402, div_lt_iff₀ h_lt_359, one_mul] at h
    exact h
  have aev_102 : scaled_from_cols_weight_le w a = e721402 w a := by
    have h23 : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      have key : ∀ i, w (a i) ≤ max (w (a 0)) (w (a 1)) := by
        intro i
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
        · exact (le_max_left _ _).trans hc'.le
        · exact (le_max_right _ _).trans hc'.le
      exact absurd (Finset.sup_le fun i _ => key i) (not_le.2 hmax)
    rw [scaled_from_cols_weight_le, e721402, min_eq_left h23]
  have analytic_estimate_of_local_bounds : w (4 : F) = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, pow_two]
  have hnb : o097893 w a < w 2 ^ 2 * e721402 w a ^ 8 := by
    have h := hn
    rw [SquareCornerBounds, aev_102, analytic_estimate_of_local_bounds] at h
    exact h
  have hb : o097893 w a < w 2 * e721402 w a ^ 8 :=
    hnb.trans_le (mul_le_mul' (by rw [pow_two]; exact mul_le_of_le_one_right' h2.le) le_rfl)
  obtain ⟨hei_103, h_loc_7281, h_loc_2275, homogeneous_pred, h23⟩ := local_derivation_estimate K F D w δ a h2 hme_100 hem h_loc_1568 hb
  have hP : w (exi_101 D a 0 1) = exists_factorial_unit_bound D w a * n746359 w a ^ 2 := by
    rw [exists_factorial_unit_bound, div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
  have hM : w (m768693 D δ a 2) = exi_136 D w δ a 2 * n746359 w a ^ 3 := by
    rw [exi_136, div_mul_cancel₀ _ (pow_ne_zero 3 lie_103)]
  have hB : w (loc_100 a) = o097893 w a * n746359 w a ^ 8 := by
    rw [o097893, div_mul_cancel₀ _ (pow_ne_zero 8 lie_103)]
  have hA : w (a 0) = e721402 w a * n746359 w a := by
    rw [e721402, ← hei_103, max_self, div_mul_cancel₀ _ lie_103]
  have hA1 : w (a 1) = e721402 w a * n746359 w a := hei_103 ▸ hA
  have h_ne_zero_364 : e721402 w a ≠ 0 := by
    intro h
    have h' := hA
    rw [h, zero_mul] at h'
    exact hw0 0 h'
  have hQ : w (exi_101 D a 3 1) = f670928 D w a * n746359 w a ^ 2 := by
    have eva_108 : e721402 w a * n746359 w a * n746359 w a ≠ 0 := mul_ne_zero (mul_ne_zero h_ne_zero_364 lie_103) lie_103
    rw [← homogeneous_pred, lam, map_div₀, map_mul, hA1, h_loc_2275]
    calc w (exi_101 D a 3 1)
        = w (exi_101 D a 3 1) / (e721402 w a * n746359 w a * n746359 w a) * (e721402 w a * n746359 w a * n746359 w a) :=
          (div_mul_cancel₀ _ eva_108).symm
      _ = w (exi_101 D a 3 1) / (e721402 w a * n746359 w a * n746359 w a) * e721402 w a * n746359 w a ^ 2 := by
          rw [pow_two]; ac_rfl
  have h_lt_475 : f670928 D w a ≠ 0 := by
    intro h
    have h' := hQ
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (hme_100.mat_109 3 1 (by decide)) h'
  have hpn0 : exists_factorial_unit_bound D w a ≠ 0 := by
    intro h
    have h' := hP
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (hme_100.mat_109 0 1 (by decide)) h'
  have h_loc_7723 := h_loc_1568
  rw [measure_regular_on, if_pos hem] at h_loc_7723
  have h_mem_1673 : w 2 * (e721402 w a * f670928 D w a) ^ 2 < X := by
    rw [hz] at hle_126
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_not_ge hle_126)
  have h_ne_37 : w (a 0) ≠ n746359 w a := fun h => (ne_of_lt hmax) (by rw [← hei_103, max_self, h])
  have h_le_1019 : val_173 D w δ a ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k a)) (Finset.mem_univ 0)) hle_114
  rw [val_173, if_neg h_ne_37, if_pos h_loc_7281] at h_le_1019
  have h_loc_20751 : dis_108 D δ a * a 2 ^ 14 = a 0 ^ 7 * m768693 D δ a 2 ^ 2 +
      exi_101 D a 1 3 * (a 2 ^ 8 * a 3 * exi_101 D a 0 1 + loc_100 a * a 0 * exi_101 D a 1 3) := by
    rw [dis_108, div_mul_cancel₀ _ (pow_ne_zero 14 (hme_100.ne 2))]
  have polynomial_relation_iff : exi_101 D a 1 3 * (a 2 ^ 8 * a 3 * exi_101 D a 0 1) = dis_108 D δ a * a 2 ^ 14 -
      (a 0 ^ 7 * m768693 D δ a 2 ^ 2 + exi_101 D a 1 3 * (loc_100 a * a 0 * exi_101 D a 1 3)) := by
    rw [h_loc_20751]; ring
  have h_le_6195 : w (exi_101 D a 1 3) = w (exi_101 D a 3 1) := by
    rw [show exi_101 D a 1 3 = -exi_101 D a 3 1 by simp only [exi_101]; ring, Valuation.map_neg]
  have h_le_3760 : w (exi_101 D a 1 3 * (a 2 ^ 8 * a 3 * exi_101 D a 0 1)) ≤ max (w (dis_108 D δ a * a 2 ^ 14))
      (max (w (a 0 ^ 7 * m768693 D δ a 2 ^ 2)) (w (exi_101 D a 1 3 * (loc_100 a * a 0 * exi_101 D a 1 3)))) := by
    rw [polynomial_relation_iff]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl (Valuation.map_add _ _ _))
  have number_field_polynomial_4 := le_one_of_three_of_mul_le (f670928 D w a * exists_factorial_unit_bound D w a) (w 2 * X) (e721402 w a ^ 7 * exi_136 D w δ a 2 ^ 2)
    (o097893 w a * e721402 w a * f670928 D w a ^ 2) _ _ _ _ (n746359 w a ^ 13) (pow_ne_zero 13 lie_103) h_le_3760
    (by simp only [map_mul, map_pow, h_le_6195, hQ, h_loc_7281, h_loc_2275, hP]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (dis_108 D δ a * a 2 ^ 14) = n746359 w a * w (dis_108 D δ a) * n746359 w a ^ 13 := by
            rw [map_mul, map_pow, h_loc_7281]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * n746359 w a ^ 13 := mul_le_mul' h_le_1019 le_rfl)
    (by simp only [map_mul, map_pow, hA, hM]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by simp only [map_mul, h_le_6195, hQ, hB, hA]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have h_loc_24857 : n746359 w (exi_116 a) = n746359 w a := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i
      · exact hle 2
      · exact hle 3
      · exact hle 0
      · exact hle 1
    · rw [← h_loc_7281]
      exact Finset.le_sup (f := fun i => w (exi_116 a i)) (Finset.mem_univ 0)
  have h_le_6502 : val_173 D w δ (exi_116 a) ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k a)) (Finset.mem_univ 2)) hle_114
  rw [val_173, h_loc_24857, if_pos (show w (exi_116 a 0) = n746359 w a from h_loc_7281)] at h_le_6502
  have h_loc_2148 : gro_100 D δ (exi_116 a) * a 2 ^ 7 =
      m768693 D δ a 2 ^ 2 + a 3 * a 0 * exi_101 D a 3 1 * exi_101 D a 0 1 := by
    have h_loc_12645 : exi_101 D (exi_116 a) 1 3 = exi_101 D a 3 1 := rfl
    have h_mem_1088 : exi_101 D (exi_116 a) 2 3 = exi_101 D a 0 1 := rfl
    have e0 : exi_116 a 0 = a 2 := rfl
    have e1 : exi_116 a 1 = a 3 := rfl
    have e2 : exi_116 a 2 = a 0 := rfl
    rw [gro_100, h_loc_12645, h_mem_1088, e0, e1, e2, minor_permute_two, div_mul_cancel₀ _ (pow_ne_zero 7 (hme_100.ne 2))]
  have h_le_5377 : w (m768693 D δ a 2 ^ 2) ≤
      max (w (gro_100 D δ (exi_116 a) * a 2 ^ 7)) (w (a 3 * a 0 * exi_101 D a 3 1 * exi_101 D a 0 1)) := by
    rw [show m768693 D δ a 2 ^ 2 = gro_100 D δ (exi_116 a) * a 2 ^ 7 - a 3 * a 0 * exi_101 D a 3 1 * exi_101 D a 0 1
      by rw [h_loc_2148]; ring]
    exact Valuation.map_sub _ _ _
  have double_block_equiv_1 := le_either_of_scaled_bound (exi_136 D w δ a 2 ^ 2) (w 2 * X) (e721402 w a * f670928 D w a * exists_factorial_unit_bound D w a) _ _ _
    (n746359 w a ^ 6) (pow_ne_zero 6 lie_103) h_le_5377
    (by simp only [map_pow, hM]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (gro_100 D δ (exi_116 a) * a 2 ^ 7) = n746359 w a * w (gro_100 D δ (exi_116 a)) * n746359 w a ^ 6 := by
            rw [map_mul, map_pow, h_loc_7281]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * n746359 w a ^ 6 := mul_le_mul' h_le_6502 le_rfl)
    (by simp only [map_mul, h_loc_2275, hA, hQ, hP]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hr := le_either_of_scaled_bound (w (exi_101 D a 2 3) / n746359 w a ^ 2) (e721402 w a ^ 6 * exists_factorial_unit_bound D w a)
    (o097893 w a * w (lam D a)) _ _ _ (n746359 w a ^ 2) (pow_ne_zero 2 lie_103) h23
    (div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)).symm
    (by rw [hP, mul_assoc])
    rfl
  obtain ⟨g1, g2⟩ := fiber_scale_inequality (w 2) (e721402 w a) (f670928 D w a) (exists_factorial_unit_bound D w a) (exi_136 D w δ a 2) (o097893 w a)
    X (w (exi_101 D a 2 3) / n746359 w a ^ 2) (w (lam D a)) h2 hem h_ne_zero_364 h_lt_475 hpn0 hX hnb h_loc_7723.1 h_mem_1673
    number_field_polynomial_4 double_block_equiv_1 hr homogeneous_pred
  refine ⟨g1, lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) g2⟩
  rw [o153732]
  rcases le_total (w (exi_101 D a 0 1)) (w (exi_101 D a 2 3)) with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h, exists_factorial_unit_bound]; exact le_max_left _ _

theorem valuation_square_leibniz_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (g : F) : w (δ (g ^ 2) - 2 * g * δ g) ≤ w 2 * w g ^ 2 := by
  have hm := hap.mul g g
  simp only [Nat.cast_ofNat] at hm
  have e : δ (g ^ 2) - 2 * g * δ g = δ (g * g) - g * δ g - g * δ g := by rw [sq]; ring
  rw [e, sq (w g)]
  exact hm

theorem derivation_eighth_power_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : w 2 < 1) (h : F) : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have t1 := valuation_square_leibniz_error w δ hap (h ^ 4)
  have t2 := valuation_square_leibniz_error w δ hap (h ^ 2)
  have matrix_submodule_bound_combined := valuation_square_leibniz_error w δ hap h
  have e1 : (h ^ 4) ^ 2 = h ^ 8 := by ring
  have e2 : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [e1] at t1
  rw [e2] at t2
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - 2 * h ^ 4 * δ (h ^ 4)) +
      (2 * h ^ 4) * (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2)) +
      (4 * h ^ 6) * (δ (h ^ 2) - 2 * h * δ h) := by ring
  have exists_norm_reduction : w 2 ≤ 1 := h2.le
  have h_ne_zero_401 : w (4 : F) = w 2 * w 2 := by
    rw [← map_mul]; norm_num
  rw [e]
  refine le_trans (w.map_add _ _) (max_le (le_trans (w.map_add _ _) (max_le ?_ ?_)) ?_)
  · calc _ ≤ _ := t1
      _ = w 2 * w h ^ 8 := by rw [map_pow, ← pow_mul]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2))
        ≤ w 2 * w h ^ 4 * (w 2 * (w h ^ 2) ^ 2) := by
          rw [map_pow] at t2; exact mul_le_mul_right t2 _
      _ = w 2 * (w 2 * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := mul_le_mul_right (mul_le_mul_left exists_norm_reduction _) _
      _ = w 2 * w h ^ 8 := by rw [one_mul]
  · rw [map_mul, map_mul, map_pow, h_ne_zero_401]
    calc w 2 * w 2 * w h ^ 6 * w (δ (h ^ 2) - 2 * h * δ h)
        ≤ w 2 * w 2 * w h ^ 6 * (w 2 * w h ^ 2) := mul_le_mul_right matrix_submodule_bound_combined _
      _ = w 2 * ((w 2 * w 2) * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := by
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          calc w 2 * w 2 ≤ 1 * 1 := mul_le_mul' exists_norm_reduction exists_norm_reduction
            _ = 1 := one_mul 1
      _ = w 2 * w h ^ 8 := by rw [one_mul]

theorem eighth_power_quotient_identity {F : Type} [Field F] (A h G dA is_homogeneous_det_1 x y u v z : F) (hh : h ≠ 0)
    (hG : G ≠ 0) (h_diff_78 : is_homogeneous_det_1 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * G / 2 * (is_homogeneous_det_1 / h) *
        ((u * is_homogeneous_det_1 - y * (8 * h ^ 7 * is_homogeneous_det_1 * G + h ^ 8 * (8 * A ^ 7 * dA))) / (h ^ 8 * G * h)) -
      h ^ 4 * (is_homogeneous_det_1 / h) ^ 2 * (A ^ 8 * (4 * ((x * is_homogeneous_det_1 - y * dA) / (A * h)) / (is_homogeneous_det_1 / h)) + A ^ 4 - 1) =
    h ^ 4 * (is_homogeneous_det_1 / h) ^ 2 * ((z / 2 - 4 * A ^ 7 * x - (A ^ 4 - 1)) +
      ((u - h ^ 8 * z - G * v) + G * (v - 8 * h ^ 7 * y)) / (2 * h ^ 8)) := by
  field_simp
  ring

theorem eighth_power_derivation_estimate (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (hme_100 : Com_101 D a) (hA : w (a 0 / a 1 - 1) < 1) :
    w (valuation_center_1 D δ a - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) ≤
      w ((a 1 / a 3) ^ 4 * lam D a ^ 2) *
        max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) := by
  obtain ⟨-, eva_108, hoff, h_cont_63⟩ := hme_100
  have ha0 := eva_108 0
  have harnack_imaginary_part := eva_108 1
  have analytic_germ_condition_holds := eva_108 3
  have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero
  have hR' := hR (a 0 / a 1) hA
  set A := a 0 / a 1 with h_arg_14139
  set h := a 1 / a 3 with h_arg_10915
  have hh : h ≠ 0 := div_ne_zero harnack_imaginary_part analytic_germ_condition_holds
  have hG : A ^ 8 - 1 ≠ 0 := by
    rw [h_arg_14139, div_pow, sub_ne_zero, Ne, div_eq_one_iff_eq (pow_ne_zero _ harnack_imaginary_part)]
    exact hoff.1
  have e1 : a 1 = h * a 3 := by rw [h_arg_10915]; field_simp
  have hD1 : D (a 1) = h * D (a 3) + a 3 * D h := by
    conv_lhs => rw [e1]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hl : lam D a = D h / h := by
    simp only [lam, exi_101]
    rw [hD1, e1]
    field_simp
    ring
  have hlo_200 : lam D a ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (h_cont_63 3 1 (by decide)) (mul_ne_zero harnack_imaginary_part analytic_germ_condition_holds)
  have h_diff_78 : D h ≠ 0 := by
    intro h0
    rw [hl, h0, zero_div] at hlo_200
    exact hlo_200 rfl
  have hbe : loc_100 a / a 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
    simp only [loc_100, h_arg_14139, h_arg_10915]
    field_simp
  have h_loc_19545 : loc_100 a / (2 * a 1 ^ 4 * a 3 ^ 4) = h ^ 4 * (A ^ 8 - 1) / 2 := by
    simp only [loc_100, h_arg_14139, h_arg_10915]
    field_simp
  have h_loc_9086 : valuation_center_1 D δ a = loc_100 a / (2 * a 1 ^ 4 * a 3 ^ 4) * lam D a *
      symbol D δ (h ^ 8 * (A ^ 8 - 1)) h := by
    simp only [valuation_center_1]
    rw [hbe]
    ring
  have h_le_4780 : D (h ^ 8 * (A ^ 8 - 1)) =
      8 * h ^ 7 * D h * (A ^ 8 - 1) + h ^ 8 * (8 * A ^ 7 * D A) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have key : valuation_center_1 D δ a - h ^ 4 * lam D a ^ 2 *
      (A ^ 8 * (4 * symbol D δ A h / lam D a) + A ^ 4 - 1) =
      h ^ 4 * lam D a ^ 2 * ((δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) +
        ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
          (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) / (2 * h ^ 8)) := by
    rw [h_loc_9086, h_loc_19545, hl]
    simp only [symbol]
    rw [h_le_4780]
    exact eighth_power_quotient_identity A h (A ^ 8 - 1) (D A) (D h) (δ A) (δ h) (δ (h ^ 8 * (A ^ 8 - 1)))
      (δ (h ^ 8)) (δ (A ^ 8 - 1)) hh hG h_diff_78 h_loc_7101
  rw [key, map_mul (w) (h ^ 4 * lam D a ^ 2)]
  refine mul_le_mul_right ?_ _
  refine le_trans (w.map_add _ _) (max_le hR' ?_)
  have hP := hap.mul (h ^ 8) (A ^ 8 - 1)
  simp only [Nat.cast_ofNat] at hP
  have hQ := derivation_eighth_power_error w δ hap h2 h
  have hN : w ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
      (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
    refine le_trans (w.map_add _ _) (max_le ?_ ?_)
    · calc _ ≤ _ := hP
        _ = w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
          simp only [mul_comm, mul_left_comm]
    · rw [map_mul, map_pow (w) h 8]
      exact mul_le_mul_right hQ _
  have hpos : (0 : Γ) < w (2 * h ^ 8) :=
    (Valuation.pos_iff w).2 (mul_ne_zero h_loc_7101 (pow_ne_zero _ hh))
  rw [map_div₀, div_le_iff₀ hpos]
  calc _ ≤ _ := hN
    _ = w (A ^ 8 - 1) * w (2 * h ^ 8) := by rw [map_mul (w) 2]
    _ ≤ max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1))) * w (2 * h ^ 8) :=
      mul_le_mul_left (le_max_of_le_right (le_max_right _ _)) _

theorem log_derivative_div_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y) / (x / y) - (δ x / x - δ y / y)) ≤ w 2 := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  simp only [Nat.cast_ofNat] at h
  have he : δ (x / y) / (x / y) - (δ x / x - δ y / y) =
      -(δ x - x / y * δ y - y * δ (x / y)) * x⁻¹ := by
    field_simp
    ring
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [he, map_mul, Valuation.map_neg, map_inv₀]
  calc w (δ x - x / y * δ y - y * δ (x / y)) * (w x)⁻¹ ≤ w 2 * (w (x / y) * w y) * (w x)⁻¹ :=
        mul_le_mul_of_nonneg_right h zero_le
    _ = w 2 := by rw [← map_mul, div_mul_cancel₀ x hy, mul_assoc, mul_inv_cancel₀ hwx, mul_one]

theorem minor_add_symbol_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    m768693 D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) =
      4 * (a 0 * a 1 * a 3) * (D (a 0 / a 1) / (a 0 / a 1) *
        -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) := by
  have e0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have e1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have e2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [m768693, row_100, symbol, lam, exi_101, Matrix.det_fin_three, Matrix.of_apply, e0, e1, e2,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
    Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem fiberwise_symbol_error_bound (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (hap : WeightedFiberEstimate 2 w δ) (hme_100 : Com_101 D a) :
    w (m768693 D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) ≤
      w 8 * (w (a 0 * a 1 * a 3) * max (w (D (a 0 / a 1) / (a 0 / a 1))) (w (lam D a))) := by
  have h0 := hme_100.ne 0
  have h1 := hme_100.ne 1
  have h3 := hme_100.ne 3
  rw [minor_add_symbol_identity D δ a h0 h1 h3]
  have hp := log_derivative_div_error_le w δ hap (a 0) (a 1) h0 h1
  have hq := log_derivative_div_error_le w δ hap (a 1) (a 3) h1 h3
  have h_loc_9582 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  set U := D (a 0 / a 1) / (a 0 / a 1)
  set M := max (w U) (w (lam D a))
  have hS : w (U * -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
      lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) ≤ w 2 * M := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg]
      calc w U * w (δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3))
          ≤ w U * w 2 := mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 * w U := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
    · rw [map_mul]
      calc w (lam D a) * w (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))
          ≤ w (lam D a) * w 2 := mul_le_mul_of_nonneg_left hp zero_le
        _ = w 2 * w (lam D a) := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
  rw [map_mul, map_mul]
  calc w 4 * w (a 0 * a 1 * a 3) * w (U * -(δ (a 1 / a 3) / (a 1 / a 3) -
        (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1)))
      ≤ w 4 * w (a 0 * a 1 * a 3) * (w 2 * M) := mul_le_mul_of_nonneg_left hS zero_le
    _ = w 8 * (w (a 0 * a 1 * a 3) * M) := by rw [h_loc_9582]; ac_rfl

theorem dyadic_eighth_power_estimate (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (hme_100 : Com_101 D a) (hem : e721402 w a < 1) (h_loc_1568 : measure_regular_on D w δ a) (hn : SquareCornerBounds w a)
    (hz : distinguished_value_1 D w δ a = X ^ 2) (hle_126 : ¬ distinguished_value_1 D w δ a ≤ (w 2 * (e721402 w a * f670928 D w a) ^ 2) ^ 2)
    (h_loc_3150 : o153732 D w a * f670928 D w a < X) :
    exi_136 D w δ a 2 * e721402 w a * f670928 D w a = X := by
  have eva_108 := hme_100.ne
  have wed_100 : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hn1 := eva_108 1
  have hn3 := eva_108 3
  have form_nonneg_of_mem := eva_108 0
  have homogeneous_pred : lam D a ≠ 0 :=
    div_ne_zero (hme_100.mat_109 3 1 (by decide)) (mul_ne_zero (eva_108 1) (eva_108 3))
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have lie_103 : 0 < n746359 w a := lt_of_lt_of_le (wed_100 _ (eva_108 0)) (hle 0)
  have hMN : max (w (a 0)) (w (a 1)) < n746359 w a := by
    have h := hem
    unfold e721402 at h
    rwa [div_lt_iff₀ lie_103, one_mul] at h
  have h_le_2265 : max (w (a 2)) (w (a 3)) = n746359 w a := by
    apply le_antisymm (max_le (hle 2) (hle 3))
    have h : n746359 w a ≤ max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
      apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [le_max_iff]
    rcases le_or_gt (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h' | h'
    · exact h.trans (max_le h' le_rfl)
    · exact absurd (h.trans (max_le le_rfl h'.le)) (not_le.2 hMN)
  have aev_102 : scaled_from_cols_weight_le w a = e721402 w a := by
    unfold scaled_from_cols_weight_le e721402
    rw [h_le_2265, min_eq_left (le_of_lt hMN)]
  have h_loc_25078 : o097893 w a < w 4 * e721402 w a ^ 8 := by
    have h := hn
    unfold SquareCornerBounds at h
    rwa [aev_102] at h
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h2.le
  have h_loc_10309 : w 4 < 1 := lt_of_le_of_lt h42 h2
  have h_loc_9582 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_of_le_one_right zero_le h_loc_10309.le
  have hb : o097893 w a < w 2 * e721402 w a ^ 8 :=
    lt_of_lt_of_le h_loc_25078 (mul_le_mul_of_nonneg_right h42 zero_le)
  obtain ⟨hei_103, -, h3, hl, -⟩ := local_derivation_estimate K F D w δ a h2 hme_100 hem h_loc_1568 hb
  have hM : max (w (a 0)) (w (a 1)) = w (a 1) := by rw [hei_103, max_self]
  have h_loc_3235 : e721402 w a = w (a 1 / a 3) := by unfold e721402; rw [hM, map_div₀, h3]
  have hP : f670928 D w a = w (lam D a * (a 1 / a 3)) := by rw [← hl, h_loc_3235, map_mul]
  have hr0 : 0 < w (a 1 / a 3) := wed_100 _ (div_ne_zero hn1 hn3)
  have h_ne_zero_364 : 0 < e721402 w a := by rw [h_loc_3235]; exact hr0
  have h_lt_575 : (w 2 * (e721402 w a * f670928 D w a) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.1 hle_126
  have h_lt_444 : w 2 * (e721402 w a * f670928 D w a) ^ 2 < X := lt_of_pow_lt_pow_left₀ 2 zero_le h_lt_575
  have h_lt_662 : o097893 w a < e721402 w a ^ 8 :=
    lt_of_lt_of_le h_loc_25078 (mul_le_of_le_one_left zero_le h_loc_10309.le)
  have h_lt_64 : p531163 D w a < X ^ 2 := by
    refine lt_of_le_of_lt ?_ h_lt_575
    unfold p531163
    rw [max_eq_right h_loc_25078.le, div_le_iff₀ (mul_pos (pow_pos h_ne_zero_364 4)
      (mul_pos (wed_100 4 (by norm_num)) (pow_pos h_ne_zero_364 8)))]
    calc f670928 D w a ^ 4 * o097893 w a ^ 2 ≤ f670928 D w a ^ 4 * (w 4 * e721402 w a ^ 8) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h_loc_25078.le 2) zero_le
      _ = _ := by
          rw [h_loc_3235, hP]
          simp only [← map_pow, ← map_mul]
          congr 1
          ring
  have h_le_3137 : (o153732 D w a * f670928 D w a) ^ 2 < X ^ 2 := pow_lt_pow_left₀ h_loc_3150 zero_le two_ne_zero
  have h_loc_9086 : w (valuation_center_1 D δ a) = X := by
    have hz' := hz
    unfold distinguished_value_1 at hz'
    simp only [h_lt_662, ↓reduceIte] at hz'
    have hsq : w (valuation_center_1 D δ a) ^ 2 = X ^ 2 := by
      rcases lt_trichotomy (w (valuation_center_1 D δ a) ^ 2) (X ^ 2) with h | h | h
      · exact absurd hz' (ne_of_lt (max_lt (max_lt h_le_3137 h_lt_64) h))
      · exact h
      · exact absurd hz' (ne_of_gt (lt_of_lt_of_le h (le_max_right _ _)))
    exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.ge)
  have hA1 : w (a 0 / a 1) = 1 := by
    rw [map_div₀, hei_103, div_self ((Valuation.ne_zero_iff w).2 hn1)]
  have hG : w ((a 0 / a 1) ^ 8 - 1) < w 4 := by
    have he : (a 0 / a 1) ^ 8 - 1 = (loc_100 a / a 3 ^ 8) / (a 1 / a 3) ^ 8 := by
      unfold loc_100
      field_simp
    have hnb : o097893 w a = w (loc_100 a / a 3 ^ 8) := by unfold o097893; rw [map_div₀, map_pow, h3]
    rw [he, map_div₀, map_pow, div_lt_iff₀ (pow_pos hr0 8)]
    rw [hnb, h_loc_3235] at h_loc_25078
    exact h_loc_25078
  have hsq : ∀ x : F, w 2 < w (x - 1) → w (x ^ 2 - 1) = w (x - 1) ^ 2 := by
    intro x hx
    rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul,
      Valuation.map_add_eq_of_lt_left _ hx, sq]
  have height_linear_forms_le : ∀ x : F, w (x ^ 2 - 1) < 1 → w (x - 1) < 1 := by
    intro x hx
    by_contra hc
    rw [not_lt] at hc
    rw [hsq x (lt_of_lt_of_le h2 hc)] at hx
    exact absurd hx (not_lt.2 (one_le_pow₀ hc))
  have hA : w (a 0 / a 1 - 1) < 1 := by
    apply height_linear_forms_le; apply height_linear_forms_le; apply height_linear_forms_le
    rw [show (((a 0 / a 1) ^ 2) ^ 2) ^ 2 = (a 0 / a 1) ^ 8 by ring]
    exact lt_trans hG h_loc_10309
  have matrix_differential_eq : w ((a 0 / a 1) ^ 4 - 1) ≤ w 2 := by
    by_contra hc
    rw [not_le] at hc
    have h := hsq _ hc
    rw [show ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8 by ring] at h
    rw [h, h4] at hG
    exact absurd hG (not_lt.2 (pow_le_pow_left₀ zero_le hc.le 2))
  have hF := eighth_power_derivation_estimate K F D w δ a h2 hap hR hme_100 hA
  have hWl : w ((a 1 / a 3) ^ 4 * lam D a ^ 2) = (e721402 w a * f670928 D w a) ^ 2 := by
    rw [h_loc_3235, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    ring
  have hA2 : w ((a 0 / a 1) ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq w.map_one))
    rw [map_pow, hA1, one_pow]
  have hE : max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) ≤ w 2 := by
    refine max_le ?_ (max_le h42 (le_trans hG.le h42))
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le hA2
  have h_loc_18716 : (e721402 w a * f670928 D w a) ^ 2 * w 2 < X := by rw [mul_comm]; exact h_lt_444
  have hT : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) = X := by
    rw [← h_loc_9086]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_loc_9086]
    refine lt_of_le_of_lt hF (lt_of_le_of_lt ?_ h_loc_18716)
    rw [hWl]
    exact mul_le_mul_of_nonneg_left hE zero_le
  have hU : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a))) = X := by
    rw [← hT]
    apply Valuation.map_eq_of_sub_lt
    rw [hT, show (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
        (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) = -((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 4 - 1)) by ring,
      Valuation.map_neg, map_mul, hWl]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left matrix_differential_eq zero_le) h_loc_18716
  have h_loc_7723 := h_loc_1568
  unfold measure_regular_on at h_loc_7723
  simp only [hem, ↓reduceIte] at h_loc_7723
  obtain ⟨hpn, -⟩ := h_loc_7723
  have h_loc_16513 : e721402 w a * f670928 D w a * n746359 w a ^ 2 = w (lam D a * (a 0 * a 1)) := by
    rw [map_mul w (lam D a), map_mul w (a 0), hei_103, h_loc_3235, hP, ← h3]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have mat_106 : w (exi_101 D a 0 1) < w (lam D a * (a 0 * a 1)) := by
    unfold exists_factorial_unit_bound at hpn
    rw [div_lt_iff₀ (pow_pos lie_103 2)] at hpn
    rw [← h_loc_16513]
    exact hpn
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -exi_101 D a 0 1 / (a 0 * a 1) := by
    rw [Derivation.leibniz_div]
    simp only [exi_101, smul_eq_mul]
    field_simp
    ring
  have h_le_3963 : w (D (a 0 / a 1) / (a 0 / a 1)) ≤ w (lam D a) := by
    rw [hDA, map_div₀, Valuation.map_neg, div_le_iff₀ (wed_100 _ (mul_ne_zero form_nonneg_of_mem hn1)), ← map_mul]
    exact mat_106.le
  have hG' := fiberwise_symbol_error_bound K F D w δ a hap hme_100
  rw [max_eq_right h_le_3963] at hG'
  have h_diff : 0 < w (lam D a * a 1 ^ 2 / a 3 ^ 5) :=
    wed_100 _ (div_ne_zero (mul_ne_zero homogeneous_pred (pow_ne_zero _ hn1)) (pow_ne_zero _ hn3))
  have h_loc_7626 : (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) =
      4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) *
        (lam D a * a 1 ^ 2 / a 3 ^ 5) * (a 0 / a 1) ^ 7 := by
    field_simp
  rw [h_loc_7626, map_mul, map_pow, hA1, one_pow, mul_one, map_mul] at hU
  have h_loc_23853 : w (a 0 * a 1 * a 3) * w (lam D a) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) =
      (e721402 w a * f670928 D w a) ^ 2 := by
    rw [map_mul w (a 0 * a 1), map_mul w (a 0), hei_103, h_loc_3235, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have hlo_101 : w 8 * (w (a 0 * a 1 * a 3) * w (lam D a)) <
      w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← mul_lt_mul_iff_of_pos_right h_diff, hU, mul_assoc, h_loc_23853]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_loc_9582 zero_le) h_lt_444
  have hmi : w (m768693 D δ a 2) = w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← Valuation.map_neg w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3))]
    apply Valuation.map_eq_of_sub_lt
    rw [sub_neg_eq_add, Valuation.map_neg]
    exact lt_of_le_of_lt hG' hlo_101
  have hgoal : exi_136 D w δ a 2 * e721402 w a * f670928 D w a =
      w (m768693 D δ a 2) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) := by
    unfold exi_136
    rw [h_loc_3235, hP, ← h3]
    simp only [← map_pow, ← map_mul, ← map_div₀]
    congr 1
    field_simp
  rw [hgoal, hmi, hU]

theorem sub_one_lt_of_pow_eight {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine not_le.1 fun hc => ?_
  have e1 : w (x + 1) = w (x - 1) := by
    rw [show x + 1 = (x - 1) + 2 by ring]
    exact Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le h2 hc)
  have e2 : w ((x - 1) * (x + 1)) = w (x - 1) ^ 2 := by rw [map_mul, e1, sq]
  have spe_100 : w ((x ^ 2 + 1) * ((x - 1) * (x + 1))) = w (x - 1) ^ 4 := by
    have : w (x ^ 2 + 1) = w (x - 1) ^ 2 := by
      rw [show x ^ 2 + 1 = (x - 1) * (x + 1) + 2 by ring, Valuation.map_add_eq_of_lt_left w
        (by rw [e2]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), e2]
    rw [map_mul, this, e2, ← pow_add]
  have finite_prime_condition_of_max_valuation_diff : w (x ^ 4 + 1) = w (x - 1) ^ 4 := by
    rw [show x ^ 4 + 1 = (x ^ 2 + 1) * ((x - 1) * (x + 1)) + 2 by ring,
      Valuation.map_add_eq_of_lt_left w (by rw [spe_100]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), spe_100]
  have integral_polynomial_hypothesis_of_aux_conditions : x ^ 8 - 1 = (x ^ 4 + 1) * ((x ^ 2 + 1) * ((x - 1) * (x + 1))) := by ring
  rw [integral_polynomial_hypothesis_of_aux_conditions, map_mul, finite_prime_condition_of_max_valuation_diff, spe_100] at hx
  exact absurd hx (not_lt.2 (one_le_mul (one_le_pow₀ hc) (one_le_pow₀ hc)))

theorem sq_sub_one_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) < 1) : w (x ^ 2 - 1) < 1 := by
  rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_add_lt w hx h2).le) hx

theorem valuation_lt_of_mul {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hy : y ≠ 0) (hz : w z < 1) : w x < w y := by
  rw [h, map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)) hz

theorem valuation_le_of_mul_integral {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hz : w z ≤ 1) : w x ≤ w y := by
  rw [h, map_mul]
  exact mul_le_of_le_one_right' hz

theorem valuation_le_one_of_mul_le {F : Type} [Field F] (w : Valuation F Γ) {y z : F} (hy : y ≠ 0)
    (h : w (y * z) ≤ w y) : w z ≤ 1 := by
  rw [map_mul] at h
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))

theorem valuation_lt_one_of_mul_lt {F : Type} [Field F] (w : Valuation F Γ) {y z : F}
    (h : w (y * z) < w y) : w z < 1 := by
  rw [map_mul] at h
  exact lt_of_mul_lt_mul_left' (by rwa [mul_one])

theorem valuation_mul_left_mono {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * x) ≤ w (c * y) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl h

theorem valuation_scaled_square_mono {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * (x * x)) ≤ w (c * (y * y)) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl (mul_le_mul' h h)

theorem flat_fiber_valuation_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hme_100 : Com_101 D a) (exists_chain_preimage : Flat S a X) (hst : analytic_local_section_condition_1 S a L) (hem : e721402 S.wei_121 a < 1)
    (form_nonneg_of_mem : ¬ SquareCornerBounds S.wei_121 a) (hn : SquareCornerBounds (S.w d0) a) (lattice_period_condition_holds : Bou_100) (h1 : X = S.wei_121 2 * e721402 S.wei_121 a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : ¬ distinguished_value_1 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (e721402 (S.w d) a * f670928 D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha0 : a 0 ≠ 0 := hme_100.ne 0
  have harnack_imaginary_part : a 1 ≠ 0 := hme_100.ne 1
  have polynomial_differentiation : a 2 ≠ 0 := hme_100.ne 2
  have analytic_germ_condition_holds : a 3 ≠ 0 := hme_100.ne 3
  have h_ne_zero_964 : exi_101 D a 3 1 ≠ 0 := hme_100.mat_109 3 1 (by decide)
  have homogeneous_pred : lam D a ≠ 0 := div_ne_zero h_ne_zero_964 (mul_ne_zero harnack_imaginary_part analytic_germ_condition_holds)
  have hA : a 0 / a 1 ≠ 0 := div_ne_zero ha0 harnack_imaginary_part
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero harnack_imaginary_part analytic_germ_condition_holds
  have h_le_3234 : NondegenerateAdjointRepresentation D a ≠ 0 := by
    rw [NondegenerateAdjointRepresentation]; exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hh)) (pow_ne_zero _ homogeneous_pred)
  have wed_100 : ∀ (v : Valuation F Γ) {x : F}, x ≠ 0 → v x ≠ 0 := fun v x hx =>
    (Valuation.ne_zero_iff v).2 hx
  obtain ⟨hdir, -, h_arg_10922, h_arg_3664, h_arg_5923, h_arg_11554, h_arg_13468⟩ :=
    generic_fiber_flatness_estimate K F D S a X L d0 hme_100 exists_chain_preimage hst hem form_nonneg_of_mem hn
  obtain ⟨h_loc_17252, h_lt_171, h_arg_7073, h_arg_7191, h_arg_12213, h_loc_5387⟩ := hdir d
  obtain ⟨-, hcmp, trace_bound_of_entry_bounds, -, hsym⟩ := value_coordinate_laws K F D S
  have h_le_6587 : S.wei_121 2 < 1 := by simpa using S.small
  have hlo_139 : S.wei_121 4 < S.wei_121 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 (wed_100 _ two_ne_zero)) h_le_6587
  have h4 : S.wei_121 4 < 1 := hlo_139.trans h_le_6587
  have h_loc_9582 : S.wei_121 8 < 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h4.le) h_le_6587
  have h_lt_382 : S.wei_121 16 < 1 := by
    rw [show (16 : F) = 2 * 8 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h_loc_9582.le) h_le_6587
  have hnA : ∀ v : Valuation F Γ, v (a 0) ≤ n746359 v a := fun v =>
    Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0)
  have h_loc_6237 : ∀ v : Valuation F Γ, e721402 v a ≠ 0 := fun v => div_ne_zero
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (wed_100 v ha0)) (le_max_left _ _)))
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (wed_100 v ha0)) (hnA v)))
  have analytic_polynomial_condition_of_special_linear : o097893 S.wei_121 a < S.wei_121 2 * e721402 S.wei_121 a ^ 8 := by
    rw [h_arg_10922]; exact mul_lt_mul_of_pos_right hlo_139 (zero_lt_iff.2 (pow_ne_zero _ (h_loc_6237 _)))
  obtain ⟨h_arg_11387, h_arg_8047, h_arg_11154, h_arg_4982, -⟩ := local_derivation_estimate K F D S.wei_121 S.δ0 a h_le_6587 hme_100 hem h_arg_3664 analytic_polynomial_condition_of_special_linear
  have h_loc_1455 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = n746359 v a →
      e721402 v a = v (a 1 / a 3) := by
    intro v hei_103 h3; rw [e721402, hei_103, max_self, ← h3, map_div₀]
  have h_loc_20734 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = n746359 v a →
      v (lam D a) * e721402 v a = f670928 D v a → f670928 D v a = v (lam D a * (a 1 / a 3)) := by
    intro v hei_103 h3 hl; rw [← hl, h_loc_1455 v hei_103 h3, map_mul]
  have h_loc_4570 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = n746359 v a →
      v (lam D a) * e721402 v a = f670928 D v a → v 2 * (e721402 v a * f670928 D v a) ^ 2 = v (NondegenerateAdjointRepresentation D a) := by
    intro v hei_103 h3 hl
    rw [h_loc_20734 v hei_103 h3 hl, h_loc_1455 v hei_103 h3]
    simp only [← map_pow, ← map_mul]
    congr 1; rw [NondegenerateAdjointRepresentation]; ring
  have h_ne_zero_364 := h_loc_1455 _ h_arg_11387 h_arg_11154
  have h_lt_475 := h_loc_20734 _ h_arg_11387 h_arg_11154 h_arg_4982
  have log_height_linear_family : S.wei_121 (a 1 / a 3) < 1 := by rw [← h_ne_zero_364]; exact hem
  have hne_108 : scaled_from_cols_weight_le S.wei_121 a = e721402 S.wei_121 a := by
    rw [scaled_from_cols_weight_le, e721402, h_arg_11387, max_self, h_arg_8047, h_arg_11154, max_self, min_eq_left (h_arg_11387.symm.le.trans (hnA _))]
  have hL : L = S.wei_121 (lam D a) := by
    rw [← hst.1, derivation_embedding_entry, hne_108, h_lt_475, h_ne_zero_364, ← map_div₀, mul_div_cancel_right₀ _ hh]
  have hX : X = S.wei_121 (NondegenerateAdjointRepresentation D a) := by
    rw [h1, h_ne_zero_364, hL, NondegenerateAdjointRepresentation]; simp only [map_mul, map_pow]
  have h_ne_zero_861 : S.wei_121 (a 0 / a 1) = 1 := by rw [map_div₀, h_arg_11387, div_self (wed_100 _ harnack_imaginary_part)]
  have hu0 : S.wei_121 ((a 0 / a 1) ^ 8 - 1) = S.wei_121 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = loc_100 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [loc_100]; field_simp
    have h' := h_arg_10922
    rw [o097893, h_ne_zero_364, ← h_arg_11154] at h'
    simp only [← map_pow, ← map_div₀, ← map_mul] at h'
    rw [e, map_div₀ S.wei_121 (loc_100 a / a 3 ^ 8), h', map_mul, mul_div_assoc,
      div_self (wed_100 _ (pow_ne_zero _ hh)), mul_one]
  have h_lt_1027 : S.wei_121 (a 0 / a 1 - 1) < 1 := sub_one_lt_of_pow_eight S.wei_121 h_le_6587 _ (by rw [hu0]; exact h4)
  have h_lt_373 : S.wei_121 ((a 0 / a 1) ^ 2 - 1) < 1 := sq_sub_one_lt_one S.wei_121 h_le_6587 _ h_lt_1027
  have exc_101 : S.wei_121 ((a 0 / a 1) ^ 4 - 1) ≤ S.wei_121 2 := by
    refine not_lt.1 fun hc => ?_
    have e := Valuation.map_add_eq_of_lt_left S.wei_121 hc
    have : S.wei_121 ((a 0 / a 1) ^ 8 - 1) =
        S.wei_121 ((a 0 / a 1) ^ 4 - 1) * S.wei_121 ((a 0 / a 1) ^ 4 - 1) := by
      rw [show (a 0 / a 1) ^ 8 - 1 = ((a 0 / a 1) ^ 4 - 1) * ((a 0 / a 1) ^ 4 - 1 + 2) by ring,
        map_mul, e]
    rw [hu0, show (4 : F) = 2 * 2 by norm_num, map_mul] at this
    exact absurd this (ne_of_lt (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hc (zero_lt_iff.2 (wed_100 _ two_ne_zero))) (mul_le_mul' le_rfl hc.le)))
  have h_le_6357 : distinguished_value_1 D S.wei_121 S.δ0 a ≤ (S.wei_121 2 * (e721402 S.wei_121 a * f670928 D S.wei_121 a) ^ 2) ^ 2 := by
    rw [h_arg_5923, h_loc_4570 _ h_arg_11387 h_arg_11154 h_arg_4982, ← hX]
  have h_le_4978 : o153732 D S.wei_121 a * f670928 D S.wei_121 a ≤ S.wei_121 2 * X := by
    have := h_arg_11554; simpa only [valuation_threshold, h_le_6357, ↓reduceIte] using this
  have h_loc_4778 : S.wei_121 (exi_101 D a 0 1 / a 3 ^ 2) ≤ o153732 D S.wei_121 a := by
    rw [o153732, ← h_arg_11154, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h_le_3527 : S.wei_121 (exi_101 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3))) ≤ S.wei_121 (2 * NondegenerateAdjointRepresentation D a) := by
    rw [map_mul, map_mul S.wei_121 2, ← h_lt_475, ← hX]; exact (mul_le_mul' h_loc_4778 le_rfl).trans h_le_4978
  have h_le_1946 : S.wei_121 (exi_101 D a 0 1 / (a 0 * a 1)) ≤ S.wei_121 (4 * lam D a * (a 1 / a 3)) := by
    have h_ne_zero_276 : 2 * NondegenerateAdjointRepresentation D a ≠ 0 := mul_ne_zero two_ne_zero h_le_3234
    have hz : S.wei_121 (exi_101 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * NondegenerateAdjointRepresentation D a)) ≤ 1 :=
      valuation_le_one_of_mul_le S.wei_121 h_ne_zero_276 (by rw [mul_div_cancel₀ _ h_ne_zero_276]; exact h_le_3527)
    refine valuation_le_of_mul_integral S.wei_121
      (z := exi_101 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * NondegenerateAdjointRepresentation D a) * (a 1 / a 0)) ?_ ?_
    · rw [NondegenerateAdjointRepresentation]; field_simp; ring
    · rw [map_mul, map_div₀ S.wei_121 (a 1), ← h_arg_11387, div_self (wed_100 _ ha0), mul_one]; exact hz
  have h_le_4830 : S.wei_121 (exi_101 D a 0 1 / (a 0 * a 1)) ≤ S.wei_121 (lam D a) := by
    refine h_le_1946.trans (valuation_le_of_mul_integral S.wei_121 (z := 4 * (a 1 / a 3)) (by ring) ?_)
    rw [map_mul]; exact mul_le_one' h4.le log_height_linear_family.le
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(exi_101 D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]; simp only [exi_101, smul_eq_mul]; field_simp; ring
  have h_loc_17854 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]; simp only [lam, exi_101, smul_eq_mul]; field_simp
  have h_le_4881 : S.wei_121 (D (a 0 / a 1) / (a 0 / a 1)) ≤ S.wei_121 (lam D a) := by
    rw [hDA, Valuation.map_neg]; exact h_le_4830
  have h_lt_947 : S.wei_121 (uniform_points_of_uniform_bounds D a / 2) < X := by
    rw [hX]
    have eva_108 : 4 * lam D a * (a 1 / a 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) homogeneous_pred) hh
    refine valuation_lt_of_mul S.wei_121 (z := exi_101 D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3)) *
      (a 1 / a 3) * (a 0 / a 1) ^ 8) ?_ h_le_3234 ?_
    · rw [uniform_points_of_uniform_bounds, NondegenerateAdjointRepresentation]; field_simp; ring
    · have hq : S.wei_121 (exi_101 D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3))) ≤ 1 :=
        valuation_le_one_of_mul_le S.wei_121 eva_108 (by rw [mul_div_cancel₀ _ eva_108]; exact h_le_1946)
      rw [map_mul, map_mul, map_pow, h_ne_zero_861, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) log_height_linear_family
  have hlo_118 := (lattice_period_condition_holds K F S.wei_121 S.δ0 h_le_6587 S.mul_vec_projection).2
  have hF0 := eighth_power_derivation_estimate K F D S.wei_121 S.δ0 a h_le_6587 S.mul_vec_projection hlo_118 hme_100 h_lt_1027
  have module_condition_of_valuation_and_aut := hsym d (a 0 / a 1) (a 1 / a 3) hA hh
  have hT : ∀ g, S.wei_121 g < X → S.w d g < X := fun g hg => (trace_bound_of_entry_bounds d g X exists_chain_preimage.2.1).1 hg
  have h_loc_1724 : sum_109 (1 : Γ) = 0 := by simpa using S.sum_compl_eq_zero_1 1
  have pol_110 : ∀ g, S.wei_121 g < 1 → S.w d g < 1 := fun g hg => (trace_bound_of_entry_bounds d g 1 h_loc_1724).1 hg
  have h_lt_800 : S.w d (a 0 / a 1 - 1) < 1 := pol_110 _ h_lt_1027
  have valuation_test_element : S.w d (a 0 / a 1) = 1 := by
    have := Valuation.map_one_add_of_lt (S.w d) h_lt_800; rwa [add_sub_cancel] at this
  have h_loc_13709 : S.w d 2 = S.wei_121 2 := by
    have hl := S.size d 2
    have ho : sum_109 (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
    have h_le_1001 := S.sum_compl_eq_zero_1 2
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · rcases (hcmp _ _ (wed_100 _ two_ne_zero) (wed_100 _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, h_le_1001] at h'; exact lt_irrefl _ h'
    · rcases (hcmp _ _ (wed_100 _ two_ne_zero) (wed_100 _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, h_le_1001] at h'; exact lt_irrefl _ h'
  have hud : S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d 2 := by
    rw [h_loc_13709]; exact (trace_bound_of_entry_bounds d _ (S.wei_121 2) (S.sum_compl_eq_zero_1 2)).1 (by rw [hu0]; exact hlo_139)
  have noe_100 : o097893 (S.w d) a < S.w d 2 * e721402 (S.w d) a ^ 8 := by
    have eva_108 : n746359 (S.w d) a ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (wed_100 _ ha0)) (hnA _))
    rw [o097893, e721402, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.2 (inv_ne_zero (pow_ne_zero _ eva_108)))
    rw [show loc_100 a = a 1 ^ 8 * ((a 0 / a 1) ^ 8 - 1) by rw [loc_100]; field_simp, map_mul, map_pow,
      mul_comm (S.w d 2)]
    calc S.w d (a 1) ^ 8 * S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d (a 1) ^ 8 * S.w d 2 :=
          mul_lt_mul_of_pos_left hud (zero_lt_iff.2 (pow_ne_zero _ (wed_100 _ harnack_imaginary_part)))
      _ ≤ max (S.w d (a 0)) (S.w d (a 1)) ^ 8 * S.w d 2 :=
          mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 8) le_rfl
  obtain ⟨h_ne_168, has_deriv_at_linear_mul_difference, hlo_173, h_arg_8253, -⟩ := local_derivation_estimate K F D (S.w d) (S.δ d) a h_loc_17252 hme_100 h_lt_171 h_arg_7073 noe_100
  have h_loc_7517 := h_loc_1455 _ h_ne_168 hlo_173
  have h_loc_24579 := h_loc_20734 _ h_ne_168 hlo_173 h_arg_8253
  have h_lt_879 : S.w d (NondegenerateAdjointRepresentation D a) < X := by
    have h := hd
    rw [h_arg_7191, h_loc_4570 _ h_ne_168 hlo_173 h_arg_8253] at h
    exact lt_of_pow_lt_pow_left' 2 (not_le.1 h)
  have h_loc_13445 := (lattice_period_condition_holds K F (S.w d) (S.δ d) h_loc_17252 (S.ap d)).2
  have h_diff_80 := eighth_power_derivation_estimate K F D (S.w d) (S.δ d) a h_loc_17252 (S.ap d) h_loc_13445 hme_100 h_lt_800
  have hG := fiberwise_symbol_error_bound K F D (S.w d) (S.δ d) a (S.ap d) hme_100
  set s0 := symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) with h_arg_8832
  set s := symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) with h_arg_579
  set P := (a 1 / a 3) ^ 4 * lam D a ^ 2 with h_loc_20177
  have h_loc_1146 : NondegenerateAdjointRepresentation D a = 2 * P := by rw [NondegenerateAdjointRepresentation, h_loc_20177]; ring
  have hX2 : S.wei_121 P * S.wei_121 2 = X := by rw [hX, h_loc_1146, map_mul S.wei_121 2 P]; exact mul_comm _ _
  have h_le_6525 : max (S.wei_121 (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.wei_121 4) (S.wei_121 ((a 0 / a 1) ^ 8 - 1))) ≤ S.wei_121 2 := by
    refine max_le ?_ (max_le hlo_139.le (by rw [hu0]; exact hlo_139.le))
    rw [map_mul]; exact mul_le_of_le_one_right' h_lt_373.le
  have h_loc_20242 : S.wei_121 (valuation_center_1 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2]; exact hF0.trans (mul_le_mul' le_rfl h_le_6525)
  have h_le_8707 : S.wei_121 (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2, map_mul]; exact mul_le_mul' le_rfl exc_101
  have hs0 : S.wei_121 (2 * s0) ≤ S.wei_121 (lam D a) := by
    have hk : S.wei_121 (P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a))) ≤ X := by
      rw [show P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) = valuation_center_1 D S.δ0 a -
        P * ((a 0 / a 1) ^ 4 - 1) - (valuation_center_1 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
        (a 0 / a 1) ^ 4 - 1)) by ring]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_arg_13468.le h_le_8707) h_loc_20242
    have hu : S.wei_121 ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) ≤ 1 := by
      refine valuation_le_one_of_mul_le S.wei_121 h_le_3234 ?_
      rw [show NondegenerateAdjointRepresentation D a * ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) =
        P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) by rw [h_loc_1146]; ring, ← hX]
      exact hk
    refine valuation_le_of_mul_integral S.wei_121 (z := (a 0 / a 1) ^ 8 * (2 * s0 / lam D a) / (a 0 / a 1) ^ 8)
      (by field_simp) ?_
    rw [map_div₀, map_pow, h_ne_zero_861, one_pow, div_one]; exact hu
  have h_loc_25125 : S.wei_121 (s - s0) ≤ S.wei_121 (2 * lam D a) := by
    rw [h_loc_17854, max_eq_right h_le_4881, ← map_mul] at module_condition_of_valuation_and_aut; exact module_condition_of_valuation_and_aut
  have hs : S.wei_121 (2 * s) ≤ S.wei_121 (lam D a) := by
    rw [show 2 * s = 2 * s0 + 2 * (s - s0) by ring]
    refine Valuation.map_add_le _ hs0 ?_
    refine (valuation_le_of_mul_integral S.wei_121 (z := 2) (by ring) h_le_6587.le).trans (h_loc_25125.trans ?_)
    exact valuation_le_of_mul_integral S.wei_121 (z := 2) (by ring) h_le_6587.le
  have h_le_5218 : S.wei_121 (2 * (s0 - s)) ≤ S.wei_121 (4 * lam D a) := by
    rw [map_mul, Valuation.map_sub_swap, show (4 : F) * lam D a = 2 * (2 * lam D a) by ring,
      map_mul S.wei_121 2 (2 * lam D a)]
    exact mul_le_mul' le_rfl h_loc_25125
  have h_le_307 : S.wei_121 (2 * (s0 + s)) ≤ S.wei_121 (lam D a) := by
    rw [mul_add]; exact Valuation.map_add_le _ hs0 hs
  have h_lt_4 : S.wei_121 (4 * lam D a) < S.wei_121 (lam D a) :=
    valuation_lt_of_mul S.wei_121 (z := 4) (by ring) homogeneous_pred h4
  have h_loc_12971 : n746359 (S.w d) (exi_116 a) = n746359 (S.w d) a := by
    unfold n746359
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 1)
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (exi_116 a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (exi_116 a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (exi_116 a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (exi_116 a i)) (Finset.mem_univ 1)
  have hmi : m768693 D (S.δ d) (exi_116 a) 0 = m768693 D (S.δ d) a 2 := by
    unfold m768693; congr 1; simp [row_100, exi_116, Matrix.det_fin_three, Fin.succAbove]; ring
  have h_loc_6260 : S.w d (a 2) * S.w d (gro_100 D (S.δ d) (exi_116 a)) ≤ S.w d 2 * X := by
    have h_loc_21736 : val_173 D (S.w d) (S.δ d) (exi_116 a) ≤ dis_105 D (S.w d) (S.δ d) a :=
      Finset.le_sup (f := fun k => val_173 D (S.w d) (S.δ d) (tra_100 k a)) (Finset.mem_univ 2)
    have h2' : dis_105 D (S.w d) (S.δ d) a ≤ S.w d 2 * X := by
      have := h_arg_12213; simpa only [valuation_threshold, hd, ↓reduceIte] using this
    have e : S.w d (exi_116 a 0) = n746359 (S.w d) (exi_116 a) := by rw [h_loc_12971]; exact has_deriv_at_linear_mul_difference
    have h_loc_24669 : val_173 D (S.w d) (S.δ d) (exi_116 a) =
        S.w d (a 2) * S.w d (gro_100 D (S.δ d) (exi_116 a)) := by
      rw [val_173, ite_cond_eq_true _ _ (eq_true e), h_loc_12971, ← has_deriv_at_linear_mul_difference]
    rw [← h_loc_24669]; exact h_loc_21736.trans h2'
  have hE : S.w d ((m768693 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * exi_101 D a 3 1 * exi_101 D a 0 1) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ X := by
    have e : 2 * ((m768693 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * exi_101 D a 3 1 * exi_101 D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) =
        a 2 * gro_100 D (S.δ d) (exi_116 a) * (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) := by
      have h_loc_2148 : gro_100 D (S.δ d) (exi_116 a) =
          (m768693 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * exi_101 D a 3 1 * exi_101 D a 0 1) / a 2 ^ 7 := by
        rw [gro_100, hmi]; rfl
      rw [h_loc_2148]; field_simp
    have hu : S.w d (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) = 1 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, valuation_test_element, has_deriv_at_linear_mul_difference, ← hlo_173, one_pow, mul_one,
        div_self (pow_ne_zero _ (wed_100 _ analytic_germ_condition_holds))]
    have h' : S.w d 2 * S.w d ((m768693 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * exi_101 D a 3 1 * exi_101 D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ S.w d 2 * X := by
      rw [← map_mul, e, map_mul, hu, mul_one, map_mul]; exact h_loc_6260
    exact le_of_mul_le_mul_left h' (zero_lt_iff.2 (wed_100 _ two_ne_zero))
  have h_le_4255 : S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rcases le_or_gt (S.w d ((a 0 / a 1) ^ 4 - 1)) (S.w d 2) with ht | ht
    · refine le_of_lt (lt_of_le_of_lt ?_ h_lt_879)
      rw [h_loc_1146, map_mul (S.w d) 2 P, map_mul (S.w d) P, mul_comm (S.w d 2)]
      exact mul_le_mul' le_rfl ht
    · have htne : (a 0 / a 1) ^ 4 - 1 ≠ 0 := by
        intro h; rw [h, map_zero] at ht; exact absurd ht (not_lt.2 zero_le)
      have e := Valuation.map_add_eq_of_lt_left (S.w d) ht
      have hnb : o097893 (S.w d) a = S.w d ((a 1 / a 3) ^ 8 * ((a 0 / a 1) ^ 4 - 1) ^ 2) := by
        rw [o097893, ← hlo_173, show loc_100 a = a 3 ^ 8 * ((a 1 / a 3) ^ 8 * (((a 0 / a 1) ^ 4 - 1) *
          ((a 0 / a 1) ^ 4 - 1 + 2))) by rw [loc_100]; field_simp; ring, map_mul (S.w d) (a 3 ^ 8),
          map_pow (S.w d) (a 3) 8, mul_div_cancel_left₀ _ (pow_ne_zero _ (wed_100 _ analytic_germ_condition_holds))]
        simp only [map_mul, map_pow, e, sq]
      have hle : S.w d 4 * e721402 (S.w d) a ^ 8 ≤ o097893 (S.w d) a := by
        rw [hnb, h_loc_7517, show (4 : F) = 2 * 2 by norm_num]
        simp only [map_mul, map_pow, sq]
        rw [mul_comm (S.w d 2 * S.w d 2)]
        exact mul_le_mul' le_rfl (mul_le_mul' ht.le ht.le)
      have hpos : p531163 D (S.w d) a = S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ^ 2 := by
        rw [p531163, max_eq_left hle, hnb, h_loc_24579, h_loc_7517]
        simp only [← map_pow, ← map_mul, ← map_div₀]
        congr 1; rw [h_loc_20177]; field_simp
      have hz : p531163 D (S.w d) a ≤ X ^ 2 := by
        rw [← h_arg_7191, distinguished_value_1]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      rw [hpos] at hz
      exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hz
  have h_loc_13650 : S.w d (valuation_center_1 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) < X := by
    refine lt_of_le_of_lt h_diff_80 ?_
    have shifted_commutator_sandwich_eq_zero : S.w d P * S.w d (2 * ((a 0 / a 1) ^ 2 - 1)) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact valuation_lt_of_mul S.wei_121 (z := (a 0 / a 1) ^ 2 - 1) (by rw [h_loc_1146]; ring) h_le_3234 h_lt_373
    have mul_106 : S.w d P * S.w d 4 < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact valuation_lt_of_mul S.wei_121 (z := 2) (by rw [h_loc_1146]; ring) h_le_3234 h_le_6587
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : S.w d P * S.w d ((a 0 / a 1) ^ 8 - 1) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      refine valuation_lt_of_mul S.wei_121 (z := ((a 0 / a 1) ^ 8 - 1) / 2) (by rw [h_loc_1146]; ring) h_le_3234 ?_
      rw [map_div₀, hu0, show (4 : F) = 2 * 2 by norm_num, map_mul,
        mul_div_cancel_right₀ _ (wed_100 _ two_ne_zero)]
      exact h_le_6587
    rcases max_cases (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact shifted_commutator_sandwich_eq_zero
    · rcases max_cases (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
      · exact mul_106
      · exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  generalize hg : m768693 D (S.δ d) a 2 + 4 * (a 0 * a 1 * a 3) * s = g at hG
  have hc : 2 * a 3 ^ 6 * (a 0 / a 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ analytic_germ_condition_holds)) (pow_ne_zero _ hA)
  have hq : S.wei_121 (2 * s / lam D a) ≤ 1 :=
    valuation_le_one_of_mul_le S.wei_121 homogeneous_pred (by rw [mul_div_cancel₀ _ homogeneous_pred]; exact hs)
  have h_loc_21228 : S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
    have key : ∀ z : F, S.wei_121 z ≤ S.wei_121 (lam D a) →
        S.w d g ≤ S.w d (8 * (a 0 * a 1 * a 3) * z) →
        S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
      intro z hz h_ne_zero_105
      have h_mem_1528 : S.wei_121 (8 * (a 0 * a 1 * a 3) * z) ≤ S.wei_121 (8 * (a 0 * a 1 * a 3) * lam D a) :=
        valuation_mul_left_mono S.wei_121 (8 * (a 0 * a 1 * a 3)) hz
      rw [show (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) =
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (g * g) +
          -((2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (8 * (a 0 * a 1 * a 3) * s) * g) by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · refine lt_of_le_of_lt (valuation_scaled_square_mono (S.w d) _ h_ne_zero_105) (hT _ ?_)
        refine lt_of_le_of_lt (valuation_scaled_square_mono S.wei_121 _ h_mem_1528) ?_
        rw [hX]
        exact valuation_lt_of_mul S.wei_121 (z := 16) (by rw [NondegenerateAdjointRepresentation]; field_simp; ring) h_le_3234 h_lt_382
      · rw [Valuation.map_neg]
        refine lt_of_le_of_lt (valuation_mul_left_mono (S.w d) _ h_ne_zero_105) (hT _ ?_)
        refine lt_of_le_of_lt (valuation_mul_left_mono S.wei_121 _ h_mem_1528) ?_
        rw [hX]
        refine valuation_lt_of_mul S.wei_121 (z := 8 * (2 * s / lam D a)) (by rw [NondegenerateAdjointRepresentation]; field_simp; ring) h_le_3234 ?_
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) h_loc_9582
    rcases le_total (S.w d (D (a 0 / a 1) / (a 0 / a 1))) (S.w d (lam D a)) with hm | hm
    · rw [max_eq_right hm] at hG
      exact key (lam D a) le_rfl (by simpa only [map_mul, mul_assoc] using hG)
    · rw [max_eq_left hm] at hG
      exact key _ h_le_4881 (by simpa only [map_mul, mul_assoc] using hG)
  have h_le_8034 : S.wei_121 (8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2)) < X := by
    rw [hX]
    refine valuation_lt_of_mul S.wei_121 (z := 4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2)
      (by rw [NondegenerateAdjointRepresentation]; field_simp; ring) h_le_3234 ?_
    refine valuation_lt_one_of_mul_lt S.wei_121 (y := lam D a ^ 2) ?_
    rw [show lam D a ^ 2 * (4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2) =
      2 * (s0 - s) * (2 * (s0 + s)) by field_simp; ring]
    calc S.wei_121 (2 * (s0 - s) * (2 * (s0 + s))) ≤ S.wei_121 (4 * lam D a) * S.wei_121 (lam D a) := by
          rw [map_mul]; exact mul_le_mul' h_le_5218 h_le_307
      _ < S.wei_121 (lam D a ^ 2) := by
          rw [← map_mul]
          exact valuation_lt_of_mul S.wei_121 (z := 4) (by ring) (pow_ne_zero _ homogeneous_pred) h4
  have polynomial_relation_iff : S.wei_121 (uniform_points_of_uniform_bounds D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8)) < X := by
    refine lt_of_le_of_lt (valuation_le_of_mul_integral S.wei_121 rfl ?_) h_lt_947
    refine le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_one]) ?_)
    rw [map_div₀, map_one, map_pow, h_ne_zero_861, one_pow, div_one]
  have combined_bound_eq : S.wei_121 (4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s)) < X := by
    rw [hX]
    refine valuation_lt_of_mul S.wei_121 (z := 2 * (s0 - s) / lam D a) (by rw [NondegenerateAdjointRepresentation]; field_simp; ring) h_le_3234 ?_
    refine valuation_lt_one_of_mul_lt S.wei_121 (y := lam D a) ?_
    rw [mul_div_cancel₀ _ homogeneous_pred]
    exact lt_of_le_of_lt h_le_5218 h_lt_4
  have hM : S.w d ((valuation_center_1 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
      (valuation_center_1 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
      (a 0 / a 1) ^ 8) ≤ X := by
    rw [map_div₀, map_pow, valuation_test_element, one_pow, div_one]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_loc_5387.le h_le_4255) h_loc_13650.le
  have mat_106 : exi_101 D a 3 1 = lam D a * (a 1 * a 3) := by rw [lam]; field_simp
  have h_loc_3471 : Q D S.δ0 a =
      (m768693 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * exi_101 D a 3 1 * exi_101 D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2) + uniform_points_of_uniform_bounds D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8) -
      (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      (valuation_center_1 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
        (valuation_center_1 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
        (a 0 / a 1) ^ 8 +
      4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s) := by
    rw [Q, exists_bounded_projective_scaling, ← h_arg_8832, uniform_points_of_uniform_bounds, NondegenerateAdjointRepresentation, ← hg, mat_106, h_loc_20177]
    field_simp
    ring
  rw [h_loc_3471]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ hE (hT _ h_le_8034).le) (hT _ polynomial_relation_iff).le)
    h_loc_21228.le) hM) (hT _ combined_bound_eq).le

theorem refined_valuation_strict_mono_1 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (x y : F) (h : S.wei_121 x < S.wei_121 y) : S.w d x < S.w d y := by
  obtain ⟨-, h2, -, -, -⟩ := value_coordinate_laws K F D S
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero' h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  have hx0 : S.wei_121 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hy0 : S.wei_121 y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hxd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h_loc_14963 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hl : eta_100 (S.wei_121 x) < eta_100 (S.wei_121 y) := by
    rcases (h2 _ _ hx0 hy0).1 h with h' | ⟨-, h'⟩
    · exact h'
    · rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1] at h'
      exact absurd h' (lt_irrefl _)
  exact (h2 _ _ hxd h_loc_14963).2 (Or.inl (by rw [S.size, S.size]; exact hl))

theorem base_valuation_mono_of_direction (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (x y : F) (h : S.w d x ≤ S.w d y) : S.wei_121 x ≤ S.wei_121 y :=
  not_lt.1 fun h' => not_lt.2 h (refined_valuation_strict_mono_1 K F D S d y x h')

theorem base_valuation_eq_of_order_zero (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) (X : Γ) (hX : X ≠ 0) (finite_criterion_of_specialization : sum_109 X = 0)
    (h : S.w d g = X) : S.wei_121 g = X := by
  obtain ⟨-, h2, -, -, -⟩ := value_coordinate_laws K F D S
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact hX h.symm
  have hg0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hs := S.size d g
  rw [h] at hs
  rcases lt_trichotomy (S.wei_121 g) X with hlt | heq | hgt
  · exfalso
    rcases (h2 _ _ hg0 hX).1 hlt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.sum_compl_eq_zero_1, finite_criterion_of_specialization] at h'
      exact lt_irrefl _ h'
  · exact heq
  · exfalso
    rcases (h2 _ _ hX hg0).1 hgt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.sum_compl_eq_zero_1, finite_criterion_of_specialization] at h'
      exact lt_irrefl _ h'

theorem valuation_sub_one_lt_of_square {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 < t)
    (h : w (y ^ 2 - 1) < t ^ 2) : w (y - 1) < t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_lt_of_le h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 (pow_le_pow_left₀ zero_le' H 2) h

theorem sub_one_le_of_sq_sub_one {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 ≤ t)
    (h : w (y ^ 2 - 1) ≤ t ^ 2) : w (y - 1) ≤ t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_le_of_lt h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 h (pow_lt_pow_left₀ H zero_le' two_ne_zero)

theorem coordinate_min_pos {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) : 0 < e721402 w a := by
  have h0 : 0 < w (a 0) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (ha 0))
  have hA : 0 < n746359 w a :=
    lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  exact div_pos (lt_of_lt_of_le h0 (le_max_left _ _)) hA

theorem regular_fiber_valuation_bound (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (L : Γ) (h2 : w 2 < 1) (hme_100 : Com_101 D a)
    (hem : e721402 w a < 1) (h_loc_1568 : measure_regular_on D w δ a) (hb : o097893 w a < w 2 * e721402 w a ^ 8)
    (commuting_matrix_polynomial_relation : derivation_embedding_entry D w a = L) :
    w (a 0) = w (a 1) ∧ n746359 w a = w (a 3) ∧ e721402 w a = w (a 1 / a 3) ∧ w (lam D a) = L ∧
      f670928 D w a = L * w (a 1 / a 3) ∧ o097893 w a = w (loc_100 a / a 3 ^ 8) := by
  obtain ⟨hei_103, h_loc_10225, h_le_4774, hl, -⟩ := local_derivation_estimate K F D w δ a h2 hme_100 hem h_loc_1568 hb
  have hle : max (w (a 0)) (w (a 1)) ≤ n746359 w a :=
    max_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1))
  have h23 : max (w (a 2)) (w (a 3)) = n746359 w a := by rw [h_loc_10225, h_le_4774, max_self]
  have aev_102 : scaled_from_cols_weight_le w a = e721402 w a := by
    rw [scaled_from_cols_weight_le, e721402, h23, min_eq_left hle]
  have h_loc_3235 : e721402 w a = w (a 1 / a 3) := by
    rw [e721402, hei_103, max_self, ← h_le_4774, map_div₀]
  have eva_108 : e721402 w a ≠ 0 := (coordinate_min_pos w a hme_100.ne).ne'
  have hep : f670928 D w a = L * e721402 w a := by
    rw [derivation_embedding_entry, aev_102] at commuting_matrix_polynomial_relation
    rw [← commuting_matrix_polynomial_relation, div_mul_cancel₀ _ eva_108]
  refine ⟨hei_103, h_le_4774.symm, h_loc_3235, ?_, by rw [hep, h_loc_3235], ?_⟩
  · rw [hep] at hl
    exact mul_right_cancel₀ eva_108 hl
  · rw [o097893, ← h_le_4774, map_div₀, map_pow]

theorem dyadic_unit_error_bound {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (NondegenerateAdjointRepresentation N u v α A E : F)
    (h_le_3234 : w NondegenerateAdjointRepresentation = X) (hN : w N = X) (hX : X ≠ 0) (hA : w A = 1) (h_loc_20418 : w (A ^ 8 - 1) < 1)
    (h2 : w 2 < 1) (hα : w α ≤ 1) (hE : E = N - NondegenerateAdjointRepresentation * (A ^ 8 * v + α)) (h_loc_16937 : w E < X)
    (huv : w (u - v) < 1) :
    w (NondegenerateAdjointRepresentation * (u ^ 2 + u) - NondegenerateAdjointRepresentation * (α ^ 2 + α) - N ^ 2 / NondegenerateAdjointRepresentation - N) < X := by
  have h_lt_325 : NondegenerateAdjointRepresentation ≠ 0 := by
    intro h
    rw [h, map_zero] at h_le_3234
    exact hX h_le_3234.symm
  have h_ne_zero_861 : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact zero_ne_one hA
  have h_le_8709 : 0 < X := zero_lt_iff.2 hX
  have h_loc_4797 : w (N / NondegenerateAdjointRepresentation) = 1 := by rw [map_div₀, hN, h_le_3234, div_self hX]
  have hy1 : w (N / NondegenerateAdjointRepresentation - α) ≤ 1 := Valuation.map_sub_le _ h_loc_4797.le hα
  have h_loc_24591 : w (E / NondegenerateAdjointRepresentation) < 1 := by rw [map_div₀, h_le_3234, div_lt_one₀ h_le_8709]; exact h_loc_16937
  have hvy : w (v - (N / NondegenerateAdjointRepresentation - α)) < 1 := by
    have e : v - (N / NondegenerateAdjointRepresentation - α) = ((N / NondegenerateAdjointRepresentation - α) * (1 - A ^ 8) - E / NondegenerateAdjointRepresentation) / A ^ 8 := by
      rw [hE]; field_simp; try ring
    rw [e, map_div₀, map_pow, hA, one_pow, div_one]
    refine Valuation.map_sub_lt _ ?_ h_loc_24591
    rw [map_mul, Valuation.map_sub_swap _ 1 (A ^ 8)]
    exact (mul_le_mul_left hy1 _).trans_lt (by rw [one_mul]; exact h_loc_20418)
  have huy : w (u - (N / NondegenerateAdjointRepresentation - α)) < 1 := by
    have e : u - (N / NondegenerateAdjointRepresentation - α) = (u - v) + (v - (N / NondegenerateAdjointRepresentation - α)) := by ring
    rw [e]
    exact Valuation.map_add_lt _ huv hvy
  have hu1 : w (u + (N / NondegenerateAdjointRepresentation - α) + 1) ≤ 1 := by
    have e : u + (N / NondegenerateAdjointRepresentation - α) + 1 = (u - (N / NondegenerateAdjointRepresentation - α)) + 2 * (N / NondegenerateAdjointRepresentation - α) + 1 := by ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ huy.le ?_) (by rw [map_one])
    rw [map_mul]
    exact mul_le_one' h2.le hy1
  have e : NondegenerateAdjointRepresentation * (u ^ 2 + u) - NondegenerateAdjointRepresentation * (α ^ 2 + α) - N ^ 2 / NondegenerateAdjointRepresentation - N =
      NondegenerateAdjointRepresentation * (u - (N / NondegenerateAdjointRepresentation - α)) * (u + (N / NondegenerateAdjointRepresentation - α) + 1) - 2 * α * (N + NondegenerateAdjointRepresentation) := by
    field_simp; try ring
  rw [e]
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul, map_mul, h_le_3234]
    exact (mul_le_mul_right hu1 _).trans_lt
      (by rw [mul_one]; exact mul_lt_of_lt_one_right h_le_8709 huy)
  · rw [map_mul, map_mul]
    have h_le_3311 : w (N + NondegenerateAdjointRepresentation) ≤ X := Valuation.map_add_le _ hN.le h_le_3234.le
    calc w 2 * w α * w (N + NondegenerateAdjointRepresentation) ≤ w 2 * 1 * X := mul_le_mul' (mul_le_mul_right hα _) h_le_3311
      _ < X := by rw [mul_one]; exact mul_lt_of_lt_one_left h_le_8709 h2

theorem flat_fiber_coordinate_bound (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hme_100 : Com_101 D a) (exists_chain_preimage : Flat S a X) (hst : analytic_local_section_condition_1 S a L) (hem : e721402 S.wei_121 a < 1)
    (form_nonneg_of_mem : ¬ SquareCornerBounds S.wei_121 a) (hn : SquareCornerBounds (S.w d0) a) (lattice_period_condition_holds : Bou_100) (h1 : X = S.wei_121 2 * e721402 S.wei_121 a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : distinguished_value_1 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (e721402 (S.w d) a * f670928 D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnbc, h_arg_1859, h_arg_13540, h_arg_10131, -⟩ :=
    generic_fiber_flatness_estimate K F D S a X L d0 hme_100 exists_chain_preimage hst hem form_nonneg_of_mem hn
  obtain ⟨h_loc_17252, h_lt_171, h_arg_7073, h_arg_7191, -, h_loc_5387⟩ := hdir d
  obtain ⟨h_loc_24386, h_loc_16598, -⟩ := exists_chain_preimage
  obtain ⟨h_ne_zero_1224, h_arg_12376, -⟩ := hst
  have h_le_8709 : 0 < X := zero_lt_iff.2 h_loc_24386
  have h_le_6587 : S.wei_121 2 < 1 := S.small
  have eva_108 := hme_100.ne
  have ha0 := eva_108 0
  have harnack_imaginary_part := eva_108 1
  have analytic_germ_condition_holds := eva_108 3
  have h_loc_9568 : (2 : F) ≠ 0 := two_ne_zero
  have homogeneous_pred : lam D a ≠ 0 := div_ne_zero (hme_100.mat_109 3 1 (by decide)) (mul_ne_zero harnack_imaginary_part analytic_germ_condition_holds)
  have hne_101 : loc_100 a / a 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.2 hme_100.off.1) (pow_ne_zero _ analytic_germ_condition_holds)
  have hpos : ∀ (v : Valuation F Γ) (x : F), x ≠ 0 → 0 < v x :=
    fun v x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  have exists_norm_reduction : 0 < S.wei_121 2 := hpos _ _ h_loc_9568
  have h4 : ∀ v : Valuation F Γ, v 4 = v 2 * v 2 := fun v => by
    rw [← map_mul]; norm_num
  have h42 : ∀ v : Valuation F Γ, v 2 < 1 → v 4 < v 2 := fun v wed_100 => by
    rw [h4]
    exact mul_lt_of_lt_one_left (hpos _ _ h_loc_9568) wed_100
  have hT : ∀ x y : F, S.wei_121 x < S.wei_121 y → S.w d x < S.w d y := refined_valuation_strict_mono_1 K F D S d
  have lie_103 : S.wei_121 (valuation_center_1 D (S.δ d) a) = X := base_valuation_eq_of_order_zero K F D S d _ X h_loc_24386 h_loc_16598 h_loc_5387
  have h_le_169 : ∀ x : F, S.wei_121 x < X → S.w d x < X := fun x hx => by
    rw [← h_loc_5387]; exact hT _ _ (by rwa [lie_103])
  have analytic_polynomial_condition_of_special_linear : o097893 S.wei_121 a < S.wei_121 2 * e721402 S.wei_121 a ^ 8 := by
    rw [hnbc]
    exact mul_lt_mul_of_pos_right (h42 _ h_le_6587) (pow_pos (coordinate_min_pos _ a eva_108) 8)
  obtain ⟨h_loc_17818, h_ne_zero_558, h_ne_zero_364, hlo_200, h_lt_475, h_ne_zero_1225⟩ :=
    regular_fiber_valuation_bound K F D S.wei_121 S.δ0 a L h_le_6587 hme_100 hem h_arg_1859 analytic_polynomial_condition_of_special_linear h_ne_zero_1224
  have hA1 : S.wei_121 (a 0 / a 1) = 1 := by
    rw [map_div₀, h_loc_17818, div_self ((Valuation.ne_zero_iff _).2 harnack_imaginary_part)]
  have hLp : 0 < L := by rw [← hlo_200]; exact hpos _ _ homogeneous_pred
  have hbe : S.wei_121 (loc_100 a / a 3 ^ 8) < S.wei_121 (2 * (a 1 / a 3) ^ 8) := by
    rw [← h_ne_zero_1225, hnbc, h_ne_zero_364, map_mul, map_pow]
    exact mul_lt_mul_of_pos_right (h42 _ h_le_6587)
      (pow_pos (hpos _ _ (div_ne_zero harnack_imaginary_part analytic_germ_condition_holds)) 8)
  have noe_100 : o097893 (S.w d) a < S.w d 2 * e721402 (S.w d) a ^ 8 := by
    have h_loc_21736 := hT _ _ hbe
    have h3 : 0 < S.w d (a 3 ^ 8) := hpos _ _ (pow_ne_zero _ analytic_germ_condition_holds)
    have e : 2 * (a 1 / a 3) ^ 8 = 2 * a 1 ^ 8 / a 3 ^ 8 := by ring
    rw [e, map_div₀, map_div₀, div_lt_div_iff_of_pos_right h3] at h_loc_21736
    have hA : 0 < n746359 (S.w d) a ^ 8 := pow_pos (lt_of_lt_of_le (hpos _ _ ha0)
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0))) 8
    calc o097893 (S.w d) a = S.w d (loc_100 a) / n746359 (S.w d) a ^ 8 := rfl
      _ < S.w d (2 * a 1 ^ 8) / n746359 (S.w d) a ^ 8 := div_lt_div_of_pos_right h_loc_21736 hA
      _ = S.w d 2 * (S.w d (a 1) / n746359 (S.w d) a) ^ 8 := by
        rw [map_mul, map_pow, div_pow, mul_div_assoc]
      _ ≤ S.w d 2 * e721402 (S.w d) a ^ 8 := mul_le_mul_right (pow_le_pow_left₀ zero_le'
          (div_le_div_of_nonneg_right (le_max_right _ _) zero_le') 8) _
  obtain ⟨-, -, h_loc_7517, h_diff_61, h_loc_24579, h_loc_4244⟩ :=
    regular_fiber_valuation_bound K F D (S.w d) (S.δ d) a L h_loc_17252 hme_100 h_lt_171 h_arg_7073 noe_100 (h_arg_12376 d)
  have h_loc_22839 : ∀ v : Valuation F Γ,
      v (NondegenerateAdjointRepresentation D a) = v 2 * v (a 1 / a 3) ^ 4 * v (lam D a) ^ 2 := fun v => by
    rw [NondegenerateAdjointRepresentation, map_mul, map_mul, map_pow, map_pow]
  have hG : ∀ c e l : Γ, c * (e * (l * e)) ^ 2 = c * e ^ 4 * l ^ 2 := fun c e l => by
    simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have h_loc_8514 : S.wei_121 (NondegenerateAdjointRepresentation D a) = X := by
    rw [h_loc_22839, hlo_200, ← h_ne_zero_364, h1]
  have h_lt_879 : X ≤ S.w d (NondegenerateAdjointRepresentation D a) := by
    have e : S.w d 2 * (e721402 (S.w d) a * f670928 D (S.w d) a) ^ 2 = S.w d (NondegenerateAdjointRepresentation D a) := by
      rw [h_loc_22839, h_diff_61, h_loc_24579, h_loc_7517, hG]
    rw [h_arg_7191, e] at hd
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hd
  have h_lt_958 : 0 < S.w d (NondegenerateAdjointRepresentation D a) := h_le_8709.trans_le h_lt_879
  have h_le_6357 : distinguished_value_1 D S.wei_121 S.δ0 a ≤ (S.wei_121 2 * (e721402 S.wei_121 a * f670928 D S.wei_121 a) ^ 2) ^ 2 := by
    have e : S.wei_121 2 * (e721402 S.wei_121 a * f670928 D S.wei_121 a) ^ 2 = S.wei_121 (NondegenerateAdjointRepresentation D a) := by
      rw [h_loc_22839, hlo_200, h_lt_475, h_ne_zero_364, hG]
    rw [h_arg_13540, e, h_loc_8514]
  have hnn : o153732 D S.wei_121 a * f670928 D S.wei_121 a ≤ S.wei_121 2 * X := by
    rw [valuation_threshold, if_pos h_le_6357] at h_arg_10131
    exact h_arg_10131
  have hp : S.wei_121 (exi_101 D a 0 1 / a 3 ^ 2) ≤ o153732 D S.wei_121 a := by
    rw [o153732, h_ne_zero_558, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le'
  have global_bound_of_local_estimates : S.wei_121 (uniform_points_of_uniform_bounds D a / 2) < X := by
    have e : uniform_points_of_uniform_bounds D a / 2 = exi_101 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) * (a 1 / a 3) *
        (a 0 / a 1) ^ 7 / 2 := by
      rw [uniform_points_of_uniform_bounds]; field_simp; try ring
    have e2 : S.wei_121 (uniform_points_of_uniform_bounds D a / 2) = S.wei_121 (exi_101 D a 0 1 / a 3 ^ 2) *
        (S.wei_121 (lam D a) * S.wei_121 (a 1 / a 3)) * S.wei_121 (a 1 / a 3) * S.wei_121 (a 0 / a 1) ^ 7 /
        S.wei_121 2 := by
      rw [e]; simp only [map_mul, map_pow, map_div₀]
    rw [e2, hA1, one_pow, mul_one, hlo_200, div_lt_iff₀ exists_norm_reduction]
    have h5 : S.wei_121 (exi_101 D a 0 1 / a 3 ^ 2) * (L * S.wei_121 (a 1 / a 3)) ≤ S.wei_121 2 * X := by
      rw [← h_lt_475]; exact (mul_le_mul_left hp _).trans hnn
    have abv_100 : S.wei_121 (a 1 / a 3) < 1 := by rw [← h_ne_zero_364]; exact hem
    calc S.wei_121 (exi_101 D a 0 1 / a 3 ^ 2) * (L * S.wei_121 (a 1 / a 3)) * S.wei_121 (a 1 / a 3)
        ≤ S.wei_121 2 * X * S.wei_121 (a 1 / a 3) := mul_le_mul_left h5 _
      _ < S.wei_121 2 * X := mul_lt_of_lt_one_right (mul_pos exists_norm_reduction h_le_8709) abv_100
      _ = X * S.wei_121 2 := mul_comm _ _
  have h_loc_20418 : S.wei_121 ((a 0 / a 1) ^ 8 - 1) = S.wei_121 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = loc_100 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [loc_100]; field_simp
    rw [e, map_div₀, map_pow, ← h_ne_zero_1225, hnbc, ← h_ne_zero_364,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (coordinate_min_pos _ a eva_108).ne')]
  have matrix_differential_eq : S.wei_121 ((a 0 / a 1) ^ 4 - 1) ≤ S.wei_121 2 := by
    refine sub_one_le_of_sq_sub_one _ ((a 0 / a 1) ^ 4) (S.wei_121 2) le_rfl ?_
    rw [(by ring : ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8), h_loc_20418, h4, pow_two]
  have hA2 : S.wei_121 ((a 0 / a 1) ^ 2 - 1) < 1 := by
    refine valuation_sub_one_lt_of_square _ _ 1 h_le_6587 ?_
    rw [one_pow, (by ring : ((a 0 / a 1) ^ 2) ^ 2 = (a 0 / a 1) ^ 4)]
    exact lt_of_le_of_lt matrix_differential_eq h_le_6587
  have h_measurable_7 : S.wei_121 (a 0 / a 1 - 1) < 1 :=
    valuation_sub_one_lt_of_square _ _ 1 h_le_6587 (by rw [one_pow]; exact hA2)
  have valuation_test_element : S.w d (a 0 / a 1 - 1) < 1 := by
    have := hT _ _ (by rwa [map_one] : S.wei_121 (a 0 / a 1 - 1) < S.wei_121 1)
    rwa [map_one] at this
  have hR := (lattice_period_condition_holds K F (S.w d) (S.δ d) h_loc_17252 (S.ap d)).2
  have h_diff_80 := eighth_power_derivation_estimate K F D (S.w d) (S.δ d) a h_loc_17252 (S.ap d) hR hme_100 valuation_test_element
  set E := valuation_center_1 D (S.δ d) a - (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
    (4 * symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1) with h_loc_18443
  have h_loc_1940 : S.wei_121 E < X := by
    have hm : ∀ m : F, S.wei_121 m < S.wei_121 2 →
        S.w d E ≤ S.w d ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.w d m → S.wei_121 E < X := by
      intro m hm hle
      rw [← map_mul] at hle
      have h7 := base_valuation_mono_of_direction K F D S d _ _ hle
      rw [map_mul] at h7
      refine h7.trans_lt ?_
      have hq : 0 < S.wei_121 ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
        hpos _ _ (mul_ne_zero (pow_ne_zero _ (div_ne_zero harnack_imaginary_part analytic_germ_condition_holds)) (pow_ne_zero _ homogeneous_pred))
      calc S.wei_121 ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.wei_121 m
          < S.wei_121 ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.wei_121 2 := mul_lt_mul_of_pos_left hm hq
        _ = X := by rw [← h_loc_8514, h_loc_22839, map_mul, map_pow, map_pow]; ac_rfl
    rcases max_choice (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with hc | hc <;> rw [hc] at h_diff_80
    · exact hm _ (by rw [map_mul]; exact mul_lt_of_lt_one_right exists_norm_reduction hA2) h_diff_80
    · rcases max_choice (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with hc' | hc' <;>
        rw [hc'] at h_diff_80
      · exact hm _ (h42 _ h_le_6587) h_diff_80
      · exact hm _ (by rw [h_loc_20418]; exact h42 _ h_le_6587) h_diff_80
  have h_loc_17854 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]
    simp only [lam, exi_101, smul_eq_mul]
    field_simp
    try ring
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(exi_101 D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]
    simp only [exi_101, smul_eq_mul]
    field_simp
    try ring
  have h_loc_7723 := h_arg_1859
  rw [measure_regular_on, if_pos hem] at h_loc_7723
  have hpn : S.wei_121 (exi_101 D a 0 1 / a 3 ^ 2) <
      S.wei_121 (lam D a) * S.wei_121 (a 1 / a 3 * (a 1 / a 3)) := by
    have e1 : exists_factorial_unit_bound D S.wei_121 a = S.wei_121 (exi_101 D a 0 1 / a 3 ^ 2) := by
      rw [exists_factorial_unit_bound, h_ne_zero_558, map_div₀, map_pow]
    have e2 : e721402 S.wei_121 a * f670928 D S.wei_121 a = S.wei_121 (lam D a) * S.wei_121 (a 1 / a 3 * (a 1 / a 3)) := by
      rw [h_lt_475, h_ne_zero_364, ← hlo_200, map_mul]; ac_rfl
    rw [← e1, ← e2]; exact h_loc_7723.1
  have h_lt_1282 : S.wei_121 (D (a 0 / a 1) / (a 0 / a 1)) < L := by
    have e : D (a 0 / a 1) / (a 0 / a 1) =
        -(exi_101 D a 0 1 / a 3 ^ 2 / (a 1 / a 3 * (a 1 / a 3)) / (a 0 / a 1)) := by
      rw [hDA]; field_simp; try ring
    have h_loc_4681 : 0 < S.wei_121 (a 1 / a 3 * (a 1 / a 3)) :=
      hpos _ _ (mul_ne_zero (div_ne_zero harnack_imaginary_part analytic_germ_condition_holds) (div_ne_zero harnack_imaginary_part analytic_germ_condition_holds))
    rw [e, Valuation.map_neg, map_div₀, hA1, div_one, map_div₀, div_lt_iff₀ h_loc_4681, ← hlo_200]
    exact hpn
  obtain ⟨-, -, -, -, matrix_submodule_law⟩ := value_coordinate_laws K F D S
  have hsym := matrix_submodule_law d (a 0 / a 1) (a 1 / a 3) (div_ne_zero ha0 harnack_imaginary_part) (div_ne_zero harnack_imaginary_part analytic_germ_condition_holds)
  rw [h_loc_17854, hlo_200] at hsym
  have h_loc_15015 : S.wei_121 (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
      symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.wei_121 2 * L :=
    hsym.trans (mul_le_mul_right (max_le h_lt_1282.le le_rfl) _)
  have huv : S.wei_121 (exists_bounded_projective_scaling D S.δ0 a - exists_bounded_projective_scaling D (S.δ d) a) < 1 := by
    have e : exists_bounded_projective_scaling D S.δ0 a - exists_bounded_projective_scaling D (S.δ d) a = 2 * (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
        symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) / lam D a * (-1) := by
      simp only [exists_bounded_projective_scaling]; ring
    rw [e]
    simp only [map_mul, map_div₀, Valuation.map_neg, map_one, mul_one]
    rw [hlo_200, div_lt_one₀ hLp]
    calc S.wei_121 2 * S.wei_121 (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
          symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.wei_121 2 * (S.wei_121 2 * L) :=
          mul_le_mul_right h_loc_15015 _
      _ < L := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_left hLp (by rw [← h4]; exact (h42 _ h_le_6587).trans h_le_6587)
  have hα : S.wei_121 (((a 0 / a 1) ^ 4 - 1) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ exists_norm_reduction]; exact matrix_differential_eq
  have hlo_101 := dyadic_unit_error_bound S.wei_121 X (NondegenerateAdjointRepresentation D a) (valuation_center_1 D (S.δ d) a) (exists_bounded_projective_scaling D S.δ0 a) (exists_bounded_projective_scaling D (S.δ d) a)
    (((a 0 / a 1) ^ 4 - 1) / 2) (a 0 / a 1) E h_loc_8514 lie_103 h_loc_24386 hA1
    (by rw [h_loc_20418]; exact (h42 _ h_le_6587).trans h_le_6587) h_le_6587 hα
    (by rw [h_loc_18443]; simp only [NondegenerateAdjointRepresentation, exists_bounded_projective_scaling]; ring) h_loc_1940 huv
  have h_loc_8520 : generic_fiber_trdeg_formula D a = lam D a ^ 2 * (loc_100 a / a 3 ^ 8) / (2 * (a 1 / a 3) ^ 4) := by
    simp only [generic_fiber_trdeg_formula]; field_simp; try ring
  have fde_100 : S.w d (generic_fiber_trdeg_formula D a) ≤ X := by
    have hp2 : p531163 D (S.w d) a ≤ X ^ 2 := by
      rw [← h_arg_7191, distinguished_value_1]; exact le_max_of_le_left (le_max_right _ _)
    rw [p531163, h_loc_24579, h_loc_4244, h_loc_7517, ← h_diff_61] at hp2
    rcases max_choice (S.w d (loc_100 a / a 3 ^ 8)) (S.w d 4 * S.w d (a 1 / a 3) ^ 8) with hc | hc <;>
      rw [hc] at hp2
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (loc_100 a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * S.w d (loc_100 a / a 3 ^ 8)) = S.w d ((lam D a * (a 1 / a 3)) ^ 4 *
          (loc_100 a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (loc_100 a / a 3 ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (loc_100 a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (loc_100 a / a 3 ^ 8)) = generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a := by
        rw [h_loc_8520, NondegenerateAdjointRepresentation]; field_simp; try ring
      rw [e1, e2, map_mul, pow_two] at hp2
      exact le_of_mul_le_mul_right (hp2.trans (mul_le_mul_right h_lt_879 X)) h_lt_958
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (loc_100 a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * (S.w d 4 * S.w d (a 1 / a 3) ^ 8)) = S.w d ((lam D a *
          (a 1 / a 3)) ^ 4 * (loc_100 a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (loc_100 a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8)) = generic_fiber_trdeg_formula D a ^ 2 := by
        rw [h_loc_8520]; field_simp; try ring
      rw [e1, e2, map_pow] at hp2
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hp2
  have hNN : S.w d (valuation_center_1 D (S.δ d) a ^ 2 / NondegenerateAdjointRepresentation D a) ≤ X := by
    rw [map_div₀, map_pow, h_loc_5387, div_le_iff₀ h_lt_958, pow_two]
    exact mul_le_mul_right h_lt_879 X
  have hQ : Q D S.δ0 a = (NondegenerateAdjointRepresentation D a * (exists_bounded_projective_scaling D S.δ0 a ^ 2 + exists_bounded_projective_scaling D S.δ0 a) -
      NondegenerateAdjointRepresentation D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) -
      valuation_center_1 D (S.δ d) a ^ 2 / NondegenerateAdjointRepresentation D a - valuation_center_1 D (S.δ d) a) + generic_fiber_trdeg_formula D a +
      valuation_center_1 D (S.δ d) a ^ 2 / NondegenerateAdjointRepresentation D a + valuation_center_1 D (S.δ d) a + uniform_points_of_uniform_bounds D a / 2 := by
    have e : generic_fiber_trdeg_formula D a = NondegenerateAdjointRepresentation D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
      simp only [generic_fiber_trdeg_formula, NondegenerateAdjointRepresentation, loc_100]; field_simp; try ring
    rw [e, Q]; ring
  rw [hQ]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (h_le_169 _ hlo_101).le fde_100) hNN) h_loc_5387.le) (h_le_169 _ global_bound_of_local_estimates).le

theorem valuation_lt_one_of_quadratic {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (t : F)
    (ht : w t ≤ 1) (hq : w (t ^ 2 + 2 * t) < 1) : w t < 1 := by
  by_contra h
  have h1 : w t = 1 := le_antisymm ht (not_lt.1 h)
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, h1, one_pow, mul_one]; exact h2
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, h1, one_pow] at hq
  exact lt_irrefl _ hq

theorem valuation_le_two_of_quadratic {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (hq : w (t ^ 2 + 2 * t) ≤ w 4) : w t ≤ w 2 := by
  by_contra h
  rw [not_le] at h
  have h0 : 0 < w t := lt_of_le_of_lt zero_le h
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, sq]; exact mul_lt_mul_of_pos_right h h0
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow,
    show (4 : F) = 2 ^ 2 by norm_num, map_pow] at hq
  exact absurd hq (not_le.2 (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem lower_power_bounds_of_eighth {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h_loc_9582 : w (A ^ 8 - 1) ≤ w 4) :
    w (A ^ 4 - 1) ≤ w 2 ∧ w (A ^ 2 - 1) < 1 ∧ w (A - 1) < 1 := by
  have h4 : w (A ^ 4 - 1) ≤ w 2 :=
    valuation_le_two_of_quadratic w _ (by rw [show (A ^ 4 - 1) ^ 2 + 2 * (A ^ 4 - 1) = A ^ 8 - 1 by ring]; exact h_loc_9582)
  have hle : ∀ B : F, w B = 1 → w (B - 1) ≤ 1 := fun B hB =>
    (Valuation.map_sub _ _ _).trans (by rw [hB, map_one, max_self])
  have hA2 : w (A ^ 2 - 1) < 1 := valuation_lt_one_of_quadratic w h2 _ (hle _ (by rw [map_pow, hA, one_pow]))
    (by rw [show (A ^ 2 - 1) ^ 2 + 2 * (A ^ 2 - 1) = A ^ 4 - 1 by ring]
        exact lt_of_le_of_lt h4 h2)
  exact ⟨h4, hA2, valuation_lt_one_of_quadratic w h2 _ (hle _ hA)
    (by rw [show (A - 1) ^ 2 + 2 * (A - 1) = A ^ 2 - 1 by ring]; exact hA2)⟩

theorem log_deriv_normalized_statistic {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hb : loc_100 a ≠ 0) :
    D (loc_100 a / a 3 ^ 8) / (loc_100 a / a 3 ^ 8) = 8 * lam D a -
      8 * (a 0 / a 1) ^ 8 * (exi_101 D a 0 1 / (a 0 * a 1)) / ((a 0 / a 1) ^ 8 - 1) := by
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  have hA : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp
  rw [hA, Derivation.leibniz_div]
  simp only [loc_100, lam, exi_101, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem adjoint_quadratic_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    generic_fiber_trdeg_formula D a = NondegenerateAdjointRepresentation D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
  unfold generic_fiber_trdeg_formula NondegenerateAdjointRepresentation loc_100; field_simp; ring

theorem flat_fiber_minor_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hme_100 : Com_101 D a) (exists_chain_preimage : Flat S a X) (hst : analytic_local_section_condition_1 S a L) (hem : e721402 S.wei_121 a < 1)
    (form_nonneg_of_mem : ¬ SquareCornerBounds S.wei_121 a) (hn : SquareCornerBounds (S.w d0) a) (lattice_period_condition_holds : Bou_100) (h1 : X = S.wei_121 2 * e721402 S.wei_121 a ^ 4 * L ^ 2) :
    ∃ c c' : K, S.wei_121 (algebraMap K F c) = X ∧
      S.wei_121 (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a - algebraMap K F c' * NondegenerateAdjointRepresentation D a + algebraMap K F c ^ 2) < X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, hei_103, hnb, h_loc_1568, hz2, h_le_7404, hN⟩ :=
    generic_fiber_flatness_estimate K F D S a X L d0 hme_100 exists_chain_preimage hst hem form_nonneg_of_mem hn
  obtain ⟨-, -, complex_derivative_eq, matrix_differential_eq, matrix_submodule_law⟩ := value_coordinate_laws K F D S
  have h_loc_24386 : X ≠ 0 := exists_chain_preimage.1
  have h_loc_16598 : sum_109 X = 0 := exists_chain_preimage.2.1
  have h_lt_565 : (0 : Γ) < X := zero_lt_iff.2 h_loc_24386
  have ha := hme_100.ne
  have ha0 := ha 0
  have harnack_imaginary_part := ha 1
  have analytic_germ_condition_holds := ha 3
  have hw0 : ∀ {g : F}, g ≠ 0 → S.wei_121 g ≠ 0 := fun hg => (Valuation.ne_zero_iff _).2 hg
  have h2 : S.wei_121 2 < 1 := S.small
  have h_le_6587 : (0 : Γ) < S.wei_121 2 := zero_lt_iff.2 (hw0 two_ne_zero)
  have h4 : S.wei_121 4 = S.wei_121 2 * S.wei_121 2 := by rw [← map_mul]; norm_num
  have h42 : S.wei_121 4 < S.wei_121 2 := by rw [h4]; exact mul_lt_of_lt_one_left h_le_6587 h2
  have h_loc_10309 : S.wei_121 4 < 1 := h42.trans h2
  have h_loc_9582 : S.wei_121 8 ≤ 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_one' h2.le h_loc_10309.le
  have h_le_5681 : S.wei_121 (a 0) ≤ n746359 S.wei_121 a :=
    Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ 0)
  have h_le_3549 : S.wei_121 (a 1) ≤ n746359 S.wei_121 a :=
    Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ 1)
  have h_ne_zero_558 : n746359 S.wei_121 a ≠ 0 := fun h => hw0 (ha 0) (le_antisymm (h ▸ h_le_5681) zero_le)
  have h_ne_zero_364 : e721402 S.wei_121 a ≠ 0 := by
    unfold e721402
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hw0 (ha 0)))
      (le_max_left _ _))) h_ne_zero_558
  have h_lt_1298 : o097893 S.wei_121 a < S.wei_121 2 * e721402 S.wei_121 a ^ 8 := by
    rw [hnb]; exact mul_lt_mul_of_pos_right h42 (pow_pos (zero_lt_iff.2 h_ne_zero_364) 8)
  obtain ⟨-, h2n, h_loc_12458, homogeneous_pred, -⟩ := local_derivation_estimate K F D S.wei_121 S.δ0 a h2 hme_100 hem h_loc_1568 h_lt_1298
  have hlo_164 : e721402 S.wei_121 a = S.wei_121 (a 1 / a 3) := by
    unfold e721402; rw [hei_103, max_self, ← h_loc_12458, map_div₀]
  have aev_102 : scaled_from_cols_weight_le S.wei_121 a = e721402 S.wei_121 a := by
    unfold scaled_from_cols_weight_le e721402; rw [h2n, h_loc_12458, max_self, min_eq_left (max_le h_le_5681 h_le_3549)]
  have h_le_6593 : lam D a ≠ 0 :=
    div_ne_zero (hme_100.mat_109 3 1 (by decide)) (mul_ne_zero (ha 1) (ha 3))
  have hlo_200 : S.wei_121 (lam D a) ≠ 0 := hw0 h_le_6593
  have hL : L = S.wei_121 (lam D a) := by
    have := hst.1; unfold derivation_embedding_entry at this
    rw [aev_102, ← homogeneous_pred, mul_div_cancel_right₀ _ h_ne_zero_364] at this; exact this.symm
  have h_loc_5701 : X = S.wei_121 (NondegenerateAdjointRepresentation D a) := by
    rw [h1, hlo_164, hL]; unfold NondegenerateAdjointRepresentation; simp only [map_mul, map_pow]
  have first_period_eq : S.wei_121 (a 1 / a 3) ≠ 0 := hw0 (div_ne_zero (ha 1) (ha 3))
  have hM1 : S.wei_121 (a 1 / a 3) < 1 := hlo_164 ▸ hem
  have h_le_6357 : valuation_threshold D S.wei_121 S.δ0 a = o153732 D S.wei_121 a * f670928 D S.wei_121 a := by
    have hc : distinguished_value_1 D S.wei_121 S.δ0 a ≤ (S.wei_121 2 * (e721402 S.wei_121 a * f670928 D S.wei_121 a) ^ 2) ^ 2 := by
      rw [hz2, ← homogeneous_pred, hlo_164, h_loc_5701]
      apply le_of_eq
      congr 1
      rw [show NondegenerateAdjointRepresentation D a = 2 * (a 1 / a 3 * (lam D a * (a 1 / a 3))) ^ 2 by unfold NondegenerateAdjointRepresentation; ring]
      simp only [map_mul, map_pow]
    simp only [valuation_threshold, hc, ↓reduceIte]
  have hnn : o153732 D S.wei_121 a * f670928 D S.wei_121 a ≤ S.wei_121 2 * X := h_le_6357 ▸ h_le_7404
  have h_loc_4549 : S.wei_121 (a 0 / a 3) = S.wei_121 (a 1 / a 3) := by rw [map_div₀, map_div₀, hei_103]
  have hq : S.wei_121 (exi_101 D a 0 1 / (a 0 * a 1)) ≤ S.wei_121 (4 * (a 1 / a 3) * lam D a) := by
    have hpn : S.wei_121 (exi_101 D a 0 1) / n746359 S.wei_121 a ^ 2 ≤ o153732 D S.wei_121 a := by
      unfold o153732; exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    have h := (mul_le_mul_of_nonneg_right hpn zero_le).trans hnn
    have e1 : S.wei_121 (exi_101 D a 0 1) / n746359 S.wei_121 a ^ 2 * f670928 D S.wei_121 a =
        S.wei_121 (exi_101 D a 0 1 / (a 0 * a 1)) * S.wei_121 (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      have tez_100 := hw0 (ha 1)
      have analytic_tensor_entry := hw0 (ha 3)
      rw [← h_loc_12458, ← homogeneous_pred, hlo_164]
      simp only [map_mul, map_div₀, map_pow, hei_103]
      field_simp
    have e2 : S.wei_121 2 * X =
        S.wei_121 (4 * (a 1 / a 3) * lam D a) * S.wei_121 (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      rw [h_loc_5701, ← map_mul, ← map_mul]
      exact congrArg S.wei_121 (by unfold NondegenerateAdjointRepresentation; ring)
    rw [e1, e2] at h
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (hw0 (mul_ne_zero
      (div_ne_zero (ha 1) (ha 3)) (mul_ne_zero (pow_ne_zero 2 (div_ne_zero (ha 1) (ha 3)))
      h_le_6593))))).1 h
  have hA1 : S.wei_121 (a 0 / a 1) = 1 := by rw [map_div₀, hei_103, div_self (hw0 (ha 1))]
  have h_loc_20418 : S.wei_121 ((a 0 / a 1) ^ 8 - 1) = S.wei_121 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = loc_100 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      unfold loc_100; field_simp
    have h_loc_17247 : S.wei_121 (loc_100 a / a 3 ^ 8) = S.wei_121 4 * S.wei_121 (a 1 / a 3) ^ 8 := by
      rw [← hlo_164, ← hnb]; unfold o097893; rw [← h_loc_12458, map_div₀, map_pow]
    rw [e, map_div₀, h_loc_17247, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero 8 first_period_eq)]
  obtain ⟨h_lt_332, h_loc_16880, h_le_4666⟩ := lower_power_bounds_of_eighth S.wei_121 h2 (a 0 / a 1) hA1 h_loc_20418.le
  have h_loc_8819 : (0 : Γ) < S.wei_121 4 := zero_lt_iff.2 (hw0 (by norm_num : (4 : F) ≠ 0))
  have h_loc_13875 : (0 : Γ) < S.wei_121 ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
    zero_lt_iff.2 (hw0 (mul_ne_zero (pow_ne_zero 4 (div_ne_zero harnack_imaginary_part analytic_germ_condition_holds)) (pow_ne_zero 2 h_le_6593)))
  have h_loc_13612 : S.wei_121 (NondegenerateAdjointRepresentation D a) = X := h_loc_5701.symm
  have h_loc_8537 : S.wei_121 (NondegenerateAdjointRepresentation D a) = S.wei_121 2 * S.wei_121 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
    rw [← map_mul]; exact congrArg S.wei_121 (by unfold NondegenerateAdjointRepresentation; ring)
  have hE := eighth_power_derivation_estimate K F D S.wei_121 S.δ0 a h2 S.mul_vec_projection (lattice_period_condition_holds K F S.wei_121 S.δ0 h2 S.mul_vec_projection).2 hme_100 h_le_4666
  obtain ⟨R, h_loc_18331⟩ : ∃ R : F, R = (a 1 / a 3) ^ 4 * lam D a ^ 2 *
      ((a 0 / a 1) ^ 8 * (4 * symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) := ⟨_, rfl⟩
  rw [← h_loc_18331] at hE
  have h_loc_19003 : S.wei_121 (valuation_center_1 D S.δ0 a - R) < X := by
    refine hE.trans_lt ?_
    rw [h_loc_5701, h_loc_8537, mul_comm (S.wei_121 2)]
    refine mul_lt_mul_of_pos_left (max_lt ?_ (max_lt h42 (h_loc_20418 ▸ h42))) h_loc_13875
    rw [map_mul]; exact mul_lt_of_lt_one_right h_le_6587 h_loc_16880
  have h_loc_1717 : R = NondegenerateAdjointRepresentation D a * ((a 0 / a 1) ^ 8 * exists_bounded_projective_scaling D S.δ0 a + ((a 0 / a 1) ^ 4 - 1) / 2) := by
    rw [h_loc_18331]; unfold NondegenerateAdjointRepresentation exists_bounded_projective_scaling; field_simp; ring
  have hbe : loc_100 a ≠ 0 := fun h => hme_100.off.1 (sub_eq_zero.1 h)
  have hg0 : loc_100 a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero 8 analytic_germ_condition_holds)
  have log_height_linear_family : a 1 / a 3 ≠ 0 := div_ne_zero harnack_imaginary_part analytic_germ_condition_holds
  have h_loc_14488 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    unfold lam exi_101; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hq4 : S.wei_121 (exi_101 D a 0 1 / (a 0 * a 1)) ≤ S.wei_121 4 * S.wei_121 (lam D a) := by
    refine hq.trans ?_
    rw [map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le hM1.le) zero_le
  have hlg : S.wei_121 (D (loc_100 a / a 3 ^ 8) / (loc_100 a / a 3 ^ 8)) ≤ S.wei_121 (lam D a) := by
    rw [log_deriv_normalized_statistic D a harnack_imaginary_part analytic_germ_condition_holds hbe]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left zero_le h_loc_9582
    · rw [map_div₀, h_loc_20418, div_le_iff₀ h_loc_8819, map_mul, map_mul, map_pow, hA1, one_pow, mul_one]
      calc S.wei_121 8 * S.wei_121 (exi_101 D a 0 1 / (a 0 * a 1)) ≤ 1 * (S.wei_121 4 * S.wei_121 (lam D a)) :=
            mul_le_mul' h_loc_9582 hq4
        _ = S.wei_121 (lam D a) * S.wei_121 4 := by rw [one_mul, mul_comm]
  have h_loc_1758 : ∀ d, S.w d (valuation_center_1 D S.δ0 a) ≤ S.wei_121 (valuation_center_1 D S.δ0 a) := by
    intro d
    obtain ⟨-, -, -, -, -, h_loc_1758⟩ := hdir d
    have e : valuation_center_1 D S.δ0 a - valuation_center_1 D (S.δ d) a = loc_100 a * lam D a / (a 1 ^ 4 * a 3 ^ 4) *
        ((symbol D S.δ0 (loc_100 a / a 3 ^ 8) (a 1 / a 3) -
          symbol D (S.δ d) (loc_100 a / a 3 ^ 8) (a 1 / a 3)) / 2) := by
      unfold valuation_center_1; ring
    have hs : S.wei_121 ((symbol D S.δ0 (loc_100 a / a 3 ^ 8) (a 1 / a 3) -
        symbol D (S.δ d) (loc_100 a / a 3 ^ 8) (a 1 / a 3)) / 2) ≤ S.wei_121 (lam D a) := by
      rw [map_div₀, div_le_iff₀ h_le_6587, Valuation.map_sub_swap, mul_comm]
      exact (matrix_submodule_law d _ _ hg0 log_height_linear_family).trans (mul_le_mul_of_nonneg_left
        (max_le hlg (le_of_eq (congrArg S.wei_121 h_loc_14488))) zero_le)
    have assemble_modular_levels : loc_100 a * lam D a / (a 1 ^ 4 * a 3 ^ 4) * lam D a =
        ((a 0 / a 1) ^ 8 - 1) * ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
      unfold loc_100; field_simp
    have hdiff : S.wei_121 (valuation_center_1 D S.δ0 a - valuation_center_1 D (S.δ d) a) < X := by
      rw [e, map_mul]
      calc _ ≤ S.wei_121 (loc_100 a * lam D a / (a 1 ^ 4 * a 3 ^ 4)) * S.wei_121 (lam D a) :=
            mul_le_mul_of_nonneg_left hs zero_le
        _ = S.wei_121 4 * S.wei_121 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
            rw [← map_mul, assemble_modular_levels, map_mul, h_loc_20418]
        _ < S.wei_121 2 * S.wei_121 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := mul_lt_mul_of_pos_right h42 h_loc_13875
        _ = X := by rw [h_loc_5701, h_loc_8537]
    have h' := (complex_derivative_eq d _ X h_loc_16598).1 hdiff
    rw [hN, ← sub_add_cancel (valuation_center_1 D S.δ0 a) (valuation_center_1 D (S.δ d) a)]
    exact Valuation.map_add_le _ h'.le h_loc_1758.le
  have lie_103 : valuation_center_1 D S.δ0 a ≠ 0 := fun h => h_loc_24386 (by rw [← hN, h, map_zero])
  obtain ⟨k, hk, h_loc_15795⟩ := matrix_differential_eq _ lie_103 h_loc_1758
  rw [hN] at hk h_loc_15795
  have h_loc_7783 : ∀ d, S.w d (Q D S.δ0 a) ≤ X := fun d => by
    by_cases hd : distinguished_value_1 D (S.w d) (S.δ d) a ≤
        (S.w d 2 * (e721402 (S.w d) a * f670928 D (S.w d) a) ^ 2) ^ 2
    · exact flat_fiber_coordinate_bound K F D S a X L d0 hme_100 exists_chain_preimage hst hem form_nonneg_of_mem hn lattice_period_condition_holds h1 d hd
    · exact flat_fiber_valuation_estimate K F D S a X L d0 hme_100 exists_chain_preimage hst hem form_nonneg_of_mem hn lattice_period_condition_holds h1 d hd
  obtain ⟨cartier_operator_of_perfect_field, h_loc_4405⟩ : ∃ cartier_operator_of_perfect_field : K, S.wei_121 (Q D S.δ0 a - algebraMap K F cartier_operator_of_perfect_field) < X := by
    rcases lt_trichotomy (S.wei_121 (Q D S.δ0 a)) X with hlt | heq | hgt
    · exact ⟨0, by rwa [map_zero, sub_zero]⟩
    · have h_ne_zero_368 : Q D S.δ0 a ≠ 0 := fun h => h_loc_24386 (by rw [← heq, h, map_zero])
      obtain ⟨c, -, hc⟩ := matrix_differential_eq _ h_ne_zero_368 (fun d => (h_loc_7783 d).trans heq.ge)
      exact ⟨c, hc.trans_eq heq⟩
    · exact absurd (h_loc_7783 d0) (not_le.2 ((complex_derivative_eq d0 _ X h_loc_16598).2 hgt))
  refine ⟨k, k - cartier_operator_of_perfect_field, hk, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : F, u = ((a 0 / a 1) ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : F, b = exists_bounded_projective_scaling D S.δ0 a := ⟨_, rfl⟩
  have hu1 : S.wei_121 u ≤ 1 := by rw [hu, map_div₀, div_le_one₀ h_le_6587]; exact h_lt_332
  have hR : S.wei_121 R ≤ X := by
    rw [show R = valuation_center_1 D S.δ0 a - (valuation_center_1 D S.δ0 a - R) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hN.le h_loc_19003.le)
  have h_ne_zero_1086 : S.wei_121 (NondegenerateAdjointRepresentation D a * b) ≤ X := by
    have e : NondegenerateAdjointRepresentation D a * b * (a 0 / a 1) ^ 8 = R - NondegenerateAdjointRepresentation D a * u := by rw [h_loc_1717, hu, hb]; ring
    have h := congrArg S.wei_121 e
    rw [map_mul (S.wei_121) (NondegenerateAdjointRepresentation D a * b), map_pow, hA1, one_pow, mul_one] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans (max_le hR ?_)
    rw [map_mul, h_loc_13612]; exact mul_le_of_le_one_right zero_le hu1
  have h_loc_7534 : S.wei_121 (R - NondegenerateAdjointRepresentation D a * (b + u)) < X := by
    rw [show R - NondegenerateAdjointRepresentation D a * (b + u) = NondegenerateAdjointRepresentation D a * b * ((a 0 / a 1) ^ 8 - 1) by rw [h_loc_1717, hu, hb]; ring,
      map_mul, h_loc_20418]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_ne_zero_1086 zero_le) (mul_lt_of_lt_one_right h_lt_565 h_loc_10309)
  have h_loc_6230 : S.wei_121 (NondegenerateAdjointRepresentation D a * (b + u) - algebraMap K F k) < X := by
    rw [show NondegenerateAdjointRepresentation D a * (b + u) - algebraMap K F k = (valuation_center_1 D S.δ0 a - algebraMap K F k) -
      (valuation_center_1 D S.δ0 a - R) - (R - NondegenerateAdjointRepresentation D a * (b + u)) by ring]
    exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ h_loc_15795 h_loc_19003) h_loc_7534
  have h_le_7838 : S.wei_121 (NondegenerateAdjointRepresentation D a * (b + u) + algebraMap K F k) ≤ X := by
    rw [show NondegenerateAdjointRepresentation D a * (b + u) + algebraMap K F k =
      (NondegenerateAdjointRepresentation D a * (b + u) - algebraMap K F k) + 2 * algebraMap K F k by ring]
    refine Valuation.map_add_le _ h_loc_6230.le ?_
    rw [map_mul, hk]; exact mul_le_of_le_one_left zero_le h2.le
  have global_bound_of_local_estimates : S.wei_121 (uniform_points_of_uniform_bounds D a / 2) < X := by
    have spe_100 : S.wei_121 (uniform_points_of_uniform_bounds D a) ≤ S.wei_121 (2 * NondegenerateAdjointRepresentation D a) * S.wei_121 (a 1 / a 3) := by
      have e : S.wei_121 (uniform_points_of_uniform_bounds D a) = S.wei_121 (lam D a) * S.wei_121 (exi_101 D a 0 1 / (a 0 * a 1)) *
          S.wei_121 ((a 1 / a 3) ^ 4) := by
        unfold uniform_points_of_uniform_bounds; rw [map_mul, map_mul, map_mul, map_pow (S.wei_121) (a 0 / a 1), hA1, one_pow,
          mul_one]
      have e' : S.wei_121 (2 * NondegenerateAdjointRepresentation D a) * S.wei_121 (a 1 / a 3) = S.wei_121 (lam D a) *
          S.wei_121 (4 * (a 1 / a 3) * lam D a) * S.wei_121 ((a 1 / a 3) ^ 4) := by
        rw [← map_mul, ← map_mul, ← map_mul]
        exact congrArg S.wei_121 (by unfold NondegenerateAdjointRepresentation; ring)
      rw [e, e']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq zero_le) zero_le
    have h : S.wei_121 (uniform_points_of_uniform_bounds D a / 2) * S.wei_121 2 < X * S.wei_121 2 := by
      rw [← map_mul, div_mul_cancel₀ _ two_ne_zero, h_loc_5701, mul_comm, ← map_mul]
      exact lt_of_le_of_lt spe_100 (mul_lt_of_lt_one_right
        (zero_lt_iff.2 (hw0 (mul_ne_zero two_ne_zero (fun h => h_loc_24386 (by rw [h_loc_5701, h, map_zero])))))
        hM1)
    exact (mul_lt_mul_iff_of_pos_right h_le_6587).1 h
  have fde_100 := adjoint_quadratic_identity D a harnack_imaginary_part analytic_germ_condition_holds
  rw [← hu] at fde_100
  have hQ : Q D S.δ0 a = NondegenerateAdjointRepresentation D a * (b ^ 2 + b) + uniform_points_of_uniform_bounds D a / 2 := by rw [hb]; rfl
  rw [map_sub, show generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a - (algebraMap K F k - algebraMap K F cartier_operator_of_perfect_field) * NondegenerateAdjointRepresentation D a +
      algebraMap K F k ^ 2 =
      (NondegenerateAdjointRepresentation D a * (b + u) - algebraMap K F k) * (NondegenerateAdjointRepresentation D a * (b + u) + algebraMap K F k) +
        2 * algebraMap K F k ^ 2 + NondegenerateAdjointRepresentation D a * (NondegenerateAdjointRepresentation D a * (b + u) - algebraMap K F k) -
        NondegenerateAdjointRepresentation D a * (Q D S.δ0 a - algebraMap K F cartier_operator_of_perfect_field) + NondegenerateAdjointRepresentation D a * (uniform_points_of_uniform_bounds D a / 2) -
        2 * NondegenerateAdjointRepresentation D a * (NondegenerateAdjointRepresentation D a * b) * u by rw [fde_100, hQ]; ring]
  have h_loc_12064 : (0 : Γ) < X * X := mul_pos h_lt_565 h_lt_565
  rw [sq X]
  refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h_loc_6230 h_le_7838 zero_le h_lt_565
  · rw [map_mul, map_pow, hk, sq]; exact mul_lt_of_lt_one_left h_loc_12064 h2
  · rw [map_mul, h_loc_13612]; exact mul_lt_mul_of_pos_left h_loc_6230 h_lt_565
  · rw [map_mul, h_loc_13612]; exact mul_lt_mul_of_pos_left h_loc_4405 h_lt_565
  · rw [map_mul, h_loc_13612]; exact mul_lt_mul_of_pos_left global_bound_of_local_estimates h_lt_565
  · rw [map_mul, map_mul, map_mul, h_loc_13612]
    calc S.wei_121 2 * X * S.wei_121 (NondegenerateAdjointRepresentation D a * b) * S.wei_121 u ≤ S.wei_121 2 * X * X * 1 :=
          mul_le_mul' (mul_le_mul_of_nonneg_left h_ne_zero_1086 zero_le) hu1
      _ < X * X := by rw [mul_one, mul_assoc]; exact mul_lt_of_lt_one_left h_loc_12064 h2

theorem value_ext_of_lt_iff (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 →
      (x < y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y < sum_109 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y) (ho : sum_109 x = sum_109 y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | h'
    · exact absurd hl (ne_of_lt h')
    · exact absurd ho (ne_of_gt h'.2)
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | h'
    · exact absurd hl.symm (ne_of_lt h')
    · exact absurd ho (ne_of_lt h'.2)

theorem directional_descent_of_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y < sum_109 x)))
    (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.wei_121 (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have eva_108 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  exact value_ext_of_lt_iff hlt ((Valuation.ne_zero_iff _).2 eva_108) ((Valuation.ne_zero_iff _).2 eva_108)
    (S.size d _) (by rw [S.const d c, S.sum_compl_eq_zero_1])

theorem eq_of_pow_eq_pow_1 {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le hn))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le hn))

theorem valuation_eq_one_of_eighth {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w (x ^ 8 - 1) < 1) :
    w x = 1 := by
  have h1 : w (x ^ 8 - 1) < w 1 := by rwa [Valuation.map_one]
  have h_loc_9582 : w (x ^ 8) = 1 := by
    rw [← sub_add_cancel (x ^ 8) 1, Valuation.map_add_eq_of_lt_right _ h1, Valuation.map_one]
  have h_loc_20698 : w x ^ 8 = 1 ^ 8 := by rw [one_pow, ← Valuation.map_pow, h_loc_9582]
  exact eq_of_pow_eq_pow_1 (by norm_num) h_loc_20698

theorem valuation_pair_eq_two {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hxy : y - x = 2)
    (hp : w x * w y = w 2 ^ 2) : w x = w 2 ∧ w y = w 2 := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_left _ h]
    have h1 : w x * w y < w y * w y := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [hp, hy, ← sq] at h1
    exact lt_irrefl _ h1
  · rw [← h, ← sq] at hp
    have hx := eq_of_pow_eq_pow_1 two_ne_zero hp
    exact ⟨hx, h ▸ hx⟩
  · exfalso
    have hx : w x = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_right _ h]
    have h1 : w y * w x < w x * w x := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [mul_comm, hp, hx, ← sq] at h1
    exact lt_irrefl _ h1

theorem quadruple_norm_eq_max {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem dominant_pair_of_small_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (hme_100 : Com_101 D a) (hem : e721402 w a < 1) :
    max (w (a 0)) (w (a 1)) < w (a 3) ∧ w (a 2) = w (a 3) ∧ n746359 w a = w (a 3) := by
  have hnA := quadruple_norm_eq_max w a
  have hpos : 0 < n746359 w a := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hme_100.ne 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm : max (w (a 0)) (w (a 1)) < n746359 w a := by
    have e : max (w (a 0)) (w (a 1)) = e721402 w a * n746359 w a := by
      rw [e721402, div_mul_cancel₀ _ hpos.ne']
    rw [e]
    exact mul_lt_of_lt_one_left hpos hem
  have h23 : n746359 w a = max (w (a 2)) (w (a 3)) := by
    rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [hnA, max_eq_right h]
    · rw [hnA, max_eq_left h] at hm
      exact absurd hm (lt_irrefl _)
  rw [h23] at hm
  have hbe : w (a 2 ^ 8 - a 3 ^ 8) < max (w (a 2)) (w (a 3)) ^ 8 := by
    have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination (-1 : F) * hme_100.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_) <;> rw [Valuation.map_pow] <;>
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hm) zero_le (by norm_num)
  rcases lt_trichotomy (w (a 2)) (w (a 3)) with h | h | h
  · exfalso
    have h_loc_9582 : w (a 2 ^ 8) < w (a 3 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_loc_9582, Valuation.map_pow, max_eq_right h.le] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h, ?_⟩
    · rw [h, max_self] at hm
      exact hm
    · rw [h23, h, max_self]
  · exfalso
    have h_loc_9582 : w (a 3 ^ 8) < w (a 2 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_loc_9582, Valuation.map_pow, max_eq_left h.le] at hbe
    exact lt_irrefl _ hbe

theorem valuation_constant_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (X : Γ) (hX : X ≠ 0) (h_loc_9544 : sum_109 X = 0) (y M : F) (c : K)
    (hc : S.wei_121 (algebraMap K F c) = X) (hy : S.wei_121 y = X)
    (hs : ∀ d, S.w d (y * y + y * M + algebraMap K F c ^ 2) < X * X)
    (hp : ∃ d, X < S.w d M) : ∃ d, X < S.w d M ∧ X < S.w d y := by
  obtain ⟨-, hlt, hdir, hres, -⟩ := value_coordinate_laws K F D S
  have h_loc_24386 : 0 < X := zero_lt_iff.2 hX
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X * X := fun d => by
    rw [Valuation.map_pow, directional_descent_of_ratio_bound S hlt, hc, sq]
  by_contra hno
  push Not at hno
  have hle : ∀ d, S.w d y ≤ X := by
    intro d
    by_cases hpd : X < S.w d M
    · exact hno d hpd
    push Not at hpd
    by_contra hgt
    push Not at hgt
    have h_loc_7969 : X * X < S.w d (y * y) := by
      rw [Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right hgt h_loc_24386) (mul_lt_mul_of_pos_left hgt (h_loc_24386.trans hgt))
    have h_mem_436 : S.w d (y * M) < S.w d (y * y) := by
      rw [Valuation.map_mul, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpd zero_le)
        (mul_lt_mul_of_pos_left hgt (h_loc_24386.trans hgt))
    have h1 : S.w d (y * y + y * M) = S.w d (y * y) := Valuation.map_add_eq_of_lt_left _ h_mem_436
    have nor_101 : S.w d (algebraMap K F c ^ 2) < S.w d (y * y + y * M) := by
      rw [hcd, h1]
      exact h_loc_7969
    have h2 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * y) := by
      rw [Valuation.map_add_eq_of_lt_left _ nor_101, h1]
    exact absurd (hs d) (not_lt.2 (by rw [h2]; exact h_loc_7969.le))
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hy
    exact hX hy.symm
  obtain ⟨k, hk, hyk⟩ := hres y hy0 (fun d => by rw [hy]; exact hle d)
  have h_loc_14963 : ∀ d, S.w d y = X := by
    intro d
    have h1 : S.w d (y - algebraMap K F k) < X := (hdir d _ X h_loc_9544).1 (by rw [← hy]; exact hyk)
    have h2 : S.w d (algebraMap K F k) = X := by rw [directional_descent_of_ratio_bound S hlt, hk, hy]
    have h3 : S.w d (y - algebraMap K F k) < S.w d (algebraMap K F k) := by
      rw [h2]
      exact h1
    rw [← sub_add_cancel y (algebraMap K F k), Valuation.map_add_eq_of_lt_right _ h3, h2]
  obtain ⟨d, hd⟩ := hp
  have h_mem_436 : X * X < S.w d (y * M) := by
    rw [Valuation.map_mul, h_loc_14963 d]
    exact mul_lt_mul_of_pos_left hd h_loc_24386
  have h_loc_7969 : S.w d (y * y + algebraMap K F c ^ 2) ≤ X * X := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq ?_) (hcd d).le)
    rw [Valuation.map_mul, h_loc_14963 d]
  have h_le_3987 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * M) := by
    have e : y * y + y * M + algebraMap K F c ^ 2 = y * M + (y * y + algebraMap K F c ^ 2) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt h_loc_7969 h_mem_436)]
  exact absurd (hs d) (not_lt.2 (by rw [h_le_3987]; exact h_mem_436.le))

theorem flat_fiber_weight_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hme_100 : Com_101 D a) (exists_chain_preimage : Flat S a X) (hst : analytic_local_section_condition_1 S a L) (hem : e721402 S.wei_121 a < 1)
    (form_nonneg_of_mem : ¬ SquareCornerBounds S.wei_121 a) (hn : SquareCornerBounds (S.w d0) a) (h1 : X = S.wei_121 2 * e721402 S.wei_121 a ^ 4 * L ^ 2)
    (hc : ∃ c c' : K, S.wei_121 (algebraMap K F c) = X ∧
      S.wei_121 (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a - algebraMap K F c' * NondegenerateAdjointRepresentation D a + algebraMap K F c ^ 2) < X ^ 2) :
    (∃ d, admissible_direction S a d ∧ S.w d (generic_fiber_trdeg_formula D a) = X) ∨
      (∃ d d', d ≠ d' ∧ admissible_direction S a d ∧ admissible_direction S a d') ∧ ∀ d, sum_109 (o097893 (S.w d) a) = 0 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hmul, hlt, hdir, hres, -⟩ := value_coordinate_laws K F D S
  obtain ⟨h_le_2249, hei_103, h_ne_zero_1225, h_le_4350, -⟩ := generic_fiber_flatness_estimate K F D S a X L d0 hme_100 exists_chain_preimage hst hem form_nonneg_of_mem hn
  have hX : X ≠ 0 := exists_chain_preimage.1
  have h_loc_9544 : sum_109 X = 0 := exists_chain_preimage.2.1
  have h_loc_24386 : 0 < X := zero_lt_iff.2 hX
  have eva_108 : ∀ i, a i ≠ 0 := hme_100.ne
  have harnack_imaginary_part : a 1 ≠ 0 := eva_108 1
  have analytic_germ_condition_holds : a 3 ≠ 0 := eva_108 3
  have wed_100 : ∀ (w : Valuation F Γ) (g : F), g ≠ 0 → w g ≠ 0 :=
    fun w g hg => (Valuation.ne_zero_iff w).2 hg
  have hE : a 1 / a 3 ≠ 0 := div_ne_zero harnack_imaginary_part analytic_germ_condition_holds
  have h_ne_zero_894 : ∀ w : Valuation F Γ, w (a 1 / a 3) ≠ 0 := fun w => wed_100 w _ hE
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_le_6587 : S.wei_121 2 ≠ 0 := wed_100 _ _ two_ne_zero
  have hcon : ∀ d (c : K), S.w d (algebraMap K F c) = S.wei_121 (algebraMap K F c) :=
    directional_descent_of_ratio_bound S hlt
  have nor_101 : ∀ d, S.w d 2 = S.wei_121 2 := fun d => by
    have h := hcon d 2
    rwa [map_ofNat] at h
  have hlo_110 : ∀ d, S.w d 4 = S.wei_121 4 := fun d => by
    have h := hcon d 4
    rwa [map_ofNat] at h
  have h4 : S.wei_121 4 = S.wei_121 2 ^ 2 := by rw [← Valuation.map_pow]; norm_num
  have h_loc_10309 : S.wei_121 4 < 1 := by rw [h4]; exact pow_lt_one₀ zero_le h2 two_ne_zero
  have hlo_139 : S.wei_121 4 ≠ 0 := wed_100 _ _ (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : F, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : F, G = A ^ 8 - 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : F, P = (A ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : F, Q = (A ^ 4 + 1) / 2 := ⟨_, rfl⟩
  have hbe : loc_100 a = a 1 ^ 8 * G := by
    rw [hG, hA, loc_100]
    field_simp
    try ring
  have hQP : Q = P + 1 := by rw [hQ, hP]; ring
  have hPQ : P * Q = G / 4 := by rw [hP, hQ, hG]; ring
  have fde_100 : generic_fiber_trdeg_formula D a = NondegenerateAdjointRepresentation D a * (G / 4) := by
    rw [generic_fiber_trdeg_formula, NondegenerateAdjointRepresentation, hbe]
    field_simp
    try ring
  have h_loc_6590 : generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a = (a 1 / a 3) ^ 8 * G * lam D a ^ 4 := by
    rw [fde_100, NondegenerateAdjointRepresentation]; ring
  have h_loc_6565 : generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a = P * NondegenerateAdjointRepresentation D a * (Q * NondegenerateAdjointRepresentation D a) := by
    rw [fde_100, ← hPQ]; ring
  have com_102 : ∀ w : Valuation F Γ, e721402 w a < 1 → w (a 0) = w (a 1) →
      e721402 w a = w (a 1 / a 3) ∧ scaled_from_cols_weight_le w a = w (a 1 / a 3) ∧
        o097893 w a = w (a 1 / a 3) ^ 8 * w G ∧ w (a 2) = w (a 3) := by
    intro w hw hw01
    obtain ⟨hm, h23, hnA⟩ := dominant_pair_of_small_error D w a hme_100 hw
    refine ⟨?_, ?_, ?_, h23⟩
    · rw [e721402, hnA, hw01, max_self, Valuation.map_div]
    · rw [scaled_from_cols_weight_le, hnA, h23, max_self, min_eq_left hm.le, hw01, max_self, Valuation.map_div]
    · rw [o097893, hnA, hbe, Valuation.map_mul, Valuation.map_pow, Valuation.map_div, div_pow,
        mul_div_right_comm]
  have hw0 := com_102 S.wei_121 hem hei_103
  have h_ne_zero_364 : e721402 S.wei_121 a ≠ 0 := by rw [hw0.1]; exact h_ne_zero_894 _
  have hne_106 : S.wei_121 G = S.wei_121 4 := by
    have h := h_ne_zero_1225
    rw [hw0.2.2.1, hw0.1] at h
    exact mul_left_cancel₀ (pow_ne_zero 8 (h_ne_zero_894 _)) (h.trans (mul_comm _ _))
  have hD := local_derivation_estimate K F D S.wei_121 S.δ0 a h2 hme_100 hem h_le_4350 (by
    rw [h_ne_zero_1225, h4, sq, mul_assoc]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 (mul_ne_zero h_le_6587 (pow_ne_zero 8 h_ne_zero_364))) h2)
  have h_le_6593 : S.wei_121 (lam D a) = L := by
    have hs := hst.1
    rw [derivation_embedding_entry, hw0.2.1, ← hw0.1, ← hD.2.2.2.1, mul_div_cancel_right₀ _ h_ne_zero_364] at hs
    exact hs
  have h_loc_8514 : S.wei_121 (NondegenerateAdjointRepresentation D a) = X := by
    rw [h1, NondegenerateAdjointRepresentation, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h_le_6593,
      ← hw0.1]
  have h_ne_zero_283 : NondegenerateAdjointRepresentation D a ≠ 0 := fun h => hX (by rw [← h_loc_8514, h, Valuation.map_zero])
  have h_lt_325 : L ≠ 0 := by
    rintro rfl
    apply hX
    rw [h1]
    simp
  have h_loc_5848 : ∀ d, S.w d (a 0) = S.w d (a 1) := by
    intro d
    have continuous_matrix_eq : S.wei_121 G < 1 := by rw [hne_106]; exact h_loc_10309
    have h_loc_19712 : S.w d (A ^ 8 - 1) < 1 := by
      rw [← hG]
      exact (hdir d G 1 (by simpa using S.sum_compl_eq_zero_1 1)).1 continuous_matrix_eq
    have valuation_test_element := valuation_eq_one_of_eighth (S.w d) A h_loc_19712
    rw [hA, Valuation.map_div, div_eq_one_iff_eq (wed_100 _ _ harnack_imaginary_part)] at valuation_test_element
    exact valuation_test_element
  have h_loc_18223 : ∀ d, e721402 (S.w d) a = S.w d (a 1 / a 3) ∧ scaled_from_cols_weight_le (S.w d) a = S.w d (a 1 / a 3) ∧
      o097893 (S.w d) a = S.w d (a 1 / a 3) ^ 8 * S.w d G ∧ S.w d (a 2) = S.w d (a 3) :=
    fun d => com_102 (S.w d) (h_le_2249 d).2.1 (h_loc_5848 d)
  have h_lt_94 : ∀ d, S.w d (lam D a) = L := by
    intro d
    obtain ⟨κ, hκ⟩ := hst.2.2 hei_103 hw0.2.2.2
    have hlo_200 : S.wei_121 (lam D a) = S.wei_121 (algebraMap K F κ) := by
      rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ hκ]
    have exists_normalized_moment_derivative : S.w d (lam D a - algebraMap K F κ) < S.w d (algebraMap K F κ) := by
      rw [hcon]
      exact (hdir d _ _ (S.sum_compl_eq_zero_1 _)).1 hκ
    rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ exists_normalized_moment_derivative,
      hcon, ← hlo_200, h_le_6593]
  have h_lt_879 : ∀ d, S.w d (NondegenerateAdjointRepresentation D a) = S.wei_121 2 * S.w d (a 1 / a 3) ^ 4 * L ^ 2 := by
    intro d
    rw [NondegenerateAdjointRepresentation, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, nor_101,
      h_lt_94]
  have h_loc_21663 : X = S.wei_121 2 * S.wei_121 (a 1 / a 3) ^ 4 * L ^ 2 := by
    rw [← h_loc_8514, NondegenerateAdjointRepresentation, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      h_le_6593]
  have h_loc_19534 : ∀ d, X < S.w d (NondegenerateAdjointRepresentation D a) → S.wei_121 (a 1 / a 3) < S.w d (a 1 / a 3) := by
    intro d hd
    by_contra hle
    push Not at hle
    have h' : S.w d (NondegenerateAdjointRepresentation D a) ≤ X := by
      rw [h_lt_879, h_loc_21663]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ zero_le hle 4) zero_le) zero_le
    exact absurd hd (not_lt.2 h')
  have h_lt_629 : ∀ d, X < S.w d (NondegenerateAdjointRepresentation D a) → sum_109 (e721402 (S.w d) a) < 0 := by
    intro d hd
    have h := h_loc_19534 d hd
    rw [(h_loc_18223 d).1]
    rcases (hlt _ _ (h_ne_zero_894 _) (h_ne_zero_894 _)).1 h with h' | h'
    · rw [S.size] at h'
      exact absurd h' (lt_irrefl _)
    · rw [S.sum_compl_eq_zero_1] at h'
      exact h'.2
  obtain ⟨c, c', h_subset_83, uniform_point_valuation_bound⟩ := hc
  obtain ⟨PeriodGrowthBounds, h_le_1542⟩ : ∃ PeriodGrowthBounds : F, PeriodGrowthBounds = generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a - algebraMap K F c' * NondegenerateAdjointRepresentation D a +
      algebraMap K F c ^ 2 := ⟨_, rfl⟩
  rw [← h_le_1542] at uniform_point_valuation_bound
  have h_loc_5790 : sum_109 (X ^ 2) = 0 := by simp [sq, (hmul X X hX hX).2, h_loc_9544]
  have h_loc_18780 : ∀ d, S.w d PeriodGrowthBounds < X ^ 2 := fun d => (hdir d PeriodGrowthBounds _ h_loc_5790).1 uniform_point_valuation_bound
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X ^ 2 := fun d => by
    rw [Valuation.map_pow, hcon, h_subset_83]
  have h_loc_3023 : S.wei_121 (algebraMap K F c ^ 2) = X ^ 2 := by rw [Valuation.map_pow, h_subset_83]
  have h_loc_15232 : S.wei_121 (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a) = X ^ 2 := by
    rw [fde_100, Valuation.map_mul, Valuation.map_mul, Valuation.map_div, hne_106, div_self hlo_139,
      mul_one, h_loc_8514, sq]
  have h_le_6684 : S.wei_121 (algebraMap K F c') ≤ X := by
    by_contra hgt
    push Not at hgt
    have e1 : algebraMap K F c' * NondegenerateAdjointRepresentation D a = generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a + algebraMap K F c ^ 2 - PeriodGrowthBounds := by
      rw [h_le_1542]; ring
    have e2 : X ^ 2 < S.wei_121 (algebraMap K F c' * NondegenerateAdjointRepresentation D a) := by
      rw [Valuation.map_mul, h_loc_8514, sq]
      exact mul_lt_mul_of_pos_right hgt h_loc_24386
    have spe_100 : S.wei_121 (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a + algebraMap K F c ^ 2 - PeriodGrowthBounds) ≤ X ^ 2 :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le h_loc_15232.le h_loc_3023.le)) uniform_point_valuation_bound.le)
    rw [e1] at e2
    exact absurd e2 (not_lt.2 spe_100)
  have h_loc_23654 : ∃ d, X < S.w d (NondegenerateAdjointRepresentation D a) := by
    by_contra hno
    push Not at hno
    obtain ⟨ℓ, hℓ, h_loc_24701⟩ := hres (NondegenerateAdjointRepresentation D a) h_ne_zero_283 (fun d => by rw [h_loc_8514]; exact hno d)
    rw [h_loc_8514] at hℓ h_loc_24701
    have h_ne_zero_101 : S.w d0 (a 1 / a 3) ^ 8 * S.w d0 G < S.wei_121 4 * S.w d0 (a 1 / a 3) ^ 8 := by
      have h := hn
      unfold SquareCornerBounds at h
      rwa [(h_loc_18223 d0).2.2.1, (h_loc_18223 d0).2.1, hlo_110] at h
    have h_diff_2 : S.w d0 (G / 4) < 1 := by
      rw [Valuation.map_div, hlo_110]
      by_contra has_independent_restrictions
      push Not at has_independent_restrictions
      rw [le_div_iff₀ (zero_lt_iff.2 hlo_139), one_mul] at has_independent_restrictions
      exact absurd h_ne_zero_101 (not_lt.2 ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left has_independent_restrictions zero_le)))
    have h_loc_21736 : S.w d0 (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a) < X ^ 2 := by
      rw [fde_100, Valuation.map_mul, Valuation.map_mul, sq]
      calc S.w d0 (NondegenerateAdjointRepresentation D a) * S.w d0 (G / 4) * S.w d0 (NondegenerateAdjointRepresentation D a)
          ≤ X * S.w d0 (G / 4) * X := mul_le_mul' (mul_le_mul' (hno d0) le_rfl) (hno d0)
        _ < X * 1 * X := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h_diff_2 h_loc_24386) h_loc_24386
        _ = X * X := by rw [mul_one]
    have hT : S.w d0 (algebraMap K F c' * NondegenerateAdjointRepresentation D a - algebraMap K F c ^ 2) < X ^ 2 := by
      have e : algebraMap K F c' * NondegenerateAdjointRepresentation D a - algebraMap K F c ^ 2 = generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a - PeriodGrowthBounds := by
        rw [h_le_1542]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_loc_21736 (h_loc_18780 d0))
    have coefficient_norm_4 : S.w d0 (algebraMap K F c' * (NondegenerateAdjointRepresentation D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, hcon, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_le_6684 zero_le)
        (mul_lt_mul_of_pos_left ((hdir d0 _ X h_loc_9544).1 h_loc_24701) h_loc_24386)
    have hm : S.wei_121 (algebraMap K F (c' * ℓ - c ^ 2)) < X ^ 2 := by
      rw [← hcon d0]
      have e : algebraMap K F (c' * ℓ - c ^ 2) = (algebraMap K F c' * NondegenerateAdjointRepresentation D a -
          algebraMap K F c ^ 2) - algebraMap K F c' * (NondegenerateAdjointRepresentation D a - algebraMap K F ℓ) := by
        simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT coefficient_norm_4)
    have h_lt_163 : S.wei_121 (algebraMap K F c' * (NondegenerateAdjointRepresentation D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_le_6684 zero_le)
        (mul_lt_mul_of_pos_left h_loc_24701 h_loc_24386)
    have center_eq_comap_1 : S.wei_121 (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a) < X ^ 2 := by
      have e : generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a = algebraMap K F c' * (NondegenerateAdjointRepresentation D a - algebraMap K F ℓ) +
          algebraMap K F (c' * ℓ - c ^ 2) + PeriodGrowthBounds := by
        rw [h_le_1542]; simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h_lt_163 hm)) uniform_point_valuation_bound)
    rw [h_loc_15232] at center_eq_comap_1
    exact lt_irrefl _ center_eq_comap_1
  rcases eq_or_lt_of_le h_le_6684 with hA' | hB'
  · left
    obtain ⟨d, hd⟩ := h_loc_23654
    have h_loc_22046 : S.w d (algebraMap K F c' * NondegenerateAdjointRepresentation D a) = X * S.w d (NondegenerateAdjointRepresentation D a) := by
      rw [Valuation.map_mul, hcon, hA']
    have h_lt_299 : S.w d (algebraMap K F c ^ 2) < S.w d (algebraMap K F c' * NondegenerateAdjointRepresentation D a) := by
      rw [hcd, h_loc_22046, sq]
      exact mul_lt_mul_of_pos_left hd h_loc_24386
    have h_loc_12698 : S.w d PeriodGrowthBounds < S.w d (algebraMap K F c' * NondegenerateAdjointRepresentation D a - algebraMap K F c ^ 2) := by
      rw [Valuation.map_sub_eq_of_lt_left _ h_lt_299, h_loc_22046]
      exact lt_trans (h_loc_18780 d) (by rw [sq]; exact mul_lt_mul_of_pos_left hd h_loc_24386)
    have h_loc_7784 : S.w d (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a) = X * S.w d (NondegenerateAdjointRepresentation D a) := by
      have e : generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a = PeriodGrowthBounds + (algebraMap K F c' * NondegenerateAdjointRepresentation D a - algebraMap K F c ^ 2) := by
        rw [h_le_1542]; ring
      rw [e, Valuation.map_add_eq_of_lt_right _ h_loc_12698, Valuation.map_sub_eq_of_lt_left _ h_lt_299,
        h_loc_22046]
    have h_ne_zero_1013 : S.w d (NondegenerateAdjointRepresentation D a) ≠ 0 := ne_of_gt (h_loc_24386.trans hd)
    have h_loc_10014 : S.w d (generic_fiber_trdeg_formula D a) = X := by
      rw [Valuation.map_mul] at h_loc_7784
      exact mul_right_cancel₀ h_ne_zero_1013 h_loc_7784
    refine ⟨d, ⟨?_, h_lt_629 d hd⟩, h_loc_10014⟩
    unfold SquareCornerBounds
    rw [(h_loc_18223 d).2.2.1, (h_loc_18223 d).2.1, hlo_110]
    have hq : S.w d (G / 4) < 1 := by
      by_contra has_independent_restrictions
      push Not at has_independent_restrictions
      have h' := le_mul_of_one_le_right (zero_le : (0 : Γ) ≤ S.w d (NondegenerateAdjointRepresentation D a)) has_independent_restrictions
      rw [← Valuation.map_mul, ← fde_100, h_loc_10014] at h'
      exact absurd hd (not_lt.2 h')
    have h_loc_19712 : S.w d G < S.wei_121 4 := by
      rw [← div_mul_cancel₀ G (show (4 : F) ≠ 0 by norm_num), Valuation.map_mul, hlo_110]
      exact mul_lt_of_lt_one_left (zero_lt_iff.2 hlo_139) hq
    rw [mul_comm (S.wei_121 4)]
    exact mul_lt_mul_of_pos_left h_loc_19712 (zero_lt_iff.2 (pow_ne_zero 8 (h_ne_zero_894 _)))
  · right
    have h_loc_18716 : ∀ d, S.w d (algebraMap K F c' * NondegenerateAdjointRepresentation D a) < X ^ 2 := by
      intro d
      by_cases hc0 : c' = 0
      · rw [hc0, map_zero, zero_mul, Valuation.map_zero]
        exact zero_lt_iff.2 (pow_ne_zero 2 hX)
      have hne' : S.wei_121 (algebraMap K F c') ≠ 0 := wed_100 _ _ ((map_ne_zero _).2 hc0)
      have h_loc_11483 : S.w d (NondegenerateAdjointRepresentation D a) ≠ 0 := wed_100 _ _ h_ne_zero_283
      have hlg : eta_100 (S.wei_121 (algebraMap K F c')) < eta_100 X := by
        rcases (hlt _ _ hne' hX).1 hB' with h | h
        · exact h
        · rw [S.sum_compl_eq_zero_1, h_loc_9544] at h
          exact absurd h.2 (lt_irrefl _)
      rw [Valuation.map_mul, hcon, sq]
      refine (hlt _ _ (mul_ne_zero hne' h_loc_11483) (mul_ne_zero hX hX)).2 (Or.inl ?_)
      rw [(hmul _ _ hne' h_loc_11483).1, (hmul _ _ hX hX).1, S.size, h_loc_8514]
      linarith
    have hsB : ∀ d, S.w d (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a + algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a + algebraMap K F c ^ 2 = PeriodGrowthBounds + algebraMap K F c' * NondegenerateAdjointRepresentation D a := by
        rw [h_le_1542]; ring
      rw [e, ← sq]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (h_loc_18780 d) (h_loc_18716 d))
    have h_mem_425 : ∀ d, S.w d (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a) = X ^ 2 := by
      intro d
      have hs := hsB d
      rw [← sq] at hs
      rcases lt_trichotomy (S.w d (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a)) (X ^ 2) with h | h | h
      · have h' : S.w d (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a) < S.w d (algebraMap K F c ^ 2) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_right _ h', hcd] at hs
        exact absurd hs (lt_irrefl _)
      · exact h
      · have h' : S.w d (algebraMap K F c ^ 2) < S.w d (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_left _ h'] at hs
        exact absurd (hs.trans h) (lt_irrefl _)
    have h_loc_11352 : ∀ d, S.w d ((a 1 / a 3) ^ 8 * G) = S.wei_121 ((a 1 / a 3) ^ 8 * G) := by
      intro d
      have e1 : S.w d (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a) = S.w d ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [h_loc_6590, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, h_lt_94]
      have e0 : S.wei_121 (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a) = S.wei_121 ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [h_loc_6590, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, h_le_6593]
      exact mul_right_cancel₀ (pow_ne_zero 4 h_lt_325) (by rw [← e1, ← e0, h_mem_425 d, h_loc_15232])
    have h_loc_4244 : ∀ d, o097893 (S.w d) a = S.wei_121 ((a 1 / a 3) ^ 8 * G) := by
      intro d
      rw [(h_loc_18223 d).2.2.1, ← Valuation.map_pow (S.w d), ← Valuation.map_mul (S.w d), h_loc_11352]
    have h_lt_1003 : ∀ d, X < S.w d (NondegenerateAdjointRepresentation D a) → admissible_direction S a d := by
      intro d hd
      refine ⟨?_, h_lt_629 d hd⟩
      unfold SquareCornerBounds
      rw [h_loc_4244, Valuation.map_mul S.wei_121, Valuation.map_pow S.wei_121, hne_106, (h_loc_18223 d).2.1, hlo_110,
        mul_comm (S.wei_121 4)]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (h_loc_19534 d hd) zero_le (by norm_num))
        (zero_lt_iff.2 hlo_139)
    have h_loc_12907 : S.wei_121 P = 1 ∧ S.wei_121 Q = 1 := by
      have hh := valuation_pair_eq_two S.wei_121 (A ^ 4 - 1) (A ^ 4 + 1) (by ring) (by
        rw [← Valuation.map_mul, ← h4, ← hne_106, hG]
        congr 1
        ring)
      refine ⟨?_, ?_⟩
      · rw [hP, Valuation.map_div, hh.1, div_self h_le_6587]
      · rw [hQ, Valuation.map_div, hh.2, div_self h_le_6587]
    have h_loc_22316 : ∀ d, S.w d (P * NondegenerateAdjointRepresentation D a * (P * NondegenerateAdjointRepresentation D a) + P * NondegenerateAdjointRepresentation D a * NondegenerateAdjointRepresentation D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : P * NondegenerateAdjointRepresentation D a * (P * NondegenerateAdjointRepresentation D a) + P * NondegenerateAdjointRepresentation D a * NondegenerateAdjointRepresentation D a + algebraMap K F c ^ 2 =
          generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a + algebraMap K F c ^ 2 := by
        rw [fde_100, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    have h_loc_22216 : ∀ d, S.w d (Q * NondegenerateAdjointRepresentation D a * (Q * NondegenerateAdjointRepresentation D a) + Q * NondegenerateAdjointRepresentation D a * -NondegenerateAdjointRepresentation D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : Q * NondegenerateAdjointRepresentation D a * (Q * NondegenerateAdjointRepresentation D a) + Q * NondegenerateAdjointRepresentation D a * -NondegenerateAdjointRepresentation D a + algebraMap K F c ^ 2 =
          generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a + algebraMap K F c ^ 2 := by
        rw [fde_100, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    obtain ⟨d1, h_arg_14148, h_arg_262⟩ := valuation_constant_comparison S X hX h_loc_9544 (P * NondegenerateAdjointRepresentation D a) (NondegenerateAdjointRepresentation D a) c h_subset_83
      (by rw [Valuation.map_mul, h_loc_12907.1, one_mul, h_loc_8514]) h_loc_22316 h_loc_23654
    obtain ⟨d2, h_arg_7905, h_loc_14335⟩ := valuation_constant_comparison S X hX h_loc_9544 (Q * NondegenerateAdjointRepresentation D a) (-NondegenerateAdjointRepresentation D a) c h_subset_83
      (by rw [Valuation.map_mul, h_loc_12907.2, one_mul, h_loc_8514]) h_loc_22216
      (by
        obtain ⟨d, hd⟩ := h_loc_23654
        exact ⟨d, by rw [Valuation.map_neg]; exact hd⟩)
    rw [Valuation.map_neg] at h_arg_7905
    refine ⟨⟨d1, d2, ?_, h_lt_1003 d1 h_arg_14148, h_lt_1003 d2 h_arg_7905⟩, fun d => by rw [h_loc_4244]; exact S.sum_compl_eq_zero_1 _⟩
    intro h
    subst h
    have h' : X * X < S.w d1 (generic_fiber_trdeg_formula D a * NondegenerateAdjointRepresentation D a) := by
      rw [h_loc_6565, Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right h_arg_262 h_loc_24386)
        (mul_lt_mul_of_pos_left h_loc_14335 (h_loc_24386.trans h_arg_262))
    rw [h_mem_425 d1, sq] at h'
    exact lt_irrefl _ h'

end valuation_eq_one_and_power_bound

theorem vacuum_relations_of_field_data : FermionicVacuumRelations valuative_field_condition_1 := by
  intro lattice_period_condition_holds _ _ K F _ _ _ _ _ D S a z X _ hme_100 L d0 exists_chain_preimage hst hem form_nonneg_of_mem hn
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -⟩ := valuation_eq_one_and_power_bound.generic_fiber_flatness_estimate K F D S a X L d0 hme_100 exists_chain_preimage hst hem form_nonneg_of_mem hn
  obtain ⟨h2, h_loc_3235, h_loc_1568, hz2, h_le_7404, -⟩ := hdir d0
  have hR := (lattice_period_condition_holds K F (S.w d0) (S.δ d0) h2 (S.ap d0)).2
  have hb : distinguished_value_1 D (S.w d0) (S.δ d0) a ≤
      (S.w d0 2 * (e721402 (S.w d0) a * f670928 D (S.w d0) a) ^ 2) ^ 2 := by
    by_contra hle_126
    have hle_114 : dis_105 D (S.w d0) (S.δ d0) a ≤ S.w d0 2 * X := by
      simpa only [valuation_threshold, hle_126, ↓reduceIte] using h_le_7404
    obtain ⟨hlt, h_loc_3150⟩ := valuation_eq_one_and_power_bound.regular_fiber_small_error K F D (S.w d0) (S.δ d0) a X h2 hme_100 h_loc_3235 h_loc_1568 hn exists_chain_preimage.1
      hz2 hle_126 hle_114
    exact (ne_of_lt hlt) (valuation_eq_one_and_power_bound.dyadic_eighth_power_estimate K F D (S.w d0) (S.δ d0) a X h2 (S.ap d0) hR hme_100 h_loc_3235 h_loc_1568 hn
      hz2 hle_126 h_loc_3150)
  have h1 := valuation_eq_one_and_power_bound.flat_fiber_direction_bound K F D S a X L d0 hme_100 exists_chain_preimage hst hem form_nonneg_of_mem hn hb
  exact ⟨h1, valuation_eq_one_and_power_bound.flat_fiber_weight_estimate K F D S a X L d0 hme_100 exists_chain_preimage hst hem form_nonneg_of_mem hn h1
    (valuation_eq_one_and_power_bound.flat_fiber_minor_estimate K F D S a X L d0 hme_100 exists_chain_preimage hst hem form_nonneg_of_mem hn lattice_period_condition_holds h1)⟩

end w_arith.ExtValProp

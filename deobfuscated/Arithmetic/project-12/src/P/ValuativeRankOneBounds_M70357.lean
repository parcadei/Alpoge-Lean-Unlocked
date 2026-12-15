import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace polynomial_valuation_condition_holds

theorem valuation_le_iff_inv_mul_mem_comap {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b ≤ sum_109 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_le_coe]
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (u : Fin 4 → F) (S : DirectionalValuationData 2 K F D)

theorem directional_valuation_comparison (g : F) (h : ∀ d, finsum_over_fiber_eq_base_add_ite u S d ≤ sum_109 (S.w d g)) : Sub u S :=
  ⟨fun d => sum_109 (S.w d g), S.fin g, h, (S.sum g).le⟩

theorem norm_lt_one_of_weight_lt_one (d : S.Dir) {a b : F} (h : S.wei_121 a < S.wei_121 b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa [pos_iff_ne_zero] using hb
  have ha0 : S.wei_121 a ≠ 0 := by simpa using ha
  have analytic_polynomial_condition_of_special_linear : S.wei_121 b ≠ 0 := by simpa using hb
  have hlg : eta_100 (S.wei_121 a) < eta_100 (S.wei_121 b) := by
    have := (valuation_le_iff_inv_mul_mem_comap analytic_polynomial_condition_of_special_linear ha0).not.mp (not_le.mpr h)
    rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1] at this
    simp only [le_refl, and_true, not_or, not_lt] at this
    exact lt_of_le_of_ne this.1 fun e => this.2 e.symm
  rw [← S.size d, ← S.size d] at hlg
  refine lt_of_not_ge fun hle => ?_
  rcases (valuation_le_iff_inv_mul_mem_comap (by simpa using hb) (by simpa using ha)).mp hle with h1 | ⟨h1, _⟩
  · exact absurd h1 (not_lt.mpr hlg.le)
  · exact absurd h1 hlg.ne'

theorem height_bound_of_mul_le (d : S.Dir) (g : F) (hg : g ≠ 0)
    (hR : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u ≠ 0) (hlg : eta_100 (S.w d g) = eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u))
    (hle : S.w d g ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) : finsum_over_fiber_eq_base_add_ite u S d ≤ sum_109 (S.w d g) := by
  rcases (valuation_le_iff_inv_mul_mem_comap (by simpa using hg) hR).mp hle with h | ⟨_, h⟩
  · exact absurd hlg h.ne
  · exact h

theorem direction_weight_lt_one (d : S.Dir) : S.w d 2 < 1 := by
  have := norm_lt_one_of_weight_lt_one S d (a := 2) (b := 1) (by simpa using S.small)
  simpa using this

theorem ratio_coordinate_valuation_bound (hR : ∀ d, arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u ≠ 0)
    (hC : ∀ d, eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u))
    (g : F) (hg : g ≠ 0) (hg0 : eta_100 (S.wei_121 g) = eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u))
    (hle : ∀ d, S.w d g ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) : Sub u S :=
  directional_valuation_comparison u S g fun d => height_bound_of_mul_le u S d g hg (hR d) (by rw [S.size, hg0, hC]) (hle d)

end

theorem sum_compl_eq_zero_of_nonneg {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (g : F) (h : ∀ d, 0 ≤ sum_109 (S.w d g)) (d : S.Dir) : sum_109 (S.w d g) = 0 := by
  have hs := S.sum g
  have hf : (Function.support fun d => sum_109 (S.w d g)).Finite := S.fin g
  rw [finsum_eq_sum _ hf] at hs
  by_contra eva_108
  have hd : d ∈ hf.toFinset := by simpa using eva_108
  have h1 := Finset.single_le_sum (fun i _ => h i) hd
  have hpos : 0 < sum_109 (S.w d g) := lt_of_le_of_ne (h d) (Ne.symm eva_108)
  omega

def V {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Γ :=
  w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 *
    max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) ^ 14

def quartic_coordinate {F : Type} [Field F] (u : Fin 4 → F) (η : F) (m : Fin 4) : F :=
  η ^ 98 * ((u 0 + u 1) * (u 0 + u 2) * (u 0 + u 3)) ^ 28 * (u 0 + u m) ^ 14

def ValuativeRankOneBounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k : Fin 4, k ≠ 0 → w (u 0 + u k) = n746359 w u) ∧
  (∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
    w (exists_integral_adjoint_separator D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l))) ∧
  (∀ k l : Fin 4, k ≠ l → (w (u k) < n746359 w u ∨ w (u l) < n746359 w u) → pp D w u k l < f670928 D w u)

def projective_point_field_condition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k, S.wei_121 (u k) = n746359 S.wei_121 u) → ∀ (σ : Perm (Fin 4)) (d : S.Dir),
    S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) (u ∘ σ)) < S.wei_121 (η * u 0) ^ 2

theorem delta_one_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem weighted_map_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero, le_zero_iff] at this
  exact (Valuation.zero_iff w).mp this

theorem valuation_delta_neg_one_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, weighted_map_zero hA, Valuation.map_neg, map_one, max_self,
    mul_one] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (delta_one_le hA))

theorem factor_eq_half_log_det {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    sec_103 D δ g h = (δ g / g * exists_integral_adjoint_separator D h - δ h / h * exists_integral_adjoint_separator D g) / 2 := by
  unfold sec_103 symbol exists_integral_adjoint_separator
  field_simp

theorem log_deriv_neg_eq_self {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_div_eq_sub_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem valuation_half_mul_le {F : Type} [Field F] {w : Valuation F Γ} (h_le_6587 : w 2 ≠ 0) {e x : F}
    (he : w e ≤ w 2) : w (e / 2 * x) ≤ w x := by
  rw [map_mul, map_div₀]
  exact mul_le_of_le_one_left zero_le ((div_le_one₀ (zero_lt_iff.mpr h_le_6587)).mpr he)

theorem log_delta_neg_sub_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) {A : F} (h_ne_zero_861 : A ≠ 0) : w (δ (-A) / (-A) - δ A / A) ≤ w 2 := by
  have h := hA.mul (-1) A
  simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
  have e : δ (-A) / (-A) - δ A / A =
      -((δ (-A) - -1 * δ A - A * δ (-1)) + A * δ (-1)) / A := by
    field_simp
    ring
  have hA' : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr h_ne_zero_861
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hA')]
  refine (Valuation.map_add _ _ _).trans (max_le (by simpa [mul_comm] using h) ?_)
  rw [map_mul, mul_comm (w 2)]
  exact mul_le_mul_of_nonneg_left (valuation_delta_neg_one_le hA) zero_le

theorem log_delta_div_error_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) {A B : F} (h_ne_zero_861 : A ≠ 0) (hB0 : B ≠ 0) :
    w (δ (B / A) / (B / A) - (δ B / B - δ A / A)) ≤ w 2 := by
  have h := hA.mul (B / A) A
  rw [div_mul_cancel₀ B h_ne_zero_861, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr h_ne_zero_861)] at h
  have e : δ (B / A) / (B / A) - (δ B / B - δ A / A) =
      -(δ B - B / A * δ A - A * δ (B / A)) / B := by
    field_simp
    ring
  have hB' : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hB')]
  exact h

theorem log_delta_inv_add_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) {A : F} (h_ne_zero_861 : A ≠ 0) : w (δ (1 / A) / (1 / A) + δ A / A) ≤ w 2 := by
  have h := hA.mul (1 / A) A
  rw [div_mul_cancel₀ 1 h_ne_zero_861, map_div₀, map_one,
    div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr h_ne_zero_861), mul_one] at h
  have e : δ (1 / A) / (1 / A) + δ A / A = δ 1 - (δ 1 - 1 / A * δ A - A * δ (1 / A)) := by
    field_simp
    ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (delta_one_le hA) h)


theorem automorphy_neg_error_le_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : WeightedFiberEstimate 2 w δ) (h_le_6587 : w 2 ≠ 0)
    {A B : F} (h_ne_zero_861 : A ≠ 0) (hB0 : B ≠ 0) :
    w (sec_103 D δ (-A) (-B) - sec_103 D δ A B) ≤ max (w (exists_integral_adjoint_separator D A)) (w (exists_integral_adjoint_separator D B)) := by
  have e : sec_103 D δ (-A) (-B) - sec_103 D δ A B =
      (δ (-A) / (-A) - δ A / A) / 2 * exists_integral_adjoint_separator D B - (δ (-B) / (-B) - δ B / B) / 2 * exists_integral_adjoint_separator D A := by
    rw [factor_eq_half_log_det D δ (neg_ne_zero.mpr h_ne_zero_861) (neg_ne_zero.mpr hB0),
      factor_eq_half_log_det D δ h_ne_zero_861 hB0,
      log_deriv_neg_eq_self, log_deriv_neg_eq_self]
    ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · exact (valuation_half_mul_le h_le_6587 (log_delta_neg_sub_le hA h_ne_zero_861)).trans (le_max_right _ _)
  · exact (valuation_half_mul_le h_le_6587 (log_delta_neg_sub_le hA hB0)).trans (le_max_left _ _)

theorem automorphy_swap_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : sec_103 D δ h g = -sec_103 D δ g h := by
  unfold sec_103 symbol
  rw [mul_comm h g]
  ring

theorem automorphy_div_inv_error_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : WeightedFiberEstimate 2 w δ) (h_le_6587 : w 2 ≠ 0)
    {A B : F} (h_ne_zero_861 : A ≠ 0) (hB0 : B ≠ 0) :
    w (sec_103 D δ (B / A) (1 / A) - sec_103 D δ A B) ≤ max (w (exists_integral_adjoint_separator D A)) (w (exists_integral_adjoint_separator D B)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB0 h_ne_zero_861
  have h_le_5147 : 1 / A ≠ 0 := one_div_ne_zero h_ne_zero_861
  have e : sec_103 D δ (B / A) (1 / A) - sec_103 D δ A B =
      -((δ (B / A) / (B / A) - (δ B / B - δ A / A)) / 2 * exists_integral_adjoint_separator D A)
        - (δ (1 / A) / (1 / A) + δ A / A) / 2 * exists_integral_adjoint_separator D B
        + (δ (1 / A) / (1 / A) + δ A / A) / 2 * exists_integral_adjoint_separator D A := by
    rw [factor_eq_half_log_det D δ hBA h_le_5147, factor_eq_half_log_det D δ h_ne_zero_861 hB0,
      log_deriv_div_eq_sub_3 D hB0 h_ne_zero_861, log_deriv_div_eq_sub_3 D one_ne_zero h_ne_zero_861]
    have : exists_integral_adjoint_separator D 1 = 0 := by simp [exists_integral_adjoint_separator]
    rw [this]
    ring
  rw [e]
  have t1 := valuation_half_mul_le (x := exists_integral_adjoint_separator D A) h_le_6587 (log_delta_div_error_le hA h_ne_zero_861 hB0)
  have t2 := valuation_half_mul_le (x := exists_integral_adjoint_separator D B) h_le_6587 (log_delta_inv_add_le hA h_ne_zero_861)
  have matrix_submodule_bound_combined := valuation_half_mul_le (x := exists_integral_adjoint_separator D A) h_le_6587 (log_delta_inv_add_le hA h_ne_zero_861)
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [Valuation.map_neg]
    exact t1.trans (le_max_left _ _)
  · exact t2.trans (le_max_right _ _)
  · exact matrix_submodule_bound_combined.trans (le_max_left _ _)

theorem automorphy_common_div_error_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : WeightedFiberEstimate 2 w δ) (h_le_6587 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (sec_103 D δ (b / a) (c / a) - sec_103 D δ (a / c) (b / c)) ≤
      max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c))) := by
  have h := automorphy_div_inv_error_le D hA h_le_6587 (div_ne_zero ha hc) (div_ne_zero hb hc)
  have e1 : b / c / (a / c) = b / a := by field_simp
  have e2 : 1 / (a / c) = c / a := by field_simp
  rwa [e1, e2] at h

theorem automorphy_valuation_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hA : WeightedFiberEstimate 2 w δ)
    (hF : QuadraticValuationEstimates w δ q) (h_le_6587 : w 2 ≠ 0) {A B : F} (h_ne_zero_861 : A ≠ 0) (hB0 : B ≠ 0)
    (h_loc_3083 : w (exists_integral_adjoint_separator D A) < w (sec_103 D δ A B)) (h_loc_20375 : w (exists_integral_adjoint_separator D B) < w (sec_103 D δ A B)) :
    w (gram_form_eq_quadratic_of_sum D δ q (-A) (-B)) = w (sec_103 D δ A B) ^ 2 := by
  have hj : w (sec_103 D δ (-A) (-B)) = w (sec_103 D δ A B) := by
    have h := automorphy_neg_error_le_1 D hA h_le_6587 h_ne_zero_861 hB0
    have hlt : w (sec_103 D δ (-A) (-B) - sec_103 D δ A B) < w (sec_103 D δ A B) := h.trans_lt (max_lt h_loc_3083 h_loc_20375)
    have : sec_103 D δ (-A) (-B) = sec_103 D δ A B + (sec_103 D δ (-A) (-B) - sec_103 D δ A B) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ hlt]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hg)))).mpr
      (hF.bound g)
  have deriv_eq_sub_base_value : ∀ x : F, w x < w (sec_103 D δ A B) → w x ^ 2 < w (sec_103 D δ A B) ^ 2 := fun x hx =>
    pow_lt_pow_left₀ hx zero_le two_ne_zero
  unfold gram_form_eq_quadratic_of_sum
  rw [log_deriv_neg_eq_self, log_deriv_neg_eq_self, add_assoc, add_assoc,
    Valuation.map_add_eq_of_lt_left, map_pow, hj]
  rw [map_pow, hj]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr h_ne_zero_861))).trans_lt (deriv_eq_sub_base_value _ h_loc_20375)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr hB0))).trans_lt (deriv_eq_sub_base_value _ h_loc_3083)
  · rw [map_mul, sq]
    exact mul_lt_mul'' h_loc_3083 h_loc_20375 zero_le zero_le

theorem valuation_automorphy_factor_comm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (sec_103 D δ h g) = w (sec_103 D δ g h) := by
  rw [automorphy_swap_1, Valuation.map_neg]

theorem triple_log_deriv_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : WeightedFiberEstimate 2 w δ) (h_le_6587 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h_le_4113 : w (exists_integral_adjoint_separator D (a / c)) < w (sec_103 D δ (a / c) (b / c)))
    (h_loc_25128 : w (exists_integral_adjoint_separator D (b / c)) < w (sec_103 D δ (a / c) (b / c))) :
    w (sec_103 D δ (b / a) (c / a)) = w (sec_103 D δ (a / c) (b / c)) := by
  have hlt := (automorphy_common_div_error_le D hA h_le_6587 ha hb hc).trans_lt (max_lt h_le_4113 h_loc_25128)
  have : sec_103 D δ (b / a) (c / a) =
      sec_103 D δ (a / c) (b / c) + (sec_103 D δ (b / a) (c / a) - sec_103 D δ (a / c) (b / c)) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ hlt]

theorem distinct_triple_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : WeightedFiberEstimate 2 w δ) (h_le_6587 : w 2 ≠ 0)
    {u : Fin 4 → F} (eva_108 : ∀ i, u i ≠ 0) {x y z : Fin 4} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hom : ∀ i j, i ≠ j → w (exists_integral_adjoint_separator D (u i / u j)) < w (sec_103 D δ (u x / u z) (u y / u z)))
    {x' y' z' : Fin 4} (hx' : x' = x ∨ x' = y ∨ x' = z) (hy' : y' = x ∨ y' = y ∨ y' = z)
    (hz' : z' = x ∨ z' = y ∨ z' = z) (h1 : x' ≠ y') (h2 : x' ≠ z') (h3 : y' ≠ z') :
    w (sec_103 D δ (u x' / u z') (u y' / u z')) = w (sec_103 D δ (u x / u z) (u y / u z)) := by
  have c1 : w (sec_103 D δ (u y / u x) (u z / u x)) = w (sec_103 D δ (u x / u z) (u y / u z)) :=
    triple_log_deriv_estimate D hA h_le_6587 (eva_108 x) (eva_108 y) (eva_108 z) (hom x z hxz) (hom y z hyz)
  have c2 : w (sec_103 D δ (u z / u y) (u x / u y)) = w (sec_103 D δ (u x / u z) (u y / u z)) :=
    (triple_log_deriv_estimate D hA h_le_6587 (eva_108 y) (eva_108 z) (eva_108 x) (by rw [c1]; exact hom y x hxy.symm)
      (by rw [c1]; exact hom z x hxz.symm)).trans c1
  have s0 : w (sec_103 D δ (u y / u z) (u x / u z)) = w (sec_103 D δ (u x / u z) (u y / u z)) :=
    valuation_automorphy_factor_comm D w δ _ _
  have s1 : w (sec_103 D δ (u x / u y) (u z / u y)) = w (sec_103 D δ (u x / u z) (u y / u z)) :=
    (valuation_automorphy_factor_comm D w δ _ _).trans c2
  have s2 : w (sec_103 D δ (u z / u x) (u y / u x)) = w (sec_103 D δ (u x / u z) (u y / u z)) :=
    (valuation_automorphy_factor_comm D w δ _ _).trans c1
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    rcases hz' with rfl | rfl | rfl <;>
    first | rfl | exact s0 | exact c1 | exact c2 | exact s1 | exact s2 | contradiction

theorem pair_bound_of_small_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (G : F)
    (h : f670928 D w u < w ((∏ i, u i) * G ^ 7) / n746359 w u ^ 4) :
    ∀ i j, i ≠ j → w (exists_integral_adjoint_separator D (u i / u j)) < w G := by
  intro i j hij
  by_contra hle
  rw [not_lt] at hle
  have hn : 0 < n746359 w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 i)))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))
  have hpp : pp D w u i j ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hP : w (∏ i, u i) ≤ w (u i) * w (u j) * n746359 w u ^ 2 := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have := Finset.prod_le_pow_card ((Finset.univ.erase i).erase j) (fun i => w (u i)) (n746359 w u)
      (fun x _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ x))
    rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
  have h1 : w ((∏ i, u i) * G ^ 7) / n746359 w u ^ 4 ≤
      w (u i) * w (u j) * n746359 w u ^ 2 * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 / n746359 w u ^ 4 := by
    rw [map_mul, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' hP (pow_le_pow_left₀ zero_le hle 7)) zero_le
  have h2 : w (u i) * w (u j) * n746359 w u ^ 2 * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 / n746359 w u ^ 4 =
      pp D w u i j := by
    have := hn.ne'
    unfold pp
    rw [map_mul, map_mul, map_pow]
    field_simp
  exact absurd (hpp.trans_lt (h.trans_le (h1.trans h2.le))) (lt_irrefl _)

theorem quad_sup_comp_bijective {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {f : Fin 4 → Fin 4} (hf : Function.Bijective f) : n746359 w (u ∘ f) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (f i))
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨i', rfl⟩ := hf.2 i
    exact Finset.le_sup (f := fun i => w ((u ∘ f) i)) (Finset.mem_univ i')

theorem generic_relations_comp_bijective {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Com_101 D u) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : Com_101 D (u ∘ f) where
  eq := by
    rw [← hu.eq]
    exact hf.sum_comp u
  ne := fun i => hu.ne (f i)
  off := fun i j hij => hu.off (f i) (f j) (hf.1.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    obtain ⟨i', rfl⟩ := hf.2 i
    obtain ⟨j', rfl⟩ := hf.2 j
    exact ⟨i', j', h⟩

theorem pair_weight_comp_bijective {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) (a b : Fin 4) : pp D w (u ∘ f) a b = pp D w u (f a) (f b) := by
  unfold pp
  rw [quad_sup_comp_bijective w u hf]
  rfl

theorem pp_comm_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (eva_108 : ∀ i, u i ≠ 0)
    (a b : Fin 4) : pp D w u a b = pp D w u b a := by
  unfold pp
  have e : exists_integral_adjoint_separator D (u b / u a) = -exists_integral_adjoint_separator D (u a / u b) := by
    rw [log_deriv_div_eq_sub_3 D (eva_108 b) (eva_108 a), log_deriv_div_eq_sub_3 D (eva_108 a) (eva_108 b)]
    ring
  rw [e, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u b)]

theorem pair_value_comp_bijective {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : f670928 D w (u ∘ f) = f670928 D w u := by
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pair_weight_comp_bijective D w u hf]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (f c.1, f c.2))
  · refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, ha⟩ := hf.2 c.1
    obtain ⟨b, hb⟩ := hf.2 c.2
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ f) c.1 c.2)
      (Finset.mem_univ (a, b))
    refine le_trans (le_of_eq ?_) this
    show pp D w u c.1 c.2 = pp D w (u ∘ f) a b
    rw [pair_weight_comp_bijective D w u hf, ha, hb]

theorem pair_height_comp_bijective {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) :
    o153732 D w (u ∘ f) = max (pp D w u (f 0) (f 1)) (pp D w u (f 2) (f 3)) := by
  unfold o153732
  rw [pair_weight_comp_bijective D w u hf, pair_weight_comp_bijective D w u hf]

theorem fin_four_pair_cases : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
    (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 1 ∧ d = 2) ∨ (c = 2 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem not_lt_pair_value_of_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (eva_108 : ∀ i, u i ≠ 0)
    (int_109 : ¬ exists_transformed_value_lt_threshold D w u) (π : Perm (Fin 4)) : ¬ o153732 D w (u ∘ π) < f670928 D w u := by
  intro hlt
  have inj := π.injective
  have hj := fin_four_pair_cases (π 0) (π 1) (π 2) (π 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide))
  rw [pair_height_comp_bijective D w u π.bijective] at hlt
  have valuation_bound_polynomial_eval : ∀ a b x y : Fin 4, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      pp D w u a b = pp D w u x y := by
    rintro a b x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pp_comm_of_ne_zero D w eva_108 _ _
  have t0 : o153732 D w (mul_eq_map_inv_of_inv_eq 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [show mul_eq_map_inv_of_inv_eq 0 u = u ∘ swap (1 : Fin 4) 1 from rfl,
      pair_height_comp_bijective D w u (swap (1 : Fin 4) 1).bijective]
    simp
  have t1 : o153732 D w (mul_eq_map_inv_of_inv_eq 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [show mul_eq_map_inv_of_inv_eq 1 u = u ∘ swap (1 : Fin 4) 2 from rfl,
      pair_height_comp_bijective D w u (swap (1 : Fin 4) 2).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne]
  have t2 : o153732 D w (mul_eq_map_inv_of_inv_eq 2 u) = max (pp D w u 0 3) (pp D w u 1 2) := by
    rw [show mul_eq_map_inv_of_inv_eq 2 u = u ∘ swap (1 : Fin 4) 3 from rfl,
      pair_height_comp_bijective D w u (swap (1 : Fin 4) 3).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne, pp_comm_of_ne_zero D w eva_108 2 1]
  apply int_109
  rcases hj with ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ <;>
    rw [valuation_bound_polynomial_eval _ _ _ _ hab, valuation_bound_polynomial_eval _ _ _ _ hcd] at hlt
  · exact ⟨0, by rw [t0]; exact hlt⟩
  · exact ⟨0, by rw [t0, max_comm]; exact hlt⟩
  · exact ⟨1, by rw [t1]; exact hlt⟩
  · exact ⟨1, by rw [t1, max_comm]; exact hlt⟩
  · exact ⟨2, by rw [t2]; exact hlt⟩
  · exact ⟨2, by rw [t2, max_comm]; exact hlt⟩

theorem exists_other_maximizer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Com_101 D u) (w : Valuation F Γ) (l : Fin 4)
    (hl : w (u l) = n746359 w u) : ∃ m, m ≠ l ∧ w (u m) = n746359 w u := by
  by_contra h
  push Not at h
  have hlt : ∀ m ∈ Finset.univ.erase l, w (u m) < n746359 w u := by
    intro m hm
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m))
      (h m (Finset.ne_of_mem_erase hm))
  have e : u l = -∑ i ∈ Finset.univ.erase l, u i := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    exact hu.eq
  have h0 : n746359 w u ≠ 0 := by
    rw [← hl]
    exact (Valuation.ne_zero_iff w).mpr (hu.ne l)
  have := Valuation.map_sum_lt w h0 hlt
  rw [← Valuation.map_neg, ← e, hl] at this
  exact lt_irrefl _ this

theorem exists_fin_four_ne_three : ∀ k l m : Fin 4, ∃ x, x ≠ k ∧ x ≠ l ∧ x ≠ m := by
  decide

theorem fin_four_cases_of_ne_first (σ : Perm (Fin 4)) (y : Fin 4) (hy : y ≠ σ 0) :
    y = σ 1 ∨ y = σ 2 ∨ y = σ 3 := by
  obtain ⟨i, rfl⟩ := σ.surjective y
  fin_cases i <;> simp_all

theorem injective_four_tuple_1 {l k x m : Fin 4} (h1 : l ≠ k) (h2 : l ≠ x) (h3 : l ≠ m) (h4 : k ≠ x)
    (h5 : k ≠ m) (abv_100 : x ≠ m) : Function.Injective ![l, k, x, m] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem local_quadratic_estimate (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (hw : ∀ g, sum_109 (w g) = 0)
    (h_le_2504 : wit_100 D w δ q u) (int_109 : ¬ exists_transformed_value_lt_threshold D w u) (hO : ¬ pair_sum_valuation_lt_threshold w u) :
    ∀ k, jacobian_matrix_identity D w δ (u ∘ swap 0 k) ≤ f670928 D w u := by
  obtain ⟨⟨-, -, h_le_3523, -⟩, -⟩ := hL
  have eva_108 := hu.ne
  have h_le_6587 : w 2 ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    exact (Valuation.ne_zero_iff w).mpr (by rw [← map_ofNat (algebraMap K F) 2]; exact h)
  let J : Fin 4 → F := fun k => sec_103 D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
    ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)
  have hjk : ∀ k, jacobian_matrix_identity D w δ (u ∘ swap 0 k) = w ((∏ i, u i) * J k ^ 7) / n746359 w u ^ 4 := by
    intro k
    have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
    unfold jacobian_matrix_identity
    rw [quad_sup_comp_bijective w u (swap 0 k).bijective, hp]
  have form_nonneg_of_mem : n746359 w u ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 0))) ?_)
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  by_contra hcon
  push Not at hcon
  obtain ⟨com_109, matrix_comparison_of_local_data⟩ := hcon
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => jacobian_matrix_identity D w δ (u ∘ swap 0 k)) Finset.univ_nonempty
  have h_loc_15676 : f670928 D w u < jacobian_matrix_identity D w δ (u ∘ swap 0 k) := matrix_comparison_of_local_data.trans_le (hk com_109 (Finset.mem_univ _))
  have hom := pair_bound_of_small_invariant D w u eva_108 (J k) (by rw [← hjk]; exact h_loc_15676)
  by_cases h_loc_12449 : w (u k) = n746359 w u
  · have h_le_6533 : (swap (0 : Fin 4) k) 0 = k := swap_apply_left 0 k
    have h0 : w ((u ∘ swap 0 k) 0) = n746359 w u := by simpa [h_le_6533] using h_loc_12449
    have hIs : valuation_constraint D w δ q (u ∘ swap 0 k) (transfer_derivation_bounds D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) := by
      refine Or.inr ⟨fun i hN => ?_, Or.inl ⟨?_, rfl⟩⟩
      · have := hN.1
        rw [show mul_eq_map_inv_of_inv_eq i (u ∘ swap 0 k) = u ∘ ((swap (1 : Fin 4) i.succ).trans (swap 0 k)) from rfl,
          pair_value_comp_bijective D w u ((swap (1 : Fin 4) i.succ).trans (swap 0 k)).bijective] at this
        exact not_lt_pair_value_of_perm D w eva_108 int_109 _ this
      · rw [quad_sup_comp_bijective w u (swap 0 k).bijective]
        exact h0
    have hei_109 := h_le_2504 (swap 0 k) _ hIs
    have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D w δ u = jacobian_matrix_identity D w δ (u ∘ swap 0 k) ^ 14 := by
      rw [arithmetic_compatibility_of_three_comparisons, dif_neg int_109]
      congr 1
      apply le_antisymm
      · exact max_le h_loc_15676.le (Finset.sup_le fun l _ => hk l (Finset.mem_univ l))
      · exact le_max_of_le_right
          (Finset.le_sup (f := fun l => jacobian_matrix_identity D w δ (u ∘ swap 0 l)) (Finset.mem_univ k))
    have complex_function_pairing : w (transfer_derivation_bounds D δ q (u ∘ swap 0 k)) = w (J k) ^ 2 := by
      unfold transfer_derivation_bounds
      rw [neg_div, neg_div]
      exact automorphy_valuation_comparison D hA hF h_le_6587 (div_ne_zero (eva_108 _) (eva_108 _))
        (div_ne_zero (eva_108 _) (eva_108 _)) (hom _ _ ((swap 0 k).injective.ne (by decide)))
        (hom _ _ ((swap 0 k).injective.ne (by decide)))
    have h_loc_6260 : exists_fixed_tripotent_of_idempotent w (u ∘ swap 0 k) (transfer_derivation_bounds D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) =
        jacobian_matrix_identity D w δ (u ∘ swap 0 k) ^ 14 := by
      have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
      rw [hjk k]
      unfold exists_fixed_tripotent_of_idempotent
      rw [hp]
      simp only [map_div₀, map_mul, map_pow]
      rw [complex_function_pairing, h0]
      field_simp
    rw [h_loc_4634, h_loc_6260] at hei_109
    exact lt_irrefl _ hei_109
  · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hl' : w (u l) = n746359 w u := hl.symm
    obtain ⟨m, hml, hm⟩ := exists_other_maximizer hu w l hl'
    have hlk : l ≠ k := fun h => h_loc_12449 (h ▸ hl')
    have uniform_intermediate_valuation_condition_1 : m ≠ k := fun h => h_loc_12449 (h ▸ hm)
    obtain ⟨x, hxk, hxl, hxm⟩ := exists_fin_four_ne_three k l m
    have hfi := injective_four_tuple_1 hlk hxl.symm hml.symm hxk.symm uniform_intermediate_valuation_condition_1.symm hxm
    have hf : Function.Bijective ![l, k, x, m] := Finite.injective_iff_bijective.mp hfi
    have cover : ∀ y, y ≠ l → y = k ∨ y = x ∨ y = m := by
      intro y hy
      obtain ⟨i, rfl⟩ := hf.2 y
      fin_cases i <;> simp_all
    have hK : w (u k * sec_103 D δ (u k / u m) (u x / u m) + u l * sec_103 D δ (u l / u m) (u x / u m)) ≤
        w (u m * exists_integral_adjoint_separator D (u x / u m)) :=
      (h_le_3523 K F D (u ∘ ![l, k, x, m]) (generic_relations_comp_bijective hu hf) w δ q h2 hA hF
        (by rw [quad_sup_comp_bijective w u hf]; exact hm)).1
    have hV : w (sec_103 D δ (u l / u m) (u x / u m)) = w (J k) :=
      distinct_triple_estimate D hA h_le_6587 eva_108 (x := (swap 0 k) 1) (y := (swap 0 k) 2) (z := (swap 0 k) 3)
        ((swap 0 k).injective.ne (by decide)) ((swap 0 k).injective.ne (by decide))
        ((swap 0 k).injective.ne (by decide)) hom
        (fin_four_cases_of_ne_first (swap 0 k) l (by rw [swap_apply_left]; exact hlk))
        (fin_four_cases_of_ne_first (swap 0 k) x (by rw [swap_apply_left]; exact hxk))
        (fin_four_cases_of_ne_first (swap 0 k) m (by rw [swap_apply_left]; exact uniform_intermediate_valuation_condition_1))
        hxl.symm hml.symm hxm
    have hV0 : 0 < w (J k) := lt_of_le_of_lt zero_le (hom l m hml.symm)
    have hlt : w (u m * exists_integral_adjoint_separator D (u x / u m)) < w (u l * sec_103 D δ (u l / u m) (u x / u m)) := by
      rw [map_mul, map_mul, hm, hl', hV]
      exact mul_lt_mul_of_pos_left (hom x m hxm) (zero_lt_iff.mpr form_nonneg_of_mem)
    have heq : w (u k * sec_103 D δ (u k / u m) (u x / u m)) =
        w (u l * sec_103 D δ (u l / u m) (u x / u m)) := by
      have h1 := hK.trans_lt hlt
      have e : u k * sec_103 D δ (u k / u m) (u x / u m) = -(u l * sec_103 D δ (u l / u m) (u x / u m)) +
          (u k * sec_103 D δ (u k / u m) (u x / u m) + u l * sec_103 D δ (u l / u m) (u x / u m)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
    have hWV : w (J k) < w (sec_103 D δ (u k / u m) (u x / u m)) := by
      by_contra hle
      rw [not_lt] at hle
      have hk' : w (u k) < n746359 w u :=
        lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)) h_loc_12449
      rw [map_mul, map_mul, hl', hV] at heq
      have := (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (mul_lt_mul_of_pos_right hk' hV0)
      rw [heq] at this
      exact lt_irrefl _ this
    have hom' : ∀ i j, i ≠ j → w (exists_integral_adjoint_separator D (u i / u j)) <
        w (sec_103 D δ (u k / u m) (u x / u m)) := fun i j h => (hom i j h).trans hWV
    have hlo_200 : ∀ i : Fin 4, i ≠ 0 → (swap 0 l) i ≠ l := fun i hi => by
      rw [← swap_apply_left (0 : Fin 4) l]
      exact (swap 0 l).injective.ne hi
    have h_loc_1392 : w (J l) = w (sec_103 D δ (u k / u m) (u x / u m)) :=
      distinct_triple_estimate D hA h_le_6587 eva_108 hxk.symm uniform_intermediate_valuation_condition_1.symm hxm hom'
        (cover _ (hlo_200 _ (by decide)))
        (cover _ (hlo_200 _ (by decide)))
        (cover _ (hlo_200 _ (by decide)))
        ((swap 0 l).injective.ne (by decide)) ((swap 0 l).injective.ne (by decide))
        ((swap 0 l).injective.ne (by decide))
    have hP : 0 < w (∏ i, u i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => eva_108 i))
    have h_loc_12698 : jacobian_matrix_identity D w δ (u ∘ swap 0 k) < jacobian_matrix_identity D w δ (u ∘ swap 0 l) := by
      rw [hjk, hjk, map_mul, map_mul, map_pow, map_pow, h_loc_1392, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hWV zero_le (by norm_num)) hP)
        (zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 4 form_nonneg_of_mem)))
    exact absurd (hk l (Finset.mem_univ l)) (not_le.mpr h_loc_12698)

theorem valuation_two_mul_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    {g : Γ} (hx : w x ≤ g) (hg : g ≠ 0) : w (2 * x) < g := by
  rw [map_mul]
  calc w 2 * w x ≤ w 2 * g := mul_le_mul_of_nonneg_left hx zero_le
    _ < g := mul_lt_of_lt_one_left (zero_lt_iff.mpr hg) h2

theorem lt_of_mul_lt_mul_left_1 {a b c : Γ} (h : a * b < a * c) : b < c :=
  lt_of_mul_lt_mul_left h zero_le

theorem pair_sum_lt_consequence {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (hei_103 : w (V 0 + V 1) < N) (h_ne_143 : w (V 0 + V 2) < N)
    (h12 : w (V 1 + V 2) < N) : ∀ i j, w (V i + V j) < N := by
  have hii : ∀ i, w (V i + V i) < N := fun i => by
    rw [← two_mul]; exact valuation_two_mul_lt w h2 (hV i).le hN
  have h_loc_5483 : w (V 0 + V 3) < N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg]; exact h12
  have h13 : w (V 1 + V 3) < N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg]; exact h_ne_143
  have h23 : w (V 2 + V 3) < N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg]; exact hei_103
  have hlo_156 : w (V 1 + V 0) < N := by rw [add_comm]; exact hei_103
  have h_le_6587 : w (V 2 + V 0) < N := by rw [add_comm]; exact h_ne_143
  have h_le_6153 : w (V 3 + V 0) < N := by rw [add_comm]; exact h_loc_5483
  have h21 : w (V 2 + V 1) < N := by rw [add_comm]; exact h12
  have h31 : w (V 3 + V 1) < N := by rw [add_comm]; exact h13
  have h32 : w (V 3 + V 2) < N := by rw [add_comm]; exact h23
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hii _ | assumption

theorem weighted_sum_relation {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V P : Fin 4 → F) (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (h_loc_4302 : P 3 = 0)
    (hR1 : V 0 * P 0 + V 1 * P 1 + V 2 * P 2 = 0)
    (hp0 : w (P 0) = ε) (hp : ∀ i, w (P i) ≤ ε) (h_le_389 : w (P 1 - P 2 + P 0) < ε)
    (map_zeta_ratio : ε ≤ max (w (P 0 - P 1)) (w (P 2 - P 3)))
    (hZ2 : ε ≤ max (w (P 0 - P 2)) (w (P 1 - P 3)))
    (hO : ∃ i j, ¬ w (V i + V j) < N) :
    ∃ η, ∀ k l, k ≠ l → w (V k + V l) = N ∧
      w ((P k - P l) - η * (V k + V l)) < w (η * (V k + V l)) := by
  have h_loc_8214 : N * ε ≠ 0 := mul_ne_zero hN hε
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have lie_103 : 0 < N := zero_lt_iff.mpr hN
  have hle : ∀ i j, w (V i + V j) ≤ N := fun i j =>
    Valuation.map_add_le w (hV i).le (hV j).le
  set e := P 1 - P 2 + P 0 with he
  have hX : w ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) < N * ε := by
    rw [show (V 1 + V 2) * P 2 + (V 0 + V 1) * P 0 = 2 * (V 1 * P 0) - V 1 * e by
      rw [he]; linear_combination hR1]
    refine Valuation.map_sub_lt w (valuation_two_mul_lt w h2 ?_ h_loc_8214) ?_
    · rw [map_mul, hV, hp0]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left h_le_389 lie_103
  have height_bound_prod : ∀ a b : F, w a < N → w b ≤ ε → w (a * b) < N * ε := fun a b ha hb => by
    rw [map_mul]
    calc w a * w b ≤ w a * ε := mul_le_mul_of_nonneg_left hb zero_le
      _ < N * ε := mul_lt_mul_of_pos_right ha hε0
  have h_loc_12449 : ∀ a b : F, w a = N → w (a * b) < N * ε → w b < ε := fun a b ha h => by
    rw [map_mul, ha] at h; exact lt_of_mul_lt_mul_left_1 h
  have h12 : w (V 1 + V 2) = N := by
    refine le_antisymm (hle 1 2) (not_lt.mp fun h12 => ?_)
    have hei_103 : w (V 0 + V 1) < N := by
      have : w ((V 0 + V 1) * P 0) < N * ε := by
        rw [show (V 0 + V 1) * P 0 =
          ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 1 + V 2) * P 2 by ring]
        exact Valuation.map_sub_lt w hX (height_bound_prod _ _ h12 (hp 2))
      rw [map_mul, hp0] at this
      exact lt_of_mul_lt_mul_right this hε0.le
    have h_ne_143 : w (V 0 + V 2) < N := by
      rw [show V 0 + V 2 = (V 0 + V 1) - (V 1 + V 2) + 2 * V 2 by ring]
      exact Valuation.map_add_lt w (Valuation.map_sub_lt w hei_103 h12)
        (valuation_two_mul_lt w h2 (hV 2).le hN)
    obtain ⟨i, j, hij⟩ := hO
    exact hij (pair_sum_lt_consequence w h2 V N hN hV hs hei_103 h_ne_143 h12 i j)
  have h_ne_143 : w (V 0 + V 2) = N := by
    refine le_antisymm (hle 0 2) (not_lt.mp fun h_ne_143 => ?_)
    have det_eq_weight_two_minor : w (P 2 + P 0) < ε := by
      refine h_loc_12449 (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * (P 2 + P 0) = ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0)
        - (V 0 + V 2) * P 0 + 2 * (V 2 * P 0) by ring]
      refine Valuation.map_add_lt w (Valuation.map_sub_lt w hX (height_bound_prod _ _ h_ne_143 (hp 0))) ?_
      exact valuation_two_mul_lt w h2 (by rw [map_mul, hV, hp0]) h_loc_8214
    have ha : w (P 0 - P 2) < ε := by
      rw [show P 0 - P 2 = (P 2 + P 0) - 2 * P 2 by ring]
      exact Valuation.map_sub_lt w det_eq_weight_two_minor (valuation_two_mul_lt w h2 (hp 2) hε)
    have hb : w (P 1 - P 3) < ε := by
      rw [h_loc_4302, sub_zero, show P 1 = e + (P 2 + P 0) - 2 * P 0 by rw [he]; ring]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w h_le_389 det_eq_weight_two_minor)
        (valuation_two_mul_lt w h2 (hp 0) hε)
    exact absurd hZ2 (not_le.mpr (max_lt ha hb))
  have hei_103 : w (V 0 + V 1) = N := by
    refine le_antisymm (hle 0 1) (not_lt.mp fun hei_103 => ?_)
    have hb : w (P 2) < ε := by
      refine h_loc_12449 (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * P 2 =
        ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 0 + V 1) * P 0 by ring]
      exact Valuation.map_sub_lt w hX (height_bound_prod _ _ hei_103 (hp 0))
    have ha : w (P 0 - P 1) < ε := by
      rw [show P 0 - P 1 = 2 * P 0 - e - P 2 by rw [he]; ring]
      exact Valuation.map_sub_lt w
        (Valuation.map_sub_lt w (valuation_two_mul_lt w h2 (hp 0) hε) h_le_389) hb
    exact absurd map_zeta_ratio (not_le.mpr (max_lt ha (by rw [h_loc_4302, sub_zero]; exact hb)))
  have h_loc_5483 : w (V 0 + V 3) = N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg, h12]
  have h13 : w (V 1 + V 3) = N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg, h_ne_143]
  have h23 : w (V 2 + V 3) = N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg, hei_103]
  have h_ne_zero_943 : V 0 + V 3 ≠ 0 := by
    intro h; rw [h, map_zero] at h_loc_5483; exact hN h_loc_5483.symm
  refine ⟨P 0 / (V 0 + V 3), ?_⟩
  set η := P 0 / (V 0 + V 3) with h_arg_14563
  have hlt_103 : P 0 = η * (V 0 + V 3) := by rw [h_arg_14563, div_mul_cancel₀ _ h_ne_zero_943]
  have h_loc_17195 : w η * N = ε := by rw [h_arg_14563, map_div₀, h_loc_5483, hp0, div_mul_cancel₀ _ hN]
  have h_le_6341 : ∀ x : F, w x = N → w (2 * (η * x)) < ε := fun x hx =>
    valuation_two_mul_lt w h2 (by rw [map_mul, hx, h_loc_17195]) hε
  have h_lt_23 : w ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) < ε := by
    rw [show (P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3)) = -(2 * (η * V 2)) - e by
      rw [he]; linear_combination hlt_103 + η * hs]
    exact Valuation.map_sub_lt w (by rw [Valuation.map_neg]; exact h_le_6341 _ (hV 2)) h_le_389
  have hQ : w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ N * N := by
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_ <;>
      rw [map_mul, hV, hV]
  have exists_normalized_moment_derivative : w (P 1 - η * (V 1 + V 3)) < ε := by
    refine h_loc_12449 (V 1 + V 2) _ h12 ?_
    rw [show (V 1 + V 2) * (P 1 - η * (V 1 + V 3)) =
      2 * (η * (V 0 * V 1 + V 0 * V 2 + V 1 * V 2))
        - V 2 * ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by
      linear_combination hR1 - V 0 * hlt_103 - η * (V 0 + V 1 + V 2) * hs]
    refine Valuation.map_sub_lt w (valuation_two_mul_lt w h2 ?_ h_loc_8214) ?_
    · rw [map_mul]
      calc w η * w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ w η * (N * N) :=
            mul_le_mul_of_nonneg_left hQ zero_le
        _ = N * ε := by rw [← mul_assoc, h_loc_17195, mul_comm]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left h_lt_23 lie_103
  have has_deriv_at_linear_mul_difference : w (P 2 - η * (V 2 + V 3)) < ε := by
    rw [show P 2 - η * (V 2 + V 3) = (P 1 - η * (V 1 + V 3)) +
      ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by ring]
    exact Valuation.map_add_lt w exists_normalized_moment_derivative h_lt_23
  have hd : ∀ k, w (P k - η * (V k + V 3)) < ε := by
    intro k
    fin_cases k
    · show w (P 0 - η * (V 0 + V 3)) < ε
      rw [← hlt_103, sub_self, map_zero]; exact hε0
    · exact exists_normalized_moment_derivative
    · exact has_deriv_at_linear_mul_difference
    · show w (P 3 - η * (V 3 + V 3)) < ε
      rw [h_loc_4302, zero_sub, Valuation.map_neg, ← two_mul, mul_left_comm]
      exact h_le_6341 _ (hV 3)
  have hsum : ∀ k l, k ≠ l → w (V k + V l) = N := by
    have hlo_156 : w (V 1 + V 0) = N := by rw [add_comm]; exact hei_103
    have h_le_6587 : w (V 2 + V 0) = N := by rw [add_comm]; exact h_ne_143
    have h_le_6153 : w (V 3 + V 0) = N := by rw [add_comm]; exact h_loc_5483
    have h21 : w (V 2 + V 1) = N := by rw [add_comm]; exact h12
    have h31 : w (V 3 + V 1) = N := by rw [add_comm]; exact h13
    have h32 : w (V 3 + V 2) = N := by rw [add_comm]; exact h23
    intro k l exists_compatible_local_transform
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl exists_compatible_local_transform | assumption
  intro k l exists_compatible_local_transform
  refine ⟨hsum k l exists_compatible_local_transform, ?_⟩
  rw [map_mul, hsum k l exists_compatible_local_transform, h_loc_17195]
  rw [show (P k - P l) - η * (V k + V l) = (P k - η * (V k + V 3)) - (P l - η * (V l + V 3))
    - 2 * (η * V l) by ring]
  exact Valuation.map_sub_lt w (Valuation.map_sub_lt w (hd k) (hd l)) (h_le_6341 _ (hV l))

theorem log_deriv_div_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz_div, smul_eq_mul]
  field_simp

theorem quad_sup_eq_of_constant {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ)
    (wed_100 : ∀ i, w (v i) = N) : n746359 w v = N := by
  simp only [n746359, wed_100]; exact Finset.sup_const Finset.univ_nonempty N

theorem pair_weight_eq_log_deriv_pow_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (wed_100 : ∀ i, w (v i) = N)
    (i j : Fin 4) : pp D w v i j = w (exists_integral_adjoint_separator D (v i / v j)) ^ 7 := by
  rw [pp, quad_sup_eq_of_constant w v N wed_100, map_mul, map_mul, wed_100, wed_100, Valuation.map_pow, sq,
    mul_div_cancel_left₀ _ (mul_ne_zero hN hN)]

theorem jacobian_eq_automorphy_value {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0)
    (wed_100 : ∀ i, w (v i) = N) : jacobian_matrix_identity D w δ v = w (sec_103 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  rw [jacobian_matrix_identity, quad_sup_eq_of_constant w v N wed_100, map_mul, map_prod, Valuation.map_pow]
  simp only [wed_100, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hN)

theorem pow_seven_le_max {ε a b : Γ} (h : ε ≤ max a b) : ε ^ 7 ≤ max (a ^ 7) (b ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 7)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 7)

theorem two_mul_sq_lt_sq {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {M g : Γ}
    (hM : M ≤ g) (hg : g ≠ 0) : w 2 * M ^ 2 < g ^ 2 :=
  calc w 2 * M ^ 2 ≤ w 2 * g ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hM 2) zero_le
    _ < g ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hg)) h2

theorem complementary_pair_bound {ε : Γ} (W : Fin 4 → Fin 4 → Γ) (hlo_156 : W 1 0 = W 0 1)
    (h_le_6587 : W 2 0 = W 0 2) (h_le_6153 : W 3 0 = W 0 3) (h21 : W 2 1 = W 1 2) (h31 : W 3 1 = W 1 3)
    (h32 : W 3 2 = W 2 3) (t0 : ε ≤ W 0 1 ∨ ε ≤ W 2 3) (t1 : ε ≤ W 0 2 ∨ ε ≤ W 1 3)
    (t2 : ε ≤ W 0 3 ∨ ε ≤ W 1 2) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (eventually_det_norm_controls_sum : a ≠ d)
    (hbc : b ≠ c) (noe_100 : b ≠ d) (hcd : c ≠ d) : ε ≤ W a b ∨ ε ≤ W c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (try simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq,
      not_true_eq_false, hlo_156, h_le_6587, h_le_6153, h21, h31, h32] at *) <;> tauto

theorem local_pair_estimate_1 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q)
    (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (h_loc_12449 : ∀ k, w (u k) = N)
    (hmax : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ ε)
    (h_loc_15441 : ∀ i j, i ≠ 3 → j ≠ 3 → w (sec_103 D δ (u i / u 3) (u j / u 3)) ≤ ε)
    (h_loc_12741 : ∀ σ : Perm (Fin 4), w (transfer_derivation_bounds D δ q (u ∘ σ)) < ε ^ 2) (σ : Perm (Fin 4))
    (h_mem_1640 : σ 3 = 3) (hσ2 : w (exists_integral_adjoint_separator D (u (σ 2) / u 3)) = ε) :
    w (exists_integral_adjoint_separator D (u (σ 0) / u (σ 1)) + exists_integral_adjoint_separator D (u (σ 2) / u 3)) < ε := by
  have wed_100 : ∀ i, w ((u ∘ σ) i) = N := fun i => h_loc_12449 _
  have hme_100 : Com_101 D (u ∘ σ) := by
    refine ⟨(Equiv.sum_comp σ u).trans hu.eq, fun i => hu.ne _,
      fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
  have hK := (hL.1.2.2.1 K F D (u ∘ σ) hme_100 w δ q h2 hA hF
    (by rw [quad_sup_eq_of_constant w _ N wed_100]; exact wed_100 3)).2
  have eva_108 : ∀ x : Fin 4, x ≠ 3 → σ x ≠ 3 := fun x hx h =>
    hx (σ.injective (h.trans h_mem_1640.symm))
  have hs1 : size D w δ ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, h_mem_1640]
    exact max_le (h_loc_15441 _ _ (eva_108 1 (by decide)) (eva_108 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hs0 : size D w δ ((u ∘ σ) 0 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, h_mem_1640]
    exact max_le (h_loc_15441 _ _ (eva_108 0 (by decide)) (eva_108 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hK2 := lt_of_le_of_lt hK (two_mul_sq_lt_sq w h2 (max_le (max_le
    (by rw [wed_100]; exact mul_le_mul_of_nonneg_left hs1 zero_le)
    (by rw [wed_100]; exact mul_le_mul_of_nonneg_left hs0 zero_le))
    (by rw [map_mul, wed_100]; exact mul_le_mul_of_nonneg_left (hmax _ _) zero_le))
    (mul_ne_zero hN hε))
  have hA' : w (transfer_derivation_bounds D δ q (u ∘ σ)) < ε ^ 2 := h_loc_12741 σ
  have hB' : w (transfer_derivation_bounds D δ q ((u ∘ σ) ∘ swap 0 1)) < ε ^ 2 := by
    have e : (u ∘ σ) ∘ swap 0 1 = u ∘ ⇑(σ * swap (0 : Fin 4) 1 : Perm (Fin 4)) := by
      rw [Perm.coe_mul]; rfl
    rw [e]; exact h_loc_12741 _
  have hsq : ∀ (x : F) (y : F), w x = N → w y < ε ^ 2 → w (x ^ 2 * y) < (N * ε) ^ 2 :=
    fun x y hx hy => by
      rw [map_mul, Valuation.map_pow, hx, mul_pow]
      exact mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr (pow_ne_zero 2 hN))
  have hlt := Valuation.map_sub_lt w (Valuation.map_add_lt w (hsq _ _ (wed_100 1) hA')
    (hsq _ _ (wed_100 0) hB')) hK2
  rw [sub_sub_cancel] at hlt
  have hom : w (exists_integral_adjoint_separator D ((u ∘ σ) 2 / (u ∘ σ) 3)) = ε := by
    simp only [Function.comp_apply, h_mem_1640]; exact hσ2
  have hg : recursive_weight_bound D (u ∘ σ) = exists_integral_adjoint_separator D (u (σ 0) / u (σ 1)) + exists_integral_adjoint_separator D (u (σ 2) / u 3) := by
    simp only [recursive_weight_bound, Function.comp_apply, h_mem_1640]
  rw [map_mul, map_mul, map_mul, wed_100, wed_100, hom, hg,
    show (N * ε) ^ 2 = N * N * ε * ε by rw [mul_pow, sq, sq, ← mul_assoc]] at hlt
  exact lt_of_mul_lt_mul_left_1 hlt

theorem local_jacobian_estimate (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (hw : ∀ g, sum_109 (w g) = 0)
    (h_le_2504 : wit_100 D w δ q u) (int_109 : ¬ exists_transformed_value_lt_threshold D w u) (hO : ¬ pair_sum_valuation_lt_threshold w u)
    (blo_104 : ∀ k, jacobian_matrix_identity D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (h_loc_12449 : ∀ k, w (u k) = n746359 w u) :
    ∃ η, ValuativeRankOneBounds D w u η := by
  set N := n746359 w u with h_loc_22791
  have hN : N ≠ 0 := by rw [← h_loc_12449 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have lie_103 : 0 < N := zero_lt_iff.mpr hN
  have integral_adjoint_separator_div_2 : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j) := fun i j =>
    log_deriv_div_5 D (hu.ne i) (hu.ne j)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => w (exists_integral_adjoint_separator D (u i / u 3))) Finset.univ_nonempty
  set ε := w (exists_integral_adjoint_separator D (u m / u 3)) with h_arg_3884
  have hmax : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ ε := by
    intro i j
    rw [show exists_integral_adjoint_separator D (u i / u j) = exists_integral_adjoint_separator D (u i / u 3) - exists_integral_adjoint_separator D (u j / u 3) by
      rw [integral_adjoint_separator_div_2, integral_adjoint_separator_div_2, integral_adjoint_separator_div_2]; ring]
    exact Valuation.map_sub_le w (hm i (Finset.mem_univ _)) (hm j (Finset.mem_univ _))
  have h_loc_8438 : ∀ σ : Perm (Fin 4), ∀ i, w ((u ∘ σ) i) = N := fun σ i => h_loc_12449 _
  have hpp : ∀ v : Fin 4 → F, (∀ i, w (v i) = N) →
      ∀ i j, pp D w v i j = w (exists_integral_adjoint_separator D (v i / v j)) ^ 7 :=
    fun v wed_100 => pair_weight_eq_log_deriv_pow_1 D w v N hN wed_100
  have h_loc_4395 : ∀ σ : Perm (Fin 4), f670928 D w (u ∘ σ) ≤ ε ^ 7 := fun σ =>
    Finset.sup_le fun c _ => by
      rw [hpp _ (h_loc_8438 σ)]; exact pow_le_pow_left₀ zero_le (hmax _ _) 7
  have hep : f670928 D w u = ε ^ 7 := by
    apply le_antisymm (h_loc_4395 1)
    rw [h_arg_3884, ← hpp u h_loc_12449 m 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (m, 3))
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D w δ u = (ε ^ 7) ^ 14 := by
    unfold arithmetic_compatibility_of_three_comparisons; rw [dif_neg int_109, max_eq_left (Finset.sup_le fun k _ => blo_104 k), hep]
  have hε : ε ≠ 0 := by
    intro h
    have := (hL.2.1 K F D u hu w δ q h2 hA hF).1
    rw [h_loc_4634, h] at this; simp at this
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have h_loc_12630 : ∀ i : Fin 3, ε ≤ max (w (exists_integral_adjoint_separator D (u (swap 1 i.succ 0) / u (swap 1 i.succ 1))))
      (w (exists_integral_adjoint_separator D (u (swap 1 i.succ 2) / u (swap 1 i.succ 3)))) := by
    intro i
    have h := not_lt.mp fun h => int_109 ⟨i, h⟩
    have wed_100 : ∀ j, w (mul_eq_map_inv_of_inv_eq i u j) = N := fun j => h_loc_12449 _
    rw [o153732, hpp _ wed_100, hpp _ wed_100, hep] at h
    by_contra hc
    push Not at hc
    have := max_lt
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hc) zero_le (by norm_num : 7 ≠ 0))
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hc) zero_le (by norm_num : 7 ≠ 0))
    exact absurd h (not_le.mpr this)
  have hlo_119 : ∀ a b, w (exists_integral_adjoint_separator D (u a / u b)) = w (exists_integral_adjoint_separator D (u b / u a)) := fun a b => by
    rw [integral_adjoint_separator_div_2, integral_adjoint_separator_div_2, Valuation.map_sub_swap]
  have h_loc_7794 : ∀ (i : Fin 3) (a b c d : Fin 4), swap 1 i.succ 0 = a → swap 1 i.succ 1 = b →
      swap 1 i.succ 2 = c → swap 1 i.succ 3 = d →
      ε ≤ w (exists_integral_adjoint_separator D (u a / u b)) ∨ ε ≤ w (exists_integral_adjoint_separator D (u c / u d)) := by
    intro i a b c d ha hb hc hd
    have := h_loc_12630 i
    rw [ha, hb, hc, hd] at this
    exact le_max_iff.mp this
  have h_loc_7251 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (exists_integral_adjoint_separator D (u a / u b))) (w (exists_integral_adjoint_separator D (u c / u d))) := fun a b c d h1 h2 h3 h4 h5 abv_100 =>
    le_max_iff.mpr (complementary_pair_bound (fun a b => w (exists_integral_adjoint_separator D (u a / u b))) (hlo_119 1 0) (hlo_119 2 0)
      (hlo_119 3 0) (hlo_119 2 1) (hlo_119 3 1) (hlo_119 3 2) (h_loc_7794 0 0 1 2 3 (by decide) (by decide)
        (by decide) (by decide))
      (h_loc_7794 1 0 2 1 3 (by decide) (by decide) (by decide) (by decide))
      (by
        have h := h_loc_7794 2 0 3 2 1 (by decide) (by decide) (by decide) (by decide)
        rwa [hlo_119 2 1] at h)
      a b c d h1 h2 h3 h4 h5 abv_100)
  have h_loc_19040 : ∀ σ : Perm (Fin 4), ∀ i : Fin 3, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i (u ∘ σ)) := by
    intro σ i log_size_le
    have wed_100 : ∀ j, w (mul_eq_map_inv_of_inv_eq i (u ∘ σ) j) = N := fun j => h_loc_12449 _
    have h1 := log_size_le.1
    rw [o153732, hpp _ wed_100, hpp _ wed_100] at h1
    have h2' : f670928 D w (mul_eq_map_inv_of_inv_eq i (u ∘ σ)) ≤ ε ^ 7 := h_loc_4395 ((swap 1 i.succ).trans σ)
    set π : Perm (Fin 4) := (swap 1 i.succ).trans σ with hπ
    have hp := h_loc_7251 (π 0) (π 1) (π 2) (π 3) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
    exact absurd (h1.trans_le h2') (not_lt.mpr (pow_seven_le_max hp))
  have h_loc_12741 : ∀ σ : Perm (Fin 4), w (transfer_derivation_bounds D δ q (u ∘ σ)) < ε ^ 2 := by
    intro σ
    have hei_109 := h_le_2504 σ (transfer_derivation_bounds D δ q (u ∘ σ) / (u ∘ σ) 0)
      (Or.inr ⟨h_loc_19040 σ, Or.inl ⟨by rw [quad_sup_eq_of_constant w _ N (h_loc_8438 σ)]; exact h_loc_8438 σ 0, rfl⟩⟩)
    have hx : w ((∏ i, (u ∘ σ) i) ^ 2 * (transfer_derivation_bounds D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0)
        = w (transfer_derivation_bounds D δ q (u ∘ σ)) ^ 7 := by
      rw [map_div₀, map_mul, Valuation.map_pow, Valuation.map_pow, map_prod, map_div₀]
      simp only [h_loc_8438 σ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    have e1 : (w (transfer_derivation_bounds D δ q (u ∘ σ)) ^ 7) ^ 7 = w (transfer_derivation_bounds D δ q (u ∘ σ)) ^ 49 := by
      rw [← pow_mul]
    have e2 : (ε ^ 7) ^ 14 = (ε ^ 2) ^ 49 := by rw [← pow_mul, ← pow_mul]
    rw [h_loc_4634, exists_fixed_tripotent_of_idempotent, hx, e1, e2] at hei_109
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hei_109
  have h_loc_17043 : ∀ k, w (sec_103 D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ ε := by
    intro k
    have h := blo_104 k
    rw [jacobian_eq_automorphy_value D w δ (u ∘ swap 0 k) N hN (fun i => h_loc_12449 _), hep] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have h_loc_10841 : ∀ g h, sec_103 D δ h g = - sec_103 D δ g h := by
    intro g h; simp only [sec_103, symbol]; ring
  have h_loc_15441 : ∀ i j, i ≠ 3 → j ≠ 3 → w (sec_103 D δ (u i / u 3) (u j / u 3)) ≤ ε := by
    have a0 : w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ≤ ε := h_loc_17043 0 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a1 : w (sec_103 D δ (u 0 / u 3) (u 2 / u 3)) ≤ ε := h_loc_17043 1 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a2 : w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ≤ ε := h_loc_17043 2 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have exi_122 : w (sec_103 D δ (u 2 / u 3) (u 1 / u 3)) ≤ ε := by rwa [h_loc_10841, Valuation.map_neg]
    have evr_100 : w (sec_103 D δ (u 2 / u 3) (u 0 / u 3)) ≤ ε := by rwa [h_loc_10841, Valuation.map_neg]
    have blm_100 : w (sec_103 D δ (u 0 / u 3) (u 1 / u 3)) ≤ ε := by rwa [h_loc_10841, Valuation.map_neg]
    have hd : ∀ g, w (sec_103 D δ g g) ≤ ε := fun g => by simp [sec_103, symbol]
    have d0 := hd (u 0 / u 3)
    have d1 := hd (u 1 / u 3)
    have d2 := hd (u 2 / u 3)
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first | assumption | (simp at hi; done) | (simp at hj; done)
  have length_condition := local_pair_estimate_1 hL D u hu w δ q h2 hA hF N ε hN hε h_loc_12449 hmax h_loc_15441 h_loc_12741
  have thr_100 : m ≠ 3 := by
    rintro rfl; apply hε; rw [h_arg_3884, div_self (hu.ne 3)]; simp [exists_integral_adjoint_separator]
  obtain ⟨τ, h_loc_9253, h_le_4907, h_mem_1613⟩ : ∃ τ : Perm (Fin 4), τ 3 = 3 ∧ τ 0 = m ∧ ∀ x, τ (τ x) = x :=
    ⟨swap 0 m, swap_apply_of_ne_of_ne (by decide) (Ne.symm thr_100), swap_apply_left 0 m,
      swap_apply_self 0 m⟩
  have h_loc_5381 : ∀ i, w ((u ∘ τ) i) = N := fun i => h_loc_12449 _
  have hs : (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    rw [← Fin.sum_univ_four]; exact (Equiv.sum_comp τ u).trans hu.eq
  have h_loc_6280 : ∀ k, exists_integral_adjoint_separator D ((u ∘ τ) k / (u ∘ τ) 3) = exists_integral_adjoint_separator D ((u ∘ τ) k) - exists_integral_adjoint_separator D ((u ∘ τ) 3) :=
    fun k => integral_adjoint_separator_div_2 (τ k) (τ 3)
  have h_loc_4302 : exists_integral_adjoint_separator D ((u ∘ τ) 3 / (u ∘ τ) 3) = 0 := by rw [h_loc_6280, sub_self]
  have hR1 : (u ∘ τ) 0 * exists_integral_adjoint_separator D ((u ∘ τ) 0 / (u ∘ τ) 3) + (u ∘ τ) 1 * exists_integral_adjoint_separator D ((u ∘ τ) 1 / (u ∘ τ) 3)
      + (u ∘ τ) 2 * exists_integral_adjoint_separator D ((u ∘ τ) 2 / (u ∘ τ) 3) = 0 := by
    have h_loc_19596 : ∀ k, (u ∘ τ) k * exists_integral_adjoint_separator D ((u ∘ τ) k) = D ((u ∘ τ) k) := fun k => by
      rw [exists_integral_adjoint_separator, mul_div_cancel₀ _ (show (u ∘ τ) k ≠ 0 from hu.ne _)]
    have hD : D ((u ∘ τ) 0) + D ((u ∘ τ) 1) + D ((u ∘ τ) 2) + D ((u ∘ τ) 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    rw [h_loc_6280, h_loc_6280, h_loc_6280]
    linear_combination h_loc_19596 0 + h_loc_19596 1 + h_loc_19596 2 + hD - exists_integral_adjoint_separator D ((u ∘ τ) 3) * hs + h_loc_19596 3
  have hp0 : w (exists_integral_adjoint_separator D ((u ∘ τ) 0 / (u ∘ τ) 3)) = ε := by
    simp only [Function.comp_apply, h_le_4907, h_loc_9253]
    exact h_arg_3884.symm
  have h_le_389 : w (exists_integral_adjoint_separator D ((u ∘ τ) 1 / (u ∘ τ) 3) - exists_integral_adjoint_separator D ((u ∘ τ) 2 / (u ∘ τ) 3)
      + exists_integral_adjoint_separator D ((u ∘ τ) 0 / (u ∘ τ) 3)) < ε := by
    have family_projection_1 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 0 = 1 := by decide
    have h_loc_7310 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 1 = 2 := by decide
    have rho_eq_of_mem_level_two : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 2 = 0 := by decide
    have h_loc_2488 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 3 = 3 := by decide
    have h := length_condition (τ * (swap 0 1 * swap 1 2)) (by rw [Perm.mul_apply, h_loc_2488, h_loc_9253])
      (by rw [Perm.mul_apply, rho_eq_of_mem_level_two, h_le_4907])
    simp only [Perm.mul_apply, family_projection_1, h_loc_7310, rho_eq_of_mem_level_two, h_le_4907] at h
    have e : exists_integral_adjoint_separator D ((u ∘ τ) 1 / (u ∘ τ) 3) - exists_integral_adjoint_separator D ((u ∘ τ) 2 / (u ∘ τ) 3)
        + exists_integral_adjoint_separator D ((u ∘ τ) 0 / (u ∘ τ) 3) = exists_integral_adjoint_separator D (u (τ 1) / u (τ 2)) + exists_integral_adjoint_separator D (u m / u 3) := by
      simp only [Function.comp_apply, h_le_4907, h_loc_9253, integral_adjoint_separator_div_2]; ring
    rw [e]; exact h
  have hZ' : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (exists_integral_adjoint_separator D ((u ∘ τ) a / (u ∘ τ) 3) - exists_integral_adjoint_separator D ((u ∘ τ) b / (u ∘ τ) 3)))
        (w (exists_integral_adjoint_separator D ((u ∘ τ) c / (u ∘ τ) 3) - exists_integral_adjoint_separator D ((u ∘ τ) d / (u ∘ τ) 3))) := by
    intro a b c d h1 h2 h3 h4 h5 abv_100
    have := h_loc_7251 (τ a) (τ b) (τ c) (τ d) (τ.injective.ne h1) (τ.injective.ne h2)
      (τ.injective.ne h3) (τ.injective.ne h4) (τ.injective.ne h5) (τ.injective.ne abv_100)
    simp only [Function.comp_apply, integral_adjoint_separator_div_2] at this ⊢
    simpa only [sub_sub_sub_cancel_right] using this
  have h_loc_12522 : ∃ i j, ¬ w ((u ∘ τ) i + (u ∘ τ) j) < N := by
    by_contra hc
    push Not at hc
    apply hO
    intro i j
    have := hc (τ i) (τ j)
    simpa only [Function.comp_apply, h_mem_1613] using this
  obtain ⟨η, hη⟩ := weighted_sum_relation w h2 (u ∘ τ) (fun k => exists_integral_adjoint_separator D ((u ∘ τ) k / (u ∘ τ) 3)) N ε
    hN hε h_loc_5381 hs h_loc_4302 hR1 hp0 (fun i => hmax _ _) h_le_389
    (hZ' 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hZ' 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h_loc_12522
  refine ⟨η, ?_⟩
  unfold ValuativeRankOneBounds
  refine ⟨fun k hk => ?_, fun k l exists_compatible_local_transform _ _ => ?_, fun k l _ h => ?_⟩
  · have := (hη (τ 0) (τ k) (τ.injective.ne (Ne.symm hk))).1
    simpa only [Function.comp_apply, h_mem_1613] using this
  · have := (hη (τ k) (τ l) (τ.injective.ne exists_compatible_local_transform)).2
    simp only [Function.comp_apply, h_mem_1613] at this
    rwa [integral_adjoint_separator_div_2 k, integral_adjoint_separator_div_2 l, sub_sub_sub_cancel_right, ← integral_adjoint_separator_div_2 k l] at this
  · exfalso
    rcases h with h | h <;> exact absurd (h_loc_12449 _) (ne_of_lt h)

theorem pp_comm_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (k l : Fin 4) : pp D w u k l = pp D w u l k := by
  have h : exists_integral_adjoint_separator D (u l / u k) = -exists_integral_adjoint_separator D (u k / u l) := by
    have hk := hu k
    have hl := hu l
    simp only [exists_integral_adjoint_separator, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring
  rw [pp, pp, h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u k) (u l)]

theorem valuation_pair_sum_eq_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (a : Fin 4) (h_loc_12449 : ∀ k, k ≠ a → w (u k) = n746359 w u)
    (ha : w (u a) < n746359 w u) (k : Fin 4) (hk : k ≠ 0) : w (u 0 + u k) = n746359 w u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have key : ∀ x y, w x < n746359 w u → w y = n746359 w u → w (x + y) = n746359 w u := fun x y hx hy =>
    (w.map_add_eq_of_lt_right (hy ▸ hx)).trans hy
  have commutator_of_weight_vector : ∀ x y z, x = -(y + z) → w y < n746359 w u → w z = n746359 w u → w x = n746359 w u := by
    intro x y z h hy hz
    rw [h, Valuation.map_neg]
    exact key y z hy hz
  have h_lt_978 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h_lt_978 k with rfl | rfl | rfl | rfl <;> rcases h_lt_978 a with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hk
    | exact key _ _ ha (h_loc_12449 _ (by decide))
    | (rw [add_comm]; exact key _ _ ha (h_loc_12449 _ (by decide)))
    | exact commutator_of_weight_vector _ _ (u 3) (by linear_combination h4) ha (h_loc_12449 3 (by decide))
    | exact commutator_of_weight_vector _ _ (u 2) (by linear_combination h4) ha (h_loc_12449 2 (by decide))
    | exact commutator_of_weight_vector _ _ (u 1) (by linear_combination h4) ha (h_loc_12449 1 (by decide))

theorem small_coordinates_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (h2 : w 2 < 1) (x : Fin 4 → F) (N : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (eva_108 : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) = N) (h2' : w (x 2) = N) (h3 : w (x 3) = N)
    (hM : exists_integral_adjoint_separator D (x 1 / x 2) ≠ 0)
    (hp : w (x 0 * exists_integral_adjoint_separator D (x 0 / x 3)) < N * w (exists_integral_adjoint_separator D (x 1 / x 2))) :
    ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      w (exists_integral_adjoint_separator D (x i / x j) - exists_integral_adjoint_separator D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) <
        w (exists_integral_adjoint_separator D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) := by
  set f : Fin 4 → F := fun i => D (x i) / x i with h_arg_5757
  have hom : ∀ i j, exists_integral_adjoint_separator D (x i / x j) = f i - f j := by
    intro i j
    have hi := eva_108 i
    have hj := eva_108 j
    simp only [exists_integral_adjoint_separator, h_arg_5757, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [h_arg_5757]
    field_simp [eva_108 i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : N ≠ 0 := by
    rw [← h1]
    simpa using eva_108 1
  have h_le_1119 : 0 < N := pos_iff_ne_zero.mpr hN
  simp only [hom] at hM hp
  have h_lt_1269 : 0 < w (f 1 - f 2) := pos_iff_ne_zero.mpr (by simpa using hM)
  have hNM : 0 < N * w (f 1 - f 2) := mul_pos h_le_1119 h_lt_1269
  have h_lt_933 : ∀ g, w g ≤ N * w (f 1 - f 2) → w (2 * g) < N * w (f 1 - f 2) := by
    intro g hg
    rw [map_mul]
    calc w 2 * w g ≤ w 2 * (N * w (f 1 - f 2)) := by gcongr
      _ < 1 * (N * w (f 1 - f 2)) := mul_lt_mul_of_pos_right h2 hNM
      _ = _ := one_mul _
  have hsum : ∀ y z, w y = N → w z < N → w (y + z) = N := fun y z hy hz =>
    (w.map_add_eq_of_lt_left (hy ▸ hz)).trans hy
  have hs : ∀ i j y z, x i + x j = -(y + z) → w y = N → w z < N → w (x i + x j) = N := by
    intro i j y z h hy hz
    rw [h, Valuation.map_neg]
    exact hsum y z hy hz
  have h12 : w (x 1 + x 2) = N := hs 1 2 (x 3) (x 0) (by linear_combination hx) h3 h0
  have h13 : w (x 1 + x 3) = N := hs 1 3 (x 2) (x 0) (by linear_combination hx) h2' h0
  have h23 : w (x 2 + x 3) = N := hs 2 3 (x 1) (x 0) (by linear_combination hx) h1 h0
  have h_le_3098 : x 1 + x 2 ≠ 0 := by
    intro h
    rw [h, map_zero] at h12
    exact hN h12.symm
  have modular_matrix_condition_of_polynomial_condition : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a - b) < N * w (f 1 - f 2) := fun a b ha hb => by
    rw [sub_eq_add_neg]
    exact w.map_add_lt ha (by rwa [Valuation.map_neg])
  have h_lt_1212 : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a + b) < N * w (f 1 - f 2) := fun a b ha hb => w.map_add_lt ha hb
  have hA : w (x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) < N * w (f 1 - f 2) := by
    refine modular_matrix_condition_of_polynomial_condition _ _ ?_ hp
    rw [map_mul]
    exact mul_lt_mul_of_pos_right h0 h_lt_1269
  have hle : ∀ y, w y = N → w ((f 1 - f 2) * y) ≤ N * w (f 1 - f 2) := fun y hy => by
    rw [map_mul, hy, mul_comm]
  have h_loc_10168 : w (x 2 * (f 1 - f 2)) ≤ N * w (f 1 - f 2) := by
    rw [mul_comm]
    exact hle _ h2'
  have key : ∀ i j, w (x i + x j) = N → ∀ E, (f i - f j) * (x 1 + x 2) -
      (f 1 - f 2) * (x i + x j) = E → w E < N * w (f 1 - f 2) →
      w (f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j)) <
        w ((f 1 - f 2) / (x 1 + x 2) * (x i + x j)) := by
    intro i j hij E hE h_loc_1938
    have hT : f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j) = E / (x 1 + x 2) := by
      rw [← hE]
      field_simp
    rw [hT, map_div₀, map_mul, map_div₀, h12, hij, div_mul_cancel₀ _ hN, div_lt_iff₀ h_le_1119,
      mul_comm]
    exact h_loc_1938
  have hc : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j hi hj hij
  simp only [hom]
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij | skip
  ·
    refine key 1 2 h12 0 (by ring) ?_
    rw [map_zero]
    exact hNM
  ·
    refine key 1 3 h13 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx)
      (h_lt_1212 _ _ hA (h_lt_933 _ h_loc_10168))
  ·
    have e : x 2 + x 1 = x 1 + x 2 := add_comm _ _
    refine key 2 1 (e ▸ h12) (-(2 * ((f 1 - f 2) * (x 1 + x 2)))) (by ring) ?_
    rw [Valuation.map_neg]
    exact h_lt_933 _ (hle _ h12)
  ·
    exact key 2 3 h23 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx) hA
  ·
    have e : x 3 + x 1 = x 1 + x 3 := add_comm _ _
    refine key 3 1 (e ▸ h13)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3) + 2 * (x 2 * (f 1 - f 2))) -
        2 * ((f 1 - f 2) * (x 1 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine modular_matrix_condition_of_polynomial_condition _ _ ?_ (h_lt_933 _ (hle _ h13))
    rw [Valuation.map_neg]
    exact h_lt_1212 _ _ hA (h_lt_933 _ h_loc_10168)
  ·
    have e : x 3 + x 2 = x 2 + x 3 := add_comm _ _
    refine key 3 2 (e ▸ h23)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) - 2 * ((f 1 - f 2) * (x 2 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine modular_matrix_condition_of_polynomial_condition _ _ ?_ (h_lt_933 _ (hle _ h23))
    rw [Valuation.map_neg]
    exact hA

theorem mul_lt_of_mul_pow_seven_lt {s X N M : Γ} (hs : s < N) (h : s * X ^ 7 < N * M ^ 7) :
    s * X < N * M := by
  by_contra hc
  rw [not_lt] at hc
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have h1 : (N * M) ^ 7 ≤ s ^ 6 * (s * X ^ 7) := by
    calc (N * M) ^ 7 ≤ (s * X) ^ 7 := pow_le_pow_left' hc 7
      _ = s ^ 6 * (s * X ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * X ^ 7) ≤ N ^ 6 * (s * X ^ 7) :=
    mul_le_mul' (pow_le_pow_left' hs.le 6) le_rfl
  have h3 : N ^ 6 * (s * X ^ 7) < N ^ 6 * (N * M ^ 7) := mul_lt_mul_of_pos_left h (pow_pos hN 6)
  have h4 : N ^ 6 * (N * M ^ 7) = (N * M) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
  exact lt_irrefl _ (h4 ▸ h1.trans_lt (h2.trans_lt h3))

theorem eq_one_of_four_distinct : ∀ a b c d x : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → x = a ∨ x = b ∨ x = c ∨ x = d := by
  decide

theorem exists_two_other_indices_1 : ∀ a : Fin 4, ∃ b c : Fin 4, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  decide

theorem exists_fourth_index : ∀ a b c : Fin 4, b ≠ a → c ≠ a → b ≠ c →
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide

theorem pp_self_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (k : Fin 4) :
    pp D w u k k = 0 := by
  simp [pp, exists_integral_adjoint_separator, div_self (hu k)]

theorem single_small_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (h2 : w 2 < 1) (a : Fin 4)
    (h_loc_12449 : ∀ k, k ≠ a → w (u k) = n746359 w u) (ha : w (u a) < n746359 w u)
    (hp : ∀ j, j ≠ a → pp D w u a j < f670928 D w u) :
    ∃ η, ∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
      w (exists_integral_adjoint_separator D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l)) := by
  have eva_108 := hu.ne
  have hN : n746359 w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le ha)
  have h_le_1119 : 0 < n746359 w u := pos_iff_ne_zero.mpr hN
  have hsn : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2).Nonempty := by
    obtain ⟨exi_122, c0, h1, h2, h3⟩ := exists_two_other_indices_1 a
    exact ⟨(exi_122, c0), by simp [h1, h2, h3]⟩
  obtain ⟨⟨b, c⟩, hbc, hmax⟩ := Finset.exists_max_image _
    (fun p : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u p.1 / u p.2))) hsn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbc hmax
  obtain ⟨hba, hca, hbc⟩ := hbc
  obtain ⟨d, hda, hdb, hdc⟩ := exists_fourth_index a b c hba hca hbc
  have hep : 0 < f670928 D w u := by
    obtain ⟨i, j, hij⟩ := hu.mat_109
    have eq_zero_of_vanish_on_rays : exists_integral_adjoint_separator D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (eva_108 i) (eva_108 j))
    have hpp : pp D w u i j ≠ 0 := by
      rw [pp]
      exact div_ne_zero ((w.ne_zero_iff).mpr
        (mul_ne_zero (mul_ne_zero (eva_108 i) (eva_108 j)) (pow_ne_zero 7 eq_zero_of_vanish_on_rays))) (pow_ne_zero 2 hN)
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hij' : f670928 D w u = pp D w u i j := hij
  have hia : i ≠ a := by
    rintro rfl
    by_cases hj : j = i
    · subst hj
      rw [pp_self_of_ne_zero D w u eva_108] at hij'
      exact hep.ne' hij'
    · exact (hp j hj).ne hij'.symm
  have h_ne_28 : j ≠ a := by
    rintro rfl
    rw [pp_comm_3 D w u eva_108] at hij'
    exact (hp i hia).ne hij'.symm
  have hii : i ≠ j := by
    rintro rfl
    rw [pp_self_of_ne_zero D w u eva_108] at hij'
    exact hep.ne' hij'
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (exists_integral_adjoint_separator D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, h_loc_12449 k hk, h_loc_12449 l hl, ← pow_two, mul_div_cancel_left₀ _
      (pow_ne_zero 2 hN)]
  have hle : f670928 D w u ≤ w (exists_integral_adjoint_separator D (u b / u c)) ^ 7 := by
    rw [hij', hfp i j hia h_ne_28]
    exact pow_le_pow_left' (hmax (i, j) ⟨hia, h_ne_28, hii⟩) 7
  have hM : exists_integral_adjoint_separator D (u b / u c) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num)] at hle
    exact hep.ne' (le_antisymm hle zero_le)
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact eq_one_of_four_distinct a b c d x hba hca hda hbc hdb.symm hdc.symm
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hba.symm, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hbc, hdb.symm]), Finset.sum_insert (by simp [hdc.symm]),
      Finset.sum_singleton] at this
    linear_combination this
  have hpd : w (u a * exists_integral_adjoint_separator D (u a / u d)) < n746359 w u * w (exists_integral_adjoint_separator D (u b / u c)) := by
    have h1 := (hp d hda).trans_le hle
    rw [pp, map_mul, map_mul, map_pow, h_loc_12449 d hda, div_lt_iff₀ (pow_pos h_le_1119 2)] at h1
    rw [map_mul]
    refine mul_lt_of_mul_pow_seven_lt ha ?_
    refine (mul_lt_mul_iff_of_pos_right h_le_1119).mp ?_
    calc w (u a) * w (exists_integral_adjoint_separator D (u a / u d)) ^ 7 * n746359 w u
        = w (u a) * n746359 w u * w (exists_integral_adjoint_separator D (u a / u d)) ^ 7 := by
          ac_rfl
      _ < w (exists_integral_adjoint_separator D (u b / u c)) ^ 7 * n746359 w u ^ 2 := h1
      _ = n746359 w u * w (exists_integral_adjoint_separator D (u b / u c)) ^ 7 * n746359 w u := by
          rw [pow_two]
          ac_rfl
  have core := small_coordinates_estimate D w h2 ![u a, u b, u c, u d] (n746359 w u) hsum
    (fun i => by fin_cases i <;> simp [eva_108]) ha (h_loc_12449 b hba) (h_loc_12449 c hca) (h_loc_12449 d hda)
    hM hpd
  refine ⟨exists_integral_adjoint_separator D (u b / u c) / (u b + u c), fun k l exists_compatible_local_transform hk hl => ?_⟩
  have hka : k ≠ a := fun h => (h ▸ ha).ne hk
  have hla : l ≠ a := fun h => (h ▸ ha).ne hl
  rcases eq_one_of_four_distinct a b c d k hba hca hda hbc hdb.symm hdc.symm with hk | hk | hk | hk <;>
    rcases eq_one_of_four_distinct a b c d l hba hca hda hbc hdb.symm hdc.symm with
      hl | hl | hl | hl <;>
    first
    | exact absurd hk hka
    | exact absurd hl hla
    | exact absurd (hk.trans hl.symm) exists_compatible_local_transform
    | (rw [hk, hl]; simpa using core 1 2 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 1 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 2 (by decide) (by decide) (by decide))

theorem mul_pow_seven_lt_of_mul_le {s N Y Z : Γ} (hs : s < N) (int_109 : 0 < s * Z ^ 7)
    (h : N * Y ≤ s * Z) : N * Y ^ 7 < s * Z ^ 7 := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have abv_100 : s ^ 6 < N ^ 6 := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mpr hs
  have h1 : N ^ 6 * (N * Y ^ 7) ≤ s ^ 6 * (s * Z ^ 7) := by
    calc N ^ 6 * (N * Y ^ 7) = (N * Y) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
      _ ≤ (s * Z) ^ 7 := pow_le_pow_left' h 7
      _ = s ^ 6 * (s * Z ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * Z ^ 7) < N ^ 6 * (s * Z ^ 7) := mul_lt_mul_of_pos_right abv_100 int_109
  exact lt_of_mul_lt_mul_left (h1.trans_lt h2) zero_le

theorem two_small_coordinates_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) (N E : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (eva_108 : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) < N) (h2 : w (x 2) = N) (h3 : w (x 3) = N)
    (hE : 0 < E) (hle : ∀ i j, w (x i * x j * exists_integral_adjoint_separator D (x i / x j) ^ 7) ≤ E * N ^ 2) :
    w (x 0 * x 1 * exists_integral_adjoint_separator D (x 0 / x 1) ^ 7) < E * N ^ 2 ∧
      w (x 2 * x 3 * exists_integral_adjoint_separator D (x 2 / x 3) ^ 7) < E * N ^ 2 := by
  set f : Fin 4 → F := fun i => D (x i) / x i with h_arg_5757
  have hom : ∀ i j, exists_integral_adjoint_separator D (x i / x j) = f i - f j := by
    intro i j
    have hi := eva_108 i
    have hj := eva_108 j
    simp only [exists_integral_adjoint_separator, h_arg_5757, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [h_arg_5757]
    field_simp [eva_108 i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : 0 < N := lt_of_le_of_lt zero_le h0
  have h_loc_13491 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hrel : x 3 * (f 3 - f 2) = -(x 0 * (f 0 - f 2) + x 1 * (f 1 - f 2)) := by
    linear_combination hf - f 2 * hx
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ t : Fin 4, w (x t * x 2 * exists_integral_adjoint_separator D (x t / x 2) ^ 7) =
      w (x t) * N * w (f t - f 2) ^ 7 := fun t => by
    rw [hom, map_mul, map_mul, map_pow, h2]
  simp only [hom] at hle ⊢
  constructor
  ·
    have hsub : f 0 - f 1 = (f 0 - f 2) - (f 1 - f 2) := by ring
    have h_le_8669 : w (f 0 - f 1) ≤ max (w (f 0 - f 2)) (w (f 1 - f 2)) := by
      rw [hsub, sub_eq_add_neg]
      refine (w.map_add _ _).trans ?_
      rw [Valuation.map_neg]
    have key : ∀ t s : Fin 4, w (x t) < N → w (x s) < N → w (x 0) * w (x 1) = w (x t) * w (x s) →
        w (f 0 - f 1) ≤ w (f t - f 2) →
        w (x 0 * x 1 * (f 0 - f 1) ^ 7) < E * N ^ 2 := by
      intro t s ht hs he hft
      rw [map_mul, map_mul, map_pow, he]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have : w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · exact absurd h (by simpa using eva_108 t)
          · exact pow_eq_zero_iff (by norm_num) |>.mp h
        have h_loc_23187 : w (f 0 - f 1) = 0 := le_antisymm (hft.trans this.le) zero_le
        rw [h_loc_23187, zero_pow (by norm_num), mul_zero]
        exact h_loc_13491
      calc w (x t) * w (x s) * w (f 0 - f 1) ^ 7 ≤ w (x t) * w (x s) * w (f t - f 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hft 7)
        _ = w (x s) * (w (x t) * w (f t - f 2) ^ 7) := by ac_rfl
        _ < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_right hs (pos_iff_ne_zero.mpr hz)
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (exists_ad_nilpotent_eigenvector_of_row_pairings t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (f 0 - f 2)) (w (f 1 - f 2)) with h | h
    · exact key 1 0 h1 h0 (mul_comm _ _) (h_le_8669.trans (max_le h le_rfl))
    · exact key 0 1 h0 h1 rfl (h_le_8669.trans (max_le le_rfl h))
  ·
    have h_le_8669 : w (x 3 * (f 3 - f 2)) ≤
        max (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) := by
      rw [hrel, Valuation.map_neg]
      exact w.map_add _ _
    have h23 : w (x 2 * x 3 * (f 2 - f 3) ^ 7) = N * (N * w (f 3 - f 2) ^ 7) := by
      rw [map_mul, map_mul, map_pow, h2, h3, ← Valuation.map_neg, neg_sub, mul_assoc]
    have key : ∀ t : Fin 4, w (x t) < N → w (x 3 * (f 3 - f 2)) ≤ w (x t * (f t - f 2)) →
        w (x 2 * x 3 * (f 2 - f 3) ^ 7) < E * N ^ 2 := by
      intro t ht hle'
      rw [map_mul, map_mul, h3] at hle'
      rw [h23]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have hz' : w (x t) * w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · rw [h, zero_mul]
          · rw [pow_eq_zero_iff (by norm_num) |>.mp h, mul_zero]
        have : w (f 3 - f 2) = 0 := by
          rw [hz'] at hle'
          rcases mul_eq_zero.mp (le_antisymm hle' zero_le) with h | h
          · exact absurd h hN.ne'
          · exact h
        rw [this, zero_pow (by norm_num), mul_zero, mul_zero]
        exact h_loc_13491
      have hs := mul_pow_seven_lt_of_mul_le ht (pos_iff_ne_zero.mpr hz) hle'
      calc N * (N * w (f 3 - f 2) ^ 7) < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_left hs hN
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (exists_ad_nilpotent_eigenvector_of_row_pairings t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) with h | h
    · exact key 1 h1 (h_le_8669.trans (max_le h le_rfl))
    · exact key 0 h0 (h_le_8669.trans (max_le le_rfl h))

theorem tuple_max_comp_perm_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun j => w (u j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))

theorem pair_weight_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (x y : Fin 4) :
    pp D w (mul_eq_map_inv_of_inv_eq i u) x y = pp D w u (swap 1 i.succ x) (swap 1 i.succ y) := by
  unfold mul_eq_map_inv_of_inv_eq
  rw [pp, tuple_max_comp_perm_2]
  rfl

theorem pair_sup_pos {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) :
    0 < f670928 D w u := by
  have eva_108 := hu.ne
  have hN : n746359 w u ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [show Finset.univ.sup (fun i => w (u i)) = n746359 w u from rfl, h] at this
    exact (w.ne_zero_iff.mpr (eva_108 0)) (le_antisymm this zero_le)
  obtain ⟨i, j, hij⟩ := hu.mat_109
  have eq_zero_of_vanish_on_rays : exists_integral_adjoint_separator D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (eva_108 i) (eva_108 j))
  have hpp : pp D w u i j ≠ 0 := by
    rw [pp]
    exact div_ne_zero ((w.ne_zero_iff).mpr
      (mul_ne_zero (mul_ne_zero (eva_108 i) (eva_108 j)) (pow_ne_zero 7 eq_zero_of_vanish_on_rays))) (pow_ne_zero 2 hN)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))

theorem exists_complementary_pair_1 : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4, c ≠ a ∧ d ≠ a ∧ c ≠ b ∧
    d ≠ b ∧ c ≠ d := by
  decide

theorem exists_swap_first_pair : ∀ a b c d : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → ∃ i : Fin 3,
      (swap 1 i.succ 0 = a ∧ swap 1 i.succ 1 = b ∨ swap 1 i.succ 0 = b ∧ swap 1 i.succ 1 = a ∨
        swap 1 i.succ 0 = c ∧ swap 1 i.succ 1 = d ∨ swap 1 i.succ 0 = d ∧ swap 1 i.succ 1 = c) ∧
      (swap 1 i.succ 2 = a ∧ swap 1 i.succ 3 = b ∨ swap 1 i.succ 2 = b ∧ swap 1 i.succ 3 = a ∨
        swap 1 i.succ 2 = c ∧ swap 1 i.succ 3 = d ∨ swap 1 i.succ 2 = d ∧ swap 1 i.succ 3 = c) := by
  decide

theorem pair_bound_of_two_small {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (int_109 : ¬ exists_transformed_value_lt_threshold D w u) {a b : Fin 4}
    (hab : a ≠ b) (ha : w (u a) < n746359 w u) (hb : w (u b) < n746359 w u) : False := by
  have eva_108 := hu.ne
  have h_le_1119 : 0 < n746359 w u := lt_of_le_of_lt zero_le ha
  have hle : ∀ k, w (u k) ≤ n746359 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨c, d, hca, hda, hcb, hdb, hcd⟩ := exists_complementary_pair_1 a b hab
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact eq_one_of_four_distinct a b c d x hab.symm hca hda hcb.symm hdb.symm hcd
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hab, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hcb.symm, hdb.symm]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton] at this
    linear_combination this
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hm' : n746359 w u = w (u m) := hm
  have szp_100 : ¬ (w (u c) < n746359 w u ∧ w (u d) < n746359 w u) := by
    rintro ⟨hc, hd⟩
    rcases eq_one_of_four_distinct a b c d m hab.symm hca hda hcb.symm hdb.symm hcd with
      rfl | rfl | rfl | rfl
    · exact ha.ne hm'.symm
    · exact hb.ne hm'.symm
    · exact hc.ne hm'.symm
    · exact hd.ne hm'.symm
  have hc : w (u c) = n746359 w u := by
    refine le_antisymm (hle c) (not_lt.mp fun hc => szp_100 ⟨hc, ?_⟩)
    have e : u d = -(u a + u b + u c) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hc
  have hd : w (u d) = n746359 w u := by
    refine le_antisymm (hle d) (not_lt.mp fun hd => szp_100 ⟨?_, hd⟩)
    have e : u c = -(u a + u b + u d) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hd
  have hep := pair_sup_pos D u hu w
  have h_loc_11634 : ∀ p q : Fin 4, w (u p * u q * exists_integral_adjoint_separator D (u p / u q) ^ 7) ≤ f670928 D w u * n746359 w u ^ 2 :=
    fun p q => (div_le_iff₀ (pow_pos h_le_1119 2)).mp
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (p, q)))
  obtain ⟨hAB, hCD⟩ := two_small_coordinates_estimate D w (u ∘ ![a, b, c, d]) (n746359 w u) (f670928 D w u)
    (by simpa using hsum) (fun i => eva_108 _) (by simpa using ha) (by simpa using hb)
    (by simpa using hc) (by simpa using hd) hep (fun i j => h_loc_11634 _ _)
  have hAB' : pp D w u a b < f670928 D w u := by
    rw [pp, div_lt_iff₀ (pow_pos h_le_1119 2)]
    simpa using hAB
  have h_loc_7359 : pp D w u c d < f670928 D w u := by
    rw [pp, div_lt_iff₀ (pow_pos h_le_1119 2)]
    simpa using hCD
  have hP : ∀ x y : Fin 4, (x = a ∧ y = b ∨ x = b ∧ y = a ∨ x = c ∧ y = d ∨ x = d ∧ y = c) →
      pp D w u x y < f670928 D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hAB'
    · rw [pp_comm_3 D w u eva_108]
      exact hAB'
    · exact h_loc_7359
    · rw [pp_comm_3 D w u eva_108]
      exact h_loc_7359
  obtain ⟨i, hei_103, h23⟩ := exists_swap_first_pair a b c d hab.symm hca hda hcb.symm hdb.symm hcd
  refine int_109 ⟨i, ?_⟩
  show max (pp D w (mul_eq_map_inv_of_inv_eq i u) 0 1) (pp D w (mul_eq_map_inv_of_inv_eq i u) 2 3) < f670928 D w u
  rw [pair_weight_swap, pair_weight_swap]
  exact max_lt (hP _ _ hei_103) (hP _ _ h23)

theorem pair_weight_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) (x y : Fin 4) :
    pp D w (u ∘ ρ) x y = pp D w u (ρ x) (ρ y) := by
  rw [pp, tuple_max_comp_perm_2]
  rfl

theorem pair_value_comp_perm_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    f670928 D w (u ∘ ρ) = f670928 D w u := by
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pair_weight_comp_perm]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [pair_weight_comp_perm] using this

theorem perm_comparison_not_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (int_109 : ¬ exists_transformed_value_lt_threshold D w u) (ρ : Perm (Fin 4)) : ¬ o153732 D w (u ∘ ρ) < f670928 D w u := by
  intro h
  have eva_108 := hu.ne
  have hei_103 : pp D w u (ρ 0) (ρ 1) < f670928 D w u :=
    lt_of_le_of_lt (by rw [← pair_weight_comp_perm]; exact le_max_left _ _) h
  have h23 : pp D w u (ρ 2) (ρ 3) < f670928 D w u :=
    lt_of_le_of_lt (by rw [← pair_weight_comp_perm]; exact le_max_right _ _) h
  have hP : ∀ x y : Fin 4, (x = ρ 0 ∧ y = ρ 1 ∨ x = ρ 1 ∧ y = ρ 0 ∨ x = ρ 2 ∧ y = ρ 3 ∨
      x = ρ 3 ∧ y = ρ 2) → pp D w u x y < f670928 D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hei_103
    · rw [pp_comm_3 D w u eva_108]
      exact hei_103
    · exact h23
    · rw [pp_comm_3 D w u eva_108]
      exact h23
  have hinj : ∀ x y : Fin 4, x ≠ y → ρ x ≠ ρ y := fun x y h => ρ.injective.ne h
  obtain ⟨i, h_ne_zero_1021, h_loc_18508⟩ := exists_swap_first_pair (ρ 0) (ρ 1) (ρ 2) (ρ 3) (hinj 1 0 (by decide))
    (hinj 2 0 (by decide)) (hinj 3 0 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide))
    (hinj 2 3 (by decide))
  refine int_109 ⟨i, ?_⟩
  show max (pp D w (mul_eq_map_inv_of_inv_eq i u) 0 1) (pp D w (mul_eq_map_inv_of_inv_eq i u) 2 3) < f670928 D w u
  rw [pair_weight_swap, pair_weight_swap]
  exact max_lt (hP _ _ h_ne_zero_1021) (hP _ _ h_loc_18508)

theorem valuation_bound_of_swap_jacobians {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (int_109 : ¬ exists_transformed_value_lt_threshold D w u) (blo_104 : ∀ k, jacobian_matrix_identity D w δ (u ∘ swap 0 k) ≤ f670928 D w u) :
    arithmetic_compatibility_of_three_comparisons D w δ u = f670928 D w u ^ 14 := by
  unfold arithmetic_compatibility_of_three_comparisons
  rw [dif_neg int_109, max_eq_left (Finset.sup_le fun k _ => blo_104 k)]

theorem jacobian_comparison_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h_le_2504 : wit_100 D w δ q u) (int_109 : ¬ exists_transformed_value_lt_threshold D w u) (blo_104 : ∀ k, jacobian_matrix_identity D w δ (u ∘ swap 0 k) ≤ f670928 D w u)
    (σ : Perm (Fin 4)) (hσ : w (u (σ 0)) = n746359 w u) :
    w ((∏ i, u i) ^ 2 * transfer_derivation_bounds D δ q (u ∘ σ) ^ 7) < f670928 D w u ^ 2 * n746359 w u ^ 8 := by
  have eva_108 := hu.ne
  have hN : 0 < n746359 w u := by
    rw [← hσ]
    exact pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (eva_108 _))
  have hIs : valuation_constraint D w δ q (u ∘ σ) (transfer_derivation_bounds D δ q (u ∘ σ) / (u ∘ σ) 0) := by
    refine Or.inr ⟨fun i hN' => ?_, Or.inl ⟨by rw [tuple_max_comp_perm_2]; exact hσ, rfl⟩⟩
    have h1 := hN'.1
    have e : mul_eq_map_inv_of_inv_eq i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
    rw [e, pair_value_comp_perm_1] at h1
    exact perm_comparison_not_lt D u hu w int_109 _ h1
  have hl := h_le_2504 σ _ hIs
  rw [valuation_bound_of_swap_jacobians D u w δ int_109 blo_104, exists_fixed_tripotent_of_idempotent, show f670928 D w u ^ 14 = (f670928 D w u ^ 2) ^ 7 by
    rw [← pow_mul]] at hl
  have hl' := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hl
  have height_bound_prod : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [height_bound_prod] at hl'
  have hu0 : w ((u ∘ σ) 0) = n746359 w u := hσ
  have e2 : (∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
      (∏ i, u i) ^ 2 * transfer_derivation_bounds D δ q (u ∘ σ) ^ 7 / (u ∘ σ) 0 ^ 8 := by
    have := eva_108 (σ 0)
    simp only [Function.comp_apply]
    field_simp
  rw [e2, map_div₀, map_pow, hu0, div_lt_iff₀ (pow_pos hN 8)] at hl'
  exact hl'

def differential_triple {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B C : F) : F :=
  δ A / A * exists_integral_adjoint_separator D B - δ B / B * exists_integral_adjoint_separator D A + δ B / B * exists_integral_adjoint_separator D C - δ C / C * exists_integral_adjoint_separator D B +
    δ C / C * exists_integral_adjoint_separator D A - δ A / A * exists_integral_adjoint_separator D C

theorem section_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) (h2 : w 2 ≠ 0)
    {A B C : F} (h_ne_zero_861 : A ≠ 0) (hB0 : B ≠ 0) (analytic_geometry : C ≠ 0) :
    w (sec_103 D δ (A / C) (B / C) - differential_triple D δ A B C / 2) ≤
      max (w (exists_integral_adjoint_separator D (A / C))) (w (exists_integral_adjoint_separator D (B / C))) := by
  have h_le_6587 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, map_zero])
  set decode_assignment := δ A - A / C * δ C - C * δ (A / C) with h_arg_7778
  set E2 := δ B - B / C * δ C - C * δ (B / C) with h_arg_13782
  have number_field_polynomial_4 : w decode_assignment ≤ w 2 * w A := by
    have := hA.mul (A / C) C
    rw [div_mul_cancel₀ A analytic_geometry, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr analytic_geometry)] at this
    simpa [h_arg_7778] using this
  have double_block_equiv_1 : w E2 ≤ w 2 * w B := by
    have := hA.mul (B / C) C
    rw [div_mul_cancel₀ B analytic_geometry, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr analytic_geometry)] at this
    simpa [h_arg_13782] using this
  have local_valuation_transfer_of_variable_family : sec_103 D δ (A / C) (B / C) - differential_triple D δ A B C / 2 =
      (-(decode_assignment / A) * exists_integral_adjoint_separator D (B / C) + E2 / B * exists_integral_adjoint_separator D (A / C)) / 2 := by
    have h_le_1245 : δ (A / C) = (δ A - A / C * δ C - decode_assignment) / C := by
      rw [h_arg_7778]
      field_simp
      ring
    have h_loc_15222 : δ (B / C) = (δ B - B / C * δ C - E2) / C := by
      rw [h_arg_13782]
      field_simp
      ring
    simp only [sec_103, symbol, differential_triple, exists_integral_adjoint_separator, Derivation.leibniz_div, smul_eq_mul, h_le_1245, h_loc_15222]
    field_simp
    ring
  rw [local_valuation_transfer_of_variable_family, map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr h2)]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, map_div₀]
    calc w decode_assignment / w A * w (exists_integral_adjoint_separator D (B / C)) ≤ w 2 * w (exists_integral_adjoint_separator D (B / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr h_ne_zero_861))]
          exact number_field_polynomial_4
      _ ≤ max (w (exists_integral_adjoint_separator D (A / C))) (w (exists_integral_adjoint_separator D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_right _ _
  · rw [map_mul, map_div₀]
    calc w E2 / w B * w (exists_integral_adjoint_separator D (A / C)) ≤ w 2 * w (exists_integral_adjoint_separator D (A / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr hB0))]
          exact double_block_equiv_1
      _ ≤ max (w (exists_integral_adjoint_separator D (A / C))) (w (exists_integral_adjoint_separator D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_left _ _

theorem swap_remaining_cases : ∀ m p a j : Fin 4, p ≠ m → a ≠ m → j ≠ m → p ≠ a → p ≠ j →
    a ≠ j →
    (swap 0 m 1 = p ∧ swap 0 m 2 = a ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = j ∧ swap 0 m 3 = p) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = p ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = p ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = p ∧ swap 0 m 2 = j ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = a ∧ swap 0 m 3 = p) := by
  decide

theorem uniform_pair_bound_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) (h2 : w 2 ≠ 0)
    (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (Ω : Γ) (h_mem_2487 : ∀ x y, w (exists_integral_adjoint_separator D (u x / u y)) ≤ Ω)
    (m p a j : Fin 4) (projection_intertwines_matrix : p ≠ m) (ham : a ≠ m) (hjm : j ≠ m) (hpa : p ≠ a) (hpj : p ≠ j)
    (haj : a ≠ j)
    (hjk : w (sec_103 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω) :
    w (sec_103 D δ (u p / u j) (u a / u j)) ≤ Ω := by
  have h_loc_2946 : ∀ A B C : Fin 4, w (sec_103 D δ (u A / u C) (u B / u C)) ≤ Ω →
      w (differential_triple D δ (u A) (u B) (u C) / 2) ≤ Ω := by
    intro A B C hj
    have hn := section_product_estimate D w δ hA h2 (eva_108 A) (eva_108 B) (eva_108 C)
    have e : differential_triple D δ (u A) (u B) (u C) / 2 = sec_103 D δ (u A / u C) (u B / u C) -
        (sec_103 D δ (u A / u C) (u B / u C) - differential_triple D δ (u A) (u B) (u C) / 2) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le hj (hn.trans (max_le (h_mem_2487 _ _) (h_mem_2487 _ _))))
  have hw : ∀ x : F, w (-x / 2) = w (x / 2) := fun x => by rw [neg_div, Valuation.map_neg]
  have hΦ : w (differential_triple D δ (u p) (u a) (u j) / 2) ≤ Ω := by
    rcases swap_remaining_cases m p a j projection_intertwines_matrix ham hjm hpa hpj haj with
      ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ |
        ⟨h1, h2', h3⟩ <;>
      rw [h1, h2', h3] at hjk <;> have hh := h_loc_2946 _ _ _ hjk
    · exact hh
    · rwa [show differential_triple D δ (u a) (u j) (u p) = differential_triple D δ (u p) (u a) (u j) by
        unfold differential_triple; ring] at hh
    · rwa [show differential_triple D δ (u j) (u p) (u a) = differential_triple D δ (u p) (u a) (u j) by
        unfold differential_triple; ring] at hh
    · rwa [show differential_triple D δ (u a) (u p) (u j) = -differential_triple D δ (u p) (u a) (u j) by
        unfold differential_triple; ring, hw] at hh
    · rwa [show differential_triple D δ (u p) (u j) (u a) = -differential_triple D δ (u p) (u a) (u j) by
        unfold differential_triple; ring, hw] at hh
    · rwa [show differential_triple D δ (u j) (u a) (u p) = -differential_triple D δ (u p) (u a) (u j) by
        unfold differential_triple; ring, hw] at hh
  have hn := section_product_estimate D w δ hA h2 (eva_108 p) (eva_108 a) (eva_108 j)
  have e : sec_103 D δ (u p / u j) (u a / u j) = differential_triple D δ (u p) (u a) (u j) / 2 +
      (sec_103 D δ (u p / u j) (u a / u j) - differential_triple D δ (u p) (u a) (u j) / 2) := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le hΦ (hn.trans (max_le (h_mem_2487 _ _) (h_mem_2487 _ _))))

theorem log_deriv_div_swap_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (h / g) = -exists_integral_adjoint_separator D (g / h) := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem generic_relations_comp_perm_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (σ : Perm (Fin 4)) :
    Com_101 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne _
  off i j h := hu.off _ _ (σ.injective.ne h)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem injective_four_tuple : ∀ k l a j : Fin 4, k ≠ l → k ≠ a → k ≠ j → l ≠ a → l ≠ j → a ≠ j →
    ∀ x y : Fin 4, ![k, l, a, j] x = ![k, l, a, j] y → x = y := by
  intro k l a j h1 h2 h3 h4 h5 abv_100 x y hxy
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at hxy ⊢ <;>
    first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›

theorem valuation_prod_eq_mul_max_cube {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (a : Fin 4)
    (h_loc_12449 : ∀ k, k ≠ a → w (u k) = n746359 w u) : w (∏ i, u i) = w (u a) * n746359 w u ^ 3 := by
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  congr 1
  rw [Finset.prod_congr rfl fun k hk => h_loc_12449 k (Finset.ne_of_mem_erase hk), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

theorem maximal_coordinate_estimate_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (N Ω : Γ)
    (h2 : w 2 < 1) (hN : 0 < N) (h_mem_2487 : 0 < Ω)
    (h0 : w (v 0) = N) (h1 : w (v 1) = N) (h3 : w (v 3) = N)
    (h_le_6274 : w (exists_integral_adjoint_separator D (v 2 / v 3)) = Ω) (h_le_1492 : w (exists_integral_adjoint_separator D (v 0 / v 1)) < Ω)
    (h_le_7805 : w (exists_integral_adjoint_separator D (v 1 / v 3)) ≤ Ω) (h_arg_10632 : w (exists_integral_adjoint_separator D (v 0 / v 3)) ≤ Ω)
    (hj1 : w (sec_103 D δ (v 1 / v 3) (v 2 / v 3)) ≤ Ω) (hj0 : w (sec_103 D δ (v 0 / v 3) (v 2 / v 3)) ≤ Ω)
    (h_le_3732 : w (transfer_derivation_bounds D δ q v) < Ω ^ 2) (log_height_linear_family : w (transfer_derivation_bounds D δ q (v ∘ swap 0 1)) < Ω ^ 2)
    (hK : w (v 1 ^ 2 * transfer_derivation_bounds D δ q v + v 0 ^ 2 * transfer_derivation_bounds D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * exists_integral_adjoint_separator D (v 2 / v 3) * recursive_weight_bound D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * exists_integral_adjoint_separator D (v 2 / v 3))) ^ 2) :
    False := by
  have length_condition : w (recursive_weight_bound D v) = Ω := by
    unfold recursive_weight_bound
    rw [w.map_add_eq_of_lt_right (h_le_1492.trans_eq h_le_6274.symm), h_le_6274]
  have hP : w (v 0 * v 1 * exists_integral_adjoint_separator D (v 2 / v 3) * recursive_weight_bound D v) = (N * Ω) ^ 2 := by
    rw [map_mul, map_mul, map_mul, h0, h1, h_le_6274, length_condition, pow_two]
    ac_rfl
  have hX1 : w (v 1 ^ 2 * transfer_derivation_bounds D δ q v) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h1, mul_pow]
    exact mul_lt_mul_of_pos_left h_le_3732 (pow_pos hN 2)
  have h_loc_24386 : w (v 0 ^ 2 * transfer_derivation_bounds D δ q (v ∘ swap 0 1)) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h0, mul_pow]
    exact mul_lt_mul_of_pos_left log_height_linear_family (pow_pos hN 2)
  have hLHS : w (v 1 ^ 2 * transfer_derivation_bounds D δ q v + v 0 ^ 2 * transfer_derivation_bounds D δ q (v ∘ swap 0 1) -
      v 0 * v 1 * exists_integral_adjoint_separator D (v 2 / v 3) * recursive_weight_bound D v) = (N * Ω) ^ 2 := by
    rw [Valuation.map_sub_eq_of_lt_right _ ((w.map_add_lt hX1 h_loc_24386).trans_eq hP.symm), hP]
  have hs1 : size D w δ (v 1 / v 3) (v 2 / v 3) ≤ Ω := max_le hj1 (max_le h_le_7805 h_le_6274.le)
  have hs0 : size D w δ (v 0 / v 3) (v 2 / v 3) ≤ Ω := max_le hj0 (max_le h_arg_10632 h_le_6274.le)
  have hM : max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * exists_integral_adjoint_separator D (v 2 / v 3))) ≤ N * Ω := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [h1]
      exact mul_le_mul' le_rfl hs1
    · rw [h0]
      exact mul_le_mul' le_rfl hs0
    · rw [map_mul, h3, h_le_6274]
  have hlt : w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * exists_integral_adjoint_separator D (v 2 / v 3))) ^ 2 <
      (N * Ω) ^ 2 :=
    calc _ ≤ w 2 * (N * Ω) ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' hM 2)
      _ < 1 * (N * Ω) ^ 2 := mul_lt_mul_of_pos_right h2 (pow_pos (mul_pos hN h_mem_2487) 2)
      _ = (N * Ω) ^ 2 := one_mul _
  rw [hLHS] at hK
  exact absurd hK (not_le.mpr hlt)

theorem local_maximal_case (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q)
    (h_le_2504 : wit_100 D w δ q u) (int_109 : ¬ exists_transformed_value_lt_threshold D w u)
    (blo_104 : ∀ k, jacobian_matrix_identity D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (a : Fin 4)
    (h_loc_12449 : ∀ k, k ≠ a → w (u k) = n746359 w u) (ha : w (u a) < n746359 w u) (j : Fin 4)
    (hj : j ≠ a) : pp D w u a j < f670928 D w u := by
  have eva_108 := hu.ne
  have hN : 0 < n746359 w u := lt_of_le_of_lt zero_le ha
  have hep := pair_sup_pos D u hu w
  have hua : 0 < w (u a) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (eva_108 a))
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have h_loc_9568 : w 2 ≠ 0 := (w.ne_zero_iff).mpr h_loc_7101
  obtain ⟨valuation_threshold_1, hjs, h_le_7574⟩ := (Finset.univ.filter fun i : Fin 4 => i ≠ a).exists_max_image
    (fun i => w (exists_integral_adjoint_separator D (u a / u i))) ⟨j, by simp [hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjs h_le_7574
  have hmono : ∀ i, i ≠ a → pp D w u a i ≤ pp D w u a valuation_threshold_1 := by
    intro i hi
    rw [pp, pp, div_le_iff₀ (pow_pos hN 2), div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, h_loc_12449 i hi, h_loc_12449 valuation_threshold_1 hjs]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (h_le_7574 i hi) 7)
  refine lt_of_le_of_lt (hmono j hj) ?_
  by_contra hcon
  rw [not_lt] at hcon
  set Ω := w (exists_integral_adjoint_separator D (u a / u valuation_threshold_1)) with h_arg_14319
  have hE : f670928 D w u * n746359 w u ≤ w (u a) * Ω ^ 7 := by
    have h1 := hcon
    rw [pp, le_div_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow, h_loc_12449 valuation_threshold_1 hjs] at h1
    refine le_of_mul_le_mul_right ?_ hN
    calc f670928 D w u * n746359 w u * n746359 w u = f670928 D w u * n746359 w u ^ 2 := by rw [pow_two, mul_assoc]
      _ ≤ w (u a) * n746359 w u * Ω ^ 7 := h1
      _ = w (u a) * Ω ^ 7 * n746359 w u := by ac_rfl
  have h_loc_11690 : 0 < Ω := by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_pow (by norm_num), mul_zero] at hE
    exact (mul_pos hep hN).ne' (le_antisymm hE zero_le)
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (exists_integral_adjoint_separator D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, h_loc_12449 k hk, h_loc_12449 l hl, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  have h_lt_27 : ∀ k l, k ≠ a → l ≠ a → w (exists_integral_adjoint_separator D (u k / u l)) < Ω := by
    intro k l hk hl
    have h1 : w (exists_integral_adjoint_separator D (u k / u l)) ^ 7 * n746359 w u < Ω ^ 7 * n746359 w u := by
      calc w (exists_integral_adjoint_separator D (u k / u l)) ^ 7 * n746359 w u ≤ f670928 D w u * n746359 w u := by
            rw [← hfp k l hk hl]
            exact mul_le_mul' (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
              (Finset.mem_univ (k, l))) le_rfl
        _ ≤ w (u a) * Ω ^ 7 := hE
        _ < n746359 w u * Ω ^ 7 := mul_lt_mul_of_pos_right ha (pow_pos h_loc_11690 7)
        _ = Ω ^ 7 * n746359 w u := mul_comm _ _
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h1 zero_le)
  have h_le_6886 : ∀ x y, w (exists_integral_adjoint_separator D (u x / u y)) ≤ Ω := by
    intro x y
    by_cases hx : x = a
    · by_cases hy : y = a
      · rw [hx, hy]
        simp [exists_integral_adjoint_separator, div_self (eva_108 a)]
      · rw [hx]
        exact h_le_7574 y hy
    · by_cases hy : y = a
      · rw [hy, log_deriv_div_swap_3 D (eva_108 a) (eva_108 x), Valuation.map_neg]
        exact h_le_7574 x hx
      · exact (h_lt_27 x y hx hy).le
  obtain ⟨k, l, hka, hla, hkj, hlj, exists_compatible_local_transform⟩ := exists_complementary_pair_1 a valuation_threshold_1 (Ne.symm hjs)
  have height_bound_prod := valuation_prod_eq_mul_max_cube w u a h_loc_12449
  have h_ne_192 : ∀ m, m ≠ a →
      w (sec_103 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω := by
    intro m hm
    have h1 := blo_104 m
    rw [jacobian_matrix_identity, tuple_max_comp_perm_2, div_le_iff₀ (pow_pos hN 4), map_mul, map_pow,
      show ∏ i, (u ∘ swap 0 m) i = ∏ i, u i from Equiv.prod_comp _ u, height_bound_prod] at h1
    have h2' : w (sec_103 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 *
        (w (u a) * n746359 w u ^ 3) ≤ Ω ^ 7 * (w (u a) * n746359 w u ^ 3) := by
      calc _ = w (u a) * n746359 w u ^ 3 *
            w (sec_103 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 :=
            mul_comm _ _
        _ ≤ f670928 D w u * n746359 w u ^ 4 := h1
        _ = f670928 D w u * n746359 w u * n746359 w u ^ 3 := by rw [pow_succ' _ 3, mul_assoc]
        _ ≤ w (u a) * Ω ^ 7 * n746359 w u ^ 3 := mul_le_mul' hE le_rfl
        _ = Ω ^ 7 * (w (u a) * n746359 w u ^ 3) := by ac_rfl
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (le_of_mul_le_mul_right h2' (mul_pos hua (pow_pos hN 3)))
  have hjl := uniform_pair_bound_1 D w δ hA h_loc_9568 u eva_108 Ω h_le_6886 k l a valuation_threshold_1 exists_compatible_local_transform.symm hka.symm
    hkj.symm hla hlj (Ne.symm hjs) (h_ne_192 k hka)
  have hjk := uniform_pair_bound_1 D w δ hA h_loc_9568 u eva_108 Ω h_le_6886 l k a valuation_threshold_1 exists_compatible_local_transform hla.symm
    hlj.symm hka hkj (Ne.symm hjs) (h_ne_192 l hla)
  have h_loc_13043 : ∀ σ : Perm (Fin 4), w (u (σ 0)) = n746359 w u → w (transfer_derivation_bounds D δ q (u ∘ σ)) < Ω ^ 2 := by
    intro σ hσ
    have h1 := jacobian_comparison_bound D u hu w δ q h_le_2504 int_109 blo_104 σ hσ
    rw [map_mul, map_pow, map_pow, height_bound_prod] at h1
    have h3 : w (transfer_derivation_bounds D δ q (u ∘ σ)) ^ 7 * (w (u a) * n746359 w u ^ 3) ^ 2 <
        (Ω ^ 2) ^ 7 * (w (u a) * n746359 w u ^ 3) ^ 2 := by
      calc _ = (w (u a) * n746359 w u ^ 3) ^ 2 * w (transfer_derivation_bounds D δ q (u ∘ σ)) ^ 7 := mul_comm _ _
        _ < f670928 D w u ^ 2 * n746359 w u ^ 8 := h1
        _ = (f670928 D w u * n746359 w u ^ 4) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w (u a) * Ω ^ 7 * n746359 w u ^ 3) ^ 2 := by
            refine pow_le_pow_left' ?_ 2
            calc f670928 D w u * n746359 w u ^ 4 = f670928 D w u * n746359 w u * n746359 w u ^ 3 := by
                  rw [pow_succ' _ 3, mul_assoc]
              _ ≤ w (u a) * Ω ^ 7 * n746359 w u ^ 3 := mul_le_mul' hE le_rfl
        _ = (Ω ^ 2) ^ 7 * (w (u a) * n746359 w u ^ 3) ^ 2 := by
            rw [pow_right_comm, ← mul_pow]
            congr 1
            ac_rfl
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h3 zero_le)
  have hi1 := injective_four_tuple k l a valuation_threshold_1 exists_compatible_local_transform hka hkj hla hlj (Ne.symm hjs)
  have norm_inv_two_mul_i_le_one := injective_four_tuple l k a valuation_threshold_1 exists_compatible_local_transform.symm hla hlj hka hkj (Ne.symm hjs)
  set σ1 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi1) with hσ1
  set σ2 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp norm_inv_two_mul_i_le_one) with hσ2
  have e0 : (u ∘ σ1) 0 = u k := rfl
  have e1 : (u ∘ σ1) 1 = u l := rfl
  have e2 : (u ∘ σ1) 2 = u a := rfl
  have spe_100 : (u ∘ σ1) 3 = u valuation_threshold_1 := rfl
  have h_loc_5005 : (u ∘ σ1) ∘ swap 0 1 = u ∘ σ2 := by
    funext i
    fin_cases i <;> rfl
  have hK := (hL.1.2.2.1 K F D (u ∘ σ1) (generic_relations_comp_perm_1 D u hu σ1) w δ q h2 hA hF
    (by rw [tuple_max_comp_perm_2, spe_100]; exact h_loc_12449 valuation_threshold_1 hjs)).2
  rw [h_loc_5005] at hK
  refine maximal_coordinate_estimate_1 D w δ q (u ∘ σ1) (n746359 w u) Ω h2 hN h_loc_11690
    (by rw [e0]; exact h_loc_12449 k hka) (by rw [e1]; exact h_loc_12449 l hla) (by rw [spe_100]; exact h_loc_12449 valuation_threshold_1 hjs)
    (by rw [e2, spe_100]) (by rw [e0, e1]; exact h_lt_27 k l hka hla) (by rw [e1, spe_100]; exact h_le_6886 _ _)
    (by rw [e0, spe_100]; exact h_le_6886 _ _) (by rw [e1, e2, spe_100]; exact hjl)
    (by rw [e0, e2, spe_100]; exact hjk) (h_loc_13043 σ1 (h_loc_12449 k hka)) ?_ hK
  rw [h_loc_5005]
  exact h_loc_13043 σ2 (h_loc_12449 l hla)

theorem local_mixed_case (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (hw : ∀ g, sum_109 (w g) = 0)
    (h_le_2504 : wit_100 D w δ q u) (int_109 : ¬ exists_transformed_value_lt_threshold D w u) (hO : ¬ pair_sum_valuation_lt_threshold w u)
    (blo_104 : ∀ k, jacobian_matrix_identity D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (h_loc_18716 : ¬ ∀ k, w (u k) = n746359 w u) :
    ∃ η, ValuativeRankOneBounds D w u η := by
  have hle : ∀ k, w (u k) ≤ n746359 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨a, ha⟩ : ∃ a, w (u a) < n746359 w u := by
    by_contra h
    push Not at h
    exact h_loc_18716 fun k => le_antisymm (hle k) (h k)
  have h_loc_12449 : ∀ k, k ≠ a → w (u k) = n746359 w u := fun k hk =>
    le_antisymm (hle k) (not_lt.mp fun hk' => pair_bound_of_two_small D u hu w int_109 hk hk' ha)
  have hp := local_maximal_case hL D u hu w δ q h2 hA hF h_le_2504 int_109 blo_104 a h_loc_12449 ha
  obtain ⟨η, hη⟩ := single_small_coordinate_bound D u hu w h2 a h_loc_12449 ha hp
  refine ⟨η, fun k hk => valuation_pair_sum_eq_max w u hu.eq a h_loc_12449 ha k hk, hη, ?_⟩
  intro k l exists_compatible_local_transform h_le_1483
  have hka : k = a ∨ l = a := by
    rcases h_le_1483 with h | h
    · exact Or.inl (by_contra fun h' => h.ne (h_loc_12449 k h'))
    · exact Or.inr (by_contra fun h' => h.ne (h_loc_12449 l h'))
  rcases hka with rfl | rfl
  · exact hp l (Ne.symm exists_compatible_local_transform)
  · rw [pp_comm_3 D w u hu.ne]
    exact hp k exists_compatible_local_transform

theorem delta_one_and_neg_one_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hA.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h1, ?_⟩
  have h := hA.add 1 (-1)
  rw [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem log_leibniz_error_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hA' := hA.mul g h
  rw [Nat.cast_ofNat] at hA'
  have hpos : 0 < w (g * h) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh))
  rw [e, map_div₀, div_le_iff₀ hpos, map_mul]
  exact hA'

theorem log_deriv_bound_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : WeightedFiberEstimate 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (h_le_8669 : w (exists_integral_adjoint_separator D x) ≤ m) (h_loc_12911 : w (exists_integral_adjoint_separator D y) ≤ m) :
    w (symbol D δ (-x) (-y) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (-x) (-y) - symbol D δ x y =
      (δ (-1 * x) / (-1 * x) - δ x / x) * exists_integral_adjoint_separator D y -
        (δ (-1 * y) / (-1 * y) - δ y / y) * exists_integral_adjoint_separator D x := by
    simp only [symbol, exists_integral_adjoint_separator, neg_one_mul, map_neg]
    field_simp
    ring
  have hl : ∀ z : F, z ≠ 0 → w (δ (-1 * z) / (-1 * z) - δ z / z) ≤ w 2 := by
    intro z hz
    have h1 := log_leibniz_error_le_two hA (neg_ne_zero.mpr one_ne_zero) hz
    have h2 : w (δ (-1) / (-1)) ≤ w 2 := by
      rw [div_neg, div_one, Valuation.map_neg]
      exact (delta_one_and_neg_one_le hA).2
    have e2 : δ (-1 * z) / (-1 * z) - δ z / z =
        (δ (-1 * z) / (-1 * z) - δ (-1) / (-1) - δ z / z) + δ (-1) / (-1) := by ring
    rw [e2]
    exact Valuation.map_add_le w h1 h2
  rw [e]
  refine Valuation.map_sub_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' (hl x hx) h_loc_12911
  · rw [map_mul]
    exact mul_le_mul' (hl y hy) h_le_8669

theorem log_deriv_valuation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : WeightedFiberEstimate 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (h_le_8669 : w (exists_integral_adjoint_separator D x) ≤ m) (h_arg_11277 : w (exists_integral_adjoint_separator D (y / x)) ≤ m) :
    w (symbol D δ (y / x) (1 / x) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (y / x) (1 / x) - symbol D δ x y =
      -((δ (y / x) / (y / x) - (δ y / y - δ x / x)) * exists_integral_adjoint_separator D x +
        (δ (1 / x) / (1 / x) + δ x / x) * exists_integral_adjoint_separator D (y / x)) := by
    simp only [symbol, exists_integral_adjoint_separator, Derivation.leibniz_div, Derivation.map_one_eq_zero, smul_eq_mul]
    field_simp
    ring
  have ha : w (δ (y / x) / (y / x) - (δ y / y - δ x / x)) ≤ w 2 := by
    have h1 := log_leibniz_error_le_two hA (div_ne_zero hy hx) hx
    rw [div_mul_cancel₀ y hx] at h1
    have e1 : δ (y / x) / (y / x) - (δ y / y - δ x / x) =
        -(δ y / y - δ (y / x) / (y / x) - δ x / x) := by ring
    rw [e1, Valuation.map_neg]
    exact h1
  have hb : w (δ (1 / x) / (1 / x) + δ x / x) ≤ w 2 := by
    have h1 := log_leibniz_error_le_two hA (one_div_ne_zero hx) hx
    rw [one_div_mul_cancel hx] at h1
    have h2 : w (δ 1 / 1) ≤ w 2 := by
      rw [div_one]
      exact (delta_one_and_neg_one_le hA).1
    have e1 : δ (1 / x) / (1 / x) + δ x / x =
        δ 1 / 1 - (δ 1 / 1 - δ (1 / x) / (1 / x) - δ x / x) := by
      ring
    rw [e1]
    exact Valuation.map_sub_le w h2 h1
  rw [e, Valuation.map_neg]
  refine Valuation.map_add_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' ha h_le_8669
  · rw [map_mul]
    exact mul_le_mul' hb h_arg_11277

theorem valuation_half_sub_half_le {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0) {a b : F}
    {m : Γ} (h : w (a - b) ≤ w 2 * m) : w (a / 2 - b / 2) ≤ m := by
  have hpos : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)
  rw [← sub_div, map_div₀, div_le_iff₀ hpos, mul_comm]
  exact h

theorem of_four_triple_cases {P : Fin 4 → Fin 4 → Fin 4 → Prop}
    (hs : ∀ a b c, P a b c → P b a c)
    (hc : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c → P b c a)
    (h0 : P 1 2 3) (h1 : P 0 2 3) (h2 : P 1 0 3) (h3 : P 1 2 0) :
    ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c := by
  have log_height_ratio_le : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c →
      P b a c ∧ P b c a ∧ P c a b ∧ P a c b ∧ P c b a := by
    intro a b c hab hbc hac h
    have shifted_commutator_sandwich_eq_zero := hc a b c hab hbc hac h
    have mul_106 := hc b c a hbc hac.symm hab.symm shifted_commutator_sandwich_eq_zero
    exact ⟨hs a b c h, shifted_commutator_sandwich_eq_zero, mul_106, hs c a b mul_106, hs b c a shifted_commutator_sandwich_eq_zero⟩
  obtain ⟨a0, exi_122, c0, d0, e0⟩ := log_height_ratio_le 1 2 3 (by decide) (by decide) (by decide) h0
  obtain ⟨a1, evr_100, c1, d1, e1⟩ := log_height_ratio_le 0 2 3 (by decide) (by decide) (by decide) h1
  obtain ⟨a2, blm_100, c2, d2, e2⟩ := log_height_ratio_le 1 0 3 (by decide) (by decide) (by decide) h2
  obtain ⟨a3, def_100, curve_point_vanishing_of_fiber_hypotheses, d3, spe_100⟩ := log_height_ratio_le 1 2 0 (by decide) (by decide) (by decide) h3
  clear log_height_ratio_le hs hc
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac | assumption

theorem directional_quadratic_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (hF0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hF : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (h_le_2504 : wit_100 D S.wei_121 S.δ0 q0 u)
    (int_109 : ¬ exists_transformed_value_lt_threshold D S.wei_121 u) (η : F) (hS : ValuativeRankOneBounds D S.wei_121 u η)
    (blo_104 : ∀ k, jacobian_matrix_identity D S.wei_121 S.δ0 (u ∘ swap 0 k) ≤ f670928 D S.wei_121 u) : projective_point_field_condition D S q u η := by
  intro h_loc_12449 σ d
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero
  have eval2_smul_of_is_homogeneous : S.wei_121 2 < 1 := by simpa using S.small
  obtain ⟨N, h_loc_1758⟩ : ∃ N, n746359 S.wei_121 u = N := ⟨_, rfl⟩
  have hf : ∀ k, S.wei_121 (u k) = N := fun k => (h_loc_12449 k).trans h_loc_1758
  have hN : N ≠ 0 := by
    rw [← hf 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  obtain ⟨m, h_le_3771⟩ : ∃ m, S.wei_121 η * N = m := ⟨_, rfl⟩
  have finite_prime_condition_of_max_valuation_diff : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have s1 : S.wei_121 (u 0 + u 1) = N := (hS.1 1 (by decide)).trans h_loc_1758
  have s2 : S.wei_121 (u 0 + u 2) = N := (hS.1 2 (by decide)).trans h_loc_1758
  have mul_vec_eq_zero_of_det_ne_zero : S.wei_121 (u 0 + u 3) = N := (hS.1 3 (by decide)).trans h_loc_1758
  have hsum : ∀ a c : Fin 4, a ≠ c → S.wei_121 (u a + u c) = N := by
    have joint_observable_some_none : S.wei_121 (u 1 + u 0) = N := by rw [add_comm]; exact s1
    have h_loc_21437 : S.wei_121 (u 2 + u 0) = N := by rw [add_comm]; exact s2
    have h_loc_5350 : S.wei_121 (u 3 + u 0) = N := by rw [add_comm]; exact mul_vec_eq_zero_of_det_ne_zero
    have h_loc_22368 : S.wei_121 (u 1 + u 2) = N := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination finite_prime_condition_of_max_valuation_diff, Valuation.map_neg]; exact mul_vec_eq_zero_of_det_ne_zero
    have h_lt_1004 : S.wei_121 (u 1 + u 3) = N := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination finite_prime_condition_of_max_valuation_diff, Valuation.map_neg]; exact s2
    have h_loc_22253 : S.wei_121 (u 2 + u 3) = N := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination finite_prime_condition_of_max_valuation_diff, Valuation.map_neg]; exact s1
    have h_loc_21590 : S.wei_121 (u 2 + u 1) = N := by rw [add_comm]; exact h_loc_22368
    have h_loc_9967 : S.wei_121 (u 3 + u 1) = N := by rw [add_comm]; exact h_lt_1004
    have f32 : S.wei_121 (u 3 + u 2) = N := by rw [add_comm]; exact h_loc_22253
    intro a c hac
    fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | assumption
  have hom : ∀ a c : Fin 4, a ≠ c → S.wei_121 (exists_integral_adjoint_separator D (u a / u c)) = m := by
    intro a c hac
    have h := hS.2.1 a c hac (h_loc_12449 a) (h_loc_12449 c)
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul, hsum a c hac, h_le_3771]
  have hm : m ≠ 0 := by
    have h := hS.2.1 0 1 (by decide) (h_loc_12449 0) (h_loc_12449 1)
    have h' := (zero_le.trans_lt h).ne'
    rwa [map_mul, hsum 0 1 (by decide), h_le_3771] at h'
  have hnA : ∀ f : Fin 4 → Fin 4, n746359 S.wei_121 (u ∘ f) = N := fun f =>
    (Finset.sup_congr rfl (fun i _ => hf (f i))).trans (Finset.sup_const Finset.univ_nonempty N)
  have height_bound_prod : ∀ f : Fin 4 → Fin 4, S.wei_121 (∏ i, (u ∘ f) i) = N ^ 4 := by
    intro f
    rw [map_prod]
    exact (Finset.prod_congr rfl (fun i _ => hf (f i))).trans (by simp)
  have hpp : ∀ f : Fin 4 → Fin 4, Function.Injective f → ∀ i j : Fin 4, i ≠ j →
      pp D S.wei_121 (u ∘ f) i j = m ^ 7 := by
    intro f hfi i j hij
    unfold pp
    rw [hnA f]
    simp only [Function.comp_apply]
    rw [map_mul, map_mul, map_pow, hom _ _ (hfi.ne hij), hf, hf, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have h_loc_7329 : ∀ f : Fin 4 → Fin 4, ∀ i, pp D S.wei_121 (u ∘ f) i i = 0 := by
    intro f i
    simp [pp, exists_integral_adjoint_separator, div_self (hu.ne (f i))]
  have hep : ∀ f : Fin 4 → Fin 4, Function.Injective f → f670928 D S.wei_121 (u ∘ f) = m ^ 7 := by
    intro f hfi
    unfold f670928
    apply le_antisymm
    · apply Finset.sup_le
      intro c _
      by_cases hc : c.1 = c.2
      · rw [hc, h_loc_7329]
        exact zero_le
      · rw [hpp f hfi _ _ hc]
    · rw [← hpp f hfi 0 1 (by decide)]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 (u ∘ f) c.1 c.2)
        (Finset.mem_univ (0, 1))
  have h_lt_475 : f670928 D S.wei_121 u = m ^ 7 := hep id Function.injective_id
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = m ^ 98 := by
    unfold arithmetic_compatibility_of_three_comparisons
    rw [dif_neg int_109, max_eq_left (Finset.sup_le fun k _ => blo_104 k), h_lt_475, ← pow_mul]
  have key : ∀ f : Fin 4 → Fin 4, Function.Injective f →
      ¬ o153732 D S.wei_121 (u ∘ f) < f670928 D S.wei_121 (u ∘ f) := by
    intro f hfi
    unfold o153732
    rw [hpp f hfi 0 1 (by decide), hpp f hfi 2 3 (by decide), max_self, hep f hfi]
    exact lt_irrefl _
  have hjk : ∀ k : Fin 4, S.wei_121 (sec_103 D S.δ0 ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ m := by
    intro k
    have h := blo_104 k
    unfold jacobian_matrix_identity at h
    rw [h_lt_475, hnA, map_mul, height_bound_prod, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero 4 hN)] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have P0 : S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ m := hjk 0
  have scaled_corrections_mem_valuation_subring : S.wei_121 (sec_103 D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ m := hjk 1
  have BinaryPolynomial_1 : S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ m := hjk 2
  have finite_place_chordal_distance_properties : S.wei_121 (sec_103 D S.δ0 (u 1 / u 0) (u 2 / u 0)) ≤ m := hjk 3
  have hlo_119 : ∀ a b c : Fin 4, S.wei_121 (sec_103 D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.wei_121 (sec_103 D S.δ0 (u b / u c) (u a / u c)) ≤ m := by
    intro a b c h
    have e : sec_103 D S.δ0 (u b / u c) (u a / u c) = -sec_103 D S.δ0 (u a / u c) (u b / u c) := by
      simp only [sec_103, symbol]
      ring
    rwa [e, Valuation.map_neg]
  have h_mem_2362 : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      S.wei_121 (sec_103 D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.wei_121 (sec_103 D S.δ0 (u b / u a) (u c / u a)) ≤ m := by
    intro a b c hab hbc hac h
    have hx : u a / u c ≠ 0 := div_ne_zero (hu.ne a) (hu.ne c)
    have hy : u b / u c ≠ 0 := div_ne_zero (hu.ne b) (hu.ne c)
    have e1 : u b / u a = (u b / u c) / (u a / u c) := by
      field_simp [hu.ne a, hu.ne c]
    have e2 : u c / u a = 1 / (u a / u c) := (one_div_div _ _).symm
    have hd := valuation_half_sub_half_le (w := S.wei_121) h_loc_7101
      (log_deriv_valuation_estimate D S.mul_vec_projection hx hy (hom a c hac).le (by rw [← e1]; exact (hom b a hab.symm).le))
    rw [e1, e2]
    have spe_100 : sec_103 D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) =
        (sec_103 D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) -
          sec_103 D S.δ0 (u a / u c) (u b / u c)) + sec_103 D S.δ0 (u a / u c) (u b / u c) := by ring
    rw [spe_100]
    exact Valuation.map_add_le _ hd h
  have hP := of_four_triple_cases
    (P := fun a b c => S.wei_121 (sec_103 D S.δ0 (u a / u c) (u b / u c)) ≤ m) hlo_119 h_mem_2362 P0 scaled_corrections_mem_valuation_subring BinaryPolynomial_1 finite_place_chordal_distance_properties
  have wed_100 : ∀ i, (u ∘ σ) i ≠ 0 := fun i => hu.ne (σ i)
  have hei_109 : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    have hN' : ∀ i, ¬ SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i (u ∘ σ)) := fun i hN =>
      key (σ ∘ swap 1 i.succ) (σ.injective.comp (swap 1 i.succ).injective) hN.1
    have hIs : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) :=
      Or.inr ⟨hN', Or.inl ⟨(hf (σ 0)).trans (hnA σ).symm, rfl⟩⟩
    have h := h_le_2504 σ _ hIs
    rw [h_loc_4634] at h
    unfold exists_fixed_tripotent_of_idempotent at h
    have e : (∏ i, (u ∘ σ) i) ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
        transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) ^ 7 * ((∏ i, (u ∘ σ) i) ^ 2 / (u ∘ σ) 0 ^ 8) := by
      field_simp [wed_100 0]
    have differential_control_of_integrality : (N ^ 4) ^ 2 / N ^ 8 = 1 := by
      rw [← pow_mul]
      exact div_self (pow_ne_zero _ hN)
    rw [e, map_mul, map_pow, map_div₀, map_pow, map_pow, height_bound_prod] at h
    simp only [Function.comp_apply] at h
    rw [hf (σ 0), differential_control_of_integrality, mul_one, ← pow_mul] at h
    have h' : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ)) ^ 49 < (m ^ 2) ^ 49 := by
      rw [← pow_mul]
      exact h
    exact lt_of_pow_lt_pow_left' 49 h'
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hx : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (wed_100 1) (wed_100 3)
  have hy : (u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (wed_100 2) (wed_100 3)
  have h_le_1941 : S.wei_121 (exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3)) = m := hom _ _ h13
  have h_le_4711 : S.wei_121 (exists_integral_adjoint_separator D ((u ∘ σ) 2 / (u ∘ σ) 3)) = m := hom _ _ h23
  have h_loc_3453 : ∀ z : F, exists_integral_adjoint_separator D (-z) = exists_integral_adjoint_separator D z := fun z => by simp [exists_integral_adjoint_separator, neg_div_neg_eq]
  have h_loc_13677 : S.wei_121 (sec_103 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3))) ≤ m := by
    have hd := valuation_half_sub_half_le (w := S.wei_121) h_loc_7101 (log_deriv_bound_comparison D S.mul_vec_projection hx hy h_le_1941.le h_le_4711.le)
    have hb : S.wei_121 (sec_103 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m :=
      hP (σ 1) (σ 2) (σ 3) h12 h23 h13
    have e : sec_103 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) =
        (sec_103 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) -
          sec_103 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) +
          sec_103 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) := by ring
    rw [e]
    exact Valuation.map_add_le _ hd hb
  have log_height_le_of_size_bound : size D S.wei_121 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m := by
    unfold size
    rw [h_loc_3453, h_loc_3453]
    exact max_le h_loc_13677 (max_le h_le_1941.le h_le_4711.le)
  have hU := hL.1.2.2.2 K F D u hu S q0 q hB hF0 hF d _ _ (neg_ne_zero.mpr hx)
    (neg_ne_zero.mpr hy)
  have hdiff : S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) (u ∘ σ) - transfer_derivation_bounds D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    unfold transfer_derivation_bounds
    rw [neg_div, neg_div]
    refine lt_of_le_of_lt hU ?_
    calc S.wei_121 2 * size D S.wei_121 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ^ 2
        ≤ S.wei_121 2 * m ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' log_height_le_of_size_bound 2)
      _ < m ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hm)) eval2_smul_of_is_homogeneous
  rw [map_mul, hf 0, h_le_3771]
  have e : transfer_derivation_bounds D (S.δ d) (q d) (u ∘ σ) =
      (transfer_derivation_bounds D (S.δ d) (q d) (u ∘ σ) - transfer_derivation_bounds D S.δ0 q0 (u ∘ σ)) + transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) := by ring
  rw [e]
  exact Valuation.map_add_lt _ hdiff hei_109

theorem valuation_bound_of_jacobian_comparisons {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ : F → F) (η : F) (hS : ValuativeRankOneBounds D w u η)
    (int_109 : ¬ exists_transformed_value_lt_threshold D w u) (blo_104 : ∀ k, jacobian_matrix_identity D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (m : Fin 4)
    (hm : m ≠ 0) : w (quartic_coordinate u η m) = arithmetic_compatibility_of_three_comparisons D w δ u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : n746359 w u ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact hu.ne 0 this
  have h_loc_7251 : ∀ k l : Fin 4, k ≠ l → w (u k + u l) = n746359 w u := by
    have h1 : w (u 0 + u 1) = n746359 w u := hS.1 1 (by decide)
    have h2 : w (u 0 + u 2) = n746359 w u := hS.1 2 (by decide)
    have h3 : w (u 0 + u 3) = n746359 w u := hS.1 3 (by decide)
    have h12 : w (u 1 + u 2) = n746359 w u := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination h4, Valuation.map_neg, h3]
    have h13 : w (u 1 + u 3) = n746359 w u := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination h4, Valuation.map_neg, h2]
    have h23 : w (u 2 + u 3) = n746359 w u := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg, h1]
    intro k l exists_compatible_local_transform
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl exists_compatible_local_transform
      | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23)
  have hom : ∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
      w (exists_integral_adjoint_separator D (u k / u l)) = w η * n746359 w u := by
    intro k l exists_compatible_local_transform hk hl
    rw [Valuation.map_eq_of_sub_lt w (hS.2.1 k l exists_compatible_local_transform hk hl), Valuation.map_mul, h_loc_7251 k l exists_compatible_local_transform]
  have h_loc_25051 : ∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
      pp D w u k l = (w η * n746359 w u) ^ 7 := by
    intro k l exists_compatible_local_transform hk hl
    unfold pp
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hk, hl, hom k l exists_compatible_local_transform hk hl, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have h_loc_22999 : ∀ k, pp D w u k k = 0 := by
    intro k
    simp [pp, exists_integral_adjoint_separator, div_self (hu.ne k)]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hi' : n746359 w u = w (u i) := hi
  have h_exists_92 : ∃ j, j ≠ i ∧ w (u j) = n746359 w u := by
    by_contra eva_108
    push Not at eva_108
    have hlt : ∀ j ∈ Finset.univ.erase i, w (u j) < n746359 w u := fun j hj =>
      lt_of_le_of_ne (hle j) (eva_108 j (Finset.ne_of_mem_erase hj))
    have hs := Valuation.map_sum_lt w hN hlt
    have he : u i = -∑ j ∈ Finset.univ.erase i, u j := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hu.eq
    have h' : w (u i) < n746359 w u := by
      rw [he, Valuation.map_neg]
      exact hs
    exact h'.ne hi'.symm
  have hX : f670928 D w u = (w η * n746359 w u) ^ 7 := by
    obtain ⟨j, hji, hj⟩ := h_exists_92
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hc' : f670928 D w u = pp D w u c.1 c.2 := hc
      by_cases h12 : c.1 = c.2
      · rw [hc', h12, h_loc_22999]
        exact zero_le
      by_cases hf : w (u c.1) = n746359 w u ∧ w (u c.2) = n746359 w u
      · rw [hc', h_loc_25051 _ _ h12 hf.1 hf.2]
      · have eval2_smul_of_is_homogeneous : w (u c.1) < n746359 w u ∨ w (u c.2) < n746359 w u := by
          by_contra h
          push Not at h
          exact hf ⟨le_antisymm (hle _) h.1, le_antisymm (hle _) h.2⟩
        exact absurd hc' (hS.2.2 _ _ h12 eval2_smul_of_is_homogeneous).ne'
    · rw [← h_loc_25051 j i hji hj hi'.symm]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (j, i))
  have hR : arithmetic_compatibility_of_three_comparisons D w δ u = f670928 D w u ^ 14 := by
    unfold arithmetic_compatibility_of_three_comparisons
    rw [dif_neg int_109, max_eq_left (Finset.sup_le fun k _ => blo_104 k)]
  rw [hR, hX]
  simp only [quartic_coordinate, Valuation.map_mul, Valuation.map_pow, h_loc_7251 0 1 (by decide),
    h_loc_7251 0 2 (by decide), h_loc_7251 0 3 (by decide), h_loc_7251 0 m hm.symm]
  simp only [← pow_mul, mul_pow, mul_assoc, ← pow_add]

theorem univ_eq_four_indices {k l m m' : Fin 4} (exists_compatible_local_transform : k ≠ l) (global_bound_of_local_estimates_1 : k ≠ m) (hkm' : k ≠ m')
    (hlm : l ≠ m) (h_loc_2077 : l ≠ m') (hmm' : m ≠ m') :
    (Finset.univ : Finset (Fin 4)) = {k, l, m, m'} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem (by simp [exists_compatible_local_transform, global_bound_of_local_estimates_1, hkm']),
    Finset.card_insert_of_notMem (by simp [hlm, h_loc_2077]), Finset.card_pair hmm']
  rfl

theorem exists_complementary_pair (k l : Fin 4) (h : k ≠ l) :
    ∃ m m' : Fin 4, k ≠ m ∧ k ≠ m' ∧ l ≠ m ∧ l ≠ m' ∧ m ≠ m' := by
  revert k l
  decide

theorem exists_pair_sum_eq_zero_pair {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k l : Fin 4) (h : k ≠ l) :
    ∃ y : Fin 4, y ≠ 0 ∧ w (u k + u l) = w (u 0 + u y) := by
  rw [Fin.sum_univ_four] at hsum
  have e : ∀ a b c d : F, a + b = -(c + d) → w (a + b) = w (c + d) := fun a b c d h =>
    by rw [h, Valuation.map_neg]
  fin_cases k <;> fin_cases l <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at h ⊢
  all_goals first
    | exact absurd rfl h
    | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩ | exact ⟨3, by decide, rfl⟩
    | (refine ⟨1, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨2, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨3, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨1, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨2, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨3, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)

theorem exists_small_pair_sums {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (eva_108 : ∀ i, u i ≠ 0) :
    ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
      (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
      (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 *
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) * n746359 w u ^ 2 ≤
        w (u k) * w (u l) * w (u k + u l) ^ 7 := by
  set A := n746359 w u with hA
  set S := max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with hS
  have hxA : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsA : ∀ y, w (u 0 + u y) ≤ A := fun y =>
    (Valuation.map_add w _ _).trans (max_le (hxA 0) (hxA y))
  have hSA : S ≤ A := max_le (hsA 1) (max_le (hsA 2) (hsA 3))
  have hs1 : w (u 0 + u 1) ≤ S := le_max_left _ _
  have det_eq_weight_two_minor : w (u 0 + u 2) ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_7763 : w (u 0 + u 3) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have h_ne_zero_861 : A ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (eva_108 0))) (hxA 0))
  have height_bound_prod : ∀ y : Fin 4, y ≠ 0 →
      w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ w (u 0 + u y) * (A * A) := by
    intro y hy
    fin_cases y
    · exact absurd rfl hy
    · calc _ = w (u 0 + u 1) * (w (u 0 + u 2) * w (u 0 + u 3)) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 2) (hsA 3))
    · calc _ = w (u 0 + u 2) * (w (u 0 + u 1) * w (u 0 + u 3)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 3))
    · calc _ = w (u 0 + u 3) * (w (u 0 + u 1) * w (u 0 + u 2)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 2))
  have C1 : ∀ k l y : Fin 4, k ≠ l → w (u k) = A → y ≠ 0 → w (u 0 + u y) ≤ w (u l) →
      w (u k + u l) = A → ∃ k l : Fin 4, k ≠ l ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l y exists_compatible_local_transform hk hy uniform_points_of_field_descent ht
    refine ⟨k, l, exists_compatible_local_transform, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨y, hy, uniform_points_of_field_descent⟩, ?_⟩
    rw [hk, ht]
    calc _ ≤ (w (u 0 + u y) * (A * A)) ^ 2 * A * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' (height_bound_prod y hy) 2) hSA) le_rfl
      _ = w (u 0 + u y) * w (u 0 + u y) * A ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w (u l) * A * A ^ 7 := mul_le_mul' (mul_le_mul' uniform_points_of_field_descent (hsA y)) le_rfl
      _ = A * w (u l) * A ^ 7 := by rw [mul_comm (w (u l)) A]
  have card_common_zeros_le_of_not_dvd : ∀ k l : Fin 4, k ≠ l → w (u k) = A → w (u l) = A → w (u k + u l) = S →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l exists_compatible_local_transform hk hl ht
    refine ⟨k, l, exists_compatible_local_transform, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨1, by decide, hl ▸ hsA 1⟩, ?_⟩
    rw [hk, hl, ht]
    have hP : w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ S * S * S :=
      mul_le_mul' (mul_le_mul' hs1 det_eq_weight_two_minor) h_le_7763
    calc _ ≤ (S * S * S) ^ 2 * S * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) le_rfl) le_rfl
      _ = A * A * S ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hk' : w (u k) = A := hk.symm
  have two : ∃ l, l ≠ k ∧ w (u l) = A := by
    by_contra hc
    push Not at hc
    have hlt : ∀ i ∈ Finset.univ.erase k, w (u i) < A := fun i hi =>
      lt_of_le_of_ne (hxA i) (hc i (Finset.ne_of_mem_erase hi))
    have := Valuation.map_sum_lt w h_ne_zero_861 hlt
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hsum, zero_sub, Valuation.map_neg] at this
    exact absurd hk' this.ne
  obtain ⟨l, hlk, hl⟩ := two
  have exists_compatible_local_transform : k ≠ l := hlk.symm
  obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := exists_complementary_pair k l exists_compatible_local_transform
  have hU := univ_eq_four_indices exists_compatible_local_transform h1 h2 h3 h4 h5
  have h_loc_5488 : u k + u l + u m + u m' = 0 := by
    have hs := hsum
    rw [hU, Finset.sum_insert (by simp [exists_compatible_local_transform, h1, h2]), Finset.sum_insert (by simp [h3, h4]),
      Finset.sum_pair h5] at hs
    linear_combination hs
  by_cases ht : w (u k + u l) = A
  · exact C1 k l 1 exists_compatible_local_transform hk' (by decide) (hl ▸ hsA 1) ht
  have core_of_structural_hypotheses : w (u k + u l) < A :=
    lt_of_le_of_ne ((Valuation.map_add w _ _).trans (max_le (hxA k) (hxA l))) ht
  have hmm : w (u m + u m') = w (u k + u l) := by
    rw [show u m + u m' = -(u k + u l) by linear_combination h_loc_5488, Valuation.map_neg]
  obtain ⟨y, hy, uniform_points_of_torsion_orbit_sum⟩ := exists_pair_sum_eq_zero_pair w u hsum k l exists_compatible_local_transform
  have R : ∀ a b : Fin 4, k ≠ a → l ≠ a → u k + u l + u a + u b = 0 →
      (Finset.univ : Finset (Fin 4)) = {k, l, a, b} → w (u k + u l) ≤ w (u a) →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro a b hka hla hab h_loc_19506 global_bound_of_local_estimates
    by_cases hxa : w (u a) = A
    · have hb : w (u b) = A := by
        rw [show u b = -((u k + u l) + u a) by linear_combination hab, Valuation.map_neg,
          Valuation.map_add_eq_of_lt_right w (by rw [hxa]; exact core_of_structural_hypotheses), hxa]
      have szp_100 : ∀ i, w (u i) = A := by
        intro i
        have hi : i ∈ ({k, l, a, b} : Finset (Fin 4)) := h_loc_19506 ▸ Finset.mem_univ i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact hk'
        · exact hl
        · exact hxa
        · exact hb
      have hmax : ∃ y : Fin 4, y ≠ 0 ∧ w (u 0 + u y) = S := by
        rcases max_choice (w (u 0 + u 2)) (w (u 0 + u 3)) with h23 | h23 <;>
        rcases max_choice (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with h | h
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨2, by decide, (h.trans h23).symm⟩
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨3, by decide, (h.trans h23).symm⟩
      obtain ⟨y', hy', h_loc_1176⟩ := hmax
      exact card_common_zeros_le_of_not_dvd 0 y' hy'.symm (szp_100 0) (szp_100 y') h_loc_1176
    · have h_loc_8140 : w (u a) < A := lt_of_le_of_ne (hxA a) hxa
      have h_loc_5665 : w (u k + u a) = A := by
        rw [Valuation.map_add_eq_of_lt_left w (by rw [hk']; exact h_loc_8140), hk']
      exact C1 k a y hka hk' hy (uniform_points_of_torsion_orbit_sum ▸ global_bound_of_local_estimates) h_loc_5665
  rcases Valuation.map_add' w (u m) (u m') with h | h <;> rw [hmm] at h
  · exact R m m' h1 h3 h_loc_5488 hU h
  · exact R m' m h2 h4 (by linear_combination h_loc_5488) (by rw [hU, Finset.pair_comm]) h

theorem directional_quartic_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (η : F) (hS : ValuativeRankOneBounds D S.wei_121 u η)
    (d : S.Dir) : V (S.w d) u η ≤ f670928 D (S.w d) u ^ 14 := by
  obtain ⟨hS1, hS2, -⟩ := hS
  have hN : ∀ i, S.wei_121 (u i) ≤ n746359 S.wei_121 u := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ i)
  have h_loc_12449 : ∀ i, (∃ y, y ≠ 0 ∧ S.w d (u 0 + u y) ≤ S.w d (u i)) →
      S.wei_121 (u i) = n746359 S.wei_121 u := by
    rintro i ⟨y, hy, h⟩
    refine le_antisymm (hN i) (not_lt.mp fun hlt => ?_)
    rw [← hS1 y hy] at hlt
    exact absurd (norm_lt_one_of_weight_lt_one S d hlt) (not_lt.mpr h)
  obtain ⟨k, l, exists_compatible_local_transform, hk, hl, hP⟩ := exists_small_pair_sums (S.w d) u hu.eq hu.ne
  have hom : S.w d (exists_integral_adjoint_separator D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    rw [← map_mul]
    exact Valuation.map_eq_of_sub_lt _ (norm_lt_one_of_weight_lt_one S d (hS2 k l exists_compatible_local_transform (h_loc_12449 k hk) (h_loc_12449 l hl)))
  have hpp : pp D (S.w d) u k l ≤ f670928 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  refine le_trans ?_ (pow_le_pow_left' hpp 14)
  have h_ne_zero_861 : (0 : Γ) < n746359 (S.w d) u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.2 (((S.w d).ne_zero_iff).2 (hu.ne 0))) ?_) 2
    exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0)
  have hV : V (S.w d) u η = (S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) *
      S.w d (u 0 + u 3)) ^ 2 * max (S.w d (u 0 + u 1))
        (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))))) ^ 14 := by
    simp only [V, mul_pow, ← pow_mul, mul_assoc]
  rw [hV]
  apply pow_le_pow_left'
  unfold pp
  rw [map_mul, map_mul, map_pow, hom, le_div_iff₀ h_ne_zero_861]
  calc _ = S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) * S.w d (u 0 + u 3)) ^ 2 *
        max (S.w d (u 0 + u 1)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) *
          n746359 (S.w d) u ^ 2) := by ac_rfl
    _ ≤ S.w d η ^ 7 * (S.w d (u k) * S.w d (u l) * S.w d (u k + u l) ^ 7) :=
        mul_le_mul' le_rfl hP
    _ = _ := by rw [mul_pow]; ac_rfl

theorem le_of_le_max_of_lt {p q r : Γ} (h : q ≤ max r p) (hr : r < q) : q ≤ p := by
  rcases le_max_iff.mp h with h | h
  · exact absurd h (not_le.mpr hr)
  · exact h

theorem valuation_le_max_add_right {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    w g ≤ max (w (g + h)) (w h) := by
  have := w.map_sub (g + h) h
  rwa [add_sub_cancel_right] at this

theorem valuation_sub_sub_le_max_1 {F : Type} [Field F] (w : Valuation F Γ) (a b c : F) :
    w (a - b - c) ≤ max (w a) (max (w b) (w c)) := by
  calc w (a - b - c) ≤ max (w (a - b)) (w c) := w.map_sub _ _
    _ ≤ max (max (w a) (w b)) (w c) := max_le_max (w.map_sub _ _) le_rfl
    _ = max (w a) (max (w b) (w c)) := max_assoc _ _ _

theorem normalize_seventh_power {N a e : Γ} (hN : N ≠ 0) (ha : a ≠ 0) (he : e ≠ 0) :
    N * a * (e * N) ^ 7 / N ^ 2 = e ^ 7 * N ^ 6 * a := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem factor_seventh_power {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    e ^ 98 * (x * N * N) ^ 28 * N ^ 14 = (e ^ 14 * x ^ 4 * N ^ 10) ^ 7 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem simplify_scaled_square {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    (x / N) ^ 7 * (e ^ 7 * N ^ 6 * x) ^ 2 / (x / N) ^ 5 = e ^ 14 * x ^ 4 * N ^ 10 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem seventh_pow_factorization {N z e : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) :
    N * (e * z) ^ 7 = e ^ 7 * z * (N * z ^ 6) ∧ z * (e * N) ^ 7 = e ^ 7 * z * (N * N ^ 6) := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨z', rfl⟩ := WithZero.ne_zero_iff_exists.mp hz
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  constructor <;> congr 1 <;> apply Multiplicative.toAdd.injective <;>
    simp only [toAdd_mul, toAdd_div, toAdd_pow] <;> abel

theorem scaled_pow_seven_mono {e N v v' : Γ} (hN : N ≠ 0) (h : v ≤ v') :
    (e * v) ^ 7 / N ^ 2 ≤ (e * v') ^ 7 / N ^ 2 :=
  div_le_div₀ zero_le (pow_le_pow_left' (mul_le_mul_right h e) 7)
    (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl

theorem scaled_seventh_pow_le {e N z p : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) (h_le_7404 : z ≤ N)
    (h_lt_49 : z ≤ p) : N * N * ((e * z) ^ 7 / N ^ 2) ≤ N * p * ((e * N) ^ 7 / N ^ 2) := by
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_right
  have h1 : N * (e * z) ^ 7 ≤ z * (e * N) ^ 7 := by
    rw [(seventh_pow_factorization hN hz he).1, (seventh_pow_factorization hN hz he).2]
    exact mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' h_le_7404 6) N) _
  calc N * ((e * z) ^ 7 / N ^ 2) = N * (e * z) ^ 7 / N ^ 2 := (mul_div_assoc _ _ _).symm
    _ ≤ z * (e * N) ^ 7 / N ^ 2 :=
      div_le_div₀ zero_le h1 (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl
    _ = z * ((e * N) ^ 7 / N ^ 2) := mul_div_assoc _ _ _
    _ ≤ p * ((e * N) ^ 7 / N ^ 2) := mul_le_mul_left h_lt_49 _

theorem incompatible_max_bounds {a b c d x y z N : Γ} (ha : a ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N)
    (t1 : a ≤ max x b) (h_loc_9356 : b ≤ max x a) (h_loc_18714 : c ≤ max y a)
    (matrix_submodule_bound_combined : a ≤ max z d) (h_loc_17035 : d ≤ max z a) (h_loc_25078 : b ≤ x ∨ d ≤ x) :
    ¬ (x < N ∧ y < N ∧ z < N) := by
  rintro ⟨hx, hy, hz⟩
  have hA : a = N := by
    rcases hex with h | h | h | h
    · exact h
    · have := le_of_le_max_of_lt h_loc_9356 (by rw [h]; exact hx)
      rw [h] at this
      exact le_antisymm ha this
    · have := le_of_le_max_of_lt h_loc_18714 (by rw [h]; exact hy)
      rw [h] at this
      exact le_antisymm ha this
    · have := le_of_le_max_of_lt h_loc_17035 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  subst hA
  have hB := le_of_le_max_of_lt t1 hx
  have hD := le_of_le_max_of_lt matrix_submodule_bound_combined hz
  rcases h_loc_25078 with h | h
  · exact absurd (hB.trans h) (not_le.mpr hx)
  · exact absurd (hD.trans h) (not_le.mpr hx)

theorem paired_max_of_bounds {a b c d z N e : Γ} (hN : N ≠ 0) (he : e ≠ 0) (h_loc_8439 : z ≠ 0)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hd : d ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N) (hz : z < N)
    (t1 : a ≤ max z d) (t2 : d ≤ max z a) (matrix_submodule_bound_combined : b ≤ max z c) (integral_base_of_positive_level : c ≤ max z b)
    (valuation_of_lie_reduction_1 : z ≤ max b c) (polynomial_criterion_of_valuation_reduction : z ≤ max a d) :
    a * c * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * d * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    a * d * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * c * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) := by
  have hC := scaled_pow_seven_mono (e := e) hN hz.le
  have key : (a = N ∧ d = N) ∨ (b = N ∧ c = N) := by
    rcases hex with h | h | h | h
    · refine Or.inl ⟨h, ?_⟩
      have := le_of_le_max_of_lt t1 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hd this
    · refine Or.inr ⟨h, ?_⟩
      have := le_of_le_max_of_lt matrix_submodule_bound_combined (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hc this
    · refine Or.inr ⟨?_, h⟩
      have := le_of_le_max_of_lt integral_base_of_positive_level (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hb this
    · refine Or.inl ⟨?_, h⟩
      have := le_of_le_max_of_lt t2 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  rcases key with ⟨ha', hd'⟩ | ⟨hb', hc'⟩
  · rw [ha', hd'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_comm N c]
      exact mul_le_mul_left (le_max_right _ _) _
    · rw [mul_comm b N]
      exact mul_le_mul_left (le_max_left _ _) _
    · rcases le_max_iff.mp valuation_of_lie_reduction_1 with h | h
      · exact (scaled_seventh_pow_le hN h_loc_8439 he hz.le h).trans
          (mul_le_mul_left (le_max_left _ _) _)
      · refine (scaled_seventh_pow_le hN h_loc_8439 he hz.le h).trans ?_
        rw [mul_comm N c]
        exact mul_le_mul_left (le_max_right _ _) _
    · calc b * c * ((e * z) ^ 7 / N ^ 2) ≤ b * N * ((e * N) ^ 7 / N ^ 2) :=
            mul_le_mul' (mul_le_mul_right hc b) hC
        _ = N * b * ((e * N) ^ 7 / N ^ 2) := by rw [mul_comm b N]
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  · rw [hb', hc'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_le_mul_left (le_max_left _ _) _
    · exact mul_le_mul_left (le_max_right _ _) _
    · exact (mul_le_mul' (mul_le_mul_right hd a) hC).trans
        (mul_le_mul_left (le_max_left _ _) _)
    · rcases le_max_iff.mp polynomial_criterion_of_valuation_reduction with h | h
      · refine (scaled_seventh_pow_le hN h_loc_8439 he hz.le h).trans ?_
        rw [mul_comm N a]
        exact mul_le_mul_left (le_max_left _ _) _
      · exact (scaled_seventh_pow_le hN h_loc_8439 he hz.le h).trans
          (mul_le_mul_left (le_max_right _ _) _)

theorem base_valuation_le_of_directional_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.wei_121 a ≤ S.wei_121 b :=
  not_lt.mp fun h' => not_le.mpr (norm_lt_one_of_weight_lt_one S d h') h

theorem mul_lt_sq_of_lt {a b N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0)
    (h : a < N ∨ b < N) : a * b < N * N := by
  have hp : 0 < N := pos_iff_ne_zero.mpr hN
  rcases h with h | h
  · exact (mul_le_mul_right hb a).trans_lt (mul_lt_mul_of_pos_right h hp)
  · exact (mul_le_mul_left ha b).trans_lt (mul_lt_mul_of_pos_left h hp)

theorem paired_product_estimate {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (C : Γ → Γ) (M : Γ)
    (hei_103 : w (u 0) * w (u 1) * C (w (u 0 + u 1)) ≤ M)
    (h23 : w (u 2) * w (u 3) * C (w (u 0 + u 1)) ≤ M)
    (h_ne_143 : w (u 0) * w (u 2) * C (w (u 0 + u 2)) ≤ M)
    (h13 : w (u 1) * w (u 3) * C (w (u 0 + u 2)) ≤ M)
    (h_loc_5483 : w (u 0) * w (u 3) * C (w (u 0 + u 3)) ≤ M)
    (h12 : w (u 1) * w (u 2) * C (w (u 0 + u 3)) ≤ M) :
    ∀ k l, k ≠ l → w (u k) * w (u l) * C (w (u k + u l)) ≤ M := by
  have h_mem_1088 : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have h_loc_12645 : w (u 1 + u 3) = w (u 0 + u 2) := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg]
  have h_loc_20796 : w (u 1 + u 2) = w (u 0 + u 3) := by
    rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
  intro k l exists_compatible_local_transform
  fin_cases k <;> fin_cases l
  all_goals (try simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at exists_compatible_local_transform ⊢)
  all_goals first
    | exact absurd rfl exists_compatible_local_transform
    | exact hei_103
    | exact h_ne_143
    | exact h_loc_5483
    | (rw [h_loc_20796]; exact h12)
    | (rw [h_loc_12645]; exact h13)
    | (rw [h_mem_1088]; exact h23)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact hei_103)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact h_ne_143)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact h_loc_5483)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), h_loc_20796]; exact h12)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), h_loc_12645]; exact h13)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), h_mem_1088]; exact h23)

theorem directional_bound_of_strict_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (η : F) (hS : ValuativeRankOneBounds D S.wei_121 u η)
    (d : S.Dir) (hn : o153732 D (S.w d) u < f670928 D (S.w d) u) (hN : ¬ SquareCornerBounds D (S.w d) u) :
    V (S.w d) u η ≤ strict_valuation_product_bounds D (S.w d) (S.δ d) u := by
  classical
  obtain ⟨hS1, hS2, root_relations⟩ := hS
  by_cases hη : η = 0
  · have h0 : V (S.w d) u η = 0 := by simp [V, hη]
    rw [h0]
    exact zero_le
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have eva_108 := hu.ne
  have h_le_5681 : ∀ i, S.wei_121 (u i) ≤ n746359 S.wei_121 u := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ i)
  have hle : ∀ i, S.w d (u i) ≤ n746359 (S.w d) u := fun i =>
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ i)
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.wei_121 (u i))
  obtain ⟨eventually_eq_of_equal_invariants, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (u i))
  change n746359 S.wei_121 u = S.wei_121 (u i0) at mul_vec_mem_kernel
  change n746359 (S.w d) u = S.w d (u eventually_eq_of_equal_invariants) at hj0
  have hex : S.w d (u 0) = n746359 (S.w d) u ∨ S.w d (u 1) = n746359 (S.w d) u ∨
      S.w d (u 2) = n746359 (S.w d) u ∨ S.w d (u 3) = n746359 (S.w d) u := by
    fin_cases eventually_eq_of_equal_invariants
    · exact Or.inl hj0.symm
    · exact Or.inr (Or.inl hj0.symm)
    · exact Or.inr (Or.inr (Or.inl hj0.symm))
    · exact Or.inr (Or.inr (Or.inr hj0.symm))
  have hw0 : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hai : ∀ i, S.w d (u i) ≠ 0 := fun i => hw0 _ (eva_108 i)
  have h_loc_1298 : n746359 (S.w d) u ≠ 0 := hj0 ▸ hai eventually_eq_of_equal_invariants
  have h_ne_zero_1229 : n746359 S.wei_121 u ≠ 0 := mul_vec_mem_kernel ▸ (Valuation.ne_zero_iff _).mpr (eva_108 i0)
  have h_le_1119 : 0 < n746359 (S.w d) u ^ 2 := pow_pos (pos_iff_ne_zero.mpr h_loc_1298) 2
  have h_lt_289 : 0 < n746359 S.wei_121 u ^ 2 := pow_pos (pos_iff_ne_zero.mpr h_ne_zero_1229) 2
  have he : S.w d η ≠ 0 := hw0 _ hη
  have hX : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk => hw0 _ (hu.off 0 k (Ne.symm hk))
  have h_loc_19026 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_loc_20328 : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hsum
  have h_loc_9940 : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hsum
  have h_mem_1088 : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [h_loc_19026, Valuation.map_neg]
  have h_loc_12645 : S.w d (u 1 + u 3) = S.w d (u 0 + u 2) := by rw [h_loc_20328, Valuation.map_neg]
  have h_loc_20796 : S.w d (u 1 + u 2) = S.w d (u 0 + u 3) := by rw [h_loc_9940, Valuation.map_neg]
  have eq_zero_or_one_2 : S.wei_121 (u 0 + u 1) = n746359 S.wei_121 u := hS1 1 (by decide)
  have h_lt_708 : S.wei_121 (u 0 + u 2) = n746359 S.wei_121 u := hS1 2 (by decide)
  have h_lt_924 : S.wei_121 (u 0 + u 3) = n746359 S.wei_121 u := hS1 3 (by decide)
  have h_loc_22253 : S.wei_121 (u 2 + u 3) = n746359 S.wei_121 u := by rw [h_loc_19026, Valuation.map_neg, eq_zero_or_one_2]
  have h_lt_1004 : S.wei_121 (u 1 + u 3) = n746359 S.wei_121 u := by rw [h_loc_20328, Valuation.map_neg, h_lt_708]
  have h_loc_22368 : S.wei_121 (u 1 + u 2) = n746359 S.wei_121 u := by rw [h_loc_9940, Valuation.map_neg, h_lt_924]
  have h_loc_268 : ∀ (g : F) k, S.wei_121 g = n746359 S.wei_121 u → S.w d g ≤ S.w d (u k) →
      S.wei_121 (u k) = n746359 S.wei_121 u := fun g k hg h =>
    le_antisymm (h_le_5681 k) (hg ▸ base_valuation_le_of_directional_le S d h)
  have h_loc_17864 : ∀ k, S.w d (u k) = n746359 (S.w d) u → S.wei_121 (u k) = n746359 S.wei_121 u := fun k h =>
    h_loc_268 (u i0) k mul_vec_mem_kernel.symm (h ▸ hle i0)
  have shear_error_le_max : ∀ (g : F) k, S.wei_121 (g + u k) = n746359 S.wei_121 u → S.wei_121 g < n746359 S.wei_121 u →
      S.wei_121 (u k) = n746359 S.wei_121 u := by
    intro g k hs hg
    have := S.wei_121.map_add g (u k)
    rw [hs] at this
    exact le_antisymm (h_le_5681 k) (le_of_le_max_of_lt this hg)
  have hpp : ∀ k l, k ≠ l → S.wei_121 (u k) = n746359 S.wei_121 u → S.wei_121 (u l) = n746359 S.wei_121 u →
      pp D (S.w d) u k l = S.w d (u k) * S.w d (u l) *
        ((S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2) := by
    intro k l exists_compatible_local_transform hk hl
    have h := norm_lt_one_of_weight_lt_one S d (hS2 k l exists_compatible_local_transform hk hl)
    have hom : S.w d (exists_integral_adjoint_separator D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
      rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
    simp only [pp, map_mul, map_pow, hom, mul_div_assoc]
  have h_le_1602 : ∀ k l, pp D (S.w d) u k l ≤ f670928 D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  obtain ⟨⟨shifted_commutator_sandwich_eq_zero, l1⟩, -, hep⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  change f670928 D (S.w d) u = pp D (S.w d) u shifted_commutator_sandwich_eq_zero l1 at hep
  have h_ne_223 : shifted_commutator_sandwich_eq_zero ≠ l1 := by
    rintro rfl
    have h0 : pp D (S.w d) u shifted_commutator_sandwich_eq_zero shifted_commutator_sandwich_eq_zero = 0 := by
      simp [pp, exists_integral_adjoint_separator, div_self (eva_108 shifted_commutator_sandwich_eq_zero)]
    rw [hep, h0] at hn
    exact absurd hn (not_lt.mpr zero_le)
  have h_loc_13082 : S.wei_121 (u shifted_commutator_sandwich_eq_zero) = n746359 S.wei_121 u ∧ S.wei_121 (u l1) = n746359 S.wei_121 u := by
    by_contra hc
    have hlt : S.wei_121 (u shifted_commutator_sandwich_eq_zero) < n746359 S.wei_121 u ∨ S.wei_121 (u l1) < n746359 S.wei_121 u := by
      rcases not_and_or.mp hc with h | h
      · exact Or.inl (lt_of_le_of_ne (h_le_5681 shifted_commutator_sandwich_eq_zero) h)
      · exact Or.inr (lt_of_le_of_ne (h_le_5681 l1) h)
    have h3 := root_relations shifted_commutator_sandwich_eq_zero l1 h_ne_223 hlt
    obtain ⟨⟨mul_106, exists_square_decomposition_of_quartic⟩, -, h_lt_475⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
    change f670928 D S.wei_121 u = pp D S.wei_121 u mul_106 exists_square_decomposition_of_quartic at h_lt_475
    rw [h_lt_475] at h3
    simp only [pp] at h3
    have h4 := norm_lt_one_of_weight_lt_one S d ((div_lt_div_iff_of_pos_right h_lt_289).mp h3)
    have h5 : pp D (S.w d) u shifted_commutator_sandwich_eq_zero l1 < pp D (S.w d) u mul_106 exists_square_decomposition_of_quartic := by
      simp only [pp]
      exact (div_lt_div_iff_of_pos_right h_le_1119).mpr h4
    exact absurd (hep ▸ h_le_1602 mul_106 exists_square_decomposition_of_quartic) (not_le.mpr h5)
  have hNN : max (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) *
      ((S.w d η * S.w d (u 0 + u 1)) ^ 7 / n746359 (S.w d) u ^ 2) ≤ o153732 D (S.w d) u := by
    unfold o153732
    by_cases hA : S.wei_121 (u 0) = n746359 S.wei_121 u ∧ S.wei_121 (u 1) = n746359 S.wei_121 u
    · by_cases hB : S.wei_121 (u 2) = n746359 S.wei_121 u ∧ S.wei_121 (u 3) = n746359 S.wei_121 u
      · rw [hpp 0 1 (by decide) hA.1 hA.2, hpp 2 3 (by decide) hB.1 hB.2, h_mem_1088]
        rcases le_total (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) with h | h
        · rw [max_eq_right h]
          exact le_max_right _ _
        · rw [max_eq_left h]
          exact le_max_left _ _
      · have hlt : S.wei_121 (u 2 * u 3) < S.wei_121 (u 0 * u 1) := by
          rw [map_mul, map_mul, hA.1, hA.2]
          refine mul_lt_sq_of_lt (h_le_5681 2) (h_le_5681 3) h_ne_zero_1229 ?_
          rcases not_and_or.mp hB with h | h
          · exact Or.inl (lt_of_le_of_ne (h_le_5681 2) h)
          · exact Or.inr (lt_of_le_of_ne (h_le_5681 3) h)
        have h := norm_lt_one_of_weight_lt_one S d hlt
        rw [map_mul, map_mul] at h
        rw [max_eq_left h.le, hpp 0 1 (by decide) hA.1 hA.2]
        exact le_max_left _ _
    · have hB : S.wei_121 (u 2) = n746359 S.wei_121 u ∧ S.wei_121 (u 3) = n746359 S.wei_121 u := by
        rcases not_and_or.mp hA with h | h
        · have h' := lt_of_le_of_ne (h_le_5681 0) h
          exact ⟨shear_error_le_max _ 2 h_lt_708 h', shear_error_le_max _ 3 h_lt_924 h'⟩
        · have h' := lt_of_le_of_ne (h_le_5681 1) h
          exact ⟨shear_error_le_max _ 2 h_loc_22368 h', shear_error_le_max _ 3 h_lt_1004 h'⟩
      have hlt : S.wei_121 (u 0 * u 1) < S.wei_121 (u 2 * u 3) := by
        rw [map_mul, map_mul, hB.1, hB.2]
        refine mul_lt_sq_of_lt (h_le_5681 0) (h_le_5681 1) h_ne_zero_1229 ?_
        rcases not_and_or.mp hA with h | h
        · exact Or.inl (lt_of_le_of_ne (h_le_5681 0) h)
        · exact Or.inr (lt_of_le_of_ne (h_le_5681 1) h)
      have h := norm_lt_one_of_weight_lt_one S d hlt
      rw [map_mul, map_mul] at h
      rw [max_eq_right h.le, hpp 2 3 (by decide) hB.1 hB.2, h_mem_1088]
      exact le_max_right _ _
  have hcontra : ∀ M, (∀ k l, k ≠ l → S.w d (u k) * S.w d (u l) *
      ((S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2) ≤ M) →
      M ≤ o153732 D (S.w d) u → False := by
    intro M hM h_loc_12930
    have := hM shifted_commutator_sandwich_eq_zero l1 h_ne_223
    rw [← hpp shifted_commutator_sandwich_eq_zero l1 h_ne_223 h_loc_13082.1 h_loc_13082.2, ← hep] at this
    exact absurd (this.trans h_loc_12930) (not_le.mpr hn)
  have tr : ∀ k l, S.w d (u k) ≤ max (S.w d (u k + u l)) (S.w d (u l)) := fun k l =>
    valuation_le_max_add_right _ _ _
  have h_lt_695 := tr 0 1
  have t10 : S.w d (u 1) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 0)) := by
    have := tr 1 0; rwa [add_comm (u 1) (u 0)] at this
  have h_lt_761 := tr 0 2
  have h_loc_10824 : S.w d (u 2) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 0)) := by
    have := tr 2 0; rwa [add_comm (u 2) (u 0)] at this
  have h_lt_1296 := tr 0 3
  have h_lt_983 : S.w d (u 3) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 0)) := by
    have := tr 3 0; rwa [add_comm (u 3) (u 0)] at this
  have h_lt_796 : S.w d (u 2) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 3)) := by
    have := tr 2 3; rwa [h_mem_1088] at this
  have h_lt_95 : S.w d (u 3) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 2)) := by
    have := tr 3 2; rwa [add_comm (u 3) (u 2), h_mem_1088] at this
  have h_lt_155 : S.w d (u 1) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 3)) := by
    have := tr 1 3; rwa [h_loc_12645] at this
  have h_lt_247 : S.w d (u 3) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 1)) := by
    have := tr 3 1; rwa [add_comm (u 3) (u 1), h_loc_12645] at this
  have h_lt_108 : S.w d (u 1) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 2)) := by
    have := tr 1 2; rwa [h_loc_20796] at this
  have h_lt_313 : S.w d (u 2) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 1)) := by
    have := tr 2 1; rwa [add_comm (u 2) (u 1), h_loc_20796] at this
  have h_loc_23662 : S.w d (u 0 + u 1) ≤ max (S.w d (u 2)) (S.w d (u 3)) := by
    rw [← h_mem_1088]; exact (S.w d).map_add _ _
  have h_le_3658 : S.w d (u 0 + u 2) ≤ max (S.w d (u 1)) (S.w d (u 3)) := by
    rw [← h_loc_12645]; exact (S.w d).map_add _ _
  have h_le_8362 : S.w d (u 0 + u 3) ≤ max (S.w d (u 1)) (S.w d (u 2)) := by
    rw [← h_loc_20796]; exact (S.w d).map_add _ _
  have extract_matrix_block : S.w d (u 0 + u 1) ≤ max (S.w d (u 0)) (S.w d (u 1)) := (S.w d).map_add _ _
  have h_lt_1223 : S.w d (u 0 + u 2) ≤ max (S.w d (u 0)) (S.w d (u 2)) := (S.w d).map_add _ _
  have h_lt_1017 : S.w d (u 0 + u 3) ≤ max (S.w d (u 0)) (S.w d (u 3)) := (S.w d).map_add _ _
  have h_le_8419 : ∀ k, S.w d (u 0 + u k) ≤ n746359 (S.w d) u := fun k =>
    ((S.w d).map_add _ _).trans (max_le (hle 0) (hle k))
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have ht : ∀ k, k ≠ 0 → S.w d (2 * u 0) < S.w d (u 0 + u k) := by
    intro k hk
    apply norm_lt_one_of_weight_lt_one S d
    rw [map_mul, hS1 k hk]
    exact (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr
      ((Valuation.ne_zero_iff _).mpr (eva_108 0))) h2).trans_le (h_le_5681 0)
  have m1 : S.w d (u 0 + u 1) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 1 = 2 * u 0 - (u 0 + u 2) - (u 0 + u 3) by linear_combination hsum]
    exact valuation_sub_sub_le_max_1 _ _ _ _
  have dot_product_singleton_words : S.w d (u 0 + u 2) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 2 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 3) by linear_combination hsum]
    exact valuation_sub_sub_le_max_1 _ _ _ _
  have ad_cube_apply_eq_ad_apply : S.w d (u 0 + u 3) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 2))) := by
    rw [show u 0 + u 3 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 2) by linear_combination hsum]
    exact valuation_sub_sub_le_max_1 _ _ _ _
  have h_loc_25078 : S.w d (u 1) ≤ S.w d (u 0 + u 1) ∨ S.w d (u 3) ≤ S.w d (u 0 + u 1) := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  have hA1 := incompatible_max_bounds (hle 0) hex h_lt_695 t10 h_loc_10824 h_lt_1296 h_lt_983 h_loc_25078
  have h_lt_271 : S.w d (u 0 + u 2) < n746359 (S.w d) u → S.w d (u 0 + u 1) = n746359 (S.w d) u →
      S.w d (u 0 + u 3) = n746359 (S.w d) u → False := by
    intro hz h1 h3
    have hex' : S.w d (u 0) = n746359 (S.w d) u ∨ S.w d (u 1) = n746359 (S.w d) u ∨
        S.w d (u 3) = n746359 (S.w d) u ∨ S.w d (u 2) = n746359 (S.w d) u := by
      rcases hex with h | h | h | h <;> simp [h]
    have log_height_ratio_le := paired_max_of_bounds (e := S.w d η) h_loc_1298 he (hX 2 (by decide)) (hle 0) (hle 1)
      (hle 3) (hle 2) hex' hz h_lt_761 h_loc_10824 h_lt_155 h_lt_247 h_le_3658 h_lt_1223
    rw [mul_comm (S.w d (u 3)) (S.w d (u 2))] at log_height_ratio_le
    refine hcontra _ (paired_product_estimate (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / n746359 (S.w d) u ^ 2) _ ?_ ?_ log_height_ratio_le.2.2.1 log_height_ratio_le.2.2.2 ?_ ?_) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h3]; exact log_height_ratio_le.1
    · simp only [h3]; exact log_height_ratio_le.2.1
    · rw [h1] at hNN; exact hNN
  have h_lt_1274 : S.w d (u 0 + u 3) < n746359 (S.w d) u → S.w d (u 0 + u 1) = n746359 (S.w d) u →
      S.w d (u 0 + u 2) = n746359 (S.w d) u → False := by
    intro hz h1 h2'
    have log_height_ratio_le := paired_max_of_bounds (e := S.w d η) h_loc_1298 he (hX 3 (by decide)) (hle 0) (hle 1)
      (hle 2) (hle 3) hex hz h_lt_1296 h_lt_983 h_lt_108 h_lt_313 h_le_8362 h_lt_1017
    refine hcontra _ (paired_product_estimate (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / n746359 (S.w d) u ^ 2) _ ?_ ?_ ?_ ?_ log_height_ratio_le.2.2.1 log_height_ratio_le.2.2.2) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h2']; exact log_height_ratio_le.1
    · simp only [h2']; exact log_height_ratio_le.2.1
    · rw [h1] at hNN; exact hNN
  have hX2 : S.w d (u 0 + u 2) = n746359 (S.w d) u := by
    by_contra h_loc_9568
    have h_lt_933 := lt_of_le_of_ne (h_le_8419 2) h_loc_9568
    have hX1 : S.w d (u 0 + u 1) = n746359 (S.w d) u := by
      by_contra h_ne_zero_93
      have h_lt_321 := lt_of_le_of_ne (h_le_8419 1) h_ne_zero_93
      have h_loc_7067 : S.w d (u 0 + u 3) < n746359 (S.w d) u := by
        refine lt_of_le_of_ne (h_le_8419 3) fun h3 => ?_
        have := ad_cube_apply_eq_ad_apply.trans_lt (max_lt ((ht 1 (by decide)).trans h_lt_321) (max_lt h_lt_321 h_lt_933))
        exact absurd h3 this.ne
      exact hA1 ⟨h_lt_321, h_lt_933, h_loc_7067⟩
    have h_le_4943 : S.w d (u 0 + u 3) = n746359 (S.w d) u := by
      by_contra h_loc_15913
      have h_loc_7067 := lt_of_le_of_ne (h_le_8419 3) h_loc_15913
      have := m1.trans_lt (max_lt ((ht 2 (by decide)).trans h_lt_933) (max_lt h_lt_933 h_loc_7067))
      exact absurd hX1 this.ne
    exact h_lt_271 h_lt_933 hX1 h_le_4943
  have h_le_4943 : S.w d (u 0 + u 3) = n746359 (S.w d) u := by
    by_contra h_loc_15913
    have h_loc_7067 := lt_of_le_of_ne (h_le_8419 3) h_loc_15913
    have hX1 : S.w d (u 0 + u 1) = n746359 (S.w d) u := by
      by_contra h_ne_zero_93
      have h_lt_321 := lt_of_le_of_ne (h_le_8419 1) h_ne_zero_93
      have := dot_product_singleton_words.trans_lt (max_lt ((ht 1 (by decide)).trans h_lt_321) (max_lt h_lt_321 h_loc_7067))
      exact absurd hX2 this.ne
    exact h_lt_1274 h_loc_7067 hX1 hX2
  have finite_group_eq : min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) ≤
      S.w d (u 0 + u 1) := by
    rcases h_loc_25078 with h | h
    · exact min_le_of_left_le (max_le (h_lt_695.trans (max_le le_rfl h)) h)
    · exact min_le_of_right_le (max_le (h_lt_796.trans (max_le le_rfl h)) h)
  have h_ne_135 : ∀ k l, k ≠ l → S.wei_121 (u k) = n746359 S.wei_121 u → S.wei_121 (u l) = n746359 S.wei_121 u →
      S.w d (u k + u l) = n746359 (S.w d) u → S.w d (u k) = n746359 (S.w d) u →
      S.w d (u 0 + u 1) ≤ S.w d (u l) →
      S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ f670928 D (S.w d) u := by
    intro k l exists_compatible_local_transform hk hl hs h_loc_21313 h_loc_4242
    calc S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u 0 + u 1)
        ≤ S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u l) := mul_le_mul_right h_loc_4242 _
      _ = S.w d (u k) * S.w d (u l) *
          ((S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2) := by
        rw [hs, h_loc_21313, ← mul_div_assoc]
        exact (normalize_seventh_power h_loc_1298 (hai l) he).symm
      _ = pp D (S.w d) u k l := (hpp k l exists_compatible_local_transform hk hl).symm
      _ ≤ f670928 D (S.w d) u := h_le_1602 k l
  have frame_sub_ne_zero : S.w d (u 1 + u 0) = S.w d (u 0 + u 1) := by rw [add_comm (u 1) (u 0)]
  have frame_endpoint_sub_ne_zero : S.w d (u 2 + u 0) = S.w d (u 0 + u 2) := by rw [add_comm (u 2) (u 0)]
  have h_loc_6294 : S.w d (u 3 + u 0) = S.w d (u 0 + u 3) := by rw [add_comm (u 3) (u 0)]
  have frame_difference_ne_zero : S.w d (u 2 + u 1) = S.w d (u 0 + u 3) := by rw [add_comm (u 2) (u 1), h_loc_20796]
  have h_loc_14526 : S.w d (u 3 + u 1) = S.w d (u 0 + u 2) := by rw [add_comm (u 3) (u 1), h_loc_12645]
  have matrix_geometry_identity : S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ f670928 D (S.w d) u := by
    rcases hex with h | h | h | h
    · rcases le_max_iff.mp h_loc_23662 with h' | h'
      · exact h_ne_135 0 2 (by decide) (h_loc_17864 0 h) (h_loc_268 _ 2 eq_zero_or_one_2 h') hX2 h h'
      · exact h_ne_135 0 3 (by decide) (h_loc_17864 0 h) (h_loc_268 _ 3 eq_zero_or_one_2 h') h_le_4943 h h'
    · rcases le_max_iff.mp h_loc_23662 with h' | h'
      · exact h_ne_135 1 2 (by decide) (h_loc_17864 1 h) (h_loc_268 _ 2 eq_zero_or_one_2 h') (h_loc_20796.trans h_le_4943) h h'
      · exact h_ne_135 1 3 (by decide) (h_loc_17864 1 h) (h_loc_268 _ 3 eq_zero_or_one_2 h') (h_loc_12645.trans hX2) h h'
    · rcases le_max_iff.mp extract_matrix_block with h' | h'
      · exact h_ne_135 2 0 (by decide) (h_loc_17864 2 h) (h_loc_268 _ 0 eq_zero_or_one_2 h') (frame_endpoint_sub_ne_zero.trans hX2) h h'
      · exact h_ne_135 2 1 (by decide) (h_loc_17864 2 h) (h_loc_268 _ 1 eq_zero_or_one_2 h') (frame_difference_ne_zero.trans h_le_4943) h h'
    · rcases le_max_iff.mp extract_matrix_block with h' | h'
      · exact h_ne_135 3 0 (by decide) (h_loc_17864 3 h) (h_loc_268 _ 0 eq_zero_or_one_2 h') (h_loc_6294.trans h_le_4943) h h'
      · exact h_ne_135 3 1 (by decide) (h_loc_17864 3 h) (h_loc_268 _ 1 eq_zero_or_one_2 h') (h_loc_14526.trans hX2) h h'
  have h_ne_zero_633 := hX 1 (by decide)
  have h_lt_611 : 0 < scaled_from_cols_weight_le (S.w d) u := by
    unfold scaled_from_cols_weight_le
    refine div_pos (lt_min ?_ ?_) (pos_iff_ne_zero.mpr h_loc_1298)
    · exact (pos_iff_ne_zero.mpr (hai 0)).trans_le (le_max_left _ _)
    · exact (pos_iff_ne_zero.mpr (hai 2)).trans_le (le_max_left _ _)
  have aev_102 : scaled_from_cols_weight_le (S.w d) u ≤ S.w d (u 0 + u 1) / n746359 (S.w d) u := by
    unfold scaled_from_cols_weight_le
    exact div_le_div₀ zero_le finite_group_eq (pos_iff_ne_zero.mpr h_loc_1298) le_rfl
  have hV : V (S.w d) u η =
      (S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * n746359 (S.w d) u ^ 10) ^ 7 := by
    unfold V
    rw [hX2, h_le_4943, max_self, max_eq_right (h_le_8419 1)]
    exact factor_seventh_power h_loc_1298 h_ne_zero_633 he
  have int_109 : S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * n746359 (S.w d) u ^ 10 ≤
      (S.w d (u 0 + u 1) / n746359 (S.w d) u) ^ 7 * f670928 D (S.w d) u ^ 2 / scaled_from_cols_weight_le (S.w d) u ^ 5 := by
    rw [← simplify_scaled_square h_loc_1298 h_ne_zero_633 he]
    exact div_le_div₀ zero_le (mul_le_mul_right (pow_le_pow_left' matrix_geometry_identity 2) _)
      (pow_pos h_lt_611 5) (pow_le_pow_left' aev_102 5)
  unfold strict_valuation_product_bounds
  refine le_max_of_le_left (le_max_of_le_right ?_)
  rw [hV]
  exact pow_le_pow_left' int_109 7

theorem mul_lt_mul_right_of_ne_zero_1 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a * c < b * c :=
  lt_of_not_ge fun h' => h.not_ge (by simpa [mul_inv_cancel_right₀ hc] using mul_le_mul_left h' c⁻¹)

theorem mul_lt_mul_of_lt_of_le_3 {a b c d : Γ} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) : a * c < b * d :=
  (mul_le_mul_right h2 a).trans_lt (mul_lt_mul_right_of_ne_zero_1 hd h1)

theorem lt_of_mul_lt_mul_right_5 {a b c : Γ} (h : a * c < b * c) : a < b :=
  lt_of_not_ge fun h' => h.not_ge (mul_le_mul_left h' c)

theorem eq_of_mul_eq_mul_right_1 {a b c : Γ} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  simpa [mul_inv_cancel_right₀ hc] using congrArg (· * c⁻¹) h

theorem base_valuation_le_of_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.wei_121 a ≤ S.wei_121 b := by
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hlg : eta_100 (S.w d a) ≤ eta_100 (S.w d b) := by
    rcases (valuation_le_iff_inv_mul_mem_comap (by simpa using ha) (by simpa using hb)).mp h with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  rw [S.size, S.size] at hlg
  rw [valuation_le_iff_inv_mul_mem_comap (by simpa using ha) (by simpa using hb), S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]
  rcases hlg.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

theorem rank_one_directional_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Com_101 D u) (wei_121 W : Valuation F Γ)
    (hdn : ∀ a b, W a ≤ W b → wei_121 a ≤ wei_121 b) (η : F) (hS : ValuativeRankOneBounds D wei_121 u η)
    (h1 : W (u 0 + u 1) < W (u 1)) (h3 : W (u 0 + u 1) < W (u 3)) :
    (∀ k, wei_121 (u k) = n746359 wei_121 u) ∧ W (u 0) = W (u 1) ∧ W (u 2) = W (u 3) := by
  have hle : ∀ k, wei_121 (u k) ≤ n746359 wei_121 u := fun k =>
    Finset.le_sup (f := fun i => wei_121 (u i)) (Finset.mem_univ k)
  have hs1 : wei_121 (u 0 + u 1) = n746359 wei_121 u := hS.1 1 (by decide)
  have e0 : W (u 0) = W (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : W (u 2) = W (u 3) := by
    have hsum := hu.eq
    simp only [Fin.sum_univ_four] at hsum
    have : u 2 = -((u 0 + u 1) + u 3) := by linear_combination hsum
    rw [this, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ h3]
  have f1 : wei_121 (u 1) = n746359 wei_121 u := le_antisymm (hle 1) (by rw [← hs1]; exact hdn _ _ h1.le)
  have map_ring_bifiltration_exp_mul_exp : wei_121 (u 3) = n746359 wei_121 u := le_antisymm (hle 3) (by rw [← hs1]; exact hdn _ _ h3.le)
  have pair_eq_code_of_equality : wei_121 (u 0) = n746359 wei_121 u := by
    rw [← f1]; exact le_antisymm (hdn _ _ e0.le) (hdn _ _ e0.ge)
  have f2 : wei_121 (u 2) = n746359 wei_121 u := by
    rw [← map_ring_bifiltration_exp_mul_exp]; exact le_antisymm (hdn _ _ e2.le) (hdn _ _ e2.ge)
  refine ⟨fun k => ?_, e0, e2⟩
  match k with
  | 0 => exact pair_eq_code_of_equality
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact map_ring_bifiltration_exp_mul_exp

theorem valuation_sub_lt {F : Type} [Field F] (v : Valuation F Γ) {x y : F} {L : Γ}
    (hx : v x < L) (hy : v y < L) : v (x - y) < L := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem div_le_one_of_le_nonzero {a c : Γ} (hc : c ≠ 0) (h : a ≤ c) : a / c ≤ 1 := by
  rw [div_eq_mul_inv]
  calc a * c⁻¹ ≤ c * c⁻¹ := mul_le_mul_left h _
    _ = 1 := mul_inv_cancel₀ hc

theorem le_of_mul_le_mul_right_7 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b :=
  le_of_not_gt fun h' => h.not_gt (mul_lt_mul_right_of_ne_zero_1 hc h')

theorem sq_lt_sq_of_lt {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  rw [sq, sq]
  exact mul_lt_mul_of_lt_of_le_3 h h.le (zero_le.trans_lt h).ne'

theorem exists_bounded_max {F : Type} [Field F] (wei_121 W : Valuation F Γ) (a b : F) {L : Γ}
    (ha : wei_121 a ≤ L) (hb : wei_121 b ≤ L) : ∃ z, W z = max (W a) (W b) ∧ wei_121 z ≤ L := by
  rcases le_total (W a) (W b) with h | h
  · exact ⟨b, (max_eq_right h).symm, hb⟩
  · exact ⟨a, (max_eq_left h).symm, ha⟩

theorem log_deriv_neg_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem valuation_lt_of_twice_bound {F : Type} [Field F] (wei_121 : Valuation F Γ) (h2 : wei_121 2 < 1) {a : F}
    {L : Γ} (hL : L ≠ 0) (ha : wei_121 a ≤ wei_121 2 * L) : wei_121 a < L :=
  ha.trans_lt (by simpa using mul_lt_mul_right_of_ne_zero_1 hL h2)

theorem valuation_lt_of_cross_mul {F : Type} [Field F] (W : Valuation F Γ) {X Y c P Q z : F}
    (hX : X * z = c * P) (hY : Y * z = c * Q) (hc : c ≠ 0) (h : W P < W Q) : W X < W Y := by
  refine lt_of_mul_lt_mul_right_5 (c := W z) ?_
  rw [← map_mul, ← map_mul, hX, hY, map_mul, map_mul, mul_comm (W c), mul_comm (W c)]
  exact mul_lt_mul_right_of_ne_zero_1 (by simpa using hc) h

theorem pair_log_deriv_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (W : Valuation F Γ) (η : F)
    (eva_108 : ∀ k, u k ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hom : ∀ k l, k ≠ l → W (exists_integral_adjoint_separator D (u k / u l)) = W η * W (u k + u l))
    (wed_100 : ∀ k, W (u k) = W (u 1)) (h2u : W (2 * u 0) < W (u 0 + u 1))
    (hn : o153732 D W u < f670928 D W u) : W (u 0 + u 1) < W (u 1 + u 3) := by
  by_contra hc
  rw [not_lt] at hc
  have h_le_7763 : W (u 0 + u 3) ≤ W (u 0 + u 1) := by
    have e : u 0 + u 3 = 2 * u 0 - (u 0 + u 1) + (u 1 + u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le h2u.le le_rfl)) hc)
  have h_loc_7251 : ∀ i j : Fin 4, i ≠ j → W (u i + u j) ≤ W (u 0 + u 1) := by
    intro i j hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 1, 1 => exact absurd rfl hij
    | 2, 2 => exact absurd rfl hij
    | 3, 3 => exact absurd rfl hij
    | 0, 1 => exact le_rfl
    | 1, 0 => rw [add_comm]
    | 2, 3 =>
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 3, 2 =>
      rw [show u 3 + u 2 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 0, 2 =>
      rw [show u 0 + u 2 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 2, 0 =>
      rw [show u 2 + u 0 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 1, 3 => exact hc
    | 3, 1 => rw [add_comm]; exact hc
    | 0, 3 => exact h_le_7763
    | 3, 0 => rw [add_comm]; exact h_le_7763
    | 1, 2 =>
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact h_le_7763
    | 2, 1 =>
      rw [show u 2 + u 1 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact h_le_7763
  have h_loc_323 : ∀ i j : Fin 4, W (exists_integral_adjoint_separator D (u i / u j)) ≤ W η * W (u 0 + u 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (eva_108 i)]
      simp [exists_integral_adjoint_separator]
    · rw [hom i j hij]
      exact mul_le_mul_right (h_loc_7251 i j hij) _
  have hpp : ∀ i j, pp D W u i j ≤ pp D W u 0 1 := by
    intro i j
    unfold pp
    rw [div_eq_mul_inv _ (n746359 W u ^ 2), div_eq_mul_inv _ (n746359 W u ^ 2)]
    refine mul_le_mul_left ?_ _
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, wed_100 i, wed_100 j, wed_100 0,
      hom 0 1 (by decide)]
    exact mul_le_mul_right (pow_le_pow_left' (h_loc_323 i j) 7) _
  have hle : f670928 D W u ≤ o153732 D W u :=
    (Finset.sup_le fun c _ => hpp c.1 c.2).trans (le_max_left _ _)
  exact absurd hn (not_lt.mpr hle)

theorem valuation_order_transfer {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Com_101 D u) (wei_121 W : Valuation F Γ) (δ q : F → F) (η : F)
    (height_linear_forms_le : ∀ a b, wei_121 a < wei_121 b → W a < W b) (hdn : ∀ a b, W a ≤ W b → wei_121 a ≤ wei_121 b)
    (h2 : wei_121 2 < 1) (h_le_6587 : (2 : F) ≠ 0) (hS : ValuativeRankOneBounds D wei_121 u η)
    (h_loc_12449 : ∀ k, wei_121 (u k) = n746359 wei_121 u) (e0 : W (u 0) = W (u 1)) (e2 : W (u 2) = W (u 3))
    (hN : SquareCornerBounds D W u) (hH : wei_121 (transfer_derivation_bounds D δ q u) < wei_121 (η * u 0) ^ 2)
    (hA : WeightedFiberEstimate 2 W δ) (hq : ∀ g, W (q g) ≤ W g ^ 2)
    (h_loc_11455 : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      W (gram_form_eq_quadratic_of_sum D δ q (g * g') h - gram_form_eq_quadratic_of_sum D δ q g h - gram_form_eq_quadratic_of_sum D δ q g' h) ≤
        W 2 * max (size D W δ g h) (size D W δ g' h) ^ 2 ∧
      W (gram_form_eq_quadratic_of_sum D δ q (-1) h - exists_integral_adjoint_separator D h ^ 2) ≤ W 2 * W (exists_integral_adjoint_separator D h) ^ 2 ∧
      W (gram_form_eq_quadratic_of_sum D δ q h h - exists_integral_adjoint_separator D h ^ 2) ≤ W 2 * W (exists_integral_adjoint_separator D h) ^ 2 ∧ (W h ≤ 1 → W (1 + h) = 1 →
        W ((1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ q g h -
          h * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D g)) ≤
        W 2 * max (W (sec_103 D δ g (1 + h))) (W (exists_integral_adjoint_separator D g)) * W (exists_integral_adjoint_separator D g))) :
    W (η ^ 2 * (u 0 + u 1)) * min (W (u 0 + u 2)) (W (u 0 + u 3)) ≤
      W (distinguished_field_element_5 D δ u) ^ 2 * W (u 1 * u 3) := by
  have eva_108 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hs1 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := eva_108 0
  have hu1 := eva_108 1
  have hu2 := eva_108 2
  have hu3 := eva_108 3
  have form_nonneg_of_mem : n746359 wei_121 u ≠ 0 := by rw [← h_loc_12449 0]; simpa using hu0
  have h_loc_2786 : wei_121 (u 0 + u 1) = n746359 wei_121 u := hS.1 1 (by decide)
  have h_loc_23893 : wei_121 (u 0 + u 2) = n746359 wei_121 u := hS.1 2 (by decide)
  have h_le_7922 : wei_121 (u 1 + u 3) = n746359 wei_121 u := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg, h_loc_23893]
  have h_loc_23721 : wei_121 (u 2 + u 3) = n746359 wei_121 u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg, h_loc_2786]
  have h_loc_20222 : ∀ k l, k ≠ l → wei_121 (exists_integral_adjoint_separator D (u k / u l) - η * (u k + u l)) < wei_121 (η * (u k + u l)) :=
    fun k l exists_compatible_local_transform => hS.2.1 k l exists_compatible_local_transform (h_loc_12449 k) (h_loc_12449 l)
  have hη : η ≠ 0 := by
    intro h
    have := h_loc_20222 0 1 (by decide)
    rw [h, zero_mul, map_zero] at this
    exact absurd this (not_lt.mpr zero_le)
  have smo_100 : wei_121 η * n746359 wei_121 u ≠ 0 := mul_ne_zero (by simpa using hη) form_nonneg_of_mem
  have hom : ∀ k l, k ≠ l → W (exists_integral_adjoint_separator D (u k / u l)) = W η * W (u k + u l) := fun k l exists_compatible_local_transform => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (height_linear_forms_le _ _ (h_loc_20222 k l exists_compatible_local_transform))
  have eq_zero_of_vanish_on_rays : ∀ k l, k ≠ l → wei_121 (exists_integral_adjoint_separator D (u k / u l)) = wei_121 η * wei_121 (u k + u l) := fun k l exists_compatible_local_transform => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (h_loc_20222 k l exists_compatible_local_transform)
  obtain ⟨U, hU⟩ : ∃ U, U = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  have h_loc_10578 : U ≠ 0 := by rw [hU]; exact div_ne_zero hu1 hu3
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rw [hb]; exact div_ne_zero hs1 hu3
  have hB : 1 + b = -u 2 / u 3 := by
    rw [hb]; field_simp; linear_combination hsum
  have hB0 : 1 + b ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have relations_hom_of_bounded_generators : exists_integral_adjoint_separator D (1 + b) = exists_integral_adjoint_separator D (u 2 / u 3) := by rw [hB, neg_div, log_deriv_neg_9]
  have h_loc_20842 : D b = -D (u 2 / u 3) := by
    have : b = -(u 2 / u 3) - 1 := by linear_combination hB
    rw [this, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_le_4979 : exists_integral_adjoint_separator D b = -(exists_integral_adjoint_separator D (u 2 / u 3)) * u 2 / (u 0 + u 1) := by
    unfold exists_integral_adjoint_separator
    rw [h_loc_20842, hb]
    field_simp
    try ring
  have h_loc_12645 : wei_121 (exists_integral_adjoint_separator D U - η * (u 1 + u 3)) < wei_121 η * n746359 wei_121 u := by
    have := h_loc_20222 1 3 (by decide); rwa [map_mul, h_le_7922, ← hU] at this
  have h_mem_1088 : wei_121 (exists_integral_adjoint_separator D (u 2 / u 3) - η * (u 2 + u 3)) < wei_121 η * n746359 wei_121 u := by
    have := h_loc_20222 2 3 (by decide); rwa [map_mul, h_loc_23721] at this
  have h_loc_10582 : exists_integral_adjoint_separator D b - η * u 2 =
      -(exists_integral_adjoint_separator D (u 2 / u 3) - η * (u 2 + u 3)) * u 2 / (u 0 + u 1) := by
    rw [h_le_4979, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum]
    field_simp
    ring
  have antilinear_part_eq : wei_121 (exists_integral_adjoint_separator D b - η * u 2) < wei_121 η * n746359 wei_121 u := by
    rw [h_loc_10582, map_div₀, map_mul, Valuation.map_neg, h_loc_12449 2, h_loc_2786, mul_div_cancel_right₀ _ form_nonneg_of_mem]
    exact h_mem_1088
  have h_lt_218 : wei_121 (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U - η * u 0) < wei_121 η * n746359 wei_121 u := by
    have e : exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U - η * u 0 =
        (exists_integral_adjoint_separator D b - η * u 2) - (exists_integral_adjoint_separator D U - η * (u 1 + u 3)) + 2 * (η * u 2) := by
      linear_combination (-η) * hsum
    rw [e]
    refine Valuation.map_add_lt _ (valuation_sub_lt _ antilinear_part_eq h_loc_12645) ?_
    apply valuation_lt_of_twice_bound wei_121 h2 smo_100
    rw [map_mul, map_mul, h_loc_12449 2]
  have h_loc_9075 : wei_121 (exists_integral_adjoint_separator D U) = wei_121 η * n746359 wei_121 u := by rw [hU, eq_zero_of_vanish_on_rays 1 3 (by decide), h_le_7922]
  have h_loc_2364 : wei_121 (exists_integral_adjoint_separator D (1 + b)) = wei_121 η * n746359 wei_121 u := by
    rw [relations_hom_of_bounded_generators, eq_zero_of_vanish_on_rays 2 3 (by decide), h_loc_23721]
  have h_loc_1963 : W (exists_integral_adjoint_separator D U) = W η * W (u 1 + u 3) := by rw [hU]; exact hom 1 3 (by decide)
  have h_loc_19871 : W (exists_integral_adjoint_separator D (1 + b)) = W η * W (u 0 + u 1) := by
    rw [relations_hom_of_bounded_generators, hom 2 3 (by decide), show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum,
      Valuation.map_neg]
  have h_loc_9991 : W (exists_integral_adjoint_separator D b) = W (η * u 3) := by
    have : W (exists_integral_adjoint_separator D b) = W (η * u 2) :=
      Valuation.map_eq_of_sub_lt _ (height_linear_forms_le _ _ (by rwa [map_mul, h_loc_12449 2]))
    rw [this, map_mul, map_mul, e2]
  have analytic_differentiability_hypothesis_1 : W (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U) = W (η * u 0) :=
    Valuation.map_eq_of_sub_lt _ (height_linear_forms_le _ _ (by rwa [map_mul, h_loc_12449 0]))
  have SeparatingCoordinateFamily : W (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, e2, div_self (by simpa using hu3)]
  have h_le_5825 : W b ≤ 1 := by
    rw [hb, map_div₀]; exact div_le_one_of_le_nonzero (by simpa using hu3) hN.2.2.le
  have h_loc_12173 : wei_121 (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, h_loc_12449 2, h_loc_12449 3, div_self form_nonneg_of_mem]
  have h_loc_9457 : wei_121 b = 1 := by rw [hb, map_div₀, h_loc_2786, h_loc_12449 3, div_self form_nonneg_of_mem]
  have h2u : W (2 * u 0) < W (u 0 + u 1) :=
    height_linear_forms_le _ _ (by rw [h_loc_2786]; exact valuation_lt_of_twice_bound wei_121 h2 form_nonneg_of_mem (by rw [map_mul, h_loc_12449 0]))
  have hK : W (u 0 + u 1) * W (u 3) < W (u 1 + u 3) * W (u 0) := by
    rw [e0]
    rcases lt_trichotomy (W (u 1)) (W (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h, mul_comm (W (u 3))]
      exact mul_lt_mul_right_of_ne_zero_1 (by simpa using hu3) hN.2.1
    · have wed_100 : ∀ k, W (u k) = W (u 1) := by
        intro k
        match k with
        | 0 => exact e0
        | 1 => rfl
        | 2 => rw [e2, h]
        | 3 => rw [h]
      have hz := pair_log_deriv_bound D u W η eva_108 hsum hom wed_100 h2u hN.1
      rw [← h]
      exact mul_lt_mul_right_of_ne_zero_1 (by simpa using hu1) hz
    · rw [Valuation.map_add_eq_of_lt_left _ h]
      exact mul_lt_mul_of_lt_of_le_3 hN.2.1 h.le (by simpa using hu1)
  have hK2 : W (u 0 + u 1) * W (u 1 + u 3) < W (u 3) * W (u 0) := by
    rw [e0]
    rcases le_total (W (u 1)) (W (u 3)) with h | h
    · have height_affine_pair_le : W (u 1 + u 3) ≤ W (u 3) := (Valuation.map_add _ _ _).trans (max_le h le_rfl)
      rw [mul_comm (W (u 3))]
      exact mul_lt_mul_of_lt_of_le_3 hN.2.1 height_affine_pair_le (by simpa using hu3)
    · have mem_base_of_mem_dvr_localizations : W (u 1 + u 3) ≤ W (u 1) := (Valuation.map_add _ _ _).trans (max_le le_rfl h)
      exact mul_lt_mul_of_lt_of_le_3 hN.2.2 mem_base_of_mem_dvr_localizations (by simpa using hu1)
  have h_loc_1336 : W (u 0 + u 1) < W (u 0) := by rw [e0]; exact hN.2.1
  obtain ⟨M', hM'⟩ : ∃ M', M' = b * (η * (u 1 + u 3)) * (η * u 0) := ⟨_, rfl⟩
  have h_loc_20652 : W (b * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U)) = W M' := by
    rw [hM']; simp only [map_mul, h_loc_1963, analytic_differentiability_hypothesis_1]
  have h_loc_5210 : wei_121 M' = (wei_121 η * n746359 wei_121 u) ^ 2 := by
    rw [hM']; simp only [map_mul, h_loc_9457, h_le_7922, h_loc_12449 0, one_mul, sq]
  have h_loc_24353 : M' * u 3 = η ^ 2 * (u 0 + u 1) * ((u 1 + u 3) * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have h_loc_4027 : M' * u 3 ^ 2 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * (u 3 * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have h_loc_23469 : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * u 0 := by
    rw [h_loc_24353]; ring
  have hc1 : η ^ 2 * (u 0 + u 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hη) hs1
  have nor_101 : η ^ 2 * (u 0 + u 1) * (u 1 + u 3) ≠ 0 := mul_ne_zero hc1 (hu.off 1 3 (by decide))
  have hqW : ∀ g, g ≠ 0 → W (q g / g ^ 2) ≤ 1 := fun g hg => by
    rw [map_div₀, map_pow]; exact div_le_one_of_le_nonzero (pow_ne_zero 2 (by simpa using hg)) (hq g)
  have hqd0 : ∀ g y, g ≠ 0 → wei_121 (q g / g ^ 2 * y) ≤ wei_121 y := fun g y hg => by
    rw [map_mul]
    have h1 : wei_121 (q g) ≤ wei_121 (g ^ 2) := hdn _ _ (by rw [map_pow]; exact hq g)
    have h3 : wei_121 (q g / g ^ 2) ≤ 1 := by
      rw [map_div₀]; exact div_le_one_of_le_nonzero (by simpa using pow_ne_zero 2 hg) h1
    exact (mul_le_mul_left h3 _).trans_eq (one_mul _)
  have adjoint_translation_formula : W ((1 + b) ^ 2 * exists_integral_adjoint_separator D (1 + b) ^ 2) < W M' := by
    have e : W ((1 + b) ^ 2 * exists_integral_adjoint_separator D (1 + b) ^ 2) = W ((η * (u 0 + u 1)) ^ 2) := by
      simp only [map_mul, map_pow, SeparatingCoordinateFamily, h_loc_19871, one_pow, one_mul]
    rw [e]
    refine valuation_lt_of_cross_mul W (z := u 3) (P := (u 0 + u 1) * u 3) (Q := (u 1 + u 3) * u 0)
      (by ring) h_loc_24353 hc1 ?_
    rw [map_mul, map_mul]; exact hK
  have prime_local_pairing_lower_bounds : W (b ^ 2 * (q U / U ^ 2 * exists_integral_adjoint_separator D b ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q U / U ^ 2 * exists_integral_adjoint_separator D b ^ 2)) ≤ W (b ^ 2 * (η * u 3) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q U / U ^ 2), map_pow W (exists_integral_adjoint_separator D b), h_loc_9991,
        map_mul W (b ^ 2), map_pow W (η * u 3)]
      exact mul_le_mul_right ((mul_le_mul_left (hqW U h_loc_10578) _).trans_eq (one_mul _)) _
    refine e.trans_lt (valuation_lt_of_cross_mul W (z := u 3) (P := (u 0 + u 1) * u 3)
      (Q := (u 1 + u 3) * u 0) ?_ h_loc_24353 hc1 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK
  have prime_finset_condition_6 : W (b ^ 2 * (q b / b ^ 2 * exists_integral_adjoint_separator D U ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q b / b ^ 2 * exists_integral_adjoint_separator D U ^ 2)) ≤ W (b ^ 2 * (η * (u 1 + u 3)) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q b / b ^ 2), map_pow W (exists_integral_adjoint_separator D U), h_loc_1963,
        map_mul W (b ^ 2), map_pow W (η * (u 1 + u 3)), map_mul W η]
      exact mul_le_mul_right ((mul_le_mul_left (hqW b analytic_polynomial_condition_of_special_linear) _).trans_eq (one_mul _)) _
    refine e.trans_lt (valuation_lt_of_cross_mul W (z := u 3 ^ 2) (P := (u 0 + u 1) * (u 1 + u 3))
      (Q := u 3 * u 0) ?_ h_loc_4027 nor_101 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK2
  have prime_measure_bound_condition_1 : W (b ^ 2 * (exists_integral_adjoint_separator D U * exists_integral_adjoint_separator D b)) < W M' := by
    have e : W (b ^ 2 * (exists_integral_adjoint_separator D U * exists_integral_adjoint_separator D b)) = W (b ^ 2 * ((η * (u 1 + u 3)) * (η * u 3))) := by
      rw [map_mul W (b ^ 2), map_mul W (exists_integral_adjoint_separator D U), h_loc_1963, h_loc_9991, ← map_mul W η (u 1 + u 3),
        ← map_mul W (η * (u 1 + u 3)) (η * u 3), ← map_mul W (b ^ 2)]
    rw [e]
    refine valuation_lt_of_cross_mul W (z := u 3) (P := u 0 + u 1) (Q := u 0) ?_ h_loc_23469 nor_101 h_loc_1336
    rw [hb]; field_simp; try ring
  have h_le_7456 : transfer_derivation_bounds D δ q u = gram_form_eq_quadratic_of_sum D δ q (-1 * U) (1 + b) := by
    unfold transfer_derivation_bounds; rw [hB, hU, neg_one_mul, neg_div, neg_div]
  obtain ⟨decode_assignment, h_arg_7778⟩ : ∃ E, E = gram_form_eq_quadratic_of_sum D δ q (-1 * U) (1 + b) - gram_form_eq_quadratic_of_sum D δ q (-1) (1 + b) -
      gram_form_eq_quadratic_of_sum D δ q U (1 + b) := ⟨_, rfl⟩
  obtain ⟨E2, h_arg_13782⟩ : ∃ E, E = gram_form_eq_quadratic_of_sum D δ q (-1) (1 + b) - exists_integral_adjoint_separator D (1 + b) ^ 2 := ⟨_, rfl⟩
  obtain ⟨finitary_prime_condition, h_arg_7585⟩ : ∃ E, E = (1 + b) ^ 2 * gram_form_eq_quadratic_of_sum D δ q U (1 + b) - b ^ 2 * gram_form_eq_quadratic_of_sum D δ q U b -
      b * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U) := ⟨_, rfl⟩
  obtain ⟨c1, c2, -, -⟩ := h_loc_11455 (-1) (1 + b) U (by norm_num) hB0 h_loc_10578
  obtain ⟨-, -, -, integer_ring_criterion_of_saturation⟩ := h_loc_11455 U b U h_loc_10578 analytic_polynomial_condition_of_special_linear h_loc_10578
  have h_le_44 := integer_ring_criterion_of_saturation h_le_5825 SeparatingCoordinateFamily
  rw [← h_arg_7778] at c1
  rw [← h_arg_13782] at c2
  rw [← h_arg_7585] at h_le_44
  simp only [size] at c1
  have prime_bound_le : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)
  have hδ1 : W (δ 1) ≤ W 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have h_loc_18390 : W (δ (-1)) ≤ W 2 := by
    have := hA.add 1 (-1)
    simp only [add_neg_cancel, prime_bound_le, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (by rwa [Valuation.map_neg]) hδ1)
  have hjm : sec_103 D δ (-1) (1 + b) * 2 = -δ (-1) * exists_integral_adjoint_separator D (1 + b) := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    try ring
  have h_le_6809 : W (sec_103 D δ (-1) (1 + b)) ≤ W (exists_integral_adjoint_separator D (1 + b)) := by
    refine le_of_mul_le_mul_right_7 (c := W 2) (by simpa using h_le_6587) ?_
    rw [← map_mul, hjm, map_mul, Valuation.map_neg, mul_comm (W (exists_integral_adjoint_separator D (1 + b)))]
    exact mul_le_mul_left h_loc_18390 _
  have h_loc_1498 : wei_121 (exists_integral_adjoint_separator D (-1)) = 0 := by simp [exists_integral_adjoint_separator]
  have number_field_polynomial_4 : ∀ L', wei_121 η * n746359 wei_121 u ≤ L' → wei_121 (sec_103 D δ U (1 + b)) ≤ L' → wei_121 decode_assignment ≤ wei_121 2 * L' ^ 2 := by
    intro L' hL hj
    have h_le_1496 : wei_121 (exists_integral_adjoint_separator D (1 + b)) ≤ L' := h_loc_2364.le.trans hL
    obtain ⟨map_zeta_ratio_inv_action, coordinate_height_bound_one, h_loc_1255⟩ := exists_bounded_max wei_121 W (exists_integral_adjoint_separator D (-1)) (exists_integral_adjoint_separator D (1 + b))
      (by rw [h_loc_1498]; exact zero_le) h_le_1496
    obtain ⟨determinant_product_equations_of_fintype, hz2, h_loc_9725⟩ := exists_bounded_max wei_121 W (sec_103 D δ (-1) (1 + b)) map_zeta_ratio_inv_action
      ((hdn _ _ h_le_6809).trans h_le_1496) h_loc_1255
    obtain ⟨unit_equation_ratio_height_le, hz3, h_arg_4151⟩ := exists_bounded_max wei_121 W (exists_integral_adjoint_separator D U) (exists_integral_adjoint_separator D (1 + b))
      (h_loc_9075.le.trans hL) h_le_1496
    obtain ⟨four_tuple_coordinates, h_loc_4792, h_arg_11172⟩ := exists_bounded_max wei_121 W (sec_103 D δ U (1 + b)) unit_equation_ratio_height_le hj h_arg_4151
    obtain ⟨h_loc_6351, h_loc_2100, h_arg_2457⟩ := exists_bounded_max wei_121 W determinant_product_equations_of_fintype four_tuple_coordinates h_loc_9725 h_arg_11172
    rw [← coordinate_height_bound_one, ← hz2, ← hz3, ← h_loc_4792, ← h_loc_2100] at c1
    have := hdn _ _ (c1.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * h_loc_6351 ^ 2))
    rw [map_mul, map_pow] at this
    exact this.trans (mul_le_mul_right (pow_le_pow_left' h_arg_2457 2) _)
  have double_block_equiv_1 : wei_121 E2 ≤ wei_121 2 * (wei_121 η * n746359 wei_121 u) ^ 2 := by
    have := hdn _ _ (c2.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * exists_integral_adjoint_separator D (1 + b) ^ 2))
    rwa [map_mul, map_pow, h_loc_2364] at this
  have submodule_criterion_eq : ∀ L', wei_121 η * n746359 wei_121 u ≤ L' → wei_121 (sec_103 D δ U (1 + b)) ≤ L' →
      wei_121 finitary_prime_condition ≤ wei_121 2 * L' * (wei_121 η * n746359 wei_121 u) := by
    intro L' hL hj
    obtain ⟨h_le_5733, h_ne_zero_6, h_arg_1488⟩ := exists_bounded_max wei_121 W (sec_103 D δ U (1 + b)) (exists_integral_adjoint_separator D U) hj
      (h_loc_9075.le.trans hL)
    rw [← h_ne_zero_6] at h_le_44
    have := hdn _ _ (h_le_44.trans_eq (by rw [map_mul, map_mul]) : _ ≤ W (2 * h_le_5733 * exists_integral_adjoint_separator D U))
    rw [map_mul, map_mul, h_loc_9075] at this
    exact this.trans (mul_le_mul_left (mul_le_mul_right h_arg_1488 _) _)
  have h_ne_zero_173 : wei_121 (transfer_derivation_bounds D δ q u) < (wei_121 η * n746359 wei_121 u) ^ 2 := by
    have := hH; rwa [map_mul, h_loc_12449 0] at this
  have h_loc_132 : wei_121 (sec_103 D δ U (1 + b)) ≤ wei_121 η * n746359 wei_121 u := by
    by_contra hc
    rw [not_le] at hc
    have hj0 : wei_121 (sec_103 D δ U (1 + b)) ≠ 0 := (zero_le.trans_lt hc).ne'
    have hsq : (wei_121 η * n746359 wei_121 u) ^ 2 < wei_121 (sec_103 D δ U (1 + b)) ^ 2 := sq_lt_sq_of_lt hc
    have e : sec_103 D δ U (1 + b) ^ 2 = transfer_derivation_bounds D δ q u - decode_assignment - exists_integral_adjoint_separator D (1 + b) ^ 2 - E2 -
        (q U / U ^ 2 * exists_integral_adjoint_separator D (1 + b) ^ 2 + q (1 + b) / (1 + b) ^ 2 * exists_integral_adjoint_separator D U ^ 2 +
          exists_integral_adjoint_separator D U * exists_integral_adjoint_separator D (1 + b)) := by
      rw [h_arg_7778, h_arg_13782, h_le_7456]; unfold gram_form_eq_quadratic_of_sum; ring
    have hlt : wei_121 (sec_103 D δ U (1 + b) ^ 2) < wei_121 (sec_103 D δ U (1 + b)) ^ 2 := by
      rw [e]
      refine valuation_sub_lt _ (valuation_sub_lt _ (valuation_sub_lt _
        (valuation_sub_lt _ (h_ne_zero_173.trans hsq) ?_) ?_) ?_) ?_
      · exact valuation_lt_of_twice_bound wei_121 h2 (pow_ne_zero 2 hj0) (number_field_polynomial_4 _ hc.le le_rfl)
      · rw [map_pow, h_loc_2364]; exact hsq
      · exact (valuation_lt_of_twice_bound wei_121 h2 (pow_ne_zero 2 smo_100) double_block_equiv_1).trans hsq
      · refine lt_of_le_of_lt ?_ hsq
        refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
        · exact (hqd0 _ _ h_loc_10578).trans (le_of_eq (by rw [map_pow, h_loc_2364]))
        · exact (hqd0 _ _ hB0).trans (le_of_eq (by rw [map_pow, h_loc_9075]))
        · exact le_of_eq (by rw [map_mul, h_loc_9075, h_loc_2364, sq])
    rw [map_pow] at hlt
    exact lt_irrefl _ hlt
  have local_valuation_transfer_of_variable_family : b ^ 2 * sec_103 D δ U b ^ 2 = -(b * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U)) +
      ((1 + b) ^ 2 * transfer_derivation_bounds D δ q u - (1 + b) ^ 2 * decode_assignment - (1 + b) ^ 2 * exists_integral_adjoint_separator D (1 + b) ^ 2 -
        (1 + b) ^ 2 * E2 - finitary_prime_condition - b ^ 2 * (q U / U ^ 2 * exists_integral_adjoint_separator D b ^ 2) -
        b ^ 2 * (q b / b ^ 2 * exists_integral_adjoint_separator D U ^ 2) - b ^ 2 * (exists_integral_adjoint_separator D U * exists_integral_adjoint_separator D b)) := by
    rw [h_arg_7778, h_arg_13782, h_arg_7585, h_le_7456]; unfold gram_form_eq_quadratic_of_sum; ring
  have h_loc_17831 : ∀ x, wei_121 ((1 + b) ^ 2 * x) = wei_121 x := fun x => by
    rw [map_mul, map_pow, h_loc_12173, one_pow, one_mul]
  have T1 : W ((1 + b) ^ 2 * transfer_derivation_bounds D δ q u) < W M' :=
    height_linear_forms_le _ _ (by rw [h_loc_17831, h_loc_5210]; exact h_ne_zero_173)
  have multivariate_polynomial_condition_29 : W ((1 + b) ^ 2 * decode_assignment) < W M' := by
    refine height_linear_forms_le _ _ ?_
    rw [h_loc_17831, h_loc_5210]
    exact valuation_lt_of_twice_bound wei_121 h2 (pow_ne_zero 2 smo_100) (number_field_polynomial_4 _ le_rfl h_loc_132)
  have AdjointGeneratingTriple : W ((1 + b) ^ 2 * E2) < W M' :=
    height_linear_forms_le _ _ (by rw [h_loc_17831, h_loc_5210]; exact valuation_lt_of_twice_bound wei_121 h2 (pow_ne_zero 2 smo_100) double_block_equiv_1)
  have T5 : W finitary_prime_condition < W M' :=
    height_linear_forms_le _ _ (by
      rw [h_loc_5210]
      exact valuation_lt_of_twice_bound wei_121 h2 (pow_ne_zero 2 smo_100)
        ((submodule_criterion_eq _ le_rfl h_loc_132).trans_eq (by rw [mul_assoc, sq])))
  have hR := valuation_sub_lt W (valuation_sub_lt W (valuation_sub_lt W
    (valuation_sub_lt W (valuation_sub_lt W (valuation_sub_lt W
      (valuation_sub_lt W T1 multivariate_polynomial_condition_29) adjoint_translation_formula) AdjointGeneratingTriple) T5) prime_local_pairing_lower_bounds) prime_finset_condition_6) prime_measure_bound_condition_1
  have h_loc_14002 : W (b ^ 2 * sec_103 D δ U b ^ 2) = W M' := by
    rw [local_valuation_transfer_of_variable_family, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, h_loc_20652]
    rwa [Valuation.map_neg, h_loc_20652]
  have h_inj_43 : distinguished_field_element_5 D δ u = (u 0 + u 1) * sec_103 D δ U b / (u 1 * u 3) := by
    unfold distinguished_field_element_5; rw [← hU, ← hb]
  have e1 : distinguished_field_element_5 D δ u ^ 2 * (u 1 * u 3) * u 1 = b ^ 2 * sec_103 D δ U b ^ 2 * u 3 := by
    rw [h_inj_43, hb]; field_simp; try ring
  have h_loc_9570 : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 0 + u 2) * -u 0 := by
    rw [h_loc_24353]; linear_combination (η ^ 2 * (u 0 + u 1) * u 0) * hsum
  have key : W (distinguished_field_element_5 D δ u ^ 2 * (u 1 * u 3)) = W (η ^ 2 * (u 0 + u 1)) * W (u 0 + u 2) := by
    apply eq_of_mul_eq_mul_right_1 (c := W (u 1)) (by simpa using hu1)
    rw [← map_mul W (distinguished_field_element_5 D δ u ^ 2 * (u 1 * u 3)) (u 1), e1,
      map_mul W (b ^ 2 * sec_103 D δ U b ^ 2) (u 3), h_loc_14002, ← map_mul W M' (u 3), h_loc_9570,
      map_mul W (η ^ 2 * (u 0 + u 1) * (u 0 + u 2)) (-u 0),
      map_mul W (η ^ 2 * (u 0 + u 1)) (u 0 + u 2), Valuation.map_neg, e0]
  rw [← map_pow, ← map_mul W (distinguished_field_element_5 D δ u ^ 2) (u 1 * u 3), key]
  exact mul_le_mul_right (min_le_left _ _) _

theorem directional_quadratic_estimate_3 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q : S.Dir → F → F) (hF : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (η : F)
    (hS : ValuativeRankOneBounds D S.wei_121 u η) (eval2_smul_of_is_homogeneous : projective_point_field_condition D S q u η) (d : S.Dir) (hN : SquareCornerBounds D (S.w d) u) :
    S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (distinguished_field_element_5 D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3) := by
  have hdn : ∀ a b, S.w d a ≤ S.w d b → S.wei_121 a ≤ S.wei_121 b := fun a b h => base_valuation_le_of_comparison S d h
  have height_linear_forms_le : ∀ a b, S.wei_121 a < S.wei_121 b → S.w d a < S.w d b := fun a b h => norm_lt_one_of_weight_lt_one S d h
  obtain ⟨h_loc_12449, e0, e2⟩ := rank_one_directional_comparison D u hu S.wei_121 (S.w d) hdn η hS hN.2.1 hN.2.2
  have h_le_6587 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hH := eval2_smul_of_is_homogeneous h_loc_12449 1 d
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hH
  exact valuation_order_transfer D u hu S.wei_121 (S.w d) (S.δ d) (q d) η height_linear_forms_le hdn (by simpa using S.small)
    h_le_6587 hS h_loc_12449 e0 e2 hN hH (S.ap d) (hF d).bound
    (hL.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) (direction_weight_lt_one S d) (S.ap d) (hF d))

theorem max_factor_bound {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (e x1 cubic_parameter_bound m M a1 a2 a3 b c A J P : G) (hmM : m + M = x1 + cubic_parameter_bound) (hM1 : x1 ≤ M) (hM3 : cubic_parameter_bound ≤ M)
    (h_loc_10337 : M = x1 ∨ M = cubic_parameter_bound) (hbc : b + c = a2 + a3) (h_loc_24499 : c ≤ A) (hA : A = a1 ∨ A = a2 ∨ A = a3)
    (hj : 2 • e + a1 + b ≤ 2 • J + (x1 + cubic_parameter_bound))
    (hei_103 : x1 + x1 + 7 • (e + a1) - 2 • M ≤ P) (h23 : cubic_parameter_bound + cubic_parameter_bound + 7 • (e + a1) - 2 • M ≤ P)
    (h_ne_143 : x1 + cubic_parameter_bound + 7 • (e + a2) - 2 • M ≤ P) (h_loc_5483 : x1 + cubic_parameter_bound + 7 • (e + a3) - 2 • M ≤ P) :
    98 • e + 28 • (a1 + a2 + a3) + 14 • A ≤
      6 • (m - M + P) + 8 • (x1 + x1 + cubic_parameter_bound + cubic_parameter_bound + 7 • J + 3 • M) := by
  have hP : x1 + cubic_parameter_bound + 7 • (e + A) - 2 • M ≤ P := by
    rcases hA with rfl | rfl | rfl
    · rcases h_loc_10337 with rfl | rfl
      · refine le_trans ?_ hei_103
        gcongr
      · refine le_trans ?_ h23
        gcongr
    · exact h_ne_143
    · exact h_loc_5483
  rw [← sub_nonneg]
  have key : 6 • (m - M + P) + 8 • (x1 + x1 + cubic_parameter_bound + cubic_parameter_bound + 7 • J + 3 • M) -
      (98 • e + 28 • (a1 + a2 + a3) + 14 • A) =
      6 • (P - (x1 + cubic_parameter_bound + 7 • (e + A) - 2 • M)) + 28 • (2 • J + (x1 + cubic_parameter_bound) - (2 • e + a1 + b)) +
        28 • (A - c) + 6 • (m + M - (x1 + cubic_parameter_bound)) - 28 • (a2 + a3 - (b + c)) := by
    abel
  rw [key, hmM, hbc, sub_self, sub_self, smul_zero, smul_zero, add_zero, sub_zero]
  exact add_nonneg (add_nonneg (nsmul_nonneg (sub_nonneg.2 hP) _)
    (nsmul_nonneg (sub_nonneg.2 hj) _)) (nsmul_nonneg (sub_nonneg.2 h_loc_24499) _)

theorem exists_lex_representative {e : Γ} (he : e ≠ 0) :
    ∃ E : ℝ ×ₗ ℤ, e = ((Multiplicative.ofAdd E : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨E, h⟩ := WithZero.ne_zero_iff_exists.mp he
  exact ⟨Multiplicative.toAdd E, h.symm⟩

theorem product_factor_comparison (e x1 cubic_parameter_bound a1 a2 a3 J P : Γ) (he : e ≠ 0) (h1 : x1 ≠ 0) (h3 : cubic_parameter_bound ≠ 0)
    (harnack_imaginary_part : a1 ≠ 0) (polynomial_differentiation : a2 ≠ 0) (analytic_germ_condition_holds : a3 ≠ 0)
    (hj : e ^ 2 * a1 * min a2 a3 ≤ J ^ 2 * (x1 * cubic_parameter_bound))
    (hei_103 : x1 * x1 * (e * a1) ^ 7 / max x1 cubic_parameter_bound ^ 2 ≤ P)
    (h23 : cubic_parameter_bound * cubic_parameter_bound * (e * a1) ^ 7 / max x1 cubic_parameter_bound ^ 2 ≤ P)
    (h_ne_143 : x1 * cubic_parameter_bound * (e * a2) ^ 7 / max x1 cubic_parameter_bound ^ 2 ≤ P)
    (h_loc_5483 : x1 * cubic_parameter_bound * (e * a3) ^ 7 / max x1 cubic_parameter_bound ^ 2 ≤ P) :
    e ^ 98 * (a1 * a2 * a3) ^ 28 * max a1 (max a2 a3) ^ 14 ≤
      (min x1 cubic_parameter_bound / max x1 cubic_parameter_bound * P) ^ 6 * (x1 * x1 * cubic_parameter_bound * cubic_parameter_bound * J ^ 7 * max x1 cubic_parameter_bound ^ 3) ^ 8 := by
  have analytic_polynomial_condition_of_special_linear : min a2 a3 ≠ 0 := by rcases min_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hc0 : max a2 a3 ≠ 0 := by rcases max_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hm0 : min x1 cubic_parameter_bound ≠ 0 := by rcases min_choice x1 cubic_parameter_bound with h | h <;> rw [h] <;> assumption
  have first_period_eq : max x1 cubic_parameter_bound ≠ 0 := by rcases max_choice x1 cubic_parameter_bound with h | h <;> rw [h] <;> assumption
  have h_ne_zero_861 : max a1 (max a2 a3) ≠ 0 := by
    rcases max_choice a1 (max a2 a3) with h | h <;> rw [h] <;> assumption
  have blo_104 : J ≠ 0 := by
    rintro rfl
    have : e ^ 2 * a1 * min a2 a3 = 0 := le_antisymm (by simpa using hj) zero_le
    simp [he, harnack_imaginary_part, analytic_polynomial_condition_of_special_linear] at this
  have hP : P ≠ 0 := by
    rintro rfl
    have : x1 * cubic_parameter_bound * (e * a2) ^ 7 / max x1 cubic_parameter_bound ^ 2 = 0 := le_antisymm h_ne_143 zero_le
    simp [he, h1, h3, polynomial_differentiation, first_period_eq] at this
  have hmM := min_mul_max x1 cubic_parameter_bound
  have hM1 : x1 ≤ max x1 cubic_parameter_bound := le_max_left _ _
  have hM3 : cubic_parameter_bound ≤ max x1 cubic_parameter_bound := le_max_right _ _
  have h_loc_10337 := max_choice x1 cubic_parameter_bound
  have hbc := min_mul_max a2 a3
  have h_loc_24499 : max a2 a3 ≤ max a1 (max a2 a3) := le_max_right _ _
  have hA : max a1 (max a2 a3) = a1 ∨ max a1 (max a2 a3) = a2 ∨ max a1 (max a2 a3) = a3 := by
    rcases max_choice a1 (max a2 a3) with h | h
    · exact Or.inl h
    · rw [h]
      rcases max_choice a2 a3 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  generalize max a1 (max a2 a3) = A at *
  generalize max a2 a3 = c at *
  generalize min a2 a3 = b at *
  generalize max x1 cubic_parameter_bound = M at *
  generalize min x1 cubic_parameter_bound = m at *
  obtain ⟨E, rfl⟩ := exists_lex_representative he
  obtain ⟨exists_minor_with_bounded_coordinates_1, rfl⟩ := exists_lex_representative h1
  obtain ⟨sum_finite_place_le_height, rfl⟩ := exists_lex_representative h3
  obtain ⟨A1, rfl⟩ := exists_lex_representative harnack_imaginary_part
  obtain ⟨A2, rfl⟩ := exists_lex_representative polynomial_differentiation
  obtain ⟨root_pairing_trichotomy_2, rfl⟩ := exists_lex_representative analytic_germ_condition_holds
  obtain ⟨J', rfl⟩ := exists_lex_representative blo_104
  obtain ⟨P', rfl⟩ := exists_lex_representative hP
  obtain ⟨m', rfl⟩ := exists_lex_representative hm0
  obtain ⟨M', rfl⟩ := exists_lex_representative first_period_eq
  obtain ⟨b', rfl⟩ := exists_lex_representative analytic_polynomial_condition_of_special_linear
  obtain ⟨c', rfl⟩ := exists_lex_representative hc0
  obtain ⟨A', rfl⟩ := exists_lex_representative h_ne_zero_861
  simp only [← WithZero.coe_mul, ← WithZero.coe_pow, ← WithZero.coe_div, ← ofAdd_add,
    ← ofAdd_nsmul, ← ofAdd_sub, WithZero.coe_le_coe, Multiplicative.ofAdd_le, WithZero.coe_inj,
    EmbeddingLike.apply_eq_iff_eq] at *
  exact max_factor_bound E exists_minor_with_bounded_coordinates_1 sum_finite_place_le_height m' M' A1 A2 root_pairing_trichotomy_2 b' c' A' J' P' hmM hM1 hM3 h_loc_10337 hbc h_loc_24499 hA hj
    hei_103 h23 h_ne_143 h_loc_5483

theorem quartic_bound_of_square_corners {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (η : F) (hS : ValuativeRankOneBounds D S.wei_121 u η)
    (d : S.Dir) (hN : SquareCornerBounds D (S.w d) u)
    (hj : S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (distinguished_field_element_5 D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3)) :
    V (S.w d) u η ≤ strict_valuation_product_bounds D (S.w d) (S.δ d) u := by
  obtain ⟨hnn, h_arg_3110, h_arg_4463⟩ := hN
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hw0 : S.w d (u 0) = S.w d (u 1) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have h_loc_20288 : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have exists_norm_reduction : S.w d (u 2) = S.w d (u 3) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 2 + u 3) (y := -u 3)
      (by rw [Valuation.map_neg, h_loc_20288]; exact h_arg_4463)
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have hlt : ∀ k, S.w d (u 0 + u 1) < S.w d (u k) := by
    intro k
    fin_cases k
    · simpa [hw0] using h_arg_3110
    · simpa using h_arg_3110
    · simpa [exists_norm_reduction] using h_arg_4463
    · simpa using h_arg_4463
  have h_loc_12449 : ∀ k, S.wei_121 (u k) = n746359 S.wei_121 u := by
    intro k
    refine le_antisymm (Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ k)) ?_
    by_contra hc
    replace hc := lt_of_not_ge hc
    rw [← hS.1 1 (by decide)] at hc
    exact lt_asymm (hlt k) (norm_lt_one_of_weight_lt_one S d hc)
  have hom : ∀ k l, k ≠ l → S.w d (exists_integral_adjoint_separator D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    intro k l exists_compatible_local_transform
    have h := norm_lt_one_of_weight_lt_one S d (hS.2.1 k l exists_compatible_local_transform (h_loc_12449 k) (h_loc_12449 l))
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
  have hpp : ∀ k l, k ≠ l → pp D (S.w d) u k l =
      S.w d (u k) * S.w d (u l) * (S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2 := by
    intro k l exists_compatible_local_transform
    simp only [pp, map_mul, map_pow, hom k l exists_compatible_local_transform]
  have hep : ∀ k l, pp D (S.w d) u k l ≤ f670928 D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  have hnA : n746359 (S.w d) u = max (S.w d (u 1)) (S.w d (u 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, exists_norm_reduction]
    · exact max_le (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3))
  have aev_102 : scaled_from_cols_weight_le (S.w d) u = min (S.w d (u 1)) (S.w d (u 3)) / n746359 (S.w d) u := by
    simp only [scaled_from_cols_weight_le, hw0, exists_norm_reduction, max_self]
  refine le_max_of_le_right (le_max_of_le_left ?_)
  simp only [w_arith.LevelSeven_1.valuation_threshold_1, show SquareCornerBounds D (S.w d) u from ⟨hnn, h_arg_3110, h_arg_4463⟩, ↓reduceIte]
  by_cases he : S.w d η = 0
  · simp [V, he]
  have hx : ∀ k, S.w d (u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hu.ne k)
  have ha : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk =>
    (Valuation.ne_zero_iff _).mpr (hu.off 0 k hk.symm)
  simp only [map_mul, map_pow] at hj
  have hei_103 := hep 0 1
  rw [hpp 0 1 (by decide), hw0, hnA] at hei_103
  have h_loc_18508 := hep 2 3
  rw [hpp 2 3 (by decide), exists_norm_reduction, h_loc_20288, hnA] at h_loc_18508
  have h_ne_143 := hep 0 2
  rw [hpp 0 2 (by decide), hw0, exists_norm_reduction, hnA] at h_ne_143
  have h_loc_5483 := hep 0 3
  rw [hpp 0 3 (by decide), hw0, hnA] at h_loc_5483
  rw [aev_102, hnA, Fin.prod_univ_four]
  simp only [V, map_mul, map_pow]
  rw [hw0, exists_norm_reduction]
  exact product_factor_comparison _ _ _ _ _ _ _ _ he (hx 1) (hx 3) (ha 1 (by decide)) (ha 2 (by decide))
    (ha 3 (by decide)) hj hei_103 h_loc_18508 h_ne_143 h_loc_5483

theorem swap_one_succ_zero (i : Fin 3) : swap (1 : Fin 4) i.succ 0 = 0 :=
  swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm

theorem tuple_max_perm_invariant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm k))
    simpa using this

theorem pp_comp_perm_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (k l : Fin 4) :
    pp D w (u ∘ σ) k l = pp D w u (σ k) (σ l) := by
  unfold w_arith.LevelSeven_1.pp
  rw [tuple_max_perm_invariant]
  rfl

theorem pair_sup_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  simp only [pp_comp_perm_3]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem quartic_value_swap {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (i : Fin 3) : V w (mul_eq_map_inv_of_inv_eq i u) η = V w u η := by
  fin_cases i
  · show V w (u ∘ swap 1 1) η = _
    rw [swap_self]
    rfl
  · show V w (u ∘ swap 1 2) η = _
    have e0 : swap (1 : Fin 4) 2 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 2 1 = 2 := by decide
    have e2 : swap (1 : Fin 4) 2 2 = 1 := by decide
    have spe_100 : swap (1 : Fin 4) 2 3 = 3 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, spe_100]
    rw [mul_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm]
  · show V w (u ∘ swap 1 3) η = _
    have e0 : swap (1 : Fin 4) 3 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 3 1 = 3 := by decide
    have e2 : swap (1 : Fin 4) 3 2 = 2 := by decide
    have spe_100 : swap (1 : Fin 4) 3 3 = 1 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, spe_100]
    have hp : w (u 0 + u 3) * w (u 0 + u 2) * w (u 0 + u 1) =
        w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) := by
      rw [mul_comm (w (u 0 + u 3)) (w (u 0 + u 2)), mul_right_comm,
        mul_comm (w (u 0 + u 2)) (w (u 0 + u 1))]
    have hm : max (w (u 0 + u 3)) (max (w (u 0 + u 2)) (w (u 0 + u 1))) =
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      rw [max_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm,
        max_comm (w (u 0 + u 3)) (w (u 0 + u 2))]
    rw [hp, hm]

theorem projective_directional_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) (i : Fin 3)
    (hu : Com_101 D u) (hS : ValuativeRankOneBounds D S.wei_121 u η) (eval2_smul_of_is_homogeneous : projective_point_field_condition D S q u η) :
    Com_101 D (mul_eq_map_inv_of_inv_eq i u) ∧ ValuativeRankOneBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) η ∧ projective_point_field_condition D S q (mul_eq_map_inv_of_inv_eq i u) η ∧
      ∀ w : Valuation F Γ, f670928 D w (mul_eq_map_inv_of_inv_eq i u) = f670928 D w u ∧ V w (mul_eq_map_inv_of_inv_eq i u) η = V w u η := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = swap 1 i.succ := ⟨_, rfl⟩
  have ht : mul_eq_map_inv_of_inv_eq i u = u ∘ τ := by rw [hτ]; rfl
  have h0 : τ 0 = 0 := by rw [hτ]; exact swap_one_succ_zero i
  have h_mem_1613 : ∀ k, τ (τ k) = k := fun k => by rw [hτ]; exact swap_apply_self _ _ _
  have eva_108 : ∀ k, k ≠ 0 → τ k ≠ 0 := fun k hk e => hk (by rw [← h_mem_1613 k, e, h0])
  refine ⟨?_, ?_, ?_, fun w => ⟨?_, quartic_value_swap w u η i⟩⟩ <;> rw [ht]
  · refine ⟨(Equiv.sum_comp τ u).trans hu.eq, fun k => hu.ne _,
      fun k l exists_compatible_local_transform => hu.off _ _ (τ.injective.ne exists_compatible_local_transform), ?_⟩
    obtain ⟨k, l, h⟩ := hu.mat_109
    exact ⟨τ k, τ l, by simp only [Function.comp_apply, h_mem_1613]; exact h⟩
  · obtain ⟨h1, h2, h3⟩ := hS
    refine ⟨fun k hk => ?_, fun k l exists_compatible_local_transform hk hl => ?_, fun k l exists_compatible_local_transform h => ?_⟩
    · rw [tuple_max_perm_invariant]
      show S.wei_121 (u (τ 0) + u (τ k)) = _
      rw [h0]
      exact h1 _ (eva_108 k hk)
    · rw [tuple_max_perm_invariant] at hk hl
      exact h2 _ _ (τ.injective.ne exists_compatible_local_transform) hk hl
    · rw [tuple_max_perm_invariant] at h
      rw [pp_comp_perm_3, pair_sup_comp_perm]
      exact h3 _ _ (τ.injective.ne exists_compatible_local_transform) h
  · intro h_loc_12449 σ d
    have h_loc_4215 : ∀ k, S.wei_121 (u k) = n746359 S.wei_121 u := fun k => by
      have := h_loc_12449 (τ k)
      rwa [tuple_max_perm_invariant, Function.comp_apply, h_mem_1613] at this
    have := eval2_smul_of_is_homogeneous h_loc_4215 (τ * σ) d
    rw [Perm.coe_mul] at this
    show S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) (u ∘ (τ ∘ σ))) < S.wei_121 (η * u (τ 0)) ^ 2
    rw [h0]
    exact this
  · exact pair_sup_comp_perm D w u τ

theorem pair_comparison_of_quartic_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (hsum : ∑ i, u i = 0) (hη : η ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (h : ∀ m : Fin 4, m ≠ 0 → w (quartic_coordinate u η m) = V w u η) :
    ∀ i j k l, i ≠ j → k ≠ l → w (u i + u j) = w (u k + u l) := by
  have hC : w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ((map_ne_zero w).mpr hη)) (pow_ne_zero _ ?_)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> refine (map_ne_zero w).mpr (hoff _ _ ?_) <;>
      decide
  have hM : ∀ m : Fin 4, m ≠ 0 →
      w (u 0 + u m) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro m hm
    have e := h m hm
    simp only [quartic_coordinate, V, map_mul, map_pow] at e
    have e2 := mul_left_cancel₀ hC e
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp e2
  have h1 := hM 1 (by decide)
  have h2 := hM 2 (by decide)
  have h3 := hM 3 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    simpa [Fin.sum_univ_four] using hsum
  have h_loc_20796 : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hs
  have h_loc_12645 : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hs
  have h_mem_1088 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have szp_100 : ∀ i j : Fin 4, i ≠ j →
      w (u i + u j) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at * <;>
      first
      | exact h1 | exact h2 | exact h3
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3)
      | (rw [h_loc_20796, Valuation.map_neg]; exact h3)
      | (rw [h_loc_12645, Valuation.map_neg]; exact h2)
      | (rw [h_mem_1088, Valuation.map_neg]; exact h1)
      | (rw [add_comm, h_loc_20796, Valuation.map_neg]; exact h3)
      | (rw [add_comm, h_loc_12645, Valuation.map_neg]; exact h2)
      | (rw [add_comm, h_mem_1088, Valuation.map_neg]; exact h1)
  intro i j k l hij exists_compatible_local_transform
  rw [szp_100 i j hij, szp_100 k l exists_compatible_local_transform]

theorem false_of_equal_sum_values {F : Type} [Field F] (w : Valuation F Γ) (a b c e : F)
    (hs : a + b + c + e = 0) (h1 : w (a + b) = w (a + c)) (h2 : w (c + e) = w (a + c))
    (hb : w b < w c) (he : w e < w a) : False := by
  have hac : w (a + c) = w (b + e) := by
    rw [← Valuation.map_neg w (a + c)]
    congr 1
    linear_combination -hs
  have hbe := w.map_add b e
  rcases le_or_gt (w c) (w a) with hca | hca
  · have hab : w (a + b) = w a := w.map_add_eq_of_lt_left (hb.trans_le hca)
    have h3 := hbe.trans_lt (max_lt (hb.trans_le hca) he)
    rw [← hac, ← h1, hab] at h3
    exact lt_irrefl _ h3
  · have hce : w (c + e) = w c := w.map_add_eq_of_lt_left (he.trans hca)
    have h3 := hbe.trans_lt (max_lt hb (he.trans hca))
    rw [← hac, ← h2, hce] at h3
    exact lt_irrefl _ h3

theorem exists_submaximal_coordinate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : DirectionalValuationData 2 K F D) (d : S.Dir) (x z : Fin 4)
    (hx : S.wei_121 (u x) = n746359 S.wei_121 u) (hz : S.wei_121 (u z) ≠ n746359 S.wei_121 u) :
    S.w d (u z) < S.w d (u x) := by
  have hle : S.wei_121 (u z) ≤ n746359 S.wei_121 u :=
    Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ z)
  exact norm_lt_one_of_weight_lt_one S d ((lt_of_le_of_ne hle hz).trans_eq hx.symm)

theorem sq_max_valuation_pos {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) :
    0 < n746359 w u ^ 2 := by
  have h0 : 0 < w (u 0) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hu.ne 0))
  have hle : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact pow_pos (h0.trans_le hle) 2

theorem pp_self_of_generic {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (x : Fin 4) :
    pp D w u x x = 0 := by
  simp [pp, exists_integral_adjoint_separator, div_self (hu.ne x)]

theorem pp_comm_indices {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (x y : Fin 4) :
    pp D w u x y = pp D w u y x := by
  unfold pp
  congr 1
  have hom : exists_integral_adjoint_separator D (u y / u x) = -exists_integral_adjoint_separator D (u x / u y) := by
    rw [← inv_div, exists_integral_adjoint_separator, exists_integral_adjoint_separator, Derivation.leibniz_inv, smul_eq_mul]
    by_cases ha : u x / u y = 0
    · simp [ha]
    · field_simp
  rw [hom, show u y * u x * (-exists_integral_adjoint_separator D (u x / u y)) ^ 7 = -(u x * u y * exists_integral_adjoint_separator D (u x / u y) ^ 7) by
    ring, Valuation.map_neg]

theorem pair_value_comp_perm_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (a b : Fin 4) : pp D w (u ∘ σ) a b = pp D w u (σ a) (σ b) := by
  have hN : n746359 w (u ∘ σ) = n746359 w u := by
    unfold n746359
    apply le_antisymm <;> apply Finset.sup_le <;> intro i _
    · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
    · simpa using Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
  simp only [pp, hN, Function.comp]

theorem equal_pair_sum_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : DirectionalValuationData 2 K F D) (η : F)
    (hS : ValuativeRankOneBounds D S.wei_121 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) (x y : Fin 4)
    (hxy : x ≠ y) (hx : S.wei_121 (u x) = n746359 S.wei_121 u) (hy : S.wei_121 (u y) = n746359 S.wei_121 u) :
    pp D (S.w d) u x y =
      S.w d (u x * u y) * (S.w d η * S.w d (u 0 + u 1)) ^ 7 / n746359 (S.w d) u ^ 2 := by
  have h2 := norm_lt_one_of_weight_lt_one S d (hS.2.1 x y hxy hx hy)
  have h3 : S.w d (exists_integral_adjoint_separator D (u x / u y)) = S.w d (η * (u x + u y)) :=
    Valuation.map_eq_of_sub_lt _ h2
  unfold pp
  simp only [map_mul, map_pow, h3]
  rw [h x y 0 1 hxy (by decide)]

theorem directional_pair_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (η : F)
    (hS : ValuativeRankOneBounds D S.wei_121 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (x x' y y' : Fin 4) (h1 : x ≠ x') (h2 : x ≠ y) (h3 : x ≠ y') (h4 : x' ≠ y)
    (h5 : x' ≠ y') (abv_100 : y ≠ y') (hs : u x + u x' + u y + u y' = 0)
    (hx : S.wei_121 (u x) = n746359 S.wei_121 u) (hy : S.wei_121 (u y) = n746359 S.wei_121 u) :
    pp D (S.w d) u x y ≤ pp D (S.w d) u x x' ∨ pp D (S.w d) u x y ≤ pp D (S.w d) u y y' := by
  by_contra hc
  push Not at hc
  obtain ⟨hc1, nor_101⟩ := hc
  have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → S.wei_121 (u a) = n746359 S.wei_121 u →
      S.wei_121 (u c) = n746359 S.wei_121 u → pp D (S.w d) u a b < pp D (S.w d) u a c →
      S.w d (u b) < S.w d (u c) := by
    intro a b c hab hac ha hc hlt
    by_cases hb : S.wei_121 (u b) = n746359 S.wei_121 u
    · rw [equal_pair_sum_estimate u S η hS d h a b hab ha hb,
        equal_pair_sum_estimate u S η hS d h a c hac ha hc] at hlt
      have hm : S.w d (u a * u b) < S.w d (u a * u c) := lt_of_not_ge fun hle =>
        hlt.not_ge (by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_left hle _) _)
      rw [map_mul, map_mul] at hm
      exact lt_of_not_ge fun hle => hm.not_ge (mul_le_mul_right hle _)
    · exact exists_submaximal_coordinate u S d c b hc hb
  have hb := key x x' y h1 h2 hx hy hc1
  have he := key y y' x abv_100 h2.symm hy hx (by rw [pp_comm_indices D u _ y x]; exact nor_101)
  exact false_of_equal_sum_values (S.w d) (u x) (u x') (u y) (u y') hs (h x x' x y h1 h2)
    (h y y' x y abv_100 h2) hb he

theorem directional_pair_bound_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (η : F)
    (hS : ValuativeRankOneBounds D S.wei_121 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (k l m n : Fin 4) (exists_compatible_local_transform : k ≠ l) (global_bound_of_local_estimates_1 : k ≠ m) (analytic_bound_of_normalizer_reduction : k ≠ n) (hlm : l ≠ m) (hln : l ≠ n)
    (hmn : m ≠ n) (hs : u k + u l + u m + u n = 0) (x y : Fin 4) (hxy : x ≠ y)
    (hx : S.wei_121 (u x) = n746359 S.wei_121 u) (hy : S.wei_121 (u y) = n746359 S.wei_121 u) :
    pp D (S.w d) u x y ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
  have fin : ∀ a b, (k = a ∧ l = b ∨ l = a ∧ k = b ∨ m = a ∧ n = b ∨ n = a ∧ m = b) →
      pp D (S.w d) u a b ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact le_max_left _ _
    · exact (pp_comm_indices D u _ _ _).le.trans (le_max_left _ _)
    · exact le_max_right _ _
    · exact (pp_comm_indices D u _ _ _).le.trans (le_max_right _ _)
  have cover : ∀ z : Fin 4, k = z ∨ l = z ∨ m = z ∨ n = z := by omega
  have cr := fun a a' b b' (h1 : a ≠ a') (h2 : a ≠ b) (h3 : a ≠ b') (h4 : a' ≠ b)
      (h5 : a' ≠ b') (abv_100 : b ≠ b') (hs' : u a + u a' + u b + u b' = 0)
      (ha : S.wei_121 (u a) = n746359 S.wei_121 u) (hb : S.wei_121 (u b) = n746359 S.wei_121 u)
      (hp : k = a ∧ l = a' ∨ l = a ∧ k = a' ∨ m = a ∧ n = a' ∨ n = a ∧ m = a')
      (hq : k = b ∧ l = b' ∨ l = b ∧ k = b' ∨ m = b ∧ n = b' ∨ n = b ∧ m = b') =>
    (directional_pair_comparison u hu S η hS d h a a' b b' h1 h2 h3 h4 h5 abv_100 hs' ha hb).elim
      (fun H => H.trans (fin a a' hp)) (fun H => H.trans (fin b b' hq))
  rcases cover x with rfl | rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | (refine fin _ _ ?_; simp; done)
    | exact cr k l m n exists_compatible_local_transform global_bound_of_local_estimates_1 analytic_bound_of_normalizer_reduction hlm hln hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr k l n m exists_compatible_local_transform analytic_bound_of_normalizer_reduction global_bound_of_local_estimates_1 hln hlm hmn.symm (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k m n exists_compatible_local_transform.symm hlm hln global_bound_of_local_estimates_1 analytic_bound_of_normalizer_reduction hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k n m exists_compatible_local_transform.symm hln hlm analytic_bound_of_normalizer_reduction global_bound_of_local_estimates_1 hmn.symm (by linear_combination hs) hx hy
        (by simp) (by simp)
    | exact cr m n k l hmn global_bound_of_local_estimates_1.symm hlm.symm analytic_bound_of_normalizer_reduction.symm hln.symm exists_compatible_local_transform (by linear_combination hs)
        hx hy (by simp) (by simp)
    | exact cr m n l k hmn hlm.symm global_bound_of_local_estimates_1.symm hln.symm analytic_bound_of_normalizer_reduction.symm exists_compatible_local_transform.symm
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m k l hmn.symm analytic_bound_of_normalizer_reduction.symm hln.symm global_bound_of_local_estimates_1.symm hlm.symm exists_compatible_local_transform
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m l k hmn.symm hln.symm analytic_bound_of_normalizer_reduction.symm hlm.symm global_bound_of_local_estimates_1.symm exists_compatible_local_transform.symm
        (by linear_combination hs) hx hy (by simp) (by simp)

theorem directional_bound_of_pair_failure {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (η : F)
    (hS : ValuativeRankOneBounds D S.wei_121 u η) (d : S.Dir) (x y : Fin 4) (hxy : x ≠ y)
    (hn : ¬ (S.wei_121 (u x) = n746359 S.wei_121 u ∧ S.wei_121 (u y) = n746359 S.wei_121 u)) :
    ∃ x' y', x' ≠ y' ∧ S.wei_121 (u x') = n746359 S.wei_121 u ∧ S.wei_121 (u y') = n746359 S.wei_121 u ∧
      pp D (S.w d) u x y < pp D (S.w d) u x' y' := by
  have valuation_lt_one_of_tendsto_zero : ∀ z, S.wei_121 (u z) ≠ n746359 S.wei_121 u → S.wei_121 (u z) < n746359 S.wei_121 u := fun z hz =>
    lt_of_le_of_ne (Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ z)) hz
  have h3 := hS.2.2 x y hxy (by
    rcases not_and_or.mp hn with h | h
    · exact Or.inl (valuation_lt_one_of_tendsto_zero x h)
    · exact Or.inr (valuation_lt_one_of_tendsto_zero y h))
  obtain ⟨⟨x', y'⟩, -, he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.wei_121 u c.1 c.2)
  have lie_bracket_eq_zero_of_ne : f670928 D S.wei_121 u = pp D S.wei_121 u x' y' := he
  have hlt : pp D S.wei_121 u x y < pp D S.wei_121 u x' y' := lie_bracket_eq_zero_of_ne ▸ h3
  have h_ne_64 : x' ≠ y' := by
    rintro rfl
    rw [pp_self_of_generic D u hu] at hlt
    exact not_lt_zero hlt
  have hf : S.wei_121 (u x') = n746359 S.wei_121 u ∧ S.wei_121 (u y') = n746359 S.wei_121 u := by
    by_contra hn'
    have h4 := hS.2.2 x' y' h_ne_64 (by
      rcases not_and_or.mp hn' with h | h
      · exact Or.inl (valuation_lt_one_of_tendsto_zero x' h)
      · exact Or.inr (valuation_lt_one_of_tendsto_zero y' h))
    exact lt_irrefl _ (h4.trans_eq lie_bracket_eq_zero_of_ne)
  refine ⟨x', y', h_ne_64, hf.1, hf.2, ?_⟩
  unfold pp at hlt ⊢
  rw [div_lt_div_iff_of_pos_right (sq_max_valuation_pos u hu _)] at hlt ⊢
  exact norm_lt_one_of_weight_lt_one S d hlt

theorem directional_bound_of_pair_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (η : F) (hS : ValuativeRankOneBounds D S.wei_121 u η)
    (d : S.Dir) (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) :
    ¬ exists_transformed_value_lt_threshold D (S.w d) u := by
  intro hz
  obtain ⟨i, hi⟩ := hz
  refine hi.not_ge ?_
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨k, l, m, n, exists_compatible_local_transform, global_bound_of_local_estimates_1, analytic_bound_of_normalizer_reduction, hlm, hln, hmn, hs, hT⟩ : ∃ k l m n : Fin 4, k ≠ l ∧
      k ≠ m ∧ k ≠ n ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ u k + u l + u m + u n = 0 ∧
      o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) = max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    fin_cases i
    · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        hsum, by simp [o153732, mul_eq_map_inv_of_inv_eq, pair_value_comp_perm_3]⟩
    · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [o153732, mul_eq_map_inv_of_inv_eq, pair_value_comp_perm_3, Equiv.swap_apply_def]⟩
    · exact ⟨0, 3, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [o153732, mul_eq_map_inv_of_inv_eq, pair_value_comp_perm_3, Equiv.swap_apply_def]⟩
  rw [hT]
  have h_loc_12449 := directional_pair_bound_1 u hu S η hS d h k l m n exists_compatible_local_transform global_bound_of_local_estimates_1 analytic_bound_of_normalizer_reduction hlm hln hmn hs
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨x, y⟩ := c
  by_cases hxy : x = y
  · subst hxy
    rw [pp_self_of_generic D u hu]
    exact zero_le
  by_cases hf : S.wei_121 (u x) = n746359 S.wei_121 u ∧ S.wei_121 (u y) = n746359 S.wei_121 u
  · exact h_loc_12449 x y hxy hf.1 hf.2
  · obtain ⟨x', y', h_ne_64, hx', hy', hlt⟩ := directional_bound_of_pair_failure u hu S η hS d x y hxy hf
    exact hlt.le.trans (h_loc_12449 x' y' h_ne_64 hx' hy')

end polynomial_valuation_condition_holds

open polynomial_valuation_condition_holds in
theorem polynomial_valuation_condition_holds : valuation_specialization_condition := by
  intro hL K F _ _ _ _ _ D u h_loc_22023 S q0 q hB hF0 hF h_le_2504 int_109 hO
  have h_le_6587 : S.wei_121 2 < 1 := by simpa using S.small
  have blo_104 := local_quadratic_estimate hL D u h_loc_22023 S.wei_121 S.δ0 q0 h_le_6587 S.mul_vec_projection hF0 S.sum_compl_eq_zero_1 h_le_2504 int_109 hO
  obtain ⟨η, hS⟩ : ∃ η, ValuativeRankOneBounds D S.wei_121 u η := by
    by_cases h_loc_12449 : ∀ k, S.wei_121 (u k) = n746359 S.wei_121 u
    · exact local_jacobian_estimate hL D u h_loc_22023 S.wei_121 S.δ0 q0 h_le_6587 S.mul_vec_projection hF0 S.sum_compl_eq_zero_1 h_le_2504 int_109 hO blo_104 h_loc_12449
    · exact local_mixed_case hL D u h_loc_22023 S.wei_121 S.δ0 q0 h_le_6587 S.mul_vec_projection hF0 S.sum_compl_eq_zero_1 h_le_2504 int_109 hO blo_104 h_loc_12449
  have eval2_smul_of_is_homogeneous := directional_quadratic_bound hL D u h_loc_22023 S q0 q hB hF0 hF h_le_2504 int_109 η hS blo_104
  have com_102 : ∀ m : Fin 4, m ≠ 0 → S.wei_121 (quartic_coordinate u η m) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u :=
    fun m hm => valuation_bound_of_jacobian_comparisons D u h_loc_22023 S.wei_121 S.δ0 η hS int_109 blo_104 m hm
  have hlo_118 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ≠ 0 := (hL.2.1 K F D u h_loc_22023 S.wei_121 S.δ0 q0 h_le_6587 S.mul_vec_projection hF0).1
  have hg0 : ∀ m : Fin 4, m ≠ 0 → quartic_coordinate u η m ≠ 0 := fun m hm h =>
    hlo_118 (by rw [← com_102 m hm, h, map_zero])
  have hη : η ≠ 0 := fun h => hg0 1 (by decide) (by simp [quartic_coordinate, h])
  have hR : ∀ d, arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u ≠ 0 := fun d =>
    (hL.2.1 K F D u h_loc_22023 (S.w d) (S.δ d) (q d) (direction_weight_lt_one S d) (S.ap d) (hF d)).1
  have hC : ∀ d, eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) :=
    hL.2.2.1 K F D u h_loc_22023 S q0 q hB hF0 hF
  have hgV : ∀ m : Fin 4, m ≠ 0 → ∀ w : Valuation F Γ, w (quartic_coordinate u η m) ≤ V w u η := by
    intro m hm w
    have hmax : w (u 0 + u m) ≤ max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      fin_cases m
      · exact absurd rfl hm
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    simp only [quartic_coordinate, V, map_mul, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hmax 14)
  have hV : ∀ d, V (S.w d) u η ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
    intro d
    by_cases hz : exists_transformed_value_lt_threshold D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨h_arg_8112, hS', h_loc_12147, hep⟩ := projective_directional_bound D S q u η i h_loc_22023 hS eval2_smul_of_is_homogeneous
      have h_loc_24579 := (hep (S.w d)).1
      have hsym := hL.2.1 K F D u h_loc_22023 (S.w d) (S.δ d) (q d) (direction_weight_lt_one S d) (S.ap d) (hF d)
      have h_loc_15015 :=
        hL.2.1 K F D (mul_eq_map_inv_of_inv_eq i u) h_arg_8112 (S.w d) (S.δ d) (q d) (direction_weight_lt_one S d) (S.ap d) (hF d)
      have hn : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) < f670928 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) := by rw [h_loc_24579]; exact hi
      have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u = strict_valuation_product_bounds D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u) := by
        rw [← hsym.2.1 (Equiv.swap 1 i.succ)]
        exact h_loc_15015.2.2 hn
      rw [h_loc_4634, ← (hep (S.w d)).2]
      by_cases hN : SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i u)
      · exact quartic_bound_of_square_corners (mul_eq_map_inv_of_inv_eq i u) h_arg_8112 S η hS' d hN
          (directional_quadratic_estimate_3 hL D (mul_eq_map_inv_of_inv_eq i u) h_arg_8112 S q hF η hS' h_loc_12147 d hN)
      · exact directional_bound_of_strict_comparison (mul_eq_map_inv_of_inv_eq i u) h_arg_8112 S η hS' d hn hN
    · refine (directional_quartic_bound u h_loc_22023 S η hS d).trans ?_
      unfold arithmetic_compatibility_of_three_comparisons
      rw [dif_neg hz]
      exact pow_le_pow_left' (le_max_left _ _) 14
  have hle : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (quartic_coordinate u η m) ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u :=
    fun m hm d => (hgV m hm _).trans (hV d)
  have h_le_7000 : ∀ m : Fin 4, m ≠ 0 → ∀ d, finsum_over_fiber_eq_base_add_ite u S d ≤ sum_109 (S.w d (quartic_coordinate u η m)) :=
    fun m hm d => height_bound_of_mul_le u S d _ (hg0 m hm) (hR d) (by rw [S.size, com_102 m hm, hC])
      (hle m hm d)
  refine ⟨directional_valuation_comparison u S (quartic_coordinate u η 1) (h_le_7000 1 (by decide)), fun exists_chain_preimage => ?_⟩
  have finite_criterion_of_specialization : ∀ m : Fin 4, m ≠ 0 → ∀ d, sum_109 (S.w d (quartic_coordinate u η m)) = 0 := by
    intro m hm
    refine sum_compl_eq_zero_of_nonneg S _ fun d => ?_
    have := h_le_7000 m hm d
    rwa [exists_chain_preimage d] at this
  have heqR : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (quartic_coordinate u η m) = arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
    intro m hm d
    refine le_antisymm (hle m hm d) ?_
    rw [valuation_le_iff_inv_mul_mem_comap (hR d) (by simpa using hg0 m hm)]
    refine Or.inr ⟨by rw [S.size, com_102 m hm, hC], ?_⟩
    rw [finite_criterion_of_specialization m hm d]
    exact (exists_chain_preimage d).ge
  have h_loc_8650 : ∀ d i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l) := fun d =>
    pair_comparison_of_quartic_max (S.w d) u η h_loc_22023.eq hη h_loc_22023.off fun m hm =>
      le_antisymm (hgV m hm _) ((hV d).trans (heqR m hm d).ge)
  exact ⟨fun d => directional_bound_of_pair_comparison u h_loc_22023 S η hS d (h_loc_8650 d), fun _ => h_loc_8650⟩

end w_arith.LevelSeven_1

import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace exists_quadratic_valuation_estimates

theorem le_of_quadratic_bounds {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem mul_le_bound {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : x * y ≤ M := by
  refine le_of_quadratic_bounds ?_
  calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := mul_pow x y 2
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem mixed_product_le {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * x * y ≤ M := by
  refine le_of_quadratic_bounds ?_
  calc (c * x * y) ^ 2 = (c * x ^ 2) * (c * y ^ 2) := by simp only [sq]; ac_rfl
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem mul_le_of_le_one_left_1 {c x M : Γ} (hc : c ≤ 1) (hx : x ≤ M) : c * x ≤ M :=
  (mul_le_of_le_one_left' hc).trans hx

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

theorem additive_defect_le (hδ : WeightedFiberEstimate 2 w δ) (g h : F) :
    w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
  simpa only [Nat.cast_ofNat] using hδ.add g h

theorem leibniz_defect_le_2 (hδ : WeightedFiberEstimate 2 w δ) (g h : F) :
    w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  simpa only [Nat.cast_ofNat] using hδ.mul g h

theorem square_derivation_error_bound (hδ : WeightedFiberEstimate 2 w δ) (g : F) :
    w (δ (g ^ 2) - g * δ g - g * δ g) ≤ w 2 * w g ^ 2 := by
  simpa only [sq] using leibniz_defect_le_2 hδ g g

theorem delta_two_sub_two_le (hδ : WeightedFiberEstimate 2 w δ) : w (δ 2 - 2) ≤ w 2 * w 2 := by
  simpa only [Nat.cast_ofNat] using hδ.prime

def det_linear_evaluations_eq_det_mul_det (δ : F → F) (t g a b r : F) : F :=
  δ g - 2 * a * δ a - 2 * t * b * δ b - b ^ 2 * δ t - 2 * δ r - 2 * r

def val (δ : F → F) (t g a b r : F) : F := a ^ 2 * t * b ^ 2 + (det_linear_evaluations_eq_det_mul_det δ t g a b r / 2) ^ 2

theorem coordinate_derivative_bound (hδ : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) {t g a b r : F} {M : Γ}
    (ha : w a ^ 2 ≤ M) (hb : w t * w b ^ 2 ≤ M) (hr : w r ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) : w (det_linear_evaluations_eq_det_mul_det δ t g a b r) ≤ w 2 * M := by
  subst hg
  have h21 : w 2 ≤ 1 := h2.le
  have ha' : w (a ^ 2) ≤ M := by rwa [map_pow]
  have hb' : w (t * b ^ 2) ≤ M := by rwa [map_mul, map_pow]
  have hs : w (a ^ 2 + t * b ^ 2) ≤ M := Valuation.map_add_le w ha' hb'
  have h_le_4404 : w (2 * r) ≤ M := by rw [map_mul]; exact mul_le_of_le_one_left_1 h21 hr
  have e : det_linear_evaluations_eq_det_mul_det δ t (a ^ 2 + t * b ^ 2 + 2 * r) a b r =
      (δ (a ^ 2 + t * b ^ 2 + 2 * r) - δ (a ^ 2 + t * b ^ 2) - δ (2 * r)) +
      (δ (a ^ 2 + t * b ^ 2) - δ (a ^ 2) - δ (t * b ^ 2)) +
      (δ (a ^ 2) - a * δ a - a * δ a) + (δ (t * b ^ 2) - t * δ (b ^ 2) - b ^ 2 * δ t) +
      t * (δ (b ^ 2) - b * δ b - b * δ b) + (δ (2 * r) - 2 * δ r - r * δ 2) +
      r * (δ 2 - 2) := by
    unfold det_linear_evaluations_eq_det_mul_det; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_)
    ?_) ?_
  · exact (additive_defect_le hδ _ _).trans (by gcongr; exact max_le hs h_le_4404)
  · exact (additive_defect_le hδ _ _).trans (by gcongr; exact max_le ha' hb')
  · exact (square_derivation_error_bound hδ a).trans (by gcongr)
  · exact (leibniz_defect_le_2 hδ t (b ^ 2)).trans (by rw [map_pow]; gcongr)
  · rw [map_mul]
    calc w t * w (δ (b ^ 2) - b * δ b - b * δ b) ≤ w t * (w 2 * w b ^ 2) := by
          gcongr; exact square_derivation_error_bound hδ b
      _ = w 2 * (w t * w b ^ 2) := mul_left_comm _ _ _
      _ ≤ w 2 * M := by gcongr
  · exact (leibniz_defect_le_2 hδ 2 r).trans (by gcongr; exact mul_le_of_le_one_left_1 h21 hr)
  · rw [map_mul]
    calc w r * w (δ 2 - 2) ≤ M * (w 2 * w 2) := mul_le_mul' hr (delta_two_sub_two_le hδ)
      _ = w 2 * (w 2 * M) := by rw [mul_comm M, mul_assoc]
      _ ≤ w 2 * M := by gcongr; exact mul_le_of_le_one_left_1 h21 le_rfl

theorem exists_bounded_preimage_mod_kernel (h2 : w 2 < 1) (h_le_6587 : (2 : F) ≠ 0) {t : F} (ht : place_parameter_condition w t) (g : F) :
    ∃ a b r : F, g = a ^ 2 + t * b ^ 2 + 2 * r ∧ w a ^ 2 ≤ w g ∧ w t * w b ^ 2 ≤ w g ∧
      w r ≤ w g := by
  obtain ⟨a, b, h⟩ := ht.2.2 g
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 h_le_6587
  have hab : w (a ^ 2 + t * b ^ 2) ≤ w g := by
    have : a ^ 2 + t * b ^ 2 = g - (g - a ^ 2 - t * b ^ 2) := by ring
    rw [this]
    exact Valuation.map_sub_le w le_rfl (h.trans (mul_le_of_le_one_left_1 h2.le le_rfl))
  rw [ht.2.1] at hab
  refine ⟨a, b, (g - a ^ 2 - t * b ^ 2) / 2, by field_simp; ring, le_of_max_le_left hab,
    le_of_max_le_right hab, ?_⟩
  rw [map_div₀, div_le_iff₀ hp, mul_comm (w g)]
  exact h

theorem max_sq_le {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem mul_max_sq_le {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem eval_two_relation_of_algebraic_coefficients {c E : F} {X M : Γ} (h : w E ≤ w 2 * X) (hc : w c * X ≤ M) :
    w (c * E) ≤ w 2 * M := by
  rw [map_mul]
  calc w c * w E ≤ w c * (w 2 * X) := by gcongr
    _ = w 2 * (w c * X) := mul_left_comm _ _ _
    _ ≤ w 2 * M := by gcongr

theorem quadratic_relation_bound_1 (h2 : w 2 < 1) (h_le_6587 : (2 : F) ≠ 0) {t : F} (ht : place_parameter_condition w t) {a' b' r x y s : F}
    {M : Γ} (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hr' : w (r + s + a' * x + t * b' * y) ≤ M) (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w x ^ 2 ≤ w 2 * M ∧ w t * w y ^ 2 ≤ w 2 * M ∧ w s ≤ M := by
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 h_le_6587
  have hN2 : max (w x ^ 2) (w t * w y ^ 2) = w 2 * w s := by
    rw [← ht.2.1, hxy, map_mul]
  have aev_102 : w s ≤ max M (max (w a' * w x) (w t * w b' * w y)) := by
    have : s = (r + s + a' * x + t * b' * y) - r - a' * x - t * b' * y := by ring
    rw [this]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w ?_ ?_) ?_) ?_
    · exact hr'.trans (le_max_left _ _)
    · exact hr.trans (le_max_left _ _)
    · rw [map_mul]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [map_mul, map_mul]; exact (le_max_right _ _).trans (le_max_right _ _)
  have nor_101 : max (w a' * w x) (w t * w b' * w y) ^ 2 ≤ M * (w 2 * w s) := by
    rw [← hN2]
    rcases le_total (w a' * w x) (w t * w b' * w y) with h | h
    · rw [max_eq_right h]
      calc (w t * w b' * w y) ^ 2 = (w t * w b' ^ 2) * (w t * w y ^ 2) := by
            simp only [sq]; ac_rfl
        _ ≤ M * _ := mul_le_mul' hb' (le_max_right _ _)
    · rw [max_eq_left h]
      calc (w a' * w x) ^ 2 = w a' ^ 2 * w x ^ 2 := mul_pow _ _ _
        _ ≤ M * _ := mul_le_mul' ha' (le_max_left _ _)
  have hNM : w 2 * w s ≤ w 2 * M := by
    set c := max (w a' * w x) (w t * w b' * w y)
    rcases le_total c M with h | h
    · gcongr; exact aev_102.trans (max_le le_rfl h)
    · have hs' : w s ≤ c := aev_102.trans (max_le h le_rfl)
      have key : c * c ≤ c * (w 2 * M) := by
        calc c * c = c ^ 2 := (sq c).symm
          _ ≤ M * (w 2 * w s) := nor_101
          _ ≤ M * (w 2 * c) := by gcongr
          _ = c * (w 2 * M) := by ac_rfl
      rcases (zero_le (a := c)).eq_or_lt with h0 | h0
      · calc w 2 * w s ≤ w 2 * c := by gcongr
          _ = 0 := by rw [← h0, mul_zero]
          _ ≤ _ := zero_le
      · have hc : c ≤ w 2 * M := le_of_mul_le_mul_left key h0
        calc w 2 * w s ≤ w 2 * c := by gcongr
          _ ≤ w 2 * (w 2 * M) := by gcongr
          _ ≤ w 2 * M := by gcongr; exact mul_le_of_le_one_left_1 h2.le le_rfl
  refine ⟨(le_max_left _ _).trans (hN2 ▸ hNM), (le_max_right _ _).trans (hN2 ▸ hNM),
    le_of_mul_le_mul_left hNM hp⟩

theorem dyadic_weighted_fiber_estimate (hδ : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) {t g a' b' r x y s : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hx : w x ^ 2 ≤ w 2 * M) (hy : w t * w y ^ 2 ≤ w 2 * M) (hs : w s ≤ M)
    (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w (det_linear_evaluations_eq_det_mul_det δ t g (a' + x) (b' + y) r - det_linear_evaluations_eq_det_mul_det δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hM : w 2 * M ≤ M := mul_le_of_le_one_left_1 h21 le_rfl
  have h_loc_19113 : w x ^ 2 ≤ M := hx.trans hM
  have h_mem_436 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := mul_le_bound ha' h_loc_19113
  have hby : w t * w b' * w y ≤ M := mixed_product_le hb' h_mem_436
  have hm : max (w a') (w x) ^ 2 ≤ M := max_sq_le ha' h_loc_19113
  have hm' : w t * max (w b') (w y) ^ 2 ≤ M := mul_max_sq_le hb' h_mem_436
  have h_loc_4199 : δ (x ^ 2 + t * y ^ 2) = δ (2 * s) := congrArg δ hxy
  have e : det_linear_evaluations_eq_det_mul_det δ t g (a' + x) (b' + y) r - det_linear_evaluations_eq_det_mul_det δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) =
      (δ (x ^ 2) - x * δ x - x * δ x) + t * (δ (y ^ 2) - y * δ y - y * δ y) +
      (δ (t * y ^ 2) - t * δ (y ^ 2) - y ^ 2 * δ t) +
      (δ (x ^ 2 + t * y ^ 2) - δ (x ^ 2) - δ (t * y ^ 2)) + (-s) * (δ 2 - 2) +
      (-1) * (δ (2 * s) - 2 * δ s - s * δ 2) +
      (-(2 * (a' + x))) * (δ (a' + x) - δ a' - δ x) +
      (-(2 * t * (b' + y))) * (δ (b' + y) - δ b' - δ y) +
      2 * (δ (r + s + a' * x + t * b' * y) - δ (r + s + a' * x) - δ (t * b' * y)) +
      2 * (δ (r + s + a' * x) - δ (r + s) - δ (a' * x)) + 2 * (δ (r + s) - δ r - δ s) +
      2 * (δ (a' * x) - a' * δ x - x * δ a') +
      2 * (δ (t * b' * y) - t * b' * δ y - y * δ (t * b')) +
      (2 * y) * (δ (t * b') - t * δ b' - b' * δ t) := by
    unfold det_linear_evaluations_eq_det_mul_det; linear_combination (-1 : F) * h_loc_4199
  rw [e]
  have hrs : w (r + s) ≤ M := Valuation.map_add_le w hr hs
  have h_loc_2160 : w (a' * x) ≤ M := by rwa [map_mul]
  have h_le_2938 : w (r + s + a' * x) ≤ M := Valuation.map_add_le w hrs h_loc_2160
  have h_ne_zero_868 : w (t * b' * y) ≤ M := by rwa [map_mul, map_mul]
  have exists_norm_reduction : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact (square_derivation_error_bound hδ x).trans (by gcongr)
  · exact eval_two_relation_of_algebraic_coefficients (square_derivation_error_bound hδ y) hy
  · exact (leibniz_defect_le_2 hδ t (y ^ 2)).trans (by rw [map_pow]; gcongr)
  · exact (additive_defect_le hδ _ _).trans (by
      gcongr; exact max_le (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
  · refine eval_two_relation_of_algebraic_coefficients (delta_two_sub_two_le hδ) ?_
    rw [Valuation.map_neg, mul_comm]; gcongr
  · refine eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ 2 s) ?_
    rw [Valuation.map_neg, Valuation.map_one, one_mul]; gcongr
  · refine eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact mul_le_bound ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine mixed_product_le ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (exists_norm_reduction (max_le h_le_2938 h_ne_zero_868))
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (exists_norm_reduction (max_le hrs h_loc_2160))
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (exists_norm_reduction (max_le hr hs))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (exists_norm_reduction hax)
  · refine eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (exists_norm_reduction ?_)
    rwa [map_mul]
  · refine eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w y * (w t * w b') = w t * w b' * w y := mul_comm _ _
      _ ≤ M := hby

section sizes
variable {X Y M c : Γ}

theorem shifted_commutator_sandwich_eq_zero (hX : X ≤ M) (hY : Y ≤ M) : c * X * Y ≤ c * M ^ 2 := by
  rw [sq, ← mul_assoc]; gcongr

theorem mul_106 (hX : X ≤ M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  (mul_le_mul' hX hY).trans_eq (by rw [sq]; ac_rfl)

theorem ad_mul_vec_eq_inclusion_mul_ad_mul_projection (hX : X ≤ c * M) (hY : Y ≤ M) : X * Y ≤ c * M ^ 2 := by
  rw [mul_comm]; exact mul_106 hY hX

theorem scaled_product_le_scaled_sq (hc : c ≤ 1) (hX : X ≤ M) (hY : Y ≤ c * M) : c * X * Y ≤ c * M ^ 2 :=
  shifted_commutator_sandwich_eq_zero hX (hY.trans (mul_le_of_le_one_left_1 hc le_rfl))

theorem connected_invariant_open_comparison (hc : c ≤ 1) (hX : X ≤ c * M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  mul_106 (hX.trans (mul_le_of_le_one_left_1 hc le_rfl)) hY

end sizes

theorem half_add_le_of_le (h_le_6587 : (2 : F) ≠ 0) {z : F} {M : Γ} (h : w z ≤ w 2 * M) : w (z / 2) ≤ M := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h_le_6587), mul_comm]; exact h

theorem lift_unique_of_jacobian (hδ : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) (h_le_6587 : (2 : F) ≠ 0) {t : F} (ht : place_parameter_condition w t)
    {g a b r a' b' r' : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M) (hr' : w r' ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) (hg' : g = a' ^ 2 + t * b' ^ 2 + 2 * r') :
    w (val δ t g a b r - val δ t g a' b' r') ≤ w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨x, rfl⟩ : ∃ x, a = a' + x := ⟨a - a', by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = b' + y := ⟨b - b', by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, r' = r + s + a' * x + t * b' * y := ⟨r' - r - a' * x - t * b' * y, by ring⟩
  have hxy : x ^ 2 + t * y ^ 2 = 2 * s := by linear_combination hg' - hg
  obtain ⟨hx, hy, hs⟩ := quadratic_relation_bound_1 h2 h_le_6587 ht ha' hb' hr hr' hxy
  have hε0 := dyadic_weighted_fiber_estimate hδ h2 (g := g) ha' hb' hr hx hy hs hxy
  have hD0 := coordinate_derivative_bound hδ h2 ha' hb' hr' hg'
  have hM : w 2 * M ≤ M := mul_le_of_le_one_left_1 h21 le_rfl
  have h_loc_19113 : w x ^ 2 ≤ M := hx.trans hM
  have h_mem_436 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := mul_le_bound ha' h_loc_19113
  have hby : w t * w b' * w y ≤ M := mixed_product_le hb' h_mem_436
  have hu : w (a' * x + t * b' * y) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, h_integrable_29⟩ : ∃ ε, det_linear_evaluations_eq_det_mul_det δ t g (a' + x) (b' + y) r =
      det_linear_evaluations_eq_det_mul_det δ t g a' b' (r + s + a' * x + t * b' * y) + 2 * (a' * x + t * b' * y) + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine half_add_le_of_le h_le_6587 ?_
    have : det_linear_evaluations_eq_det_mul_det δ t g (a' + x) (b' + y) r - det_linear_evaluations_eq_det_mul_det δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) = ε := by rw [h_integrable_29]; ring
    rwa [this] at hε0
  rw [h_integrable_29]
  generalize det_linear_evaluations_eq_det_mul_det δ t g a' b' (r + s + a' * x + t * b' * y) = D at hD0 ⊢
  have hD : w (D / 2) ≤ M := half_add_le_of_le h_le_6587 hD0
  have key : w (2 * (D / 2) * (a' * x + t * b' * y) + 2 * (D / 2) * (ε / 2) + a' ^ 2 * x ^ 2 +
      2 * (a' * x) * (t * b' * y) + (t * b' ^ 2) * (t * y ^ 2) +
      2 * (a' * x + t * b' * y) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a' ^ 2 * (t * b' * y) + 2 * (a' * x) * (t * b' ^ 2) + 2 * (a' * x) * (t * b' * y) +
      a' ^ 2 * (t * y ^ 2) + x ^ 2 * (t * b' ^ 2) + x ^ 2 * (t * y ^ 2) +
      2 * (a' * x) * (t * b' * y) + 2 * (a' * x) * (t * y ^ 2) + 2 * (t * b' * y) * x ^ 2)
      ≤ w 2 * M ^ 2 := by
    have hb2 : w t * w b' ^ 2 ≤ M := hb'
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero hD hu
    · rw [map_mul, map_mul]; exact scaled_product_le_scaled_sq h21 hD hε
    · simp only [map_mul, map_pow]; exact mul_106 ha' hx
    · simp only [map_mul]; exact shifted_commutator_sandwich_eq_zero hax hby
    · simp only [map_mul, map_pow]; exact mul_106 hb2 hy
    · rw [map_mul, map_mul]; exact scaled_product_le_scaled_sq h21 hu hε
    · rw [map_pow, sq]; exact connected_invariant_open_comparison h21 hε hε
    · simp only [map_mul, map_pow]; exact shifted_commutator_sandwich_eq_zero ha' hby
    · simp only [map_mul, map_pow]; exact shifted_commutator_sandwich_eq_zero hax hb2
    · simp only [map_mul]; exact shifted_commutator_sandwich_eq_zero hax hby
    · simp only [map_mul, map_pow]; exact mul_106 ha' hy
    · simp only [map_mul, map_pow]; exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection hx hb2
    · simp only [map_mul, map_pow]; exact connected_invariant_open_comparison h21 (hx.trans le_rfl) hy
    · simp only [map_mul]; exact shifted_commutator_sandwich_eq_zero hax hby
    · simp only [map_mul, map_pow]; exact scaled_product_le_scaled_sq h21 hax hy
    · simp only [map_mul, map_pow]; exact scaled_product_le_scaled_sq h21 hby hx
  convert key using 2
  field_simp
  ring

theorem delta_neg_add_le (hδ : WeightedFiberEstimate 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have := leibniz_defect_le_2 hδ 0 0
    simp only [map_zero, mul_zero, zero_mul, sub_zero] at this
    simpa using this
  have := additive_defect_le hδ x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  rw [← Valuation.map_neg]; convert this using 2; ring

theorem ad (hδ : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) {t g h a1 evr_100 r1 a2 blm_100 r2 : F} {M : Γ}
    (harnack_imaginary_part : w a1 ^ 2 ≤ M) (hb1 : w t * w evr_100 ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (polynomial_differentiation : w a2 ^ 2 ≤ M) (hb2 : w t * w blm_100 ^ 2 ≤ M) (rea_104 : w r2 ≤ M) :
    w (det_linear_evaluations_eq_det_mul_det δ t (g + h) (a1 + a2) (evr_100 + blm_100) (r1 + r2 + -(a1 * a2 + t * evr_100 * blm_100)) -
      (δ (g + h) - δ g - δ h) - det_linear_evaluations_eq_det_mul_det δ t g a1 evr_100 r1 - det_linear_evaluations_eq_det_mul_det δ t h a2 blm_100 r2 -
      2 * (a1 * a2 + t * evr_100 * blm_100)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hm : max (w a1) (w a2) ^ 2 ≤ M := max_sq_le harnack_imaginary_part polynomial_differentiation
  have hm' : w t * max (w evr_100) (w blm_100) ^ 2 ≤ M := mul_max_sq_le hb1 hb2
  have idempotent_1 : w a1 * w a2 ≤ M := mul_le_bound harnack_imaginary_part polynomial_differentiation
  have h_ne_zero_1195 : w t * w evr_100 * w blm_100 ≤ M := mixed_product_le hb1 hb2
  have h_le_8769 : w (a1 * a2) ≤ M := by rwa [map_mul]
  have hbb' : w (t * evr_100 * blm_100) ≤ M := by rwa [map_mul, map_mul]
  have hp : w (a1 * a2 + t * evr_100 * blm_100) ≤ M := Valuation.map_add_le w h_le_8769 hbb'
  have h_loc_5812 : w (r1 + r2) ≤ M := Valuation.map_add_le w hr1 rea_104
  have exists_norm_reduction : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  have e : det_linear_evaluations_eq_det_mul_det δ t (g + h) (a1 + a2) (evr_100 + blm_100) (r1 + r2 + -(a1 * a2 + t * evr_100 * blm_100)) -
      (δ (g + h) - δ g - δ h) - det_linear_evaluations_eq_det_mul_det δ t g a1 evr_100 r1 - det_linear_evaluations_eq_det_mul_det δ t h a2 blm_100 r2 -
      2 * (a1 * a2 + t * evr_100 * blm_100) =
      (-(2 * (a1 + a2))) * (δ (a1 + a2) - δ a1 - δ a2) +
      (-(2 * t * (evr_100 + blm_100))) * (δ (evr_100 + blm_100) - δ evr_100 - δ blm_100) +
      (-2) * (δ (r1 + r2) - δ r1 - δ r2) + 2 * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (2 * blm_100) * (δ (t * evr_100) - t * δ evr_100 - evr_100 * δ t) +
      2 * (δ (t * evr_100 * blm_100) - t * evr_100 * δ blm_100 - blm_100 * δ (t * evr_100)) +
      2 * (δ (a1 * a2 + t * evr_100 * blm_100) - δ (a1 * a2) - δ (t * evr_100 * blm_100)) +
      (-2) * (δ (-(a1 * a2 + t * evr_100 * blm_100)) + δ (a1 * a2 + t * evr_100 * blm_100)) +
      (-2) * (δ (r1 + r2 + -(a1 * a2 + t * evr_100 * blm_100)) - δ (r1 + r2) -
        δ (-(a1 * a2 + t * evr_100 * blm_100))) := by
    unfold det_linear_evaluations_eq_det_mul_det; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact mul_le_bound ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine mixed_product_le ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · refine eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) ?_
    rw [Valuation.map_neg]; exact exists_norm_reduction (max_le hr1 rea_104)
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (exists_norm_reduction idempotent_1)
  · refine eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w blm_100 * (w t * w evr_100) = w t * w evr_100 * w blm_100 := mul_comm _ _
      _ ≤ M := h_ne_zero_1195
  · refine eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (exists_norm_reduction ?_)
    rwa [map_mul]
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (exists_norm_reduction (max_le h_le_8769 hbb'))
  · refine eval_two_relation_of_algebraic_coefficients (delta_neg_add_le hδ _) ?_
    rw [Valuation.map_neg]; exact exists_norm_reduction hp
  · refine eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) ?_
    rw [Valuation.map_neg]; exact exists_norm_reduction (max_le h_loc_5812 (by rwa [Valuation.map_neg]))

theorem dyadic_weighted_fiber_bound (hδ : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) (h_le_6587 : (2 : F) ≠ 0) {t g h a1 evr_100 r1 a2 blm_100 r2 : F}
    {M : Γ} (harnack_imaginary_part : w a1 ^ 2 ≤ M) (hb1 : w t * w evr_100 ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (polynomial_differentiation : w a2 ^ 2 ≤ M) (hb2 : w t * w blm_100 ^ 2 ≤ M) (rea_104 : w r2 ≤ M)
    (hg : g = a1 ^ 2 + t * evr_100 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * blm_100 ^ 2 + 2 * r2) :
    w (val δ t (g + h) (a1 + a2) (evr_100 + blm_100) (r1 + r2 + -(a1 * a2 + t * evr_100 * blm_100)) -
      val δ t g a1 evr_100 r1 - val δ t h a2 blm_100 r2 - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
      w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  have hE := ad (g := g) (h := h) hδ h2 harnack_imaginary_part hb1 hr1 polynomial_differentiation hb2 rea_104
  have hD1 := coordinate_derivative_bound hδ h2 harnack_imaginary_part hb1 hr1 hg
  have analytic_norm_bound_eq := coordinate_derivative_bound hδ h2 polynomial_differentiation hb2 rea_104 hh
  have h_mem_1416 : ∀ {a b r : F}, w a ^ 2 ≤ M → w t * w b ^ 2 ≤ M → w r ≤ M →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ M := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact mul_le_of_le_one_left_1 h21 hr)
  have int_109 : w (δ (g + h) - δ g - δ h) ≤ w 2 * M := (additive_defect_le hδ g h).trans (by
    gcongr; exact max_le (hg ▸ h_mem_1416 harnack_imaginary_part hb1 hr1) (hh ▸ h_mem_1416 polynomial_differentiation hb2 rea_104))
  have idempotent_1 : w a1 * w a2 ≤ M := mul_le_bound harnack_imaginary_part polynomial_differentiation
  have h_ne_zero_1195 : w t * w evr_100 * w blm_100 ≤ M := mixed_product_le hb1 hb2
  have hp : w (a1 * a2 + t * evr_100 * blm_100) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, h_integrable_29⟩ : ∃ ε, det_linear_evaluations_eq_det_mul_det δ t (g + h) (a1 + a2) (evr_100 + blm_100) (r1 + r2 + -(a1 * a2 + t * evr_100 * blm_100)) =
      (δ (g + h) - δ g - δ h) + det_linear_evaluations_eq_det_mul_det δ t g a1 evr_100 r1 + det_linear_evaluations_eq_det_mul_det δ t h a2 blm_100 r2 +
      2 * (a1 * a2 + t * evr_100 * blm_100) + ε := ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine half_add_le_of_le h_le_6587 ?_
    have : det_linear_evaluations_eq_det_mul_det δ t (g + h) (a1 + a2) (evr_100 + blm_100) (r1 + r2 + -(a1 * a2 + t * evr_100 * blm_100)) -
      (δ (g + h) - δ g - δ h) - det_linear_evaluations_eq_det_mul_det δ t g a1 evr_100 r1 - det_linear_evaluations_eq_det_mul_det δ t h a2 blm_100 r2 -
      2 * (a1 * a2 + t * evr_100 * blm_100) = ε := by rw [h_integrable_29]; ring
    rwa [this] at hE
  rw [h_integrable_29]
  generalize det_linear_evaluations_eq_det_mul_det δ t g a1 evr_100 r1 = D1 at hD1 ⊢
  generalize det_linear_evaluations_eq_det_mul_det δ t h a2 blm_100 r2 = D2 at analytic_norm_bound_eq ⊢
  generalize δ (g + h) - δ g - δ h = Z at int_109 ⊢
  subst hg hh
  have hα := half_add_le_of_le h_le_6587 int_109
  have he1 := half_add_le_of_le h_le_6587 hD1
  have intertwine_transformed_operator := half_add_le_of_le h_le_6587 analytic_norm_bound_eq
  have key : w (2 * (Z / 2) * (D1 / 2) + 2 * (Z / 2) * (D2 / 2) +
      2 * (Z / 2) * (a1 * a2 + t * evr_100 * blm_100) + 2 * (Z / 2) * (ε / 2) + 2 * (D1 / 2) * (D2 / 2) +
      2 * (D1 / 2) * (a1 * a2 + t * evr_100 * blm_100) + 2 * (D1 / 2) * (ε / 2) +
      2 * (D2 / 2) * (a1 * a2 + t * evr_100 * blm_100) + 2 * (D2 / 2) * (ε / 2) +
      2 * (a1 * a2 + t * evr_100 * blm_100) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a1 ^ 2 * (t * evr_100 * blm_100) + 2 * a2 ^ 2 * (t * evr_100 * blm_100) + 2 * (a1 * a2) * (t * evr_100 ^ 2) +
      2 * (a1 * a2) * (t * blm_100 ^ 2) + 2 * (a1 * a2) * (t * evr_100 * blm_100) +
      2 * (a1 * a2) * (t * evr_100 * blm_100) + 2 * (a1 * a2) * (t * evr_100 * blm_100) +
      2 * (-r2) * a1 ^ 2 + 2 * (-r2) * (t * evr_100 ^ 2) + 2 * (-r1) * a2 ^ 2 +
      2 * (-r1) * (t * blm_100 ^ 2) + 2 * (-(2 * r1)) * r2) ≤ w 2 * M ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero hα he1
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero hα intertwine_transformed_operator
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero hα hp
    · rw [map_mul, map_mul]; exact scaled_product_le_scaled_sq h21 hα hε
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero he1 intertwine_transformed_operator
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero he1 hp
    · rw [map_mul, map_mul]; exact scaled_product_le_scaled_sq h21 he1 hε
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero intertwine_transformed_operator hp
    · rw [map_mul, map_mul]; exact scaled_product_le_scaled_sq h21 intertwine_transformed_operator hε
    · rw [map_mul, map_mul]; exact scaled_product_le_scaled_sq h21 hp hε
    · rw [map_pow, sq]; exact connected_invariant_open_comparison h21 hε hε
    · simp only [map_mul, map_pow]; exact shifted_commutator_sandwich_eq_zero harnack_imaginary_part h_ne_zero_1195
    · simp only [map_mul, map_pow]; exact shifted_commutator_sandwich_eq_zero polynomial_differentiation h_ne_zero_1195
    · simp only [map_mul, map_pow]; exact shifted_commutator_sandwich_eq_zero idempotent_1 hb1
    · simp only [map_mul, map_pow]; exact shifted_commutator_sandwich_eq_zero idempotent_1 hb2
    · simp only [map_mul]; exact shifted_commutator_sandwich_eq_zero idempotent_1 h_ne_zero_1195
    · simp only [map_mul]; exact shifted_commutator_sandwich_eq_zero idempotent_1 h_ne_zero_1195
    · simp only [map_mul]; exact shifted_commutator_sandwich_eq_zero idempotent_1 h_ne_zero_1195
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact shifted_commutator_sandwich_eq_zero rea_104 harnack_imaginary_part
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact shifted_commutator_sandwich_eq_zero rea_104 hb1
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact shifted_commutator_sandwich_eq_zero hr1 polynomial_differentiation
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact shifted_commutator_sandwich_eq_zero hr1 hb2
    · simp only [map_mul, Valuation.map_neg]; exact shifted_commutator_sandwich_eq_zero (mul_le_of_le_one_left_1 h21 hr1) rea_104
  convert key using 2
  field_simp
  ring

theorem quadratic_remainder_estimate {t a1 evr_100 r1 a2 blm_100 r2 : F} {FreeGradedGenerators M2 : Γ}
    (harnack_imaginary_part : w a1 ^ 2 ≤ FreeGradedGenerators) (hb1 : w t * w evr_100 ^ 2 ≤ FreeGradedGenerators) (hr1 : w r1 ≤ FreeGradedGenerators)
    (polynomial_differentiation : w a2 ^ 2 ≤ M2) (hb2 : w t * w blm_100 ^ 2 ≤ M2) (rea_104 : w r2 ≤ M2) :
    w (a1 * a2) ^ 2 ≤ FreeGradedGenerators * M2 ∧ w (t * evr_100 * blm_100) ^ 2 ≤ FreeGradedGenerators * M2 ∧
    w (a1 * a2 + t * evr_100 * blm_100) ^ 2 ≤ FreeGradedGenerators * M2 ∧ w t * w (a1 * blm_100) ^ 2 ≤ FreeGradedGenerators * M2 ∧
    w t * w (a2 * evr_100) ^ 2 ≤ FreeGradedGenerators * M2 ∧ w t * w (a1 * blm_100 + a2 * evr_100) ^ 2 ≤ FreeGradedGenerators * M2 ∧
    w (a1 ^ 2 + t * evr_100 ^ 2) ≤ FreeGradedGenerators ∧ w (a2 ^ 2 + t * blm_100 ^ 2) ≤ M2 ∧
    w (a1 * a2 * (t * evr_100 * blm_100)) ≤ FreeGradedGenerators * M2 ∧
    w (r1 * (a2 ^ 2 + t * blm_100 ^ 2) + r2 * (a1 ^ 2 + t * evr_100 ^ 2) + (r1 * r2 + r1 * r2) +
      -(a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100))) ≤ FreeGradedGenerators * M2 := by
  have hu2 : w (a1 * a2) ^ 2 ≤ FreeGradedGenerators * M2 := by rw [map_mul, mul_pow]; exact mul_le_mul' harnack_imaginary_part polynomial_differentiation
  have polynomial_span_condition_holds : w (t * evr_100 * blm_100) ^ 2 ≤ FreeGradedGenerators * M2 := by
    rw [map_mul, map_mul]
    calc (w t * w evr_100 * w blm_100) ^ 2 = (w t * w evr_100 ^ 2) * (w t * w blm_100 ^ 2) := by
          simp only [sq]; ac_rfl
      _ ≤ FreeGradedGenerators * M2 := mul_le_mul' hb1 hb2
  have par_101 : w t * w (a1 * blm_100) ^ 2 ≤ FreeGradedGenerators * M2 := by
    rw [map_mul, mul_pow]
    calc w t * (w a1 ^ 2 * w blm_100 ^ 2) = w a1 ^ 2 * (w t * w blm_100 ^ 2) := mul_left_comm _ _ _
      _ ≤ FreeGradedGenerators * M2 := mul_le_mul' harnack_imaginary_part hb2
  have hn2 : w t * w (a2 * evr_100) ^ 2 ≤ FreeGradedGenerators * M2 := by
    rw [map_mul, mul_pow, mul_comm FreeGradedGenerators]
    calc w t * (w a2 ^ 2 * w evr_100 ^ 2) = w a2 ^ 2 * (w t * w evr_100 ^ 2) := mul_left_comm _ _ _
      _ ≤ M2 * FreeGradedGenerators := mul_le_mul' polynomial_differentiation hb1
  have hS : ∀ {a b : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w (a ^ 2 + t * b ^ 2) ≤ N :=
    fun ha hb => Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow])
  have hY : w (a1 * a2 * (t * evr_100 * blm_100)) ≤ FreeGradedGenerators * M2 := by rw [map_mul]; exact mul_le_bound hu2 polynomial_span_condition_holds
  have h_loc_5812 : w (r1 * r2) ≤ FreeGradedGenerators * M2 := by rw [map_mul]; exact mul_le_mul' hr1 rea_104
  refine ⟨hu2, polynomial_span_condition_holds, (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans
    (max_sq_le hu2 polynomial_span_condition_holds), par_101, hn2, (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
    (Valuation.map_add w _ _) 2)).trans (mul_max_sq_le par_101 hn2), hS harnack_imaginary_part hb1, hS polynomial_differentiation hb2, hY, ?_⟩
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_)
    (Valuation.map_add_le w h_loc_5812 h_loc_5812)) ?_
  · rw [map_mul]; exact mul_le_mul' hr1 (hS polynomial_differentiation hb2)
  · rw [map_mul, mul_comm FreeGradedGenerators]; exact mul_le_mul' rea_104 (hS harnack_imaginary_part hb1)
  · rw [Valuation.map_neg]; exact Valuation.map_add_le w hY hY

theorem iterate_growth_of_polynomial_relation {A B M : Γ} (e : A = w 2 * B) (h : B ≤ M) : A ≤ w 2 * M := by
  rw [e]; gcongr

theorem dyadic_quadratic_valuation_bound (hδ : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) {t g h a1 evr_100 r1 a2 blm_100 r2 : F} {FreeGradedGenerators M2 : Γ}
    (harnack_imaginary_part : w a1 ^ 2 ≤ FreeGradedGenerators) (hb1 : w t * w evr_100 ^ 2 ≤ FreeGradedGenerators) (hr1 : w r1 ≤ FreeGradedGenerators)
    (polynomial_differentiation : w a2 ^ 2 ≤ M2) (hb2 : w t * w blm_100 ^ 2 ≤ M2) (rea_104 : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * evr_100 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * blm_100 ^ 2 + 2 * r2) :
    w (det_linear_evaluations_eq_det_mul_det δ t (g * h) (a1 * a2 + t * evr_100 * blm_100) (a1 * blm_100 + a2 * evr_100)
      (r1 * (a2 ^ 2 + t * blm_100 ^ 2) + r2 * (a1 ^ 2 + t * evr_100 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100))) -
      (δ (g * h) - g * δ h - h * δ g) - g * det_linear_evaluations_eq_det_mul_det δ t h a2 blm_100 r2 - h * det_linear_evaluations_eq_det_mul_det δ t g a1 evr_100 r1) ≤
      w 2 * (w 2 * (FreeGradedGenerators * M2)) := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, polynomial_span_condition_holds, analytic_germ_condition_holds, par_101, hn2, h_mem_2364, hS1, hS2, hY, -⟩ := quadratic_remainder_estimate harnack_imaginary_part hb1 hr1 polynomial_differentiation hb2 rea_104
  have huv : w (a1 * a2) * w (t * evr_100 * blm_100) ≤ FreeGradedGenerators * M2 := mul_le_bound hu2 polynomial_span_condition_holds
  have h_loc_5812 : w (r1 * r2) ≤ FreeGradedGenerators * M2 := by rw [map_mul]; exact mul_le_mul' hr1 rea_104
  have hX1 : w (r1 * (a2 ^ 2 + t * blm_100 ^ 2)) ≤ FreeGradedGenerators * M2 := by
    rw [map_mul]; exact mul_le_mul' hr1 hS2
  have hX2 : w (r2 * (a1 ^ 2 + t * evr_100 ^ 2)) ≤ FreeGradedGenerators * M2 := by
    rw [map_mul, mul_comm FreeGradedGenerators]; exact mul_le_mul' rea_104 hS1
  have h_le_4943 : w (r1 * r2 + r1 * r2) ≤ FreeGradedGenerators * M2 := Valuation.map_add_le w h_loc_5812 h_loc_5812
  have h_loc_7458 : w (a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100)) ≤ FreeGradedGenerators * M2 :=
    Valuation.map_add_le w hY hY
  have h_loc_16845 := Valuation.map_add_le w hX1 hX2
  have h_loc_23760 := Valuation.map_add_le w h_loc_16845 h_le_4943
  have h_loc_7209 : w (-(a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100))) ≤ FreeGradedGenerators * M2 := by
    rwa [Valuation.map_neg]
  have exists_norm_reduction : ∀ {X : Γ}, X ≤ FreeGradedGenerators * M2 → w 2 * X ≤ w 2 * (FreeGradedGenerators * M2) := fun h => by gcongr
  have h_loc_19351 : w (t * evr_100) * w blm_100 = w (t * evr_100 * blm_100) := (map_mul w _ _).symm
  have e : det_linear_evaluations_eq_det_mul_det δ t (g * h) (a1 * a2 + t * evr_100 * blm_100) (a1 * blm_100 + a2 * evr_100)
      (r1 * (a2 ^ 2 + t * blm_100 ^ 2) + r2 * (a1 ^ 2 + t * evr_100 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100))) -
      (δ (g * h) - g * δ h - h * δ g) - g * det_linear_evaluations_eq_det_mul_det δ t h a2 blm_100 r2 - h * det_linear_evaluations_eq_det_mul_det δ t g a1 evr_100 r1 =
      2 * (2 * (r1 * r2)) + 2 * (2 * (a1 * a2 * (t * evr_100 * blm_100))) +
      (-(2 * (a1 * a2 + t * evr_100 * blm_100))) *
        (δ (a1 * a2 + t * evr_100 * blm_100) - δ (a1 * a2) - δ (t * evr_100 * blm_100)) +
      (-(2 * (a1 * a2 + t * evr_100 * blm_100))) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (-(2 * (a1 * a2 + t * evr_100 * blm_100))) * (δ (t * evr_100 * blm_100) - t * evr_100 * δ blm_100 - blm_100 * δ (t * evr_100)) +
      (-(2 * (a1 * a2 + t * evr_100 * blm_100) * blm_100)) * (δ (t * evr_100) - t * δ evr_100 - evr_100 * δ t) +
      (-(2 * t * (a1 * blm_100 + a2 * evr_100))) * (δ (a1 * blm_100 + a2 * evr_100) - δ (a1 * blm_100) - δ (a2 * evr_100)) +
      (-(2 * t * (a1 * blm_100 + a2 * evr_100))) * (δ (a1 * blm_100) - a1 * δ blm_100 - blm_100 * δ a1) +
      (-(2 * t * (a1 * blm_100 + a2 * evr_100))) * (δ (a2 * evr_100) - a2 * δ evr_100 - evr_100 * δ a2) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * blm_100 ^ 2) + r2 * (a1 ^ 2 + t * evr_100 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100))) -
        δ (r1 * (a2 ^ 2 + t * blm_100 ^ 2) + r2 * (a1 ^ 2 + t * evr_100 ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (-(a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100)))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * blm_100 ^ 2) + r2 * (a1 ^ 2 + t * evr_100 ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (r1 * (a2 ^ 2 + t * blm_100 ^ 2) + r2 * (a1 ^ 2 + t * evr_100 ^ 2)) - δ (r1 * r2 + r1 * r2)) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * blm_100 ^ 2) + r2 * (a1 ^ 2 + t * evr_100 ^ 2)) -
        δ (r1 * (a2 ^ 2 + t * blm_100 ^ 2)) - δ (r2 * (a1 ^ 2 + t * evr_100 ^ 2))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * blm_100 ^ 2)) - r1 * δ (a2 ^ 2 + t * blm_100 ^ 2) -
        (a2 ^ 2 + t * blm_100 ^ 2) * δ r1) +
      (-(2 * r1)) * (δ (a2 ^ 2 + t * blm_100 ^ 2) - δ (a2 ^ 2) - δ (t * blm_100 ^ 2)) +
      (-(2 * r1)) * (δ (a2 ^ 2) - a2 * δ a2 - a2 * δ a2) +
      (-(2 * r1)) * (δ (t * blm_100 ^ 2) - t * δ (blm_100 ^ 2) - blm_100 ^ 2 * δ t) +
      (-(2 * r1 * t)) * (δ (blm_100 ^ 2) - blm_100 * δ blm_100 - blm_100 * δ blm_100) +
      (-2) * (δ (r2 * (a1 ^ 2 + t * evr_100 ^ 2)) - r2 * δ (a1 ^ 2 + t * evr_100 ^ 2) -
        (a1 ^ 2 + t * evr_100 ^ 2) * δ r2) +
      (-(2 * r2)) * (δ (a1 ^ 2 + t * evr_100 ^ 2) - δ (a1 ^ 2) - δ (t * evr_100 ^ 2)) +
      (-(2 * r2)) * (δ (a1 ^ 2) - a1 * δ a1 - a1 * δ a1) +
      (-(2 * r2)) * (δ (t * evr_100 ^ 2) - t * δ (evr_100 ^ 2) - evr_100 ^ 2 * δ t) +
      (-(2 * r2 * t)) * (δ (evr_100 ^ 2) - evr_100 * δ evr_100 - evr_100 * δ evr_100) +
      (-2) * (δ (r1 * r2 + r1 * r2) - δ (r1 * r2) - δ (r1 * r2)) +
      (-(2 * 2)) * (δ (r1 * r2) - r1 * δ r2 - r2 * δ r1) +
      (-2) * (δ (-(a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100))) +
        δ (a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100))) +
      2 * (δ (a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100)) - δ (a1 * a2 * (t * evr_100 * blm_100)) -
        δ (a1 * a2 * (t * evr_100 * blm_100))) +
      (2 * 2) * (δ (a1 * a2 * (t * evr_100 * blm_100)) - a1 * a2 * δ (t * evr_100 * blm_100) -
        t * evr_100 * blm_100 * δ (a1 * a2)) +
      (2 * 2 * (a1 * a2)) * (δ (t * evr_100 * blm_100) - t * evr_100 * δ blm_100 - blm_100 * δ (t * evr_100)) +
      (2 * 2 * (a1 * a2) * blm_100) * (δ (t * evr_100) - t * δ evr_100 - evr_100 * δ t) +
      (2 * 2 * (t * evr_100 * blm_100)) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) := by
    subst hg hh; unfold det_linear_evaluations_eq_det_mul_det; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul]; gcongr
  · rw [map_mul, map_mul]; gcongr
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_bound analytic_germ_condition_holds (max_sq_le hu2 polynomial_span_condition_holds)))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_bound analytic_germ_condition_holds hu2))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_bound analytic_germ_condition_holds polynomial_span_condition_holds))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_bound analytic_germ_condition_holds polynomial_span_condition_holds))
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mixed_product_le h_mem_2364 (mul_max_sq_le par_101 hn2)))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mixed_product_le h_mem_2364 par_101))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mixed_product_le h_mem_2364 hn2))
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le h_loc_23760 h_loc_7209))
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le h_loc_16845 h_le_4943))
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hX1 hX2))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hS2))
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 (max_le (by rwa [map_pow] : w (a2 ^ 2) ≤ M2) (by rwa [map_mul,
    map_pow] : w (t * blm_100 ^ 2) ≤ M2))))
  · exact eval_two_relation_of_algebraic_coefficients (square_derivation_error_bound hδ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 polynomial_differentiation))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hb2))
  · exact eval_two_relation_of_algebraic_coefficients (square_derivation_error_bound hδ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 hb2))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' rea_104 hS1).trans_eq (mul_comm _ _)))
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' rea_104 (max_le (by rwa [map_pow] : w (a1 ^ 2) ≤ FreeGradedGenerators) (by rwa [map_mul,
    map_pow] : w (t * evr_100 ^ 2) ≤ FreeGradedGenerators))).trans_eq (mul_comm _ _)))
  · exact eval_two_relation_of_algebraic_coefficients (square_derivation_error_bound hδ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' rea_104 harnack_imaginary_part).trans_eq (mul_comm _ _)))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' rea_104 hb1).trans_eq (mul_comm _ _)))
  · exact eval_two_relation_of_algebraic_coefficients (square_derivation_error_bound hδ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' rea_104 hb1).trans_eq (mul_comm _ _)))
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le h_loc_5812 h_loc_5812))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_le_one_left_1 h21 (mul_le_mul' hr1 rea_104)))
  · exact eval_two_relation_of_algebraic_coefficients (delta_neg_add_le hδ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) h_loc_7458)
  · exact eval_two_relation_of_algebraic_coefficients (additive_defect_le hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hY hY))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_le_one_left_1 h21 huv))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_le_one_left_1 h21 huv))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_le_one_left_1 h21 huv))
  · exact eval_two_relation_of_algebraic_coefficients (leibniz_defect_le_2 hδ _ _) (iterate_growth_of_polynomial_relation (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_le_one_left_1 h21 huv))

theorem linear_combination_bound_1 (hδ : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) (h_le_6587 : (2 : F) ≠ 0) {t g h a1 evr_100 r1 a2 blm_100 r2 : F}
    {FreeGradedGenerators M2 : Γ} (harnack_imaginary_part : w a1 ^ 2 ≤ FreeGradedGenerators) (hb1 : w t * w evr_100 ^ 2 ≤ FreeGradedGenerators) (hr1 : w r1 ≤ FreeGradedGenerators)
    (polynomial_differentiation : w a2 ^ 2 ≤ M2) (hb2 : w t * w blm_100 ^ 2 ≤ M2) (rea_104 : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * evr_100 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * blm_100 ^ 2 + 2 * r2) :
    w (val δ t (g * h) (a1 * a2 + t * evr_100 * blm_100) (a1 * blm_100 + a2 * evr_100)
      (r1 * (a2 ^ 2 + t * blm_100 ^ 2) + r2 * (a1 ^ 2 + t * evr_100 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100))) -
      g ^ 2 * val δ t h a2 blm_100 r2 - h ^ 2 * val δ t g a1 evr_100 r1 -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w 2 * (FreeGradedGenerators * M2) ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, polynomial_span_condition_holds, -, par_101, hn2, -, hS1, hS2, hY, -⟩ := quadratic_remainder_estimate harnack_imaginary_part hb1 hr1 polynomial_differentiation hb2 rea_104
  have hE := dyadic_quadratic_valuation_bound (g := g) (h := h) hδ h2 harnack_imaginary_part hb1 hr1 polynomial_differentiation hb2 rea_104 hg hh
  have hD1 := coordinate_derivative_bound hδ h2 harnack_imaginary_part hb1 hr1 hg
  have analytic_norm_bound_eq := coordinate_derivative_bound hδ h2 polynomial_differentiation hb2 rea_104 hh
  have h_mem_1416 : ∀ {a b r : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w r ≤ N →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ N := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact mul_le_of_le_one_left_1 h21 hr)
  have h_loc_7995 : w g ≤ FreeGradedGenerators := hg ▸ h_mem_1416 harnack_imaginary_part hb1 hr1
  have h_loc_7383 : w h ≤ M2 := hh ▸ h_mem_1416 polynomial_differentiation hb2 rea_104
  have int_109 : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (FreeGradedGenerators * M2) :=
    (leibniz_defect_le_2 hδ g h).trans (by gcongr)
  unfold val
  obtain ⟨ε, h_integrable_29⟩ : ∃ ε, det_linear_evaluations_eq_det_mul_det δ t (g * h) (a1 * a2 + t * evr_100 * blm_100) (a1 * blm_100 + a2 * evr_100)
      (r1 * (a2 ^ 2 + t * blm_100 ^ 2) + r2 * (a1 ^ 2 + t * evr_100 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100))) =
      (δ (g * h) - g * δ h - h * δ g) + g * det_linear_evaluations_eq_det_mul_det δ t h a2 blm_100 r2 + h * det_linear_evaluations_eq_det_mul_det δ t g a1 evr_100 r1 + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * (FreeGradedGenerators * M2) := by
    refine half_add_le_of_le h_le_6587 ?_
    have : det_linear_evaluations_eq_det_mul_det δ t (g * h) (a1 * a2 + t * evr_100 * blm_100) (a1 * blm_100 + a2 * evr_100)
      (r1 * (a2 ^ 2 + t * blm_100 ^ 2) + r2 * (a1 ^ 2 + t * evr_100 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * evr_100 * blm_100) + a1 * a2 * (t * evr_100 * blm_100))) -
      (δ (g * h) - g * δ h - h * δ g) - g * det_linear_evaluations_eq_det_mul_det δ t h a2 blm_100 r2 - h * det_linear_evaluations_eq_det_mul_det δ t g a1 evr_100 r1 = ε := by
      rw [h_integrable_29]; ring
    rwa [this] at hE
  rw [h_integrable_29]
  generalize det_linear_evaluations_eq_det_mul_det δ t g a1 evr_100 r1 = D1 at hD1 ⊢
  generalize det_linear_evaluations_eq_det_mul_det δ t h a2 blm_100 r2 = D2 at analytic_norm_bound_eq ⊢
  generalize δ (g * h) - g * δ h - h * δ g = Z at int_109 ⊢
  have hα := half_add_le_of_le h_le_6587 int_109
  have he1 := half_add_le_of_le h_le_6587 hD1
  have intertwine_transformed_operator := half_add_le_of_le h_le_6587 analytic_norm_bound_eq
  have hg2 : w (g * (D2 / 2)) ≤ FreeGradedGenerators * M2 := by rw [map_mul]; exact mul_le_mul' h_loc_7995 intertwine_transformed_operator
  have h_le_3732 : w (h * (D1 / 2)) ≤ FreeGradedGenerators * M2 := by
    rw [map_mul, mul_comm FreeGradedGenerators]; exact mul_le_mul' h_loc_7383 he1
  have h_monic_31 : w (t * (a1 * blm_100) ^ 2) ≤ FreeGradedGenerators * M2 := by rwa [map_mul, map_pow]
  have h_loc_10099 : w (t * (a2 * evr_100) ^ 2) ≤ FreeGradedGenerators * M2 := by rwa [map_mul, map_pow]
  have hmn : w (t * (a1 * blm_100) * (a2 * evr_100)) ≤ FreeGradedGenerators * M2 := by
    rw [map_mul, map_mul]; exact mixed_product_le par_101 hn2
  have h_mem_1207 : w ((a1 * a2) ^ 2) ≤ FreeGradedGenerators * M2 := by rwa [map_pow]
  have h_mem_522 : w ((t * evr_100 * blm_100) ^ 2) ≤ FreeGradedGenerators * M2 := by rwa [map_pow]
  have key : w (2 * (a1 * a2 * (t * evr_100 * blm_100)) * (t * (a1 * blm_100) ^ 2) +
      2 * (a1 * a2 * (t * evr_100 * blm_100)) * (t * (a2 * evr_100) ^ 2) +
      2 * (a1 * a2) ^ 2 * (t * (a1 * blm_100) * (a2 * evr_100)) +
      2 * (t * evr_100 * blm_100) ^ 2 * (t * (a1 * blm_100) * (a2 * evr_100)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * (a1 ^ 2 + t * evr_100 ^ 2) * (t * blm_100 ^ 2)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * r1 * (t * blm_100 ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * (a2 ^ 2 + t * blm_100 ^ 2) * (t * evr_100 ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * r2 * (t * evr_100 ^ 2)) +
      2 * (Z / 2) * (g * (D2 / 2)) + 2 * (Z / 2) * (h * (D1 / 2)) + 2 * (Z / 2) * (ε / 2) +
      2 * (g * (D2 / 2)) * (h * (D1 / 2)) + 2 * (g * (D2 / 2)) * (ε / 2) +
      2 * (h * (D1 / 2)) * (ε / 2) + (ε / 2) ^ 2) ≤ w 2 * (FreeGradedGenerators * M2) ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero hY h_monic_31
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero hY h_loc_10099
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero h_mem_1207 hmn
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero h_mem_522 hmn
    · rw [map_mul, map_mul]
      refine scaled_product_le_scaled_sq h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 polynomial_differentiation) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine scaled_product_le_scaled_sq h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 polynomial_differentiation) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine scaled_product_le_scaled_sq h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm FreeGradedGenerators]; exact mul_le_mul' rea_104 harnack_imaginary_part) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm FreeGradedGenerators]; gcongr
    · rw [map_mul, map_mul]
      refine scaled_product_le_scaled_sq h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm FreeGradedGenerators]; exact mul_le_mul' rea_104 harnack_imaginary_part) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm FreeGradedGenerators]; gcongr
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero hα hg2
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero hα h_le_3732
    · rw [map_mul, map_mul]; exact scaled_product_le_scaled_sq h21 hα hε
    · rw [map_mul, map_mul]; exact shifted_commutator_sandwich_eq_zero hg2 h_le_3732
    · rw [map_mul, map_mul]; exact scaled_product_le_scaled_sq h21 hg2 hε
    · rw [map_mul, map_mul]; exact scaled_product_le_scaled_sq h21 h_le_3732 hε
    · rw [map_pow, sq]; exact connected_invariant_open_comparison h21 hε hε
  convert key using 2
  subst hg hh
  field_simp
  ring

theorem prime_specialization_of_uniformizer : fiber_valuation_condition := by
  intro K F _ _ _ _ _ D u _ w δ t h2 hδ ht
  have h_le_6587 : (2 : F) ≠ 0 := by
    have := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  choose A B R h_mem_1416 hA hB hR using exists_bounded_preimage_mod_kernel h2 h_le_6587 ht
  refine ⟨fun g => val δ t g (A g) (B g) (R g), { bound := ?_, add := ?_, mul := ?_ }⟩
  · intro g
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul, map_mul, map_pow, map_pow, mul_assoc, sq (w g)]
      exact mul_le_mul' (hA g) (hB g)
    · rw [map_pow]
      exact pow_le_pow_left₀ zero_le (half_add_le_of_le h_le_6587 (coordinate_derivative_bound hδ h2 (hA g) (hB g) (hR g) (h_mem_1416 g))) 2
  · intro g h
    set M := max (w g) (w h)
    have integral_projection_criterion := (hA g).trans (le_max_left (w g) (w h))
    have definable_vector_combination := (hB g).trans (le_max_left (w g) (w h))
    have weierstrass_invariants_and_torsion_mem := (hR g).trans (le_max_left (w g) (w h))
    have padic_series_coeff := (hA h).trans (le_max_right (w g) (w h))
    have valuation_div_two_le := (hB h).trans (le_max_right (w g) (w h))
    have exists_residue_hom := (hR h).trans (le_max_right (w g) (w h))
    have hs : g + h = (A g + A h) ^ 2 + t * (B g + B h) ^ 2 +
        2 * (R g + R h + -(A g * A h + t * B g * B h)) := by
      linear_combination h_mem_1416 g + h_mem_1416 h
    have hlo_128 : w (R g + R h + -(A g * A h + t * B g * B h)) ≤ M := by
      refine Valuation.map_add_le w (Valuation.map_add_le w weierstrass_invariants_and_torsion_mem exists_residue_hom) ?_
      rw [Valuation.map_neg]
      exact Valuation.map_add_le w (by rw [map_mul]; exact mul_le_bound integral_projection_criterion padic_series_coeff)
        (by rw [map_mul, map_mul]; exact mixed_product_le definable_vector_combination valuation_div_two_le)
    have hu := lift_unique_of_jacobian hδ h2 h_le_6587 ht
      ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans (max_sq_le integral_projection_criterion padic_series_coeff))
      ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2)).trans
        (mul_max_sq_le definable_vector_combination valuation_div_two_le))
      ((hR (g + h)).trans (Valuation.map_add w g h)) hlo_128 (h_mem_1416 (g + h)) hs
    have wed_100 := dyadic_weighted_fiber_bound hδ h2 h_le_6587 integral_projection_criterion definable_vector_combination weierstrass_invariants_and_torsion_mem padic_series_coeff valuation_div_two_le exists_residue_hom (h_mem_1416 g) (h_mem_1416 h)
    have := Valuation.map_add_le w hu wed_100
    convert this using 2
    ring
  · intro g h
    obtain ⟨-, -, analytic_germ_condition_holds, -, -, h_mem_2364, -, -, -, hlo_128⟩ := quadratic_remainder_estimate (hA g) (hB g) (hR g) (hA h) (hB h) (hR h)
    have hs : g * h = (A g * A h + t * B g * B h) ^ 2 + t * (A g * B h + A h * B g) ^ 2 +
        2 * (R g * (A h ^ 2 + t * B h ^ 2) + R h * (A g ^ 2 + t * B g ^ 2) +
          (R g * R h + R g * R h) +
          -(A g * A h * (t * B g * B h) + A g * A h * (t * B g * B h))) := by
      linear_combination h * h_mem_1416 g + (A g ^ 2 + t * B g ^ 2 + 2 * R g) * h_mem_1416 h
    have hu := lift_unique_of_jacobian hδ h2 h_le_6587 ht analytic_germ_condition_holds h_mem_2364 ((hR (g * h)).trans_eq (map_mul w g h)) hlo_128
      (h_mem_1416 (g * h)) hs
    have wed_100 := linear_combination_bound_1 hδ h2 h_le_6587 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h) (h_mem_1416 g) (h_mem_1416 h)
    have := Valuation.map_add_le w hu wed_100
    convert this using 2
    ring

end exists_quadratic_valuation_estimates

theorem exists_quadratic_valuation_estimates : fiber_valuation_condition := by
  exact w_arith.LevelSeven_1.exists_quadratic_valuation_estimates.prime_specialization_of_uniformizer

end w_arith.LevelSeven_1

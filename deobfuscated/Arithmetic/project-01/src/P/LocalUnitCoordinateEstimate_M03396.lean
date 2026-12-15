module
public import P.AevalScaledAlgebraMapOfHomogeneous_M07374

@[expose] public section

noncomputable section
namespace w_arith.V.AffineRatioCover.MultiplicativeMajorantFamily
open AbcStatement_1 NumberField MvPolynomial

variable (P : Pair) {m k N : ℕ} {f : Fin N → P.K} (C : SeparatingFormFamily P m k f) {F : Type} [Field F] [NumberField F]
  (z : FieldValuedPoint P.K F)

theorem local_unit_coordinate_estimate (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A)
    (blo_104 : ∀ t a l, P.der_117 (C.u t a l) ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A)
    (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A) {i₀ : Fin N} (hy : z.val (f i₀) ≠ 0) {R : ℕ} (hR : C.den ∣ R)
    (w : FinitePlace F) :
    ∃ t a, (∀ l, P.der_117 (C.u t a l) ≠ 0) ∧
      (∀ i, w (R : F) * w (z.val (f i)) ≤
        (⨆ b, w (z.val (P.x b))) ^ k * ∏ l, w (z.val (P.der_117 (C.u t a l)))) ∧
      (w (R : F) = 1 → ¬ finite_place_point_condition_1 P (fun b => z.val (P.x b)) w → ∀ l i, w (z.val (C.u t a l i)) = 1) := by
  obtain ⟨q, rfl⟩ := hR
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hxb : z.val (P.x b) ≠ 0 := (map_inv_of_mem z (hx b) (hxi b) (P.x_ne b)).2
  have h_lt_540 : 0 < w (z.val (P.x b)) := FinitePlace.pos_iff.2 hxb
  have h_le_5270 : ∀ i, w (z.val (P.x i) / z.val (P.x b)) ≤ 1 := fun i => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hb i (Finset.mem_univ _)) h_lt_540.le
  have shear_error_le_max := aeval_chart_fiber_sum P z C hx hxi b
  have eva_108 : (Finset.univ.filter fun t => C.exists_chart_for_parameter_fiber t = b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at shear_error_le_max
    exact (Nat.cast_ne_zero.2 C.den_pos.ne') shear_error_le_max.symm
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image _
    (fun t => w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) eva_108
  have denominator_mul_height_le_prod : C.exists_chart_for_parameter_fiber t = b := (Finset.mem_filter.1 ht).2
  have hden : w (C.den : F) ≤ w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) := by
    rw [← shear_error_le_max]
    refine finite_place_sum_le w _ _ (apply_nonneg _ _) fun t' ht' => ?_
    rw [map_mul, map_mul]
    calc _ ≤ 1 * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          mul_le_mul (finite_place_aeval_int_mv_polynomial_le_one w _ h_le_5270 _) (htmax t' ht') (apply_nonneg _ _) zero_le_one
      _ = _ := one_mul _
  have h_lt_316 : 0 < w (C.den : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 C.den_pos.ne')
  subst denominator_mul_height_le_prod
  set ξ : Fin (P.M + 1) → F := fun i => z.val (P.x i) / z.val (P.x (C.exists_chart_for_parameter_fiber t))
  have hs0 : aeval ξ (C.s t) ≠ 0 := by
    intro h
    rw [h, map_zero] at hden
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := aeval_chart_coordinate_1 P z C hx hxi hf blo_104 t
  obtain ⟨a, hga, ha⟩ := exists_maximizer_valuation_product (⇑w) (map_zero w) (fun x hx => FinitePlace.pos_iff.2 hx)
    (fun a l => z.val (P.der_117 (C.u t a l))) (by
      have hl := mul_ne_zero hs0 (div_ne_zero hy (pow_ne_zero k hxb))
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad i₀] at hl
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      exact ⟨a, right_ne_zero_of_mul ha⟩)
  have h_loc_14013 : w ((C.den * q : ℕ) : F) ≤ w (C.den : F) := by
    rw [Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (apply_nonneg _ _) (finite_place_nat_cast_le_one_4 w q)
  refine ⟨t, a, fun l h => hga l (by rw [h, place_val_zero]), fun i => ?_, ?_⟩
  · have hsum : w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.der_117 (C.u t a' l))) ≤
        ∏ l, w (z.val (P.der_117 (C.u t a l))) := by
      refine finite_place_sum_le w _ _ (Finset.prod_nonneg fun l _ => apply_nonneg _ _) fun a' _ => ?_
      rw [map_mul, map_prod]
      calc _ ≤ 1 * ∏ l, w (z.val (P.der_117 (C.u t a' l))) :=
            mul_le_mul_of_nonneg_right (finite_place_aeval_int_mv_polynomial_le_one w _ h_le_5270 _)
              (Finset.prod_nonneg fun l _ => apply_nonneg _ _)
        _ ≤ _ := by rw [one_mul]; exact ha a'
    have h : aeval ξ (C.s t) * z.val (f i) =
        z.val (P.x (C.exists_chart_for_parameter_fiber t)) ^ k * (aeval ξ (C.s t) * (z.val (f i) / z.val (P.x (C.exists_chart_for_parameter_fiber t)) ^ k)) := by
      field_simp
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad i] at h
    have hle : w (z.val (P.x (C.exists_chart_for_parameter_fiber t))) ≤ ⨆ b, w (z.val (P.x b)) :=
      le_ciSup (f := fun b => w (z.val (P.x b))) (Finite.bddAbove_range _) (C.exists_chart_for_parameter_fiber t)
    have hsup : w (z.val (P.x (C.exists_chart_for_parameter_fiber t))) ^ k ≤ (⨆ b, w (z.val (P.x b))) ^ k :=
      pow_le_pow_left₀ (apply_nonneg w _) hle k
    calc w ((C.den * q : ℕ) : F) * w (z.val (f i)) ≤ w (aeval ξ (C.s t)) * w (z.val (f i)) :=
          mul_le_mul_of_nonneg_right (h_loc_14013.trans hden) (apply_nonneg _ _)
      _ = w (z.val (P.x (C.exists_chart_for_parameter_fiber t))) ^ k *
            w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.der_117 (C.u t a' l))) := by
          rw [← map_mul, h, map_mul, map_pow]
      _ ≤ _ := mul_le_mul hsup hsum (apply_nonneg _ _)
          (pow_nonneg ((apply_nonneg w _).trans hle) _)
  · intro hR1 hM l i
    have h_loc_6721 : w (C.den : F) = 1 := le_antisymm (finite_place_nat_cast_le_one_4 w _) (hR1 ▸ h_loc_14013)
    have hs1 : w (aeval ξ (C.s t)) = 1 := le_antisymm (finite_place_aeval_int_mv_polynomial_le_one w _ h_le_5270 _) (h_loc_6721 ▸ hden)
    simp only [finite_place_point_condition_1, not_forall, not_exists, not_lt] at hM
    obtain ⟨j, hj⟩ := hM
    have hg : 1 ≤ w (aeval ξ (P.g j)) := by
      have e : ξ = fun i => (z.val (P.x (C.exists_chart_for_parameter_fiber t)))⁻¹ * z.val (P.x i) :=
        funext fun i => div_eq_inv_mul _ _
      rw [e, aeval_scaled_algebra_map_of_homogeneous (P.homogeneous j), map_mul, map_pow, map_inv₀, inv_pow,
        ← div_eq_inv_mul, one_le_div (pow_pos h_lt_540 _)]
      exact hj (C.exists_chart_for_parameter_fiber t)
    obtain ⟨h_loc_10578, n, p, p', e1, e2⟩ := valuation_monomial_estimate P z C hx hxi hu hui t a l i j
    have hp := finite_place_aeval_int_mv_polynomial_le_one w _ h_le_5270 p
    have hp' := finite_place_aeval_int_mv_polynomial_le_one w _ h_le_5270 p'
    rw [← e1, map_mul, map_mul, map_pow, hs1, one_mul] at hp
    rw [← e2, map_mul, map_mul, map_pow, hs1, one_mul, map_inv₀] at hp'
    have hU : 0 < w (z.val (C.u t a l i)) := FinitePlace.pos_iff.2 h_loc_10578
    have hgn : 1 ≤ w (aeval ξ (P.g j)) ^ n := one_le_pow₀ hg
    have h1 : w (z.val (C.u t a l i)) ≤ 1 := le_trans (le_mul_of_one_le_left hU.le hgn) hp
    have h2 : (w (z.val (C.u t a l i)))⁻¹ ≤ 1 := le_trans (le_mul_of_one_le_left (inv_nonneg.2 hU.le) hgn) hp'
    exact le_antisymm h1 ((inv_le_one₀ hU).1 h2)

theorem infinite_place_coordinate_bound (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A)
    (blo_104 : ∀ t a l, P.der_117 (C.u t a l) ∈ z.A) {i₀ : Fin N} (hy : z.val (f i₀) ≠ 0) {Lr CompatibleTorsionAction R : ℕ}
    (w : InfinitePlace F)
    (hLr : ∀ t (ξ : Fin (P.M + 1) → F), (∀ j, w (ξ j) ≤ 1) → w (aeval ξ (C.r t)) ≤ Lr)
    (hLc : ∀ t i a (ξ : Fin (P.M + 1) → F), (∀ j, w (ξ j) ≤ 1) → w (aeval ξ (C.c t i a)) ≤ CompatibleTorsionAction)
    (hR : C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * Lr * CompatibleTorsionAction ≤ R) :
    ∃ t a, (∀ l, P.der_117 (C.u t a l) ≠ 0) ∧ ∀ i, w (z.val (f i)) ≤
      R * (⨆ b, w (z.val (P.x b))) ^ k * ∏ l, w (z.val (P.der_117 (C.u t a l))) := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hxb : z.val (P.x b) ≠ 0 := (map_inv_of_mem z (hx b) (hxi b) (P.x_ne b)).2
  have h_lt_540 : 0 < w (z.val (P.x b)) := InfinitePlace.pos_iff.2 hxb
  have h_le_5270 : ∀ i, w (z.val (P.x i) / z.val (P.x b)) ≤ 1 := fun i => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hb i (Finset.mem_univ _)) h_lt_540.le
  have shear_error_le_max := aeval_chart_fiber_sum P z C hx hxi b
  have eva_108 : (Finset.univ.filter fun t => C.exists_chart_for_parameter_fiber t = b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at shear_error_le_max
    exact (Nat.cast_ne_zero.2 C.den_pos.ne') shear_error_le_max.symm
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image _
    (fun t => w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) eva_108
  have denominator_mul_height_le_prod : C.exists_chart_for_parameter_fiber t = b := (Finset.mem_filter.1 ht).2
  have hden : (C.den : ℝ) ≤ C.compact_product_measure_estimate * (Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) := by
    calc (C.den : ℝ) = w (C.den : F) := (infinite_place_apply_nat_cast w _).symm
      _ = w (∑ t' with C.exists_chart_for_parameter_fiber t' = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t' * C.s t')) := by
          rw [shear_error_le_max]
      _ ≤ ∑ t' with C.exists_chart_for_parameter_fiber t' = b, w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t' * C.s t')) :=
          w.1.sum_le _ _
      _ ≤ ∑ t' with C.exists_chart_for_parameter_fiber t' = b, Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          Finset.sum_le_sum fun t' ht' => by
            rw [map_mul, map_mul]
            exact mul_le_mul (hLr t' _ h_le_5270) (htmax t' ht') (apply_nonneg _ _) (Nat.cast_nonneg _)
      _ ≤ ∑ _t' : Fin C.compact_product_measure_estimate, Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_loc_6721 : (1 : ℝ) ≤ C.den := Nat.one_le_cast.2 C.den_pos
  subst denominator_mul_height_le_prod
  set ξ : Fin (P.M + 1) → F := fun i => z.val (P.x i) / z.val (P.x (C.exists_chart_for_parameter_fiber t))
  have hs0 : aeval ξ (C.s t) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero, mul_zero] at hden
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := aeval_chart_coordinate_1 P z C hx hxi hf blo_104 t
  obtain ⟨a, hga, ha⟩ := exists_maximizer_valuation_product (⇑w) (map_zero w) (fun x hx => InfinitePlace.pos_iff.2 hx)
    (fun a l => z.val (P.der_117 (C.u t a l))) (by
      have hl := mul_ne_zero hs0 (div_ne_zero hy (pow_ne_zero k hxb))
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad i₀] at hl
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      exact ⟨a, right_ne_zero_of_mul ha⟩)
  refine ⟨t, a, fun l h => hga l (by rw [h, place_val_zero]), fun i => ?_⟩
  have h_le_7967 : 0 ≤ ∏ l, w (z.val (P.der_117 (C.u t a l))) := Finset.prod_nonneg fun l _ => apply_nonneg _ _
  have hsum : w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.der_117 (C.u t a' l))) ≤
      C.valuation_monomial_lt_comparison * (CompatibleTorsionAction * ∏ l, w (z.val (P.der_117 (C.u t a l)))) := by
    calc _ ≤ ∑ a', w (aeval ξ (C.c t i a') * ∏ l, z.val (P.der_117 (C.u t a' l))) := w.1.sum_le _ _
      _ ≤ ∑ _a' : Fin C.valuation_monomial_lt_comparison, CompatibleTorsionAction * ∏ l, w (z.val (P.der_117 (C.u t a l))) :=
          Finset.sum_le_sum fun a' _ => by
            rw [map_mul, map_prod]
            exact mul_le_mul (hLc t i a' _ h_le_5270) (ha a') (Finset.prod_nonneg fun l _ => apply_nonneg _ _)
              (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : aeval ξ (C.s t) * z.val (f i) =
      z.val (P.x (C.exists_chart_for_parameter_fiber t)) ^ k * (aeval ξ (C.s t) * (z.val (f i) / z.val (P.x (C.exists_chart_for_parameter_fiber t)) ^ k)) := by
    field_simp
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad i] at h
  have hE : w (aeval ξ (C.s t)) * w (z.val (f i)) = w (z.val (P.x (C.exists_chart_for_parameter_fiber t))) ^ k *
      w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.der_117 (C.u t a' l))) := by
    rw [← map_mul, h, map_mul, map_pow]
  have hle : w (z.val (P.x (C.exists_chart_for_parameter_fiber t))) ≤ ⨆ b, w (z.val (P.x b)) :=
    le_ciSup (f := fun b => w (z.val (P.x b))) (Finite.bddAbove_range _) (C.exists_chart_for_parameter_fiber t)
  have hsup : w (z.val (P.x (C.exists_chart_for_parameter_fiber t))) ^ k ≤ (⨆ b, w (z.val (P.x b))) ^ k :=
    pow_le_pow_left₀ (apply_nonneg w _) hle k
  have hxk := pow_nonneg (apply_nonneg w (z.val (P.x (C.exists_chart_for_parameter_fiber t)))) k
  have hy0 := apply_nonneg w (z.val (f i))
  have h_loc_15205 : ((C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * Lr * CompatibleTorsionAction : ℕ) : ℝ) ≤ R := Nat.cast_le.2 hR
  calc w (z.val (f i)) ≤ C.den * w (z.val (f i)) := le_mul_of_one_le_left hy0 h_loc_6721
    _ ≤ C.compact_product_measure_estimate * (Lr * w (aeval ξ (C.s t))) * w (z.val (f i)) := mul_le_mul_of_nonneg_right hden hy0
    _ = C.compact_product_measure_estimate * Lr * (w (aeval ξ (C.s t)) * w (z.val (f i))) := by ring
    _ = C.compact_product_measure_estimate * Lr * (w (z.val (P.x (C.exists_chart_for_parameter_fiber t))) ^ k *
          w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.der_117 (C.u t a' l)))) := by rw [hE]
    _ ≤ C.compact_product_measure_estimate * Lr * (w (z.val (P.x (C.exists_chart_for_parameter_fiber t))) ^ k *
          (C.valuation_monomial_lt_comparison * (CompatibleTorsionAction * ∏ l, w (z.val (P.der_117 (C.u t a l)))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hxk) (by positivity)
    _ = ((C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * Lr * CompatibleTorsionAction : ℕ) : ℝ) * w (z.val (P.x (C.exists_chart_for_parameter_fiber t))) ^ k *
          ∏ l, w (z.val (P.der_117 (C.u t a l))) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h_loc_15205 hsup hxk (Nat.cast_nonneg _)) h_le_7967

end w_arith.V.AffineRatioCover.MultiplicativeMajorantFamily

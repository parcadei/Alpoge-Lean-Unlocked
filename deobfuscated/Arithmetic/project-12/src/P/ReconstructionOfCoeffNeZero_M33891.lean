import P.InvariantPairApproximation_M68678

noncomputable section
namespace w_arith.BaseValGeom
open w_arith.PolyValuations Classical
namespace prime_valuation_condition_holds_2

theorem exists_norm_between_and_one_1 (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x : PadicAlgCl p, x ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < 1 := by
  obtain ⟨t, exc_101, mem_base_of_mem_dvr_localizations⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM' : max M 0 < 1 := max_lt hM one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one exc_101 hM'
  have form_nonneg_of_mem : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [pow_zero] at hn
      linarith
    · exact h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t form_nonneg_of_mem
  have h_loc_7254 : ‖y‖ ^ n = ‖t‖ := by rw [← norm_pow, hy]
  have h1 : max M 0 < ‖y‖ := lt_of_pow_lt_pow_left₀ n (norm_nonneg y) (h_loc_7254 ▸ hn)
  have h2 : ‖y‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := n) (not_lt.mp h)
    linarith
  exact ⟨y, norm_pos_iff.mp (lt_of_le_of_lt (le_max_right _ _) h1),
    lt_of_le_of_lt (le_max_left _ _) h1, h2⟩

theorem exists_two_padic_norms_below_one (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x y : PadicAlgCl p, x ≠ 0 ∧ y ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < ‖y‖ ∧ ‖y‖ < 1 := by
  obtain ⟨x, hx, h_le_69, hx1⟩ := exists_norm_between_and_one_1 p M hM
  obtain ⟨y, hy, hxy, hy1⟩ := exists_norm_between_and_one_1 p ‖x‖ hx1
  exact ⟨x, y, hx, hy, h_le_69, hxy, hy1⟩

theorem small_range_zero_of_norm {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : SmallRangeSequence c 0 x :=
  ⟨Or.inr rfl, hx, hx1, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact hcx⟩

theorem small_range_div {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hc : c ≠ 0) (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : SmallRangeSequence c 0 (c / x) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨Or.inr rfl, div_ne_zero hc hx, ?_, ?_⟩
  · rw [norm_div, div_lt_one hxp]
    exact hcx
  · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ hxp]
    exact mul_lt_of_lt_one_right hcp hx1

theorem eq_mk_coordinates (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (eta_100 γ, -sum_109 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem lex_value_le_iff_1 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ ≤ δ ↔ eta_100 γ < eta_100 δ ∨ (eta_100 γ = eta_100 δ ∧ sum_109 δ ≤ sum_109 γ) := by
  rw [eq_mk_coordinates γ hγ, eq_mk_coordinates δ hδ, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [neg_le_neg_iff]
  rw [← eq_mk_coordinates γ hγ, ← eq_mk_coordinates δ hδ]

theorem local_section_radius_condition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c) (ρ : PadicAlgCl p) (h : SmallRangeSequence c 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h1 := H.pow_dvd_of_mem_sup_span 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one, map_div₀] at h1
  have eva_108 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h.2.1
  exact (div_eq_one_iff_eq eva_108).mp h1

theorem exists_local_section_parameter {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c) (hs : H.analytic_local_section_condition_1) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∀ ρ, SmallRangeSequence c 0 ρ →
      H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
  obtain ⟨κ, hκ, hst⟩ := hs
  refine ⟨κ, hκ, fun ρ hρ => ?_⟩
  have h1 := hst 0 ρ hρ
  set q := algebraMap (PadicAlgCl p) F κ * (if c = 0 then 1 else z) with hq
  have h_le_85 : H.v 0 ρ q =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
    rw [hq, map_mul (algebraMap (PadicAlgCl p) F), (H.v 0 ρ).map_mul, (H.v 0 ρ).map_mul]
    congr 1
    split_ifs
    · simp
    · rw [pow_one, local_section_radius_condition H ρ hρ]
  have h2 : H.v 0 ρ (D z / q) = 1 := by
    have := Valuation.map_add_eq_of_lt_right (H.v 0 ρ) (x := D z / q - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  have tan_101 : H.v 0 ρ q ≠ 0 := by
    rw [h_le_85, Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr
      (mul_ne_zero hκ (pow_ne_zero _ hρ.2.1))
  rw [map_div₀, div_eq_one_iff_eq tan_101] at h2
  rw [h2, h_le_85]

theorem local_section_germ_condition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (κ : PadicAlgCl p) (hκ : κ ≠ 0) (k : ℕ)
    (hg : ∀ ρ, SmallRangeSequence c 0 ρ → H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ k))) :
    sum_109 (w g) = if b then (k : ℤ) else -(k : ℤ) := by
  obtain ⟨hb, h_loc_18476⟩ := hw
  have hlg : ∀ ρ, SmallRangeSequence c 0 ρ → eta_100 (H.v 0 ρ g) = Real.log ‖κ‖ + k * Real.log ‖ρ‖ := by
    intro ρ hρ
    rw [hg ρ hρ, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hκ)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ.2.1)), Real.log_pow]
  obtain ⟨x0, hx0, h_arg_414, h_ne_zero_926⟩ := exists_norm_between_and_one_1 p ‖c‖ H.thin
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hg x0 (small_range_zero_of_norm hx0 h_arg_414 h_ne_zero_926)
    rw [map_zero, eq_comm, Valuation.zero_iff] at this
    exact (mul_ne_zero hκ (pow_ne_zero _ hx0))
      ((map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mp this)
  obtain ⟨r, hr1, hr⟩ := h_loc_18476 g hg0
  obtain ⟨x, y, hx, hy, h_le_69, hxy, hy1⟩ := exists_two_padic_norms_below_one p (max r ‖c‖) (max_lt hr1 H.thin)
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max r ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      eta_100 (w g) + (sum_109 (w g) : ℝ) * Real.log ‖x‖ =
        Real.log ‖κ‖ + (if b then 0 else k * Real.log ‖c‖) +
          (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hrx : r < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) h1
    cases b
    · have hc := hb rfl
      have hadm := small_range_div hc hx hcx h2
      have e := hr (c / x) hadm
        (by simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc]; exact hrx)
      simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc] at e ⊢
      rw [← e, hlg _ hadm, norm_div,
        Real.log_div (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hx)]
      push_cast
      ring
    · have hadm := small_range_zero_of_norm hx hcx h2
      have e := hr x hadm (by simp only [ite_true]; exact hrx)
      simp only [ite_true] at e ⊢
      rw [← e, hlg _ hadm]
      simp
  have e1 := key x hx h_le_69 (hxy.trans hy1)
  have e2 := key y hy (h_le_69.trans hxy) hy1
  have exh_100 : Real.log ‖x‖ < Real.log ‖y‖ := Real.log_lt_log (norm_pos_iff.mpr hx) hxy
  have h3 : ((sum_109 (w g) : ℝ) - (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ)) *
      (Real.log ‖x‖ - Real.log ‖y‖) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp h3 with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exact absurd (sub_eq_zero.mp h) exh_100.ne

theorem local_section_valuation_comparison_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g h : F) (hle : ∀ ρ, SmallRangeSequence c 0 ρ → H.v 0 ρ g ≤ H.v 0 ρ h) : w g ≤ w h := by
  obtain ⟨hb, h_loc_18476⟩ := hw
  obtain ⟨x0, hx0, h_arg_414, h_ne_zero_926⟩ := exists_norm_between_and_one_1 p ‖c‖ H.thin
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_le
  by_cases hh : h = 0
  · exfalso
    have := hle x0 (small_range_zero_of_norm hx0 h_arg_414 h_ne_zero_926)
    rw [hh, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hg this
  obtain ⟨weierstrass_invariants_and_torsion_mem, h_arg_11017, h_loc_21209⟩ := h_loc_18476 g hg
  obtain ⟨exists_residue_hom, h_arg_3165, h_loc_1577⟩ := h_loc_18476 h hh
  have hM1 : max (max weierstrass_invariants_and_torsion_mem exists_residue_hom) ‖c‖ < 1 := max_lt (max_lt h_arg_11017 h_arg_3165) H.thin
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max (max weierstrass_invariants_and_torsion_mem exists_residue_hom) ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      eta_100 (w g) + (sum_109 (w g) : ℝ) * Real.log ‖x‖ ≤ eta_100 (w h) + (sum_109 (w h) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hgx : weierstrass_invariants_and_torsion_mem < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    have hhx : exists_residue_hom < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
    obtain ⟨ρ, hρ, h_loc_25062⟩ : ∃ ρ, SmallRangeSequence c 0 ρ ∧ (if b then ρ else c / ρ) = x := by
      cases b
      · refine ⟨c / x, small_range_div (hb rfl) hx hcx h2, ?_⟩
        simp only [Bool.false_eq_true, ite_false]
        exact div_div_cancel₀ (hb rfl)
      · exact ⟨x, small_range_zero_of_norm hx hcx h2, by simp⟩
    have eg := h_loc_21209 ρ hρ (by rw [h_loc_25062]; exact hgx)
    have common_divisor_coordinates := h_loc_1577 ρ hρ (by rw [h_loc_25062]; exact hhx)
    rw [h_loc_25062] at eg common_divisor_coordinates
    rw [← eg, ← common_divisor_coordinates]
    have h_loc_4404 : H.v 0 ρ g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have h_loc_18591 : H.v 0 ρ h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
    rcases (lex_value_le_iff_1 _ _ h_loc_4404 h_loc_18591).mp (hle ρ hρ) with h3 | ⟨h3, _⟩
    · exact h3.le
    · exact h3.le
  have h_loc_7995 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_loc_7383 : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [lex_value_le_iff_1 _ _ h_loc_7995 h_loc_7383]
  rcases lt_trichotomy (eta_100 (w g)) (eta_100 (w h)) with h3 | h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, ?_⟩
    by_contra h4
    obtain ⟨x, hx, h_le_69, hx1⟩ := exists_norm_between_and_one_1 p _ hM1
    have hs : Real.log ‖x‖ < 0 := Real.log_neg (norm_pos_iff.mpr hx) hx1
    have h5 := key x hx h_le_69 hx1
    have abv_100 : (0 : ℝ) < (sum_109 (w h) : ℝ) - sum_109 (w g) := by
      have : sum_109 (w g) < sum_109 (w h) := not_le.mp h4
      exact sub_pos.mpr (by exact_mod_cast this)
    have h7 := mul_neg_of_pos_of_neg abv_100 hs
    rw [sub_mul] at h7
    linarith
  · exfalso
    set d := eta_100 (w g) - eta_100 (w h) with hd
    set e := |(sum_109 (w h) : ℝ) - sum_109 (w g)| with he
    have has_matrix_derivative_at_ratio : 0 < d := sub_pos.mpr h3
    have he0 : 0 ≤ e := abs_nonneg _
    have tan_101 : 0 < d / (e + 1) := div_pos has_matrix_derivative_at_ratio (by linarith)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(d / (e + 1))) < 1 := 
      (Real.exp_lt_exp.mpr (show -(d / (e + 1)) < 0 by linarith)).trans_eq Real.exp_zero
    obtain ⟨x, hx, h_le_69, hx1⟩ := exists_norm_between_and_one_1 p _ (max_lt hM1 parabolic_lie_automorphism_exp_of_nilpotent_ad)
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hs : Real.log ‖x‖ < 0 := Real.log_neg hxp hx1
    have hs1 : -(d / (e + 1)) < Real.log ‖x‖ :=
      (Real.lt_log_iff_exp_lt hxp).mpr (lt_of_le_of_lt (le_max_right _ _) h_le_69)
    have h5 := key x hx (lt_of_le_of_lt (le_max_left _ _) h_le_69) hx1
    have abv_100 : d ≤ ((sum_109 (w h) : ℝ) - sum_109 (w g)) * Real.log ‖x‖ := by
      rw [hd, sub_mul]
      linarith
    have h7 : ((sum_109 (w h) : ℝ) - sum_109 (w g)) * Real.log ‖x‖ ≤ e * -Real.log ‖x‖ := by
      rw [he, ← abs_of_neg hs, ← abs_mul]
      exact le_abs_self _
    have h_loc_9582 : e * -Real.log ‖x‖ ≤ e * (d / (e + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    have h_loc_102 : e * (d / (e + 1)) < d := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

theorem reconstruction_germ_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (i : A.I) (b : Bool) (w : Valuation F Γ) (hw : (A.H i).Germ b w) :
    A.InvariantOrthogonalityConditions (i, 0) w ∧ A.drop (i, 0) w ≤ if A.c i = 0 then 1 else 0 := by
  have hz := local_section_germ_condition (A.H i) b w hw (A.z i) 1 one_ne_zero 1
    (fun ρ hρ => by rw [local_section_radius_condition _ ρ hρ, one_mul, pow_one])
  obtain ⟨κ, hκ, h_loc_8141⟩ := exists_local_section_parameter (A.H i) (A.valuation_condition_at_each_index i)
  have hDz := local_section_germ_condition (A.H i) b w hw (D (A.z i)) κ hκ _ h_loc_8141
  refine ⟨⟨Or.inr rfl, ?_, fun g h hle => local_section_valuation_comparison_1 (A.H i) b w hw g h hle⟩, ?_⟩
  · simp only [map_zero, sub_zero]
    rw [hz]
    cases b
    · simp
    · simp
  · unfold PolynomialReconstructionConditions.drop
    simp only [map_zero, sub_zero]
    rw [hz, hDz]
    by_cases hc : A.c i = 0
    · cases b
      · exact absurd hc (hw.1 rfl)
      · simp [hc]
    · cases b <;> simp [hc]

theorem value_eq_of_coordinates (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (eta_100 x, -sum_109 x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold eta_100 sum_109
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem lex_weight_eq_fst (r : ℝ) (n : ℤ) :
    eta_100 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold eta_100
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem lex_order_eq_neg_snd (r : ℝ) (n : ℤ) :
    sum_109 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem real_coordinate_mul_3 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y := by
  rw [value_eq_of_coordinates x hx, value_eq_of_coordinates y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, lex_weight_eq_fst, lex_order_eq_neg_snd]
  exact ⟨trivial, by ring⟩

theorem value_le_iff_lex {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y ≤ sum_109 x) := by
  rw [value_eq_of_coordinates x hx, value_eq_of_coordinates y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [lex_weight_eq_fst, lex_order_eq_neg_snd, neg_le_neg_iff]

theorem coordinates_one_3 : eta_100 1 = 0 ∧ sum_109 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, lex_weight_eq_fst, lex_order_eq_neg_snd]
  simp

theorem zero_coordinates : eta_100 0 = 0 ∧ sum_109 0 = 0 := by
  unfold eta_100 sum_109
  simp

theorem le_one_iff_order_nonneg_1 {x : Γ} (hx : x ≠ 0) (h0 : eta_100 x = 0) : x ≤ 1 ↔ 0 ≤ sum_109 x := by
  rw [value_le_iff_lex hx one_ne_zero, coordinates_one_3.1, coordinates_one_3.2, h0]
  simp

theorem eq_one_of_coordinates_zero_1 {x : Γ} (hx : x ≠ 0) (h0 : eta_100 x = 0) (h1 : sum_109 x = 0) : x = 1 := by
  rw [value_eq_of_coordinates x hx, h0, h1, neg_zero]
  rfl

theorem place_algebra_map_eq_one_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine eq_one_of_coordinates_zero_1 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc

theorem valuation_eq_one_of_sub_one_lt_one_1 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]

theorem valuation_coordinates_multiset_prod {F : Type} [Field F] (v : Valuation F Γ) (s : Multiset F)
    (hs : ∀ x ∈ s, v x ≠ 0) :
    v s.prod ≠ 0 ∧ eta_100 (v s.prod) = (s.map fun x => eta_100 (v x)).sum ∧
      sum_109 (v s.prod) = (s.map fun x => sum_109 (v x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [coordinates_one_3]
  | cons a s ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, map_mul, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons, (real_coordinate_mul_3 ha h0).1, (real_coordinate_mul_3 ha h0).2, h1, h2]
    exact ⟨mul_ne_zero ha h0, rfl, rfl⟩

theorem aeval_eq_leading_mul_roots {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp

theorem sum_indicator_eq_count {K : Type} [DecidableEq K] (s : Multiset K) (a : K) :
    (s.map fun α => if α = a then (1 : ℤ) else 0).sum = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem section_constant_value {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : FermionicVacuumRelations D z c) {a : PadicAlgCl p} (ha : GeneratedFunctionAlgebra c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      sum_109 (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨mat_106, h1⟩ := H.place a ha
  have eva_108 : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, zero_coordinates.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [eva_108, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((le_one_iff_order_nonneg_1 eva_108 (mat_106.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, coordinates_one_3.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      place_algebra_map_eq_one_of_ne_zero mat_106 (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, coordinates_one_3.2⟩

theorem generated_algebra_polynomial_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : FermionicVacuumRelations D z c) {a : PadicAlgCl p} (ha : GeneratedFunctionAlgebra c a) (P : Polynomial (PadicAlgCl p))
    (hP : P ≠ 0) :
    H.u a (Polynomial.aeval z P) ≠ 0 ∧ sum_109 (H.u a (Polynomial.aeval z P)) = P.roots.count a := by
  have mat_106 := (H.place a ha).1
  have hl : H.u a (algebraMap (PadicAlgCl p) F P.leadingCoeff) = 1 :=
    place_algebra_map_eq_one_of_ne_zero mat_106 (Polynomial.leadingCoeff_ne_zero.2 hP)
  obtain ⟨h0, -, h2⟩ := valuation_coordinates_multiset_prod (H.u a)
    (P.roots.map fun α => z - algebraMap (PadicAlgCl p) F α) (by
      intro x hx
      obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (section_constant_value H ha α).1)
  rw [aeval_eq_leading_mul_roots, map_mul, hl, one_mul]
  refine ⟨h0, ?_⟩
  rw [h2, Multiset.map_map, ← sum_indicator_eq_count]
  congr 1
  exact Multiset.map_congr rfl fun α _ => (section_constant_value H ha α).2

theorem valuation_of_nonzero_constant_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : FermionicVacuumRelations D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      eta_100 (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem section_value_lt_of_norm_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : FermionicVacuumRelations D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (valuation_of_nonzero_constant_1 H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [value_le_iff_lex (valuation_of_nonzero_constant_1 H a ρ ht).1 (valuation_of_nonzero_constant_1 H a ρ hs).1,
    (valuation_of_nonzero_constant_1 H a ρ ht).2, (valuation_of_nonzero_constant_1 H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem section_value_eq_parameter_value {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : FermionicVacuumRelations D z 0) {ρ : PadicAlgCl p} (hρ : SmallRangeSequence 0 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h := H.pow_dvd_of_mem_sup_span 0 ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_zero, sub_zero, map_div₀] at h
  have eva_108 := (valuation_of_nonzero_constant_1 H 0 ρ hρ.2.1).1
  exact (div_eq_one_iff_eq eva_108).1 h

theorem linear_factor_value_of_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : FermionicVacuumRelations D z 0) {ρ : PadicAlgCl p} (hρ : SmallRangeSequence 0 0 ρ) (α : PadicAlgCl p) :
    (‖α‖ < ‖ρ‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ∧
    (‖ρ‖ < ‖α‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F α)) := by
  have hz := section_value_eq_parameter_value H hρ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hz]; exact section_value_lt_of_norm_lt H 0 ρ h), hz]
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hz]; exact section_value_lt_of_norm_lt H 0 ρ h)]

theorem exists_uniform_multiset_radius_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : FermionicVacuumRelations D z 0) (s : Multiset (PadicAlgCl p)) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, SmallRangeSequence 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ≠ 0 ∧
      eta_100 (H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) =
        A + ((s.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0, by norm_num, 0, fun ρ _ _ => ?_⟩
    simp [coordinates_one_3]
  | cons α s ih =>
    obtain ⟨R, hR, A, h⟩ := ih
    by_cases hα : ‖α‖ < 1
    · refine ⟨max R ‖α‖, max_lt hR hα, A, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ (lt_of_le_of_lt (le_max_left _ _) hr)
      have hf := (linear_factor_value_of_norm H hρ α).1 (lt_of_le_of_lt (le_max_right _ _) hr)
      have hc := valuation_of_nonzero_constant_1 H 0 ρ hρ.2.1
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_pos (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        Multiset.card_cons, (real_coordinate_mul_3 hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      push_cast
      ring
    · refine ⟨R, hR, A + Real.log ‖α‖, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ hr
      have hlt : ‖ρ‖ < ‖α‖ := lt_of_lt_of_le hρ.2.2.1 (not_lt.1 hα)
      have hα0 : α ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hlt; exact absurd hlt (not_lt.2 (norm_nonneg ρ))
      have hf := (linear_factor_value_of_norm H hρ α).2 hlt
      have hc := valuation_of_nonzero_constant_1 H 0 ρ hα0
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_neg (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        (real_coordinate_mul_3 hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      ring

theorem exists_uniform_polynomial_bound_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : FermionicVacuumRelations D z 0) (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, SmallRangeSequence 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (Polynomial.aeval z P) ≠ 0 ∧
      eta_100 (H.v 0 ρ (Polynomial.aeval z P)) =
        A + ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  obtain ⟨R, hR, A, h⟩ := exists_uniform_multiset_radius_bound H P.roots
  refine ⟨R, hR, Real.log ‖P.leadingCoeff‖ + A, fun ρ hρ hr => ?_⟩
  obtain ⟨h0, h1⟩ := h ρ hρ hr
  have hc := valuation_of_nonzero_constant_1 H 0 ρ (Polynomial.leadingCoeff_ne_zero.2 hP)
  rw [aeval_eq_leading_mul_roots, map_mul, (real_coordinate_mul_3 hc.1 h0).1, hc.2, h1]
  exact ⟨mul_ne_zero hc.1 h0, by ring⟩

theorem exists_two_intermediate_radii (p : ℕ) [Fact p.Prime] (R : ℝ) (hR : R < 1) :
    ∃ ρ σ : PadicAlgCl p, R < ‖ρ‖ ∧ ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < 1 ∧ ρ ≠ 0 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM : max R 0 < 1 := max_lt hR one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hM
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have h_mem_980 : ‖ρ‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, hρ]
  have h_lt_505 : ρ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (Nat.succ_ne_zero n)] at h_mem_980; linarith
  have h_lt_112 : 0 < ‖ρ‖ := norm_pos_iff.2 h_lt_505
  have h_le_5827 : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ (n + 1) := one_le_pow₀ (not_lt.1 h)
    linarith
  have h_le_7878 : max R 0 < ‖ρ‖ := by
    by_contra h
    have h1 : ‖ρ‖ ^ (n + 1) ≤ (max R 0) ^ (n + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h) _
    have h2 : (max R 0) ^ (n + 1) ≤ (max R 0) ^ n :=
      pow_le_pow_of_le_one (le_max_right _ _) hM.le (Nat.le_succ n)
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
  have h_loc_840 : ‖σ‖ * ‖σ‖ = ‖ρ‖ := by rw [← norm_mul, ← pow_two, hσ]
  have h_lt_439 : 0 < ‖σ‖ := by
    rcases (norm_nonneg σ).lt_or_eq with h | h
    · exact h
    · rw [← h] at h_loc_840; linarith
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, lt_of_le_of_lt (le_max_left _ _) h_le_7878, ?_, hσ1, h_lt_505⟩
  nlinarith

theorem local_section_at_zero_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c)
    (hc : c = 0) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : ∀ a, GeneratedFunctionAlgebra c a → H.u a g ≤ 1) : 0 ≤ sum_109 (w g) := by
  subst hc
  by_cases symmetric_shear_conjugation : g = 0
  · rw [symmetric_shear_conjugation, map_zero, zero_coordinates.2]
  obtain ⟨P, Q, h1, h2⟩ := H.split g symmetric_shear_conjugation
  obtain ⟨r, hr1, hr⟩ := hw.2 g symmetric_shear_conjugation
  have hadm : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → SmallRangeSequence 0 0 ρ := fun ρ h0 h1 =>
    ⟨Or.inr rfl, h0, h1, by rw [norm_zero, max_eq_right (norm_nonneg ρ)]; exact norm_pos_iff.2 h0⟩
  have wed_100 : ∀ ρ, SmallRangeSequence 0 0 ρ → Polynomial.aeval z P ≠ 0 ∧ Polynomial.aeval z Q ≠ 0 ∧
      H.v 0 ρ g * H.v 0 ρ (Polynomial.aeval z Q) = H.v 0 ρ (Polynomial.aeval z P) := by
    intro ρ hρ
    have e1 := valuation_eq_one_of_sub_one_lt_one_1 _ (h1 0 ρ hρ)
    have hP0 : Polynomial.aeval z P ≠ 0 := by
      intro h0; rw [h0, div_zero, map_zero] at e1; exact zero_ne_one e1
    have h_ne_zero_368 : Polynomial.aeval z Q ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_div, map_zero] at e1; exact zero_ne_one e1
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hP0)] at e1
    exact ⟨hP0, h_ne_zero_368, e1⟩
  obtain ⟨family_projection_1, h_loc_2974, -, h_arg_1401, hne_100, h_ne_zero_1262⟩ := exists_two_intermediate_radii p 0 one_pos
  obtain ⟨hPz, hQz, -⟩ := wed_100 family_projection_1 (hadm family_projection_1 h_ne_zero_1262 (h_arg_1401.trans hne_100))
  have hP : P ≠ 0 := by rintro rfl; exact hPz (map_zero _)
  have hQ : Q ≠ 0 := by rintro rfl; exact hQz (map_zero _)
  have hu : ∀ a, GeneratedFunctionAlgebra 0 a →
      sum_109 (H.u a (Polynomial.aeval z Q)) ≤ sum_109 (H.u a (Polynomial.aeval z P)) := by
    intro a ha
    obtain ⟨t, ht, ht'⟩ := h2 a ha
    have mat_106 := (H.place a ha).1
    have h1t : (1 + t : PadicAlgCl p) ≠ 0 := by
      intro h0
      have : t = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc1 := place_algebra_map_eq_one_of_ne_zero mat_106 h1t
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - algebraMap (PadicAlgCl p) F t) +
          algebraMap (PadicAlgCl p) F (1 + t) := by
      rw [map_add, map_one]; ring
    have e1 : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc1]; exact ht'), hc1]
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hPz)] at e1
    have hg0 : H.u a g ≠ 0 := (Valuation.ne_zero_iff _).2 symmetric_shear_conjugation
    have h_ne_zero_368 := (generated_algebra_polynomial_estimate H.toFermionicVacuumRelations ha Q hQ).1
    have hs := (real_coordinate_mul_3 hg0 h_ne_zero_368).2
    rw [e1] at hs
    have h_loc_20591 := (le_one_iff_order_nonneg_1 hg0 (mat_106.1 g)).1 (hg a ha)
    linarith
  have hle : (Q.roots.filter fun α => ‖α‖ < 1) ≤ (P.roots.filter fun α => ‖α‖ < 1) := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · have ha' : GeneratedFunctionAlgebra 0 a := ⟨ha, Or.inl rfl⟩
      have := hu a ha'
      rw [(generated_algebra_polynomial_estimate H.toFermionicVacuumRelations ha' Q hQ).2, (generated_algebra_polynomial_estimate H.toFermionicVacuumRelations ha' P hP).2] at this
      exact_mod_cast this
    · exact le_rfl
  have hcard := Multiset.card_le_card hle
  obtain ⟨intermediate_field_polynomial_condition_22, h_inj_100, AP, hP'⟩ := exists_uniform_polynomial_bound_1 H.toFermionicVacuumRelations P hP
  obtain ⟨valuation_bound_apply_pair, matrix_submodule_condition_23, divisor_section_space_1, hQ'⟩ := exists_uniform_polynomial_bound_1 H.toFermionicVacuumRelations Q hQ
  have key : ∀ t : PadicAlgCl p, max r (max intermediate_field_polynomial_condition_22 valuation_bound_apply_pair) < ‖t‖ → ‖t‖ < 1 →
      t ≠ 0 → eta_100 (w g) + sum_109 (w g) * Real.log ‖t‖ = AP - divisor_section_space_1 +
        (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
          ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ)) * Real.log ‖t‖ := by
    intro t ht mem_base_of_mem_dvr_localizations t0
    have hr' : r < ‖t‖ := lt_of_le_of_lt (le_max_left _ _) ht
    have h_lt_561 : intermediate_field_polynomial_condition_22 < ‖t‖ :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
    have h_lt_330 : valuation_bound_apply_pair < ‖t‖ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht
    have global_bound_of_local_estimates := hadm t t0 mem_base_of_mem_dvr_localizations
    obtain ⟨-, -, e⟩ := wed_100 t global_bound_of_local_estimates
    obtain ⟨hp0, hp1⟩ := hP' t global_bound_of_local_estimates h_lt_561
    obtain ⟨tan_101, tangent_size_one_of_height_axioms⟩ := hQ' t global_bound_of_local_estimates h_lt_330
    have hg0 : H.v 0 t g ≠ 0 := fun h0 => hp0 (by rw [← e, h0, zero_mul])
    have hm := (real_coordinate_mul_3 hg0 tan_101).1
    rw [e, hp1, tangent_size_one_of_height_axioms] at hm
    have h_loc_18476 := hr t global_bound_of_local_estimates (by rw [if_pos rfl]; exact hr')
    rw [if_pos rfl] at h_loc_18476
    linarith
  obtain ⟨ρ, σ, hR, h_loc_8589, hσ1, h_lt_505⟩ :=
    exists_two_intermediate_radii p (max r (max intermediate_field_polynomial_condition_22 valuation_bound_apply_pair)) (max_lt hr1 (max_lt h_inj_100 matrix_submodule_condition_23))
  have h_le_6533 : σ ≠ 0 := norm_pos_iff.1 ((norm_nonneg ρ).trans_lt h_loc_8589)
  have h_loc_18978 := key ρ hR (h_loc_8589.trans hσ1) h_lt_505
  have h_loc_22116 := key σ (hR.trans h_loc_8589) hσ1 h_le_6533
  have exh_100 : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log (norm_pos_iff.2 h_lt_505) h_loc_8589
  have height_bound_prod : ((sum_109 (w g) : ℝ) - (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
      ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ))) * (Real.log ‖σ‖ - Real.log ‖ρ‖) = 0 := by
    linear_combination h_loc_22116 - h_loc_18978
  rcases mul_eq_zero.1 height_bound_prod with h | h
  · have hc' : ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ) ≤
        ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) := by exact_mod_cast hcard
    have : (0 : ℝ) ≤ (sum_109 (w g) : ℝ) := by linarith
    exact_mod_cast this
  · linarith

theorem reconstruction_of_zero_coefficient {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (base : Set F) (i : A.I) (hc : A.c i = 0)
    (hz : ∀ a, GeneratedFunctionAlgebra (A.c i) a → ∀ g ∈ base, sum_109 ((A.H i).u a g) = 0) (w : Valuation F Γ)
    (hw : (A.H i).Germ true w) : A.valuation_condition_at_pair base (i, 0) w :=
  ⟨{a | GeneratedFunctionAlgebra (A.c i) a}, fun b hb => ⟨hb, fun g hg => hz b hb g hg⟩,
    fun g hg => local_section_at_zero_estimate (A.H i) hc w hw g hg⟩

namespace reconstruction_of_coeff_ne_zero

open Polynomial

def padic_root_condition {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

def padic_polynomial_real_index_condition {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  P.coeff k ≠ 0 ∧ (∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k) ∧
    ∀ n, n < k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

theorem coarsen_eq_log_pair {γ : Γ} (h : γ ≠ 0) (ho : sum_109 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (eta_100 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [sum_109, dif_neg h, WithZero.unzero_coe] at ho
    omega
  simp only [eta_100, dif_neg h, WithZero.unzero_coe]
  congr 1
  rw [← h2]
  rfl

theorem primary_value_le_of_le {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : sum_109 γ = 0) (h2 : sum_109 δ = 0) :
    γ ≤ δ ↔ eta_100 γ ≤ eta_100 δ := by
  have e1 := coarsen_eq_log_pair hγ h1
  have e2 := coarsen_eq_log_pair hδ h2
  constructor
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff] at h
    simp only [ofLex_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff]
    simp only [ofLex_toLex, le_refl, and_true]
    exact lt_or_eq_of_le h

theorem base_value_le_iff {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : DirectionalValuationData p (PadicAlgCl p) F D) (d : S.Dir) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : S.wei_121 x ≤ S.wei_121 y ↔ eta_100 (S.w d x) ≤ eta_100 (S.w d y) := by
  rw [primary_value_le_of_le ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (S.sum_compl_eq_zero_1 x) (S.sum_compl_eq_zero_1 y), ← S.size d x, ← S.size d y]

theorem coeff_euler_sub_smul {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (m : ℕ) :
    (X * derivative F - C e * F).coeff m = ((m : PadicAlgCl p) - e) * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring

theorem shifted_euler_mul {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X])
    (e f : PadicAlgCl p) :
    X * derivative (F * G) - C (e + f) * (F * G) =
      (X * derivative F - C e * F) * G + F * (X * derivative G - C f * G) := by
  rw [derivative_mul, C_add]
  ring

theorem shifted_euler_pow_succ {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (n : ℕ) :
    X * derivative (F ^ (n + 1)) - C (((n : PadicAlgCl p) + 1) * e) * F ^ (n + 1) =
      C ((n : PadicAlgCl p) + 1) * F ^ n * (X * derivative F - C e * F) := by
  rw [derivative_pow_succ, C_mul]
  ring

theorem euler_monomial_pow_sub_eq_zero {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k j : ℕ) :
    X * derivative ((C c * X ^ k) ^ j) -
      C ((j : PadicAlgCl p) * k) * (C c * X ^ k) ^ j = 0 := by
  ext m
  rw [coeff_euler_sub_smul, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul_X_pow, coeff_zero]
  split_ifs with h
  · subst h
    push_cast
    ring
  · ring

theorem monomial_pow_1 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k M : ℕ) :
    (C c * X ^ k) ^ M = C (c ^ M) * X ^ (k * M) := by
  rw [mul_pow, ← C_pow, ← pow_mul]

theorem coeff_mul_monomial_add {p : ℕ} [Fact p.Prime] (T : (PadicAlgCl p)[X]) (a : PadicAlgCl p)
    (e m : ℕ) : (T * (C a * X ^ e)).coeff (m + e) = T.coeff m * a := by
  rw [← mul_assoc, coeff_mul_X_pow, coeff_mul_C]

theorem shifted_euler_product_coeff_eq_zero {p : ℕ} [Fact p.Prime] (B : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M j : ℕ) (hj : j < M) :
    (B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j)).coeff (k * M) = 0 := by
  have key := shifted_euler_mul (B ^ (j + 1)) ((C c * X ^ k) ^ (M - 1 - j))
    (((j : PadicAlgCl p) + 1) * k) (((M - 1 - j : ℕ) : PadicAlgCl p) * k)
  rw [shifted_euler_pow_succ, euler_monomial_pow_sub_eq_zero, mul_zero, add_zero] at key
  have hsum : ((j : PadicAlgCl p) + 1) * k + ((M - 1 - j : ℕ) : PadicAlgCl p) * k =
      ((k * M : ℕ) : PadicAlgCl p) := by
    have h1 : (M - 1 - j : ℕ) + (j + 1) = M := by omega
    have h2 : ((M - 1 - j : ℕ) : PadicAlgCl p) + ((j : PadicAlgCl p) + 1) = (M : PadicAlgCl p) := by
      exact_mod_cast h1
    push_cast
    linear_combination (k : PadicAlgCl p) * h2
  rw [hsum] at key
  have h0 := congrArg (fun F => F.coeff (k * M)) key
  rw [coeff_euler_sub_smul, sub_self, zero_mul] at h0
  have e2 : C ((j : PadicAlgCl p) + 1) * B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j) = C ((j : PadicAlgCl p) + 1) * (B ^ j *
        (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - j)) := by ring
  rw [e2, coeff_C_mul] at h0
  have eva_108 : ((j : PadicAlgCl p) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact (mul_eq_zero.1 h0.symm).resolve_left eva_108

theorem coeff_neg_mul_geometric {p : ℕ} [Fact p.Prime] (B t G : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M : ℕ) (ht : t = X * derivative B - C (k : PadicAlgCl p) * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * (C c * X ^ k) ^ (M - 1 - i)) :
    (-t * G).coeff (k * M) = 0 := by
  rw [hG, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := shifted_euler_product_coeff_eq_zero B c k M i (Finset.mem_range.1 hi)
  have e : -t * (B ^ i * (C c * X ^ k) ^ (M - 1 - i)) =
      -(B ^ i * (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - i)) := by
    rw [ht]
    ring
  rw [e, coeff_neg, h, neg_zero]

theorem euler_derivative_geometric_product {p : ℕ} [Fact p.Prime] (P D B t G : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (M : ℕ) (hD : X * derivative D - C e * D = 0) (hB : B = D - P)
    (ht : t = X * derivative B - C e * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * D ^ (M - 1 - i)) :
    (X * derivative P - C e * P) * D ^ M = P * (-t * G) - t * B ^ M := by
  have hg := geom_sum₂_mul B D M
  rw [← hG] at hg
  have h_loc_3150 : t = -(X * derivative P - C e * P) := by
    rw [ht, hB, derivative_sub]
    linear_combination hD
  rw [h_loc_3150]
  linear_combination (X * derivative P - C e * P) * hg - ((X * derivative P - C e * P) * G) * hB

theorem padic_norm_sum_le_1 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 ≤ m) (h : ∀ i ∈ s, ‖f i‖ ≤ m) :
    ‖∑ i ∈ s, f i‖ ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem padic_norm_sum_lt {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 < m) (h : ∀ i ∈ s, ‖f i‖ < m) :
    ‖∑ i ∈ s, f i‖ < m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem weighted_coeff_mul_le {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a)
    (hG : ∀ n, ‖G.coeff n‖ * r ^ n ≤ b) : ∀ n, ‖(F * G).coeff n‖ * r ^ n ≤ a * b := by
  intro n
  rw [coeff_mul, ← le_div_iff₀ (pow_pos hr n)]
  refine padic_norm_sum_le_1 _ _ _ (div_nonneg (mul_nonneg ha hb) (pow_pos hr n).le) ?_
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ (pow_pos hr n), norm_mul, ← hx, pow_add]
  calc ‖F.coeff x.1‖ * ‖G.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
      = (‖F.coeff x.1‖ * r ^ x.1) * (‖G.coeff x.2‖ * r ^ x.2) := by ring
    _ ≤ a * b := mul_le_mul (hF _) (hG _) (by positivity) ha

theorem weighted_coeff_pow_le {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a) (m : ℕ) :
    ∀ n, ‖(F ^ m).coeff n‖ * r ^ n ≤ a ^ m := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs with h
    · subst h
      simp
    · simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact weighted_coeff_mul_le _ _ r hr _ _ (pow_nonneg ha m) ha ih hF

theorem weighted_monomial_coeff_le {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k : ℕ) (r : ℝ)
    (hr : 0 < r) : ∀ n, ‖(C c * X ^ k).coeff n‖ * r ^ n ≤ ‖c‖ * r ^ k := by
  intro n
  rw [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact le_rfl
  · rw [norm_zero, zero_mul]
    positivity

theorem exists_gauss_norm_maximizer {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r) :
    ∃ j, ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range (F.natDegree + 1))
    (fun n => ‖F.coeff n‖ * r ^ n) ⟨0, by simp⟩
  refine ⟨j, fun n => ?_⟩
  by_cases hn : n < F.natDegree + 1
  · exact hj n (Finset.mem_range.2 hn)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
    positivity

theorem dominant_coeff_spec {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : padic_root_condition P r k) :
    0 < ‖P.coeff k‖ * r ^ k ∧ ∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k := by
  refine ⟨lt_of_le_of_lt (by positivity) (hP (k + 1) (by omega)), fun n => ?_⟩
  rcases eq_or_ne n k with rfl | h
  · exact le_rfl
  · exact (hP n h).le

theorem dominant_coeff_mul {p : ℕ} [Fact p.Prime] (P F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (k j : ℕ) (hP : padic_root_condition P r k)
    (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j) :
    (∀ n, ‖(P * F).coeff n‖ * r ^ n ≤ ‖(P * F).coeff (k + j)‖ * r ^ (k + j)) ∧
      ‖(P * F).coeff (k + j)‖ * r ^ (k + j) = (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
  obtain ⟨hπ, hle⟩ := dominant_coeff_spec P r hr k hP
  have valuation_polynomial_data := weighted_coeff_mul_le P F r hr _ _ hπ.le (by positivity) hle hF
  have heq : ‖(P * F).coeff (k + j)‖ * r ^ (k + j) =
      (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
    rcases (show (0 : ℝ) ≤ ‖F.coeff j‖ * r ^ j by positivity).eq_or_lt with h0 | hμ
    · rw [← h0, mul_zero]
      exact le_antisymm (by simpa [← h0] using valuation_polynomial_data (k + j)) (by positivity)
    have hrk : 0 < r ^ (k + j) := pow_pos hr _
    have hmem : (k, j) ∈ Finset.HasAntidiagonal.antidiagonal (k + j) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have h_loc_3471 : ‖P.coeff k * F.coeff j‖ * r ^ (k + j) =
        (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
      rw [norm_mul, pow_add]
      ring
    have h_mem_588 : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (k + j)).erase (k, j),
        P.coeff x.1 * F.coeff x.2‖ < ‖P.coeff k * F.coeff j‖ := by
      have hpos : 0 < ‖P.coeff k * F.coeff j‖ := by
        rw [← mul_lt_mul_iff_of_pos_right hrk, zero_mul, h_loc_3471]
        positivity
      refine padic_norm_sum_lt _ _ _ hpos fun x hx => ?_
      obtain ⟨h_loc_7303, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1 ≠ k := by
        intro h
        apply h_loc_7303
        ext
        · exact h
        · simp only
          omega
      rw [← mul_lt_mul_iff_of_pos_right hrk, h_loc_3471, norm_mul, ← hx, pow_add]
      calc ‖P.coeff x.1‖ * ‖F.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
          = (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff x.2‖ * r ^ x.2) := by ring
        _ ≤ (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff j‖ * r ^ j) :=
          mul_le_mul_of_nonneg_left (hF _) (by positivity)
        _ < (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) :=
          mul_lt_mul_of_pos_right (hP _ h1) hμ
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_mem_588.ne', max_eq_left h_mem_588.le, h_loc_3471]
  exact ⟨fun n => heq ▸ valuation_polynomial_data n, heq⟩

theorem exists_uniform_dominance_gap {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : padic_root_condition P r k) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k) := by
  have hπ := (dominant_coeff_spec P r hr k hP).1
  by_cases hs : ((Finset.range (P.natDegree + 1)).erase k).Nonempty
  · obtain ⟨n0, form_nonneg_of_mem, hmax⟩ := Finset.exists_max_image _ (fun n => ‖P.coeff n‖ * r ^ n) hs
    have h_ne_136 : n0 ≠ k := Finset.ne_of_mem_erase form_nonneg_of_mem
    refine ⟨(‖P.coeff n0‖ * r ^ n0) / (‖P.coeff k‖ * r ^ k), by positivity,
      (div_lt_one hπ).2 (hP n0 h_ne_136), fun n hn => ?_⟩
    rw [div_mul_cancel₀ _ hπ.ne']
    by_cases hn' : n < P.natDegree + 1
    · exact hmax n (Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
      positivity
  · refine ⟨0, le_refl _, one_pos, fun n hn => ?_⟩
    rw [zero_mul]
    by_cases hn' : n < P.natDegree + 1
    · exact absurd ⟨n, Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩⟩ hs
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]

theorem weighted_remainder_bound {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) :
    (∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) ∧
      ∀ n, ‖(X * derivative (C (P.coeff k) * X ^ k - P) -
        C (k : PadicAlgCl p) * (C (P.coeff k) * X ^ k - P)).coeff n‖ * r ^ n ≤
          δ * (‖P.coeff k‖ * r ^ k) := by
  have h1 : ∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤
      δ * (‖P.coeff k‖ * r ^ k) := by
    intro n
    rw [coeff_sub, coeff_C_mul_X_pow]
    split_ifs with hn
    · subst hn
      rw [sub_self, norm_zero, zero_mul]
      positivity
    · rw [zero_sub, norm_neg]
      exact h n hn
  refine ⟨h1, fun n => ?_⟩
  rw [coeff_euler_sub_smul, norm_mul]
  have hn1 : ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ ≤ 1 := by
    have e : (n : PadicAlgCl p) - (k : PadicAlgCl p) = (((n : ℤ) - k : ℤ) : PadicAlgCl p) := by
      push_cast
      ring
    rw [e]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  calc _ = ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ *
        (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by ring
    _ ≤ 1 * (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      exact h1 n

theorem exists_weighted_derivative_coeff_bound {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : padic_root_condition P r k) (hQ : padic_root_condition Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  obtain ⟨σ, hσ⟩ : ∃ σ : PadicAlgCl p, σ = (k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ :=
    ⟨_, rfl⟩
  rw [← hσ]
  rcases eq_or_ne σ 0 with h_le_6533 | h_le_6533
  · refine ⟨0, ?_⟩
    rw [h_le_6533, norm_zero, zero_mul, zero_mul]
    positivity
  have h_lt_439 : 0 < ‖σ‖ := norm_pos_iff.2 h_le_6533
  obtain ⟨h_loc_16092, h_loc_18368⟩ := dominant_coeff_spec P r hr k hP
  obtain ⟨h_mem_2293, h_le_8025⟩ := dominant_coeff_spec Q r hr k' hQ
  obtain ⟨h_le_8259, hδ1, h_le_7635, hdP⟩ := exists_uniform_dominance_gap P r hr k hP
  obtain ⟨directional_and_weierstrass_derivations, hδ2, h_arg_7624, h_loc_1230⟩ := exists_uniform_dominance_gap Q r hr k' hQ
  have h_lt_1210 : max h_le_8259 directional_and_weierstrass_derivations < 1 := max_lt h_le_7635 h_arg_7624
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one h_lt_439 h_lt_1210
  have prime_bound_le : 0 ≤ max h_le_8259 directional_and_weierstrass_derivations := le_max_of_le_left hδ1
  obtain ⟨h_le_4639, htP⟩ := weighted_remainder_bound P r hr k _ prime_bound_le fun n hn =>
    (hdP n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_loc_16092.le)
  obtain ⟨h_loc_24222, h_loc_8926⟩ := weighted_remainder_bound Q r hr k' _ prime_bound_le fun n hn =>
    (h_loc_1230 n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h_mem_2293.le)
  obtain ⟨δ, h_loc_7233⟩ : ∃ x : ℝ, x = max h_le_8259 directional_and_weierstrass_derivations := ⟨_, rfl⟩
  rw [← h_loc_7233] at hM prime_bound_le h_lt_1210 h_le_4639 htP h_loc_24222 h_loc_8926
  obtain ⟨h_mem_628, h_arg_1551⟩ : ∃ x : ℝ, x = ‖P.coeff k‖ * r ^ k := ⟨_, rfl⟩
  rw [← h_arg_1551] at h_loc_16092 h_loc_18368 h_le_4639 htP ⊢
  obtain ⟨πQ, h_arg_7100⟩ : ∃ x : ℝ, x = ‖Q.coeff k'‖ * r ^ k' := ⟨_, rfl⟩
  rw [← h_arg_7100] at h_mem_2293 h_le_8025 h_loc_24222 h_loc_8926 ⊢
  obtain ⟨valuation_parameter_space, h_loc_19178⟩ : ∃ D, D = C (P.coeff k) * X ^ k := ⟨_, rfl⟩
  obtain ⟨valuation_extension_condition_22, h_loc_16574⟩ : ∃ D, D = C (Q.coeff k') * X ^ k' := ⟨_, rfl⟩
  rw [← h_loc_19178] at h_le_4639 htP
  rw [← h_loc_16574] at h_loc_24222 h_loc_8926
  obtain ⟨analytic_derivative_condition_6, h_le_5717⟩ : ∃ B, B = valuation_parameter_space - P := ⟨_, rfl⟩
  obtain ⟨h_loc_16592, h_loc_22689⟩ : ∃ B, B = valuation_extension_condition_22 - Q := ⟨_, rfl⟩
  rw [← h_le_5717] at h_le_4639 htP
  rw [← h_loc_22689] at h_loc_24222 h_loc_8926
  obtain ⟨eval_annihilator_eq_zero_iff, h_arg_3119⟩ : ∃ t, t = X * derivative analytic_derivative_condition_6 - C (k : PadicAlgCl p) * analytic_derivative_condition_6 := ⟨_, rfl⟩
  obtain ⟨etale_solution_of_mem_span_pow_mul, h_arg_5640⟩ : ∃ t, t = X * derivative h_loc_16592 - C (k' : PadicAlgCl p) * h_loc_16592 := ⟨_, rfl⟩
  rw [← h_arg_3119] at htP
  rw [← h_arg_5640] at h_loc_8926
  obtain ⟨GP, h_loc_7162⟩ : ∃ G, G = ∑ i ∈ Finset.range M, analytic_derivative_condition_6 ^ i * valuation_parameter_space ^ (M - 1 - i) := ⟨_, rfl⟩
  obtain ⟨rational_transform_condition_1, h_loc_5163⟩ : ∃ G, G = ∑ i ∈ Finset.range M, h_loc_16592 ^ i * valuation_extension_condition_22 ^ (M - 1 - i) := ⟨_, rfl⟩
  have ultrafilter_prime_weight : X * derivative valuation_parameter_space - C (k : PadicAlgCl p) * valuation_parameter_space = 0 := by
    have h := euler_monomial_pow_sub_eq_zero (P.coeff k) k 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [h_loc_19178]
    exact h
  have h_le_6249 : X * derivative valuation_extension_condition_22 - C (k' : PadicAlgCl p) * valuation_extension_condition_22 = 0 := by
    have h := euler_monomial_pow_sub_eq_zero (Q.coeff k') k' 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [h_loc_16574]
    exact h
  have h_loc_20902 := euler_derivative_geometric_product P valuation_parameter_space analytic_derivative_condition_6 eval_annihilator_eq_zero_iff GP (k : PadicAlgCl p) M ultrafilter_prime_weight h_le_5717 h_arg_3119 h_loc_7162
  have h_loc_8615 := euler_derivative_geometric_product Q valuation_extension_condition_22 h_loc_16592 etale_solution_of_mem_span_pow_mul rational_transform_condition_1 (k' : PadicAlgCl p) M h_le_6249 h_loc_22689 h_arg_5640 h_loc_5163
  have h_loc_14977 : (-eval_annihilator_eq_zero_iff * GP).coeff (k * M) = 0 :=
    coeff_neg_mul_geometric analytic_derivative_condition_6 eval_annihilator_eq_zero_iff GP (P.coeff k) k M h_arg_3119 (by rw [h_loc_7162, h_loc_19178])
  have h_loc_3141 : (-etale_solution_of_mem_span_pow_mul * rational_transform_condition_1).coeff (k' * M) = 0 :=
    coeff_neg_mul_geometric h_loc_16592 etale_solution_of_mem_span_pow_mul rational_transform_condition_1 (Q.coeff k') k' M h_arg_5640 (by rw [h_loc_5163, h_loc_16574])
  obtain ⟨Z, int_109⟩ : ∃ Z, Z = (-eval_annihilator_eq_zero_iff * GP) * valuation_extension_condition_22 ^ M - (-etale_solution_of_mem_span_pow_mul * rational_transform_condition_1) * valuation_parameter_space ^ M +
      C σ * (valuation_parameter_space ^ M * valuation_extension_condition_22 ^ M) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = -(Q * valuation_extension_condition_22 ^ M * (eval_annihilator_eq_zero_iff * analytic_derivative_condition_6 ^ M)) + P * valuation_parameter_space ^ M * (etale_solution_of_mem_span_pow_mul * h_loc_16592 ^ M) :=
    ⟨_, rfl⟩
  have hN : (X * derivative P * Q - X * derivative Q * P - C τ * P * Q) * (valuation_parameter_space ^ M * valuation_extension_condition_22 ^ M) =
      P * (Q * Z) + E := by
    have h_loc_25095 : C τ = C (k : PadicAlgCl p) - C (k' : PadicAlgCl p) - C σ := by
      rw [hσ, C_sub, C_sub]
      ring
    rw [int_109, hE, h_loc_25095]
    linear_combination (Q * valuation_extension_condition_22 ^ M) * h_loc_20902 - (P * valuation_parameter_space ^ M) * h_loc_8615
  have h_loc_22827 : valuation_parameter_space ^ M = C (P.coeff k ^ M) * X ^ (k * M) := by
    rw [h_loc_19178, monomial_pow_1]
  have h_loc_18773 : valuation_extension_condition_22 ^ M = C (Q.coeff k' ^ M) * X ^ (k' * M) := by
    rw [h_loc_16574, monomial_pow_1]
  have h_le_7113 : Z.coeff (k * M + k' * M) = σ * (P.coeff k ^ M * Q.coeff k' ^ M) := by
    have spe_100 : C σ * (valuation_parameter_space ^ M * valuation_extension_condition_22 ^ M) =
        C (σ * (P.coeff k ^ M * Q.coeff k' ^ M)) * X ^ (k * M + k' * M) := by
      rw [h_loc_22827, h_loc_18773, pow_add, C_mul, C_mul]
      ring
    rw [int_109, coeff_add, coeff_sub, spe_100, coeff_C_mul_X_pow, if_pos rfl, h_loc_18773,
      coeff_mul_monomial_add, h_loc_14977, zero_mul, h_loc_22827, add_comm (k * M) (k' * M),
      coeff_mul_monomial_add, h_loc_3141, zero_mul, sub_zero, zero_add]
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := exists_gauss_norm_maximizer Z r hr
  have hμ : ‖σ‖ * (h_mem_628 ^ M * πQ ^ M) ≤ ‖Z.coeff eventually_eq_of_equal_invariants‖ * r ^ eventually_eq_of_equal_invariants := by
    refine le_trans (le_of_eq ?_) (hj0 (k * M + k' * M))
    rw [h_le_7113, h_arg_1551, h_arg_7100, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
    ring
  have h_lt_1269 : 0 < h_mem_628 ^ M * πQ ^ M := mul_pos (pow_pos h_loc_16092 M) (pow_pos h_mem_2293 M)
  have h_lt_965 : 0 < ‖Z.coeff eventually_eq_of_equal_invariants‖ * r ^ eventually_eq_of_equal_invariants := lt_of_lt_of_le (mul_pos h_lt_439 h_lt_1269) hμ
  have h_loc_17510 := dominant_coeff_mul Q Z r hr k' eventually_eq_of_equal_invariants hQ hj0
  have h_loc_1394 := dominant_coeff_mul P (Q * Z) r hr k (k' + eventually_eq_of_equal_invariants) hP h_loc_17510.1
  have h_loc_15676 : ‖(P * (Q * Z)).coeff (k + (k' + eventually_eq_of_equal_invariants))‖ * r ^ (k + (k' + eventually_eq_of_equal_invariants)) =
      h_mem_628 * (πQ * (‖Z.coeff eventually_eq_of_equal_invariants‖ * r ^ eventually_eq_of_equal_invariants)) := by
    rw [h_loc_1394.2, h_loc_17510.2, h_arg_1551, h_arg_7100]
  have h_le_6797 : ∀ n, ‖(valuation_parameter_space ^ M).coeff n‖ * r ^ n ≤ h_mem_628 ^ M :=
    weighted_coeff_pow_le valuation_parameter_space r hr _ h_loc_16092.le (by rw [h_loc_19178, h_arg_1551]; exact weighted_monomial_coeff_le _ _ r hr) M
  have h_le_5918 : ∀ n, ‖(valuation_extension_condition_22 ^ M).coeff n‖ * r ^ n ≤ πQ ^ M :=
    weighted_coeff_pow_le valuation_extension_condition_22 r hr _ h_mem_2293.le (by rw [h_loc_16574, h_arg_7100]; exact weighted_monomial_coeff_le _ _ r hr) M
  have hsP : 0 ≤ δ * h_mem_628 := mul_nonneg prime_bound_le h_loc_16092.le
  have h_le_313 : 0 ≤ δ * πQ := mul_nonneg prime_bound_le h_mem_2293.le
  have h_loc_24069 := weighted_coeff_pow_le analytic_derivative_condition_6 r hr _ hsP h_le_4639 M
  have h_loc_1764 := weighted_coeff_pow_le h_loc_16592 r hr _ h_le_313 h_loc_24222 M
  have h1 := weighted_coeff_mul_le _ _ r hr _ _ (mul_nonneg h_mem_2293.le (pow_nonneg h_mem_2293.le M))
    (mul_nonneg hsP (pow_nonneg hsP M))
    (weighted_coeff_mul_le Q (valuation_extension_condition_22 ^ M) r hr _ _ h_mem_2293.le (pow_nonneg h_mem_2293.le M) h_le_8025 h_le_5918)
    (weighted_coeff_mul_le eval_annihilator_eq_zero_iff (analytic_derivative_condition_6 ^ M) r hr _ _ hsP (pow_nonneg hsP M) htP h_loc_24069)
  have h2 := weighted_coeff_mul_le _ _ r hr _ _ (mul_nonneg h_loc_16092.le (pow_nonneg h_loc_16092.le M))
    (mul_nonneg h_le_313 (pow_nonneg h_le_313 M))
    (weighted_coeff_mul_le P (valuation_parameter_space ^ M) r hr _ _ h_loc_16092.le (pow_nonneg h_loc_16092.le M) h_loc_18368 h_le_6797)
    (weighted_coeff_mul_le etale_solution_of_mem_span_pow_mul (h_loc_16592 ^ M) r hr _ _ h_le_313 (pow_nonneg h_le_313 M) h_loc_8926 h_loc_1764)
  have h_loc_3752 : ∀ n, ‖E.coeff n‖ * r ^ n ≤ δ ^ (M + 1) * (h_mem_628 * πQ) ^ (M + 1) := by
    intro n
    have e1 : πQ * πQ ^ M * (δ * h_mem_628 * (δ * h_mem_628) ^ M) = δ ^ (M + 1) * (h_mem_628 * πQ) ^ (M + 1) := by
      ring
    have e2 : h_mem_628 * h_mem_628 ^ M * (δ * πQ * (δ * πQ) ^ M) = δ ^ (M + 1) * (h_mem_628 * πQ) ^ (M + 1) := by
      ring
    have hr' := pow_pos hr n
    rw [hE, coeff_add, coeff_neg, ← le_div_iff₀ hr']
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_neg, le_div_iff₀ hr', ← e1]
      exact h1 n
    · rw [le_div_iff₀ hr', ← e2]
      exact h2 n
  have hpq : 0 < h_mem_628 * πQ := mul_pos h_loc_16092 h_mem_2293
  have hgt : ‖E.coeff (k + (k' + eventually_eq_of_equal_invariants))‖ * r ^ (k + (k' + eventually_eq_of_equal_invariants)) <
      ‖(P * (Q * Z)).coeff (k + (k' + eventually_eq_of_equal_invariants))‖ * r ^ (k + (k' + eventually_eq_of_equal_invariants)) := by
    rw [h_loc_15676]
    calc ‖E.coeff (k + (k' + eventually_eq_of_equal_invariants))‖ * r ^ (k + (k' + eventually_eq_of_equal_invariants))
        ≤ δ ^ (M + 1) * (h_mem_628 * πQ) ^ (M + 1) := h_loc_3752 _
      _ ≤ δ ^ M * (h_mem_628 * πQ) ^ (M + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one prime_bound_le h_lt_1210.le (Nat.le_succ M))
            (pow_pos hpq _).le
      _ < ‖σ‖ * (h_mem_628 * πQ) ^ (M + 1) := mul_lt_mul_of_pos_right hM (pow_pos hpq _)
      _ = h_mem_628 * (πQ * (‖σ‖ * (h_mem_628 ^ M * πQ ^ M))) := by ring
      _ ≤ h_mem_628 * (πQ * (‖Z.coeff eventually_eq_of_equal_invariants‖ * r ^ eventually_eq_of_equal_invariants)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ h_mem_2293.le) h_loc_16092.le
  have hlt : ‖E.coeff (k + (k' + eventually_eq_of_equal_invariants))‖ < ‖(P * (Q * Z)).coeff (k + (k' + eventually_eq_of_equal_invariants))‖ :=
    lt_of_mul_lt_mul_right hgt (pow_pos hr _).le
  have h_loc_22916 : ‖((X * derivative P * Q - X * derivative Q * P - C τ * P * Q) *
      (valuation_parameter_space ^ M * valuation_extension_condition_22 ^ M)).coeff (k + (k' + eventually_eq_of_equal_invariants))‖ = ‖(P * (Q * Z)).coeff (k + (k' + eventually_eq_of_equal_invariants))‖ := by
    rw [hN, coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
      max_eq_left hlt.le]
  have h_loc_1639 : valuation_parameter_space ^ M * valuation_extension_condition_22 ^ M =
      C (P.coeff k ^ M * Q.coeff k' ^ M) * X ^ (k * M + k' * M) := by
    rw [h_loc_22827, h_loc_18773, pow_add, C_mul]
    ring
  rw [h_loc_1639, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C] at h_loc_22916
  split_ifs at h_loc_22916 with hle
  · refine ⟨k + (k' + eventually_eq_of_equal_invariants) - (k * M + k' * M), ?_⟩
    have ha : ‖P.coeff k ^ M * Q.coeff k' ^ M‖ * r ^ (k * M + k' * M) = h_mem_628 ^ M * πQ ^ M := by
      rw [h_arg_1551, h_arg_7100, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
      ring
    have hsplit : r ^ (k + (k' + eventually_eq_of_equal_invariants)) =
        r ^ (k + (k' + eventually_eq_of_equal_invariants) - (k * M + k' * M)) * r ^ (k * M + k' * M) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    refine le_of_mul_le_mul_right ?_ h_lt_1269
    calc ‖σ‖ * h_mem_628 * πQ * (h_mem_628 ^ M * πQ ^ M) = h_mem_628 * (πQ * (‖σ‖ * (h_mem_628 ^ M * πQ ^ M))) := by ring
      _ ≤ h_mem_628 * (πQ * (‖Z.coeff eventually_eq_of_equal_invariants‖ * r ^ eventually_eq_of_equal_invariants)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ h_mem_2293.le) h_loc_16092.le
      _ = ‖(P * (Q * Z)).coeff (k + (k' + eventually_eq_of_equal_invariants))‖ * r ^ (k + (k' + eventually_eq_of_equal_invariants)) := h_loc_15676.symm
      _ = _ := by
          rw [← h_loc_22916, norm_mul, hsplit, ← ha]
          ring
  · exfalso
    rw [norm_zero] at h_loc_22916
    have hpos : 0 < ‖(P * (Q * Z)).coeff (k + (k' + eventually_eq_of_equal_invariants))‖ * r ^ (k + (k' + eventually_eq_of_equal_invariants)) := by
      rw [h_loc_15676]
      exact mul_pos h_loc_16092 (mul_pos h_mem_2293 h_lt_965)
    rw [← h_loc_22916, zero_mul] at hpos
    exact lt_irrefl _ hpos

theorem eventually_strict_dominance_left {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : padic_polynomial_real_index_condition P r k) : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      padic_root_condition P r' k := by
  obtain ⟨hk, hmax, hei_109⟩ := hP
  have h_lt_380 : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hk
  have h_le_8729 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' ∧ r' < r :=
    h_le_8729.and self_mem_nhdsWithin
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      ∀ n ∈ Finset.range k, ‖P.coeff n‖ * r' ^ n < ‖P.coeff k‖ * r' ^ k := by
    rw [Filter.eventually_all_finset]
    intro n hn
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      (hei_109 n (Finset.mem_range.1 hn))
  filter_upwards [h1, h2] with r' h1 h2 n hn
  obtain ⟨h0, hlt⟩ := h1
  rcases lt_trichotomy n k with h | h | h
  · exact h2 n (Finset.mem_range.2 h)
  · exact absurd h hn
  · have tan_101 : 0 < r' / r := div_pos h0 hr
    have tangent_size_one_of_height_axioms : r' / r < 1 := (div_lt_one hr).2 hlt
    have e : ∀ m : ℕ, r' ^ m = r ^ m * (r' / r) ^ m := fun m => by
      rw [← mul_pow]
      congr 1
      field_simp
    have hlo_172 : (r' / r) ^ n < (r' / r) ^ k := pow_lt_pow_right_of_lt_one₀ tan_101 tangent_size_one_of_height_axioms h
    rw [e n, e k, ← mul_assoc, ← mul_assoc]
    calc ‖P.coeff n‖ * r ^ n * (r' / r) ^ n ≤ ‖P.coeff k‖ * r ^ k * (r' / r) ^ n :=
          mul_le_mul_of_nonneg_right (hmax n) (by positivity)
      _ < ‖P.coeff k‖ * r ^ k * (r' / r) ^ k := mul_lt_mul_of_pos_left hlo_172 (by positivity)

theorem exists_gauss_derivative_coeff_bound {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : padic_polynomial_real_index_condition P r k) (hQ : padic_polynomial_real_index_condition Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  generalize hN : X * derivative P * Q - X * derivative Q * P - C τ * P * Q = N at hcon
  have ultrafilter_prime_weight : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hP.1
  have h_le_6249 : 0 < ‖Q.coeff k'‖ := norm_pos_iff.2 hQ.1
  have hpos := lt_of_le_of_lt (by positivity) (hcon 0)
  have hc : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ := by
    rcases (norm_nonneg ((k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos
      simp at hpos
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), ∀ n ∈ Finset.range (N.natDegree + 1),
      ‖N.coeff n‖ * r' ^ n < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by
    rw [Filter.eventually_all_finset]
    intro n _
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (hcon n)
  obtain ⟨r', h0, h2, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ :=
    (h1.and (h2.and ((eventually_strict_dominance_left P r hr k hP).and
      (eventually_strict_dominance_left Q r hr k' hQ)))).exists
  obtain ⟨n, hn⟩ := exists_weighted_derivative_coeff_bound P Q r' h0 k k' exists_normalized_moment_derivative has_deriv_at_linear_mul_difference τ
  rw [hN] at hn
  by_cases hnd : n ≤ N.natDegree
  · exact absurd hn (not_le.2 (h2 n (Finset.mem_range.2 (by omega))))
  · rw [coeff_eq_zero_of_natDegree_lt (p := N) (by omega), norm_zero, zero_mul] at hn
    have : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by positivity
    linarith

theorem exists_dominant_index {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0)
    {r : ℝ} (hr : 0 < r) : ∃ k, padic_polynomial_real_index_condition P r k := by
  obtain ⟨n0, form_nonneg_of_mem, hmax⟩ := P.support.exists_max_image (fun n => ‖P.coeff n‖ * r ^ n)
    (Polynomial.nonempty_support_iff.2 hP)
  have hpos : 0 < ‖P.coeff n0‖ * r ^ n0 :=
    mul_pos (norm_pos_iff.2 (Polynomial.mem_support_iff.1 form_nonneg_of_mem)) (pow_pos hr _)
  have szp_100 : ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n0‖ * r ^ n0 := by
    intro m
    by_cases hm : P.coeff m = 0
    · rw [hm, norm_zero, zero_mul]
      exact hpos.le
    · exact hmax m (Polynomial.mem_support_iff.2 hm)
  have hex : ∃ n, ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n‖ * r ^ n := ⟨n0, szp_100⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun n hn => ?_⟩
  · intro h0
    have h1 := Nat.find_spec hex n0
    rw [h0, norm_zero, zero_mul] at h1
    exact absurd h1 (not_le.2 hpos)
  · by_contra hlt
    push_neg at hlt
    exact absurd (Nat.find_min' hex fun m => (Nat.find_spec hex m).trans hlt) (not_le.2 hn)

theorem dominant_index_unique {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} {a b : ℕ}
    (ha : padic_polynomial_real_index_condition P r a) (hb : padic_polynomial_real_index_condition P r b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hb.2.2 a h) (not_lt.2 (ha.2.1 b))
  · exact h
  · exact absurd (ha.2.2 b h) (not_lt.2 (hb.2.1 a))

theorem dominant_of_strictly_dominant {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {k : ℕ} (h : padic_root_condition P r k) : padic_polynomial_real_index_condition P r k := by
  have hpos : 0 < ‖P.coeff k‖ * r ^ k :=
    lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) (h (k + 1) (by omega))
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => h n (by omega)⟩
  · rw [h0, norm_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · rcases eq_or_ne n k with rfl | hn
    · exact le_rfl
    · exact (h n hn).le

theorem norm_sum_mul_lt {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (h : ∀ x ∈ s, ‖f x‖ * t < c) :
    ‖∑ x ∈ s, f x‖ * t < c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem padic_norm_sum_mul_le {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (h : ∀ x ∈ s, ‖f x‖ * t ≤ c) :
    ‖∑ x ∈ s, f x‖ * t ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact le_trans (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem weighted_antidiagonal_mul {p : ℕ} [Fact p.Prime] (A B : (PadicAlgCl p)[X]) (r : ℝ) (n : ℕ)
    (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) :
    ‖A.coeff x.1 * B.coeff x.2‖ * r ^ n =
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, norm_mul, pow_add]
  ring

theorem gauss_weight_mul {p : ℕ} [Fact p.Prime] {A B : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {a b : ℕ} (hA : padic_polynomial_real_index_condition A r a) (hB : padic_polynomial_real_index_condition B r b) :
    padic_polynomial_real_index_condition (A * B) r (a + b) ∧
      ‖(A * B).coeff (a + b)‖ * r ^ (a + b) = (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
  classical
  have h_mem_252 : 0 < ‖A.coeff a‖ * r ^ a := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have adm_100 : 0 < ‖B.coeff b‖ * r ^ b := mul_pos (norm_pos_iff.2 hB.1) (pow_pos hr _)
  have hnA : ∀ i, 0 ≤ ‖A.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hnB : ∀ i, 0 ≤ ‖B.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hlt : ∀ x : ℕ × ℕ, (x.1 < a ∨ x.2 < b) →
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) <
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    rintro x (h | h)
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff b‖ * r ^ b) :=
            mul_le_mul_of_nonneg_left (hB.2.1 _) (hnA _)
        _ < _ := mul_lt_mul_of_pos_right (hA.2.2 _ h) adm_100
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff a‖ * r ^ a) * (‖B.coeff x.2‖ * r ^ x.2) :=
            mul_le_mul_of_nonneg_right (hA.2.1 _) (hnB _)
        _ < _ := mul_lt_mul_of_pos_left (hB.2.2 _ h) h_mem_252
  have htop : ‖(A * B).coeff (a + b)‖ * r ^ (a + b) =
      (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    have hmem : ((a, b) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have h_mem_588 : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
        A.coeff x.1 * B.coeff x.2‖ *
        r ^ (a + b) < (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
      refine norm_sum_mul_lt _ _ (pow_nonneg hr.le _) (mul_pos h_mem_252 adm_100) fun x hx => ?_
      obtain ⟨eva_108, hx⟩ := Finset.mem_erase.1 hx
      rw [weighted_antidiagonal_mul A B r _ x hx]
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      refine hlt x ?_
      by_contra hc
      push_neg at hc
      exact eva_108 (Prod.ext (by omega) (by omega))
    have h_loc_3471 : ‖A.coeff a * B.coeff b‖ * r ^ (a + b) =
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := weighted_antidiagonal_mul A B r _ (a, b) hmem
    have ten_101 : 0 < r ^ (a + b) := pow_pos hr _
    have eva_108 : ‖A.coeff a * B.coeff b‖ ≠
        ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
          A.coeff x.1 * B.coeff x.2‖ := by
      intro he
      rw [he] at h_loc_3471
      rw [h_loc_3471] at h_mem_588
      exact lt_irrefl _ h_mem_588
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm eva_108, max_eq_left]
    · exact h_loc_3471
    · rw [← h_loc_3471] at h_mem_588
      exact (lt_of_mul_lt_mul_right h_mem_588 ten_101.le).le
  refine ⟨⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩, htop⟩
  · rw [h0, norm_zero, zero_mul] at htop
    exact absurd htop (ne_of_lt (mul_pos h_mem_252 adm_100))
  · rw [htop, Polynomial.coeff_mul]
    refine padic_norm_sum_mul_le _ _ (pow_nonneg hr.le _) (mul_pos h_mem_252 adm_100).le fun x hx => ?_
    rw [weighted_antidiagonal_mul A B r _ x hx]
    exact mul_le_mul (hA.2.1 _) (hB.2.1 _) (hnB _) h_mem_252.le
  · rw [htop, Polynomial.coeff_mul]
    refine norm_sum_mul_lt _ _ (pow_nonneg hr.le _) (mul_pos h_mem_252 adm_100) fun x hx => ?_
    rw [weighted_antidiagonal_mul A B r _ x hx]
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    refine hlt x ?_
    by_contra hc
    push_neg at hc
    omega

theorem dominant_index_add_small {p : ℕ} [Fact p.Prime] {A E : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hA : padic_polynomial_real_index_condition A r m) (hE : ∀ n, ‖E.coeff n‖ * r ^ n < ‖A.coeff m‖ * r ^ m) :
    padic_polynomial_real_index_condition (A + E) r m := by
  have ten_101 : ∀ n, 0 ≤ r ^ n := fun n => pow_nonneg hr.le n
  have hM : 0 < ‖A.coeff m‖ * r ^ m := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have hbound : ∀ n, ‖(A + E).coeff n‖ * r ^ n ≤
      max (‖A.coeff n‖ * r ^ n) (‖E.coeff n‖ * r ^ n) := by
    intro n
    rw [Polynomial.coeff_add, ← max_mul_of_nonneg _ _ (ten_101 n)]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (ten_101 n)
  have h_loc_3361 : ‖E.coeff m‖ < ‖A.coeff m‖ := lt_of_mul_lt_mul_right (hE m) (ten_101 m)
  have htop : ‖(A + E).coeff m‖ = ‖A.coeff m‖ := by
    rw [Polynomial.coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h_loc_3361),
      max_eq_left h_loc_3361.le]
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩
  · rw [h0, norm_zero] at htop
    exact hA.1 (norm_eq_zero.1 htop.symm)
  · rw [htop]
    exact (hbound n).trans (max_le (hA.2.1 n) (hE n).le)
  · rw [htop]
    exact (hbound n).trans_lt (max_lt (hA.2.2 n hn) (hE n))

theorem dominant_index_cross_product_estimate {p : ℕ} [Fact p.Prime] (P0 entry_condition P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (com_109 h_loc_20332 : ℕ) (hP0 : padic_root_condition P0 r com_109) (h_ne_zero_368 : padic_root_condition entry_condition r h_loc_20332)
    (h_loc_8553 : ∃ j, ∀ n, ‖(P * entry_condition - P0 * Q).coeff n‖ * r ^ n < ‖(P0 * Q).coeff j‖ * r ^ j) :
    ∃ k k', padic_polynomial_real_index_condition P r k ∧ padic_polynomial_real_index_condition Q r k' ∧ (k : ℤ) - k' = (com_109 : ℤ) - h_loc_20332 := by
  obtain ⟨j, hj⟩ := h_loc_8553
  have hQ : Q ≠ 0 := by
    rintro rfl
    have h0 := hj 0
    rw [mul_zero, Polynomial.coeff_zero, norm_zero, zero_mul] at h0
    exact absurd h0 (not_lt.2 (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)))
  have h_ne_107 : P ≠ 0 := by
    rintro rfl
    have h0 := hj j
    rw [zero_mul, zero_sub, Polynomial.coeff_neg, norm_neg] at h0
    exact lt_irrefl _ h0
  obtain ⟨k', hk'⟩ := exists_dominant_index Q hQ hr
  obtain ⟨k, hk⟩ := exists_dominant_index P h_ne_107 hr
  have h1 := (gauss_weight_mul hr (dominant_of_strictly_dominant hr hP0) hk').1
  have h2 := dominant_index_add_small hr h1 fun n => (hj n).trans_le (h1.2.1 j)
  rw [show P0 * Q + (P * entry_condition - P0 * Q) = P * entry_condition by ring] at h2
  have h3 := (gauss_weight_mul hr hk (dominant_of_strictly_dominant hr h_ne_zero_368)).1
  have he := dominant_index_unique h2 h3
  exact ⟨k, k', hk, hk', by omega⟩

theorem local_polynomial_estimate_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
    (ρ : PadicAlgCl p) (hρ : SmallRangeSequence c 0 ρ) (P : (PadicAlgCl p)[X]) :
    (∀ n, H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≤ H.v 0 ρ (aeval z P)) ∧
      ∃ n, H.v 0 ρ (aeval z P) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) := by
  have h_lt_505 : ρ ≠ 0 := hρ.2.1
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]; exact h_lt_505
  have h_loc_16179 : ∀ n, (P.comp (C ρ * X)).coeff n = P.coeff n * ρ ^ n := fun n =>
    comp_C_mul_X_coeff
  have heval : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]
    congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have hg := H.pow_dvd_of_mem_sup_span 0 ρ hρ (P.comp (C ρ * X))
  rw [heval] at hg
  refine ⟨fun n => ?_, ?_⟩
  · rw [hg, ← h_loc_16179 n]
    by_cases hn : n ∈ (P.comp (C ρ * X)).support
    · exact Finset.le_sup (f := fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n))) hn
    · rw [notMem_support_iff.mp hn]
      simp
  · rcases (P.comp (C ρ * X)).support.eq_empty_or_nonempty with he | eva_108
    · refine ⟨0, ?_⟩
      have h0 : P.comp (C ρ * X) = 0 := support_eq_empty.mp he
      rw [hg, he, Finset.sup_empty, ← h_loc_16179 0, h0]
      simp
    · obtain ⟨n, -, he⟩ := Finset.exists_mem_eq_sup _ eva_108 (fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n)))
      exact ⟨n, by rw [hg, he, h_loc_16179]⟩

theorem scalar_valuation_comparison {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
    (ρ s t : PadicAlgCl p) :
    H.v 0 ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ↔
      ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := by simpa using hs
  have ht' : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using ht
  rw [primary_value_le_of_le ((Valuation.ne_zero_iff _).2 hs') ((Valuation.ne_zero_iff _).2 ht')
    (H.real _ _ _) (H.real _ _ _), H.norm, H.norm]
  exact Real.log_le_log_iff (norm_pos_iff.2 hs) (norm_pos_iff.2 ht)

theorem section_rational_approximation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
    (ρ : PadicAlgCl p) (hρ : SmallRangeSequence c 0 ρ) (P0 entry_condition P Q : (PadicAlgCl p)[X]) (k k' : ℕ)
    (hP0 : padic_root_condition P0 ‖ρ‖ k) (h_ne_zero_368 : padic_root_condition entry_condition ‖ρ‖ k') (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0)
    (h_loc_8553 : H.v 0 ρ (aeval z P * aeval z entry_condition / (aeval z Q * aeval z P0) - 1) < 1)
    (τ : PadicAlgCl p) (hτ : (((k : ℤ) - k' : ℤ) : PadicAlgCl p) ≠ τ) :
    aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
        algebraMap (PadicAlgCl p) F τ ≠ 0 ∧
      Real.log ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ‖ ≤
        eta_100 (H.v 0 ρ (aeval z (X * derivative P * Q - X * derivative Q * P) /
          (aeval z P * aeval z Q) - algebraMap (PadicAlgCl p) F τ)) := by
  have hr : 0 < ‖ρ‖ := norm_pos_iff.2 hρ.2.1
  have h_ne_zero_168 : aeval z entry_condition ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at h_loc_8553
    exact lt_irrefl _ h_loc_8553
  have h_ne_zero_768 : aeval z P0 ≠ 0 := by
    intro h
    rw [h, mul_zero, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at h_loc_8553
    exact lt_irrefl _ h_loc_8553
  have hlt : H.v 0 ρ (aeval z (P * entry_condition - P0 * Q)) < H.v 0 ρ (aeval z (P0 * Q)) := by
    have e : aeval z P * aeval z entry_condition / (aeval z Q * aeval z P0) - 1 =
        aeval z (P * entry_condition - P0 * Q) / aeval z (P0 * Q) := by
      simp only [map_sub, map_mul]
      field_simp
    rw [e, Valuation.map_div] at h_loc_8553
    have hpos : 0 < H.v 0 ρ (aeval z (P0 * Q)) := by
      rw [Valuation.pos_iff, map_mul]
      exact mul_ne_zero h_ne_zero_768 hQ
    exact (div_lt_one₀ hpos).1 h_loc_8553
  have h_loc_12429 : ∃ j, ∀ n, ‖(P * entry_condition - P0 * Q).coeff n‖ * ‖ρ‖ ^ n <
      ‖(P0 * Q).coeff j‖ * ‖ρ‖ ^ j := by
    obtain ⟨j, hj⟩ := (local_polynomial_estimate_1 H ρ hρ (P0 * Q)).2
    refine ⟨j, fun n => ?_⟩
    have h2 := lt_of_le_of_lt ((local_polynomial_estimate_1 H ρ hρ (P * entry_condition - P0 * Q)).1 n) (hj ▸ hlt)
    have h3 := not_le.2 h2
    rw [scalar_valuation_comparison] at h3
    have h4 := not_le.1 h3
    simpa only [norm_mul, norm_pow] using h4
  obtain ⟨kl, h_loc_21312, hLP, h_loc_21774, h_le_515⟩ := dominant_index_cross_product_estimate P0 entry_condition P Q ‖ρ‖ hr k k' hP0 h_ne_zero_368 h_loc_12429
  obtain ⟨n, hn⟩ := exists_gauss_derivative_coeff_bound P Q ‖ρ‖ hr kl h_loc_21312 hLP h_loc_21774 τ
  have exists_spanning_coordinates : (kl : PadicAlgCl p) - (h_loc_21312 : PadicAlgCl p) - τ =
      (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := by
    rw [← h_le_515]
    push_cast
    ring
  rw [exists_spanning_coordinates] at hn
  obtain ⟨t, ht⟩ : ∃ t, t = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := ⟨_, rfl⟩
  rw [← ht] at hn ⊢
  have exc_101 : t ≠ 0 := by rw [ht]; exact sub_ne_zero.2 hτ
  obtain ⟨N, hN⟩ : ∃ N : (PadicAlgCl p)[X],
      N = X * derivative P * Q - X * derivative Q * P - C τ * P * Q := ⟨_, rfl⟩
  rw [← hN] at hn
  have hE : aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
      algebraMap (PadicAlgCl p) F τ = aeval z N / (aeval z P * aeval z Q) := by
    rw [hN]
    simp only [map_sub, map_mul, aeval_C]
    field_simp
  rw [hE]
  have coordinate_pair_polynomial_1 : H.v 0 ρ (aeval z P) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) := by
    obtain ⟨m, hm⟩ := (local_polynomial_estimate_1 H ρ hρ P).2
    rw [hm, scalar_valuation_comparison, norm_mul, norm_mul, norm_pow, norm_pow]
    exact hLP.2.1 m
  have h_loc_18550 : H.v 0 ρ (aeval z Q) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff h_loc_21312 * ρ ^ h_loc_21312)) := by
    obtain ⟨m, hm⟩ := (local_polynomial_estimate_1 H ρ hρ Q).2
    rw [hm, scalar_valuation_comparison, norm_mul, norm_mul, norm_pow, norm_pow]
    exact h_loc_21774.2.1 m
  have h_le_8635 : H.v 0 ρ (algebraMap (PadicAlgCl p) F
      (t * (P.coeff kl * ρ ^ kl) * (Q.coeff h_loc_21312 * ρ ^ h_loc_21312))) ≤ H.v 0 ρ (aeval z N) := by
    refine le_trans ?_ ((local_polynomial_estimate_1 H ρ hρ N).1 n)
    rw [scalar_valuation_comparison]
    simp only [norm_mul, norm_pow]
    exact hn
  have hpq : 0 < H.v 0 ρ (aeval z P * aeval z Q) := (Valuation.pos_iff _).2 (mul_ne_zero hP hQ)
  have hle : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤
      H.v 0 ρ (aeval z N / (aeval z P * aeval z Q)) := by
    rw [Valuation.map_div, le_div_iff₀ hpq]
    calc H.v 0 ρ (algebraMap (PadicAlgCl p) F t) * H.v 0 ρ (aeval z P * aeval z Q)
        = H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (aeval z P) * H.v 0 ρ (aeval z Q)) := by rw [Valuation.map_mul]
      _ ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) *
            H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff h_loc_21312 * ρ ^ h_loc_21312))) :=
        mul_le_mul' le_rfl (mul_le_mul' coordinate_pair_polynomial_1 h_loc_18550)
      _ = H.v 0 ρ (algebraMap (PadicAlgCl p) F
          (t * (P.coeff kl * ρ ^ kl) * (Q.coeff h_loc_21312 * ρ ^ h_loc_21312))) := by
        rw [map_mul (algebraMap (PadicAlgCl p) F) (t * _), map_mul (algebraMap (PadicAlgCl p) F) t,
          Valuation.map_mul, Valuation.map_mul, mul_assoc]
      _ ≤ H.v 0 ρ (aeval z N) := h_le_8635
  have eva_108 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (by simpa using exc_101)
  have h_ne_zero_894 : aeval z N / (aeval z P * aeval z Q) ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hle
    exact eva_108 (le_antisymm hle zero_le)
  refine ⟨h_ne_zero_894, ?_⟩
  rw [← H.norm 0 ρ t]
  exact (primary_value_le_of_le eva_108 ((Valuation.ne_zero_iff _).2 h_ne_zero_894) (H.real _ _ _)
    (H.real _ _ _)).1 hle

theorem section_valuation_mono_of_norm_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ ≤ ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact zero_le'
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.mp h)
  rw [primary_value_le_of_le ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ht)) (H.real _ _ _) (H.real _ _ _),
    H.norm, H.norm]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem valuation_constant_lt_of_norm_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  have hvt := (Valuation.ne_zero_iff (H.v a ρ)).2 ((_root_.map_ne_zero (algebraMap _ F)).2 ht)
  refine lt_of_not_ge fun h' => ?_
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero] at h'
    exact hvt (le_antisymm h' zero_le')
  rw [primary_value_le_of_le hvt ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs)) (H.real _ _ _)
    (H.real _ _ _), H.norm, H.norm] at h'
  exact absurd ((Real.log_le_log_iff (norm_pos_iff.2 ht) (norm_pos_iff.2 hs)).1 h') (not_le.2 h)


theorem uniform_section_comparison {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
    (h_ne_zero_319 : PadicAlgCl p) (h_loc_8506 : h_ne_zero_319 ≠ 0)
    (hst : ∀ a ρ, SmallRangeSequence c a ρ → H.v a ρ (D z / (algebraMap (PadicAlgCl p) F h_ne_zero_319 * z) - 1) < 1)
    (ρ : PadicAlgCl p) (hρ : SmallRangeSequence c 0 ρ) (g : F) (hg : g ≠ 0) (P0 entry_condition : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z entry_condition / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : padic_root_condition P0 ‖ρ‖ k) (hQ : padic_root_condition entry_condition ‖ρ‖ k') (τ : PadicAlgCl p)
    (hτ : ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖) :
    D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_319 * τ) ≠ 0 ∧
      Real.log (‖h_ne_zero_319‖ * max ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        eta_100 (H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_319 * τ))) := by
  classical
  have hι : ∀ x : PadicAlgCl p, x ≠ 0 → algebraMap (PadicAlgCl p) F x ≠ 0 :=
    fun x hx => (_root_.map_ne_zero _).2 hx
  have height_cons_one_le_sum : ∀ x : F, x ≠ 0 → H.v 0 ρ x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hv1 : ∀ x : F, H.v 0 ρ x < 1 → H.v 0 ρ (1 + x) = 1 := fun x hx => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  obtain ⟨m, hm⟩ : ∃ m : PadicAlgCl p, m = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) := ⟨_, rfl⟩
  rw [← hm] at hτ ⊢
  have hmt : ‖m - τ‖ = max ‖m‖ ‖τ‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]),
      norm_neg]
  have hμ : 0 < ‖m - τ‖ := by
    rw [hmt]
    rcases lt_or_gt_of_ne hτ with h | h
    · exact lt_max_of_lt_right ((norm_nonneg _).trans_lt h)
    · exact lt_max_of_lt_left ((norm_nonneg _).trans_lt h)
  have h_loc_1803 : m - τ ≠ 0 := norm_pos_iff.1 hμ
  have h_lt_505 : ρ ≠ 0 := hρ.2.1
  have hzρ : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.pow_dvd_of_mem_sup_span 0 ρ hρ X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one, map_zero,
      sub_zero, map_div₀, div_eq_one_iff_eq (height_cons_one_le_sum _ (hι _ h_lt_505))] at h1
    exact h1
  have h_loc_8439 : z ≠ 0 := fun h0 =>
    height_cons_one_le_sum _ (hι _ h_lt_505) (hzρ.symm.trans ((congrArg (H.v 0 ρ) h0).trans (map_zero _)))
  have h_le_2181 := hι h_ne_zero_319 h_loc_8506
  obtain ⟨ε, hε⟩ : ∃ ε : F, ε = D z / (algebraMap (PadicAlgCl p) F h_ne_zero_319 * z) - 1 := ⟨_, rfl⟩
  have congruent_one_pow : H.v 0 ρ ε < 1 := hε ▸ hst 0 ρ hρ
  have hDz : D z = algebraMap (PadicAlgCl p) F h_ne_zero_319 * z * (1 + ε) := by
    rw [hε]
    field_simp
    ring
  have h_loc_475 : H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_319) *
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    rw [hDz, map_mul, map_mul, hv1 ε congruent_one_pow, mul_one, hzρ]
  have log_height_linear_family : H.v 0 ρ (g * aeval z entry_condition / aeval z P0) = 1 := by
    have e : g * aeval z entry_condition / aeval z P0 = 1 + (g * aeval z entry_condition / aeval z P0 - 1) := by ring
    rw [e]
    exact hv1 _ hs
  have h_ne_zero_493 : aeval z P0 ≠ 0 := fun h0 => by
    rw [h0, div_zero, map_zero] at log_height_linear_family
    exact zero_ne_one log_height_linear_family
  have h_le_6289 : aeval z entry_condition ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_div, map_zero] at log_height_linear_family
    exact zero_ne_one log_height_linear_family
  obtain ⟨n, hn⟩ := (local_polynomial_estimate_1 H ρ hρ P0).2
  obtain ⟨n', hn'⟩ := (local_polynomial_estimate_1 H ρ hρ entry_condition).2
  obtain ⟨cg, hcg⟩ : ∃ cg : PadicAlgCl p, cg = (P0.coeff n * ρ ^ n) / (entry_condition.coeff n' * ρ ^ n') :=
    ⟨_, rfl⟩
  have mem_bot_of_is_algebraic : H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F cg) := by
    rw [hcg, map_div₀, map_div₀ (H.v 0 ρ), ← hn, ← hn']
    rw [map_div₀, map_mul, div_eq_one_iff_eq (height_cons_one_le_sum _ h_ne_zero_493)] at log_height_linear_family
    rw [eq_div_iff (height_cons_one_le_sum _ h_le_6289), log_height_linear_family]
  have hg0 : H.v 0 ρ g ≠ 0 := height_cons_one_le_sum g hg
  have h_le_2037 : cg ≠ 0 := fun h0 => hg0 (by rw [mem_bot_of_is_algebraic, h0, map_zero, map_zero])
  obtain ⟨t0, h_lt_725, h_arg_3396⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min one_pos hμ)
  have exc_101 : t0 ≠ 0 := norm_pos_iff.1 h_lt_725
  have h_lt_1345 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) < 1 := by
    have := valuation_constant_lt_of_norm_lt H 0 ρ t0 1 (by rw [norm_one]; exact h_arg_3396.trans_le (min_le_left _ _))
    rwa [map_one, map_one] at this
  have h_lt_265 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    valuation_constant_lt_of_norm_lt H 0 ρ _ _ (h_arg_3396.trans_le (min_le_right _ _))
  obtain ⟨P, Q, hPQ⟩ := H.dense 0 ρ hρ g (cg * t0) (mul_ne_zero h_le_2037 exc_101)
  rw [map_mul, map_mul, ← mem_bot_of_is_algebraic] at hPQ
  obtain ⟨r, hr⟩ : ∃ r : F, r = aeval z P / aeval z Q := ⟨_, rfl⟩
  rw [← hr] at hPQ
  have hlt : H.v 0 ρ (g - r) < H.v 0 ρ g :=
    hPQ.trans (by simpa using mul_lt_mul_of_pos_left h_lt_1345 (zero_lt_iff.2 hg0))
  have h_loc_21209 : H.v 0 ρ r = H.v 0 ρ g := by
    have e : r = g - (g - r) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
  have hr0 : r ≠ 0 := fun h0 => hg0 (by rw [← h_loc_21209, h0, map_zero])
  have hPz : aeval z P ≠ 0 := fun h0 => hr0 (by rw [hr, h0, zero_div])
  have hQz : aeval z Q ≠ 0 := fun h0 => hr0 (by rw [hr, h0, div_zero])
  obtain ⟨β, hβ⟩ : ∃ β : F, β = g / r - 1 := ⟨_, rfl⟩
  have h_loc_20098 : β * r = g - r := by
    rw [hβ]
    field_simp
  have h_loc_847 : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) := by
    rw [← h_loc_20098, map_mul, ← h_loc_21209, mul_comm (H.v 0 ρ r)] at hPQ
    exact lt_of_mul_lt_mul_right' hPQ
  have h_le_1699 : H.v 0 ρ β < 1 := h_loc_847.trans h_lt_1345
  have h_mem_307 : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) := h_loc_847.trans h_lt_265
  have h_loc_898 : H.v 0 ρ (1 + β) = 1 := hv1 β h_le_1699
  have h1b : 1 + β = g / r := by
    rw [hβ]
    ring
  have h_loc_8553 : H.v 0 ρ (aeval z P * aeval z entry_condition / (aeval z Q * aeval z P0) - 1) < 1 := by
    have e : aeval z P * aeval z entry_condition / (aeval z Q * aeval z P0) - 1 =
        ((g * aeval z entry_condition / aeval z P0 - 1) - β) / (1 + β) := by
      rw [h1b, hβ, hr]
      field_simp
      ring
    rw [e, map_div₀, h_loc_898, div_one]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs h_le_1699)
  have hτ' : m ≠ τ := fun h0 => hτ (by rw [h0])
  obtain ⟨h_loc_24386, h_le_6741⟩ := section_rational_approximation_bound H ρ hρ P0 entry_condition P Q k k' hP hQ hPz hQz h_loc_8553 τ (hm ▸ hτ')
  rw [← hm] at h_le_6741
  obtain ⟨h_cont_92, h_loc_8274⟩ : ∃ h_cont_92 : F, h_cont_92 = aeval z (X * derivative P * Q - X * derivative Q * P) /
      (aeval z P * aeval z Q) := ⟨_, rfl⟩
  rw [← h_loc_8274] at h_loc_24386 h_le_6741
  have hXm : H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) ≤
      H.v 0 ρ (h_cont_92 - algebraMap (PadicAlgCl p) F τ) := by
    rw [primary_value_le_of_le (height_cons_one_le_sum _ (hι _ h_loc_1803)) (height_cons_one_le_sum _ h_loc_24386) (H.real _ _ _) (H.real _ _ _), H.norm]
    exact h_le_6741
  have h_le_6863 : H.v 0 ρ (algebraMap (PadicAlgCl p) F τ) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    section_valuation_mono_of_norm_le H 0 ρ _ _ (by rw [hmt]; exact le_max_right _ _)
  have h_loc_12064 : H.v 0 ρ h_cont_92 ≤ H.v 0 ρ (h_cont_92 - algebraMap (PadicAlgCl p) F τ) := by
    calc H.v 0 ρ h_cont_92 = H.v 0 ρ ((h_cont_92 - algebraMap (PadicAlgCl p) F τ) +
          algebraMap (PadicAlgCl p) F τ) := by rw [sub_add_cancel]
      _ ≤ max (H.v 0 ρ (h_cont_92 - algebraMap (PadicAlgCl p) F τ))
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F τ)) := Valuation.map_add _ _ _
      _ ≤ _ := max_le le_rfl (h_le_6863.trans hXm)
  have h_loc_9630 : D r / r = algebraMap (PadicAlgCl p) F h_ne_zero_319 * (1 + ε) * h_cont_92 := by
    rw [hr, h_loc_8274, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, hDz]
    simp only [smul_eq_mul, map_sub, map_mul, aeval_X]
    field_simp
  have hg' : g = r * (1 + β) := by
    rw [h1b]
    field_simp
  have h_loc_22786 : (1 : F) + β ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_loc_898
    exact zero_ne_one h_loc_898
  have h_loc_2606 : D g / g = D r / r + D β / (1 + β) := by
    rw [hg', Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add, smul_eq_mul,
      smul_eq_mul]
    field_simp
    ring
  have hE : D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_319 * τ) =
      algebraMap (PadicAlgCl p) F h_ne_zero_319 * (h_cont_92 - algebraMap (PadicAlgCl p) F τ) +
        (algebraMap (PadicAlgCl p) F h_ne_zero_319 * ε * h_cont_92 + D β / (1 + β)) := by
    rw [h_loc_2606, h_loc_9630, map_mul]
    ring
  have h_ne_zero_159 : H.v 0 ρ (h_cont_92 - algebraMap (PadicAlgCl p) F τ) ≠ 0 := height_cons_one_le_sum _ h_loc_24386
  have h_loc_15533 : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_319) := zero_lt_iff.2 (height_cons_one_le_sum _ h_le_2181)
  have hR1 : H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_319 * ε * h_cont_92) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_319 * (h_cont_92 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_mul, map_mul, map_mul, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ h_loc_15533
    calc H.v 0 ρ ε * H.v 0 ρ h_cont_92 ≤ H.v 0 ρ ε * H.v 0 ρ (h_cont_92 - algebraMap (PadicAlgCl p) F τ) :=
          mul_le_mul_of_nonneg_left h_loc_12064 zero_le'
      _ < 1 * H.v 0 ρ (h_cont_92 - algebraMap (PadicAlgCl p) F τ) :=
          mul_lt_mul_of_pos_right congruent_one_pow (zero_lt_iff.2 h_ne_zero_159)
      _ = _ := one_mul _
  have h_le_389 : H.v 0 ρ (D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_319 * (h_cont_92 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_div₀, h_loc_898, div_one, map_mul]
    have hlip := H.exists_eval_growth_lipschitz 0 ρ hρ β
    rw [map_mul, h_loc_475] at hlip
    have h_loc_1999 : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := zero_lt_iff.2 (height_cons_one_le_sum _ (hι _ h_lt_505))
    refine lt_of_mul_lt_mul_right' (a := H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ?_
    refine lt_of_le_of_lt hlip ?_
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ h_loc_1999
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (h_mem_307.trans_le hXm) h_loc_15533
  have hR : H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_319 * ε * h_cont_92 + D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_319 * (h_cont_92 - algebraMap (PadicAlgCl p) F τ)) :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hR1 h_le_389)
  have h_le_3177 : H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_319 * τ)) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_319 * (h_cont_92 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [hE, Valuation.map_add_eq_of_lt_left _ hR]
  have h_loc_1940 : D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_319 * τ) ≠ 0 := fun h0 => by
    rw [h0, map_zero, map_mul] at h_le_3177
    exact mul_ne_zero (height_cons_one_le_sum _ h_le_2181) h_ne_zero_159 h_le_3177.symm
  refine ⟨h_loc_1940, ?_⟩
  have hfin : H.v 0 ρ (algebraMap (PadicAlgCl p) F (h_ne_zero_319 * (m - τ))) ≤
      H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_319 * τ)) := by
    rw [h_le_3177, map_mul, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left hXm zero_le'
  rw [primary_value_le_of_le (height_cons_one_le_sum _ (hι _ (mul_ne_zero h_loc_8506 h_loc_1803))) (height_cons_one_le_sum _ h_loc_1940) (H.real _ _ _)
    (H.real _ _ _), H.norm, norm_mul, hmt] at hfin
  exact hfin

theorem padic_norm_prime_2 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem pow_den_lt_iff_log_lt (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem lt_pow_den_iff_lt_log (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem exists_padic_norm_between_1 (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have mul_map_div_of_fixed : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right mul_map_div_of_fixed).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, padic_norm_prime_2, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, pow_den_lt_iff_log_lt p q x hx]
    exact (div_lt_iff₀ mul_map_div_of_fixed).1 tangent_size_one_of_height_axioms
  · rw [hnorm, lt_pow_den_iff_lt_log p q y hy]
    exact (lt_div_iff₀ mul_map_div_of_fixed).1 rat_norm_inv_two_le_one

theorem rescale_pow (x r s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    x * r ^ n = x * s ^ n * (r / s) ^ n := by
  rw [div_pow]
  field_simp

theorem exists_local_weight_intervals {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) (s : ℝ)
    (hs : 0 < s) : ∃ ε : ℝ, 0 < ε ∧ ε < s ∧ ∃ k k₂ : ℕ,
      (∀ r, s < r → r < s + ε → padic_root_condition P r k) ∧
      (∀ r, s - ε < r → r < s → padic_root_condition P r k₂) := by
  classical
  set f : ℕ → ℝ → ℝ := fun n r => ‖P.coeff n‖ * r ^ n with hf
  have eva_108 : P.support.Nonempty := Polynomial.nonempty_support_iff.mpr hP
  set M := P.support.sup' eva_108 (fun n => f n s) with hM
  set InvolutionPreservingRepresentation := P.support.filter (fun n => f n s = M) with h_le_69
  have h_loc_15261 : InvolutionPreservingRepresentation.Nonempty := by
    obtain ⟨n, hn, h_le_6398⟩ := Finset.exists_mem_eq_sup' eva_108 (fun n => f n s)
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, h_le_6398.symm⟩⟩
  set k := InvolutionPreservingRepresentation.max' h_loc_15261 with h_arg_1200
  set k₂ := InvolutionPreservingRepresentation.min' h_loc_15261 with h_arg_3686
  have h_mem_672 : k ∈ InvolutionPreservingRepresentation := Finset.max'_mem _ _
  have h_mem_1400 : k₂ ∈ InvolutionPreservingRepresentation := Finset.min'_mem _ _
  have h_mem_802 : k ∈ P.support := (Finset.mem_filter.mp h_mem_672).1
  have h_mem_383 : k₂ ∈ P.support := (Finset.mem_filter.mp h_mem_1400).1
  have h_le_3868 : f k s = M := (Finset.mem_filter.mp h_mem_672).2
  have h_loc_15907 : f k₂ s = M := (Finset.mem_filter.mp h_mem_1400).2
  have hle : ∀ n ∈ P.support, f n s ≤ M := fun n hn => Finset.le_sup' (fun n => f n s) hn
  have hpos : ∀ n ∈ P.support, ∀ r : ℝ, 0 < r → 0 < f n r := by
    intro n hn r hr
    have hc : P.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    exact mul_pos (norm_pos_iff.mpr hc) (pow_pos hr n)
  have house_zero_2 : ∀ n, n ∉ P.support → ∀ r, f n r = 0 := by
    intro n hn r
    simp [hf, Polynomial.notMem_support_iff.mp hn]
  have h_lt_1269 : 0 < M := h_le_3868 ▸ hpos k h_mem_802 s hs
  have hcont : ∀ n, Continuous (f n) := fun n => continuous_const.mul (continuous_pow n)
  have exi_115 : ∀ᶠ r in nhds s, ∀ n ∈ P.support.filter (fun n => f n s < M),
      f n r < f k r ∧ f n r < f k₂ r := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hlt : f n s < M := (Finset.mem_filter.mp hn).2
    exact ((hcont n).continuousAt.eventually_lt (hcont k).continuousAt (by rw [h_le_3868]; exact hlt)).and
      ((hcont n).continuousAt.eventually_lt (hcont k₂).continuousAt (by rw [h_loc_15907]; exact hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp exi_115
  have hs0 : s ≠ 0 := hs.ne'
  refine ⟨min δ (s / 2), lt_min hδ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
    k, k₂, ?_, ?_⟩
  · intro r hr1 rea_104 n hnk
    show f n r < f k r
    have hr0 : 0 < r := by linarith
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases h_le_6398 : f n s = M
      · have h_loc_4838 : n < k := lt_of_le_of_ne
          (Finset.le_max' InvolutionPreservingRepresentation n (Finset.mem_filter.mpr ⟨hn, h_le_6398⟩)) hnk
        have h1 : 1 < r / s := (one_lt_div hs).mpr hr1
        have e1 := rescale_pow ‖P.coeff n‖ r s hs0 n
        have e2 := rescale_pow ‖P.coeff k‖ r s hs0 k
        change f n r = f n s * (r / s) ^ n at e1
        change f k r = f k s * (r / s) ^ k at e2
        rw [e1, e2, h_le_6398, h_le_3868]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h1 h_loc_4838) h_lt_1269
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) h_le_6398
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).1
    · rw [house_zero_2 n hn r]
      exact hpos k h_mem_802 r hr0
  · intro r hr1 rea_104 n hnk
    show f n r < f k₂ r
    have hr0 : 0 < r := by linarith [min_le_right δ (s / 2)]
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases h_le_6398 : f n s = M
      · have h_loc_4838 : k₂ < n := lt_of_le_of_ne
          (Finset.min'_le InvolutionPreservingRepresentation n (Finset.mem_filter.mpr ⟨hn, h_le_6398⟩)) (Ne.symm hnk)
        have h0 : 0 < r / s := div_pos hr0 hs
        have h1 : r / s < 1 := (div_lt_one hs).mpr rea_104
        have e1 := rescale_pow ‖P.coeff n‖ r s hs0 n
        have e2 := rescale_pow ‖P.coeff k₂‖ r s hs0 k₂
        change f n r = f n s * (r / s) ^ n at e1
        change f k₂ r = f k₂ s * (r / s) ^ k₂ at e2
        rw [e1, e2, h_le_6398, h_loc_15907]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ h0 h1 h_loc_4838) h_lt_1269
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) h_le_6398
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).2
    · rw [house_zero_2 n hn r]
      exact hpos k₂ h_mem_383 r hr0

theorem level_mul {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : eta_100 (γ * δ) = eta_100 γ + eta_100 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [eta_100, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem aeval_ne_zero_of_ratio_close {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z g : F) (P0 entry_condition : (PadicAlgCl p)[X])
    (hs : v (g * aeval z entry_condition / aeval z P0 - 1) < 1) : aeval z P0 ≠ 0 ∧ aeval z entry_condition ≠ 0 := by
  constructor
  · intro h
    rw [h, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs
  · intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs

theorem section_polynomial_coeff_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
    (ρ : PadicAlgCl p) (hρ : SmallRangeSequence c 0 ρ) (P : (PadicAlgCl p)[X]) (k : ℕ)
    (hP : padic_root_condition P ‖ρ‖ k) :
    aeval z P ≠ 0 ∧ eta_100 (H.v 0 ρ (aeval z P)) = Real.log ‖P.coeff k‖ + k * Real.log ‖ρ‖ := by
  have h_lt_505 : ρ ≠ 0 := hρ.2.1
  have hk : P.coeff k ≠ 0 := by
    intro h0
    have h1 := hP (k + 1) (by omega)
    rw [h0, norm_zero, zero_mul] at h1
    exact (not_lt.2 (by positivity)) h1
  have hak : P.coeff k * ρ ^ k ≠ 0 := mul_ne_zero hk (pow_ne_zero _ h_lt_505)
  obtain ⟨hle, n, hn⟩ := local_polynomial_estimate_1 H ρ hρ P
  have h_loc_4643 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hak)
  have hnk : n = k := by
    by_contra eva_108
    have h1 := hle k
    rw [hn] at h1
    have han : P.coeff n * ρ ^ n ≠ 0 := by
      intro h0
      rw [h0, map_zero, Valuation.map_zero] at h1
      exact h_loc_4643 (le_antisymm h1 zero_le')
    have h_loc_21870 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 han)
    rw [primary_value_le_of_le h_loc_4643 h_loc_21870 (H.real _ _ _) (H.real _ _ _), H.norm, H.norm,
      Real.log_le_log_iff (norm_pos_iff.2 hak) (norm_pos_iff.2 han), norm_mul, norm_mul,
      norm_pow, norm_pow] at h1
    exact absurd (hP n eva_108) (not_lt.2 h1)
  subst hnk
  refine ⟨fun h0 => h_loc_4643 (by rw [← hn, h0, Valuation.map_zero]), ?_⟩
  rw [hn, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hk)
    (pow_ne_zero _ (norm_ne_zero_iff.2 h_lt_505)), Real.log_pow]

theorem small_range_sequence_estimate_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
    (ρ : PadicAlgCl p) (hρ : SmallRangeSequence c 0 ρ) (g : F) (P0 entry_condition : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z entry_condition / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : padic_root_condition P0 ‖ρ‖ k) (hQ : padic_root_condition entry_condition ‖ρ‖ k') :
    eta_100 (H.v 0 ρ g) = Real.log ‖P0.coeff k‖ - Real.log ‖entry_condition.coeff k'‖ +
      ((k : ℝ) - k') * Real.log ‖ρ‖ := by
  obtain ⟨hP0, hPl⟩ := section_polynomial_coeff_bound H ρ hρ P0 k hP
  obtain ⟨h_ne_zero_368, hQl⟩ := section_polynomial_coeff_bound H ρ hρ entry_condition k' hQ
  have h1 : H.v 0 ρ (g * aeval z entry_condition / aeval z P0) = 1 := by
    have h2 := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1)
      (y := g * aeval z entry_condition / aeval z P0) (by rw [Valuation.map_one]; exact hs)
    rwa [Valuation.map_one] at h2
  have coordinate_pair_polynomial_1 : H.v 0 ρ (aeval z P0) ≠ 0 := (Valuation.ne_zero_iff _).2 hP0
  have h_loc_18550 : H.v 0 ρ (aeval z entry_condition) ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_368
  rw [map_div₀, map_mul, div_eq_one_iff_eq coordinate_pair_polynomial_1] at h1
  have h_loc_4404 : H.v 0 ρ g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact coordinate_pair_polynomial_1 h1.symm
  have h3 := congrArg eta_100 h1
  rw [level_mul h_loc_4404 h_loc_18550] at h3
  rw [hPl] at h3
  rw [hQl] at h3
  linarith

theorem exists_common_dominant_indices_near_boundary {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1) (b : Bool)
    (hb : b = false → c ≠ 0) (P0 entry_condition : (PadicAlgCl p)[X]) (hP : P0 ≠ 0) (hQ : entry_condition ≠ 0) :
    ∃ k k' : ℕ, ∀ θ : ℝ, θ < 1 → ∃ ρ : PadicAlgCl p, SmallRangeSequence c 0 ρ ∧
      θ < ‖if b then ρ else c / ρ‖ ∧ ‖if b then ρ else c / ρ‖ < 1 ∧
      padic_root_condition P0 ‖ρ‖ k ∧ padic_root_condition entry_condition ‖ρ‖ k' := by
  cases b
  · have hc : c ≠ 0 := hb rfl
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨h_loc_22067, he1, -, shifted_commutator_sandwich_eq_zero, -, val_151, -⟩ := exists_local_weight_intervals P0 hP ‖c‖ hc0
    obtain ⟨h_loc_16105, intertwine_transformed_operator, -, mul_106, -, valuation_condition_of_analytic_hypotheses, -⟩ := exists_local_weight_intervals entry_condition hQ ‖c‖ hc0
    refine ⟨shifted_commutator_sandwich_eq_zero, mul_106, fun θ hθ => ?_⟩
    have h_loc_3313 : (0 : ℝ) < max θ (1 / 2) := lt_max_of_lt_right (by norm_num)
    have h_lt_1207 : max θ (1 / 2) < 1 := max_lt hθ (by norm_num)
    have h_loc_17786 : ‖c‖ < ‖c‖ / max θ (1 / 2) := by
      rw [lt_div_iff₀ h_loc_3313]
      nlinarith
    have hy : ‖c‖ < min (min (‖c‖ + h_loc_22067) (‖c‖ + h_loc_16105)) (min 1 (‖c‖ / max θ (1 / 2))) :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min hc1 h_loc_17786)
    obtain ⟨ρ, h1, h2⟩ := exists_padic_norm_between_1 p ‖c‖ _ hc0 hy
    simp only [lt_min_iff] at h2
    obtain ⟨⟨ha, hb'⟩, h_loc_21736, h_le_4880⟩ := h2
    have h_lt_505 : 0 < ‖ρ‖ := hc0.trans h1
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 h_lt_505, h_loc_21736, ?_⟩, ?_, ?_, val_151 _ h1 ha, valuation_condition_of_analytic_hypotheses _ h1 hb'⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact h1
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [lt_div_iff₀ h_lt_505]
      rw [lt_div_iff₀ h_loc_3313] at h_le_4880
      nlinarith [le_max_left θ (1 / 2)]
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [div_lt_one h_lt_505]
      exact h1
  · obtain ⟨h_loc_22067, he1, h_lt_922, -, shifted_commutator_sandwich_eq_zero, -, val_151⟩ := exists_local_weight_intervals P0 hP 1 one_pos
    obtain ⟨h_loc_16105, intertwine_transformed_operator, h_loc_21604, -, mul_106, -, valuation_condition_of_analytic_hypotheses⟩ := exists_local_weight_intervals entry_condition hQ 1 one_pos
    refine ⟨shifted_commutator_sandwich_eq_zero, mul_106, fun θ hθ => ?_⟩
    have hx0 : (0 : ℝ) < max (max θ ‖c‖) (max (1 - h_loc_22067) (1 - h_loc_16105)) :=
      lt_max_of_lt_right (lt_max_of_lt_left (by linarith))
    have hx1 : max (max θ ‖c‖) (max (1 - h_loc_22067) (1 - h_loc_16105)) < 1 :=
      max_lt (max_lt hθ hc1) (max_lt (by linarith) (by linarith))
    obtain ⟨ρ, h1, h2⟩ := exists_padic_norm_between_1 p _ 1 hx0 hx1
    rw [max_lt_iff, max_lt_iff, max_lt_iff] at h1
    obtain ⟨⟨h_lt_3, h_le_4880⟩, ha, hb'⟩ := h1
    have h_lt_505 : 0 < ‖ρ‖ := (norm_nonneg c).trans_lt h_le_4880
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 h_lt_505, h2, ?_⟩, ?_, ?_,
      val_151 _ (by linarith) h2, valuation_condition_of_analytic_hypotheses _ (by linarith) h2⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact h_le_4880
    · simpa using h_lt_3
    · simpa using h2

theorem local_section_direction_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (hg : g ≠ 0) (P0 entry_condition : (PadicAlgCl p)[X])
    (hs : ∀ ρ, SmallRangeSequence c 0 ρ → H.v 0 ρ (g * aeval z entry_condition / aeval z P0 - 1) < 1) (x : F)
    (q : ℤ → Prop) (L : ℤ → ℝ)
    (hL : ∀ ρ, SmallRangeSequence c 0 ρ → ∀ k k' : ℕ, padic_root_condition P0 ‖ρ‖ k → padic_root_condition entry_condition ‖ρ‖ k' →
      q ((k : ℤ) - k') → x ≠ 0 ∧ L ((k : ℤ) - k') ≤ eta_100 (H.v 0 ρ x))
    (hq : q (if b then sum_109 (w g) else -sum_109 (w g))) :
    x ≠ 0 ∧ L (if b then sum_109 (w g) else -sum_109 (w g)) ≤ eta_100 (w x) := by
  classical
  have hc1 : ‖c‖ < 1 := H.thin
  obtain ⟨family_projection_1, h_lt_505⟩ : ∃ ρ : PadicAlgCl p, SmallRangeSequence c 0 ρ := by
    obtain ⟨ρ, h1, h2⟩ := exists_padic_norm_between_1 p (max ‖c‖ (1 / 2)) 1 (lt_max_of_lt_right (by norm_num))
      (max_lt hc1 (by norm_num))
    rw [max_lt_iff] at h1
    refine ⟨ρ, Or.inr rfl, norm_pos_iff.1 (by linarith [h1.2]), h2, ?_⟩
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact h1.1
  obtain ⟨h_ne_zero_689, h_ne_zero_1220⟩ := aeval_ne_zero_of_ratio_close (H.v 0 family_projection_1) z g P0 entry_condition (hs family_projection_1 h_lt_505)
  have hP0 : P0 ≠ 0 := fun h => h_ne_zero_689 (by rw [h, map_zero])
  have h_ne_zero_368 : entry_condition ≠ 0 := fun h => h_ne_zero_1220 (by rw [h, map_zero])
  obtain ⟨k, k', h_loc_1568⟩ := exists_common_dominant_indices_near_boundary c hc1 b hw.1 P0 entry_condition hP0 h_ne_zero_368
  obtain ⟨r, hr1, h_loc_21209⟩ := hw.2 g hg
  obtain ⟨h_loc_7310, hA1, he1, h_lt_922, hP1, h_loc_3705⟩ := h_loc_1568 r hr1
  obtain ⟨rho_eq_of_mem_level_two, hA2, intertwine_transformed_operator, h_loc_21604, hP2, h_le_3344⟩ := h_loc_1568 _ h_lt_922
  have extend_with_witnesses := h_loc_21209 h_loc_7310 hA1 he1
  have G2 := h_loc_21209 rho_eq_of_mem_level_two hA2 (he1.trans intertwine_transformed_operator)
  have L1 := small_range_sequence_estimate_1 H.toFermionicVacuumRelations h_loc_7310 hA1 g P0 entry_condition (hs h_loc_7310 hA1) k k' hP1 h_loc_3705
  have L2 := small_range_sequence_estimate_1 H.toFermionicVacuumRelations rho_eq_of_mem_level_two hA2 g P0 entry_condition (hs rho_eq_of_mem_level_two hA2) k k' hP2 h_le_3344
  have h_le_7000 : ((k : ℤ) - k') = (if b then sum_109 (w g) else -sum_109 (w g)) := by
    have hp1 : 0 < ‖h_loc_7310‖ := norm_pos_iff.2 hA1.2.1
    have hp2 : 0 < ‖rho_eq_of_mem_level_two‖ := norm_pos_iff.2 hA2.2.1
    cases b
    · have hc : c ≠ 0 := hw.1 rfl
      simp only [Bool.false_eq_true, if_false, norm_div] at extend_with_witnesses G2 intertwine_transformed_operator ⊢
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp1.ne'] at extend_with_witnesses
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp2.ne'] at G2
      have hlt : ‖rho_eq_of_mem_level_two‖ < ‖h_loc_7310‖ := by
        rwa [div_lt_div_iff_of_pos_left (norm_pos_iff.2 hc) hp1 hp2] at intertwine_transformed_operator
      have hl : Real.log ‖rho_eq_of_mem_level_two‖ < Real.log ‖h_loc_7310‖ := Real.log_lt_log hp2 hlt
      have h0 : ((k : ℝ) - k' + sum_109 (w g)) * (Real.log ‖h_loc_7310‖ - Real.log ‖rho_eq_of_mem_level_two‖) = 0 := by
        linear_combination (extend_with_witnesses - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = -(sum_109 (w g) : ℝ))
      · linarith
    · simp only [if_true] at extend_with_witnesses G2 intertwine_transformed_operator ⊢
      have hl : Real.log ‖h_loc_7310‖ < Real.log ‖rho_eq_of_mem_level_two‖ := Real.log_lt_log hp1 intertwine_transformed_operator
      have h0 : ((k : ℝ) - k' - sum_109 (w g)) * (Real.log ‖h_loc_7310‖ - Real.log ‖rho_eq_of_mem_level_two‖) = 0 := by
        linear_combination (extend_with_witnesses - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = (sum_109 (w g) : ℝ))
      · linarith
  have hq' : q ((k : ℤ) - k') := by rw [h_le_7000]; exact hq
  have hx0 : x ≠ 0 := (hL h_loc_7310 hA1 k k' hP1 h_loc_3705 hq').1
  refine ⟨hx0, ?_⟩
  rw [← h_le_7000]
  obtain ⟨reindex_sum_matrix, h_arg_13660, h_arg_9509⟩ := hw.2 x hx0
  by_contra hlt
  push_neg at hlt
  set B : ℝ := (sum_109 (w x) : ℝ) with hB
  set δ : ℝ := L ((k : ℤ) - k') - eta_100 (w x) with hδ
  have prime_bound_le : 0 < δ := by rw [hδ]; linarith
  have hB1 : 0 < |B| + 1 := by positivity
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(δ / (|B| + 1))) < 1 :=
    Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
  obtain ⟨ρ, hA, he, lie_bracket_eq_zero_of_ne, hP, hQ⟩ := h_loc_1568 (max reindex_sum_matrix (Real.exp (-(δ / (|B| + 1)))))
    (max_lt h_arg_13660 parabolic_lie_automorphism_exp_of_nilpotent_ad)
  rw [max_lt_iff] at he
  have h_lt_18 : 0 < ‖if b then ρ else c / ρ‖ := (Real.exp_pos _).trans he.2
  have hle_124 : Real.log ‖if b then ρ else c / ρ‖ < 0 := Real.log_neg h_lt_18 lie_bracket_eq_zero_of_ne
  have h_loc_12726 : -(δ / (|B| + 1)) < Real.log ‖if b then ρ else c / ρ‖ :=
    (Real.lt_log_iff_exp_lt h_lt_18).2 he.2
  have h_ne_zero_1114 := h_arg_9509 ρ hA he.1
  have h_le_2899 := (hL ρ hA k k' hP hQ hq').2
  rw [h_ne_zero_1114] at h_le_2899
  have h1 : B * Real.log ‖if b then ρ else c / ρ‖ ≤
      |B| * (-Real.log ‖if b then ρ else c / ρ‖) := by
    rw [← abs_of_neg hle_124, ← abs_mul]
    exact le_abs_self _
  have h2 : |B| * (-Real.log ‖if b then ρ else c / ρ‖) ≤ |B| * (δ / (|B| + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : |B| * (δ / (|B| + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ hB1]
    nlinarith [abs_nonneg B]
  have h4 : L ((k : ℤ) - k') ≤ eta_100 (w x) + B * Real.log ‖if b then ρ else c / ρ‖ := by
    rw [hB]; exact h_le_2899
  linarith

theorem local_section_valuation_estimate_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AnalyticLocalSection l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (hc : ∀ t : PadicAlgCl p, sum_109 (w (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p)
    (ht : t ≠ 0) : eta_100 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  have eva_108 : algebraMap (PadicAlgCl p) F t ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 ht
  obtain ⟨r, hr1, hρ⟩ := hw.2 _ eva_108
  have h_loc_5707 : ‖c‖ < 1 := H.thin
  have key : ∃ ρ : PadicAlgCl p, SmallRangeSequence c 0 ρ ∧ r < ‖if b then ρ else c / ρ‖ := by
    cases b with
    | true =>
      obtain ⟨ρ, h1, h2⟩ := exists_padic_norm_between_1 p (max (max r ‖c‖) (1 / 2)) 1
        (lt_max_of_lt_right (by norm_num)) (max_lt (max_lt hr1 h_loc_5707) (by norm_num))
      have hh : (1 / 2 : ℝ) < ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) h1
      refine ⟨ρ, ⟨Or.inr rfl, ?_, h2, ?_⟩, ?_⟩
      · intro h0
        rw [h0, norm_zero] at hh
        linarith
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
      · rw [if_pos rfl]
        exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    | false =>
      have hc0 : c ≠ 0 := hw.1 rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      have h_lt_203 : 0 < max r ‖c‖ := lt_of_lt_of_le hcpos (le_max_right _ _)
      have hm1 : max r ‖c‖ < 1 := max_lt hr1 h_loc_5707
      have hy : ‖c‖ < min 1 (‖c‖ / max r ‖c‖) :=
        lt_min h_loc_5707 (by rw [lt_div_iff₀ h_lt_203]; nlinarith)
      obtain ⟨ρ, h1, h2⟩ := exists_padic_norm_between_1 p ‖c‖ (min 1 (‖c‖ / max r ‖c‖)) hcpos hy
      have h_lt_112 : 0 < ‖ρ‖ := hcpos.trans h1
      refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 h_lt_112, lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩, ?_⟩
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
      · have h3 : ‖ρ‖ < ‖c‖ / max r ‖c‖ := lt_of_lt_of_le h2 (min_le_right _ _)
        rw [lt_div_iff₀ h_lt_203] at h3
        rw [if_neg (by decide), norm_div, lt_div_iff₀ h_lt_112]
        nlinarith [le_max_left r ‖c‖]
  obtain ⟨ρ, hA, hgt⟩ := key
  have h := hρ ρ hA hgt
  rw [H.norm, hc t] at h
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  linarith

end reconstruction_of_coeff_ne_zero
theorem reconstruction_of_coeff_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (e : Σ x, (A.S x).Dir) (hc : A.c (A.is_term_eval_section e).1 ≠ 0) : BasedComparisonFamily (A.S e.1) e.2 := by
  classical
  obtain ⟨i, b, hib⟩ : ∃ i b, A.is_term_eval_section e = (i, b) := ⟨_, _, rfl⟩
  have hci : A.c i ≠ 0 := by rw [hib] at hc; exact hc
  have hW : (A.H i).Germ b ((A.S e.1).w e.2) := by
    have h := (A.germ e).1
    rw [hib] at h
    exact h
  obtain ⟨h_ne_zero_319, h_loc_8506, hst⟩ := A.valuation_condition_at_each_index i
  have hst' : ∀ a ρ, SmallRangeSequence (A.c i) a ρ → (A.H i).v a ρ
      (D (A.z i) / (algebraMap (PadicAlgCl p) F h_ne_zero_319 * A.z i) - 1) < 1 := by
    intro a ρ h
    have h1 := hst a ρ h
    rwa [if_neg hci] at h1
  have hconst : ∀ t : PadicAlgCl p, t ≠ 0 →
      eta_100 ((A.S e.1).w e.2 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun t ht => reconstruction_of_coeff_ne_zero.local_section_valuation_estimate_1 (A.H i) b _ hW (fun t => (A.S e.1).const e.2 t) t ht
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : PadicAlgCl p,
      ‖((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖ →
      D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_319 * τ) ≠ 0 ∧
      Real.log (‖h_ne_zero_319‖ * max ‖((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        eta_100 ((A.S e.1).w e.2 (D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_319 * τ))) := by
    intro g hg τ hτ
    obtain ⟨P0, entry_condition, hs, -⟩ := (A.H i).split g hg
    have hn : ‖(((if b then sum_109 ((A.S e.1).w e.2 g) else -sum_109 ((A.S e.1).w e.2 g)) : ℤ) :
        PadicAlgCl p)‖ = ‖((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ := by
      split_ifs <;> simp
    have key := reconstruction_of_coeff_ne_zero.local_section_direction_bound (A.H i) b _ hW g hg P0 entry_condition (fun ρ hρ => hs 0 ρ hρ)
      (D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_319 * τ))
      (fun n : ℤ => ‖(n : PadicAlgCl p)‖ ≠ ‖τ‖)
      (fun n : ℤ => Real.log (‖h_ne_zero_319‖ * max ‖(n : PadicAlgCl p)‖ ‖τ‖))
      (fun ρ hρ k k' hP hQ hq => reconstruction_of_coeff_ne_zero.uniform_section_comparison (A.H i).toFermionicVacuumRelations h_ne_zero_319 h_loc_8506 hst' ρ hρ g hg
        P0 entry_condition (hs 0 ρ hρ) k k' hP hQ τ hq)
      (by rw [hn]; exact hτ)
    beta_reduce at key
    rw [hn] at key
    exact key
  refine ⟨h_ne_zero_319, h_loc_8506, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : sum_109 ((A.S e.1).w e.2 g) = 0
    · rw [hm]
      simp
    have h_loc_22619 : ((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 h_loc_22619
    obtain ⟨eva_108, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at eva_108 hle
    have e1 : ((sum_109 ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F h_ne_zero_319 =
        algebraMap (PadicAlgCl p) F (((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_319) := by
      rw [map_mul, map_intCast]
    have uniform_intermediate_valuation_condition_1 : ((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_319 ≠ 0 := mul_ne_zero h_loc_22619 h_loc_8506
    rw [e1, reconstruction_of_coeff_ne_zero.base_value_le_iff (A.S e.1) e.2
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 uniform_intermediate_valuation_condition_1) eva_108, hconst _ uniform_intermediate_valuation_condition_1, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have h_loc_7737 : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have h_loc_10005 : ‖((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ = ‖κ / h_ne_zero_319‖ := by
      by_contra eva_108
      obtain ⟨hx, hle⟩ := hbound g hg (κ / h_ne_zero_319) eva_108
      rw [mul_div_cancel₀ _ h_loc_8506] at hx hle
      have hle' : (A.S e.1).wei_121 (algebraMap (PadicAlgCl p) F κ) ≤
          (A.S e.1).wei_121 (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [reconstruction_of_coeff_ne_zero.base_value_le_iff (A.S e.1) e.2 h_loc_7737 hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖h_ne_zero_319‖ * ‖κ / h_ne_zero_319‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h_loc_8506)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have h_loc_22619 : ((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at h_loc_10005
      exact div_ne_zero hκ' h_loc_8506 h_loc_10005
    have uniform_intermediate_valuation_condition_1 : ((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_319 ≠ 0 := mul_ne_zero h_loc_22619 h_loc_8506
    have hnorm : ‖((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_319‖ = ‖κ‖ := by
      rw [norm_mul, h_loc_10005, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h_loc_8506)]
    have e1 : ((sum_109 ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F h_ne_zero_319 =
        algebraMap (PadicAlgCl p) F (((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_319) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((sum_109 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_319)
        ≠ 0 := (_root_.map_ne_zero _).2 uniform_intermediate_valuation_condition_1
    rw [e1]
    apply le_antisymm
    · rw [reconstruction_of_coeff_ne_zero.base_value_le_iff (A.S e.1) e.2 hm0 h_loc_7737, hconst _ uniform_intermediate_valuation_condition_1, hconst _ hκ', hnorm]
    · rw [reconstruction_of_coeff_ne_zero.base_value_le_iff (A.S e.1) e.2 h_loc_7737 hm0, hconst _ uniform_intermediate_valuation_condition_1, hconst _ hκ', hnorm]

theorem order_div_7 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x / y) = sum_109 x - sum_109 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [toAdd_div]
  change -((Multiplicative.toAdd a).2 - (Multiplicative.toAdd b).2) =
    -(Multiplicative.toAdd a).2 - -(Multiplicative.toAdd b).2
  ring

theorem order_neg_of_one_lt (x : Γ) (h0 : eta_100 x = 0) (h1 : 1 < x) : sum_109 x < 0 := by
  have hx : x ≠ 0 := by rintro rfl; exact absurd h1 (by simp)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h1
  have h2 := Prod.Lex.lt_iff.mp h1
  change (Multiplicative.toAdd a).1 = 0 at h0
  change -(Multiplicative.toAdd a).2 < 0
  rcases h2 with h2 | ⟨_, h2⟩
  · exact absurd h2 (by change ¬ (0:ℝ) < (Multiplicative.toAdd a).1; rw [h0]; exact lt_irrefl 0)
  · change (0:ℤ) < (Multiplicative.toAdd a).2 at h2
    omega

theorem exists_index_of_deriv_div_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (hF : RegularDerivation D) (g h : F) (hD : D (g / h) ≠ 0) :
    ∃ i a, GeneratedFunctionAlgebra (A.c i) a ∧ 0 < sum_109 ((A.H i).u a (g / h)) ∧
      (sum_109 ((A.H i).u a g) ≠ 0 ∨ sum_109 ((A.H i).u a h) ≠ 0) := by
  have hg : g ≠ 0 := by rintro rfl; simp at hD
  have hh : h ≠ 0 := by rintro rfl; simp at hD
  have hex : ∃ u, Place_1 (PadicAlgCl p) u ∧ ¬ u (h / g) ≤ 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨c, hc⟩ := hF.const (h / g) hn
    apply hD
    have hq : g / h = algebraMap (PadicAlgCl p) F c⁻¹ := by
      rw [map_inv₀, ← hc, inv_div]
    rw [hq, Derivation.map_algebraMap]
  obtain ⟨u, hu, hu1⟩ := hex
  have finite_criterion_of_specialization : sum_109 (u (h / g)) ≠ 0 := (order_neg_of_one_lt _ (hu.1 _) (not_le.mp hu1)).ne
  obtain ⟨i, a, ha, hiff⟩ := A.all u hu ⟨_, finite_criterion_of_specialization⟩
  refine ⟨i, a, ha, ?_⟩
  have wed_100 := ((A.H i).place a ha).1
  have hv1 : 1 < (A.H i).u a (h / g) := not_le.mp (fun hle => hu1 ((hiff _).mpr hle))
  have hneg := order_neg_of_one_lt _ (wed_100.1 _) hv1
  have hg0 : (A.H i).u a g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have log_height_linear_family : (A.H i).u a h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [map_div₀, order_div_7 _ _ log_height_linear_family hg0] at hneg
  rw [map_div₀, order_div_7 _ _ hg0 log_height_linear_family]
  refine ⟨by omega, ?_⟩
  by_contra hc
  push Not at hc
  omega

theorem finite_active_reconstruction_indices {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (base : Set F) (hb : base.Finite) :
    {j | A.c j ≠ 0 ∨ ∃ a, GeneratedFunctionAlgebra (A.c j) a ∧ ∃ g ∈ base, sum_109 ((A.H j).u a g) ≠ 0}.Finite := by
  classical
  have := A.finite
  have h1 : {j | A.c j ≠ 0}.Finite := by
    refine (Set.finite_range fun filtration_height_data : A.V × Bool =>
      (A.is_term_eval_section ⟨filtration_height_data.1, (A.two filtration_height_data.1).choose filtration_height_data.2⟩).1).subset ?_
    intro j hj
    obtain ⟨e, he⟩ := A.exists_theta_mem_mul_with_smul_identity j true (fun h => absurd h (by simp))
    obtain ⟨b, hb'⟩ := (A.two e.1).choose_spec e.2 (by
      rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]; exact hj)
    refine ⟨(e.1, b), ?_⟩
    show (A.is_term_eval_section ⟨e.1, (A.two e.1).choose b⟩).1 = j
    rw [← hb']
    rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]
  have h2 : (⋃ g ∈ base, {i | ∃ a, GeneratedFunctionAlgebra (A.c i) a ∧ sum_109 ((A.H i).u a g) ≠ 0}).Finite :=
    hb.biUnion fun g _ => A.integral_coordinate_specialization g
  refine (h1.union h2).subset ?_
  rintro j (hj | ⟨a, ha, g, hg, hga⟩)
  · exact Or.inl hj
  · exact Or.inr (Set.mem_biUnion hg ⟨a, ha, hga⟩)


end prime_valuation_condition_holds_2

end w_arith.BaseValGeom

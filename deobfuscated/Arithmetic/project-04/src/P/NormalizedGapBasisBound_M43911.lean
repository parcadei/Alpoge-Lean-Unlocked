module
public import P.IntegralDifferentialBasis_M66931
public import P.BoundFactorialGrowthMono_M45925
public import P.AlgOfSizeMono_M93377
public import P.EffectiveFormBoundMono_M83746
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights Real

namespace lifted_basis_valuation_condition_2

variable {F : Type} [Field F] [NumberField F]

theorem finsum_eq_sum_of_support_subset_3 {f : Place_1 F → ℝ} {S : Set (Place_1 F)} (hS : S.Finite)
    (h : ∀ w, w ∉ S → f w = 0) :
    ∑ᶠ w, f w = ∑ w ∈ hS.toFinset, f w :=
  finsum_eq_sum_of_support_subset f fun w hw => by
    rw [Set.Finite.coe_toFinset]
    by_contra hn
    exact hw (h w hn)

theorem finite_support_sum_log_eq_height (hPL : AbsoluteValueExtensionLaws) {ι : Type} [Fintype ι] (y : ι → F) :
    (fun w : Place_1 F => Real.log (⨆ i, w.norm (y i))).support.Finite ∧
      ∑ᶠ w : Place_1 F, Real.log (⨆ i, w.norm (y i)) = logHeight y := by
  obtain ⟨hm, -, hp, -, hH⟩ := hPL F
  by_cases hy : y = 0
  · have h0 : ∀ w : Place_1 F, Real.log (⨆ i, w.norm (y i)) = 0 := fun w => by
      have : ∀ i, w.norm (y i) = 0 := fun i => (hm w (y i) (y i)).2.2.2.1.mpr (by simp [hy])
      simp [this]
    refine ⟨Set.finite_empty.subset fun w hw => (hw (h0 w)).elim, ?_⟩
    rw [finsum_congr h0, finsum_zero, hy, logHeight_zero]
  · refine ⟨?_, (hH ι y hy).symm⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    have : Nonempty ι := ⟨i₀⟩
    refine (Set.finite_iUnion fun i : {i // y i ≠ 0} => (hp (y i) i.2).1).subset fun w hw => ?_
    by_contra hn
    have hn' : ∀ i, y i ≠ 0 → w.norm (y i) = 1 := fun i hi => by
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
    apply hw
    have hle : ∀ i, w.norm (y i) ≤ 1 := fun i => by
      by_cases hi : y i = 0
      · rw [(hm w (y i) (y i)).2.2.2.1.mpr hi]
        exact zero_le_one
      · exact (hn' i hi).le
    have h1 : (⨆ i, w.norm (y i)) = 1 :=
      le_antisymm (ciSup_le hle) (le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (hn' i₀ hi₀).ge)
    simp [h1]

theorem finite_support_log_bound (hPL : AbsoluteValueExtensionLaws) (R : ℕ+) :
    (fun w : Place_1 F => Real.log (w.bound R)).support.Finite := by
  obtain ⟨-, -, hp, -⟩ := hPL F
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  exact (hp _ hR).1.subset fun w hw h1 =>
    hw (by simp only [Place_1.bound, h1, inv_one, max_self, Real.log_one])

theorem sum_local_heights_eq_degree_mul_height (hC : AffineRatioCover.arithmetic_mv_polynomial_condition_1) (P : Pair) (y : Fin (P.M + 1) → F) :
    ∑ᶠ w, local_coordinate_height_1 P y w = finrank ℚ F * P.projective_height_1 y := by
  classical
  have hsub : (fun w => local_coordinate_height_1 P y w).support ⊆ Set.range Sum.inr := fun w hw => by
    by_contra hn
    apply hw
    show local_coordinate_height_1 P y w = 0
    unfold local_coordinate_height_1
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, wed_100, _⟩ => hn ⟨v, wed_100.symm⟩)
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have h_loc_16477 : ∀ s : ℝ, (finrank ℚ F : ℝ) * (s / finrank ℚ F) = s := fun s => by field_simp
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ Set.univ (Set.range Sum.inr)
      (by rw [Set.univ_inter]; exact (Set.inter_eq_right.mpr hsub).symm), finsum_mem_range Sum.inr_injective,
    (hC P F y).1, h_loc_16477]
  refine finsum_congr fun v => ?_
  rw [finsum_eq_if]
  by_cases h : AffineRatioCover.finite_place_point_condition_1 P y v
  · have h' : ∃ v', (Sum.inr v : Place_1 F) = .inr v' ∧ AffineRatioCover.finite_place_point_condition_1 P y v' := ⟨v, rfl, h⟩
    unfold local_coordinate_height_1
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · have h' : ¬ ∃ v', (Sum.inr v : Place_1 F) = .inr v' ∧ AffineRatioCover.finite_place_point_condition_1 P y v' := by
      rintro ⟨v', wed_100, h''⟩
      cases wed_100
      exact h h''
    unfold local_coordinate_height_1
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem finite_support_local_height_1 (hC : AffineRatioCover.arithmetic_mv_polynomial_condition_1) (P : Pair) (y : Fin (P.M + 1) → F)
    (h : ∃ j, aeval y (P.g j) ≠ 0) : (fun w => local_coordinate_height_1 P y w).support.Finite :=
  (((hC P F y).2.2 h).image Sum.inr).subset fun w hw => by
    classical
    by_contra hn
    apply hw
    show local_coordinate_height_1 P y w = 0
    unfold local_coordinate_height_1
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, wed_100, hm⟩ => hn ⟨v, hm, wed_100.symm⟩)

omit [NumberField F] in
theorem normalized_gap_basis_bound {G : ℕ → ℕ} (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) {z : FieldValuedPoint P.K F}
    (hz : point_complexity_bound (G (G g)) (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ G (G g) := (hG.weight_lt_of_boundary_bound g).le.trans (hG.weight_lt_of_boundary_bound (G g)).le
  have hx : ∀ b, P.x b ∈ z.A := fun b => hz _ (local_valuation_condition_7.alg_111 hg (hP.2.2.1 b))
  have hq : Quo_100 g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have ha : Alg_102 (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hS.2.1 ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩ g (Fin (P.M + 1))).1 P.x _ hP.2.2.1 hq
  have := (local_valuation_condition_7.specialization_bound_of_alg_size hG hS hP.2.1 hz ha hj).2.2.2
  rwa [(lifted_basis_number_field_valuation_condition.specialize_mv_polynomial z P.x hx (P.g j)).2] at this

end lifted_basis_valuation_condition_2

namespace lifted_basis_valuation_condition_2

theorem finite_scale_estimate {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g ≤ G^[3] g ∧ G (G^[3] g) ≤ G' g ∧ 2 * (g + 1) * G g ≤ G^[3] g ∧ 2 * (g + 1) * g ≤ G' g ∧
      G g ≤ G' g ∧ G (G g) ≤ G' g ∧ 2 * (G (G^[3] g)).factorial + 1 ≤ G' g := by
  have hG := hL.1
  have a1 : 2 ≤ G^[1] g := by
    have := hG.add_two_le_majorant_1 g
    simp only [Function.iterate_one]
    omega
  have a2 : g + 1 ≤ G^[1] g := hG.add_le_iterate_succ_of_le_iterate_2 1 g
  have a3 : 2 * (g + 1) ≤ G^[2] g := hG.mat_101 a1 a2
  have le_one_sub_inv_mul : G g ≤ G^[2] g := hG.up (i := 1) (by simp) (by norm_num)
  have iterate_two_pow_le_ack : g ≤ G^[2] g := hG.le_iterate_of_growth 2 g
  have evr_100 : G (G^[3] g) ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).ge
  have blm_100 : (G (G^[3] g)).factorial ≤ G^[5] g := hG.factorial_mul_exp_pow_le evr_100
  have def_100 : 2 ≤ G^[5] g := hG.up a1 (by norm_num)
  have par_102 : 2 * (G (G^[3] g)).factorial ≤ G^[6] g := hG.mat_101 def_100 blm_100
  have auxiliary_height_bound : 1 ≤ G^[6] g := hG.up (le_trans (by norm_num : 1 ≤ 2) a1) (by norm_num)
  exact ⟨hG.le_iterate_of_growth 3 g, hL.le evr_100 (by norm_num), hG.mat_101 a3 le_one_sub_inv_mul, hL.le (hG.mat_101 a3 iterate_two_pow_le_ack) (by norm_num),
    hL.le (i := 1) (by simp) (by norm_num), hL.le (i := 2) (Function.iterate_succ_apply' G 1 g).ge (by norm_num),
    hL.le (hG.lev_100 par_102 auxiliary_height_bound) (by norm_num)⟩

end lifted_basis_valuation_condition_2

open lifted_basis_valuation_condition_2 in
theorem number_field_valuation_condition_holds_18 : lifted_basis_valuation_condition_2 := by
  intro hPL hC G G' hL hS h_loc_14536 h_ne_zero_1014 e err h_mem_2241 g P T m k N f h_le_6850 hD hf eq_zero_of_rat_mul_integral F _ _ z hz
  have hG := hL.1
  obtain ⟨hg1, h_loc_21873, hc1, nor_101, h_le_422, h_le_6187, hfac⟩ := finite_scale_estimate hL g
  generalize G^[3] g = g₁ at hg1 h_loc_21873 hc1 hfac
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  have h_analytic_18 : ∀ {l : ℕ}, l ≤ G' g → point_complexity_bound l (P.x ∘ T) z := fun hl =>
    local_valuation_condition_7.point_complexity_bound_antitone (hl.trans (Nat.le_add_left _ _)) hz
  have h_loc_24065 : height_pair_condition_1 g₁ P T m k f :=
    ⟨lifted_basis_number_field_valuation_condition.pair_bound_mono hg1 h_le_6850.1, h_le_6850.2.1.trans hg1, fun i => lifted_basis_number_field_valuation_condition.quot_of_size_mono hg1 (h_le_6850.2.2 i)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : Place_1 F → ℝ := fun w => Real.log (⨆ i, w.norm (z.val (f i)))
  set a2 : Place_1 F → ℝ := fun w => Real.log (⨆ b, w.norm (z.val (P.x b)))
  set c : Place_1 F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : Place_1 F → ℝ := fun w => local_coordinate_height_1 P (z.val ∘ P.x) w
  set B : Place_1 F → ℝ := fun w => Real.log (w.bound (counting_profile_condition_factorial (G g₁)))
  have hloc : ∀ w : Place_1 F, ∃ u, IntegralDifferentialBasis (G g₁) P T u ∧ a1 w - k * a2 w ≤
      m * (Real.log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u) + mt w) + B w +
        c w / ((g₁ : ℝ) + 1) := fun w => h_ne_zero_1014 g₁ P T m k N f h_loc_24065 hD hf eq_zero_of_rat_mul_integral F z w (h_analytic_18 h_loc_21873)
  obtain ⟨-, h_loc_1581⟩ := h_loc_14536 g P T m k N f h_le_6850 hD
  obtain ⟨hcf, hcs⟩ := h_loc_1581 F z (h_analytic_18 h_le_422)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have harnack_imaginary_part : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := finite_support_sum_log_eq_height hPL (z.val ∘ f)
  have polynomial_differentiation : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) := finite_support_sum_log_eq_height hPL (z.val ∘ P.x)
  have h_finite_57 : mt.support.Finite := finite_support_local_height_1 hC P _ (normalized_gap_basis_bound hG hS h_le_6850.1 (h_analytic_18 h_le_6187))
  have h_loc_12299 : ∑ᶠ w, mt w = finrank ℚ F * P.projective_height_1 (z.val ∘ P.x) := sum_local_heights_eq_degree_mul_height hC P _
  have hBf : B.support.Finite := finite_support_log_bound hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine local_valuation_condition_7.log_height_nonneg_of_coord_one hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z (one_mem _)]
    exact map_one z.φ
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have h_finite_53 : S.Finite := (((harnack_imaginary_part.1.union polynomial_differentiation.1).union hcf).union h_finite_57).union hBf
  have h_loc_8439 : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ h_finite_53.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← finsum_eq_sum_of_support_subset_3 h_finite_53 fun w hw => (h_loc_8439 w hw).1]
    exact harnack_imaginary_part.2
  have e2 : ∑ w ∈ h_finite_53.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← finsum_eq_sum_of_support_subset_3 h_finite_53 fun w hw => (h_loc_8439 w hw).2.1]
    exact polynomial_differentiation.2
  have spe_100 : ∑ w ∈ h_finite_53.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← finsum_eq_sum_of_support_subset_3 h_finite_53 fun w hw => (h_loc_8439 w hw).2.2.1]
    exact hcs'
  have finite_prime_condition_of_max_valuation_diff : ∑ w ∈ h_finite_53.toFinset, mt w = finrank ℚ F * P.projective_height_1 (z.val ∘ P.x) := by
    rw [← finsum_eq_sum_of_support_subset_3 h_finite_53 fun w hw => (h_loc_8439 w hw).2.2.2.1]
    exact h_loc_12299
  have integral_polynomial_hypothesis_of_aux_conditions : ∑ w ∈ h_finite_53.toFinset, B w = 2 * finrank ℚ F * Real.log ((G g₁).factorial : ℝ) := by
    rw [← finsum_eq_sum_of_support_subset_3 h_finite_53 fun w hw => (h_loc_8439 w hw).2.2.2.2]
    exact hN _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have ha : (G g : ℝ) / (g₁ + 1) ≤ 1 / (2 * (g + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((2 * (g + 1) * G g : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast hc1
    push_cast at this
    nlinarith
  have ha0 : 0 ≤ (G g : ℝ) / (g₁ + 1) := by positivity
  have hgp : (1 : ℝ) ≤ G' g := by
    have := (hG.weight_lt_of_boundary_bound g).trans_le h_le_422
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
  have h_loc_2946 : 1 / (2 * ((g : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  set transform_lift_condition_1 := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set scaled_matrix_product_expansion := P.projective_height_1 (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  set E := err (G' g) (finrank ℚ F) (Real.log |(discr F : ℝ)|)
  set a : ℝ := (G g : ℝ) / (g₁ + 1)
  have h_loc_23654 : (∑ w ∈ h_finite_53.toFinset, c w) / ((g₁ : ℝ) + 1) ≤ a * d + a * X := by
    have : a * ((g₁ : ℝ) + 1) = G g := div_mul_cancel₀ _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc ∑ w ∈ h_finite_53.toFinset, c w ≤ G g * (d + X) := spe_100
      _ = (a * ((g₁ : ℝ) + 1)) * (d + X) := by rw [this]
      _ = (a * d + a * X) * ((g₁ : ℝ) + 1) := by ring
  have h_loc_23074 : a * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right ha hX
  have h_mem_1673 : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | h_lt_203
  ·
    right
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ h_finite_53.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ h_finite_53.toFinset, (B w + c w / ((g₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        rw [hm0, zero_mul, zero_add] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, integral_polynomial_hypothesis_of_aux_conditions] at hsum
    have exh_100 : Real.log ((G g₁).factorial : ℝ) ≤ (G g₁).factorial := by
      have := Real.log_le_sub_one_of_pos (x := ((G g₁).factorial : ℝ)) (by positivity)
      linarith
    have h_loc_2583 : 2 * ((G g₁).factorial : ℝ) + 1 ≤ G' g := by exact_mod_cast hfac
    have hdl : d * (2 * Real.log ((G g₁).factorial : ℝ)) ≤ d * (2 * (G g₁).factorial) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    have h_le_3410 : a * d ≤ 1 * d := mul_le_mul_of_nonneg_right (ha.trans h_loc_2946) hd.le
    have hfd : d * (2 * (G g₁).factorial + 1) ≤ d * G' g := mul_le_mul_of_nonneg_left h_loc_2583 hd.le
    have hX2 : 1 / (2 * ((g : ℝ) + 1)) * X ≤ 1 / (g + 1) * X := by
      refine mul_le_mul_of_nonneg_right ?_ hX
      rw [div_le_div_iff₀ (by positivity) hg0]
      linarith
    have key : transform_lift_condition_1 ≤ (k + 1 / (g + 1)) * X + G' g * d := by linarith
    simp only [hm0, zero_mul, zero_div, zero_add]
    rw [div_le_iff₀ hd]
    calc transform_lift_condition_1 ≤ (k + 1 / (g + 1)) * X + G' g * d := key
      _ = (k + 1 / (g + 1)) * (X / d * d) + G' g * d := by rw [h_mem_1673]
      _ = _ := by ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast h_lt_203
    have hM : (0 : ℝ) < m := by linarith
    rcases h_mem_2241 (G' g) P T (lifted_basis_number_field_valuation_condition.pair_bound_mono ((hG.weight_lt_of_boundary_bound g).le.trans h_le_422) h_le_6850.1) hD F z
      (local_valuation_condition_7.point_complexity_bound_antitone (Nat.le_add_right _ _) hz) with hex | pairing_sub_left
    · exact Or.inl hex
    right
    set ℓ : Place_1 F → ℝ := fun w => (a1 w - k * a2 w - c w / ((g₁ : ℝ) + 1)) / m - mt w with h_loc_20164
    have h_ne_zero_134 : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := h_loc_8439 w hw
      simp only [h_loc_20164, h1, h2, h3, h4]
      ring
    have h_loc_2659 : ℓ.support.Finite := h_finite_53.subset fun w hw => by
      by_contra hn
      exact hw (h_ne_zero_134 w hn)
    have hbound : ∀ w : Place_1 F, ∃ u : Fin P.n → P.K, (∀ i, Alg_102 (G' g) (P.x ∘ T) (u i)) ∧
        P.der_117 u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u) +
          Real.log (w.bound (counting_profile_condition_factorial (G' g))) := by
      intro w
      obtain ⟨u, ⟨hu, blo_104⟩, hw⟩ := hloc w
      refine ⟨u, fun i => local_valuation_condition_7.alg_111 h_loc_21873 (hu i), blo_104, ?_⟩
      have hB1 : 1 ≤ w.bound (counting_profile_condition_factorial (G g₁)) := (hb w _ 1).1
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have h_loc_20404 : B w ≤ Real.log (w.bound (counting_profile_condition_factorial (G' g))) :=
        Real.log_le_log (by linarith) (local_valuation_condition_7.bound_factorial_growth_mono hPL w h_loc_21873)
      have weight_le : Real.log (w.bound (counting_profile_condition_factorial (G' g))) ≤ Real.log (w.bound (counting_profile_condition_factorial (G' g))) * m :=
        le_mul_of_one_le_right (hB0.trans h_loc_20404) hM1
      simp only [h_loc_20164]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := pairing_sub_left ℓ h_loc_2659 hbound
    rw [finsum_eq_sum_of_support_subset_3 h_finite_53 h_ne_zero_134] at hl
    have hsplit : ∑ w ∈ h_finite_53.toFinset, ℓ w =
        (transform_lift_condition_1 - k * X - (∑ w ∈ h_finite_53.toFinset, c w) / ((g₁ : ℝ) + 1)) / m - d * scaled_matrix_product_expansion := by
      rw [← e1, ← e2, ← finite_prime_condition_of_max_valuation_diff]
      simp only [h_loc_20164, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hsplit] at hl
    have bracket_quadratic_form_le : transform_lift_condition_1 - k * X - (∑ w ∈ h_finite_53.toFinset, c w) / ((g₁ : ℝ) + 1) ≤
        (d * scaled_matrix_product_expansion + 1 / ((G' g : ℝ) + 1) * X + E) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((G' g : ℝ) + 1) ≤ 1 / (2 * (g + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (g + 1) * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast nor_101
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := h_le_6850.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((g : ℝ) + 1))]
    have h_le_7290 : (m : ℝ) / ((G' g : ℝ) + 1) * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have h_loc_7353 : 1 / ((G' g : ℝ) + 1) * X * m = (m : ℝ) / ((G' g : ℝ) + 1) * X := by ring
    have h_le_3410 : a * d ≤ G' g * d := mul_le_mul_of_nonneg_right ((ha.trans h_loc_2946).trans hgp) hd.le
    have hh : 1 / (2 * ((g : ℝ) + 1)) + 1 / (2 * ((g : ℝ) + 1)) = 1 / (g + 1) := by
      rw [← add_div, div_eq_div_iff (by positivity) hg0.ne']
      ring
    have h_loc_10166 : 1 / (2 * ((g : ℝ) + 1)) * X + 1 / (2 * ((g : ℝ) + 1)) * X = 1 / (g + 1) * X := by
      rw [← add_mul, hh]
    have key : transform_lift_condition_1 ≤ m * scaled_matrix_product_expansion * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := by linarith
    have h_loc_144 : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc transform_lift_condition_1 ≤ m * scaled_matrix_product_expansion * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := key
      _ = m * scaled_matrix_product_expansion * d + (k + 1 / (g + 1)) * (X / d * d) + m * E / d * d + G' g * d := by rw [h_mem_1673, h_loc_144]
      _ = _ := by ring

end w_arith.polynomial_submodule_integrality_condition

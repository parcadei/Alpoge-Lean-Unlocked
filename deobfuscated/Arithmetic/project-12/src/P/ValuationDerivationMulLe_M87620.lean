import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace valuation_lifting_condition_holds

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem compatible_correspondences_mul (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem lex_real_part_of_pair (x : ℝ) (k : ℤ) : eta_100 (mk x k) = x := by
  simp [eta_100, mk]

theorem mem_level_of_galois_compatibility (x : ℝ) (k : ℤ) : sum_109 (mk x k) = -k := by
  simp [sum_109, mk]

theorem mem_adjoin_root_of_map (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem exists_subobject_with_dyadic_bound (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem gauge_eq_exp_sq_dist : (1 : Γ) = mk 0 0 := rfl

theorem bounded_ratio_multiplier_one_eq_zero : eta_100 (1 : Γ) = 0 := by rw [gauge_eq_exp_sq_dist, lex_real_part_of_pair]

theorem val_131 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  obtain ⟨y, j, rfl⟩ := mem_adjoin_root_of_map b hb
  rw [compatible_correspondences_mul]; simp only [lex_real_part_of_pair]

theorem matrix_bounds_of_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [bounded_ratio_multiplier_one_eq_zero]
  | succ n ih => rw [pow_succ, val_131 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem log_multiplier_growth_bound {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  obtain ⟨y, j, rfl⟩ := mem_adjoin_root_of_map b hb
  rw [exists_subobject_with_dyadic_bound] at h; simp only [lex_real_part_of_pair]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem order_antitone_of_equal_weight_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : eta_100 a = eta_100 b) :
    sum_109 b ≤ sum_109 a := by
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  obtain ⟨y, j, rfl⟩ := mem_adjoin_root_of_map b hb
  rw [exists_subobject_with_dyadic_bound] at h; simp only [lex_real_part_of_pair, mem_level_of_galois_compatibility] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem lto_106 {a b : Γ} (hb : b ≠ 0) (h : eta_100 a < eta_100 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  obtain ⟨y, j, rfl⟩ := mem_adjoin_root_of_map b hb
  simp only [lex_real_part_of_pair] at h
  refine not_le.mp fun h' => ?_
  rw [exists_subobject_with_dyadic_bound] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem negative_of_coordinate_sum_zero {a : Γ} (ha : a ≠ 0) (h : a < 1) (finite_criterion_of_specialization : sum_109 a = 0) : eta_100 a < 0 := by
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  simp only [lex_real_part_of_pair]; simp only [mem_level_of_galois_compatibility] at finite_criterion_of_specialization
  have hk : k = 0 := by omega
  subst hk
  rw [gauge_eq_exp_sq_dist] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [exists_subobject_with_dyadic_bound] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem generic_fiber_relations_perm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Com_101 D u) (σ : Perm (Fin 4)) : Com_101 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_two_bounds {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) : S.wei_121 2 < 1 ∧ eta_100 (S.wei_121 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have eva_108 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.wei_121 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, negative_of_coordinate_sum_zero ((Valuation.ne_zero_iff _).mpr eva_108) h0 (S.sum_compl_eq_zero_1 2)⟩

theorem direction_weight_lt_one {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply lto_106 one_ne_zero
  rw [S.size, bounded_ratio_multiplier_one_eq_zero]; exact (valuation_two_bounds S).2

theorem galois_level_compatibility_pow_succ (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simp [gauge_eq_exp_sq_dist]
  | succ n ih => rw [pow_succ, ih, compatible_correspondences_mul]; congr 1 <;> push_cast <;> ring

theorem sum_compl_coordinates_pow (a : Γ) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, gauge_eq_exp_sq_dist, mem_level_of_galois_compatibility]; simp [sum_109]
    · rw [zero_pow hn.ne']; simp [sum_109]
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  rw [galois_level_compatibility_pow_succ, mem_level_of_galois_compatibility, mem_level_of_galois_compatibility]; ring

theorem directional_valuation_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DirectionalValuationData 2 K F D) (X : F) (hlo_118 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ≠ 0)
    (h_loc_24386 : S.wei_121 X = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u)
    (hcont : ∀ d, eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u))
    (hdom : ∀ d, S.w d X ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) :
    Sub u S ∧ (Flat u S → ∀ d, sum_109 (S.w d X) = 0) := by
  have hX : X ≠ 0 := by rintro rfl; rw [map_zero] at h_loc_24386; exact hlo_118 h_loc_24386.symm
  have h_mem_1673 : ∀ d, S.w d X ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hX
  have exists_bounded_automorphy_factor_1 : ∀ d, finsum_over_fiber_eq_base_add_ite u S d ≤ sum_109 (S.w d X) := by
    intro d
    have h_loc_13445 : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u ≠ 0 := fun h => h_mem_1673 d (le_zero_iff.mp (h ▸ hdom d))
    exact order_antitone_of_equal_weight_1 (h_mem_1673 d) h_loc_13445 (hdom d) (by rw [S.size, h_loc_24386, hcont])
  refine ⟨⟨fun d => sum_109 (S.w d X), S.fin X, exists_bounded_automorphy_factor_1, (S.sum X).le⟩, fun hfl d => ?_⟩
  have hnn : ∀ d, 0 ≤ sum_109 (S.w d X) := fun d => (hfl d) ▸ exists_bounded_automorphy_factor_1 d
  by_contra eva_108
  have hs := S.sum X
  rw [finsum_eq_sum _ (S.fin X)] at hs
  have hm : d ∈ (S.fin X).toFinset := by simpa using eva_108
  exact eva_108 ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hm)

theorem valuation_lt_of_weight_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : DirectionalValuationData p K F D) (d : S.Dir) (g h : F) (hgh : S.wei_121 g < S.wei_121 h) :
    S.w d g < S.w d h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero] at hgh; exact absurd hgh (not_lt_zero (a := S.wei_121 g))
  have h_le_545 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]; exact zero_lt_iff.mpr h_le_545
  have hg0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have log_height_linear_family : S.wei_121 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hlt : eta_100 (S.wei_121 g) < eta_100 (S.wei_121 h) := by
    obtain ⟨x, k, hx⟩ := mem_adjoin_root_of_map _ hg0
    obtain ⟨y, j, hy⟩ := mem_adjoin_root_of_map _ log_height_linear_family
    have hk := S.sum_compl_eq_zero_1 g
    have hj := S.sum_compl_eq_zero_1 h
    rw [hx, mem_level_of_galois_compatibility] at hk
    rw [hy, mem_level_of_galois_compatibility] at hj
    rw [hx, hy] at hgh
    rw [hx, hy, lex_real_part_of_pair, lex_real_part_of_pair]
    by_contra hc
    rw [not_lt] at hc
    refine not_le.mpr hgh ((exists_subobject_with_dyadic_bound y x j k).mpr ?_)
    rcases hc.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  apply lto_106 h_le_545
  rw [S.size, S.size]; exact hlt

theorem div_lt_div_right_1 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a / c < b / c := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  have h2 := mul_le_mul_left h' c
  rwa [div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc] at h2

theorem lt_of_div_lt_div_right {a b c : Γ} (h : a / c < b / c) : a < b := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left h' c⁻¹

theorem max_entry_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Com_101 D u) (w : Valuation F Γ) :
    n746359 w u ≠ 0 := by
  intro h0
  have h1 : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  rw [h0] at h1
  exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_zero_iff.mp h1)

theorem local_finite_index_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (hF0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hF : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (hnn : o153732 D S.wei_121 u < f670928 D S.wei_121 u) :
    ∀ d, arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u = strict_valuation_product_bounds D (S.w d) (S.δ d) u ∧ o153732 D (S.w d) u < f670928 D (S.w d) u ∧
      (SquareCornerBounds D S.wei_121 u → SquareCornerBounds D (S.w d) u) := by
  intro d
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D S.wei_121 u c.1 c.2)
  have h_lt_475 : w_arith.LevelSeven_1.f670928 D S.wei_121 u = w_arith.LevelSeven_1.pp D S.wei_121 u c.1 c.2 := hc
  have homogeneous_component_mem_move : ∀ i j, w_arith.LevelSeven_1.pp D S.wei_121 u i j < w_arith.LevelSeven_1.pp D S.wei_121 u c.1 c.2 →
      w_arith.LevelSeven_1.pp D (S.w d) u i j < w_arith.LevelSeven_1.f670928 D (S.w d) u := by
    intro i j h
    unfold w_arith.LevelSeven_1.pp at h
    have h1 := valuation_lt_of_weight_lt S d _ _ (lt_of_div_lt_div_right h)
    have h2 : w_arith.LevelSeven_1.pp D (S.w d) u c.1 c.2 ≤ w_arith.LevelSeven_1.f670928 D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ c)
    refine lt_of_lt_of_le ?_ h2
    unfold w_arith.LevelSeven_1.pp
    exact div_lt_div_right_1 (pow_ne_zero _ (max_entry_ne_zero hu _)) h1
  have h_loc_23304 : w_arith.LevelSeven_1.o153732 D (S.w d) u < w_arith.LevelSeven_1.f670928 D (S.w d) u := by
    have h0 := hnn
    unfold w_arith.LevelSeven_1.o153732 at h0 ⊢
    rw [h_lt_475, max_lt_iff] at h0
    exact max_lt (homogeneous_component_mem_move 0 1 h0.1) (homogeneous_component_mem_move 2 3 h0.2)
  refine ⟨(hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) (direction_weight_lt_one S d) (S.ap d) (hF d)).2.2 h_loc_23304,
    h_loc_23304, fun hN => ⟨h_loc_23304, valuation_lt_of_weight_lt S d _ _ hN.2.1, valuation_lt_of_weight_lt S d _ _ hN.2.2⟩⟩

theorem local_fiber_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (hF0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hF : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (hei_109 : wit_100 D S.wei_121 S.δ0 q0 u) (hnn : o153732 D S.wei_121 u < f670928 D S.wei_121 u) (hN : ¬ SquareCornerBounds D S.wei_121 u) :
    max (S.wei_121 (u 0)) (S.wei_121 (u 1)) < n746359 S.wei_121 u ∨ max (S.wei_121 (u 2)) (S.wei_121 (u 3)) < n746359 S.wei_121 u := by
  have hT := hL.2.2.2.2.2 K F D u hu S.wei_121 S.δ0 q0 (valuation_two_bounds S).1 S.mul_vec_projection hF0 hei_109 hnn
  have aev_102 : scaled_from_cols_weight_le S.wei_121 u < 1 := (hT.2.1 hN).1
  have hA : 0 < n746359 S.wei_121 u := by
    have h0 : 0 < S.wei_121 (u 0) := zero_lt_iff.mpr ((Valuation.ne_zero_iff S.wei_121).mpr (hu.ne 0))
    exact lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ 0))
  unfold scaled_from_cols_weight_le at aev_102
  rw [div_lt_one₀ hA] at aev_102
  exact min_lt_iff.mp aev_102

theorem inv_mk_1 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [compatible_correspondences_mul, gauge_eq_exp_sq_dist]; congr 1 <;> ring

theorem order_mul_eq_zero_2 {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) : sum_109 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [sum_109]
  rcases eq_or_ne b 0 with rfl | analytic_polynomial_condition_of_special_linear
  · simp [sum_109]
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha0
  obtain ⟨y, j, rfl⟩ := mem_adjoin_root_of_map b analytic_polynomial_condition_of_special_linear
  rw [mem_level_of_galois_compatibility] at ha hb; rw [compatible_correspondences_mul, mem_level_of_galois_compatibility]; omega

theorem order_inv_eq_zero {a : Γ} (ha : sum_109 a = 0) : sum_109 a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [sum_109]
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha0
  rw [mem_level_of_galois_compatibility] at ha; rw [inv_mk_1, mem_level_of_galois_compatibility]; omega

theorem order_div_eq_zero_1 {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) : sum_109 (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact order_mul_eq_zero_2 ha (order_inv_eq_zero hb)

theorem order_pow_eq_zero_of_order_eq_zero {a : Γ} (ha : sum_109 a = 0) (n : ℕ) : sum_109 (a ^ n) = 0 := by
  rw [sum_compl_coordinates_pow, ha, mul_zero]

theorem sum_compl_coordinates_max_of_eq_zero {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) : sum_109 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem order_min_eq_zero_2 {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) : sum_109 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem order_finset_sup_eq_zero_1 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i ∈ s, sum_109 (f i) = 0) :
    sum_109 (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun a => sum_109 a = 0) ?_ ?_ hf
  · show sum_109 ⊥ = 0
    rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le]; simp [sum_109]
  · intro a ha b hb
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h]; exact hb
    · rw [sup_eq_left.mpr h]; exact ha

theorem log_coord_inv {a : Γ} (ha : a ≠ 0) : eta_100 a⁻¹ = -eta_100 a := by
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  rw [inv_mk_1, lex_real_part_of_pair, lex_real_part_of_pair]

theorem ratio_multiplier_div_eq_sub {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a / b) = eta_100 a - eta_100 b := by
  rw [div_eq_mul_inv, val_131 ha (inv_ne_zero hb), log_coord_inv hb]; ring

theorem strict_mono_real_coordinate {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : sum_109 a = sum_109 b)
    (h : a < b) : eta_100 a < eta_100 b := by
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  obtain ⟨y, j, rfl⟩ := mem_adjoin_root_of_map b hb
  rw [mem_level_of_galois_compatibility, mem_level_of_galois_compatibility] at ho; simp only [lex_real_part_of_pair]
  have hkj : k = j := by omega
  subst hkj
  by_contra hc; replace hc := not_lt.mp hc
  refine absurd h (not_lt.mpr ((exists_subobject_with_dyadic_bound _ _ _ _).mpr ?_))
  rcases hc.lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', le_refl _⟩

theorem paired_values_eq_of_cancellation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (hN : SquareCornerBounds D w u) :
    w (u 0) = w (u 1) ∧ w (u 2) = w (u 3) ∧ (n746359 w u = w (u 1) ∨ n746359 w u = w (u 3)) ∧
      w (u 1) ≤ n746359 w u ∧ w (u 3) ≤ n746359 w u ∧ scaled_from_cols_weight_le w u = w (u 1) * w (u 3) / n746359 w u ^ 2 := by
  have h1 := hN.2.1
  have h3 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have e0 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : w (u 2) = w (u 3) := by
    have : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hs
    rw [this, Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hA : n746359 w u = w (u 1) ∨ n746359 w u = w (u 3) := by
    unfold n746359; rw [hk]; fin_cases k
    · exact Or.inl e0
    · exact Or.inl rfl
    · exact Or.inr e2
    · exact Or.inr rfl
  refine ⟨e0, e2, hA, hle 1, hle 3, ?_⟩
  have h_le_6153 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hlo_156 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have l1 := hle 1
  have exi_119 := hle 3
  unfold scaled_from_cols_weight_le; rw [e0, e2, max_self, max_self]
  rcases hA with hA | hA <;> rw [hA, pow_two] <;> rw [hA] at l1 exi_119
  · rw [min_eq_right exi_119, mul_comm (w (u 1)) (w (u 3)), mul_div_mul_right _ _ hlo_156]
  · rw [min_eq_left l1, mul_div_mul_right _ _ h_le_6153]

theorem entry_product_le_height {F : Type} [Field F] (u : Fin 4 → F) (w : Valuation F Γ) :
    w (u 1) * w (u 3) / n746359 w u ^ 2 ≤ scaled_from_cols_weight_le w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  rcases eq_or_ne (n746359 w u) 0 with h0 | h0
  · rw [h0]; simp
  have hp : 0 < n746359 w u := zero_lt_iff.mpr h0
  unfold scaled_from_cols_weight_le
  rw [pow_two, ← div_mul_div_comm]
  have h1 : w (u 1) / n746359 w u ≤ 1 := (div_le_one₀ hp).mpr (hle 1)
  have h3 : w (u 3) / n746359 w u ≤ 1 := (div_le_one₀ hp).mpr (hle 3)
  rcases le_total (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with h | h
  · rw [min_eq_left h]
    calc w (u 1) / n746359 w u * (w (u 3) / n746359 w u) ≤ w (u 1) / n746359 w u := mul_le_of_le_one_right' h3
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le
  · rw [min_eq_right h]
    calc w (u 1) / n746359 w u * (w (u 3) / n746359 w u) ≤ w (u 3) / n746359 w u := mul_le_of_le_one_left' h1
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le

theorem scaled_product_invariant {a b c n : Γ} (hn : n ≠ 0) :
    (a / n ^ 2 * (b / n ^ 2)) ^ 6 * (c * n ^ 3) ^ 8 = (a * b) ^ 6 * c ^ 8 := by
  have h : (n ^ 2 * n ^ 2) ^ 6 = n ^ 24 := by rw [← pow_add, ← pow_mul]
  have h' : (n ^ 3) ^ 8 = n ^ 24 := by rw [← pow_mul]
  rw [div_mul_div_comm, div_pow, h, mul_pow c, h', div_mul_eq_mul_div, ← mul_assoc,
    mul_div_assoc, div_self (pow_ne_zero _ hn), mul_one]

theorem delta_change_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ δ' : F → F)
    (φ : F) (h2 : (2 : F) ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) :
    w (distinguished_field_element_5 D δ' u - distinguished_field_element_5 D δ u) ≤ max (w ((u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D (u 1 / u 3)))
      (w ((u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3))) := by
  obtain ⟨g, hgd⟩ : ∃ g, g = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨h, h_le_545⟩ : ∃ h, h = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = (u 0 + u 1) / (u 1 * u 3) := ⟨_, rfl⟩
  have hg : g ≠ 0 := hgd ▸ div_ne_zero (hu.ne 1) (hu.ne 3)
  have hh : h ≠ 0 := h_le_545 ▸ div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have e1 : ∀ δ₁ : F → F, distinguished_field_element_5 D δ₁ u = c * ((δ₁ g * D h - δ₁ h * D g) / (g * h) / 2) := by
    intro δ₁; simp only [distinguished_field_element_5, sec_103, symbol]; rw [← hgd, ← h_le_545, hcd]; ring
  have key : distinguished_field_element_5 D δ' u - distinguished_field_element_5 D δ u =
      c * ((δ' g - δ g - φ * D g) / (2 * g)) * exists_integral_adjoint_separator D h -
        c * ((δ' h - δ h - φ * D h) / (2 * h)) * exists_integral_adjoint_separator D g := by
    rw [e1, e1]; unfold exists_integral_adjoint_separator; field_simp; ring
  have hq : ∀ z, z ≠ 0 → w ((δ' z - δ z - φ * D z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul]
    exact (div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2)
      ((Valuation.ne_zero_iff _).mpr hz)))).mpr (hc z)
  rw [key, ← hgd, ← h_le_545, ← hcd]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (le_max_right _ _)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq h hh)).trans (le_max_left _ _)

theorem square_corner_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ : F → F)
    (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0) (hN : SquareCornerBounds D w u)
    (hT : (scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * valuation_threshold_1 D w δ u ^ 8 ≠ 0)
    (hjs : valuation_threshold_1 D w δ u < scaled_from_cols_weight_le w u * f670928 D w u)
    (hR : (f670928 D w u * o153732 D w u) ^ 7 < (scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * valuation_threshold_1 D w δ u ^ 8)
    (mem_base_of_mem_dvr_localizations : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7 <
      (scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * valuation_threshold_1 D w δ u ^ 8) :
    w ((u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D (u 1 / u 3)) < w (distinguished_field_element_5 D δ u) ∧
      w ((u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) < w (distinguished_field_element_5 D δ u) := by
  obtain ⟨e0, e2, hA, h_le_5147, h_le_4774, aev_102⟩ := paired_values_eq_of_cancellation u hu w hN
  have hb1 := hN.2.1
  have h_mem_2364 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have nz : ∀ g : F, g ≠ 0 → w g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hx := nz _ (hu.ne 1)
  have hy := nz _ (hu.ne 3)
  have hb := nz _ (hu.off 0 1 (by decide))
  have h_loc_25007 : n746359 w u ≠ 0 := by rcases hA with h | h <;> rw [h] <;> assumption
  have h_loc_1307 : scaled_from_cols_weight_le w u * f670928 D w u ≠ 0 := ne_zero_pow (by norm_num) (left_ne_zero_of_mul hT)
  have hne_108 : scaled_from_cols_weight_le w u ≠ 0 := left_ne_zero_of_mul h_loc_1307
  have h_lt_475 : f670928 D w u ≠ 0 := right_ne_zero_of_mul h_loc_1307
  have h_ne_zero_1034 : valuation_threshold_1 D w δ u ≠ 0 := ne_zero_pow (by norm_num) (right_ne_zero_of_mul hT)
  have h_loc_22763 : valuation_threshold_1 D w δ u = w ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7) * n746359 w u ^ 3 := by
    simp only [w_arith.LevelSeven_1.valuation_threshold_1, hN, ↓reduceIte]
  have blo_104 : w (distinguished_field_element_5 D δ u) ≠ 0 := by
    intro h0; apply h_ne_zero_1034; rw [h_loc_22763, map_mul, map_pow, h0]; simp
  have height_bound_prod : w (∏ i, u i) = w (u 1) ^ 2 * w (u 3) ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, e0, e2, pow_two, pow_two]; ac_rfl
  have eventually_rank_ge : eta_100 (scaled_from_cols_weight_le w u) = eta_100 (w (u 1)) + eta_100 (w (u 3)) - 2 * eta_100 (n746359 w u) := by
    rw [aev_102, ratio_multiplier_div_eq_sub (mul_ne_zero hx hy) (pow_ne_zero _ h_loc_25007), val_131 hx hy,
      matrix_bounds_of_pow h_loc_25007]; push_cast; ring
  have h_loc_21676 : eta_100 (valuation_threshold_1 D w δ u) = 2 * eta_100 (w (u 1)) + 2 * eta_100 (w (u 3)) +
      7 * eta_100 (w (distinguished_field_element_5 D δ u)) + 3 * eta_100 (n746359 w u) := by
    rw [h_loc_22763, map_mul, height_bound_prod, map_pow,
      val_131 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ blo_104))
        (pow_ne_zero _ h_loc_25007),
      val_131 (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ blo_104),
      val_131 (pow_ne_zero _ hx) (pow_ne_zero _ hy), matrix_bounds_of_pow hx, matrix_bounds_of_pow hy, matrix_bounds_of_pow blo_104, matrix_bounds_of_pow h_loc_25007]
    push_cast; ring
  have h_le_7708 : eta_100 ((scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * valuation_threshold_1 D w δ u ^ 8) =
      6 * eta_100 (scaled_from_cols_weight_le w u) + 6 * eta_100 (f670928 D w u) + 8 * eta_100 (valuation_threshold_1 D w δ u) := by
    rw [val_131 (pow_ne_zero _ h_loc_1307) (pow_ne_zero _ h_ne_zero_1034), matrix_bounds_of_pow h_loc_1307, matrix_bounds_of_pow h_ne_zero_1034,
      val_131 hne_108 h_lt_475]; push_cast; ring
  have h_le_5491 : eta_100 (valuation_threshold_1 D w δ u) ≤ eta_100 (scaled_from_cols_weight_le w u) + eta_100 (f670928 D w u) := by
    rw [← val_131 hne_108 h_lt_475]; exact log_multiplier_growth_bound h_ne_zero_1034 h_loc_1307 hjs.le
  have h_loc_1565 : eta_100 (w (u 0 + u 1)) < eta_100 (w (u 1)) :=
    strict_mono_real_coordinate hb hx (by rw [finite_criterion_of_specialization, finite_criterion_of_specialization]) hb1
  have h_lt_391 : eta_100 (w (u 0 + u 1)) < eta_100 (w (u 3)) :=
    strict_mono_real_coordinate hb hy (by rw [finite_criterion_of_specialization, finite_criterion_of_specialization]) h_mem_2364
  have h_loc_10252 : eta_100 (n746359 w u) = eta_100 (w (u 1)) ∨ eta_100 (n746359 w u) = eta_100 (w (u 3)) := by
    rcases hA with h | h <;> rw [h] <;> simp
  have h_le_5852 : eta_100 (w (u 1)) ≤ eta_100 (n746359 w u) := log_multiplier_growth_bound hx h_loc_25007 h_le_5147
  have h_le_3411 : eta_100 (w (u 3)) ≤ eta_100 (n746359 w u) := log_multiplier_growth_bound hy h_loc_25007 h_le_4774
  have hilbert_function_bounds : w ((u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D (u 1 / u 3)) < w (distinguished_field_element_5 D δ u) := by
    by_contra hc; replace hc := not_lt.mp hc
    have ho : w (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := by
      intro h0; apply blo_104; rw [map_mul, h0, mul_zero] at hc; exact le_zero_iff.mp hc
    have hpp : pp D w u 1 3 ≤ f670928 D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have h_loc_7329 : w (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7) ≠ 0 := by
      rw [map_mul, map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero hx hy) (pow_ne_zero _ ho)
    have h_loc_13527 : eta_100 (pp D w u 1 3) = eta_100 (w (u 1)) + eta_100 (w (u 3)) +
        7 * eta_100 (w (exists_integral_adjoint_separator D (u 1 / u 3))) - 2 * eta_100 (n746359 w u) := by
      unfold pp
      rw [ratio_multiplier_div_eq_sub h_loc_7329 (pow_ne_zero _ h_loc_25007), map_mul, map_mul, map_pow,
        val_131 (mul_ne_zero hx hy) (pow_ne_zero _ ho), val_131 hx hy, matrix_bounds_of_pow ho, matrix_bounds_of_pow h_loc_25007]
      push_cast; ring
    have l1 := log_multiplier_growth_bound (by unfold pp; exact div_ne_zero h_loc_7329 (pow_ne_zero _ h_loc_25007)) h_lt_475 hpp
    have hM : w ((u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := by
      rw [map_mul, Valuation.map_div, map_mul]
      exact mul_ne_zero (div_ne_zero hb (mul_ne_zero hx hy)) ho
    have exists_uniform_length_of_degree_growth : eta_100 (w ((u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D (u 1 / u 3))) =
        eta_100 (w (u 0 + u 1)) - eta_100 (w (u 1)) - eta_100 (w (u 3)) + eta_100 (w (exists_integral_adjoint_separator D (u 1 / u 3))) := by
      rw [map_mul, Valuation.map_div, map_mul, val_131 (div_ne_zero hb (mul_ne_zero hx hy)) ho,
        ratio_multiplier_div_eq_sub hb (mul_ne_zero hx hy), val_131 hx hy]; ring
    have exists_square_decomposition_of_quartic := log_multiplier_growth_bound blo_104 hM hc
    have exc_101 : (w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb h_loc_25007)) (pow_ne_zero _ h_lt_475))
        (pow_ne_zero _ hne_108)
    have valuation_eval_var_lt_one : eta_100 (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7) =
        7 * (7 * (eta_100 (w (u 0 + u 1)) - eta_100 (n746359 w u)) + 2 * eta_100 (f670928 D w u) - 5 * eta_100 (scaled_from_cols_weight_le w u)) := by
      rw [matrix_bounds_of_pow exc_101, ratio_multiplier_div_eq_sub (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb h_loc_25007))
        (pow_ne_zero _ h_lt_475)) (pow_ne_zero _ hne_108),
        val_131 (pow_ne_zero _ (div_ne_zero hb h_loc_25007)) (pow_ne_zero _ h_lt_475),
        matrix_bounds_of_pow (div_ne_zero hb h_loc_25007), matrix_bounds_of_pow h_lt_475, matrix_bounds_of_pow hne_108, ratio_multiplier_div_eq_sub hb h_loc_25007]
      push_cast; ring
    have hlt : (scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * valuation_threshold_1 D w δ u ^ 8 <
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7 := by
      apply lto_106 (pow_ne_zero _ exc_101)
      rw [h_le_7708, valuation_eval_var_lt_one, h_loc_21676, eventually_rank_ge]
      rw [eventually_rank_ge] at h_le_5491
      rcases h_loc_10252 with h | h <;> linarith
    exact absurd mem_base_of_mem_dvr_localizations (not_lt.mpr hlt.le)
  refine ⟨hilbert_function_bounds, ?_⟩
  by_contra hc; replace hc := not_lt.mp hc
  have h3 := hu.ne 3
  have h1 := hu.ne 1
  have hei_103 := hu.off 0 1 (by decide)
  have h_loc_17854 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    rw [show (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 by field_simp; linear_combination hs]
    rw [map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_lt_569 : D ((u 0 + u 1) / u 3) =
      D (u 1 / u 3) * (u 0 / u 1 + 1) + u 1 / u 3 * D (u 0 / u 1) := by
    rw [show (u 0 + u 1) / u 3 = u 1 / u 3 * (u 0 / u 1 + 1) by field_simp]
    rw [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul]; ring
  have h_loc_18848 : (u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) = -(D (u 2 / u 3) / u 1) := by
    unfold exists_integral_adjoint_separator; rw [h_loc_17854]; field_simp
  have h_loc_23089 : (u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D (u 1 / u 3) + D (u 0 / u 1) / u 3 := by
    unfold exists_integral_adjoint_separator; rw [h_lt_569]; field_simp
  have hM3 : w ((u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) ≤
      w (D (u 0 / u 1) / u 3) := by
    have hle := Valuation.map_add w ((u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D (u 1 / u 3))
      (D (u 0 / u 1) / u 3)
    rw [← h_loc_23089] at hle
    rcases max_choice (w ((u 0 + u 1) / (u 1 * u 3) * exists_integral_adjoint_separator D (u 1 / u 3)))
      (w (D (u 0 / u 1) / u 3)) with h | h
    · rw [h] at hle; exact absurd (lt_of_lt_of_le hilbert_function_bounds (hc.trans hle)) (lt_irrefl _)
    · rwa [h] at hle
  have hc3 := hc.trans hM3
  rw [h_loc_18848, Valuation.map_neg, Valuation.map_div] at hc
  rw [Valuation.map_div] at hc3
  have h_loc_7721 : w (D (u 2 / u 3)) ≠ 0 := by
    intro h0; apply blo_104; rw [h0, zero_div] at hc; exact le_zero_iff.mp hc
  have h_ne_168 : w (D (u 0 / u 1)) ≠ 0 := by
    intro h0; apply blo_104; rw [h0, zero_div] at hc3; exact le_zero_iff.mp hc3
  have h_ne_zero_217 : w (exists_integral_adjoint_separator D (u 0 / u 1)) = w (D (u 0 / u 1)) := by
    unfold exists_integral_adjoint_separator; rw [Valuation.map_div, Valuation.map_div, e0, div_self hx, div_one]
  have h_le_3729 : w (exists_integral_adjoint_separator D (u 2 / u 3)) = w (D (u 2 / u 3)) := by
    unfold exists_integral_adjoint_separator; rw [Valuation.map_div, Valuation.map_div, e2, div_self hy, div_one]
  have h_loc_15894 : w (u 0 * u 1 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7) = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, h_ne_zero_217, e0, pow_two]
  have h_le_1145 : w (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7) = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, h_le_3729, e2, pow_two]
  have prime_value_eq_inv : pp D w u 0 1 = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 / n746359 w u ^ 2 := by
    unfold pp; rw [h_loc_15894]
  have h_le_8510 : pp D w u 2 3 = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 / n746359 w u ^ 2 := by
    unfold pp; rw [h_le_1145]
  have h_ne_zero_601 : pp D w u 0 1 ≠ 0 := by
    rw [prime_value_eq_inv]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ h_ne_168))
      (pow_ne_zero _ h_loc_25007)
  have h_ne_zero_324 : pp D w u 2 3 ≠ 0 := by
    rw [h_le_8510]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ h_loc_7721))
      (pow_ne_zero _ h_loc_25007)
  have h_loc_2351 : eta_100 (pp D w u 0 1) =
      2 * eta_100 (w (u 1)) + 7 * eta_100 (w (D (u 0 / u 1))) - 2 * eta_100 (n746359 w u) := by
    rw [prime_value_eq_inv, ratio_multiplier_div_eq_sub (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ h_ne_168))
      (pow_ne_zero _ h_loc_25007), val_131 (pow_ne_zero _ hx) (pow_ne_zero _ h_ne_168), matrix_bounds_of_pow hx,
      matrix_bounds_of_pow h_ne_168, matrix_bounds_of_pow h_loc_25007]; push_cast; ring
  have h_loc_6725 : eta_100 (pp D w u 2 3) =
      2 * eta_100 (w (u 3)) + 7 * eta_100 (w (D (u 2 / u 3))) - 2 * eta_100 (n746359 w u) := by
    rw [h_le_8510, ratio_multiplier_div_eq_sub (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ h_loc_7721))
      (pow_ne_zero _ h_loc_25007), val_131 (pow_ne_zero _ hy) (pow_ne_zero _ h_loc_7721), matrix_bounds_of_pow hy,
      matrix_bounds_of_pow h_loc_7721, matrix_bounds_of_pow h_loc_25007]; push_cast; ring
  have h_le_186 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have h_le_2162 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have h_loc_4778 : o153732 D w u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_601) h_le_186)
  have h_loc_13269 := log_multiplier_growth_bound h_ne_zero_601 h_loc_4778 h_le_186
  have h_loc_4682 := log_multiplier_growth_bound h_ne_zero_324 h_loc_4778 h_le_2162
  have lc := log_multiplier_growth_bound blo_104 (div_ne_zero h_loc_7721 hx) hc
  have h_loc_6321 := log_multiplier_growth_bound blo_104 (div_ne_zero h_ne_168 hy) hc3
  rw [ratio_multiplier_div_eq_sub h_loc_7721 hx] at lc
  rw [ratio_multiplier_div_eq_sub h_ne_168 hy] at h_loc_6321
  have hlo_118 : f670928 D w u * o153732 D w u ≠ 0 := mul_ne_zero h_lt_475 h_loc_4778
  have lR : eta_100 ((f670928 D w u * o153732 D w u) ^ 7) = 7 * (eta_100 (f670928 D w u) + eta_100 (o153732 D w u)) := by
    rw [matrix_bounds_of_pow hlo_118, val_131 h_lt_475 h_loc_4778]; push_cast; ring
  have h_loc_23104 : sum_109 (n746359 w u) = 0 := order_finset_sup_eq_zero_1 _ _ (fun i _ => finite_criterion_of_specialization _)
  have h_loc_9985 : ∀ i j, sum_109 (pp D w u i j) = 0 := fun i j =>
    order_div_eq_zero_1 (finite_criterion_of_specialization _) (order_pow_eq_zero_of_order_eq_zero h_loc_23104 2)
  have h_loc_16849 : sum_109 (f670928 D w u) = 0 := order_finset_sup_eq_zero_1 _ _ (fun c _ => h_loc_9985 c.1 c.2)
  have h_loc_7633 : sum_109 (o153732 D w u) = 0 := sum_compl_coordinates_max_of_eq_zero (h_loc_9985 0 1) (h_loc_9985 2 3)
  have h_loc_22496 : sum_109 (scaled_from_cols_weight_le w u) = 0 := order_div_eq_zero_1 (order_min_eq_zero_2
    (sum_compl_coordinates_max_of_eq_zero (finite_criterion_of_specialization _) (finite_criterion_of_specialization _)) (sum_compl_coordinates_max_of_eq_zero (finite_criterion_of_specialization _) (finite_criterion_of_specialization _))) h_loc_23104
  have h_loc_14225 : sum_109 (valuation_threshold_1 D w δ u) = 0 := by
    rw [h_loc_22763]; exact order_mul_eq_zero_2 (finite_criterion_of_specialization _) (order_pow_eq_zero_of_order_eq_zero h_loc_23104 3)
  have hlt := strict_mono_real_coordinate (pow_ne_zero _ hlo_118) hT
    (by rw [order_pow_eq_zero_of_order_eq_zero (order_mul_eq_zero_2 h_loc_16849 h_loc_7633),
      order_mul_eq_zero_2 (order_pow_eq_zero_of_order_eq_zero (order_mul_eq_zero_2 h_loc_22496 h_loc_16849) 6)
        (order_pow_eq_zero_of_order_eq_zero h_loc_14225 8)]) hR
  rw [lR, h_le_7708] at hlt
  rw [eventually_rank_ge] at h_le_5491
  have h_loc_20578 : eta_100 (w (u 1)) + eta_100 (w (u 3)) - 2 * eta_100 (n746359 w u) ≤ 0 := by linarith
  have hjn : eta_100 (valuation_threshold_1 D w δ u) ≤ eta_100 (o153732 D w u) := by
    rw [h_loc_21676]; rcases h_loc_10252 with h | h <;> linarith
  rw [eventually_rank_ge] at hlt
  nlinarith

theorem local_fiber_comparison (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (hF0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hF : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (hei_109 : wit_100 D S.wei_121 S.δ0 q0 u) (hnn : o153732 D S.wei_121 u < f670928 D S.wei_121 u) (hN : SquareCornerBounds D S.wei_121 u) :
    ∃ X : F, S.wei_121 X = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ∧ ∀ d, S.w d X ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
  have h_lt_933 : S.wei_121 2 < 1 := (valuation_two_bounds S).1
  obtain ⟨h_loc_4634, hjs, hR, mem_base_of_mem_dvr_localizations⟩ :=
    (hL.2.2.2.2.2 K F D u hu S.wei_121 S.δ0 q0 h_lt_933 S.mul_vec_projection hF0 hei_109 hnn).2.2 hN
  have hlo_118 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ≠ 0 := (hL.2.1 K F D u hu S.wei_121 S.δ0 q0 h_lt_933 S.mul_vec_projection hF0).1
  rw [h_loc_4634] at hlo_118 hR mem_base_of_mem_dvr_localizations
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := square_corner_product_bound u hu S.wei_121 S.δ0 S.sum_compl_eq_zero_1 hN hlo_118 hjs hR mem_base_of_mem_dvr_localizations
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.wei_121 u c.1 c.2)
  have hep : f670928 D S.wei_121 u = pp D S.wei_121 u c.1 c.2 := hc
  have h_loc_25007 : ∀ w : Valuation F Γ, n746359 w u ≠ 0 := fun w h0 =>
    (Valuation.ne_zero_iff w).mpr (hu.ne 0)
      (le_zero_iff.mp (h0 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  refine ⟨(u 1 * u 3 * (u c.1 * u c.2 * exists_integral_adjoint_separator D (u c.1 / u c.2) ^ 7)) ^ 6 *
    ((∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7) ^ 8, ?_, fun d => ?_⟩
  · rw [h_loc_4634]
    obtain ⟨-, -, -, -, -, aev_102⟩ := paired_values_eq_of_cancellation u hu S.wei_121 hN
    have h_loc_22763 : valuation_threshold_1 D S.wei_121 S.δ0 u =
        S.wei_121 ((∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7) * n746359 S.wei_121 u ^ 3 := by
      simp only [w_arith.LevelSeven_1.valuation_threshold_1, hN, ↓reduceIte]
    rw [aev_102, hep, h_loc_22763]
    unfold pp
    rw [scaled_product_invariant (h_loc_25007 _)]
    simp only [map_mul, map_pow]
  · obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : (2 : F) ≠ 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    have h_loc_19419 := delta_change_estimate u hu S.wei_121 S.δ0 (S.δ d) φ h2
      (fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this)
    have h_loc_6654 : S.wei_121 (distinguished_field_element_5 D (S.δ d) u - distinguished_field_element_5 D S.δ0 u) < S.wei_121 (distinguished_field_element_5 D S.δ0 u) :=
      lt_of_le_of_lt h_loc_19419 (max_lt hs1 det_eq_weight_two_minor)
    have h_loc_16021 : S.wei_121 (distinguished_field_element_5 D S.δ0 u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_loc_6654)
    have h_ne_zero_367 : S.w d (distinguished_field_element_5 D S.δ0 u) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((Valuation.ne_zero_iff _).mp h_loc_16021)
    have h_lt_486 : S.w d (distinguished_field_element_5 D (S.δ d) u - distinguished_field_element_5 D S.δ0 u) < S.w d (distinguished_field_element_5 D S.δ0 u) := by
      rcases eq_or_ne (distinguished_field_element_5 D (S.δ d) u - distinguished_field_element_5 D S.δ0 u) 0 with h | h
      · rw [h, map_zero]; exact zero_lt_iff.mpr h_ne_zero_367
      apply lto_106 h_ne_zero_367
      rw [S.size, S.size]
      exact strict_mono_real_coordinate ((Valuation.ne_zero_iff _).mpr h) h_loc_16021
        (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h_loc_6654
    have h_loc_15262 : S.w d (distinguished_field_element_5 D (S.δ d) u) = S.w d (distinguished_field_element_5 D S.δ0 u) := by
      have : distinguished_field_element_5 D (S.δ d) u = distinguished_field_element_5 D S.δ0 u + (distinguished_field_element_5 D (S.δ d) u - distinguished_field_element_5 D S.δ0 u) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ h_lt_486]
    obtain ⟨h_loc_13445, -, h_loc_1758⟩ := local_finite_index_bound hL u hu S q0 q hB hF0 hF hnn d
    have h_loc_22763 : valuation_threshold_1 D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * distinguished_field_element_5 D (S.δ d) u ^ 7) * n746359 (S.w d) u ^ 3 := by
      simp only [w_arith.LevelSeven_1.valuation_threshold_1, h_loc_1758 hN, ↓reduceIte]
    rw [h_loc_13445]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [h_loc_22763]
    calc S.w d ((u 1 * u 3 * (u c.1 * u c.2 * exists_integral_adjoint_separator D (u c.1 / u c.2) ^ 7)) ^ 6 *
          ((∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7) ^ 8)
        = (S.w d (u 1) * S.w d (u 3) / n746359 (S.w d) u ^ 2 * pp D (S.w d) u c.1 c.2) ^ 6 *
          (S.w d ((∏ i, u i) * distinguished_field_element_5 D (S.δ d) u ^ 7) * n746359 (S.w d) u ^ 3) ^ 8 := by
          unfold pp
          rw [scaled_product_invariant (h_loc_25007 _)]
          simp only [map_mul, map_pow, h_loc_15262]
      _ ≤ (scaled_from_cols_weight_le (S.w d) u * f670928 D (S.w d) u) ^ 6 *
          (S.w d ((∏ i, u i) * distinguished_field_element_5 D (S.δ d) u ^ 7) * n746359 (S.w d) u ^ 3) ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (entry_product_le_height u (S.w d))
            (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
              (Finset.mem_univ c))) 6) le_rfl

theorem valuation_eq_on_constants {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DirectionalValuationData p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.wei_121 (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with h | h
  · rw [h, map_zero, map_zero]
  obtain ⟨x, k, hx⟩ := mem_adjoin_root_of_map _ ((Valuation.ne_zero_iff (S.w d)).mpr h)
  obtain ⟨y, j, hy⟩ := mem_adjoin_root_of_map _ ((Valuation.ne_zero_iff S.wei_121).mpr h)
  have h1 := S.const d c
  have h2 := S.sum_compl_eq_zero_1 (algebraMap K F c)
  have h3 := S.size d (algebraMap K F c)
  rw [hx, mem_level_of_galois_compatibility] at h1
  rw [hy, mem_level_of_galois_compatibility] at h2
  rw [hx, hy, lex_real_part_of_pair, lex_real_part_of_pair] at h3
  rw [hx, hy, h3]
  congr 1
  omega

theorem last_pair_attains_max {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (hs : ∑ i, u i = 0) (h0 : v (u 0) < n746359 v u) (h1 : v (u 1) < n746359 v u) :
    v (u 3) = n746359 v u ∧ v (u 2) = n746359 v u ∧ v (u 0 + u 1) < n746359 v u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at hs; linear_combination hs
  have hm : v (u 0 + u 1) < n746359 v u := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h0 h1)
  have hm' : v (u 2 + u 3) < n746359 v u := by rw [h23, Valuation.map_neg]; exact hm
  have hle : ∀ i, v (u i) ≤ n746359 v u := fun i =>
    Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
  have h3 : v (u 3) = n746359 v u := by
    by_contra h3
    have h_loc_24669 : v (u 3) < n746359 v u := lt_of_le_of_ne (hle 3) h3
    have h2' : v (u 2) < n746359 v u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hm' h_loc_24669)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (u i))
    have hlt : v (u k) < n746359 v u := by
      fin_cases k
      exacts [h0, h1, h2', h_loc_24669]
    exact hlt.ne hk.symm
  refine ⟨h3, ?_, hm⟩
  have e : u 2 = -u 3 + (u 2 + u 3) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h3]; exact hm'),
    Valuation.map_neg, h3]

theorem height_eq_first_pair_div_max {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (h3 : v (u 3) = n746359 v u) (hei_103 : max (v (u 0)) (v (u 1)) < n746359 v u) :
    scaled_from_cols_weight_le v u = max (v (u 0)) (v (u 1)) / n746359 v u := by
  unfold scaled_from_cols_weight_le
  rw [min_eq_left (hei_103.le.trans ((le_of_eq h3.symm).trans (le_max_right _ _)))]

theorem small_first_pair_cancellation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (u : Fin 4 → F) (hu : Com_101 D u) (i j : Fin 4)
    (h3 : v (u 3) = n746359 v u) (hei_103 : max (v (u 0)) (v (u 1)) < n746359 v u)
    (hs : v (u 0 + u 1) = max (v (u 0)) (v (u 1))) :
    v (((u 0 + u 1) * (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7)) ^ 14 / u 3 ^ 42) =
      (scaled_from_cols_weight_le v u * pp D v u i j) ^ 14 ∧
    ((v (u 0 + u 1) / n746359 v u) ^ 7 * f670928 D v u ^ 2 / scaled_from_cols_weight_le v u ^ 5) ^ 7 =
      (scaled_from_cols_weight_le v u * f670928 D v u) ^ 14 := by
  have aev_102 : scaled_from_cols_weight_le v u = v (u 0 + u 1) / n746359 v u := by rw [height_eq_first_pair_div_max v u h3 hei_103, hs]
  have hN : n746359 v u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have ha : v (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  have hx : v (u 0 + u 1) / n746359 v u ≠ 0 := div_ne_zero ha hN
  constructor
  · rw [map_div₀, map_pow, map_pow, map_mul, h3, aev_102]
    unfold pp
    rw [div_mul_div_comm, div_pow]
    have h42 : (n746359 v u * n746359 v u ^ 2) ^ 14 = n746359 v u ^ 42 := by
      rw [← pow_succ', ← pow_mul]
    rw [h42]
  · rw [aev_102]
    have h7 : (v (u 0 + u 1) / n746359 v u) ^ 7 =
        (v (u 0 + u 1) / n746359 v u) ^ 2 * (v (u 0 + u 1) / n746359 v u) ^ 5 := pow_add _ 2 5
    rw [h7, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hx), ← mul_pow, ← pow_mul]

theorem residue_ratio_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DirectionalValuationData p K F D) (d : S.Dir) (u : Fin 4 → F)
    (hu1 : u 1 ≠ 0) (c : K) (hc : S.wei_121 (u 0 / u 1 - algebraMap K F c) < 1)
    (hei_103 : S.wei_121 (u 0) = S.wei_121 (u 1)) (has_independent_restrictions : S.wei_121 (u 1) ≤ S.wei_121 (u 0 + u 1)) :
    S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = algebraMap K F c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = u 0 - a * u 1 := ⟨_, rfl⟩
  have harnack_imaginary_part : a + 1 = algebraMap K F (c + 1) := by rw [ha, map_add, map_one]
  have hp0 : 0 < S.wei_121 (u 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu1)
  have he0 : S.wei_121 e < S.wei_121 (u 1) := by
    have h : e = (u 0 / u 1 - a) * u 1 := by rw [he, sub_mul, div_mul_cancel₀ _ hu1]
    rw [h, map_mul, ha]; exact mul_lt_of_lt_one_left hp0 hc
  have hed : S.w d e < S.w d (u 1) := valuation_lt_of_weight_lt S d _ _ he0
  have ha0 : S.wei_121 a = 1 := by
    have h1 : a * u 1 = u 0 - e := by rw [he]; ring
    have h2 : S.wei_121 (a * u 1) = S.wei_121 (u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_eq hei_103.symm), hei_103]
    rw [map_mul] at h2
    exact mul_right_cancel₀ hp0.ne' (h2.trans (one_mul _).symm)
  have analytic_polynomial_condition_of_special_linear : 1 ≤ S.wei_121 (a + 1) := by
    have h1 : (a + 1) * u 1 = (u 0 + u 1) - e := by rw [he]; ring
    have h2 : S.wei_121 ((a + 1) * u 1) = S.wei_121 (u 0 + u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_le has_independent_restrictions)]
    rw [map_mul] at h2
    rw [← mul_le_mul_iff_left₀ hp0, one_mul, h2]; exact has_independent_restrictions
  have eventually_det_norm_controls_sum : S.w d a = 1 := by rw [ha, valuation_eq_on_constants S d c, ← ha, ha0]
  have noe_100 : 1 ≤ S.w d (a + 1) := by rw [harnack_imaginary_part, valuation_eq_on_constants S d, ← harnack_imaginary_part]; exact analytic_polynomial_condition_of_special_linear
  have h_ne_168 : S.w d (u 0) = S.w d (u 1) := by
    have h1 : u 0 = a * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, eventually_det_norm_controls_sum, one_mul]; exact hed),
      map_mul, eventually_det_norm_controls_sum, one_mul]
  have hsum : S.w d (u 0 + u 1) = S.w d ((a + 1) * u 1) := by
    have h1 : u 0 + u 1 = (a + 1) * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by
      rw [map_mul]; exact hed.trans_le ((one_mul _).symm.le.trans (mul_le_mul_left noe_100 _)))]
  apply le_antisymm (Valuation.map_add _ _ _)
  rw [h_ne_168, max_self, hsum, map_mul]
  exact (one_mul _).symm.le.trans (mul_le_mul_left noe_100 _)

theorem local_fiber_directional_estimate (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (hF0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hF : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (hei_109 : wit_100 D S.wei_121 S.δ0 q0 u) (hnn : o153732 D S.wei_121 u < f670928 D S.wei_121 u) (hN : ¬ SquareCornerBounds D S.wei_121 u)
    (h12 : max (S.wei_121 (u 0)) (S.wei_121 (u 1)) < n746359 S.wei_121 u)
    (hnb : ¬ (S.wei_121 (u 0) = S.wei_121 (u 1) ∧ S.wei_121 (u 0) < n746359 S.wei_121 u ∧
      ∀ c : K, ¬ S.wei_121 (u 0 / u 1 - algebraMap K F c) < 1)) :
    ∃ X : F, S.wei_121 X = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ∧ ∀ d, S.w d X ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
  have h_lt_478 : S.wei_121 (u 0) < n746359 S.wei_121 u := lt_of_le_of_lt (le_max_left _ _) h12
  have h_le_5147 : S.wei_121 (u 1) < n746359 S.wei_121 u := lt_of_le_of_lt (le_max_right _ _) h12
  obtain ⟨h3, -, hm0⟩ := last_pair_attains_max S.wei_121 u hu.eq h_lt_478 h_le_5147
  have h_loc_5483 : S.wei_121 (u 0) < S.wei_121 (u 3) := h_lt_478.trans_eq h3.symm
  have h13 : S.wei_121 (u 1) < S.wei_121 (u 3) := h_le_5147.trans_eq h3.symm
  have has_independent_restrictions : S.wei_121 (u 1) ≤ S.wei_121 (u 0 + u 1) :=
    not_lt.mp fun h => hN ⟨hnn, h, hm0.trans_eq h3.symm⟩
  have hs0 : S.wei_121 (u 0 + u 1) = max (S.wei_121 (u 0)) (S.wei_121 (u 1)) := by
    rcases lt_or_ge (S.wei_121 (u 1)) (S.wei_121 (u 0)) with h | h
    · rw [Valuation.map_add_eq_of_lt_left _ h, max_eq_left h.le]
    · rw [max_eq_right h]
      exact le_antisymm ((Valuation.map_add _ _ _).trans (max_eq_right h).le) has_independent_restrictions
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
  have hep : f670928 D S.wei_121 u = pp D S.wei_121 u c.1 c.2 := hc
  have hT := (hL.2.2.2.2.2 K F D u hu S.wei_121 S.δ0 q0 (valuation_two_bounds S).1 S.mul_vec_projection hF0 hei_109 hnn).2.1 hN
  obtain ⟨height_cons_one_le_sum, -⟩ := small_first_pair_cancellation D S.wei_121 u hu c.1 c.2 h3 h12 hs0
  refine ⟨((u 0 + u 1) * (u c.1 * u c.2 * exists_integral_adjoint_separator D (u c.1 / u c.2) ^ 7)) ^ 14 / u 3 ^ 42,
    ?_, fun d => ?_⟩
  · rw [height_cons_one_le_sum, hT.2, hep]
  have h_loc_17431 : S.w d (u 3) ≤ n746359 (S.w d) u :=
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have has_matrix_derivative_at_ratio := valuation_lt_of_weight_lt S d _ _ h_loc_5483
  have exists_normalized_moment_derivative := valuation_lt_of_weight_lt S d _ _ h13
  obtain ⟨h_loc_16653, -, -⟩ :=
    last_pair_attains_max (S.w d) u hu.eq (has_matrix_derivative_at_ratio.trans_le h_loc_17431) (exists_normalized_moment_derivative.trans_le h_loc_17431)
  have h_lt_506 : max (S.w d (u 0)) (S.w d (u 1)) < n746359 (S.w d) u := (max_lt has_matrix_derivative_at_ratio exists_normalized_moment_derivative).trans_eq h_loc_16653
  have module_condition_of_valuation_and_aut : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.wei_121 (u 0)) (S.wei_121 (u 1)) with h | h | h
    · have h' := valuation_lt_of_weight_lt S d _ _ h
      rw [Valuation.map_add_eq_of_lt_right _ h', max_eq_right h'.le]
    · obtain ⟨c0, hc0⟩ : ∃ c : K, S.wei_121 (u 0 / u 1 - algebraMap K F c) < 1 := by
        by_contra eva_108
        push Not at eva_108
        exact hnb ⟨h, h_lt_478, fun c => not_lt.mpr (eva_108 c)⟩
      exact residue_ratio_comparison S d u (hu.ne 1) c0 hc0 h has_independent_restrictions
    · have h' := valuation_lt_of_weight_lt S d _ _ h
      rw [Valuation.map_add_eq_of_lt_left _ h', max_eq_left h'.le]
  obtain ⟨h_loc_15804, mem_base_of_mem_dvr_localizations⟩ := small_first_pair_cancellation D (S.w d) u hu c.1 c.2 h_loc_16653 h_lt_506 module_condition_of_valuation_and_aut
  obtain ⟨h_loc_13445, -, -⟩ := local_finite_index_bound hL u hu S q0 q hB hF0 hF hnn d
  have hpp : pp D (S.w d) u c.1 c.2 ≤ f670928 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  rw [h_loc_15804, h_loc_13445]
  unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
  refine le_max_of_le_left (le_max_of_le_right (le_of_le_of_eq ?_ mem_base_of_mem_dvr_localizations.symm))
  exact pow_le_pow_left' (mul_le_mul_right hpp _) 14

theorem sup_comp_perm_2 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Perm ι) :
    Finset.univ.sup (f ∘ σ) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := f ∘ σ) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem max_value_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u :=
  sup_comp_perm_2 (fun i => w (u i)) σ

theorem pair_value_comp_apply {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [max_value_comp_perm]; rfl

theorem derivative_height_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  simp only [pair_value_comp_apply]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem paired_height_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) :
    o153732 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = o153732 D w u := by
  unfold o153732
  rw [pair_value_comp_apply, pair_value_comp_apply]
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have mul_vec_eq_zero_of_det_ne_zero : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  rw [s0, s1, s2, mul_vec_eq_zero_of_det_ne_zero]
  exact max_comm _ _

theorem square_corner_bounds_swap_iff {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) :
    SquareCornerBounds D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ SquareCornerBounds D w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    linear_combination h
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have mul_vec_eq_zero_of_det_ne_zero : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  unfold SquareCornerBounds
  rw [paired_height_swap_pairs, derivative_height_comp_perm]
  simp only [Function.comp_apply, s0, s1, mul_vec_eq_zero_of_det_ne_zero]
  rw [hs, Valuation.map_neg]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩

theorem base_quadratic_estimate (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q0 : F → F) (hF0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) :
    (wit_100 D S.wei_121 S.δ0 q0 u → wit_100 D S.wei_121 S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)))) ∧
    ∀ w : Valuation F Γ, n746359 w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = n746359 w u ∧
      o153732 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = o153732 D w u ∧ f670928 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = f670928 D w u ∧
      (SquareCornerBounds D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ SquareCornerBounds D w u) := by
  refine ⟨fun hei_109 => ?_, fun w => ⟨max_value_comp_perm w u _, paired_height_swap_pairs D w u,
    derivative_height_comp_perm D w u _, square_corner_bounds_swap_iff u hu w⟩⟩
  have hR : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u :=
    (hL.2.1 K F D u hu S.wei_121 S.δ0 q0 (valuation_two_bounds S).1 S.mul_vec_projection hF0).2.1 _
  unfold wit_100 at hei_109 ⊢
  intro τ E hE
  have hc : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∘ ⇑τ = u ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) * τ) := by
    rw [Equiv.Perm.coe_mul]; rfl
  rw [hc] at hE ⊢
  rw [hR]
  exact hei_109 _ E hE

theorem log_deriv_div_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  have e := D.leibniz (g / h) h
  rw [div_mul_cancel₀ g hh] at e
  simp only [smul_eq_mul] at e
  unfold exists_integral_adjoint_separator
  rw [e]
  field_simp
  ring

theorem local_finite_index_estimate (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (hF0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hF : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (hei_109 : wit_100 D S.wei_121 S.δ0 q0 u) (hnn : o153732 D S.wei_121 u < f670928 D S.wei_121 u)
    (hei_103 : S.wei_121 (u 0) = S.wei_121 (u 1)) (h_lt_478 : S.wei_121 (u 0) < n746359 S.wei_121 u)
    (hres : ∀ c : K, ¬ S.wei_121 (u 0 / u 1 - algebraMap K F c) < 1) :
    ¬ SquareCornerBounds D S.wei_121 u ∧ S.wei_121 (u 3) = n746359 S.wei_121 u ∧ S.wei_121 (u 2) = n746359 S.wei_121 u ∧
      S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1)) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ∧ f670928 D S.wei_121 u = pp D S.wei_121 u 1 3 ∧
      S.wei_121 ((exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have eva_108 := hu.ne
  have h2 : S.wei_121 2 < 1 := (valuation_two_bounds S).1
  obtain ⟨pol_110, polynomial_relation_iff, -⟩ := hL.2.2.2.2.2 K F D u hu S.wei_121 S.δ0 q0 h2 S.mul_vec_projection hF0 hei_109 hnn
  have h_loc_17797 : S.wei_121 (u 0 + u 1) = S.wei_121 (u 1) := by
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have e : u 0 / u 1 + 1 = (u 0 + u 1) / u 1 := by field_simp [eva_108 1]
    rw [e, map_div₀] at hc
    refine le_antisymm ((S.wei_121.map_add _ _).trans (by rw [hei_103, max_self])) (not_lt.mp fun h => hc ?_)
    have h1 : S.wei_121 (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (eva_108 1)
    calc S.wei_121 (u 0 + u 1) / S.wei_121 (u 1) < S.wei_121 (u 1) / S.wei_121 (u 1) :=
          div_lt_div_of_pos_right h (zero_lt_iff.mpr h1)
      _ = 1 := div_self h1
  have hN : ¬ SquareCornerBounds D S.wei_121 u := fun h => (lt_irrefl _ (h_loc_17797 ▸ h.2.1))
  obtain ⟨h_loc_20578, h_loc_4634⟩ := polynomial_relation_iff hN
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.wei_121 (u i))
  have h_le_5147 : S.wei_121 (u 1) < n746359 S.wei_121 u := hei_103 ▸ h_lt_478
  have h23 : S.wei_121 (u 2 + u 3) < n746359 S.wei_121 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
    rw [e, Valuation.map_neg, h_loc_17797]; exact h_le_5147
  have h_mem_1609 : (Finset.univ.sup fun i => S.wei_121 (u i)) = n746359 S.wei_121 u := rfl
  rw [h_mem_1609] at mul_vec_mem_kernel
  have h_le_2624 : S.wei_121 (u 2) = n746359 S.wei_121 u ∧ S.wei_121 (u 3) = n746359 S.wei_121 u := by
    fin_cases i0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at mul_vec_mem_kernel
    · exact absurd mul_vec_mem_kernel (ne_of_gt h_lt_478)
    · exact absurd mul_vec_mem_kernel (ne_of_gt h_le_5147)
    · refine ⟨mul_vec_mem_kernel.symm, ?_⟩
      have e : u 3 = -u 2 + (u 2 + u 3) := by ring
      rw [e, S.wei_121.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← mul_vec_mem_kernel]; exact h23),
        Valuation.map_neg, ← mul_vec_mem_kernel]
    · refine ⟨?_, mul_vec_mem_kernel.symm⟩
      have e : u 2 = -u 3 + (u 2 + u 3) := by ring
      rw [e, S.wei_121.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← mul_vec_mem_kernel]; exact h23),
        Valuation.map_neg, ← mul_vec_mem_kernel]
  obtain ⟨hu2, hu3⟩ := h_le_2624
  have lie_103 : n746359 S.wei_121 u ≠ 0 := by rw [← hu3]; exact (Valuation.ne_zero_iff _).mpr (eva_108 3)
  have aev_102 : scaled_from_cols_weight_le S.wei_121 u = S.wei_121 (u 1) / n746359 S.wei_121 u := by
    unfold scaled_from_cols_weight_le; rw [hei_103, max_self, hu2, hu3, max_self, min_eq_left h_le_5147.le]
  have hom : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j) := fun i j =>
    log_deriv_div_19 D (eva_108 i) (eva_108 j)
  have hpp : ∀ i j, pp D S.wei_121 u i j =
      S.wei_121 (u i) * S.wei_121 (u j) * S.wei_121 (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ^ 7 / n746359 S.wei_121 u ^ 2 := by
    intro i j; unfold pp; rw [hom, map_mul, map_mul, map_pow]
  set x := S.wei_121 (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)) with hx
  set y := S.wei_121 (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3)) with hy
  set m := S.wei_121 (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) with hm
  set Q := max m (max x y) with hQ
  have period_coordinates_2 : ∀ i, S.wei_121 (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u 3)) ≤ Q := by
    intro i
    fin_cases i
    · have e : exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 3) = (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)) + (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) := by
        ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact S.wei_121.map_add_le ((le_max_left x y).trans (le_max_right _ _)) (le_max_left _ _)
    · exact le_max_left _ _
    · exact (le_max_right x y).trans (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact zero_le
  have h_le_4585 : ∀ i j, S.wei_121 (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ≤ Q := by
    intro i j
    have e : exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j) =
        (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u 3)) - (exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u 3)) := by ring
    rw [e]; exact S.wei_121.map_sub_le (period_coordinates_2 i) (period_coordinates_2 j)
  have h_loc_4251 : ∀ i j, S.wei_121 (u i) * S.wei_121 (u j) = S.wei_121 (u 1) * n746359 S.wei_121 u →
      pp D S.wei_121 u i j = scaled_from_cols_weight_le S.wei_121 u * S.wei_121 (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ^ 7 := by
    intro i j h
    rw [hpp, h, aev_102, mul_div_right_comm, sq, mul_div_mul_right _ _ lie_103]
  have hdiag : ∀ i, pp D S.wei_121 u i i = 0 := by
    intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_div]
  have hswap : ∀ i j, pp D S.wei_121 u i j = pp D S.wei_121 u j i := by
    intro i j; rw [hpp, hpp, S.wei_121.map_sub_swap, mul_comm (S.wei_121 (u i))]
  have hb01 : pp D S.wei_121 u 0 1 ≤ max (o153732 D S.wei_121 u) (scaled_from_cols_weight_le S.wei_121 u * Q ^ 7) :=
    le_max_of_le_left (le_max_left _ _)
  have h_lt_1181 : pp D S.wei_121 u 2 3 ≤ max (o153732 D S.wei_121 u) (scaled_from_cols_weight_le S.wei_121 u * Q ^ 7) :=
    le_max_of_le_left (le_max_right _ _)
  have hbc : ∀ i j, S.wei_121 (u i) * S.wei_121 (u j) = S.wei_121 (u 1) * n746359 S.wei_121 u →
      pp D S.wei_121 u i j ≤ max (o153732 D S.wei_121 u) (scaled_from_cols_weight_le S.wei_121 u * Q ^ 7) := by
    intro i j h
    rw [h_loc_4251 i j h]
    exact le_max_of_le_right (mul_le_mul_right (pow_le_pow_left₀ zero_le (h_le_4585 i j) 7) _)
  have hbound : ∀ i j, pp D S.wei_121 u i j ≤ max (o153732 D S.wei_121 u) (scaled_from_cols_weight_le S.wei_121 u * Q ^ 7) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (rw [hdiag]; exact zero_le)
      | exact hb01
      | exact h_lt_1181
      | (rw [hswap]; exact hb01)
      | (rw [hswap]; exact h_lt_1181)
      | exact hbc _ _ (by simp only [hei_103, hu2, hu3, mul_comm])
  have h_le_8624 : f670928 D S.wei_121 u ≤ scaled_from_cols_weight_le S.wei_121 u * Q ^ 7 := by
    have h' : f670928 D S.wei_121 u ≤ max (o153732 D S.wei_121 u) (scaled_from_cols_weight_le S.wei_121 u * Q ^ 7) :=
      Finset.sup_le (s := Finset.univ) (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
        (fun c _ => hbound c.1 c.2)
    rcases le_max_iff.mp h' with h'' | h''
    · exact absurd h'' (not_le.mpr hnn)
    · exact h''
  have h_le_3141 : scaled_from_cols_weight_le S.wei_121 u ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one' h_loc_20578.le h_loc_20578.le
  have h_loc_24808 : x ^ 7 < f670928 D S.wei_121 u := by
    by_contra h; rw [not_lt] at h
    have h_loc_15910 : pp D S.wei_121 u 0 1 = scaled_from_cols_weight_le S.wei_121 u ^ 2 * x ^ 7 := by
      rw [hx, hpp, hei_103, aev_102, div_pow, ← sq, mul_div_right_comm]
    have : scaled_from_cols_weight_le S.wei_121 u ^ 2 * f670928 D S.wei_121 u ≤ o153732 D S.wei_121 u :=
      (mul_le_mul_right h _).trans (h_loc_15910 ▸ le_max_left _ _)
    exact absurd pol_110 (not_lt.mpr this)
  have h_le_4173 : y ^ 7 < f670928 D S.wei_121 u := by
    have h_loc_15292 : pp D S.wei_121 u 2 3 = y ^ 7 := by
      rw [hy, hpp, hu2, hu3, ← sq, mul_div_right_comm, div_self (pow_ne_zero 2 lie_103), one_mul]
    calc y ^ 7 = pp D S.wei_121 u 2 3 := h_loc_15292.symm
      _ ≤ o153732 D S.wei_121 u := le_max_right _ _
      _ < scaled_from_cols_weight_le S.wei_121 u ^ 2 * f670928 D S.wei_121 u := pol_110
      _ ≤ f670928 D S.wei_121 u := mul_le_of_le_one_left' h_le_3141
  have h_le_7151 : scaled_from_cols_weight_le S.wei_121 u * Q ^ 7 ≤ Q ^ 7 := mul_le_of_le_one_left' h_loc_20578.le
  have h_lt_580 : max x y < m := by
    by_contra h; rw [not_lt] at h
    have hQ' : Q ≤ max x y := max_le h le_rfl
    rcases le_max_iff.mp hQ' with h' | h'
    · exact absurd (h_le_8624.trans (h_le_7151.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr h_loc_24808)
    · exact absurd (h_le_8624.trans (h_le_7151.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr h_le_4173)
  have h_monic_31 : Q = m := max_eq_left h_lt_580.le
  have h_loc_23281 : pp D S.wei_121 u 1 3 = scaled_from_cols_weight_le S.wei_121 u * m ^ 7 := h_loc_4251 1 3 (by rw [hu3])
  have hep : f670928 D S.wei_121 u = pp D S.wei_121 u 1 3 := by
    refine le_antisymm ?_ ?_
    · rw [h_loc_23281, ← h_monic_31]; exact h_le_8624
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
        (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  refine ⟨hN, hu3, hu2, ?_, hep, ?_⟩
  · rw [hom, hom, ← hx, ← hm]; exact (le_max_left x y).trans_lt h_lt_580
  · rw [h_loc_4634, hep, h_loc_23281, map_pow, map_mul, map_pow, map_pow, map_div₀, h_loc_17797, hu3, ← aev_102, hom,
      ← hm]
    congr 1
    rw [sq]
    ac_rfl

theorem cancel_scale_sq (A m o : Γ) (hA : A ≠ 0) :
    m * A * o ^ 7 / A ^ 2 = m / A * o ^ 7 := by
  rw [div_eq_iff (pow_ne_zero 2 hA), eq_comm]
  have h : m / A * o ^ 7 * A ^ 2 = m * A * o ^ 7 * (A⁻¹ * A) := by
    rw [div_eq_mul_inv, pow_two]; ac_rfl
  rw [h, inv_mul_cancel₀ hA, mul_one]

theorem seventh_power_rearrangement (o r : Γ) : (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 = (r * o ^ 7) ^ 2 * r ^ 7 := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem fourteenth_power_bound (o r e c : Γ) (hc : c ≠ 0) (he : r * o ^ 7 ≤ e) (h_loc_16502 : c ≤ r) :
    (o ^ 7 * r ^ 2) ^ 14 ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := by
  have h : (o ^ 7 * r ^ 2) ^ 2 ≤ r ^ 7 * e ^ 2 / c ^ 5 := by
    rw [le_div_iff₀ (pow_pos (zero_lt_iff.mpr hc) 5)]
    calc (o ^ 7 * r ^ 2) ^ 2 * c ^ 5 ≤ (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 :=
          mul_le_mul_right (pow_le_pow_left' h_loc_16502 5) _
      _ = (r * o ^ 7) ^ 2 * r ^ 7 := seventh_power_rearrangement o r
      _ ≤ e ^ 2 * r ^ 7 := mul_le_mul_left (pow_le_pow_left' he 2) _
      _ = r ^ 7 * e ^ 2 := mul_comm _ _
  calc (o ^ 7 * r ^ 2) ^ 14 = ((o ^ 7 * r ^ 2) ^ 2) ^ 7 := by rw [← pow_mul]
    _ ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := pow_le_pow_left' h 7

theorem log_deriv_ratio_add {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    exists_integral_adjoint_separator D (a / c) = exists_integral_adjoint_separator D (a / b) + exists_integral_adjoint_separator D (b / c) := by
  have hab : a / c = a / b * (b / c) := by field_simp
  have h1 : a / b ≠ 0 := div_ne_zero ha hb
  have h2 : b / c ≠ 0 := div_ne_zero hb hc
  unfold exists_integral_adjoint_separator
  rw [hab, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem local_fiber_height_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (hF0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hF : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (hei_109 : wit_100 D S.wei_121 S.δ0 q0 u) (hnn : o153732 D S.wei_121 u < f670928 D S.wei_121 u)
    (hei_103 : S.wei_121 (u 0) = S.wei_121 (u 1)) (h_lt_478 : S.wei_121 (u 0) < n746359 S.wei_121 u)
    (hres : ∀ c : K, ¬ S.wei_121 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : ¬ S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d ((exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
  obtain ⟨-, h3, h2, hom, -, -⟩ :=
    local_finite_index_estimate hL u hu S q0 q hB hF0 hF hei_109 hnn hei_103 h_lt_478 hres
  rw [(local_finite_index_bound hL u hu S q0 q hB hF0 hF hnn d).1]
  have eva_108 := hu.ne
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_loc_5483 : S.w d (u 0) < S.w d (u 3) := valuation_lt_of_weight_lt S d _ _ (by rw [h3]; exact h_lt_478)
  have h13 : S.w d (u 1) < S.w d (u 3) :=
    valuation_lt_of_weight_lt S d _ _ (by rw [h3, ← hei_103]; exact h_lt_478)
  have h_ne_143 : S.w d (u 0) < S.w d (u 2) := valuation_lt_of_weight_lt S d _ _ (by rw [h2]; exact h_lt_478)
  have h12 : S.w d (u 1) < S.w d (u 2) :=
    valuation_lt_of_weight_lt S d _ _ (by rw [h2, ← hei_103]; exact h_lt_478)
  have h_mem_1607 : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, max_eq_right h.le]
    · exact le_antisymm ((S.w d).map_add _ _) (by rw [max_eq_right h.le]; exact not_lt.mp hd)
    · rw [(S.w d).map_add_eq_of_lt_left h, max_eq_left h.le]
  have h_le_7763 : S.w d (u 0 + u 1) < S.w d (u 3) := by rw [h_mem_1607]; exact max_lt h_loc_5483 h13
  have det_eq_weight_two_minor : S.w d (u 0 + u 1) < S.w d (u 2) := by rw [h_mem_1607]; exact max_lt h_ne_143 h12
  have h23 : S.w d (u 2) = S.w d (u 3) := by
    have he : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    by_contra h23
    rcases lt_or_gt_of_ne h23 with h | h
    · have h' := (S.w d).map_add_eq_of_lt_right h
      rw [he, Valuation.map_neg] at h'
      exact h_le_7763.ne h'
    · have h' := (S.w d).map_add_eq_of_lt_left h
      rw [he, Valuation.map_neg] at h'
      exact det_eq_weight_two_minor.ne h'
  have hA : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact h_loc_5483.le
      · exact h13.le
      · exact h23.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (eva_108 3)
  have h_loc_10853 : S.w d (exists_integral_adjoint_separator D (u 0 / u 3)) = S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [log_deriv_ratio_add D (u 0) (u 1) (u 3) (eva_108 0) (eva_108 1) (eva_108 3)]
    exact (S.w d).map_add_eq_of_lt_right (valuation_lt_of_weight_lt S d _ _ hom)
  have hpp : ∃ i, S.w d (u i) = S.w d (u 0 + u 1) ∧
      S.w d (exists_integral_adjoint_separator D (u i / u 3)) = S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rcases le_or_gt (S.w d (u 0)) (S.w d (u 1)) with h | h
    · exact ⟨1, by rw [h_mem_1607, max_eq_right h], rfl⟩
    · exact ⟨0, by rw [h_mem_1607, max_eq_left h.le], h_loc_10853⟩
  have hep : S.w d (u 0 + u 1) / S.w d (u 3) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 ≤
      f670928 D (S.w d) u := by
    obtain ⟨i, hi1, norm_inv_two_mul_i_le_one⟩ := hpp
    have hle : pp D (S.w d) u i 3 ≤ f670928 D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (i, 3))
    refine le_of_eq_of_le ?_ hle
    rw [← cancel_scale_sq _ _ _ hu3]
    simp only [pp, map_mul, map_pow, hi1, norm_inv_two_mul_i_le_one, hA]
  have hpos : 0 < min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) :=
    lt_min (lt_of_le_of_lt' (le_max_right _ _)
        (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (eva_108 1))))
      (lt_of_le_of_lt' (le_max_right _ _) (zero_lt_iff.mpr hu3))
  have hne_108 : scaled_from_cols_weight_le (S.w d) u ≠ 0 := by
    unfold scaled_from_cols_weight_le
    rw [hA]
    exact div_ne_zero hpos.ne' hu3
  have aev_102 : scaled_from_cols_weight_le (S.w d) u ≤ S.w d (u 0 + u 1) / S.w d (u 3) := by
    unfold scaled_from_cols_weight_le
    rw [hA, ← h_mem_1607]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr hu3)).mpr (min_le_left _ _)
  rw [w_arith.LevelSeven_1.strict_valuation_product_bounds]
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  rw [hA]
  exact fourteenth_power_bound _ _ _ _ hne_108 hep aev_102

theorem mul_lt_mul_left_of_ne_zero_1 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  by_contra hh
  push Not at hh
  have := mul_le_mul_right hh c⁻¹
  rw [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at this
  exact absurd this (not_le.mpr h)

theorem lt_of_mul_lt_mul_right_3 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra hh
  push Not at hh
  exact absurd (mul_le_mul_left hh c) (not_le.mpr h)

theorem sq_lt_sq_1 {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [pow_two, pow_two]
  exact lt_of_le_of_lt (mul_le_mul_left h.le a) (mul_lt_mul_left_of_ne_zero_1 hb h)

theorem mk_inv_2 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) :=
  inv_eq_of_mul_eq_one_right (by rw [compatible_correspondences_mul, gauge_eq_exp_sq_dist]; congr 1 <;> ring)

theorem real_coordinate_lt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a < b) (finite_criterion_of_specialization : sum_109 a = sum_109 b) :
    eta_100 a < eta_100 b := by
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  obtain ⟨y, j, rfl⟩ := mem_adjoin_root_of_map b hb
  simp only [mem_level_of_galois_compatibility, neg_inj] at finite_criterion_of_specialization
  subst finite_criterion_of_specialization
  simp only [lex_real_part_of_pair]
  by_contra hc
  push Not at hc
  exact absurd ((exists_subobject_with_dyadic_bound y x k k).mpr (hc.lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)) (not_le.mpr h)

theorem gram_form_eq_quadratic_of_sum_comm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : gram_form_eq_quadratic_of_sum D δ q x y = gram_form_eq_quadratic_of_sum D δ q y x := by
  simp only [gram_form_eq_quadratic_of_sum, sec_103, symbol]; ring

theorem log_derivative_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  simp only [exists_integral_adjoint_separator, map_neg, neg_div_neg_eq]

theorem log_deriv_mul_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x * y) = exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz, smul_eq_mul]; field_simp; ring

theorem symbol_log_deriv_formula_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    sec_103 D δ x y = δ x / (2 * x) * exists_integral_adjoint_separator D y - δ y / (2 * y) * exists_integral_adjoint_separator D x := by
  simp only [sec_103, symbol, exists_integral_adjoint_separator]; field_simp

theorem delta_zero_2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : WeightedFiberEstimate 2 w δ) :
    δ 0 = 0 := by
  have := ha.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)

theorem delta_one_le_value_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : WeightedFiberEstimate 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := ha.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  rwa [sub_self, zero_sub, Valuation.map_neg] at this

theorem valuation_delta_neg_one {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := delta_zero_2 ha
  have h1 := delta_one_le_value_two ha
  have := ha.add 1 (-1)
  rw [add_neg_cancel, h0, map_one, Valuation.map_neg, map_one, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1

theorem valuation_delta_one_add {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : WeightedFiberEstimate 2 w δ) (h : F) (hh : w h ≤ 1) : w (δ (1 + h) - δ h) ≤ w 2 := by
  have := ha.add 1 h
  rw [map_one, max_eq_left hh, mul_one] at this
  have e : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
  rw [e]
  exact Valuation.map_add_le _ this (delta_one_le_value_two ha)

theorem normalized_delta_mul_error_le_one {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y)) ≤ 1 := by
  have e : δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y) =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) := by field_simp; ring
  have hd : w (2 * (x * y)) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 (mul_ne_zero hx hy))
  rw [e, map_div₀, div_le_one₀ (zero_lt_iff.mpr hd), map_mul, map_mul]
  exact ha.mul x y

theorem gram_scaling_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ q : F → F) (hap : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (h_loc_19450 : ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      w (gram_form_eq_quadratic_of_sum D δ q (x * z) y - gram_form_eq_quadratic_of_sum D δ q x y - gram_form_eq_quadratic_of_sum D δ q z y) ≤
        w 2 * max (size D w δ x y) (size D w δ z y) ^ 2 ∧
      w (gram_form_eq_quadratic_of_sum D δ q (-1) y - exists_integral_adjoint_separator D y ^ 2) ≤ w 2 * w (exists_integral_adjoint_separator D y) ^ 2 ∧
      w (gram_form_eq_quadratic_of_sum D δ q y y - exists_integral_adjoint_separator D y ^ 2) ≤ w 2 * w (exists_integral_adjoint_separator D y) ^ 2 ∧ (w y ≤ 1 → w (1 + y) = 1 →
        w ((1 + y) ^ 2 * gram_form_eq_quadratic_of_sum D δ q x (1 + y) - y ^ 2 * gram_form_eq_quadratic_of_sum D δ q x y -
          y * exists_integral_adjoint_separator D x * (exists_integral_adjoint_separator D y - exists_integral_adjoint_separator D x)) ≤
          w 2 * max (w (sec_103 D δ x (1 + y))) (w (exists_integral_adjoint_separator D x)) * w (exists_integral_adjoint_separator D x)))
    (U h : F) (hU : U ≠ 0) (hh : h ≠ 0) (h2 : (2 : F) ≠ 0) (h_le_3732 : w h < 1)
    (h_loc_5968 : w (1 + h) = 1) (hla : exists_integral_adjoint_separator D U ≠ 0) (h2h : w 2 < w h)
    (hD1 : w (D h) * w (exists_integral_adjoint_separator D U) < w h * w (exists_integral_adjoint_separator D U) ^ 2)
    (analytic_norm_bound_eq : w (D h) ^ 2 < w h * w (exists_integral_adjoint_separator D U) ^ 2)
    (hneg : w h * w (sec_103 D δ U (h * -U)) ^ 2 < w (exists_integral_adjoint_separator D U) ^ 2) :
    w (gram_form_eq_quadratic_of_sum D δ q (-U) (U * (1 + h))) = w h * w (exists_integral_adjoint_separator D U) ^ 2 := by
  have h_loc_7383 : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have h_ne_zero_1231 : w (exists_integral_adjoint_separator D U) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have h_ne_zero_921 : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at h_loc_5968; exact zero_ne_one h_loc_5968
  have h_ne_zero_562 : -U ≠ 0 := neg_ne_zero.mpr hU
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h_le_7859 : w h ≤ 1 := h_le_3732.le
  have exists_norm_reduction : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have exc_100 : w h * w (exists_integral_adjoint_separator D U) ^ 2 ≤ w (exists_integral_adjoint_separator D U) ^ 2 := mul_le_of_le_one_left' h_le_7859
  have h_loc_19869 : w (D h) ≤ w (exists_integral_adjoint_separator D U) :=
    (lt_of_pow_lt_pow_left' 2 (analytic_norm_bound_eq.trans_le exc_100)).le
  have h_loc_3173 : w 2 * w (exists_integral_adjoint_separator D U) ^ 2 < w h * w (exists_integral_adjoint_separator D U) ^ 2 := by
    have := mul_lt_mul_left_of_ne_zero_1 (pow_ne_zero 2 h_ne_zero_1231) h2h
    rwa [mul_comm _ (w 2), mul_comm _ (w h)] at this
  have h_loc_12741 : w h ^ 2 * w (exists_integral_adjoint_separator D U) ^ 2 < w h * w (exists_integral_adjoint_separator D U) ^ 2 := by
    have := mul_lt_mul_left_of_ne_zero_1 (mul_ne_zero h_loc_7383 (pow_ne_zero 2 h_ne_zero_1231)) h_le_3732
    rw [mul_one] at this
    calc w h ^ 2 * w (exists_integral_adjoint_separator D U) ^ 2 = w h * w (exists_integral_adjoint_separator D U) ^ 2 * w h := by rw [pow_two (w h)]; ac_rfl
      _ < _ := this
  have hj : w (h * sec_103 D δ U (h * -U)) < w (exists_integral_adjoint_separator D U) := by
    apply lt_of_pow_lt_pow_left' 2
    rw [map_mul, mul_pow]
    calc w h ^ 2 * w (sec_103 D δ U (h * -U)) ^ 2 = w h * (w h * w (sec_103 D δ U (h * -U)) ^ 2) := by
          rw [pow_two (w h)]; ac_rfl
      _ ≤ w h * w (sec_103 D δ U (h * -U)) ^ 2 := mul_le_of_le_one_left' h_le_7859
      _ < _ := hneg
  have harnack_imaginary_part : w (δ (-1) / (2 * -1)) ≤ 1 := by
    rw [map_div₀,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 hm1))),
      map_mul, Valuation.map_neg, map_one, mul_one]
    exact valuation_delta_neg_one hap
  have eA := normalized_delta_mul_error_le_one hap h2 hm1 hU
  rw [neg_one_mul] at eA
  have eB := normalized_delta_mul_error_le_one hap h2 hh h_ne_zero_562
  obtain ⟨c1, hc1⟩ : ∃ c : F, c = δ (-1) / (2 * -1) +
      (δ (-U) / (2 * -U) - δ (-1) / (2 * -1) - δ U / (2 * U)) := ⟨_, rfl⟩
  obtain ⟨c2, nor_101⟩ : ∃ c : F, c = c1 +
      (δ (h * -U) / (2 * (h * -U)) - δ h / (2 * h) - δ (-U) / (2 * -U)) := ⟨_, rfl⟩
  have h_le_7076 : w c1 ≤ 1 := by rw [hc1]; exact Valuation.map_add_le _ harnack_imaginary_part eA
  have h_le_6075 : w c2 ≤ 1 := by rw [nor_101]; exact Valuation.map_add_le _ h_le_7076 eB
  have odd_box_size_mul_square : h * sec_103 D δ (-U) h - h * sec_103 D δ U (h * -U) = c1 * D h + h * c2 * exists_integral_adjoint_separator D U := by
    rw [nor_101, hc1, symbol_log_deriv_formula_1 D δ h2 h_ne_zero_562 hh, symbol_log_deriv_formula_1 D δ h2 hU (mul_ne_zero hh h_ne_zero_562),
      log_deriv_mul_16 D hh h_ne_zero_562, log_derivative_neg]
    simp only [exists_integral_adjoint_separator]
    field_simp
    ring
  have hM : w (h * sec_103 D δ (-U) h - h * sec_103 D δ U (h * -U)) ≤ max (w (D h)) (w h * w (exists_integral_adjoint_separator D U)) := by
    rw [odd_box_size_mul_square]
    apply Valuation.map_add_le
    · rw [map_mul]; exact (mul_le_of_le_one_left' h_le_7076).trans (le_max_left _ _)
    · rw [map_mul, map_mul]
      refine le_trans ?_ (le_max_right _ _)
      calc w h * w c2 * w (exists_integral_adjoint_separator D U) = w c2 * (w h * w (exists_integral_adjoint_separator D U)) := by ac_rfl
        _ ≤ w h * w (exists_integral_adjoint_separator D U) := mul_le_of_le_one_left' h_le_6075
  have h_loc_3483 : max (w (D h)) (w h * w (exists_integral_adjoint_separator D U)) ≤ w (exists_integral_adjoint_separator D U) :=
    max_le h_loc_19869 (mul_le_of_le_one_left' h_le_7859)
  have hM2 : max (w (D h)) (w h * w (exists_integral_adjoint_separator D U)) ^ 2 < w h * w (exists_integral_adjoint_separator D U) ^ 2 := by
    rcases le_total (w (D h)) (w h * w (exists_integral_adjoint_separator D U)) with hc | hc
    · rw [max_eq_right hc, mul_pow]; exact h_loc_12741
    · rw [max_eq_left hc]; exact analytic_norm_bound_eq
  have hT : w (h * sec_103 D δ (-U) h) ≤ w (exists_integral_adjoint_separator D U) := by
    have e : h * sec_103 D δ (-U) h =
        (h * sec_103 D δ (-U) h - h * sec_103 D δ U (h * -U)) + h * sec_103 D δ U (h * -U) := by ring
    rw [e]; exact Valuation.map_add_le _ (hM.trans h_loc_3483) hj.le
  have polynomial_relation_iff : w ((h * sec_103 D δ (-U) h) ^ 2) < w h * w (exists_integral_adjoint_separator D U) ^ 2 := by
    have e : (h * sec_103 D δ (-U) h) ^ 2 = (h * sec_103 D δ U (h * -U)) ^ 2 +
        (2 * (h * sec_103 D δ U (h * -U)) * (h * sec_103 D δ (-U) h - h * sec_103 D δ U (h * -U)) +
          (h * sec_103 D δ (-U) h - h * sec_103 D δ U (h * -U)) ^ 2) := by ring
    rw [e]
    apply Valuation.map_add_lt
    · rw [Valuation.map_pow, Valuation.map_mul, mul_pow]
      have := mul_lt_mul_left_of_ne_zero_1 h_loc_7383 hneg
      calc w h ^ 2 * w (sec_103 D δ U (h * -U)) ^ 2 = w h * (w h * w (sec_103 D δ U (h * -U)) ^ 2) := by
            rw [pow_two (w h)]; ac_rfl
        _ < _ := this
    · apply Valuation.map_add_lt
      · rw [Valuation.map_mul w (2 * (h * sec_103 D δ U (h * -U))),
          Valuation.map_mul w 2 (h * sec_103 D δ U (h * -U))]
        refine lt_of_le_of_lt ?_ h_loc_3173
        rw [mul_assoc, pow_two]
        exact mul_le_mul_right (mul_le_mul' hj.le (hM.trans h_loc_3483)) _
      · rw [Valuation.map_pow]; exact lt_of_le_of_lt (pow_le_pow_left' hM 2) hM2
  have h_loc_17283 : (1 + h) * sec_103 D δ (-U) (1 + h) - h * sec_103 D δ (-U) h =
      -((δ (1 + h) - δ h) / 2) * exists_integral_adjoint_separator D U := by
    rw [symbol_log_deriv_formula_1 D δ h2 h_ne_zero_562 h_ne_zero_921, symbol_log_deriv_formula_1 D δ h2 h_ne_zero_562 hh, log_derivative_neg]
    simp only [exists_integral_adjoint_separator, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hJ1 : w (sec_103 D δ (-U) (1 + h)) ≤ w (exists_integral_adjoint_separator D U) := by
    have hd : w ((1 + h) * sec_103 D δ (-U) (1 + h) - h * sec_103 D δ (-U) h) ≤ w (exists_integral_adjoint_separator D U) := by
      rw [h_loc_17283, map_mul, Valuation.map_neg, map_div₀]
      refine mul_le_of_le_one_left' ?_
      rw [div_le_one₀ (zero_lt_iff.mpr exists_norm_reduction)]
      exact valuation_delta_one_add hap h h_le_7859
    have e : (1 + h) * sec_103 D δ (-U) (1 + h) =
        ((1 + h) * sec_103 D δ (-U) (1 + h) - h * sec_103 D δ (-U) h) + h * sec_103 D δ (-U) h := by ring
    have := Valuation.map_add_le w hd hT
    rwa [← e, map_mul, h_loc_5968, one_mul] at this
  have h_loc_2793 : w (sec_103 D δ U (-U)) ≤ w (exists_integral_adjoint_separator D U) := by
    have e : sec_103 D δ U (-U) = -(c1 * exists_integral_adjoint_separator D U) := by
      rw [hc1, symbol_log_deriv_formula_1 D δ h2 hU h_ne_zero_562, log_derivative_neg]; ring
    rw [e, Valuation.map_neg, map_mul]; exact mul_le_of_le_one_left' h_le_7076
  have hom1 : exists_integral_adjoint_separator D (-1 : F) = 0 := by simp [exists_integral_adjoint_separator]
  have h_loc_13515 : w (sec_103 D δ (-1) U) ≤ w (exists_integral_adjoint_separator D U) := by
    rw [symbol_log_deriv_formula_1 D δ h2 hm1 hU, hom1, mul_zero, sub_zero, map_mul]
    exact mul_le_of_le_one_left' harnack_imaginary_part
  have h_mem_999 : sec_103 D δ U U = 0 := by simp [sec_103, symbol]
  have h_loc_12285 : w (sec_103 D δ (1 + h) (-U)) ≤ w (exists_integral_adjoint_separator D U) := by
    have e : sec_103 D δ (1 + h) (-U) = -sec_103 D δ (-U) (1 + h) := by simp only [sec_103, symbol]; ring
    rw [e, Valuation.map_neg]; exact hJ1
  have h_loc_3610 : w (exists_integral_adjoint_separator D (1 + h)) ≤ w (exists_integral_adjoint_separator D U) := by
    rw [exists_integral_adjoint_separator, map_div₀, h_loc_5968, div_one, map_add, Derivation.map_one_eq_zero, zero_add]; exact h_loc_19869
  have hs1 : max (size D w δ U (-U)) (size D w δ (1 + h) (-U)) ≤ w (exists_integral_adjoint_separator D U) := by
    simp only [size, log_derivative_neg]
    exact max_le (max_le h_loc_2793 (max_le le_rfl le_rfl)) (max_le h_loc_12285 (max_le h_loc_3610 le_rfl))
  have det_eq_weight_two_minor : max (size D w δ (-1) U) (size D w δ U U) ≤ w (exists_integral_adjoint_separator D U) := by
    simp only [size, hom1, h_mem_999, map_zero]
    exact max_le (max_le h_loc_13515 (max_le zero_le le_rfl)) (max_le zero_le (max_le le_rfl le_rfl))
  have hsq : ∀ m : Γ, m ≤ w (exists_integral_adjoint_separator D U) → w 2 * m ^ 2 < w h * w (exists_integral_adjoint_separator D U) ^ 2 := fun m hm =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' hm 2) _) h_loc_3173
  have analytic_polynomial_estimate_12 := (h_loc_19450 U (-U) (1 + h) hU h_ne_zero_562 h_ne_zero_921).1
  have analytic_polynomial_uniformity := (h_loc_19450 (-1) U U hm1 hU hU).1
  have L2 := (h_loc_19450 1 U 1 one_ne_zero hU one_ne_zero).2.1
  have period_coordinate_list := (h_loc_19450 1 U 1 one_ne_zero hU one_ne_zero).2.2.1
  have exponential_coordinate_list := (h_loc_19450 (-U) h 1 h_ne_zero_562 hh one_ne_zero).2.2.2 h_le_7859 h_loc_5968
  rw [log_derivative_neg] at exponential_coordinate_list
  have residue_coordinate_1 : (1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-U) (U * (1 + h)) + h * exists_integral_adjoint_separator D U ^ 2 =
      (h * sec_103 D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((gram_form_eq_quadratic_of_sum D δ q (U * (1 + h)) (-U) - gram_form_eq_quadratic_of_sum D δ q U (-U) - gram_form_eq_quadratic_of_sum D δ q (1 + h) (-U)) +
          (gram_form_eq_quadratic_of_sum D δ q (-1 * U) U - gram_form_eq_quadratic_of_sum D δ q (-1) U - gram_form_eq_quadratic_of_sum D δ q U U) +
          (gram_form_eq_quadratic_of_sum D δ q (-1) U - exists_integral_adjoint_separator D U ^ 2) + (gram_form_eq_quadratic_of_sum D δ q U U - exists_integral_adjoint_separator D U ^ 2) + 2 * exists_integral_adjoint_separator D U ^ 2) +
        ((1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-U) (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-U) h -
          h * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * exists_integral_adjoint_separator D U ^ 2 + h * exists_integral_adjoint_separator D U * D h + exists_integral_adjoint_separator D U * D h) := by
    have coeff_add_2 : gram_form_eq_quadratic_of_sum D δ q (U * (1 + h)) (-U) = gram_form_eq_quadratic_of_sum D δ q (-U) (U * (1 + h)) :=
      gram_form_eq_quadratic_of_sum_comm D δ q _ _
    have valuation_det_le_of_span : gram_form_eq_quadratic_of_sum D δ q U (-U) = gram_form_eq_quadratic_of_sum D δ q (-1 * U) U := by
      rw [neg_one_mul]; exact gram_form_eq_quadratic_of_sum_comm D δ q _ _
    have cc : gram_form_eq_quadratic_of_sum D δ q (1 + h) (-U) = gram_form_eq_quadratic_of_sum D δ q (-U) (1 + h) :=
      gram_form_eq_quadratic_of_sum_comm D δ q _ _
    have cF : gram_form_eq_quadratic_of_sum D δ q (-U) h = sec_103 D δ (-U) h ^ 2 + q (-U) / (-U) ^ 2 * exists_integral_adjoint_separator D h ^ 2 +
        q h / h ^ 2 * exists_integral_adjoint_separator D U ^ 2 + exists_integral_adjoint_separator D U * exists_integral_adjoint_separator D h := by
      rw [gram_form_eq_quadratic_of_sum, log_derivative_neg]
    rw [coeff_add_2, valuation_det_le_of_span, cc, cF]
    simp only [exists_integral_adjoint_separator]
    field_simp
    ring
  have hR : w ((1 + h) ^ 2 *
        ((gram_form_eq_quadratic_of_sum D δ q (U * (1 + h)) (-U) - gram_form_eq_quadratic_of_sum D δ q U (-U) - gram_form_eq_quadratic_of_sum D δ q (1 + h) (-U)) +
          (gram_form_eq_quadratic_of_sum D δ q (-1 * U) U - gram_form_eq_quadratic_of_sum D δ q (-1) U - gram_form_eq_quadratic_of_sum D δ q U U) +
          (gram_form_eq_quadratic_of_sum D δ q (-1) U - exists_integral_adjoint_separator D U ^ 2) + (gram_form_eq_quadratic_of_sum D δ q U U - exists_integral_adjoint_separator D U ^ 2) + 2 * exists_integral_adjoint_separator D U ^ 2) +
        ((1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-U) (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-U) h -
          h * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * exists_integral_adjoint_separator D U ^ 2 + h * exists_integral_adjoint_separator D U * D h + exists_integral_adjoint_separator D U * D h) <
      w h * w (exists_integral_adjoint_separator D U) ^ 2 := by
    have hb := hsq (w (exists_integral_adjoint_separator D U)) le_rfl
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
      (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_pow, h_loc_5968, one_pow, one_mul]
      refine lt_of_le_of_lt ?_ hb
      refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
        (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
      · exact analytic_polynomial_estimate_12.trans (mul_le_mul_right (pow_le_pow_left' hs1 2) _)
      · exact analytic_polynomial_uniformity.trans (mul_le_mul_right (pow_le_pow_left' det_eq_weight_two_minor 2) _)
      · exact L2
      · exact period_coordinate_list
      · rw [map_mul, Valuation.map_pow]
    · refine lt_of_le_of_lt (exponential_coordinate_list.trans ?_) hb
      rw [mul_assoc, pow_two]
      exact mul_le_mul_right (mul_le_mul_left (max_le hJ1 le_rfl) _) _
    · simp only [map_mul, map_div₀, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) analytic_norm_bound_eq
      rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr h_ne_zero_562)))]
      exact hq.bound (-U)
    · rw [map_mul, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_mul_left (hq.bound h) _) ?_
      exact h_loc_12741
    · rw [map_mul, map_mul]
      refine lt_of_le_of_lt ?_ hD1
      rw [mul_comm (w (D h))]
      exact mul_le_mul_left (mul_le_of_le_one_left' h_le_7859) _
    · rw [map_mul, mul_comm (w (exists_integral_adjoint_separator D U))]; exact hD1
  have hlead : w ((1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-U) (U * (1 + h))) = w h * w (exists_integral_adjoint_separator D U) ^ 2 := by
    have e : (1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-U) (U * (1 + h)) = -(h * exists_integral_adjoint_separator D U ^ 2) +
        ((h * sec_103 D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((gram_form_eq_quadratic_of_sum D δ q (U * (1 + h)) (-U) - gram_form_eq_quadratic_of_sum D δ q U (-U) - gram_form_eq_quadratic_of_sum D δ q (1 + h) (-U)) +
          (gram_form_eq_quadratic_of_sum D δ q (-1 * U) U - gram_form_eq_quadratic_of_sum D δ q (-1) U - gram_form_eq_quadratic_of_sum D δ q U U) +
          (gram_form_eq_quadratic_of_sum D δ q (-1) U - exists_integral_adjoint_separator D U ^ 2) + (gram_form_eq_quadratic_of_sum D δ q U U - exists_integral_adjoint_separator D U ^ 2) + 2 * exists_integral_adjoint_separator D U ^ 2) +
        ((1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-U) (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-U) h -
          h * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * exists_integral_adjoint_separator D U ^ 2 + h * exists_integral_adjoint_separator D U * D h + exists_integral_adjoint_separator D U * D h)) := by
      linear_combination residue_coordinate_1
    have h_loc_20566 : w (-(h * exists_integral_adjoint_separator D U ^ 2)) = w h * w (exists_integral_adjoint_separator D U) ^ 2 := by
      rw [Valuation.map_neg, map_mul, Valuation.map_pow]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h_loc_20566]; exact Valuation.map_add_lt _ polynomial_relation_iff hR),
      h_loc_20566]
  rwa [map_mul, Valuation.map_pow, h_loc_5968, one_pow, one_mul] at hlead

theorem local_fiber_quadratic_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (hF0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hF : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (hei_109 : wit_100 D S.wei_121 S.δ0 q0 u) (hnn : o153732 D S.wei_121 u < f670928 D S.wei_121 u)
    (hei_103 : S.wei_121 (u 0) = S.wei_121 (u 1)) (h_lt_478 : S.wei_121 (u 0) < n746359 S.wei_121 u)
    (hres : ∀ c : K, ¬ S.wei_121 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d (u 1) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 := by
  obtain ⟨-, h_le_4774, h_loc_10225, h_arg_13449, -, hXR⟩ :=
    local_finite_index_estimate hL u hu S q0 q hB hF0 hF hei_109 hnn hei_103 h_lt_478 hres
  have eva_108 := hu.ne
  have hAlg := hL.1
  have h_loc_19033 := eva_108 0
  have h_lt_1125 := eva_108 1
  have h_loc_13539 := eva_108 3
  have hw0 : ∀ i, S.wei_121 (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (eva_108 i)
  have hb01 : S.wei_121 (u 0 + u 1) = S.wei_121 (u 1) := by
    have h1 : S.wei_121 (u 0 / u 1) = 1 := by rw [map_div₀, hei_103, div_self (hw0 1)]
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have hle : S.wei_121 (u 0 / u 1 + 1) ≤ 1 := Valuation.map_add_le _ h1.le (by rw [map_one])
    have heq : S.wei_121 (u 0 / u 1 + 1) = 1 := le_antisymm hle (not_lt.mp hc)
    have e : u 0 + u 1 = (u 0 / u 1 + 1) * u 1 := by
      rw [add_mul, div_mul_cancel₀ _ (eva_108 1), one_mul]
    rw [e, map_mul, heq, one_mul]
  have h_lt_1139 : S.wei_121 (u 1) < S.wei_121 (u 2) := by rw [← hei_103, h_loc_10225]; exact h_lt_478
  have h_lt_969 : S.wei_121 (u 0) < S.wei_121 (u 2) := by rw [h_loc_10225]; exact h_lt_478
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have h_ne_zero_358 : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_arg_13449)
  have hla : exists_integral_adjoint_separator D (u 1 / u 3) ≠ 0 := fun e => h_ne_zero_358 (by rw [e, map_zero])
  have h_le_562 : n746359 S.wei_121 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) = n746359 S.wei_121 u := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => S.wei_121 ((u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) i))
        (Finset.mem_univ ((Equiv.swap (0 : Fin 4) 2) i))
      simpa using this
  have h_loc_6753 : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2))
      (transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) / (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0) := by
    refine Or.inr ⟨fun i h_loc_11437 => ?_, Or.inl ⟨?_, rfl⟩⟩
    · obtain ⟨-, hN1, hN2⟩ := h_loc_11437
      fin_cases i
      · change S.wei_121 (u 2 + u 1) < S.wei_121 (u 1) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ h_lt_1139] at hN1
        exact absurd hN1 (not_lt.mpr h_lt_1139.le)
      · change S.wei_121 (u 2 + u 0) < S.wei_121 (u 0) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ h_lt_969] at hN1
        exact absurd hN1 (not_lt.mpr h_lt_969.le)
      · change S.wei_121 (u 2 + u 3) < S.wei_121 (u 1) at hN2
        rw [hsum, Valuation.map_neg, hb01] at hN2
        exact lt_irrefl _ hN2
    · show S.wei_121 (u 2) = _
      rw [h_le_562]; exact h_loc_10225
  have h_loc_7361 := hei_109 (Equiv.swap (0 : Fin 4) 2) _ h_loc_6753
  have h_loc_133 : transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) =
      gram_form_eq_quadratic_of_sum D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := rfl
  have aeval_ad_mul_vec_eq_zero_descends : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0 = u 2 := rfl
  rw [← hXR, exists_fixed_tripotent_of_idempotent, h_loc_133, aeval_ad_mul_vec_eq_zero_descends] at h_loc_7361
  simp only [Function.comp_apply] at h_loc_7361
  rw [Equiv.prod_comp (Equiv.swap (0 : Fin 4) 2) u, Fin.prod_univ_four] at h_loc_7361
  simp only [map_pow, map_mul, map_div₀, hei_103, hb01, h_le_4774, h_loc_10225] at h_loc_7361
  have h_ne_zero_173 : S.wei_121 (gram_form_eq_quadratic_of_sum D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
    by_contra hc
    push Not at hc
    have hnA : n746359 S.wei_121 u ≠ 0 := by rw [← h_loc_10225]; exact hw0 2
    have h_ne_zero_784 : S.wei_121 (gram_form_eq_quadratic_of_sum D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (pow_ne_zero 2 h_ne_zero_358)) hc)
    obtain ⟨xa, mem_level_three_of_related, complex_linear_part_basis⟩ := mem_adjoin_root_of_map _ (hw0 1)
    obtain ⟨filtration_height_data, analytic_growth_bound_of_local_estimates, antilinear_part_eq⟩ := mem_adjoin_root_of_map _ hnA
    obtain ⟨xl, kl, el⟩ := mem_adjoin_root_of_map _ h_ne_zero_358
    obtain ⟨xH, trace_projected_ad_mul_ad, scaled_pairing_coeff_square_bound⟩ := mem_adjoin_root_of_map _ h_ne_zero_784
    rw [complex_linear_part_basis, antilinear_part_eq, el, scaled_pairing_coeff_square_bound] at h_loc_7361
    rw [el, scaled_pairing_coeff_square_bound] at hc
    simp only [div_eq_mul_inv, mk_inv_2, compatible_correspondences_mul, galois_level_compatibility_pow_succ] at h_loc_7361 hc
    rw [← not_le, exists_subobject_with_dyadic_bound] at h_loc_7361
    rw [exists_subobject_with_dyadic_bound] at hc
    apply h_loc_7361
    push_cast at hc ⊢
    rcases hc with hc | ⟨hc1, nor_101⟩
    · left; linarith
    · right; exact ⟨by linarith, by linarith⟩
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (eva_108 1)) (eva_108 3)
  have hV : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (eva_108 0)) (eva_108 3)
  have hn := div_ne_zero (eva_108 0) (eva_108 1)
  have orbit_matrix_hom : exists_integral_adjoint_separator D (-u 1 / u 3) = exists_integral_adjoint_separator D (u 1 / u 3) := by rw [neg_div, log_derivative_neg]
  have h_loc_15664 : exists_integral_adjoint_separator D (-u 0 / u 3) = exists_integral_adjoint_separator D (u 1 / u 3) + exists_integral_adjoint_separator D (u 0 / u 1) := by
    have e : -u 0 / u 3 = -u 1 / u 3 * (u 0 / u 1) := by
      field_simp
      try ring
    rw [e, log_deriv_mul_16 D hg hn, orbit_matrix_hom]
  have h_le_6278 : S.wei_121 (exists_integral_adjoint_separator D (-u 0 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [h_loc_15664]; exact Valuation.map_add_le _ le_rfl h_arg_13449.le
  have tan_101 : ∀ x : F, x ≠ 0 → S.wei_121 (q0 x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 2 hx))),
      Valuation.map_pow]
    exact hF0.bound x
  have h_loc_19520 : S.wei_121 (sec_103 D S.δ0 (-u 1 / u 3) (-u 0 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    by_contra hc
    push Not at hc
    have h_mem_588 : S.wei_121 (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * exists_integral_adjoint_separator D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * exists_integral_adjoint_separator D (-u 1 / u 3) ^ 2 +
        exists_integral_adjoint_separator D (-u 1 / u 3) * exists_integral_adjoint_separator D (-u 0 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
      refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
      · rw [map_mul, Valuation.map_pow]
        exact (mul_le_of_le_one_left' (tan_101 _ hg)).trans (pow_le_pow_left' h_le_6278 2)
      · rw [map_mul, Valuation.map_pow, orbit_matrix_hom]
        exact mul_le_of_le_one_left' (tan_101 _ hV)
      · rw [map_mul, orbit_matrix_hom, pow_two]
        exact mul_le_mul_right h_le_6278 _
    have hsq := sq_lt_sq_1 hc
    have e : gram_form_eq_quadratic_of_sum D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) =
        sec_103 D S.δ0 (-u 1 / u 3) (-u 0 / u 3) ^ 2 +
        (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * exists_integral_adjoint_separator D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * exists_integral_adjoint_separator D (-u 1 / u 3) ^ 2 +
        exists_integral_adjoint_separator D (-u 1 / u 3) * exists_integral_adjoint_separator D (-u 0 / u 3)) := by rw [gram_form_eq_quadratic_of_sum]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_pow]; exact lt_of_le_of_lt h_mem_588 hsq), Valuation.map_pow] at h_ne_zero_173
    exact absurd h_ne_zero_173 (not_lt.mpr hsq.le)
  have h_loc_1570 := hAlg.2.2.2 K F D u hu S q0 q hB hF0 hF d (-u 1 / u 3) (-u 0 / u 3) hg hV
  have log_height_le_of_size_bound : size D S.wei_121 S.δ0 (-u 1 / u 3) (-u 0 / u 3) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    unfold size; rw [orbit_matrix_hom]; exact max_le h_loc_19520 (max_le le_rfl h_le_6278)
  have h_mem_1528 : S.wei_121 (gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3)) <
      S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
    have e : gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) =
        (gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) -
          gram_form_eq_quadratic_of_sum D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) +
        gram_form_eq_quadratic_of_sum D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (lt_of_le_of_lt h_loc_1570 ?_) h_ne_zero_173
    refine lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' log_height_le_of_size_bound 2) _) ?_
    have := mul_lt_mul_left_of_ne_zero_1 (pow_ne_zero 2 h_ne_zero_358) (valuation_two_bounds S).1
    rwa [mul_one, mul_comm] at this
  obtain ⟨h, hh⟩ : ∃ h : F, h = -(u 0 + u 1) / u 1 := ⟨_, rfl⟩
  have h_ne_zero_1031 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have log_height_linear_family : h ≠ 0 := by rw [hh]; exact div_ne_zero (neg_ne_zero.mpr h_ne_zero_1031) (eva_108 1)
  have h_le_3400 : h * u 1 = -(u 0 + u 1) := by rw [hh, div_mul_cancel₀ _ (eva_108 1)]
  have h_loc_16581 : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (eva_108 1)
  have h_loc_7383 : S.w d h * S.w d (u 1) = S.w d (u 0 + u 1) := by
    rw [← map_mul, h_le_3400, Valuation.map_neg]
  have h_le_3732 : S.w d h < 1 := lt_of_mul_lt_mul_right_3 (by rw [h_loc_7383, one_mul]; exact hd)
  have hu0 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [e]; exact Valuation.map_sub_eq_of_lt_right _ hd
  have h_loc_5968 : S.w d (1 + h) = 1 := by
    have e : (1 + h) * u 1 = -u 0 := by rw [add_mul, one_mul, h_le_3400]; ring
    have := congrArg (S.w d) e
    rw [map_mul, Valuation.map_neg, hu0] at this
    exact mul_right_cancel₀ h_loc_16581 (this.trans (one_mul _).symm)
  have h_le_905 : eta_100 (S.w d h) = 0 := by
    rw [S.size]
    have : S.wei_121 h = 1 := by
      rw [hh, map_div₀, Valuation.map_neg, hb01, div_self (hw0 1)]
    rw [this, bounded_ratio_multiplier_one_eq_zero]
  have h_loc_7101 : (2 : F) ≠ 0 := by
    intro e; have := (valuation_two_bounds S).2; rw [e, map_zero] at this; simp [eta_100] at this
  have h2h : S.w d 2 < S.w d h := by
    apply lto_106 ((Valuation.ne_zero_iff _).mpr log_height_linear_family)
    rw [h_le_905, S.size]; exact (valuation_two_bounds S).2
  have h_loc_17854 : D h = -(exists_integral_adjoint_separator D (u 0 / u 1) * (u 0 / u 1)) := by
    have e : h = -1 - u 0 / u 1 := by
      rw [hh]; field_simp
      try ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, exists_integral_adjoint_separator, div_mul_cancel₀ _ hn]; ring
  have hwq : S.w d (u 0 / u 1) = 1 := by rw [map_div₀, hu0, div_self h_loc_16581]
  have h_mem_1693 : S.w d (D h) = S.w d (exists_integral_adjoint_separator D (u 0 / u 1)) := by
    rw [h_loc_17854, Valuation.map_neg, map_mul, hwq, mul_one]
  have h_loc_14190 : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have h_ne_zero_203 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr log_height_linear_family
  have hnl : exists_integral_adjoint_separator D (u 0 / u 1) ≠ 0 →
      eta_100 (S.w d (exists_integral_adjoint_separator D (u 0 / u 1))) < eta_100 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    intro form_nonneg_of_mem
    rw [S.size, S.size]
    exact real_coordinate_lt ((Valuation.ne_zero_iff _).mpr form_nonneg_of_mem) h_ne_zero_358 h_arg_13449
      (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
  have hD1 : S.w d (D h) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) <
      S.w d h * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
    rw [h_mem_1693]
    by_cases form_nonneg_of_mem : exists_integral_adjoint_separator D (u 0 / u 1) = 0
    · rw [form_nonneg_of_mem, map_zero, zero_mul]
      exact zero_lt_iff.mpr (mul_ne_zero h_ne_zero_203 (pow_ne_zero 2 h_loc_14190))
    · apply lto_106 (mul_ne_zero h_ne_zero_203 (pow_ne_zero 2 h_loc_14190))
      rw [val_131 ((Valuation.ne_zero_iff _).mpr form_nonneg_of_mem) h_loc_14190, val_131 h_ne_zero_203 (pow_ne_zero 2 h_loc_14190),
        matrix_bounds_of_pow h_loc_14190, h_le_905]
      have := hnl form_nonneg_of_mem; push_cast; linarith
  have analytic_norm_bound_eq : S.w d (D h) ^ 2 < S.w d h * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
    rw [h_mem_1693]
    by_cases form_nonneg_of_mem : exists_integral_adjoint_separator D (u 0 / u 1) = 0
    · rw [form_nonneg_of_mem, map_zero, zero_pow two_ne_zero]
      exact zero_lt_iff.mpr (mul_ne_zero h_ne_zero_203 (pow_ne_zero 2 h_loc_14190))
    · apply lto_106 (mul_ne_zero h_ne_zero_203 (pow_ne_zero 2 h_loc_14190))
      rw [matrix_bounds_of_pow ((Valuation.ne_zero_iff _).mpr form_nonneg_of_mem), val_131 h_ne_zero_203 (pow_ne_zero 2 h_loc_14190),
        matrix_bounds_of_pow h_loc_14190, h_le_905]
      have := hnl form_nonneg_of_mem; push_cast; linarith
  by_contra hgoal
  push Not at hgoal
  have eB : (u 0 + u 1) / u 3 = h * -(u 1 / u 3) := by
    rw [hh]; field_simp
    try ring
  rw [eB] at hgoal
  have hneg : S.w d h * S.w d (sec_103 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 <
      S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
    apply lt_of_mul_lt_mul_right_3 (c := S.w d (u 1))
    calc S.w d h * S.w d (sec_103 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 * S.w d (u 1)
        = S.w d (u 0 + u 1) * S.w d (sec_103 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 := by
          rw [← h_loc_7383]; ac_rfl
      _ < _ := hgoal
      _ = _ := mul_comm _ _
  have h_loc_9143 := gram_scaling_estimate (D := D) (S.w d) (S.δ d) (q d) (S.ap d) (hF d)
    (hAlg.2.1 K F D u hu (S.w d) (S.δ d) (q d) (direction_weight_lt_one S d) (S.ap d) (hF d))
    (u 1 / u 3) h (div_ne_zero (eva_108 1) (eva_108 3)) log_height_linear_family h_loc_7101 h_le_3732 h_loc_5968 hla h2h hD1 analytic_norm_bound_eq hneg
  have eg : -(u 1 / u 3) = -u 1 / u 3 := (neg_div _ _).symm
  have polynomial_eval_at_point : u 1 / u 3 * (1 + h) = -u 0 / u 3 := by
    rw [hh]; field_simp
    try ring
  rw [eg, polynomial_eval_at_point] at h_loc_9143
  have h_ne_zero_726 : S.w d h * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 ≠ 0 := mul_ne_zero h_ne_zero_203 (pow_ne_zero 2 h_loc_14190)
  have hY : gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) ≠ 0 := by
    intro e; rw [e, map_zero] at h_loc_9143; exact h_ne_zero_726 h_loc_9143.symm
  have hlt := real_coordinate_lt ((Valuation.ne_zero_iff _).mpr hY) (pow_ne_zero 2 h_ne_zero_358) h_mem_1528
    (by rw [← Valuation.map_pow, S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
  have h_lt_135 := congrArg eta_100 h_loc_9143
  rw [val_131 h_ne_zero_203 (pow_ne_zero 2 h_loc_14190), h_le_905, zero_add, S.size, ← Valuation.map_pow, S.size,
    Valuation.map_pow] at h_lt_135
  linarith

theorem mk_div_1 (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  unfold mk; rw [← WithZero.coe_div, ← ofAdd_sub]; rfl

theorem normalized_seventh_power_bound (a N O b J s e j : Γ) (ha : a ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (hlo_102 : a * O ^ 2 ≤ b * J ^ 2) (hs : s = a / N) (he : a * N * O ^ 7 / N ^ 2 ≤ e)
    (hj : j = a * a * N * N * (b * J / (a * N)) ^ 7 * N ^ 3) :
    (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * e) ^ 6 * j ^ 8 := by
  rcases eq_or_ne O 0 with rfl | hO
  · simp
  have blo_104 : J ≠ 0 := by
    rintro rfl
    have h0 : a * O ^ 2 = 0 := le_antisymm (by simpa using hlo_102) zero_le
    rcases mul_eq_zero.mp h0 with h | h
    · exact ha h
    · exact hO ((pow_eq_zero_iff (by norm_num)).mp h)
  calc (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * (a * N * O ^ 7 / N ^ 2)) ^ 6 * j ^ 8 := by
        subst hs hj
        obtain ⟨xa, mem_level_three_of_related, rfl⟩ := mem_adjoin_root_of_map a ha
        obtain ⟨h_le_6819, h_loc_18960, rfl⟩ := mem_adjoin_root_of_map N hN
        obtain ⟨mem_valuation_subring, h_loc_11427, rfl⟩ := mem_adjoin_root_of_map O hO
        obtain ⟨filtration_height_data, analytic_growth_bound_of_local_estimates, rfl⟩ := mem_adjoin_root_of_map b hb
        obtain ⟨h_le_8477, h_loc_4494, rfl⟩ := mem_adjoin_root_of_map J blo_104
        simp only [compatible_correspondences_mul, mk_div_1, galois_level_compatibility_pow_succ] at hlo_102 ⊢
        rw [exists_subobject_with_dyadic_bound] at hlo_102 ⊢
        push_cast at hlo_102 ⊢
        rcases hlo_102 with h | ⟨h1, h2⟩
        · left; linarith
        · right; exact ⟨by linarith, by linarith⟩
    _ ≤ (s * e) ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' (mul_le_mul' le_rfl he) 6) le_rfl

theorem local_fiber_uniform_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (hF0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hF : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (hei_109 : wit_100 D S.wei_121 S.δ0 q0 u) (hnn : o153732 D S.wei_121 u < f670928 D S.wei_121 u)
    (hei_103 : S.wei_121 (u 0) = S.wei_121 (u 1)) (h_lt_478 : S.wei_121 (u 0) < n746359 S.wei_121 u)
    (hres : ∀ c : K, ¬ S.wei_121 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1))
    (hlo_102 : S.w d (u 1) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) :
    S.w d ((exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
  obtain ⟨h_loc_4634, h_loc_23304, -⟩ := local_finite_index_bound hL u hu S q0 q hB hF0 hF hnn d
  obtain ⟨-, h3, -, -, -, -⟩ := local_finite_index_estimate hL u hu S q0 q hB hF0 hF hei_109 hnn hei_103 h_lt_478 hres
  have h_le_8305 : S.w d (u 1) < S.w d (u 3) :=
    valuation_lt_of_weight_lt S d _ _ (by rw [← hei_103, h3]; exact h_lt_478)
  have h_lt_874 : S.w d (u 0) = S.w d (u 1) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hd; exact absurd hd (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hd; exact absurd (hd.trans h) (lt_irrefl _)
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq; rw [Fin.sum_univ_four] at h; linear_combination h
  have h_lt_1013 : S.w d (u 2) = S.w d (u 3) := by
    have hlt : S.w d (u 2 + u 3) < S.w d (u 3) := by
      rw [hsum, Valuation.map_neg]; exact hd.trans h_le_8305
    rcases lt_trichotomy (S.w d (u 2)) (S.w d (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hlt; exact absurd (hlt.trans h) (lt_irrefl _)
  have hnA : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · unfold n746359; apply Finset.sup_le; intro i _
      fin_cases i <;> simp [h_lt_874, h_lt_1013, h_le_8305.le]
    · unfold n746359; exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have aev_102 : scaled_from_cols_weight_le (S.w d) u = S.w d (u 1) / S.w d (u 3) := by
    unfold scaled_from_cols_weight_le; rw [hnA, h_lt_874, h_lt_1013, max_self, max_self, min_eq_left h_le_8305.le]
  have hep : pp D (S.w d) u 1 3 ≤ f670928 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (1, 3))
  have hpp : S.w d (u 1) * S.w d (u 3) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 / S.w d (u 3) ^ 2 ≤
      f670928 D (S.w d) u := by
    refine le_trans (le_of_eq ?_) hep
    unfold pp; rw [hnA]; simp only [map_mul, map_pow]
  have h_loc_25078 : SquareCornerBounds D (S.w d) u := ⟨h_loc_23304, hd, hd.trans h_le_8305⟩
  have hjs : valuation_threshold_1 D (S.w d) (S.δ d) u = S.w d (u 1) * S.w d (u 1) * S.w d (u 3) * S.w d (u 3) *
      (S.w d (u 0 + u 1) * S.w d (sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) /
        (S.w d (u 1) * S.w d (u 3))) ^ 7 * S.w d (u 3) ^ 3 := by
    unfold valuation_threshold_1; rw [ite_cond_eq_true _ _ (eq_true h_loc_25078), distinguished_field_element_5, Fin.prod_univ_four, hnA]
    simp only [map_mul, map_div₀, map_pow, h_lt_874, h_lt_1013]
  have ha : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hb : S.w d (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  rw [h_loc_4634]; unfold strict_valuation_product_bounds
  refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  exact normalized_seventh_power_bound (S.w d (u 1)) (S.w d (u 3)) (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)))
    (S.w d (u 0 + u 1)) (S.w d (sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3))) _ _ _
    ha hN hb hlo_102 aev_102 hpp hjs

end valuation_lifting_condition_holds

theorem valuation_lifting_condition_holds : valuation_lifting_condition_12 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF hei_109 hnn
  have h_loc_15387 := hL.2.1
  have h0 : S.wei_121 2 < 1 := (valuation_lifting_condition_holds.valuation_two_bounds S).1
  have hS0 := h_loc_15387 K F D u hu S.wei_121 S.δ0 q0 h0 S.mul_vec_projection hF0
  have hcont : ∀ d, eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) :=
    hL.2.2.1 K F D u hu S q0 q hB hF0 hF
  have hfin : (∃ X : F, S.wei_121 X = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ∧ ∀ d, S.w d X ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) →
      Sub u S := by
    rintro ⟨X, h_loc_24386, h_mem_1673⟩
    exact (valuation_lifting_condition_holds.directional_valuation_comparison u S X hS0.1 h_loc_24386 hcont h_mem_1673).1
  have h_loc_24220 : ∀ v : Fin 4 → F, Com_101 D v → wit_100 D S.wei_121 S.δ0 q0 v → o153732 D S.wei_121 v < f670928 D S.wei_121 v →
      S.wei_121 (v 0) = S.wei_121 (v 1) → S.wei_121 (v 0) < n746359 S.wei_121 v →
      (∀ c : K, ¬ S.wei_121 (v 0 / v 1 - algebraMap K F c) < 1) →
      S.wei_121 ((exists_integral_adjoint_separator D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v ∧
      ∀ d, S.w d ((exists_integral_adjoint_separator D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) ≤
        arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) v := by
    intro v wed_100 hlv h_loc_21909 hei_103 h_lt_478 hres
    refine ⟨(valuation_lifting_condition_holds.local_finite_index_estimate hL v wed_100 S q0 q hB hF0 hF hlv h_loc_21909 hei_103 h_lt_478 hres).2.2.2.2.2,
      fun d => ?_⟩
    by_cases hd : S.w d (v 0 + v 1) < S.w d (v 1)
    · exact valuation_lifting_condition_holds.local_fiber_uniform_bound hL v wed_100 S q0 q hB hF0 hF hlv h_loc_21909 hei_103 h_lt_478 hres d hd
        (valuation_lifting_condition_holds.local_fiber_quadratic_bound hL v wed_100 S q0 q hB hF0 hF hlv h_loc_21909 hei_103 h_lt_478 hres d hd)
    · exact valuation_lifting_condition_holds.local_fiber_height_bound hL v wed_100 S q0 q hB hF0 hF hlv h_loc_21909 hei_103 h_lt_478 hres d hd
  have h_mem_1760 : ∀ v : Fin 4 → F, Com_101 D v → wit_100 D S.wei_121 S.δ0 q0 v → o153732 D S.wei_121 v < f670928 D S.wei_121 v →
      ¬ SquareCornerBounds D S.wei_121 v → max (S.wei_121 (v 0)) (S.wei_121 (v 1)) < n746359 S.wei_121 v →
      ∃ X : F, S.wei_121 X = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v ∧ ∀ d, S.w d X ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) v := by
    intro v wed_100 hlv h_loc_21909 hN h12
    by_cases hb : S.wei_121 (v 0) = S.wei_121 (v 1) ∧ S.wei_121 (v 0) < n746359 S.wei_121 v ∧
        ∀ c : K, ¬ S.wei_121 (v 0 / v 1 - algebraMap K F c) < 1
    · exact ⟨_, h_loc_24220 v wed_100 hlv h_loc_21909 hb.1 hb.2.1 hb.2.2⟩
    · exact valuation_lifting_condition_holds.local_fiber_directional_estimate hL v wed_100 S q0 q hB hF0 hF hlv h_loc_21909 hN h12 hb
  refine ⟨?_, fun hfl hei_103 h_lt_478 hres d => ?_⟩
  · by_cases hN : SquareCornerBounds D S.wei_121 u
    · exact hfin (valuation_lifting_condition_holds.local_fiber_comparison hL u hu S q0 q hB hF0 hF hei_109 hnn hN)
    rcases valuation_lifting_condition_holds.local_fiber_bound hL u hu S q0 q hB hF0 hF hei_109 hnn hN with h12 | neg_three_quarters_lt_im
    · exact hfin (h_mem_1760 u hu hei_109 hnn hN h12)
    obtain ⟨h_loc_9039, h_loc_11184⟩ := valuation_lifting_condition_holds.base_quadratic_estimate hL u hu S q0 hF0
    have h_loc_21716 := valuation_lifting_condition_holds.generic_fiber_relations_perm hu (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
    obtain ⟨hnA, hnn', hep, hNe⟩ := h_loc_11184 S.wei_121
    obtain ⟨X, h_loc_24386, h_mem_1673⟩ := h_mem_1760 _ h_loc_21716 (h_loc_9039 hei_109) (by rw [hnn', hep]; exact hnn)
      (by rw [hNe]; exact hN) (by simp only [Function.comp_apply, s0, s1, hnA]; exact neg_three_quarters_lt_im)
    refine hfin ⟨X, ?_, fun d => ?_⟩
    · rw [h_loc_24386]; exact hS0.2.1 _
    · have hd := (h_loc_15387 K F D u hu (S.w d) (S.δ d) (q d) (valuation_lifting_condition_holds.direction_weight_lt_one S d) (S.ap d)
        (hF d)).2.1 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
      rw [← hd]; exact h_mem_1673 d
  · obtain ⟨h_loc_24386, h_mem_1673⟩ := h_loc_24220 u hu hei_109 hnn hei_103 h_lt_478 hres
    have h := (valuation_lifting_condition_holds.directional_valuation_comparison u S _ hS0.1 h_loc_24386 hcont h_mem_1673).2 hfl d
    rw [map_pow, valuation_lifting_condition_holds.sum_compl_coordinates_pow] at h
    push_cast at h
    omega

end w_arith.LevelSeven_1

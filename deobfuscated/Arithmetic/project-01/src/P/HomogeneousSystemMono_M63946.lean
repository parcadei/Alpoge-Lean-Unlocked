import P.TypeARootRelations_M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem exists_local_integral_chart {α : Type} (p : α → Prop) (n : ℕ) (h : ∀ Z : Finset α, (∀ z ∈ Z, p z) → Z.card ≤ n) :
    ∃ Z : Finset α, Z.card ≤ n ∧ ∀ z, p z → z ∈ Z := by
  have hf : {z | p z}.Finite := by
    by_contra hi
    obtain ⟨Z, int_109, hc⟩ := Set.Infinite.exists_subset_card_eq hi (n + 1)
    have := h Z fun z hz => int_109 hz
    omega
  exact ⟨hf.toFinset, h _ fun z hz => hf.mem_toFinset.1 hz, fun z hz => hf.mem_toFinset.2 hz⟩

private theorem homogeneous_system_mono {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) (x : L) (h0 : exi_113 H x ≠ 0) :
    ((exi_113 H x).Splits → (exi_113 G x).Splits) ∧ homogeneous_system_of_integral_extension G x ⊆ homogeneous_system_of_integral_extension H x := by
  have hd : exi_113 G x ∣ exi_113 H x := Polynomial.map_dvd _ h
  refine ⟨fun hs => hs.of_dvd h0 hd, fun y hy => ?_⟩
  unfold homogeneous_system_of_integral_extension at hy ⊢
  exact Multiset.mem_toFinset.2 (Multiset.mem_of_le (roots.le_of_dvd h0 hd) (Multiset.mem_toFinset.1 hy))

theorem e2 : absolute_value_bound_condition → binary_polynomial_fiber_criterion → card_common_zeros_le_of_not_dvd → exists_small_irreducible_factor_set_1 → curve_critical_locus_bound → binary_relation_polynomials → double_block_equiv := by
  intro field_condition_7 field_condition_imp c2 polynomial_reduction_of_finite_count polynomial_criterion_of_valuation_bounds determinant_product_equations_of_pos K L _ _ _ _ S EvenAutomorphicFunctionConditions O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨⟨⟨h_loc_2794, height_bound_scaled_monomial, -⟩, -⟩, ⟨c₁, d₁, n₁⟩, ⟨c₂, d₂, n₂⟩, ⟨-, -, X₁, hX₁, r₁⟩, ⟨-, -, X₂, hX₂, r₂⟩, -, -, eva_108⟩ := hD
  have ope_100 := fun G : L[X][X] => field_condition_7 L S.P.m S.P.m 0 0 G 0
  have eval_eq_sum_of_degree_cover : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (ope_100 G).2.2.2.2.2.2.1 (x, y)
  have c₁' := (ope_100 O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have c₂' := (ope_100 O₂).2.2.2.2.2.2.2.2.2.1 _ c₂
  have h_loc_23352 : bivariate_degree_1 (swap O₂) = degree_of_var_sub_const_le_one O₂ := (ope_100 O₂).2.2.2.2.2.2.2.2.1
  have hm := S.P.thr_100
  have hN : 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : 8 * S.P.m ^ 2 * S.P.s₁ ^ 2 = 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) := by ring
    omega
  obtain ⟨h_arg_14551, g₁₁, h_arg_2410⟩ := determinant_product_equations_of_pos K L S τ₁ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₂₁, g₂₁, h_arg_2596⟩ := determinant_product_equations_of_pos K L S τ₂ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₁₂, g₁₂, h_arg_7429⟩ := determinant_product_equations_of_pos K L S τ₁ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨h_arg_5136, g₂₂, h_arg_9525⟩ := determinant_product_equations_of_pos K L S τ₂ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨B₁, b₁, f₁⟩ := polynomial_criterion_of_valuation_bounds L S.P.m O₁ c₁
  obtain ⟨B₂, b₂, f₂⟩ := polynomial_criterion_of_valuation_bounds L S.P.m (swap O₂) c₂'
  obtain ⟨T₁, t₁, z₁⟩ := (polynomial_reduction_of_finite_count L S.P.m EvenAutomorphicFunctionConditions h_loc_2794 height_bound_scaled_monomial).2
  obtain ⟨T₂, t₂, z₂⟩ := (polynomial_reduction_of_finite_count L S.P.m (swap EvenAutomorphicFunctionConditions) (by simpa using h_loc_2794) ((ope_100 EvenAutomorphicFunctionConditions).2.2.2.1.1 height_bound_scaled_monomial)).2
  obtain ⟨I, hI, mem_prime_ideal_iff_dvd⟩ := exists_local_integral_chart (fun z : L × L => ¬ Associated O₁ O₂ ∧ ev O₁ z = 0 ∧ ev O₂ z = 0)
    (S.P.m ^ 2 * (S.P.m + S.P.m)) fun Z int_109 => by
      rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · simp
      · exact c2 L S.P.m _ _ O₁ O₂ Z c₁ ⟨c₂.2.2.1, c₂.2.2.2.2⟩
          (fun h => (int_109 z hz).1 (c₁.1.associated_of_dvd c₂.1 h)) fun z hz => (int_109 z hz).2
  set Z := X₁ ∪ X₂ ∪ h_arg_14551 ∪ G₂₁ ∪ G₁₂ ∪ h_arg_5136 ∪ I with int_109
  set ternary_matrix := Z.image Prod.snd ∪ B₂ ∪ T₂ with scale_eq
  have ad_cube_apply_eq_ad_apply : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
  have h_le_8444 : ternary_matrix.card ≤ S.P.log_growth_bound_1 := by
    have u := fun a b : Finset (L × L) => card_union_le a b
    have a₁ := u X₁ X₂
    have a₂ := u (X₁ ∪ X₂) h_arg_14551
    have a₃ := u (X₁ ∪ X₂ ∪ h_arg_14551) G₂₁
    have a₄ := u (X₁ ∪ X₂ ∪ h_arg_14551 ∪ G₂₁) G₁₂
    have a₅ := u (X₁ ∪ X₂ ∪ h_arg_14551 ∪ G₂₁ ∪ G₁₂) h_arg_5136
    have a₆ : Z.card ≤ _ := u (X₁ ∪ X₂ ∪ h_arg_14551 ∪ G₂₁ ∪ G₁₂ ∪ h_arg_5136) I
    have a₇ : (Z.image Prod.snd).card ≤ Z.card := card_image_le
    have a₈ := card_union_le (Z.image Prod.snd) B₂
    have a₉ : ternary_matrix.card ≤ _ := card_union_le (Z.image Prod.snd ∪ B₂) T₂
    have e₁ : S.P.log_growth_bound_1 = 2 * (8 * S.P.m ^ 4 * S.P.M * S.P.E) + 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) + 8 * S.P.m ^ 3 := by
      unfold HomogeneousEliminationData.log_growth_bound_1; ring
    have e₂ : S.P.m ^ 2 * (S.P.m + S.P.m) = 2 * S.P.m ^ 3 := by ring
    omega
  refine ⟨ternary_matrix.biUnion (homogeneous_system_of_integral_extension (swap O₁)) ∪ B₁ ∪ T₁, ?_, fun x hx n hd => ?_⟩
  · have a₁ := card_biUnion_le_card_mul ternary_matrix (homogeneous_system_of_integral_extension (swap O₁)) S.P.m fun y _ => (field_condition_imp L _ _ y c₁').2.1.trans c₁'.2.2.2.2
    have a₂ := card_union_le (ternary_matrix.biUnion (homogeneous_system_of_integral_extension (swap O₁))) B₁
    have a₃ := card_union_le (ternary_matrix.biUnion (homogeneous_system_of_integral_extension (swap O₁)) ∪ B₁) T₁
    have a₄ : ternary_matrix.card * S.P.m ≤ S.P.log_growth_bound_1 * S.P.m := Nat.mul_le_mul_right _ h_le_8444
    have a₅ : 8 * S.P.m ^ 3 ≤ S.P.log_growth_bound_1 := Nat.le_add_left _ _
    have a₆ : S.P.log_growth_bound_1 ≤ S.P.log_growth_bound_1 * S.P.m := Nat.le_mul_of_pos_right _ (by omega)
    have e : 3 * S.P.m * S.P.log_growth_bound_1 = 3 * (S.P.log_growth_bound_1 * S.P.m) := by ring
    omega
  simp only [mem_union, not_or, mem_biUnion, not_exists, not_and] at hx
  obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
  obtain ⟨sp, -, dp, -⟩ := (exists_wronskian_product_bounds EvenAutomorphicFunctionConditions (n + 1) x).1 hd
  obtain ⟨q₁, q₂⟩ := homogeneous_system_mono d₁ x (z₁ x hx₃)
  have h_loc_3098 : ∀ y ∈ homogeneous_system_of_integral_extension O₁ x, ev O₁ (x, y) = 0 := fun y hy => ((field_condition_imp L _ _ x c₁).2.2 y).1 hy
  have h_loc_11235 : ∀ y, ∀ x' ∈ homogeneous_system_of_integral_extension (swap O₂) y, ev O₂ (x', y) = 0 := fun y x' h => by
    rw [← eval_eq_sum_of_degree_cover]; exact ((field_condition_imp L _ _ y c₂').2.2 x').1 h
  have off : ∀ y ∈ homogeneous_system_of_integral_extension O₁ x, (∀ x', (x', y) ∉ Z) ∧ y ∉ B₂ ∧ y ∉ T₂ := by
    intro y hy
    have : y ∉ ternary_matrix := fun h => hx₁ y h (((field_condition_imp L _ _ y c₁').2.2 x).2 (by rw [eval_eq_sum_of_degree_cover]; exact h_loc_3098 y hy))
    simp only [scale_eq, mem_union, not_or] at this
    exact ⟨fun x' h => this.1.1 (mem_image.2 ⟨_, h, rfl⟩), this.1.2, this.2⟩
  have valuation_bound_of_not_integral : ∀ y ∈ homogeneous_system_of_integral_extension O₁ x, (homogeneous_system_of_integral_extension (swap O₂) y).card = degree_of_var_sub_const_le_one O₂ ∧ ∀ x' ∈ homogeneous_system_of_integral_extension (swap O₂) y, Wro_100 EvenAutomorphicFunctionConditions n x' := by
    intro y hy
    obtain ⟨-, h_exists_141, -, h_diff_66⟩ := (exists_wronskian_product_bounds EvenAutomorphicFunctionConditions n y).1 (dp y (q₂ hy))
    obtain ⟨q₃, h_loc_24714⟩ := homogeneous_system_mono (_root_.map_dvd swap d₂) y (z₂ y (off y hy).2.2)
    exact ⟨h_loc_23352 ▸ f₂ y (off y hy).2.1 (q₃ h_exists_141), fun x' h => h_diff_66 x' (h_loc_24714 h)⟩
  have h_loc_7321 := f₁ x hx₂ (q₁ sp)
  refine ⟨⟨h_loc_7321, fun y hy => (valuation_bound_of_not_integral y hy).1⟩, ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (homogeneous_system_of_integral_extension O₁ x).card by have := c₁.2.2.2.1; omega)
    by_cases h1 : degree_of_var_sub_const_le_one O₂ = 1
    · obtain ⟨x', hx'⟩ := card_pos.1 (show 0 < (homogeneous_system_of_integral_extension (swap O₂) y).card by rw [(valuation_bound_of_not_integral y hy).1]; omega)
      refine ⟨x', ⟨y, hy, hx'⟩, ?_⟩
      rintro rfl
      exact (off y hy).1 x' (mem_union_right _ (mem_prime_ideal_iff_dvd _ ⟨fun h => eva_108 ⟨h1, h⟩, h_loc_3098 y hy, h_loc_11235 y x' hx'⟩))
    · obtain ⟨x', hx', h⟩ := exists_mem_ne (show 1 < (homogeneous_system_of_integral_extension (swap O₂) y).card by
        have := c₂.2.1; rw [(valuation_bound_of_not_integral y hy).1]; omega) x
      exact ⟨x', ⟨y, hy, hx'⟩, h⟩
  · have o := (off y hy).1
    simp only [int_109, mem_union, not_or] at o
    refine ⟨⟨r₁ _ (h_loc_3098 y hy) (o x).1.1.1.1.1.1, fun a b =>
      ⟨h_arg_2410 _ (h_loc_3098 y hy) (o x).1.1.1.1.2 a b, h_arg_2596 _ (h_loc_3098 y hy) (o x).1.1.1.2 a b⟩⟩, fun x' hx' =>
      ⟨⟨r₂ _ (h_loc_11235 y x' hx') (o x').1.1.1.1.1.2, fun a b =>
        ⟨h_arg_7429 _ (h_loc_11235 y x' hx') (o x').1.1.2 a b, h_arg_9525 _ (h_loc_11235 y x' hx') (o x').1.2 a b⟩⟩, (valuation_bound_of_not_integral y hy).2 x' hx'⟩⟩

end NumberFieldPolynomials_1.RationalBoxApproximation

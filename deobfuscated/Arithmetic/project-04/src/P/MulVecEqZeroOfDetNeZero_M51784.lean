import P.TypeARootRelations_M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

omit [NumberField K] in
private theorem mul_vec_eq_derivative_sum (τ : FinitePlaceAffineData K L) (s : K →+* L) (x : L) :
    (fun w => (s (τ.c w))⁻¹ * x + -s (τ.a w) / s (τ.c w)) = τ.u s x := funext fun w => by unfold FinitePlaceAffineData.u; ring

private theorem exists_same_power_classes_generated (of_chordal_distance : finite_place_discrepancy_triangle_inequality) (S : ResidueDerivationData K L) : 0 < S.Λ.wt ∧ 0 ≤ S.U ∧
    ∀ (A : RelativeDifferentialPointData L S.P S.U) (s : K →+* L), A.AuxiliarySizeBounds s S.X S.t → ∀ x ∈ S.X,
      S.P.s₀ * A.hh (s x) ≤ S.U ∧ S.P.s₁ * A.hh (s x) ≤ S.U ∧ S.P.s₀ * A.hh (s (S.t x)) ≤ S.U := by
  have hU : (1 : ℝ) ≤ S.U := le_trans (by exact_mod_cast finrank_pos) S.hU
  have h0 : 0 ≤ S.Λ.wt := sum_nonneg fun w hw => ((of_chordal_distance K L S.s S.s' S.P.p₀ S.P.D S.Λ 0 0 0).1 w hw).le
  refine ⟨h0.lt_of_ne fun h => by have := S.hwt; rw [← h] at this; linarith, by linarith, fun A s f x hx => ?_⟩
  obtain ⟨f₁, f₂, f₃⟩ := f x hx
  have hs₀ : 0 < S.P.s₀ := Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
  have hM : 0 < S.P.M := by have := S.P.hM; omega
  have hm : 0 < S.P.m := by have := S.P.thr_100; omega
  have hE : S.P.s₁ ≤ S.P.E := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) S.P.hE
  have a : (S.P.s₀ : ℝ) ≤ S.P.E * S.P.s₀ := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (by have := S.P.hs₁; omega)
  have b : (S.P.s₁ : ℝ) ≤ S.P.E * S.P.s₀ := by exact_mod_cast hE.trans (Nat.le_mul_of_pos_right _ hs₀)
  refine ⟨(mul_le_mul_of_nonneg_right a (A.nonneg _)).trans f₃, (mul_le_mul_of_nonneg_right b (A.nonneg _)).trans f₃, ?_⟩
  rw [f₂, A.mul _ f₁]
  linarith

private theorem mat_110 (of_chordal_distance : finite_place_discrepancy_triangle_inequality) (S : ResidueDerivationData K L) {τ : FinitePlaceAffineData K L} {A : Finset K} (h : S.admissible_field_set τ A)
    (c : FinitePlace L → L) : (S.P.m + 1) * S.Λ.wt ≤ 2 * ∑ x ∈ A.image S.s, S.Λ.finite_place_discrepancy S.P.D (τ.u S.s x) c := by
  have dist := of_chordal_distance K L S.s S.s' S.P.p₀ S.P.D S.Λ
  rw [sum_image fun a _ b _ e => S.s.injective e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => (dist (τ.u S.s (S.s a)) c 0).2.2.2.2) zero_le_two)
  simp only [sum_filter]
  rw [sum_comm, ScaledFiltrationCompatibility.wt, mul_sum, mul_sum]
  refine sum_le_sum fun w hw => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ((dist 0 0 0).1 w hw).le
  have a := h.2.2 w hw (c w)
  have b := card_filter_add_card_filter_not (s := A) fun a => exi_103 w ![τ.u S.s (S.s a) w, 1] ![c w, 1] < 1
  have e := h.2.1
  exact_mod_cast (by omega : S.P.m + 1 ≤ 2 * (A.filter fun a => ¬ exi_103 w ![τ.u S.s (S.s a) w, 1] ![c w, 1] < 1).card)

private theorem false_of_weight_bounds {j r n U Q wt T B : ℝ} (hr : 0 < r) (hwt : 0 < wt) (hn : 0 ≤ n) (hT : 0 < T) (hj : 0 ≤ j)
    (hU : U ≤ Q * wt) (h : j * B ≤ 16 * r * n * U) (hB : r * wt ≤ T * B) (hlt : 16 * T * Q * n < j) : False := by
  have a : j * (r * wt) ≤ j * (T * B) := by gcongr
  have b : T * (j * B) ≤ T * (16 * r * n * (Q * wt)) := mul_le_mul_of_nonneg_left (h.trans (by gcongr)) hT.le
  have c : 16 * T * Q * n * (r * wt) < j * (r * wt) := mul_lt_mul_of_pos_right hlt (by positivity)
  nlinarith

end

theorem valuation_le_of_power_ratio_mem : finite_place_chordal_distance_properties → finite_place_discrepancy_triangle_inequality → local_evaluation_statistic_eq_zero → dedekind_integrality_condition_5 → absolute_value_bound_condition → absolute_value_condition_40 → paired_coordinate_locus_1 := by
  intro _ of_chordal_distance field_condition_of_chordal_distance differential_criterion_of_chordal_bounds _ finite_set_of_field_condition K L _ _ _ _ S τ A hA
  by_contra hn
  obtain ⟨hwt, hU, cont_diff_at_smul_fderiv_apply⟩ := exists_same_power_classes_generated of_chordal_distance S
  have isa_101 : (A.image S.s).card = S.P.m + 1 := by rw [card_image_of_injective _ S.s.injective, hA.2.1]
  have h_le_4669 : (A.image S.s').card = S.P.m + 1 := by rw [card_image_of_injective _ S.s'.injective, hA.2.1]
  have hj := S.P.degree_budget
  have hm := S.P.thr_100
  rw [mul_assoc] at hj
  have g := fun p (hp : p ≤ S.P.m) => (finite_set_of_field_condition L p p (A.image S.s) (A.image S.s') (by omega)).1 (by omega)
  obtain ⟨T, hT, T', hT', eq_zero_of_forall_lie_eq_zero, -, h⟩ := differential_criterion_of_chordal_bounds K L S.s S.s' S.P.p₀ S.P.D S.P.s₀ S.P.m S.P.j₀ S.Λ S.U _ _
    (A.image S.s ×ˢ A.image S.s') ((S.X ∪ S.X.image S.t).image S.coefficient_bound_of_algebraic_independence) (fun w => (S.s (τ.c w))⁻¹)
    (fun w => -S.s (τ.a w) / S.s (τ.c w)) (fun w => (S.s' (τ.c w))⁻¹) (fun w => -S.s' (τ.a w) / S.s' (τ.c w)) S.hU
    S.A.initial_height_sublevel S.A'.initial_height_sublevel S.P.hm (by omega)
    (by
      rintro z (hz | hz)
      · obtain ⟨a, ha, e⟩ := mem_image.1 (mem_product.1 hz).1
        obtain ⟨b, hb, e'⟩ := mem_image.1 (mem_product.1 hz).2
        rw [← e, ← e']
        exact ⟨(cont_diff_at_smul_fderiv_apply _ _ S.val_111 a (hA.1 ha)).1, (cont_diff_at_smul_fderiv_apply _ _ S.fits' b (hA.1 hb)).1⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        rcases mem_union.1 hx with hx' | hx'
        · exact ⟨(cont_diff_at_smul_fderiv_apply _ _ S.val_111 x hx').1, (cont_diff_at_smul_fderiv_apply _ _ S.fits' x hx').1⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
          exact ⟨(cont_diff_at_smul_fderiv_apply _ _ S.val_111 y hy).2.2, (cont_diff_at_smul_fderiv_apply _ _ S.fits' y hy).2.2⟩)
    (fun G hG => by
      constructor
      · intro h z _; rw [(g _ le_rfl).1 G hG h]; simp [ev]
      · intro h z _
        by_cases h0 : G = 0
        · simp [h0, ev]
        · exact absurd ⟨G, h0, hG, fun x hx => ⟨h _ (mem_image_of_mem _ (mem_union_left _ hx)),
            h _ (mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ hx)))⟩⟩ hn)
    (by
      rw [(g _ le_rfl).2]
      have a := S.P.hp
      have b : (S.P.m + 1) * (S.P.m + 1) ≤ S.P.s₁ ^ 2 := by
        rw [sq]; have := S.P.hs₁; exact Nat.mul_le_mul (by omega) (by omega)
      have c : 2 * S.P.s₁ ^ 2 ≤ 4 * S.P.m * S.P.s₁ ^ 2 := Nat.mul_le_mul_right _ (by omega)
      omega)
  rw [(g _ le_rfl).2] at eq_zero_of_forall_lie_eq_zero
  rw [(g _ le_rfl).2, (g _ (Nat.sub_le _ _)).2, eq_of_subset_of_card_le hT (by rw [card_product, isa_101, h_le_4669, eq_zero_of_forall_lie_eq_zero])] at h
  simp only [mul_vec_eq_derivative_sum] at h
  rw [sum_eq_zero (s := T') fun z hz => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 (hT' hz)
    exact field_condition_of_chordal_distance K L S τ x, sum_product_right] at h
  have a := sum_le_sum (s := A.image S.s') fun y _ => mat_110 of_chordal_distance S hA (τ.u S.s' y)
  rw [sum_const, h_le_4669, nsmul_eq_mul, ← mul_sum] at a
  refine false_of_weight_bounds (T := 4) (by positivity) hwt (Nat.cast_nonneg _) four_pos (Nat.cast_nonneg _) S.hwt h ?_
    (by have := S.P.scaled_initial_size_lt; norm_num; exact_mod_cast this)
  have q : (8 : ℝ) * (S.P.j₀ * S.P.D : ℕ) ≤ S.P.m + 1 := by exact_mod_cast hj
  have q0 : (0 : ℝ) ≤ (S.P.j₀ * S.P.D : ℕ) := Nat.cast_nonneg _
  have le : S.P.j₀ * S.P.D ≤ S.P.m := by omega
  generalize S.P.j₀ * S.P.D = k at *
  push_cast [Nat.cast_sub le] at a ⊢
  nlinarith [mul_le_mul_of_nonneg_right q (by positivity : (0 : ℝ) ≤ (S.P.m + 1) * S.Λ.wt),
    mul_nonneg (mul_nonneg q0 q0) hwt.le]

theorem mul_vec_eq_zero_of_det_ne_zero : finite_place_chordal_distance_properties → finite_place_discrepancy_triangle_inequality → dedekind_integrality_condition_5 → absolute_value_bound_condition → absolute_value_condition_40 → TypeARootRelations := by
  intro _ of_chordal_distance differential_criterion_of_chordal_bounds _ finite_set_of_field_condition K L _ _ _ _ S τ A hA c B hB
  by_contra hn
  obtain ⟨hwt, hU, cont_diff_at_smul_fderiv_apply⟩ := exists_same_power_classes_generated of_chordal_distance S
  have isa_101 : (A.image S.s).card = S.P.m + 1 := by rw [card_image_of_injective _ S.s.injective, hA.2.1]
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < S.X.card by have := S.hX; omega)
  have hj := S.P.degree_budget
  have hm := S.P.thr_100
  rw [mul_assoc] at hj
  have g := fun p (hp : p ≤ S.P.m) => (finite_set_of_field_condition L p p (A.image S.s) ∅ (by omega)).2 (S.s' y)
  have g' := (finite_set_of_field_condition L S.P.m S.P.m B ∅ (by omega)).2 (S.s' y)
  obtain ⟨T, hT, T', hT', eq_zero_of_forall_lie_eq_zero, h_loc_16061, h⟩ := differential_criterion_of_chordal_bounds K L S.s S.s' S.P.p₀ S.P.D S.P.s₀ S.P.m S.P.j₀ S.Λ S.U _ _
    (A.image S.s ×ˢ {S.s' y}) (B ×ˢ {S.s' y}) (fun w => (S.s (τ.c w))⁻¹)
    (fun w => -S.s (τ.a w) / S.s (τ.c w)) (fun _ => 0) c S.hU S.A.initial_height_sublevel S.A'.initial_height_sublevel S.P.hm (by omega)
    (by
      rintro z (hz | hz)
      · obtain ⟨a, ha, e⟩ := mem_image.1 (mem_product.1 hz).1
        rw [← e, mem_singleton.1 (mem_product.1 hz).2]
        exact ⟨(cont_diff_at_smul_fderiv_apply _ _ S.val_111 a (hA.1 ha)).1, (cont_diff_at_smul_fderiv_apply _ _ S.fits' y hy).1⟩
      · rw [mem_singleton.1 (mem_product.1 hz).2]
        exact ⟨(hB _ (mem_product.1 hz).1).1, (cont_diff_at_smul_fderiv_apply _ _ S.fits' y hy).1⟩)
    (fun G hG => by
      constructor
      · rintro h ⟨a, b⟩ hz
        rw [show b = S.s' y from mem_singleton.1 (mem_product.1 hz).2]
        exact (g _ le_rfl).2 G hG (fun x hx => h _ (mem_product.2 ⟨hx, mem_singleton_self _⟩)) a
      · rintro h ⟨a, b⟩ hz
        rw [show b = S.s' y from mem_singleton.1 (mem_product.1 hz).2]
        exact g'.2 G hG (fun x hx => h _ (mem_product.2 ⟨hx, mem_singleton_self _⟩)) a)
    (by
      rw [(g _ le_rfl).1]
      have a := S.P.hp
      have b := Nat.le_self_pow two_ne_zero S.P.s₁
      have c : 1 * S.P.s₁ ^ 2 ≤ 4 * S.P.m * S.P.s₁ ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have d := S.P.hs₁
      omega)
  rw [(g _ le_rfl).1] at eq_zero_of_forall_lie_eq_zero h_loc_16061
  rw [(g _ le_rfl).1, (g _ (Nat.sub_le _ _)).1,
    eq_of_subset_of_card_le hT (by rw [card_product, isa_101, card_singleton, eq_zero_of_forall_lie_eq_zero, mul_one])] at h
  simp only [mul_vec_eq_derivative_sum, zero_mul, zero_add, sum_product, sum_singleton] at h
  have a := mat_110 of_chordal_distance S hA c
  have b := sum_le_sum (s := T') fun z hz => (hB z.1 (mem_product.1 (hT' hz)).1).2
  rw [sum_const, h_loc_16061, nsmul_eq_mul, ← mul_sum] at b
  refine false_of_weight_bounds (T := 4) (by positivity) hwt (Nat.cast_nonneg _) four_pos (Nat.cast_nonneg _) S.hwt h ?_
    (by have := S.P.scaled_initial_size_lt; norm_num; exact_mod_cast this)
  have q : (8 : ℝ) * (S.P.j₀ * S.P.D : ℕ) ≤ S.P.m + 1 := by exact_mod_cast hj
  have le : S.P.j₀ * S.P.D ≤ S.P.m := by omega
  generalize S.P.j₀ * S.P.D = k at *
  push_cast [Nat.cast_sub le] at b ⊢
  nlinarith [mul_le_mul_of_nonneg_right q hwt.le]

theorem determinant_product_equations_of_pos : finite_place_discrepancy_triangle_inequality → local_evaluation_statistic_eq_zero → dedekind_integrality_condition_5 → absolute_value_bound_condition → card_common_zeros_le_of_not_dvd → vanishing_of_many_curve_points_2 → binary_relation_polynomials := by
  intro of_chordal_distance field_condition_of_chordal_distance differential_criterion_of_chordal_bounds _ c2 curve_point_vanishing_of_fiber_hypotheses K L _ _ _ _ S τ characteristic_locus c hN
  obtain ⟨hwt, hU, cont_diff_at_smul_fderiv_apply⟩ := exists_same_power_classes_generated of_chordal_distance S
  let reduction_of_canonical_height_hypotheses : L × L → Prop := fun z => ev characteristic_locus z = 0 ∧ S.P.s₁ * S.A.hh z.1 ≤ S.U ∧ S.P.s₁ * S.A'.hh z.2 ≤ S.U ∧
    S.Λ.wt < S.P.T * S.loc_100 τ z
  suffices h : ∀ Z : Finset (L × L), (∀ z ∈ Z, reduction_of_canonical_height_hypotheses z) → Z.card ≤ 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 by
    have hf : {z | reduction_of_canonical_height_hypotheses z}.Finite := by
      by_contra hi
      obtain ⟨Z, int_109, hc⟩ := Set.Infinite.exists_subset_card_eq hi (2 * S.P.m ^ 2 * S.P.s₁ ^ 2 + 1)
      have := h Z fun z hz => int_109 hz
      omega
    exact ⟨hf.toFinset, h _ fun z hz => hf.mem_toFinset.1 hz, fun z h₁ h₂ h₃ h₄ =>
      not_lt.1 fun h₅ => h₂ (hf.mem_toFinset.2 ⟨h₁, h₃, h₄, h₅⟩)⟩
  intro Z int_109
  by_contra hn
  have hm := S.P.thr_100
  have hs := S.P.hs₁
  have hs' := Nat.le_self_pow two_ne_zero S.P.s₁
  obtain ⟨k, hk⟩ : ∃ k, S.P.s₁ ^ 2 = k + 1 := ⟨S.P.s₁ ^ 2 - 1, by omega⟩
  have hT : 0 < S.P.T := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    exact lt_of_lt_of_le (by positivity) S.P.hT
  have hj : 4 * (S.P.T * (S.P.j₁ * S.P.D)) ≤ k + 1 := by rw [← hk]; exact le_trans (le_of_eq (by ring)) S.P.hj₁
  have hj' : S.P.j₁ * S.P.D ≤ S.P.T * (S.P.j₁ * S.P.D) := Nat.le_mul_of_pos_left _ hT
  have exi_138 : ∀ p ≤ k, 2 * S.P.m ^ 2 * p ≤ 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 := fun p hp => Nat.mul_le_mul_left _ (by omega)
  have r₁ := curve_point_vanishing_of_fiber_hypotheses L S.P.m k characteristic_locus Z c (by omega) (fun z hz => (int_109 z hz).1) (by have := exi_138 k le_rfl; omega)
  have r₂ := curve_point_vanishing_of_fiber_hypotheses L S.P.m (k - S.P.j₁ * S.P.D) characteristic_locus Z c (by omega) (fun z hz => (int_109 z hz).1)
    (by have := exi_138 _ (Nat.sub_le k (S.P.j₁ * S.P.D)); omega)
  have inj : Function.Injective S.coefficient_bound_of_algebraic_independence := fun a b h => S.s.injective (congrArg Prod.fst h)
  have exists_computable_phase_bound : ∀ Y : Finset (L × L), (∀ z ∈ Y, ev characteristic_locus z = 0) → 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 < Y.card → ∀ G ∈ box k k,
      ((∀ z ∈ Y, ev G z = 0) ↔ characteristic_locus ∣ G) := fun Y hY hc G hG => by
    constructor
    · intro h
      by_contra hd
      have a := c2 L S.P.m k k characteristic_locus G Y c hG hd fun z hz => ⟨hY z hz, h z hz⟩
      have b := exi_138 k le_rfl
      have e : S.P.m ^ 2 * (k + k) = 2 * S.P.m ^ 2 * k := by ring
      omega
    · rintro ⟨R, rfl⟩ z hz
      have := hY z hz
      unfold ev at this ⊢
      rw [evalEval_mul, this, zero_mul]
  obtain ⟨a1, am, evr_100, bounded_rename_monomial_mul_var⟩ := c.2
  obtain ⟨T, hT₁, T', hT', eq_zero_of_forall_lie_eq_zero, -, h⟩ := differential_criterion_of_chordal_bounds K L S.s S.s' S.P.p₀ S.P.D S.P.s₁ k S.P.j₁ S.Λ S.U _ _
    Z ((S.on characteristic_locus).image S.coefficient_bound_of_algebraic_independence) (fun w => (S.s (τ.c w))⁻¹)
    (fun w => -S.s (τ.a w) / S.s (τ.c w)) (fun w => (S.s' (τ.c w))⁻¹) (fun w => -S.s' (τ.a w) / S.s' (τ.c w)) S.hU
    S.A.height_sublevel_data S.A'.height_sublevel_data hk (by omega)
    (by
      rintro z (hz | hz)
      · exact ⟨(int_109 z hz).2.1, (int_109 z hz).2.2.1⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        exact ⟨(cont_diff_at_smul_fderiv_apply _ _ S.val_111 x (mem_filter.1 hx).1).2.1, (cont_diff_at_smul_fderiv_apply _ _ S.fits' x (mem_filter.1 hx).1).2.1⟩)
    (fun G hG => (exists_computable_phase_bound Z (fun z hz => (int_109 z hz).1) (by omega) G hG).trans (exists_computable_phase_bound _ (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact (mem_filter.1 hx).2) (by rwa [card_image_of_injective _ inj]) G hG).symm)
    (by
      have a := S.P.hp
      have b : (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * (k + 1) ≤ 2 * S.P.m * (k + 1) := Nat.mul_le_mul_right _ (by omega)
      have e : 4 * S.P.m * S.P.s₁ ^ 2 = 2 * (2 * S.P.m * (k + 1)) := by rw [hk]; ring
      omega)
  simp only [mul_vec_eq_derivative_sum] at h
  rw [sum_eq_zero (s := T') fun z hz => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 (hT' hz)
    exact field_condition_of_chordal_distance K L S τ x] at h
  have a := sum_le_sum (s := T) fun z hz => (int_109 z (hT₁ hz)).2.2.2.le
  rw [sum_const, eq_zero_of_forall_lie_eq_zero, nsmul_eq_mul, ← mul_sum] at a
  generalize exi_111 (bivariate_function_space L k k) Z = r at *
  generalize exi_111 (bivariate_function_space L (k - S.P.j₁ * S.P.D) (k - S.P.j₁ * S.P.D)) Z = r' at *
  generalize S.P.j₁ * S.P.D = q at *
  have n₁ : r = r' + (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * q := by
    have : (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * (k + 1) = (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * (k - q + 1) + (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * q := by
      rw [← mul_add]; congr 1; omega
    omega
  have n₂ : 2 * (degree_of_var_sub_const_le_one characteristic_locus * bivariate_degree_1 characteristic_locus) + 1 ≤ (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * (k + 1) := by
    have : (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * (S.P.m + 1) ≤ (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have n₃ : 2 * S.P.T * ((degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * q) ≤ r := by
    have := Nat.mul_le_mul_left (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) hj
    nlinarith
  refine false_of_weight_bounds (T := 2 * S.P.T) (by exact_mod_cast (by omega : 0 < r)) hwt (Nat.cast_nonneg _) (by positivity)
    (Nat.cast_nonneg _) S.hwt h ?_ ?_
  · have n₄ : (2 : ℝ) * S.P.T * (r - r') ≤ r := by
      have : (r : ℝ) - r' = ((degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * q : ℕ) := by rw [sub_eq_iff_eq_add']; exact_mod_cast n₁
      rw [this]; exact_mod_cast n₃
    unfold ResidueDerivationData.loc_100 at a
    nlinarith [mul_le_mul_of_nonneg_right n₄ hwt.le]
  · have : (32 : ℝ) * S.P.T * S.P.Q * S.P.s₁ < S.P.j₁ := by exact_mod_cast S.P.index_lower_bound
    linarith

end NumberFieldPolynomials_1.RationalBoxApproximation

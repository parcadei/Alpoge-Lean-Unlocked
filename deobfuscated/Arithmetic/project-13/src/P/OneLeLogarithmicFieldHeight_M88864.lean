import P.ValuativeRankOneBounds_M81933
import P.FinitePlaceNatCastLeOne_M53991
import P.MemBinaryPadicWeightFiltrationOfLe_M92991

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error w_arith.RelativeForm_1
open AbcStatement_1 (ht)
open Fintype (card)

namespace rank_one_absolute_value_product_condition

variable {F : Type} [Field F]

theorem abs_mul_inv_pow_le_one_iff (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (x * u ^ (-k)) ≤ 1 ↔ k * -Real.log (v u) ≤ -Real.log (v x) := by
  have hxp : 0 < v x := v.pos hx
  have height_linear_forms_le : 0 < v u := v.pos hu
  have hpos : 0 < v (x * u ^ (-k)) := by rw [map_mul, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_mul, map_zpow₀, Real.log_mul hxp.ne' (zpow_pos height_linear_forms_le _).ne',
    Real.log_zpow]
  push_cast
  constructor <;> intro h <;> linarith

theorem abs_pow_div_le_one_iff (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (u ^ k / x) ≤ 1 ↔ -Real.log (v x) ≤ k * -Real.log (v u) := by
  have hxp : 0 < v x := v.pos hx
  have height_linear_forms_le : 0 < v u := v.pos hu
  have hpos : 0 < v (u ^ k / x) := by rw [map_div₀, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_div₀, map_zpow₀, Real.log_div (zpow_pos height_linear_forms_le _).ne' hxp.ne',
    Real.log_zpow]
  constructor <;> intro h <;> linarith

theorem floor_div_bounds {a t : ℝ} {W : ℕ} (ht : 0 < t) (ha : |a| ≤ W * t) :
    (⌊a / t⌋).natAbs ≤ W ∧ (⌊a / t⌋ : ℝ) * t ≤ a ∧ a ≤ ((⌊a / t⌋ + 1 : ℤ) : ℝ) * t := by
  have hq : |a / t| ≤ W := by rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]; exact ha
  have h1 := Int.floor_le (a / t)
  have h2 := Int.lt_floor_add_one (a / t)
  have hlo : -(W : ℝ) ≤ a / t := (abs_le.1 hq).1
  have hhi : a / t ≤ W := (abs_le.1 hq).2
  refine ⟨?_, ?_, ?_⟩
  · have e1 : -(W : ℤ) ≤ ⌊a / t⌋ := Int.le_floor.2 (by push_cast; linarith)
    have e2 : ⌊a / t⌋ ≤ (W : ℤ) := Int.floor_le_iff.2 (by push_cast; linarith)
    omega
  · have := mul_le_mul_of_nonneg_right h1 ht.le
    rwa [div_mul_cancel₀ _ ht.ne'] at this
  · have := mul_le_mul_of_nonneg_right h2.le ht.le
    rw [div_mul_cancel₀ _ ht.ne'] at this
    push_cast
    linarith

theorem sum_abs_log_eq_twice_height [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * |Real.log (w x)| + ∑ᶠ w :
        FinitePlace F, |Real.log (w x)| =
      2 * Height.logHeight₁ x := by
  have hsupp : ∀ y : F, y ≠ 0 → (Function.support fun w : FinitePlace F =>
      Real.posLog (w y)).Finite := by
    intro y hy
    refine (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => ?_
    intro h
    apply hw
    simp only at h ⊢
    rw [h, Real.posLog_one]
  have hinv : ∀ w : FinitePlace F, (w x)⁻¹ = w x⁻¹ := fun w => (map_inv₀ w x).symm
  have hinv' : ∀ w : InfinitePlace F, (w x)⁻¹ = w x⁻¹ := fun w => (map_inv₀ w x).symm
  simp_rw [Real.abs_log_eq_posLog_add_posLog_inv, hinv, hinv']
  rw [finsum_add_distrib (hsupp x hx) (hsupp _ (inv_ne_zero hx))]
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 := NumberField.logHeight₁_eq x
  have e2 := NumberField.logHeight₁_eq x⁻¹
  rw [Height.logHeight₁_inv] at e2
  linarith

theorem valuation_int_eq_one_of_primorial [NumberField F] (w : FinitePlace F) {W : ℕ}
    (hw : w (primorial W : F) = 1) {e : ℤ}
    (he : e ≠ 0) (hW : e.natAbs ≤ W) : w (e : F) = 1 := by
  have habs : w (e : F) = w (e.natAbs : F) := by
    rcases Int.natAbs_eq e with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [habs]
  by_contra eva_108
  have hlt : w (e.natAbs : F) < 1 := lt_of_le_of_ne (dominated_functional_archimedean_bound.finite_place_nat_cast_le_one w _) eva_108
  obtain ⟨q, hq, h_loc_3709, h_lt_1206⟩ := dominated_functional_archimedean_bound.exists_prime_dvd_of_abs_lt_one w (Int.natAbs_ne_zero.2 he) hlt
  have hqW : q ≤ W := (Nat.le_of_dvd (Int.natAbs_pos.2 he) h_loc_3709).trans hW
  obtain ⟨c, hc⟩ := (hq.dvd_primorial_iff).2 hqW
  have h1 : w (primorial W : F) = w (q : F) * w (c : F) := by
    rw [hc]; push_cast; exact map_mul w _ _
  have h2 := dominated_functional_archimedean_bound.finite_place_nat_cast_le_one w c
  have h3 : 0 ≤ w (q : F) := by positivity
  nlinarith

theorem exists_bounded_normalizing_exponents {ι : Type} (v : AbsoluteValue F ℝ) {x : ι → F} (hx : ∀ l, x l ≠ 0) {u : F}
    (hu : u ≠ 0)
    {W : ℕ} (ht : 0 < -Real.log (v u)) (hW : ∀ l, |Real.log (v (x l))| ≤ W * -Real.log (v u)) :
    ∃ e : ι → ℤ, (∀ l, (e l).natAbs ≤ W) ∧ ∀ l, v (x l * u ^ (-e l)) ≤ 1 ∧
        v (u ^ (e l + 1) / x l) ≤ 1 := by
  refine ⟨fun l => ⌊-Real.log (v (x l)) / -Real.log (v u)⌋, fun l => ?_, fun l => ?_⟩
  · exact (floor_div_bounds ht (by rw [abs_neg]; exact hW l)).1
  · obtain ⟨-, h1, h2⟩ := floor_div_bounds (a := -Real.log (v (x l))) ht (by rw [abs_neg]; exact hW l)
    exact ⟨(abs_mul_inv_pow_le_one_iff v (hx l) hu _).2 h1, (abs_pow_div_le_one_iff v (hx l) hu _).2 h2⟩

theorem coordinate_exponent_le_card_mul {ι : Type} [Fintype ι] {κ : ValuativeRankOneBounds ι} {W : ℕ} (D : ℕ) (hL : κ.valuation_weight_bound W)
    (hk : κ.kind = 2) : (κ.coordinate_pow_mem_of_homogeneous_system D W : ℝ) ≤ (card ι + 1) * W := by
  have hs : ∑ l, (κ.e l).natAbs ≤ card ι * W := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ W fun l _ => hL.1 l
  have hp : κ.coordinate_pow_mem_of_homogeneous_system D W = W + ∑ l, (κ.e l).natAbs := by simp [ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system, hk]
  have : κ.coordinate_pow_mem_of_homogeneous_system D W ≤ (card ι + 1) * W := by rw [hp]; nlinarith
  exact_mod_cast this

theorem infinite_place_log_bound {ι : Type} [Fintype ι] [Nonempty ι] [NumberField F]
    (w : InfinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (hW : 0 < W) (D : ℕ)
    (hlo : (∑ l, |Real.log (w (x l))|) / W + 1 ≤ -Real.log (w u))
    (hhi : -Real.log (w u) ≤ (∑ l, |Real.log (w (x l))|) / W + 3) :
    ∃ κ : ValuativeRankOneBounds ι, κ.valuation_weight_bound W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w u) ≤
          (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have tan_101 : 0 ≤ (∑ l, |Real.log (w (x l))|) / W := div_nonneg hs0 hW'.le
  have ht : 0 < -Real.log (w u) := by linarith
  have h_ne_zero_245 : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u) := by
    rw [mul_comm, ← div_le_iff₀ hW']
    linarith
  obtain ⟨e, he, exi_115⟩ := exists_bounded_normalizing_exponents w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans h_ne_zero_245
  let κ : ValuativeRankOneBounds ι := ⟨2, true, e, Classical.arbitrary ι⟩
  have hL : κ.valuation_weight_bound W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, exi_115, ?_⟩
  have hp := coordinate_exponent_le_card_mul D hL rfl
  calc (κ.coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w u) ≤
        ((card ι + 1) * W) * ((∑ l, |Real.log (w (x l))|) / W + 3) :=
        mul_le_mul hp hhi ht.le (by positivity)
    _ = _ := by field_simp

theorem neg_log_primorial_nonneg [NumberField F] (w : FinitePlace F) (W : ℕ) :
    0 ≤ -Real.log (w (primorial W : F)) :=
  neg_nonneg.2 (Real.log_nonpos (by positivity) (dominated_functional_archimedean_bound.finite_place_nat_cast_le_one w _))

theorem log_norm_le_of_bad_reduction [NumberField F] (w : FinitePlace F) {W : ℕ} (hw : w (primorial W : F) ≠ 1) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (primorial W : F)) := by
  have h0 : (primorial W : F) ≠ 0 := Nat.cast_ne_zero.2 (primorial_ne_zero W)
  have hlt : w (primorial W : F) < 1 := lt_of_le_of_ne (dominated_functional_archimedean_bound.finite_place_nat_cast_le_one w _) hw
  have h1 := dominated_functional_archimedean_bound.one_le_order_of_constant_zero w h0 hlt
  have h2 : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) > 0 :=
      Real.log_pos (dominated_functional_archimedean_bound.one_lt_abs_norm_height_one w)
  have h_loc_21736 : (1 : ℝ) ≤ order w (primorial W : F) := by exact_mod_cast h1
  rw [dominated_functional_archimedean_bound.log_place_eq_order_mul_log_norm w h0]
  nlinarith

theorem finite_place_norm_bound {ι : Type} [Fintype ι] [NumberField F] (w : FinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ)
    (hwu : w u = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) (form_nonneg_of_mem : ∑ l, |Real.log (w (x l))| ≠ 0)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : ValuativeRankOneBounds ι, κ.valuation_weight_bound W ∧ κ.real = false ∧ κ.kind ≠ 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        2 * ∑ l, |Real.log (w (x l))| + W * -Real.log (w (primorial W : F)) := by
  set L := Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) with hL
  have h_lt_325 : 0 < L := Real.log_pos (dominated_functional_archimedean_bound.one_lt_abs_norm_height_one w)
  have ht : -Real.log (w u) = L := by rw [hwu, Real.log_inv, neg_neg]
  have polynomial_bound_of_arithmetic_point : order w u = 1 := by
    have h := dominated_functional_archimedean_bound.log_place_eq_order_mul_log_norm w hu
    rw [ht] at h
    have : (order w u : ℝ) = 1 := by
      have := mul_right_cancel₀ h_lt_325.ne' (h.symm.trans (one_mul L).symm)
      exact this
    exact_mod_cast this
  set e : ι → ℤ := fun l => order w (x l) with he
  have ha : ∀ l, -Real.log (w (x l)) = e l * L := fun l => dominated_functional_archimedean_bound.log_place_eq_order_mul_log_norm w (hx l)
  have habs : ∀ l, |Real.log (w (x l))| = (e l).natAbs * L := by
    intro l
    rw [← abs_neg, ha l, abs_mul, abs_of_pos h_lt_325, Nat.cast_natAbs, Int.cast_abs]
  have hsum : ∑ l, |Real.log (w (x l))| = (∑ l, (e l).natAbs : ℕ) * L := by
    rw [Finset.sum_congr rfl fun l _ => habs l, ← Finset.sum_mul]
    push_cast
    rfl
  have hsn : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_6316 : ∀ l, (e l).natAbs ≤ W := by
    intro l
    have h1 : |Real.log (w (x l))| ≤ W * L :=
      (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans hn
    rw [habs l] at h1
    have : ((e l).natAbs : ℝ) ≤ W := le_of_mul_le_mul_right h1 h_lt_325
    exact_mod_cast this
  obtain ⟨i₀, hi₀⟩ : ∃ i, e i ≠ 0 := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero form_nonneg_of_mem
    refine ⟨i, fun h0 => hi ?_⟩
    rw [habs i, h0]
    simp
  have h_exists_120 : ∀ (δ : ℤ), 0 ≤ δ → ∀ l, w (x l * u ^ (-e l)) ≤ 1 ∧ w (u ^ (e l + δ) / x l) ≤ 1 := by
    intro δ hδ l
    refine ⟨(abs_mul_inv_pow_le_one_iff w.1 (hx l) hu _).2 ?_,
        (abs_pow_div_le_one_iff w.1 (hx l) hu _).2 ?_⟩
    · change (e l : ℝ) * -Real.log (w u) ≤ -Real.log (w (x l))
      rw [ht, ha l]
    · change -Real.log (w (x l)) ≤ ((e l + δ : ℤ) : ℝ) * -Real.log (w u)
      rw [ht, ha l]
      push_cast
      have : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
      nlinarith
  have hprim := neg_log_primorial_nonneg w W
  by_cases hp : w (primorial W : F) = 1
  · let κ : ValuativeRankOneBounds ι := ⟨1, false, e, i₀⟩
    refine ⟨κ, ⟨h_le_6316, by simp [κ], fun _ => hi₀⟩, rfl, by simp [κ], fun l => ?_, fun _ =>
        ⟨polynomial_bound_of_arithmetic_point, ?_⟩, ?_⟩
    · simpa [κ] using h_exists_120 0 le_rfl l
    · exact valuation_int_eq_one_of_primorial w hp hi₀ (h_le_6316 i₀)
    · have h_loc_23654 : (κ.coordinate_pow_mem_of_homogeneous_system D W : ℝ) = D + 2 * (∑ l, (e l).natAbs : ℕ) + 1 := by
        simp [κ, ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system]
      rw [h_loc_23654, ite_eq_left rfl, hsum, ht]
      nlinarith
  · let κ : ValuativeRankOneBounds ι := ⟨2, false, e, i₀⟩
    refine ⟨κ, ⟨h_le_6316, by simp [κ], by simp [κ]⟩, rfl, by simp [κ], fun l => ?_, fun h =>
        absurd h (by simp [κ]), ?_⟩
    · simpa [κ] using h_exists_120 1 zero_le_one l
    · have h_loc_23654 : (κ.coordinate_pow_mem_of_homogeneous_system D W : ℝ) = W + (∑ l, (e l).natAbs : ℕ) := by
        simp [κ, ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system]
      have h_loc_6076 := log_norm_le_of_bad_reduction w hp
      rw [h_loc_23654, ite_eq_right (by simp [κ]), hsum, ht]
      have h_ne_zero_699 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
      have hs0 : (0 : ℝ) ≤ (∑ l, (e l).natAbs : ℕ) := Nat.cast_nonneg _
      nlinarith

theorem exists_nonreal_valuation_bounds {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) (u : F) (W D : ℕ) (form_nonneg_of_mem : ∑ l, |Real.log (w (x l))| = 0) :
    ∃ κ : ValuativeRankOneBounds ι, κ.valuation_weight_bound W ∧ κ.real = false ∧ κ.kind = 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      κ.coordinate_pow_mem_of_homogeneous_system D W = 0 := by
  have h1 : ∀ l, w (x l) = 1 := by
    intro l
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 form_nonneg_of_mem l
        (Finset.mem_univ l)
    exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 (hx l)) (abs_eq_zero.1 h)
  refine ⟨⟨0, false, 0, Classical.arbitrary ι⟩,
      ⟨fun l => by simp, fun _ => rfl, fun h => by simp at h⟩,
    rfl, rfl, fun l => ?_, by simp [ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system]⟩
  simp [h1 l]

theorem exists_valuation_bounds_of_log_le {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ) (hlt : w u < 1)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u)) :
    ∃ κ : ValuativeRankOneBounds ι, κ.valuation_weight_bound W ∧ κ.real = false ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w u) ≤ (card ι + 1) * W * -Real.log (w u) := by
  have ht : 0 < -Real.log (w u) := neg_pos.2 (Real.log_neg (FinitePlace.pos_iff.2 hu) hlt)
  obtain ⟨e, he, exi_115⟩ := exists_bounded_normalizing_exponents w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans hn
  let κ : ValuativeRankOneBounds ι := ⟨2, false, e, Classical.arbitrary ι⟩
  have hL : κ.valuation_weight_bound W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, fun l => by rw [ite_eq_left (rfl : κ.kind = 2)]; exact exi_115 l, ?_⟩
  exact mul_le_mul_of_nonneg_right (coordinate_exponent_le_card_mul D hL rfl) ht.le

theorem conditional_valuation_bounds {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) (hu1 : w u ≤ 1) {W : ℕ} (D : ℕ) (P : Prop)
        [Decidable P]
    (combine_arithmetic_bounds : P → w u < 1 ∧ ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u))
    (hout : ¬P → ∑ l, |Real.log (w (x l))| = 0 ∨ w u =
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : ValuativeRankOneBounds ι, κ.valuation_weight_bound W ∧ κ.real = false ∧ (¬P → ∑ l, |Real.log (w (x l))| = 0 → κ.kind = 0) ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        (if P then (card ι + 1) * W * -Real.log (w u) else 0) + 2 * ∑ l, |Real.log (w (x l))| +
          W * -Real.log (w (primorial W : F)) := by
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpr := mul_nonneg (Nat.cast_nonneg W : (0 : ℝ) ≤ W) (neg_log_primorial_nonneg w W)
  by_cases hP : P
  · obtain ⟨hlt, hn⟩ := combine_arithmetic_bounds hP
    obtain ⟨κ, hL, hr, hk, hc, hp⟩ := exists_valuation_bounds_of_log_le w hx hu D hlt hn
    refine ⟨κ, hL, hr, fun h => absurd hP h, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
    rw [ite_eq_left hP, ite_eq_right (by rw [hk]; decide)]
    linarith
  · have hu1 : 0 ≤ -Real.log (w u) := neg_nonneg.2 (Real.log_nonpos (apply_nonneg w u) hu1)
    by_cases form_nonneg_of_mem : ∑ l, |Real.log (w (x l))| = 0
    · obtain ⟨κ, hL, hr, hk, hc, hp⟩ := exists_nonreal_valuation_bounds w hx u W D form_nonneg_of_mem
      refine ⟨κ, hL, hr, fun _ _ => hk, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
      rw [hp, ite_eq_right (by rw [hk]; decide), ite_eq_right hP]
      simp only [Nat.cast_zero, zero_mul]
      linarith
    · rcases hout hP with h | ⟨hwu, hn⟩
      · exact absurd h form_nonneg_of_mem
      obtain ⟨κ, hL, hr, -, hc, h1, hp⟩ := finite_place_norm_bound w hx hu D hwu form_nonneg_of_mem hn
      refine ⟨κ, hL, hr, fun _ h => absurd h form_nonneg_of_mem, hc, h1, ?_⟩
      rw [ite_eq_right hP]
      linarith

theorem abs_log_eq_order_mul_log_norm [NumberField F] (w : FinitePlace F) {z : F} (hz : z ≠ 0) :
    |Real.log (w z)| = (order w z).natAbs * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  rw [← abs_neg, dominated_functional_archimedean_bound.log_place_eq_order_mul_log_norm w hz, abs_mul,
    abs_of_pos (Real.log_pos (dominated_functional_archimedean_bound.one_lt_abs_norm_height_one w)), Nat.cast_natAbs, Int.cast_abs]

theorem sum_abs_log_eq_zero_or_ge [NumberField F] {ι : Type} [Fintype ι] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) : ∑ l, |Real.log (w (x l))| = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ∑ l, |Real.log (w (x l))| := by
  have hL := Real.log_pos (dominated_functional_archimedean_bound.one_lt_abs_norm_height_one w)
  have hsum : ∑ l, |Real.log (w (x l))| =
      (∑ l, (order w (x l)).natAbs : ℕ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [Finset.sum_congr rfl fun l _ => abs_log_eq_order_mul_log_norm w (hx l), ← Finset.sum_mul]
    push_cast
    rfl
  rw [hsum]
  rcases Nat.eq_zero_or_pos (∑ l, (order w (x l)).natAbs) with h | h
  · left
    rw [h]
    simp
  · right
    have : (1 : ℝ) ≤ (∑ l, (order w (x l)).natAbs : ℕ) := by exact_mod_cast h
    nlinarith

theorem finite_support_sum_abs_log [NumberField F] {ι : Type} [Fintype ι] {x : ι → F}
    (hx : ∀ l, x l ≠ 0) :
    (Function.support fun w : FinitePlace F => ∑ l, |Real.log (w (x l))|).Finite := by
  refine (Set.finite_iUnion fun l => FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
  by_contra h
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at h
  exact hw (by simp [h])

theorem sum_local_logs_eq_twice_sum_height [NumberField F] {ι : Type} [Fintype ι] {x : ι → F} (hx : ∀ l, x l ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| +
      ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| = 2 * ∑ l, Height.logHeight₁ (x l) := by
  have pairing_sub_left : ∀ l ∈ (Finset.univ : Finset ι),
      Function.HasFiniteSupport fun w : FinitePlace F => |Real.log (w (x l))| := by
    intro l _
    refine (FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
    intro h
    apply hw
    simp only at h ⊢
    rw [h, Real.log_one, abs_zero]
  rw [finsum_sum_comm _ _ pairing_sub_left]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => sum_abs_log_eq_twice_height (hx l)

theorem one_le_logarithmic_field_height (F : Type) [Field F] [NumberField F] : 1 ≤ logarithmic_field_height F := by
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg exists_normalized_moment_derivative
  have h2 : 0 ≤ log_discriminant F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold logarithmic_field_height
  nlinarith

theorem extract_parameter_bounds {K W : ℕ} {E J : ℝ} (hE : 1 ≤ E)
    (blo_104 : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * E ≤ J) :
    (100 : ℝ) * (K + 1) * (W + 1) ^ 2 ≤ J ∧ 100 * E ≤ J := by
  have h1 : (100 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := by
    have : 1 ≤ (K + 1) * (W + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast (by nlinarith : 100 ≤ 100 * (K + 1) * (W + 1) ^ 2)
  have h0 : (0 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have := mul_le_mul_of_nonneg_left hE h0
    push_cast at this blo_104 ⊢
    linarith
  · nlinarith

theorem height_le_mul_of_aux_bounds {h B d E K J : ℝ} {c : ℝ} (hd : 0 < d) (hB : B ≤ 3 * (2 * (d * (K * J))))
    (hh : h ≤ B / d + c * E) (h_loc_15537 : c * E ≤ J) : h ≤ (6 * K + 1) * J := by
  have h1 : B / d ≤ 6 * (K * J) := by
    rw [div_le_iff₀ hd]
    linarith
  nlinarith

theorem combine_local_estimates {d K W J h_loc_9616 h_loc_13427 complex_neighborhood_condition ProductCoordinateModel X Y : ℝ} (has_matrix_derivative_at_ratio : 0 ≤ d) (hK0 : 0 ≤ K) (h_ne_zero_699 : 0 ≤ W)
    (blo_104 : 100 * (K + 1) * (W + 1) ^ 2 ≤ J) (hI0 : 0 ≤ h_loc_9616) (h_le_3987 : h_loc_9616 + h_loc_13427 ≤ 2 * (d * (K * J)))
    (hA : complex_neighborhood_condition ≤ (K + 1) * h_loc_9616 + 3 * (K + 1) * W * d)
    (hB : ProductCoordinateModel ≤ X + (K + 1) * W * Y + 2 * h_loc_13427 + W * (d * (3 * W)))
    (hY : W * Y ≤ 2 * h_loc_13427) : complex_neighborhood_condition + ProductCoordinateModel ≤ X + d * (10 * (K + 1) ^ 2 * J) := by
  have h_loc_16021 : 0 ≤ J := le_trans (by positivity) blo_104
  have h_loc_12325 := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ K + 1)
  have ha : (K + 1) * h_loc_9616 + (2 * K + 4) * h_loc_13427 ≤ (2 * K + 4) * (h_loc_9616 + h_loc_13427) := by nlinarith
  have hb : (2 * K + 4) * (h_loc_9616 + h_loc_13427) ≤ (2 * K + 4) * (2 * (d * (K * J))) :=
    mul_le_mul_of_nonneg_left h_le_3987 (by positivity)
  have hc : d * (3 * (K + 1) * W + 3 * W ^ 2) ≤ d * J :=
      mul_le_mul_of_nonneg_left (by nlinarith) has_matrix_derivative_at_ratio
  have h_diff_20 := mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio h_loc_16021) (by positivity : (0 : ℝ) ≤ 6 * K ^ 2 + 12 * K + 9)
  nlinarith

end rank_one_absolute_value_product_condition

open rank_one_absolute_value_product_condition in
theorem absolute_value_product_condition : rank_one_absolute_value_product_condition := by
  intro h_loc_8230 h_loc_8485 F ι _ _ _ _ K D W x J hK h_loc_2549 hW hx blo_104 h_loc_19600
  classical
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfE := one_le_logarithmic_field_height F
  have hK' : (card ι : ℝ) ≤ K := by exact_mod_cast hK
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  obtain ⟨hJ1, h_arg_13636⟩ := extract_parameter_bounds hfE blo_104
  have h_loc_16021 : 0 ≤ J := le_trans (by positivity) hJ1
  have exh_100 : ∑ l, Height.logHeight₁ (x l) ≤ finrank ℚ F * (K * J) := by
    have h : ∑ l, ht (x l) = (∑ l, Height.logHeight₁ (x l)) / finrank ℚ F := by
      rw [Finset.sum_div]; rfl
    rw [h, div_le_iff₀ (by positivity)] at h_loc_19600
    linarith
  have h_le_3987 := sum_local_logs_eq_twice_sum_height hx (F := F)
  set h_loc_9616 := ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| with h_arg_1233
  set h_loc_13427 := ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| with h_loc_10473
  have h_le_1999 : 0 ≤ h_loc_9616 := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h_le_5545 : 0 ≤ h_loc_13427 := finsum_nonneg fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsupp := finite_support_sum_abs_log hx (F := F)
  obtain ⟨t, h_le_1525, polynomial_criterion_of_level_bounds⟩ := h_loc_8485 F (fun w => (∑ l, |Real.log (w (x l))|) / W) fun w =>
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
  obtain ⟨m, S', hm0, h_arg_1345, hS, hnS, h_mem_2436⟩ :=
      h_loc_8230 F (fun w => ∑ l, |Real.log (w (x l))|) W hW hsupp
    fun w => sum_abs_log_eq_zero_or_ge w hx
  have exc_101 : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (polynomial_criterion_of_level_bounds w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    have : 0 ≤ (∑ l, |Real.log (w (x l))|) / W :=
        div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    linarith
  have definable_is_homogeneous : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  have hm1 : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
    have h := FinitePlace.norm_le_one F w.maximalIdeal m
    rwa [FinitePlace.norm_embedding_eq] at h
  have hinf : ∀ w : InfinitePlace F, ∃ κ : ValuativeRankOneBounds ι, κ.valuation_weight_bound W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * t ^ (-κ.e l)) ≤ 1 ∧ w (t ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w t) ≤
          (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W :=
    fun w => infinite_place_log_bound w hx exc_101 hW D (polynomial_criterion_of_level_bounds w).1 (polynomial_criterion_of_level_bounds w).2
  choose infinite_place_bounds_1 h_ne_zero_697 using hinf
  have hfin := fun w : FinitePlace F => conditional_valuation_bounds w hx definable_is_homogeneous (hm1 w) D (w ∈ S')
      (hS w) (hnS w)
  choose κ₁ hκ₁ using hfin
  set S := S' ∪ hsupp.toFinset with h_loc_17124
  refine ⟨fun b => if b then t else (m : F), infinite_place_bounds_1, κ₁, S, ?_, ?_, ?_, ?_⟩
  · intro a
    cases a
    · refine ⟨definable_is_homogeneous, ?_⟩
      change ht (m : F) ≤ _
      have h_le_3151 : w_arith.translated_modular_norm.lie_hom_of_commutator m ≤ 3 * h_loc_13427 / finrank ℚ F + 2 * logarithmic_field_height F := h_arg_1345
      exact height_le_mul_of_aux_bounds (d := (finrank ℚ F : ℝ)) (B := 3 * h_loc_13427) (c := 2) (E := logarithmic_field_height F)
          (by positivity)
        (by linarith) ((w_arith.V.is_adapted_family.ht_coe_le m).trans h_le_3151) (by linarith)
    · refine ⟨exc_101, ?_⟩
      change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((∑ l, |Real.log (w (x l))|) / W) =
          h_loc_9616 / W := by
        rw [h_arg_1233, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : h_loc_9616 / W ≤ h_loc_9616 := div_le_self h_le_1999 (by exact_mod_cast hW)
      have h4 : h_loc_9616 / W / finrank ℚ F ≤ h_loc_9616 / finrank ℚ F :=
          div_le_div_of_nonneg_right h2 (by positivity)
      have h_le_4707 : ht t ≤ h_loc_9616 / W / finrank ℚ F + 4 * logarithmic_field_height F := by rw [← h1]; exact h_le_1525
      exact height_le_mul_of_aux_bounds (d := (finrank ℚ F : ℝ)) (B := h_loc_9616) (c := 4) (E := logarithmic_field_height F)
          (by positivity)
        (by linarith) (h_le_4707.trans (by linarith)) (by linarith)
  · intro w
    obtain ⟨hL, hr, hk, hc, -⟩ := h_ne_zero_697 w
    refine ⟨hL, hr, hk, ?_, hc⟩
    change w t ≤ 1
    have h := (polynomial_criterion_of_level_bounds w).1
    have h0 : 0 ≤ (∑ l, |Real.log (w (x l))|) / W :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    by_contra hc'
    push Not at hc'
    have := Real.log_pos hc'
    linarith
  · intro w
    obtain ⟨hL, hr, h0, hc, h1, -⟩ := hκ₁ w
    refine ⟨hL, hr, fun hw => h0 (fun h => hw (Finset.mem_union_left _ h))
      (Classical.byContradiction fun eva_108 =>
          hw (Finset.mem_union_right _ (hsupp.mem_toFinset.2 eva_108))),
      hm1 w, hc, h1⟩
  · have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg   K
    have hI : ∀ w : InfinitePlace F, (w.mult : ℝ) * ((infinite_place_bounds_1 w).coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w t) ≤
        (w.mult : ℝ) * ((K + 1) * ∑ l, |Real.log (w (x l))| + 3 * (K + 1) * W) := by
      intro w
      obtain ⟨-, -, -, -, hp⟩ := h_ne_zero_697 w
      have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hp.trans ?_) (Nat.cast_nonneg _)
      have : (card ι : ℝ) + 1 ≤ K + 1 := by linarith
      nlinarith
    have h_loc_22080 : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((infinite_place_bounds_1 w).coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w t) ≤
        (K + 1) * h_loc_9616 + 3 * (K + 1) * W * finrank ℚ F := by
      refine (Finset.sum_le_sum fun w _ => hI w).trans (le_of_eq ?_)
      have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [h_arg_1233, Finset.mul_sum, ← hm, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hF : ∀ w ∈ S, ((κ₁ w).coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w (m : F)) ≤
        (if (κ₁ w).kind = 1 then (D + 1) * -Real.log (w (m : F)) else 0) +
        (K + 1) * W * (if w ∈ S' then -Real.log (w (m : F)) else 0) + 2 * ∑ l, |Real.log
            (w (x l))| +
          W * -Real.log (w (primorial W : F)) := by
      intro w _
      obtain ⟨-, -, -, -, -, hp⟩ := hκ₁ w
      refine hp.trans ?_
      have hT : 0 ≤ -Real.log (w (m : F)) :=
          neg_nonneg.2 (Real.log_nonpos (apply_nonneg w _) (hm1 w))
      have h1 : ((card ι : ℝ) + 1) * W ≤ (K + 1) * W :=
          mul_le_mul_of_nonneg_right (by linarith) hW'.le
      have h2 : (if w ∈ S' then ((card ι : ℝ) + 1) * W * -Real.log (w (m : F)) else 0) ≤
          (K + 1) * W * (if w ∈ S' then -Real.log (w (m : F)) else 0) := by
        by_cases hP : w ∈ S'
        · rw [ite_eq_left hP, ite_eq_left hP]
          exact mul_le_mul_of_nonneg_right h1 hT
        · rw [ite_eq_right hP, ite_eq_right hP, mul_zero]
      linarith
    have e1 : ∑ w ∈ S, (if (κ₁ w).kind = 1 then (D + 1) * -Real.log (w (m : F)) else 0) =
        (D + 1) * ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (m : F)) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    have e2 : ∑ w ∈ S, (if w ∈ S' then -Real.log (w (m : F)) else 0) = ∑ w ∈ S',
        -Real.log (w (m : F)) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left]
    have spe_100 : ∑ w ∈ S, ∑ l, |Real.log (w (x l))| = h_loc_13427 :=
      (finsum_eq_sum_of_support_subset _ fun w hw =>
        Finset.mem_coe.2 (Finset.mem_union_right _ (hsupp.mem_toFinset.2 hw))).symm
    have finite_prime_condition_of_max_valuation_diff : ∑ w ∈ S, -Real.log (w (primorial W : F)) ≤ finrank ℚ F * (3 * W) := by
      refine (dominated_functional_archimedean_bound.sum_neg_log_places_le S (primorial_ne_zero W)).trans
          (mul_le_mul_of_nonneg_left ?_ has_matrix_derivative_at_ratio)
      have h4 : ((primorial W : ℕ) : ℝ) ≤ (4 : ℝ) ^ W := by exact_mod_cast primorial_le_four_pow W
      have hp0 : (0 : ℝ) < (primorial W : ℕ) := by exact_mod_cast primorial_pos W
      have h5 := Real.log_le_log hp0 h4
      rw [Real.log_pow] at h5
      have abv_100 : Real.log 4 ≤ 3 := by linarith
                                            [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc Real.log (primorial W : ℕ) ≤ W * Real.log 4 := h5
        _ ≤ W * 3 := mul_le_mul_of_nonneg_left abv_100 hW'.le
        _ = 3 * W := by ring
    have h_mem_1830 : ∑ w ∈ S, ((κ₁ w).coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w (m : F)) ≤
        (D + 1) * ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (m : F)) +
          (K + 1) * W * ∑ w ∈ S', -Real.log (w (m : F)) + 2 * h_loc_13427 + W *
              (finrank ℚ F * (3 * W)) := by
      refine (Finset.sum_le_sum hF).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, e1, e2, spe_100]
      have := mul_le_mul_of_nonneg_left finite_prime_condition_of_max_valuation_diff hW'.le
      linarith
    have h_mem_1024 : ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * h_loc_13427 / W := h_mem_2436
    have hWY : W * ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * h_loc_13427 := by
      rw [le_div_iff₀ hW'] at h_mem_1024
      linarith
    have key : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((infinite_place_bounds_1 w).coordinate_pow_mem_of_homogeneous_system D W : ℝ) * Real.log (w t) +
        ∑ w ∈ S, ((κ₁ w).coordinate_pow_mem_of_homogeneous_system D W : ℝ) * Real.log (w (m : F))) ≤
        ((D : ℝ) + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (m : F))) +
          (finrank ℚ F : ℝ) * (10 * ((K : ℝ) + 1) ^ 2 * J) := by
      have eL : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((infinite_place_bounds_1 w).coordinate_pow_mem_of_homogeneous_system D W : ℝ) * Real.log (w t) +
          ∑ w ∈ S, ((κ₁ w).coordinate_pow_mem_of_homogeneous_system D W : ℝ) * Real.log (w (m : F))) =
          ∑ w : InfinitePlace F, (w.mult : ℝ) * ((infinite_place_bounds_1 w).coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w t) +
            ∑ w ∈ S, ((κ₁ w).coordinate_pow_mem_of_homogeneous_system D W : ℝ) * -Real.log (w (m : F)) := by
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
      rw [eL, ← Finset.sum_neg_distrib]
      exact combine_local_estimates has_matrix_derivative_at_ratio hK0 hW'.le hJ1 h_le_1999 (by linarith) h_loc_22080 h_mem_1830 hWY
    exact key

end w_arith.FixedDegree_1

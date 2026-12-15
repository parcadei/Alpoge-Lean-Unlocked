import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace PlaceAveragingData

section Place_1

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : Bou_101) (P : Place_1 k F)
include hC

theorem submodule_exponent_eq_zero_of_unit {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) (wed_100 : P.val a ≠ 0) : a ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le a = 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact wed_100 ((P.place_val_eq_zero_iff hC ha).mpr (Or.inl rfl))
  exact ⟨ha0, (P.value_ne_zero_iff_order_eq_zero hC ha0 ha).mp wed_100⟩

theorem local_order_mul_nonneg {a a' : F} (ha : P.finrank_le_sum_local_contributions 0 a) (ha' : P.finrank_le_sum_local_contributions 0 a') : P.finrank_le_sum_local_contributions 0 (a * a') := by
  simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ha ha'

theorem residue_affine_combination {x x' a1 a2 : F} (e : k) (hx : P.finrank_le_sum_local_contributions 0 x) (hx' : P.finrank_le_sum_local_contributions 0 x') (h1 : P.finrank_le_sum_local_contributions 0 a1)
    (h2 : P.finrank_le_sum_local_contributions 0 a2) :
    P.val (algebraMap k F e + x * a1 + x' * a2) = e + P.val x * P.val a1 + P.val x' * P.val a2 := by
  have hA := hC.to_add_valuation_1 k F P 0
  have g1 := local_order_mul_nonneg hC P hx h1
  have g2 := local_order_mul_nonneg hC P hx' h2
  have ge := P.constant_regular_at_place hC.field_algebra_condition e
  rw [P.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (hA _ _ ge g1) g2,
    P.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ge g1,
    P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31,
    P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hx h1,
    P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hx' h2]

theorem valuation_exponent_sub_eq_ite {x x' : F} {r : k} (hx : P.finrank_le_sum_local_contributions 0 x) (hxx : x * x' = algebraMap k F (r ^ 2))
    (hr : r ≠ 0) (wed_100 : P.val x ≠ 0) (hsub : P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F (P.val x)) = 1) :
    P.valuation_pow_degree_le_of_total_degree_le (x - x') = if P.val x = r ∨ P.val x = -r then 1 else 0 := by
  have : CharZero k := IsCurveFunctionField.field_identity_eq (F := F)
  obtain ⟨hx0, hxo⟩ := submodule_exponent_eq_zero_of_unit hC P hx wed_100
  have has_independent_restrictions : ∀ s : k, P.finrank_le_sum_local_contributions 0 (x - algebraMap k F s) := fun s =>
    P.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hx (P.constant_regular_at_place hC.field_algebra_condition s)
  have com_102 : ∀ s : k, P.val (x - algebraMap k F s) = P.val x - s := fun s => by
    rw [P.val_sub_1 hC hx (P.constant_regular_at_place hC.field_algebra_condition s),
      P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
  have h_loc_11950 : ∀ s : k, P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F s) = if P.val x = s then 1 else 0 := by
    intro s
    split_ifs with h
    · rw [← h]
      exact hsub
    · exact (submodule_exponent_eq_zero_of_unit hC P (has_independent_restrictions s) (by rw [com_102]; exact sub_ne_zero.mpr h)).2
  have eva_108 : ∀ s : k, x - algebraMap k F s ≠ 0 := by
    intro s h
    by_cases hs : P.val x = s
    · have h1 := h_loc_11950 s
      rw [ite_eq_left hs, h, P.valuation_eq_exp_neg_order] at h1
      exact absurd h1 (by norm_num)
    · exact (submodule_exponent_eq_zero_of_unit hC P (has_independent_restrictions s) (by rw [com_102]; exact sub_ne_zero.mpr hs)).1 h
  have height_bound_prod : x * (x - x') = (x - algebraMap k F r) * (x - algebraMap k F (-r)) := by
    rw [mul_sub, hxx, map_neg, map_pow]
    ring
  have hdiff : x - x' ≠ 0 := by
    intro h
    rw [h, mul_zero] at height_bound_prod
    exact mul_ne_zero (eva_108 r) (eva_108 (-r)) height_bound_prod.symm
  have key := congrArg P.valuation_pow_degree_le_of_total_degree_le height_bound_prod
  rw [hC.intermediate_field_polynomial_condition_holds_6 k F P _ _ hx0 hdiff, hC.intermediate_field_polynomial_condition_holds_6 k F P _ _ (eva_108 r) (eva_108 (-r)), hxo, h_loc_11950, h_loc_11950,
    zero_add] at key
  rw [key]
  have h_loc_5812 : r ≠ -r := by
    intro h
    apply hr
    have h2 : (2 : k) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  by_cases h1 : P.val x = r <;> by_cases h2 : P.val x = -r
  · exact absurd (h1.symm.trans h2) h_loc_5812
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
    norm_num

theorem frame_reciprocal_identity (X : Frame k F) {x x' a : F} {s : k} (hx : P.finrank_le_sum_local_contributions 0 x) (hxs : P.val x = s) (hs : s ≠ 0)
    (hsub : P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F s) = 1) (hxx : x * x' = algebraMap k F (s ^ 2)) (ha : P.finrank_le_sum_local_contributions 0 a) :
    2 * s ^ 2 * X.exists_residue_specialization P (a / (x / X.D x * x * (x - x'))) = P.val a := by
  have : CharZero k := IsCurveFunctionField.field_identity_eq (F := F)
  set z := x - algebraMap k F s with hz
  have hDz : X.D z = X.D x := by rw [hz, map_sub, Derivation.map_algebraMap, sub_zero]
  have h_loc_8439 : z ≠ 0 := fun h => by
    rw [h, P.valuation_eq_exp_neg_order] at hsub
    exact absurd hsub (by norm_num)
  obtain ⟨hD0, hK⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hsub
  rw [hDz] at hD0 hK
  obtain ⟨hx0, hxo⟩ := submodule_exponent_eq_zero_of_unit hC P hx (by rw [hxs]; exact hs)
  have hw : P.finrank_le_sum_local_contributions 0 (x + algebraMap k F s) := hC.to_add_valuation_1 k F P 0 _ _ hx (P.constant_regular_at_place hC.field_algebra_condition s)
  have hwv : P.val (x + algebraMap k F s) = 2 * s := by
    rw [P.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hx (P.constant_regular_at_place hC.field_algebra_condition s),
      P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31, hxs]
    ring
  obtain ⟨hw0, hwo⟩ := submodule_exponent_eq_zero_of_unit hC P hw (by rw [hwv]; exact mul_ne_zero two_ne_zero hs)
  have height_bound_prod : x * (x - x') = z * (x + algebraMap k F s) := by
    rw [mul_sub, hxx, hz, map_pow]
    ring
  have hf : a / (x / X.D x * x * (x - x')) = a * X.D x / (x * z * (x + algebraMap k F s)) := by
    rw [show x / X.D x * x * (x - x') = x * (x * (x - x')) / X.D x by ring, height_bound_prod]
    field_simp
  have h_loc_23654 : P.finrank_le_sum_local_contributions (-(X.K P) - 1) (a * X.D x / (x * z * (x + algebraMap k F s))) := by
    by_cases ha0 : a = 0
    · left
      rw [ha0]
      simp
    · right
      have hao : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le a := (P.filtration_iff_le_valuation ha0).mp ha
      rw [P.ord_div hC.intermediate_field_polynomial_condition_holds_6 (mul_ne_zero ha0 hD0) (mul_ne_zero (mul_ne_zero hx0 h_loc_8439) hw0),
        hC.intermediate_field_polynomial_condition_holds_6 k F P _ _ ha0 hD0, hC.intermediate_field_polynomial_condition_holds_6 k F P _ _ (mul_ne_zero hx0 h_loc_8439) hw0,
        hC.intermediate_field_polynomial_condition_holds_6 k F P _ _ hx0 h_loc_8439, hxo, hsub, hwo, hK]
      omega
  rw [hf, hC.algebra_condition_2 k F X P z _ hsub h_loc_23654, hDz]
  have h1 : a * X.D x / (x * z * (x + algebraMap k F s)) * z / X.D x = a / (x * (x + algebraMap k F s)) := by
    field_simp
  have h2 : P.valuation_pow_degree_le_of_total_degree_le (x * (x + algebraMap k F s)) = 0 := by
    rw [hC.intermediate_field_polynomial_condition_holds_6 k F P _ _ hx0 hw0, hxo, hwo, add_zero]
  rw [h1, P.val_aeval_div hC ha (mul_ne_zero hx0 hw0) h2,
    P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hx hw, hxs, hwv]
  field_simp

end Place_1

section Ring

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (hC : Bou_101)
  (b : Valuation Ω ℝ≥0) {O : Set F} {x x' : F} {y y' : Place_1 Ω F} {r : Ω}
  (hO : ∀ a ∈ O, y.finrank_le_sum_local_contributions 0 a ∧ y'.finrank_le_sum_local_contributions 0 a ∧ b (y.val a) ≤ 1 ∧ b (y'.val a) ≤ 1)
  (h_loc_13692 : x ∈ O) (h_mem_1438 : x' ∈ O)
  (wed_100 : y.val x = r ∧ y'.val x = -r ∧ y.val x' = r ∧ y'.val x' = -r)
include hC hO h_loc_13692 h_mem_1438 wed_100

theorem derivation_bound_of_polynomial_system {e : Ω} {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    y.val (algebraMap Ω F e + x * a1 + x' * a2) = e + r * y.val a1 + r * y.val a2 ∧
    y'.val (algebraMap Ω F e + x * a1 + x' * a2) = e - r * y'.val a1 - r * y'.val a2 := by
  obtain ⟨hv1, polynomial_span_condition_holds, h_le_6051, h_le_755⟩ := wed_100
  constructor
  · rw [residue_affine_combination hC y e (hO x h_loc_13692).1 (hO x' h_mem_1438).1 (hO a1 h1).1 (hO a2 h2).1, hv1, h_le_6051]
  · rw [residue_affine_combination hC y' e (hO x h_loc_13692).2.1 (hO x' h_mem_1438).2.1 (hO a1 h1).2.1 (hO a2 h2).2.1, polynomial_span_condition_holds, h_le_755]
    ring

theorem abs_sub_residue_le_of_split (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') {a : F} (ha : a ∈ O) :
    b (y.val a - y'.val a) ≤ b r := by
  obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
  obtain ⟨e1, e2⟩ := derivation_bound_of_polynomial_system hC b hO h_loc_13692 h_mem_1438 wed_100 (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 - (e - r * y'.val a1 - r * y'.val a2) =
    r * ((y.val a1 + y'.val a1) + (y.val a2 + y'.val a2)) by ring, Valuation.map_mul]
  refine mul_le_of_le_one_right (by simp) ?_
  obtain ⟨-, -, evr_100, h_loc_22413⟩ := hO a1 h1
  obtain ⟨-, -, blm_100, h_loc_12487⟩ := hO a2 h2
  exact Valuation.map_add_le _ (Valuation.map_add_le _ evr_100 h_loc_22413) (Valuation.map_add_le _ blm_100 h_loc_12487)

theorem bound_of_disjoint_prime_supports (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') (e : Ω) {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    b (y.val (algebraMap Ω F e + x * a1 + x' * a2) + y'.val (algebraMap Ω F e + x * a1 + x' * a2) - 2 * e)
      ≤ b (r ^ 2) := by
  obtain ⟨e1, e2⟩ := derivation_bound_of_polynomial_system hC b hO h_loc_13692 h_mem_1438 wed_100 (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 + (e - r * y'.val a1 - r * y'.val a2) - 2 * e =
    r * (y.val a1 - y'.val a1) + r * (y.val a2 - y'.val a2) by ring, map_pow, sq]
  refine Valuation.map_add_le _ ?_ ?_ <;> rw [Valuation.map_mul] <;>
    exact mul_le_mul_of_nonneg_left (abs_sub_residue_le_of_split hC b hO h_loc_13692 h_mem_1438 wed_100 hsplit ‹_›) (by simp)

theorem residue_comparison_of_subring_split (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'')
    (hconst : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ O) (log_height_add_le_of_finrank_le : ∀ a ∈ O, ∀ a' ∈ O, a + a' ∈ O)
    (hmul : ∀ a ∈ O, ∀ a' ∈ O, a * a' ∈ O) (hxx : x * x' = algebraMap Ω F (r ^ 2)) (hr : r ≠ 0)
    (hb2 : b 2 = 1) {a : F} (ha : a ∈ O) :
    (∃ a' ∈ O, ∃ a'' ∈ O, a = x * a' + x' * a'') ↔ b (y.val a + y'.val a) ≤ b (r ^ 2) := by
  constructor
  · rintro ⟨a1, h1, a2, h2, rfl⟩
    have h := bound_of_disjoint_prime_supports hC b hO h_loc_13692 h_mem_1438 wed_100 hsplit 0 h1 h2
    simpa using h
  · intro hle
    obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
    have hs := bound_of_disjoint_prime_supports hC b hO h_loc_13692 h_mem_1438 wed_100 hsplit e h1 h2
    have he : b e ≤ b (r ^ 2) := by
      have h3 := Valuation.map_sub_le b hle hs
      rw [sub_sub_cancel, Valuation.map_mul, hb2, one_mul] at h3
      exact h3
    have rea_104 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have hq : b (e / r ^ 2) ≤ 1 := by
      rw [Valuation.map_div]
      exact div_le_one_of_le₀ he (by simp)
    refine ⟨a1, h1, a2 + x * algebraMap Ω F (e / r ^ 2), log_height_add_le_of_finrank_le _ h2 _ (hmul _ h_loc_13692 _ (hconst _ hq)), ?_⟩
    have hk : x' * (x * algebraMap Ω F (e / r ^ 2)) = algebraMap Ω F e := by
      rw [← mul_assoc, mul_comm x' x, hxx, ← map_mul, mul_div_cancel₀ _ rea_104]
    linear_combination -hk

end Ring

end PlaceAveragingData

open PlaceAveragingData in
theorem local_field_condition_holds_1 : place_averaging_of_discriminant_error := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB X b S M hpre β hβ c hc
  have hC := hK.has_100
  have : CharZero Ω := IsCurveFunctionField.field_identity_eq (F := F)
  have : CharZero L := hB.char
  have orbit_height : IntegralProjectiveFamily X b.1 M := hK.model.fill L Ω F t hB X b S M hpre
  obtain ⟨over_object, huniq, -, -⟩ := hK.model.coord L Ω F t hB X b S M hpre β
  obtain ⟨-, -, h_arg_5664, -⟩ := hK.model.coord L Ω F t hB X b S M hpre (S.adj_100 β)
  obtain ⟨-, hsplit⟩ := hK.model.split L Ω F t hB X b S M hpre β
  obtain ⟨c', hc0, hcb, hc'⟩ := (hpre.par β).2.2 hβ
  obtain rfl : c = c' := (algebraMap Ω F).injective (hc.symm.trans hc')
  obtain ⟨r, rfl⟩ := hB.local_implicit_function_estimate c (k := 2) two_pos
  have hr0 : r ≠ 0 := fun h => hc0 (by rw [h]; ring)
  have h_lt_888 : 0 < b.1 r := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hr0)
  have h_lt_1303 : b.1 r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow, ← map_pow]; exact hcb)
  have h_loc_16502 : b.1 (r ^ 2) < b.1 r := by
    rw [map_pow, sq]
    exact mul_lt_of_lt_one_right h_lt_888 h_lt_1303
  have h_loc_13692 : M.par β ∈ M.Pol_101 β := (hpre.par β).1
  have h_mem_1438 : M.par (S.adj_100 β) ∈ M.Pol_101 β := M.atlas_invariant_under_adjoint β ▸ (hpre.par (S.adj_100 β)).1
  have hvx : M.v (S.adj_100 β).1 (M.par β) = b.1 (r ^ 2) := by
    have h := congrArg (M.v (S.adj_100 β).1) hc
    rw [Valuation.map_mul, h_arg_5664, mul_one, hpre.ext] at h
    exact h
  have hmid : ∀ s : Ω, b.1 s = b.1 r → M.AdjointInvariantProjector b.1 β s := fun s hs =>
    ⟨hs ▸ h_lt_1303, fun _ => hvx ▸ hs ▸ h_loc_16502⟩
  obtain ⟨y, ⟨hy, hyv⟩, h_loc_99⟩ := huniq r (hmid r rfl)
  obtain ⟨y', ⟨hy', h_arg_7036⟩, h_arg_1095⟩ := huniq (-r) (hmid (-r) (Valuation.map_neg _ _))
  have h_loc_5812 : r ≠ -r := by
    intro h
    apply hr0
    have h2 : (2 : Ω) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hbound : ∀ y'' : Place_1 Ω F, M.Over y'' β → ∀ a ∈ M.Pol_101 β, b.1 (y''.val a) ≤ 1 := by
    intro y'' h_loc_10606 a ha
    have h := (orbit_height.value β a ha).2 y'' h_loc_10606
    rw [← sub_add_cancel (y''.val a) (algebraMap L Ω (β.2.val (M.red β.1 a)))]
    exact Valuation.map_add_le _ h.le (b.valuation_algebra_map_le_one _)
  have hO : ∀ a ∈ M.Pol_101 β, y.finrank_le_sum_local_contributions 0 a ∧ y'.finrank_le_sum_local_contributions 0 a ∧ b.1 (y.val a) ≤ 1 ∧ b.1 (y'.val a) ≤ 1 :=
    fun a ha => ⟨ha.1 y hy, ha.1 y' hy', hbound y hy a ha, hbound y' hy' a ha⟩
  have h_loc_22120 : ∀ y'' : Place_1 Ω F, M.Over y'' β → y''.val (M.par β) * y''.val (M.par (S.adj_100 β)) = r ^ 2 := by
    intro y'' h_loc_10606
    rw [← y''.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (h_loc_13692.1 y'' h_loc_10606) (h_mem_1438.1 y'' h_loc_10606), hc,
      y''.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
  have wed_100 : y.val (M.par β) = r ∧ y'.val (M.par β) = -r ∧ y.val (M.par (S.adj_100 β)) = r ∧
      y'.val (M.par (S.adj_100 β)) = -r := by
    refine ⟨hyv, h_arg_7036, ?_, ?_⟩
    · have h := h_loc_22120 y hy
      rw [hyv] at h
      apply mul_left_cancel₀ hr0
      linear_combination h
    · have h := h_loc_22120 y' hy'
      rw [h_arg_7036] at h
      apply mul_left_cancel₀ hr0
      linear_combination -h
  refine ⟨y, y', fun h => h_loc_5812 (hyv.symm.trans (h ▸ h_arg_7036)), hy, hy', ?_, ?_, ?_⟩
  ·
    intro y'' h_loc_10606
    obtain ⟨hm, hsub⟩ := over_object y'' h_loc_10606
    have hξ : y''.val (M.par β) ≠ 0 := by
      intro h0
      have h1 := hm.2 hβ
      rw [h0, Valuation.map_zero] at h1
      exact absurd h1 (not_lt.mpr (by simp))
    rw [valuation_exponent_sub_eq_ite hC y'' (h_loc_13692.1 y'' h_loc_10606) hc hr0 hξ hsub]
    have hiff : (y''.val (M.par β) = r ∨ y''.val (M.par β) = -r) ↔ (y'' = y ∨ y'' = y') := by
      constructor
      · rintro (h | h)
        · exact Or.inl (h_loc_99 y'' ⟨h_loc_10606, h⟩)
        · exact Or.inr (h_arg_1095 y'' ⟨h_loc_10606, h⟩)
      · rintro (rfl | rfl)
        · exact Or.inl hyv
        · exact Or.inr h_arg_7036
    by_cases h : y''.val (M.par β) = r ∨ y''.val (M.par β) = -r
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  ·
    intro a ha
    have hb2 : b.1 2 = 1 := by
      have h := b.modular_multiplier_eq_one (a := (2 : L)) two_ne_zero
      rwa [map_ofNat] at h
    exact residue_comparison_of_subring_split hC b.1 hO h_loc_13692 h_mem_1438 wed_100 hsplit (fun e he => M.algebra_map_mem_of_valuation_le_one hC hpre.toCompatibleValuationReductions β he)
      (fun a ha a' ha' => (M.ring hC β).add_mem ha ha') (fun a ha a' ha' => (M.ring hC β).mul_mem ha ha')
      hc hr0 hb2 ha
  ·
    intro y'' h_loc_10606 a ha
    rw [AnalyticLocalSection.gen, ite_eq_left hβ]
    rcases h_loc_10606 with rfl | h_loc_10606
    · have h := frame_reciprocal_identity hC y'' X (h_loc_13692.1 y'' hy) hyv hr0 (by have := (over_object y'' hy).2; rwa [hyv] at this) hc ha
      exact h
    · rw [Set.mem_singleton_iff] at h_loc_10606
      subst h_loc_10606
      have h := frame_reciprocal_identity hC y'' X (h_loc_13692.1 y'' hy') h_arg_7036 (neg_ne_zero.mpr hr0)
        (by have := (over_object y'' hy').2; rwa [h_arg_7036] at this) (by rw [neg_sq]; exact hc) ha
      rwa [neg_sq] at h

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces

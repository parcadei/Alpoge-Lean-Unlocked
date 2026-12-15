import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
private theorem expansion_coeff_eq_zero_of_lt_order (P : Place_1 k F) (z f : F) {i : ℤ} (hi : i < P.valuation_pow_degree_le_of_total_degree_le f) :
    (P.exists_dual_tangent_expansion z f).coeff i = 0 := by
  unfold Place_1.exists_dual_tangent_expansion
  split_ifs with h
  · show P.exists_nonzero_coeff_expansion z i f = 0
    unfold Place_1.exists_nonzero_coeff_expansion
    rw [ite_eq_left_iff.mpr fun h => absurd hi h]
  · simp

private theorem constant_coeff_ne_zero_of_order_zero (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k F) (z : F)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.exists_dual_tangent_expansion z f) {u : F} (hu : u ≠ 0)
    (h0 : P.valuation_pow_degree_le_of_total_degree_le u = 0) : (φ u).coeff 0 ≠ 0 := by
  have hnn : ∀ v : F, P.valuation_pow_degree_le_of_total_degree_le v = 0 → φ v ≠ 0 → 0 ≤ (φ v).order := by
    intro v wed_100 eva_108
    by_contra hlt
    push Not at hlt
    have := (HahnSeries.coeff_order_eq_zero.not).mpr eva_108
    rw [hφ] at this hlt
    rw [expansion_coeff_eq_zero_of_lt_order P z v (by rw [wed_100]; exact hlt)] at this
    exact this rfl
  have height_bound_prod : φ u * φ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have hA : φ u ≠ 0 := fun h => by rw [h, zero_mul] at height_bound_prod; exact zero_ne_one height_bound_prod
  have hB : φ u⁻¹ ≠ 0 := fun h => by rw [h, mul_zero] at height_bound_prod; exact zero_ne_one height_bound_prod
  intro hc
  have h1 : (φ u).order ≠ 0 := fun h => (HahnSeries.coeff_order_eq_zero.not).mpr hA (by rw [h]; exact hc)
  have h2 := hnn u h0 hA
  have h3 := hnn u⁻¹ (by rw [P.valuation_exponent_inv_3 hM hu, h0, neg_zero]) hB
  have h4 := HahnSeries.order_mul hA hB
  rw [height_bound_prod, HahnSeries.order_one] at h4
  omega

private theorem exists_constant_residue (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hH : field_polynomial_condition_3) (hP : polynomial_extension_condition_13) (P : Place_1 k F) {f : F} (hf : P.finrank_le_sum_local_contributions 0 f) :
    ∃ c : k, P.finrank_le_sum_local_contributions 1 (f - algebraMap k F c) := by
  obtain ⟨φ, hφ, -⟩ := hH k F P P.exists_bounded_homogeneous_reduction (P.rec_101 hP)
  refine ⟨(φ f).coeff 0, ?_⟩
  by_cases hg0 : f - algebraMap k F ((φ f).coeff 0) = 0
  · exact Or.inl hg0
  have hpos : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (f - algebraMap k F ((φ f).coeff 0)) :=
    (P.local_bound_sub hM hA hf (P.constant_regular_at_place hC _)).resolve_left hg0
  refine Or.inr ?_
  by_contra hlt
  apply constant_coeff_ne_zero_of_order_zero hM P P.exists_bounded_homogeneous_reduction φ hφ hg0 (by omega)
  rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply]
  simp

private theorem finite_places_failing_local_finrank_bound (int_109 : finite_place_support) (a : F) :
    {P : Place_1 k F | ¬ P.finrank_le_sum_local_contributions 0 a}.Finite := by
  by_cases ha : a = 0
  · simp [Place_1.finrank_le_sum_local_contributions, ha]
  · refine (int_109 k F a ha).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Place_1.finrank_le_sum_local_contributions, not_or, not_le] at hP ⊢
    omega

private def place_subalgebra_1 (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k F) (B : Subalgebra k F) : Subalgebra k F where
  carrier := {f | ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le h = 0 ∧ f = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', h_loc_23187, ho', rfl⟩
    exact ⟨g * g', B.mul_mem hg hg', h * h', B.mul_mem hh hh', mul_ne_zero h0 h_loc_23187,
      by rw [hM k F P h h' h0 h_loc_23187, ho, ho', add_zero], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', h_loc_23187, ho', rfl⟩
    exact ⟨g * h' + h * g', B.add_mem (B.mul_mem hg hh') (B.mul_mem hh hg'), h * h',
      B.mul_mem hh hh', mul_ne_zero h0 h_loc_23187, by rw [hM k F P h h' h0 h_loc_23187, ho, ho', add_zero],
      by rw [div_add_div _ _ h0 h_loc_23187]⟩
  algebraMap_mem' c := ⟨algebraMap k F c, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero,
    P.neighborhood_condition_prod hM, by rw [div_one]⟩

private theorem mem_place_subalgebra_iff {hM : intermediate_field_polynomial_condition_52} {P : Place_1 k F} {B : Subalgebra k F} {f : F} :
    f ∈ place_subalgebra_1 hM P B ↔ ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le h = 0 ∧ f = g / h := Iff.rfl

private def integral_relation_over_subalgebra (L : Subalgebra k F) (s f : F) : Prop :=
  ∃ κ : k, ∃ f₁ ∈ L, f = algebraMap k F κ + s * f₁

omit [IsCurveFunctionField k F] in
private theorem integral_relation_over_subalgebra.const (L : Subalgebra k F) (s : F) (κ : k) :
    integral_relation_over_subalgebra L s (algebraMap k F κ) :=
  ⟨κ, 0, L.zero_mem, by rw [mul_zero, add_zero]⟩

omit [IsCurveFunctionField k F] in
private theorem integral_relation_over_subalgebra.add {L : Subalgebra k F} {s f g : F} (hf : integral_relation_over_subalgebra L s f)
    (hg : integral_relation_over_subalgebra L s g) : integral_relation_over_subalgebra L s (f + g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  exact ⟨κ + ι, f₁ + g₁, L.add_mem hf₁ hg₁, by rw [map_add]; ring⟩

omit [IsCurveFunctionField k F] in
private theorem integral_relation_over_subalgebra.mul {L : Subalgebra k F} {s f g : F} (hs : s ∈ L) (hf : integral_relation_over_subalgebra L s f)
    (hg : integral_relation_over_subalgebra L s g) : integral_relation_over_subalgebra L s (f * g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  refine ⟨κ * ι, algebraMap k F κ * g₁ + algebraMap k F ι * f₁ + s * f₁ * g₁, ?_,
    by rw [map_mul]; ring⟩
  exact L.add_mem (L.add_mem (L.mul_mem (L.algebraMap_mem κ) hg₁)
    (L.mul_mem (L.algebraMap_mem ι) hf₁)) (L.mul_mem (L.mul_mem hs hf₁) hg₁)

private theorem local_contribution_comparison (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (P : Place_1 k F) {x y s : F} {c b : k} (hx : P.finrank_le_sum_local_contributions 0 x) (hy : P.finrank_le_sum_local_contributions 0 y)
    (hsx : x = algebraMap k F c + s) (hs1 : P.finrank_le_sum_local_contributions 1 s) (hs0 : s ≠ 0)
    (hyb : P.finrank_le_sum_local_contributions 1 (y - algebraMap k F b)) (p : F[X])
    (hp : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le h = 0 ∧ p.coeff n = g / h)
    (hpy : p.eval y = 0) (has_matrix_derivative_at_ratio : (derivative p).eval y ≠ 0)
    (hd : P.valuation_pow_degree_le_of_total_degree_le ((derivative p).eval y) = 0) {f : F} (hf : f ∈ Algebra.adjoin k ({x, y} : Set F))
    (eq_zero_of_rat_mul_integral : f ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le s ∣ P.valuation_pow_degree_le_of_total_degree_le f := by
  set B := Algebra.adjoin k ({x, y} : Set F) with hB
  set L := place_subalgebra_1 hM P B with hL
  have hxB : x ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h_mem_824 : y ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hXB : Algebra.adjoin k ({x} : Set F) ≤ B :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have h_loc_22355 : ∀ g ∈ B, P.finrank_le_sum_local_contributions 0 g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hx
      · rw [Set.mem_singleton_iff.mp h]; exact hy
    | algebraMap r => exact P.constant_regular_at_place hC r
    | add a b _ _ ha hb => exact hA k F P 0 a b ha hb
    | mul a b _ _ ha hb => simpa using P.place_bound_const_mul hM ha hb
  have h_loc_16342 : ∀ g ∈ L, P.finrank_le_sum_local_contributions 0 g := by
    intro g hg
    obtain ⟨g', hg', h, _, h0, ho, rfl⟩ := mem_place_subalgebra_iff.mp hg
    by_cases hg0 : g' = 0
    · exact Or.inl (by rw [hg0, zero_div])
    · exact Or.inr (by rw [P.ord_div hM hg0 h0, ho, sub_zero]; exact (h_loc_22355 g' hg').resolve_left hg0)
  have h_loc_12207 : ∀ g ∈ B, g ∈ L := fun g hg =>
    mem_place_subalgebra_iff.mpr ⟨g, hg, 1, B.one_mem, one_ne_zero, P.neighborhood_condition_prod hM, (div_one g).symm⟩
  have hinv : ∀ g ∈ L, g ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le g = 0 → g⁻¹ ∈ L := by
    intro g hg hg0 h_loc_20591
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := mem_place_subalgebra_iff.mp hg
    have h_ne_zero_260 : g' ≠ 0 := by rintro rfl; simp at hg0
    refine mem_place_subalgebra_iff.mpr ⟨h, hh, g', hg', h_ne_zero_260, ?_, by rw [inv_div]⟩
    rw [P.ord_div hM h_ne_zero_260 h0, ho, sub_zero] at h_loc_20591
    exact h_loc_20591
  have hsL : s ∈ L := h_loc_12207 s (by
    rw [show s = x - algebraMap k F c by rw [hsx]; ring]
    exact B.sub_mem hxB (B.algebraMap_mem c))
  have h_loc_19293 : ∀ g h, integral_relation_over_subalgebra L s g → integral_relation_over_subalgebra L s h → h ∈ L → h ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le h = 0 →
      integral_relation_over_subalgebra L s (g / h) := by
    rintro _ _ ⟨γ, g₁, hg₁, rfl⟩ ⟨η, h₁, hh₁, rfl⟩ h_loc_425 log_height_linear_family h_loc_2362
    have hη : η ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_add] at log_height_linear_family h_loc_2362
      rcases P.place_bound_const_mul hM hs1 (h_loc_16342 h₁ hh₁) with h | h
      · exact log_height_linear_family h
      · omega
    have h_ne_zero_1283 : algebraMap k F η ≠ 0 := (_root_.map_ne_zero _).mpr hη
    refine ⟨γ / η, algebraMap k F η⁻¹ * (algebraMap k F η * g₁ - algebraMap k F γ * h₁) *
      (algebraMap k F η + s * h₁)⁻¹, ?_, ?_⟩
    · exact L.mul_mem (L.mul_mem (L.algebraMap_mem _) (L.sub_mem (L.mul_mem
        (L.algebraMap_mem _) hg₁) (L.mul_mem (L.algebraMap_mem _) hh₁))) (hinv _ h_loc_425 log_height_linear_family h_loc_2362)
    · rw [map_div₀, map_inv₀]
      field_simp
      ring
  have h_loc_2456 : ∀ g, integral_relation_over_subalgebra L s g → P.finrank_le_sum_local_contributions 1 g → ∃ g₁ ∈ L, g = s * g₁ := by
    rintro _ ⟨κ, g₁, hg₁, rfl⟩ hg
    have h1 : P.finrank_le_sum_local_contributions 1 (algebraMap k F κ) := by
      have := P.local_bound_sub hM hA hg (by simpa using P.place_bound_const_mul hM hs1 (h_loc_16342 g₁ hg₁))
      simpa using this
    rw [P.constant_eq_zero_of_vanishing hC h1, map_zero, zero_add]
    exact ⟨g₁, hg₁, rfl⟩
  have hxA : integral_relation_over_subalgebra L s x := ⟨c, 1, L.one_mem, by rw [hsx, mul_one]⟩
  have hX : ∀ g ∈ Algebra.adjoin k ({x} : Set F), integral_relation_over_subalgebra L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact hxA
    | algebraMap r => exact integral_relation_over_subalgebra.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have extension_size_le : ∀ n, p.coeff n ∈ L := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    exact mem_place_subalgebra_iff.mpr ⟨g, hXB hg, h, hXB hh, h0, ho, he⟩
  have h_loc_24499 : ∀ n, integral_relation_over_subalgebra L s (p.coeff n) := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    rw [he]
    exact h_loc_19293 g h (hX g hg) (hX h hh) (h_loc_12207 h (hXB hh)) h0 ho
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L F) p).mpr fun n =>
      Set.mem_range.mpr ⟨⟨p.coeff n, extension_size_le n⟩, rfl⟩)
  have hlo_102 : ∀ (r : L[X]) (a : L), algebraMap L F (r.eval a) =
      (r.map (algebraMap L F)).eval (algebraMap L F a) := fun r a => by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  set period_pair_function : L := ⟨y, h_loc_12207 y h_mem_824⟩
  set bL : L := algebraMap k L b
  set N := q /ₘ (X - C bL)
  have height_ratio_le : q = C (q.eval bL) + (X - C bL) * N := by
    have := Polynomial.modByMonic_add_div q (X - C bL)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at this
    exact this.symm
  have number_field_polynomial_4 : q.eval period_pair_function = q.eval bL + (period_pair_function - bL) * N.eval period_pair_function := by
    conv_lhs => rw [height_ratio_le]
    simp
  have double_block_equiv_1 : (derivative q).eval period_pair_function = N.eval period_pair_function + (period_pair_function - bL) * (derivative N).eval period_pair_function := by
    conv_lhs => rw [height_ratio_le]
    simp [derivative_mul]
  have definable_irreducible_chart_criterion : algebraMap L F period_pair_function = y := rfl
  have hbF : algebraMap L F bL = algebraMap k F b := rfl
  have h_loc_14388 : algebraMap L F (q.eval period_pair_function) = 0 := by rw [hlo_102, hq, definable_irreducible_chart_criterion, hpy]
  have h_loc_3709 : algebraMap L F ((derivative q).eval period_pair_function) = (derivative p).eval y := by
    rw [hlo_102, ← Polynomial.derivative_map, hq, definable_irreducible_chart_criterion]
  set r := algebraMap L F (q.eval bL) with hr
  set n₀ := algebraMap L F (N.eval period_pair_function) with hn₀
  set n₁ := algebraMap L F ((derivative N).eval period_pair_function) with hn₁
  have h_mem_1453 : n₀ ∈ L := (N.eval period_pair_function).2
  have h_mem_1757 : n₁ ∈ L := ((derivative N).eval period_pair_function).2
  have dimension_eq : 0 = r + (y - algebraMap k F b) * n₀ := by
    rw [← h_loc_14388, number_field_polynomial_4, map_add, map_mul, map_sub, definable_irreducible_chart_criterion, hbF]
  have dimension_eq_1 : (derivative p).eval y = n₀ + (y - algebraMap k F b) * n₁ := by
    rw [← h_loc_3709, double_block_equiv_1, map_add, map_mul, map_sub, definable_irreducible_chart_criterion, hbF]
  have h_le_1793 : integral_relation_over_subalgebra L s r := by
    have : r = p.eval (algebraMap k F b) := by rw [hr, hlo_102, hq, hbF]
    rw [this, Polynomial.eval_eq_sum_range]
    refine Finset.sum_induction _ (integral_relation_over_subalgebra L s) (fun a b ha hb => ha.add hb)
      (by simpa using integral_relation_over_subalgebra.const L s 0) fun i _ => (h_loc_24499 i).mul hsL ?_
    rw [← map_pow]
    exact integral_relation_over_subalgebra.const L s _
  have h_ne_zero_987 : n₀ ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le n₀ = 0 := by
    by_contra hcon
    have h1 : P.finrank_le_sum_local_contributions 1 n₀ := by
      rcases h_loc_16342 n₀ h_mem_1453 with h | h
      · exact Or.inl h
      · by_cases h0 : n₀ = 0
        · exact Or.inl h0
        · exact Or.inr (by have := not_and.mp hcon h0; omega)
    have h2 : P.finrank_le_sum_local_contributions 1 ((derivative p).eval y) := by
      rw [dimension_eq_1]
      exact hA k F P 1 _ _ h1 (by simpa using P.place_bound_const_mul hM hyb (h_loc_16342 n₁ h_mem_1757))
    rcases h2 with h | h
    · exact has_matrix_derivative_at_ratio h
    · omega
  have hr1 : P.finrank_le_sum_local_contributions 1 r := by
    have : r = -((y - algebraMap k F b) * n₀) := by linear_combination -dimension_eq
    rw [this]
    exact P.local_bound_neg hM (by simpa using P.place_bound_const_mul hM hyb (h_loc_16342 n₀ h_mem_1453))
  obtain ⟨w, h_le_1649, hw⟩ := h_loc_2456 r h_le_1793 hr1
  have hyA : integral_relation_over_subalgebra L s y := by
    refine ⟨b, -(w * n₀⁻¹), L.neg_mem (L.mul_mem h_le_1649 (hinv n₀ h_mem_1453 h_ne_zero_987.1 h_ne_zero_987.2)), ?_⟩
    have h1 : (y - algebraMap k F b) * n₀ = -(s * w) := by linear_combination -dimension_eq - hw
    calc y = algebraMap k F b + (y - algebraMap k F b) * n₀ * n₀⁻¹ := by
          rw [mul_inv_cancel_right₀ h_ne_zero_987.1]; ring
      _ = _ := by rw [h1]; ring
  have hBA : ∀ g ∈ B, integral_relation_over_subalgebra L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hxA
      · rw [Set.mem_singleton_iff.mp h]; exact hyA
    | algebraMap r => exact integral_relation_over_subalgebra.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have h_loc_14464 : ∀ g ∈ L, integral_relation_over_subalgebra L s g := by
    intro g hg
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := mem_place_subalgebra_iff.mp hg
    exact h_loc_19293 g' h (hBA g' hg') (hBA h hh) (h_loc_12207 h hh) h0 ho
  have hdvd : ∀ n : ℕ, ∀ g ∈ L, g ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le g = n → P.valuation_pow_degree_le_of_total_degree_le s ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g h_mem_2490 hg0 hgn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact dvd_zero _
      obtain ⟨g₁, hg₁, rfl⟩ := h_loc_2456 g (h_loc_14464 g h_mem_2490) (Or.inr (by omega))
      have h_lt_664 : g₁ ≠ 0 := right_ne_zero_of_mul hg0
      have h_loc_11950 := hM k F P s g₁ hs0 h_lt_664
      have hpos := (h_loc_16342 g₁ hg₁).resolve_left h_lt_664
      have hs := hs1.resolve_left hs0
      have := ih (P.valuation_pow_degree_le_of_total_degree_le g₁).toNat (by omega) g₁ hg₁ h_lt_664 (by omega)
      rw [Int.toNat_of_nonneg hpos] at this
      rw [← hgn, h_loc_11950]
      exact dvd_add dvd_rfl this
  have hpos := (h_loc_22355 f hf).resolve_left eq_zero_of_rat_mul_integral
  have := hdvd (P.valuation_pow_degree_le_of_total_degree_le f).toNat f (h_loc_12207 f hf) eq_zero_of_rat_mul_integral (by omega)
  rwa [Int.toNat_of_nonneg hpos] at this

theorem valuation_intermediate_field_bound_2 : valuation_extension_property_35 := by
  intro int_109 h_loc_22298 h_le_1681 h_loc_6884 _ hM hA hC hR hP k F _ _ _ _ Φ
  have h_loc_11649 : IsCurveFunctionField k F := inferInstance
  have := h_loc_11649.field_identity_eq
  set x := Φ.x with h_arg_1444
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c h
    have := Φ.hD
    rw [← h_arg_1444, h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  set K := IntermediateField.adjoin k ({x} : Set F) with hK
  have : FiniteDimensional K F := (h_loc_22298 k F x hnc).1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element K F
  have hgen : ∀ f : F, ∃ r ∈ Algebra.adjoin k ({x, y} : Set F),
      ∃ t ∈ Algebra.adjoin k ({x, y} : Set F), f = r / t := by
    intro f
    rw [← IntermediateField.mem_adjoin_iff_div, ← IntermediateField.adjoin_simple_adjoin_simple,
      hy]
    simp
  have hint : IsIntegral K y := IsIntegral.of_finite K y
  set p : F[X] := (minpoly K y).map (algebraMap K F) with h_loc_5588
  have hpy : p.eval y = 0 := by
    rw [h_loc_5588, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have has_matrix_derivative_at_ratio : (derivative p).eval y ≠ 0 := by
    rw [h_loc_5588, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Irreducible.separable (minpoly.irreducible hint)).aeval_derivative_ne_zero
      (minpoly.aeval K y)
  have h_loc_16179 : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ p.coeff n = g / h := by
    intro n
    have hmem : p.coeff n ∈ K := by
      rw [h_loc_5588, Polynomial.coeff_map]
      exact ((minpoly K y).coeff n).2
    obtain ⟨g, hg, h, hh, he⟩ := IntermediateField.mem_adjoin_iff_div.mp hmem
    by_cases h0 : h = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero,
        by rw [he, h0, div_zero, zero_div]⟩
    · exact ⟨g, hg, h, hh, h0, he⟩
  choose coordinate_bounds_double_dim h_loc_11898 hN hhN lie_103 hNe using h_loc_16179
  have hfin : ({P : Place_1 k F | ¬ P.finrank_le_sum_local_contributions 0 x} ∪ {P | ¬ P.finrank_le_sum_local_contributions 0 y} ∪
      {P | P.valuation_pow_degree_le_of_total_degree_le ((derivative p).eval y) ≠ 0} ∪
      ⋃ n ∈ Finset.range (p.natDegree + 1), {P : Place_1 k F | P.valuation_pow_degree_le_of_total_degree_le (hN n) ≠ 0}).Finite :=
    (((finite_places_failing_local_finrank_bound int_109 x).union (finite_places_failing_local_finrank_bound int_109 y)).union
      (int_109 k F _ has_matrix_derivative_at_ratio)).union
      (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => int_109 k F (hN n) (lie_103 n))
  refine hfin.subset fun P hsupp => ?_
  by_contra h_loc_9509
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not, not_exists,
    Finset.mem_range] at h_loc_9509
  obtain ⟨⟨⟨hxP, h_loc_22316⟩, hdP⟩, h_loc_86⟩ := h_loc_9509
  apply hsupp
  obtain ⟨c, hc⟩ := exists_constant_residue hM hA hC h_loc_6884 hP P hxP
  obtain ⟨b, hb⟩ := exists_constant_residue hM hA hC h_loc_6884 hP P h_loc_22316
  have hs0 : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have h_exists_30 : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F),
      ∃ h ∈ Algebra.adjoin k ({x} : Set F), h ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le h = 0 ∧ p.coeff n = g / h := by
    intro n
    by_cases hn : n < p.natDegree + 1
    · exact ⟨coordinate_bounds_double_dim n, h_loc_11898 n, hN n, hhN n, lie_103 n, h_loc_86 n hn, hNe n⟩
    · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, P.neighborhood_condition_prod hM, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  have hdvd : ∀ f ∈ Algebra.adjoin k ({x, y} : Set F), f ≠ 0 →
      P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F c) ∣ P.valuation_pow_degree_le_of_total_degree_le f := fun f hf eq_zero_of_rat_mul_integral =>
    local_contribution_comparison hM hA hC P hxP h_loc_22316 (by ring) hc hs0 hb p h_exists_30 hpy has_matrix_derivative_at_ratio hdP hf eq_zero_of_rat_mul_integral
  have hz := P.rec_101 hP
  have h_loc_8439 := P.homogeneous_reduction_ne_zero hP
  obtain ⟨r, hr, t, ht, exists_log_height_bound_of_monic⟩ := hgen P.exists_bounded_homogeneous_reduction
  have exc_101 : t ≠ 0 := by rintro rfl; rw [div_zero] at exists_log_height_bound_of_monic; exact h_loc_8439 exists_log_height_bound_of_monic
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_div] at exists_log_height_bound_of_monic; exact h_loc_8439 exists_log_height_bound_of_monic
  have he1 : P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F c) = 1 := by
    have hd : P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F c) ∣ 1 := by
      rw [← hz, exists_log_height_bound_of_monic, P.ord_div hM hr0 exc_101]
      exact dvd_sub (hdvd r hr hr0) (hdvd t ht exc_101)
    have hpos : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F c) := by
      have := hc.resolve_left hs0
      omega
    exact Int.eq_one_of_dvd_one hpos hd
  have hDs : Φ.D (x - algebraMap k F c) = 1 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact Φ.hD
  have analytic_polynomial_condition_of_special_linear : ∀ (E : Derivation k F F) (c : k), (E.restrictScalars ℤ) (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun E c => by simp
  have hpres : ∀ f ∈ P.R, Φ.D f ∈ P.R := fun f hf =>
    ((h_le_1681 k F P _ (Φ.D.restrictScalars ℤ) 0 he1 (analytic_polynomial_condition_of_special_linear Φ.D)).1.mpr
      (by simp [hDs])) f hf
  have h_mem_1236 : P.exists_bounded_homogeneous_reduction ∈ P.R := (hR k F P _).mpr (Or.inr (by rw [hz]; norm_num))
  have hxR : x ∈ P.R := (hR k F P _).mpr hxP
  have hDz : P.finrank_le_sum_local_contributions 0 (Φ.D P.exists_bounded_homogeneous_reduction) := (hR k F P _).mp (hpres _ h_mem_1236)
  show -(P.valuation_pow_degree_le_of_total_degree_le (Φ.D P.exists_bounded_homogeneous_reduction)) = 0
  by_cases hD0 : Φ.D P.exists_bounded_homogeneous_reduction = 0
  · rw [hD0, P.valuation_eq_exp_neg_order, neg_zero]
  set E := (Φ.D P.exists_bounded_homogeneous_reduction)⁻¹ • Φ.D with hE
  have h_loc_2030 : E P.exists_bounded_homogeneous_reduction = 1 := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hD0]
  have h_loc_4299 : E x = (Φ.D P.exists_bounded_homogeneous_reduction)⁻¹ := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, h_arg_1444, Φ.hD, mul_one]
  have h_mem_1618 : ∀ f ∈ P.R, E f ∈ P.R := fun f hf =>
    ((h_le_1681 k F P _ (E.restrictScalars ℤ) 0 hz (analytic_polynomial_condition_of_special_linear E)).1.mpr
      (by simp [h_loc_2030])) f hf
  have hinv : P.finrank_le_sum_local_contributions 0 (Φ.D P.exists_bounded_homogeneous_reduction)⁻¹ := by
    rw [← h_loc_4299]
    exact (hR k F P _).mp (h_mem_1618 x hxR)
  have h1 := hDz.resolve_left hD0
  have h2 := hinv.resolve_left (inv_ne_zero hD0)
  rw [P.valuation_exponent_inv_3 hM hD0] at h2
  omega

end w_arith.IntermediateFieldIndependence_2

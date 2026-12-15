import P.SeparatingFormFamily_M28235
import P.LieWordBoundOfInjectiveSumElim_M54676

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open scoped NNReal Classical

theorem finsum_eq_sum_filter {α : Type} (C : α → Prop) (φ : α → ℤ) (s : Finset α) (hs : ∀ x, C x → φ x ≠ 0 → x ∈ s) :
    ∑ᶠ (x) (_ : C x), φ x = ∑ x ∈ s with C x, φ x := by
  refine finsum_cond_eq_sum_of_cond_iff φ fun {x} hx => ?_
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨hs x h hx, h⟩, fun h => h.2⟩

theorem finsum_congr_on_predicates {α : Type} {C C' : α → Prop} {φ ψ : α → ℤ} (h : ∀ x, φ x ≠ 0 ∨ ψ x ≠ 0 → (C x ↔ C' x))
    (h' : ∀ x, C x → C' x → φ x = ψ x) : ∑ᶠ (x) (_ : C x), φ x = ∑ᶠ (x) (_ : C' x), ψ x := by
  refine finsum_congr fun x => ?_
  by_cases h1 : C x <;> by_cases h2 : C' x
  · simp [h1, h2, h' x h1 h2]
  · have : φ x = 0 := by by_contra h0; exact h2 ((h x (Or.inl h0)).1 h1)
    simp [h2, this]
  · have : ψ x = 0 := by by_contra h0; exact h1 ((h x (Or.inr h0)).2 h2)
    simp [h1, this]
  · simp [h1, h2]

theorem finsum_add_of_finite_support {α : Type} (C : α → Prop) {φ ψ : α → ℤ} (h : {x | C x ∧ φ x ≠ 0}.Finite)
    (h' : {x | C x ∧ ψ x ≠ 0}.Finite) :
    ∑ᶠ (x) (_ : C x), (φ x + ψ x) = ∑ᶠ (x) (_ : C x), φ x + ∑ᶠ (x) (_ : C x), ψ x :=
  finsum_mem_add_distrib' (s := {x | C x}) h h'

section Count
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : Bou_101) (C : Place_1 k F → Prop)
include hC

theorem exists_scalar_iterate {a : F} (ha : a ≠ 0) : {x | C x ∧ x.valuation_pow_degree_le_of_total_degree_le a ≠ 0}.Finite :=
  (hC.algebraic_relation k F a ha).subset fun _ h => h.2

theorem fractional_count_mul {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ∑ᶠ (x) (_ : C x), x.valuation_pow_degree_le_of_total_degree_le (a * a') = ∑ᶠ (x) (_ : C x), x.valuation_pow_degree_le_of_total_degree_le a + ∑ᶠ (x) (_ : C x), x.valuation_pow_degree_le_of_total_degree_le a' := by
  rw [← finsum_add_of_finite_support C (exists_scalar_iterate hC C ha) (exists_scalar_iterate hC C ha')]
  simp only [hC.intermediate_field_polynomial_condition_holds_6 k F _ a a' ha ha']

theorem constant_valuation_exponent_zero {c : k} (hc : c ≠ 0) : ∑ᶠ (x) (_ : C x), x.valuation_pow_degree_le_of_total_degree_le (algebraMap k F c) = 0 := by
  simp [hC.field_algebra_condition k F _ c hc]

theorem order_le_fiber_bound {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.finrank_le_sum_local_contributions 0 a) {y : Place_1 k F} (hy : C y) :
    y.valuation_pow_degree_le_of_total_degree_le a ≤ ∑ᶠ (x) (_ : C x), x.valuation_pow_degree_le_of_total_degree_le a := by
  rw [finsum_eq_sum_filter C _ (insert y (exists_scalar_iterate hC C ha).toFinset) fun x h1 h2 => by simp [h1, h2]]
  refine Finset.single_le_sum (f := fun x : Place_1 k F => x.valuation_pow_degree_le_of_total_degree_le a) (fun x hx => ?_) (by simp [hy])
  exact (x.filtration_iff_le_valuation ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem fiber_bound_nonneg {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.finrank_le_sum_local_contributions 0 a) : 0 ≤ ∑ᶠ (x) (_ : C x), x.valuation_pow_degree_le_of_total_degree_le a := by
  rw [finsum_eq_sum_filter C _ (exists_scalar_iterate hC C ha).toFinset fun x h1 h2 => by simp [h1, h2]]
  exact Finset.sum_nonneg fun x hx => (x.filtration_iff_le_valuation ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem exists_of_prescribed_valuation {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : ∃ x : Place_1 k F, ¬x.finrank_le_sum_local_contributions 0 a := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := hC.field_algebra_condition_20 k F a h
  exact ha c hc

omit hC in
theorem transcendental_of_ne_constants {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : Transcendental k a := by
  intro h
  have := IsCurveFunctionField.is_alg_closed (k := k) (F := F)
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)
  obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 h1
  exact ha c hc.symm

end Count

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem _root_.w_arith.IntermediateFieldIndependence_2.AlgebraicallyClosedValuedExtension.pol_103 (h : AlgebraicallyClosedValuedExtension L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (h.const l hl).le

theorem _root_.w_arith.IntermediateFieldIndependence_2.AlgebraicallyClosedValuedExtension.dir_103 (h : AlgebraicallyClosedValuedExtension L b) {c : Ω} {l : L} (hc : b (c - algebraMap L Ω l) < 1) :
    b c ≤ 1 := by
  simpa using b.map_add_le hc.le (h.pol_103 l)

theorem _root_.w_arith.IntermediateFieldIndependence_2.AlgebraicallyClosedValuedExtension.eq_of_square_corner_bounds (h : AlgebraicallyClosedValuedExtension L b) {c : Ω} {l l' : L}
    (hc : b (c - algebraMap L Ω l) < 1) (hc' : b (c - algebraMap L Ω l') < 1) : l = l' := by
  by_contra eva_108
  have := b.map_sub_lt hc' hc
  rw [sub_sub_sub_cancel_left, ← map_sub, h.const _ (sub_ne_zero.2 eva_108)] at this
  exact lt_irrefl _ this

theorem _root_.w_arith.IntermediateFieldIndependence_2.AlgebraicallyClosedValuedExtension.valuation_eq_one_iff_ne_zero (h : AlgebraicallyClosedValuedExtension L b) {c : Ω} {l : L}
    (hc : b (c - algebraMap L Ω l) < 1) : b c = 1 ↔ l ≠ 0 := by
  constructor
  · rintro h1 rfl
    simp [h1] at hc
  · intro hl
    have := b.map_add_eq_of_lt_right (x := c - algebraMap L Ω l) (y := algebraMap L Ω l) (by rwa [h.const l hl])
    simpa [h.const l hl] using this

theorem _root_.w_arith.IntermediateFieldIndependence_2.AlgebraicallyClosedValuedExtension.infinite_of_trivial_reduction (h : AlgebraicallyClosedValuedExtension L b) : Infinite L := by
  have := h.char
  infer_instance

theorem valuation_aggregate_le_iff {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} :
    valuation_aggregate v a ≤ s ↔ ∀ i, v i a ≤ s := by simp [valuation_aggregate]

theorem valuation_le_aggregate {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) (i : ι) : v i a ≤ valuation_aggregate v a :=
  valuation_aggregate_le_iff.1 le_rfl i

theorem valuation_aggregate_lt_iff {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} (hs : 0 < s) :
    valuation_aggregate v a < s ↔ ∀ i, v i a < s := by simp [valuation_aggregate, Finset.sup_lt_iff (show (⊥ : ℝ≥0) < s from hs)]

variable {S : FiniteFieldFamily L} (V : ResidueValuationFamily F S)

theorem localization_adjoint_eq (β : S.monodromy_comparison_condition) (C : Place_1 Ω F → Prop) : V.Loc (S.adj_100 β) C = V.Loc β C := by
  ext a
  simp only [ResidueValuationFamily.Loc, Set.mem_setOf_eq, S.pointwise_refl_eq_1 β]
  tauto

theorem reciprocal_charts_of_equivariant_map {f : F} {β : S.monodromy_comparison_condition} (h : V.EquivariantDomainMap f β) : V.ReciprocalAffineCharts Ω f β β := ⟨h, h, fun _ _ => rfl⟩

variable {V} in
theorem reciprocal_affine_charts_symm {f : F} {β β' : S.monodromy_comparison_condition} (h : V.ReciprocalAffineCharts Ω f β β') : V.ReciprocalAffineCharts Ω f β' β :=
  ⟨h.2.1, h.1, fun a ha => (h.2.2 a ha).symm⟩

variable {V} in
theorem reciprocal_charts_trans {f : F} {β β' β'' : S.monodromy_comparison_condition} (h : V.ReciprocalAffineCharts Ω f β β') (h' : V.ReciprocalAffineCharts Ω f β' β'') :
    V.ReciprocalAffineCharts Ω f β β'' := ⟨h.1, h'.2.1, fun a ha => (h.2.2 a ha).trans (h'.2.2 a ha)⟩

def integral_places_subring [IsCurveFunctionField Ω F] (hC : Bou_101) (β : S.monodromy_comparison_condition) (C : Place_1 Ω F → Prop) : Subring F where
  carrier := V.Loc β C
  mul_mem' ha hb := ⟨fun x hx => by simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (ha.1 x hx) (hb.1 x hx),
    by rw [map_mul]; exact mul_le_one' ha.2.1 hb.2.1, by rw [map_mul]; exact mul_le_one' ha.2.2 hb.2.2⟩
  one_mem' := ⟨fun x _ => by simpa using x.constant_regular_at_place hC.field_algebra_condition 1, by simp, by simp⟩
  add_mem' ha hb := ⟨fun x hx => hC.to_add_valuation_1 _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
    Valuation.map_add_le _ ha.2.1 hb.2.1, Valuation.map_add_le _ ha.2.2 hb.2.2⟩
  zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp, by simp⟩
  neg_mem' ha := ⟨fun x hx => x.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 (ha.1 x hx), by simpa using ha.2.1, by simpa using ha.2.2⟩

theorem bounded_constant_belongs_to_localization [IsCurveFunctionField Ω F] (hC : Bou_101) (hV : CompatibleValuationReductions b V) (β : S.monodromy_comparison_condition) (C : Place_1 Ω F → Prop) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ V.Loc β C :=
  ⟨fun x _ => x.constant_regular_at_place hC.field_algebra_condition c, by rwa [hV.ext], by rwa [hV.ext]⟩

variable {V} in
theorem evaluation_eq_adjoint_of_local (hb : AlgebraicallyClosedValuedExtension L b) {β : S.monodromy_comparison_condition} {C : Place_1 Ω F → Prop} (h : V.Germ b β C)
    (h' : V.Germ b (S.adj_100 β) C) {a : F} (ha : a ∈ V.Loc β C) : V.ev β a = V.ev (S.adj_100 β) a := by
  obtain ⟨x, hx⟩ := h.exists_strip_exp_power
  exact hb.eq_of_square_corner_bounds ((h.value a ha).2 x hx) ((h'.value a (by rwa [localization_adjoint_eq])).2 x hx)

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

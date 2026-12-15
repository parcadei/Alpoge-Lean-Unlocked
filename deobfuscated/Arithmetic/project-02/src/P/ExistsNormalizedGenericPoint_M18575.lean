import P.EquivariantRadialContraction_M86133
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds.FinsetFilter

open IntermediateFieldIndependence_2 Filter
open scoped Classical

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

omit [IsCurveFunctionField k K] in
theorem frame_sub_constant_ne_zero (X : Frame k K) (c : k) : X.x - algebraMap k K c ≠ 0 := by
  intro h
  have h1 := congrArg X.D h
  rw [map_sub, X.hD, Derivation.map_algebraMap, map_zero, sub_zero] at h1
  exact one_ne_zero h1

def exists_nearby_value_with_bounded_finset (X : Frame k K) (c : k) : Set (Place_1 k K) := {y | y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)}

theorem exists_finite_field_parameters (hL : Bou_101) (X : Frame k K) (c : k) : (exists_nearby_value_with_bounded_finset X c).Finite :=
  (hL.algebraic_relation k K _ (frame_sub_constant_ne_zero X c)).subset fun P hP => by
    have h1 := (P.filtration_iff_le_valuation (frame_sub_constant_ne_zero X c)).mp hP
    show P.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K c) ≠ 0
    omega

omit [IsCurveFunctionField k K] in
theorem pointwise_sum_eq_finsum (X : Frame k K) (c : k) (ψ : Place_1 k K → k) : pointwise_sum_mem X c ψ = ∑ᶠ y ∈ exists_nearby_value_with_bounded_finset X c, ψ y := rfl

theorem mem_zero_locus_iff_2 (hL : Bou_101) (X : Frame k K) (c : k) (P : Place_1 k K) :
    P ∈ exists_nearby_value_with_bounded_finset X c ↔ P.finrank_le_sum_local_contributions 0 X.x ∧ P.val X.x = c := by
  constructor
  · intro h
    refine ⟨?_, P.transfer_of_surjective_reindexing hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 h⟩
    have h1 := hL.to_add_valuation_1 k K P 0 _ _ (P.place_order_antitone (by norm_num) h) (P.constant_regular_at_place hL.field_algebra_condition c)
    rwa [sub_add_cancel] at h1
  · rintro ⟨h0, wed_100⟩
    have h1 := P.sub_residue_mem_next hL.field_extension_condition_31 h0
    rwa [wed_100] at h1

variable {s : ℕ}

def exi_109 (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : k :=
  b p.1 + ((p.2.2 : ℕ) : k) * (b p.2.1 - b p.1)

def one_le_valuation_of_integral_ratios (X : Frame k K) (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : Set (Place_1 k K) :=
  if exi_109 b p ∈ Set.range b then ∅ else exists_nearby_value_with_bounded_finset X (exi_109 b p)

theorem grid_locus_eq_iUnion (hL : Bou_101) (X : Frame k K) (b : Fin s → k) (L : ℕ) :
    eq_zero_of_grid_vanishing X b L = ⋃ p : Fin s × Fin s × Fin (L + 1), one_le_valuation_of_integral_ratios X b p := by
  ext P
  simp only [eq_zero_of_grid_vanishing, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨h0, hnr, a, j, l, hl, wed_100⟩
    have hp : exi_109 b ((a, j, ⟨l, by omega⟩) : Fin s × Fin s × Fin (L + 1)) = P.val X.x := by
      simp [exi_109, wed_100]
    refine ⟨(a, j, ⟨l, by omega⟩), ?_⟩
    simp only [one_le_valuation_of_integral_ratios, hp ▸ hnr, ↓reduceIte]
    exact (mem_zero_locus_iff_2 hL X _ P).mpr ⟨h0, hp.symm⟩
  · rintro ⟨p, hp⟩
    rw [one_le_valuation_of_integral_ratios] at hp
    split_ifs at hp with h
    · exact absurd hp (Set.notMem_empty _)
    · obtain ⟨h0, wed_100⟩ := (mem_zero_locus_iff_2 hL X _ P).mp hp
      exact ⟨h0, wed_100 ▸ h, p.1, p.2.1, p.2.2, by have := p.2.2.isLt; omega, by rw [wed_100]; rfl⟩

theorem finite_grid_zero_set (hL : Bou_101) (X : Frame k K) (b : Fin s → k) (L : ℕ) : (eq_zero_of_grid_vanishing X b L).Finite := by
  rw [grid_locus_eq_iUnion hL]
  refine Set.finite_iUnion fun p => ?_
  rw [one_le_valuation_of_integral_ratios]
  split_ifs
  · exact Set.finite_empty
  · exact exists_finite_field_parameters hL X _

end One

section residue_polynomial_condition

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IsCurveFunctionField k₀ F₀]
  [∀ i, IsCurveFunctionField k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} {X₀ : Frame k₀ F₀}
  {X : ∀ i, Frame k (F i)} {sp : ∀ i, Place_1 k₀ F₀ → Place_1 k (F i)}

theorem eventually_zero_locus_eq_image (hL : Bou_101) (h_loc_23776 : TwoPointTestFunction U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (commuting_matrix_polynomial_relation : PlaceSpecialization U φ Φ sp) (c : k₀) : ∀ᶠ i in U, exists_nearby_value_with_bounded_finset (X i) (φ i c) = sp i '' exists_nearby_value_with_bounded_finset X₀ c := by
  set f := X₀.x - algebraMap k₀ F₀ c with h_arg_5757
  have eq_zero_of_rat_mul_integral : f ≠ 0 := frame_sub_constant_ne_zero X₀ c
  have int_109 := hL.algebraic_relation k₀ F₀ f eq_zero_of_rat_mul_integral
  have hf : ∀ᶠ i in U, Φ i f = (X i).x - algebraMap k (F i) (φ i c) := by
    filter_upwards [h_loc_23776.hom.fg_adjoin_and_is_transcendence_basis X₀.x (algebraMap k₀ F₀ c), hx, h_loc_23776.comm c] with i h1 h2 h3
    rw [h1, h2, h3]
  have h1 : ∀ᶠ i in U, ∀ P ∈ {P : Place_1 k₀ F₀ | P.valuation_pow_degree_le_of_total_degree_le f ≠ 0}, ((sp i P).finrank_le_sum_local_contributions 1 (Φ i f) ↔ P.finrank_le_sum_local_contributions 1 f) :=
    (eventually_all_finite int_109).mpr fun P _ => commuting_matrix_polynomial_relation.ge P 1 f
  filter_upwards [hf, h1, commuting_matrix_polynomial_relation.exists_theta_mem_mul_with_smul_identity f, h_loc_23776.hom.local_factor_congruence eq_zero_of_rat_mul_integral] with i hfi h_integrable_63 h_loc_462 eva_108
  ext Q
  simp only [exists_nearby_value_with_bounded_finset, Set.mem_ofPred_eq, Set.mem_image]
  rw [← hfi, ← h_arg_5757]
  constructor
  · intro hQ
    have h_loc_3705 := (Q.filtration_iff_le_valuation eva_108).mp hQ
    obtain ⟨P, hP, rfl⟩ := h_loc_462 Q (by omega)
    exact ⟨P, (h_integrable_63 P hP).mp hQ, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    have hP1 := (P.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).mp hP
    exact (h_integrable_63 P (show P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 by omega)).mpr hP

omit [IsCurveFunctionField k₀ F₀] [∀ i, IsCurveFunctionField k (F i)] in
theorem eventually_inj_on_places (commuting_matrix_polynomial_relation : PlaceSpecialization U φ Φ sp) {S : Set (Place_1 k₀ F₀)} (hS : S.Finite) :
    ∀ᶠ i in U, Set.InjOn (sp i) S := by
  have h : ∀ᶠ i in U, ∀ P ∈ S, ∀ P' ∈ S, P ≠ P' → sp i P ≠ sp i P' :=
    (eventually_all_finite hS).mpr fun P _ => (eventually_all_finite hS).mpr fun P' _ => by
      by_cases h : P = P'
      · exact .of_forall fun _ h' => absurd h h'
      · exact (commuting_matrix_polynomial_relation.inj P P' h).mono fun _ hi _ => hi
  filter_upwards [h] with i hi P hP P' hP' he
  by_contra eva_108
  exact hi P hP P' hP' eva_108 he

theorem eventually_fiber_sum_specializes (hL : Bou_101) (h_loc_23776 : TwoPointTestFunction U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (commuting_matrix_polynomial_relation : PlaceSpecialization U φ Φ sp) (c : k₀) (h_loc_16503 : Place_1 k₀ F₀ → k₀) (ψ : ∀ i, Place_1 k (F i) → k)
    (hψ : ∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (h_loc_16503 P)) :
    ∀ᶠ i in U, pointwise_sum_mem (X i) (φ i c) (ψ i) = φ i (pointwise_sum_mem X₀ c h_loc_16503) := by
  have hS := exists_finite_field_parameters hL X₀ c
  filter_upwards [eventually_zero_locus_eq_image hL h_loc_23776 hx commuting_matrix_polynomial_relation c, eventually_inj_on_places commuting_matrix_polynomial_relation hS,
    (eventually_all_finite hS).mpr fun P _ => hψ P, h_loc_23776.const.pol_100 hS.toFinset h_loc_16503] with i h1 h2 h3 h4
  rw [pointwise_sum_eq_finsum, pointwise_sum_eq_finsum, h1, finsum_mem_image h2, finsum_mem_eq_finite_toFinset_sum _ hS,
    finsum_mem_eq_finite_toFinset_sum _ hS, h4]
  exact Finset.sum_congr rfl fun P hP => h3 P (hS.mem_toFinset.mp hP)

theorem eventually_specialize_moments (hL : Bou_101) (h_loc_23776 : TwoPointTestFunction U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (commuting_matrix_polynomial_relation : PlaceSpecialization U φ Φ sp) (z : Fin 2 → F₀) (J : ℕ × ℕ × ℕ) (f : F₀) :
    ∀ᶠ i in U, exists_eq_of_mixed_moments (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (exists_eq_of_mixed_moments X₀ z J f) := by
  have hψ : ∀ P, ∀ᶠ i in U, (sp i P).val (Φ i f) * (sp i P).val (Φ i (z 0)) ^ J.2.1 *
      (sp i P).val (Φ i (z 1)) ^ J.2.2 = φ i (P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2) := by
    intro P
    filter_upwards [commuting_matrix_polynomial_relation.val P f, commuting_matrix_polynomial_relation.val P (z 0), commuting_matrix_polynomial_relation.val P (z 1),
      h_loc_23776.const.mul (P.val f * P.val (z 0) ^ J.2.1) (P.val (z 1) ^ J.2.2),
      h_loc_23776.const.mul (P.val f) (P.val (z 0) ^ J.2.1), h_loc_23776.const.pow (P.val (z 0)) J.2.1,
      h_loc_23776.const.pow (P.val (z 1)) J.2.2] with i h1 h2 h3 h4 h5 abv_100 h7
    rw [h4, h5, abv_100, h7, h1, h2, h3]
  filter_upwards [eventually_fiber_sum_specializes hL h_loc_23776 hx commuting_matrix_polynomial_relation (J.1 : k₀)
    (fun P => P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2)
    (fun i Q => Q.val (Φ i f) * Q.val (Φ i (z 0)) ^ J.2.1 * Q.val (Φ i (z 1)) ^ J.2.2) hψ, h_loc_23776.const.natCast J.1] with i h1 h2
  simp only [exists_eq_of_mixed_moments]
  rw [← h2]
  exact h1

theorem eventually_integral_ratios (hL : Bou_101) (h_loc_23776 : TwoPointTestFunction U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (commuting_matrix_polynomial_relation : PlaceSpecialization U φ Φ sp) {s : ℕ} (b : Fin s → k₀) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) :
    ∀ᶠ i in U, one_le_valuation_of_integral_ratios (X i) (fun j => φ i (b j)) p = sp i '' one_le_valuation_of_integral_ratios X₀ b p := by
  have ht : ∀ᶠ i in U, exi_109 (fun j => φ i (b j)) p = φ i (exi_109 b p) := by
    filter_upwards [h_loc_23776.const.add (b p.1) (((p.2.2 : ℕ) : k₀) * (b p.2.1 - b p.1)),
      h_loc_23776.const.mul ((p.2.2 : ℕ) : k₀) (b p.2.1 - b p.1), h_loc_23776.const.fg_adjoin_and_is_transcendence_basis (b p.2.1) (b p.1),
      h_loc_23776.const.natCast (p.2.2 : ℕ)] with i h1 h2 h3 h4
    rw [exi_109, exi_109, h1, h2, h3, h4]
  by_cases hr : exi_109 b p ∈ Set.range b
  · obtain ⟨m, hm⟩ := hr
    filter_upwards [ht] with i hi
    have h1 : exi_109 (fun j => φ i (b j)) p ∈ Set.range fun j => φ i (b j) := ⟨m, by rw [hi]; show φ i (b m) = _; rw [hm]⟩
    have h2 : exi_109 b p ∈ Set.range b := ⟨m, hm⟩
    simp only [one_le_valuation_of_integral_ratios, h1, h2, ↓reduceIte, Set.image_empty]
  · have eva_108 : ∀ᶠ i in U, ∀ m, φ i (b m) ≠ φ i (exi_109 b p) :=
      eventually_all.mpr fun m => h_loc_23776.const.eval_ne_zero_iff_eventually fun h => hr ⟨m, h⟩
    filter_upwards [ht, eva_108, eventually_zero_locus_eq_image hL h_loc_23776 hx commuting_matrix_polynomial_relation (exi_109 b p)] with i h1 h2 h3
    have h4 : exi_109 (fun j => φ i (b j)) p ∉ Set.range fun j => φ i (b j) := by
      rintro ⟨m, hm⟩
      exact h2 m (hm.trans h1)
    simp only [one_le_valuation_of_integral_ratios, h4, hr, ↓reduceIte]
    rw [h1, h3]

theorem eventually_grid_locus_eq_image (hL : Bou_101) (h_loc_23776 : TwoPointTestFunction U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (commuting_matrix_polynomial_relation : PlaceSpecialization U φ Φ sp) {s : ℕ} (b : Fin s → k₀) (L : ℕ) :
    ∀ᶠ i in U, eq_zero_of_grid_vanishing (X i) (fun j => φ i (b j)) L = sp i '' eq_zero_of_grid_vanishing X₀ b L := by
  filter_upwards [eventually_all.mpr fun p => eventually_integral_ratios hL h_loc_23776 hx commuting_matrix_polynomial_relation b (L := L) p] with i hi
  rw [grid_locus_eq_iUnion hL, grid_locus_eq_iUnion hL, Set.image_iUnion]
  exact Set.iUnion_congr hi

end residue_polynomial_condition

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds.FinsetFilter

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open IntermediateFieldIndependence_2 FinsetFilter

theorem intermediate_polynomial_criterion : field_polynomial_system := by
  intro hL I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_loc_23776 X₀ X sp hx commuting_matrix_polynomial_relation
  exact ⟨fun c h_loc_16503 ψ hψ => eventually_fiber_sum_specializes hL h_loc_23776 hx commuting_matrix_polynomial_relation c h_loc_16503 ψ hψ, fun z J f => eventually_specialize_moments hL h_loc_23776 hx commuting_matrix_polynomial_relation z J f,
    fun s b L => ⟨finite_grid_zero_set hL X₀ b L, eventually_grid_locus_eq_image hL h_loc_23776 hx commuting_matrix_polynomial_relation b L⟩⟩

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

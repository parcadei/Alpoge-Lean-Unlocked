import P.TendstoOfFlatValuationTransfer_M36406

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem valuation_specialization_of_discriminant_error : valuation_specialization_of_siegel_family := by
  intro k l hF L Ω F _ _ _ _ _ _ t ht X b S M hM ι _ s Φ hs hΦ
  have hC := k.has_100
  obtain ⟨r1, r2⟩ := l.rings L Ω F t ht X b S M hM
  obtain ⟨f1, -⟩ := hF L Ω F t ht ι s hs.1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs.1
  have hg : ∀ β, local_section_value M s β ≠ 0 ∧ local_section_value M s β ∈ Set.range s ∧ ∀ j, s j / local_section_value M s β ∈ M.Pol_101 β := fun β => by
    refine Classical.epsilon_spec (p := fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.Pol_101 β) ?_
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => (comparison_valuation_ring M β).valuation (s i))
      ⟨i₀, Finset.mem_univ _⟩
    have hp : 0 < (comparison_valuation_ring M β).valuation (s i) :=
      lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))
    refine ⟨s i, (map_ne_zero _).1 hp.ne', ⟨i, rfl⟩, fun j => (hΦ _ (hs.2 j i) β).elim id fun h => ?_⟩
    have := ((r2 β).2.2.2 _ h).2.2.1
    rw [inv_inv] at this
    refine this (((comparison_valuation_ring M β).valuation_le_one_iff _).1 ?_)
    rw [map_div₀]
    exact div_le_one_of_le₀ (hi j (Finset.mem_univ _)) zero_le'
  have wed_100 : ∀ β : S.monodromy_comparison_condition, M.v β.1 (local_section_value M s β) = Finset.univ.sup fun e => M.v β.1 (s e) := fun β => by
    obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg β
    refine le_antisymm (hi ▸ Finset.le_sup (f := fun e => M.v β.1 (s e)) (Finset.mem_univ i))
      (Finset.sup_le fun e _ => ?_)
    have := (h2 e).2.1
    rwa [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero _).2 h0))] at this
  have ho : ∀ x : Place_1 Ω F, x.valuation_pow_degree_le_of_total_degree_le (local_section_value M s (M.sp x)) = low s x := fun x => by
    obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg (M.sp x)
    obtain ⟨-, a1, ⟨j, hj, a2⟩, -⟩ := f1 x
    have a3 := (h2 j).1 x (M.over_specialization x)
    have le_one_sub_inv_mul := a1 i
    rw [hi, x.filtration_iff_le_valuation h0] at le_one_sub_inv_mul
    rw [x.filtration_iff_le_valuation (div_ne_zero hj h0), x.ord_div hC.intermediate_field_polynomial_condition_holds_6 hj h0] at a3
    omega
  have hG : CompatibleLocalFactors M (local_section_value M s) := by
    refine ⟨fun β => (hg β).1, fun β => ?_, fun i P P' => (wed_100 ⟨i, P⟩).trans (wed_100 ⟨i, P'⟩).symm,
      (exists_linear_derivation_matrix Ω s).finite_support.subset fun x hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hg (S.adj_100 β)).2.1
      exact hj ▸ (hg β).2.2 j
    · rw [Set.mem_setOf_eq, ho] at hx
      simpa [(f1 x).1] using hx
  obtain ⟨def_101, ist_100, -⟩ := l.one L Ω F t ht X b S M hM _ hG
  refine ⟨hG, ?_, fun β => (hg β).2, fun i => ?_, fun x => ?_⟩
  · ext x
    rw [def_101 x _ (M.over_specialization x), ho, (f1 x).1]
  · obtain ⟨P⟩ := (hC.algebraic_field_condition_1 L (S.K i)).nonempty
    obtain ⟨e, he⟩ := (hg ⟨i, P⟩).2.1
    exact ⟨(l.deg L Ω F t ht X b S M hM _ hG).2.2 (s e) (fun β => (hg β).2.2 e) i
      (he ▸ (ist_100 ⟨i, P⟩).2.2.1.symm), (ist_100 ⟨i, P⟩).2.2.1.trans (wed_100 ⟨i, P⟩)⟩
  · obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg (M.sp x)
    refine le_antisymm (Finset.sup_le fun e _ => ?_)
      (hi ▸ Finset.le_sup (f := fun e => b.1 (x.val (s e / x.exists_bounded_homogeneous_reduction ^ low s x))) (Finset.mem_univ i))
    obtain ⟨a1, a2⟩ := ((r1 x).1 _).1 ((r1 x).2.2.2 _ (M.over_specialization x) _ (h2 e)).1
    have a3 := (normalized_element_order_zero_and_val_ne_zero hC x h0).2.1
    rw [ho] at a3
    rw [← div_mul_div_cancel₀ h0, x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 a1 (Or.inr a3.ge), map_mul]
    exact mul_le_of_le_one_left' a2

end w_arith.ValuedFieldExtensions_5.Inter

import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_symmetry_of_frame

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem fsum_divisor_eq_degree {k K : Type} [Field k] [Field K] [Algebra k K] (D : CartierDivisor k K) :
    ∑ᶠ P, D P = D.finrank_adjoin_le_card_of_galois_labels := by
  rw [finsum_eq_sum_of_support_subset (s := D.support) _ (by intro P hP; simpa using hP)]
  rfl

theorem quartic_height_difference {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {V : ResidueValuationFamily F S} (hK : V.NormalLevelSubgroup b) (β : S.monodromy_comparison_condition)
    {a g : F} (ha : a ≠ 0) (hg : g ≠ 0) : V.height_estimate_of_quartic_duplication Ω β (a / g) = V.height_estimate_of_quartic_duplication Ω β a - V.height_estimate_of_quartic_duplication Ω β g := by
  have h1 : V.height_estimate_of_quartic_duplication Ω β (1 : F) = 0 := by
    simpa using hK.even_height_inequalities_zero β 1 one_ne_zero
  have h2 := hK.translate_arithmetic_action β g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, h1] at h2
  rw [div_eq_mul_inv, hK.translate_arithmetic_action β a g⁻¹ ha (inv_ne_zero hg)]
  omega

end valuation_symmetry_of_frame

theorem valuation_symmetry_of_frame : valuation_prolongation_condition := by
  intro k h_loc_19244 h_ne_79 L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  obtain ⟨h_loc_15053, h_loc_2182, h_arg_7430, -⟩ := h_ne_79 L Ω F t ht X b S M hM G hG
  have hK : M.toResidueValuationFamily.NormalLevelSubgroup b.1 := k.normal_level_of_local_section ht hM
  have hC := k.has_100
  have two : ∀ φ, φ ≠ 0 → ∀ i, {P | M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧
      ∑ᶠ P, M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = valuation_exponent M G i := by
    intro φ hφ i
    obtain ⟨c, hc⟩ := hK.scale i φ hφ
    have hg : M.red i (c • φ) ≠ 0 := by
      intro h0
      have := (hM.ad_mul_vec_eq_zero_map i (c • φ) hc.le).mp h0
      rw [hc] at this
      exact lt_irrefl _ this
    have e : (fun P => M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (φ / G ⟨i, P⟩)) = ⇑(hol_100 L (M.red i (c • φ)) + coordinate_divisor M G i) := by
      funext P
      rw [valuation_symmetry_of_frame.quartic_height_difference hK _ hφ (hG.ne _), hK.eq_dehomogenization_of_homogeneous_iff ⟨i, P⟩ φ c hc, Finsupp.add_apply,
        holomorphic_order_eq_valuation_exponent hC.algebraic_relation hg, (h_loc_2182 ⟨i, P⟩).1]
      simp only
      ring
    refine ⟨?_, ?_⟩
    · have := (hol_100 L (M.red i (c • φ)) + coordinate_divisor M G i).finite_support
      refine this.subset fun P hP => ?_
      have h' := congrFun e P
      simp only [Set.mem_setOf_eq] at hP
      simp only [Function.mem_support]
      rw [← h']
      exact hP
    · rw [e, valuation_symmetry_of_frame.fsum_divisor_eq_degree, CartierDivisor.support_partial_degree_add, hC.algebra_condition_12 L _ _ hg, zero_add]
      rfl
  have star : ∀ β : S.monodromy_comparison_condition,
      M.exi_113 β (height_ratio_le M G) + (if β ∈ S.filtration_data_of_injective_cast then M.exi_113 (S.adj_100 β) (height_ratio_le M G) else 0) =
      coordinate_divisor M G β.1 β.2 + (if β ∈ S.filtration_data_of_injective_cast then coordinate_divisor M G (S.adj_100 β).1 (S.adj_100 β).2 else 0) := by
    intro β
    rw [← M.divisor_fiber_sum_decomposition (height_ratio_le M G) β]
    have e1 : ∑ᶠ (x) (_ : M.Over x β), height_ratio_le M G x = ∑ᶠ (x) (_ : M.Over x β), -x.valuation_pow_degree_le_of_total_degree_le (G β) :=
      finsum_congr fun x => finsum_congr fun hx => h_loc_15053 x β hx
    rw [e1]
    simp_rw [finsum_neg_distrib]
    rw [k.finsum_over_fiber_eq_base_add_ite ht hM β (hG.ne β), (h_loc_2182 β).1, (h_loc_2182 β).2.1]
    split_ifs <;> ring
  have one : (height_ratio_le M G).finrank_adjoin_le_card_of_galois_labels = ∑ i, valuation_exponent M G i := by
    set T : Finset S.monodromy_comparison_condition := S.filtration_data_of_injective_cast ∪ (height_ratio_le M G).support.image M.sp ∪
      Finset.univ.sigma fun i => (coordinate_divisor M G i).support with hT
    have h1 : (height_ratio_le M G).finrank_adjoin_le_card_of_galois_labels = ∑ β ∈ T, M.exi_113 β (height_ratio_le M G) :=
      M.degree_eq_sum_fibers _ T fun x hx => by
        rw [hT]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    have h2 : ∑ i, valuation_exponent M G i = ∑ β ∈ T, coordinate_divisor M G β.1 β.2 :=
      S.sum_degrees_eq_sum_sigma (coordinate_divisor M G) T fun i P hP => by
        rw [hT]
        exact Finset.mem_union_right _
          (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finsupp.mem_support_iff.mpr hP⟩)
    have hsub : S.filtration_data_of_injective_cast ⊆ T := by
      rw [hT]; exact Finset.subset_union_left.trans Finset.subset_union_left
    rw [h1, h2, ← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := fun β => coordinate_divisor M G β.1 β.2)]
    have ho : ∑ β ∈ T \ S.filtration_data_of_injective_cast, M.exi_113 β (height_ratio_le M G) = ∑ β ∈ T \ S.filtration_data_of_injective_cast, coordinate_divisor M G β.1 β.2 := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_neg (Finset.mem_sdiff.mp hβ).2, add_zero] at this
      exact this
    have hn : ∑ β ∈ S.filtration_data_of_injective_cast, (M.exi_113 β (height_ratio_le M G) + M.exi_113 (S.adj_100 β) (height_ratio_le M G)) =
        ∑ β ∈ S.filtration_data_of_injective_cast, (coordinate_divisor M G β.1 β.2 + coordinate_divisor M G (S.adj_100 β).1 (S.adj_100 β).2) := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_pos hβ] at this
      exact this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      S.sum_marked_fiber_reindex (fun β => M.exi_113 β (height_ratio_le M G)),
      S.sum_marked_fiber_reindex (fun β => coordinate_divisor M G β.1 β.2)] at hn
    rw [ho]
    simp only at hn ⊢
    omega
  refine ⟨one, two, ?_⟩
  intro φ hφ i wed_100
  have h_le_170 : φ ≠ 0 := by
    rintro rfl
    rw [map_zero] at wed_100
    exact h_arg_7430 i wed_100.symm
  rw [← (two φ h_le_170 i).2]
  refine finsum_nonneg fun P => ?_
  set β : S.monodromy_comparison_condition := ⟨i, P⟩ with hβ
  have hO : φ / G β ∈ M.Pol_101 β := hφ β
  have hv1 : M.v β.1 (φ / G β) = 1 := by
    rw [map_div₀, ← (h_loc_2182 β).2.2.1]
    simp only [hβ]
    rw [wed_100]
    exact div_self (h_arg_7430 i)
  have exists_bounded_automorphy_factor_1 : M.height_estimate_of_quartic_duplication Ω β (φ / G β) = β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (φ / G β)) := by
    have := hK.eq_dehomogenization_of_homogeneous_iff β (φ / G β) 1 (by rw [one_smul]; exact hv1)
    rwa [one_smul] at this
  have hR := (h_loc_19244 L Ω F t ht X b S M hM).2 β
  have hreg : β.2.finrank_le_sum_local_contributions 0 (M.red β.1 (φ / G β)) := ((hR.1 _).mp (hR.2.2.2 _ hO).1).2
  have eva_108 : M.red β.1 (φ / G β) ≠ 0 := by
    intro h0
    have := (hM.ad_mul_vec_eq_zero_map β.1 _ hv1.le).mp h0
    rw [hv1] at this
    exact lt_irrefl _ this
  show 0 ≤ M.height_estimate_of_quartic_duplication Ω β (φ / G β)
  rw [exists_bounded_automorphy_factor_1]
  rcases hreg with h | h
  · exact absurd h eva_108
  · exact h

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound

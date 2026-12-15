import P.TendstoOfFlatValuationTransfer_M36406

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace two_operator_vanishing_principle

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FiniteFieldFamily L} [IsCurveFunctionField Ω F] {t : Ω}

theorem valuation_monomial_estimate (k : NormalLevelSubgroup) (l : DiscriminantErrorHypotheses) (ht : TrivialPolynomialReduction L t) (X : Frame Ω F) {b : AbsoluteValueExtensionPoint L t} {M : AnalyticLocalSection Ω F S}
    (hM : LocalSectionSlopeCondition b.1 M) {β : S.monodromy_comparison_condition} {x : Place_1 Ω F} (hx : M.Over x β) {u : F} (h0 : u ≠ 0) (hu : u ∈ M.Pol_101 β)
    (hu' : u⁻¹ ∈ M.Pol_101 β) : x.valuation_pow_degree_le_of_total_degree_le u = 0 ∧ b.1 (x.val u) = 1 := by
  obtain ⟨r1, -, -, r2⟩ := (l.rings L Ω F t ht X b S M hM).1 x
  obtain ⟨h1, h2⟩ := (r1 _).1 (r2 β hx u hu).1
  obtain ⟨h3, h4⟩ := (r1 _).1 (r2 β hx _ hu').1
  rw [x.filtration_iff_le_valuation (inv_ne_zero h0), x.valuation_exponent_inv_3 k.has_100.intermediate_field_polynomial_condition_holds_6 h0] at h3
  have h5 : x.valuation_pow_degree_le_of_total_degree_le u = 0 := by
    rw [x.filtration_iff_le_valuation h0] at h1
    omega
  rw [x.map_inv_of_mem k.has_100 h0 h5, map_inv₀] at h4
  have abv_100 : b.1 (x.val u) ≠ 0 := (map_ne_zero _).2 ((x.value_ne_zero_iff_order_eq_zero k.has_100 h0 h1).2 h5)
  exact ⟨h5, le_antisymm h2 ((inv_le_one₀ (pos_iff_ne_zero.2 abv_100)).1 h4)⟩

def equivariant_prime_family_bound (M : AnalyticLocalSection Ω F S) (b : Valuation Ω ℝ≥0) (G G' : S.monodromy_comparison_condition → F) (σ σ' : F) (β : S.monodromy_comparison_condition) : ℝ :=
  ∑ x ∈ (hol_100 Ω σ + height_ratio_le M G).support with M.sp x = β,
    (hol_100 Ω σ + height_ratio_le M G) x * eta_100 (b (x.val (σ' / G' (M.sp x)))) -
      eta_100 (M.v β.1 σ' / coordinate_value_sup M G' β.1) * M.height_estimate_of_quartic_duplication Ω β (σ / G β)

variable (k : NormalLevelSubgroup) (l : DiscriminantErrorHypotheses) (ht : TrivialPolynomialReduction L t) (X : Frame Ω F) {b : AbsoluteValueExtensionPoint L t} {M : AnalyticLocalSection Ω F S}
  (hM : LocalSectionSlopeCondition b.1 M) {G G' : S.monodromy_comparison_condition → F} {σ σ' : F} (hG : CompatibleLocalFactors M G) (hG' : CompatibleLocalFactors M G') (hσ : σ ≠ 0) (hσ' : σ' ≠ 0)
include k l ht X hM hG hσ

theorem valuation_exponent_eq_of_agree {β : S.monodromy_comparison_condition} {x : Place_1 Ω F} (hx : M.Over x β) : x.valuation_pow_degree_le_of_total_degree_le (σ / G β) = (hol_100 Ω σ + height_ratio_le M G) x := by
  rw [x.ord_div k.has_100.intermediate_field_polynomial_condition_holds_6 hσ (hG.ne β), Finsupp.add_apply, holomorphic_order_eq_valuation_exponent k.has_100.algebraic_relation hσ,
    (l.one L Ω F t ht X b S M hM G hG).1 x β hx, sub_eq_add_neg]

theorem lie_word_functional_of_graph_condition (T : ∀ i, Finset (Place_1 L (S.K i)))
    (h1 : ∀ x ∈ (hol_100 Ω σ + height_ratio_le M G).support, M.sp x ∈ Finset.univ.sigma T)
    (h2 : ∀ i P, M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (σ / G ⟨i, P⟩) ≠ 0 → P ∈ T i) :
    ∑ β ∈ Finset.univ.sigma T, equivariant_prime_family_bound M b.1 G G' σ σ' β =
      (hol_100 Ω σ + height_ratio_le M G).sum (fun x j => j * eta_100 (b.1 (x.val (σ' / G' (M.sp x))))) -
        ∑ i, eta_100 (M.v i σ' / coordinate_value_sup M G' i) * valuation_exponent M G i := by
  unfold equivariant_prime_family_bound
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to h1, Finset.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).2), finsum_eq_sum_of_support_subset (s := T i) _
    fun P hP => h2 i P hP]
  simp [Finset.mul_sum]

include hG' hσ'

theorem equivariant_prime_bound_cases (hd : ∀ x, (hol_100 Ω σ + height_ratio_le M G) x = 0 ∨ (hol_100 Ω σ' + height_ratio_le M G') x = 0) (β : S.monodromy_comparison_condition) :
    log_derivative_identity M b.1 β (σ / G β) (σ' / G' β) =
      equivariant_prime_family_bound M b.1 G G' σ σ' β + if β ∈ S.filtration_data_of_injective_cast then equivariant_prime_family_bound M b.1 G G' σ σ' (S.adj_100 β) else 0 := by
  have hV := k.normal_level_of_local_section ht hM
  obtain ⟨-, g2, -⟩ := l.one L Ω F t ht X b S M hM G hG
  obtain ⟨-, h_loc_24544, -⟩ := l.one L Ω F t ht X b S M hM G' hG'
  have h1 : ∑ᶠ (x) (_ : M.Over x β), (x.valuation_pow_degree_le_of_total_degree_le (σ / G β) : ℝ) * eta_100 (b.1 (x.val (σ' / G' β))) =
      ∑ x ∈ (hol_100 Ω σ + height_ratio_le M G).support with M.Over x β,
        (hol_100 Ω σ + height_ratio_le M G) x * eta_100 (b.1 (x.val (σ' / G' (M.sp x)))) := by
    rw [finsum_cond_eq_sum_of_cond_iff _ (p := fun x => M.Over x β)
      (t := (hol_100 Ω σ + height_ratio_le M G).support.filter fun x => M.Over x β)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, hx⟩ := Finset.mem_filter.1 hx
      have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx1)
      rw [valuation_exponent_eq_of_agree k l ht X hM hG hσ hx]
      rcases hx with h | h
      · rw [h]
      · have hx : M.Over x β := Or.inr h
        have hA := lead_is_real_valuation k.has_100 b.1 x
        obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := valuation_monomial_estimate k l ht X hM hx (div_ne_zero (hG'.ne _) (hG'.ne _)) (hG'.adj_100 β) (by
          have := hG'.adj_100 (S.adj_100 β)
          rwa [S.pointwise_refl_eq_1, M.atlas_invariant_under_adjoint, ← inv_div] at this)
        have triple_sub_one_mul_eq_zero := hA.hol_100 (hG'.ne (S.adj_100 β)) (hG'.ne β)
        rw [lead_of_exponent_zero _ u1, mem_subfield_of_algebraic_sequence, multiplier_one] at triple_sub_one_mul_eq_zero
        rw [← lead_of_exponent_zero _ ((valuation_exponent_eq_of_agree k l ht X hM hG' hσ' hx).trans h0),
          ← lead_of_exponent_zero _ ((valuation_exponent_eq_of_agree k l ht X hM hG' hσ' (M.over_specialization x)).trans h0), hA.hol_100 hσ' (hG'.ne _),
          hA.hol_100 hσ' (hG'.ne _), h]
        congr 1
        linarith
    · intro x hx
      refine ⟨fun h => Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => hx ?_, h⟩,
        fun h => (Finset.mem_filter.1 h).2⟩
      simp [valuation_exponent_eq_of_agree k l ht X hM hG hσ h, h0]
  unfold log_derivative_identity equivariant_prime_family_bound
  rw [h1, map_div₀, map_div₀, ← (h_loc_24544 β).2.2.1, ← (h_loc_24544 β).2.2.2]
  by_cases hβ : β ∈ S.filtration_data_of_injective_cast
  · have exists_bounded_automorphy_factor_1 : is_real_valuation fun a => (M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) a : ℝ) := fun a a' ha ha' => by simp [hV.translate_arithmetic_action _ a a' ha ha']
    have h2 : (M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) (σ / G β) : ℝ) = M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) (σ / G (S.adj_100 β)) := by
      have e1 := exists_bounded_automorphy_factor_1.hol_100 hσ (hG.ne β)
      have e2 := exists_bounded_automorphy_factor_1.hol_100 hσ (hG.ne (S.adj_100 β))
      have spe_100 := neg_injective ((g2 β).2.1.symm.trans (g2 (S.adj_100 β)).1)
      rw [e1, e2, spe_100]
    rw [if_pos hβ, if_pos hβ, h2]
    rw [show ((hol_100 Ω σ + height_ratio_le M G).support.filter fun x => M.Over x β) =
      ((hol_100 Ω σ + height_ratio_le M G).support.filter fun x => M.sp x = β) ∪
        (hol_100 Ω σ + height_ratio_le M G).support.filter fun x => M.sp x = S.adj_100 β by
          ext x; simp only [Finset.mem_filter, Finset.mem_union]; exact and_or_left,
      Finset.sum_union (Finset.disjoint_filter.2 fun x _ h h' => S.mem_moved_set_iff_1.1 hβ                 (h'.symm.trans h))]
    ring
  · rw [if_neg hβ, if_neg hβ]
    simp only [AnalyticLocalSection.Over, S.not_mem_iff_fixed.1 hβ, or_self]
    ring

end two_operator_vanishing_principle

theorem intermediate_valuation_comparison_holds : two_operator_vanishing_of_tensor_density := by
  intro k l hS L Ω F _ _ _ _ _ _ t ht X b S M hM G G' σ σ' hG hG' hσ hσ' hd
  let T₀ : Finset S.monodromy_comparison_condition := S.filtration_data_of_injective_cast ∪ ((hol_100 Ω σ + height_ratio_le M G).support ∪ (hol_100 Ω σ' + height_ratio_le M G').support).image M.sp
  let T : ∀ i, Finset (Place_1 L (S.K i)) := fun i => T₀.preimage (fun P => (⟨i, P⟩ : S.monodromy_comparison_condition))
    (sigma_mk_injective (β := fun i => Place_1 L (S.K i))).injOn ∪
    (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).1.toFinset ∪
      ((l.deg L Ω F t ht X b S M hM G' hG').2.1 σ' hσ' i).1.toFinset)
  have hT : T₀ ⊆ Finset.univ.sigma T := fun β hβ =>
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_preimage.2 hβ)⟩
  have e1 := two_operator_vanishing_principle.lie_word_functional_of_graph_condition (G' := G') (σ' := σ') k l ht X hM hG hσ T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h))
  have e2 := two_operator_vanishing_principle.lie_word_functional_of_graph_condition (G' := G) (σ' := σ) k l ht X hM hG' hσ' T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))
  have spe_100 : ∀ β, _ := fun β => ((two_operator_vanishing_principle.equivariant_prime_bound_cases k l ht X hM hG hG' hσ hσ' hd β).symm.trans
    (hS L Ω F t ht X b S M hM β _ _ (div_ne_zero hσ (hG.ne β)) (div_ne_zero hσ' (hG'.ne β)) fun x hx => by
      rw [two_operator_vanishing_principle.valuation_exponent_eq_of_agree k l ht X hM hG hσ hx, two_operator_vanishing_principle.valuation_exponent_eq_of_agree k l ht X hM hG' hσ' hx]
      exact hd x)).trans (two_operator_vanishing_principle.equivariant_prime_bound_cases k l ht X hM hG' hG hσ' hσ (fun x => (hd x).symm) β)
  have finite_prime_condition_of_max_valuation_diff : ∑ β ∈ Finset.univ.sigma T, (two_operator_vanishing_principle.equivariant_prime_family_bound M b.1 G G' σ σ' β - two_operator_vanishing_principle.equivariant_prime_family_bound M b.1 G' G σ' σ β) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_union_left.trans hT) fun β _ hβ => by
      have := spe_100 β
      rw [if_neg hβ, if_neg hβ] at this
      linarith]
    have h1 := S.sum_marked_fiber_reindex fun β => two_operator_vanishing_principle.equivariant_prime_family_bound M b.1 G G' σ σ' β - two_operator_vanishing_principle.equivariant_prime_family_bound M b.1 G' G σ' σ β
    have h2 : ∑ β ∈ S.filtration_data_of_injective_cast, ((two_operator_vanishing_principle.equivariant_prime_family_bound M b.1 G G' σ σ' β - two_operator_vanishing_principle.equivariant_prime_family_bound M b.1 G' G σ' σ β) +
        (two_operator_vanishing_principle.equivariant_prime_family_bound M b.1 G G' σ σ' (S.adj_100 β) - two_operator_vanishing_principle.equivariant_prime_family_bound M b.1 G' G σ' σ (S.adj_100 β))) = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        have := spe_100 β
        rw [if_pos hβ, if_pos hβ] at this
        linarith
    rw [Finset.sum_add_distrib, h1] at h2
    linarith
  rw [Finset.sum_sub_distrib, e1, e2] at finite_prime_condition_of_max_valuation_diff
  unfold product_expansion_of_local_factors
  linarith

end w_arith.ValuedFieldExtensions_5.Inter

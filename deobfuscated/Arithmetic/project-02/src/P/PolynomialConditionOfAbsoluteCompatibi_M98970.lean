import P.NumberFieldValuationOfDomainMap_M92561

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module Height
open w_arith.dyadic_derivation_condition.HeightOnePrimes_1 w_arith.dyadic_derivation_condition.ArithmeticPolynomial_3

namespace w_arith.ValuedFieldExtensions_1

theorem is_algebraic_over_adjoin {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (E : IntermediateField L K)
    (τ : Fin p → E) (hE : HasTrdeg_1 L E p) (hτ : AlgebraicIndependent L fun a => (τ a : K)) (a : E) :
    IsAlgebraic (IntermediateField.adjoin L (Set.range fun a => (τ a : K))) (a : K) := by
  obtain ⟨s, hs⟩ := hE
  have h_le_3157 : AlgebraicIndependent L τ := AlgebraicIndependent.of_comp E.val hτ
  have hb : IsTranscendenceBasis L τ :=
    h_le_3157.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have halg := hb.isAlgebraic_field.isAlgebraic a
  set B := IntermediateField.adjoin L (Set.range fun a => (τ a : K))
  have hmem : ∀ x : IntermediateField.adjoin L (Set.range τ), ((x : E) : K) ∈ B := fun x => by
    have h1 := (IntermediateField.map_mem_map (S := IntermediateField.adjoin L (Set.range τ)) (f := E.val)).2 x.2
    rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h1
  let φ : IntermediateField.adjoin L (Set.range τ) →+* B :=
    (E.val.toRingHom.comp (algebraMap _ E)).codRestrict B hmem
  exact halg.ringHom_of_comp_eq φ E.val.toRingHom φ.injective (by ext; rfl)

theorem polynomial_condition_of_absolute_compatibility : absolute_value_valuation_compatibility_1 → polynomial_value_compatibility := by
  classical
  intro h_arg_9910 L K _ _ _ _ X Δ p m E τ f T₀ hE hlo_133
  set h_loc_19901 : Fin p → K := fun a => (τ a : K) with h_loc_21611
  set complex_function_space : Fin (p + 1) → K := fun i => (f i : K) with hfK
  have h_loc_22972 : Δ.transform_graded_equations.projective_tuple_condition_1 m h_loc_19901 complex_function_space := hlo_133
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have relative_arithmetic_height := dyadic_derivation_condition.valuation_extension_condition_holds_6 dyadic_derivation_condition.global_valuation_condition_holds dyadic_derivation_condition.polynomial_bound_hypothesis_holds
  have h_loc_7825 := dyadic_derivation_condition.theta_valuation_of_bombieri_lang_and_valuation dyadic_derivation_condition.bombieri_lang_conjecture_holds dyadic_derivation_condition.ideal_valuation_comparison relative_arithmetic_height
  obtain ⟨hτ, -, -⟩ := relative_arithmetic_height L K X Δ.transform_graded_equations p m h_loc_19901 complex_function_space h_loc_22972
  obtain ⟨D, r', u, G, period_function_space, S, C₁, hD, hu, hne_106, h_loc_21359⟩ := h_loc_7825 L K X Δ.transform_graded_equations p m h_loc_19901 complex_function_space h_loc_22972
  obtain ⟨eq_zero_of_rat_mul_integral, hg⟩ := adjoin_ratios_of_span Δ.transform_graded_equations h_loc_22972
  have hsub : IntermediateField.adjoin L (Set.range h_loc_19901 ∪ Set.range complex_function_space) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  let T₁ : Finset K := Finset.univ.image complex_function_space ∪ T₀.image (fun a : E => (a : K)) ∪ period_function_space
  obtain ⟨A₁, hA₁⟩ := h_arg_9910 L K (Set.range h_loc_19901) T₁
  obtain ⟨A₂, hA₂⟩ := h_arg_9910 L K (Set.range h_loc_19901 ∪ Set.range complex_function_space) period_function_space
  set kf : IntermediateField ℚ L := IntermediateField.adjoin ℚ ((A₁ ∪ A₂ ∪ S : Finset L) : Set L) with hkf
  haveI : CharZero kf := charZero_of_injective_algebraMap (algebraMap ℚ kf).injective
  have hk : (⊤ : IntermediateField ℚ kf).FG :=
    IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset _))
  have h_mem_1874 : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ kf := fun a ha => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 ha)
  have hrange : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ Set.range (algebraMap kf L) := fun a ha => ⟨⟨a, h_mem_1874 a ha⟩, rfl⟩
  have h_loc_22408 := hA₁ kf fun a ha => hrange a (by simp [ha])
  have h_loc_18509 := hA₂ kf fun a ha => hrange a (by simp [ha])
  obtain ⟨r, t, ht⟩ := dyadic_derivation_condition.AlgebraicPoint.exists_fin_transcendence_basis_of_fg hk
  have hinj : Function.Injective (algebraMap kf L) := (algebraMap kf L).injective
  have h_loc_3934 : ∀ a : E, IsAlgebraic (IntermediateField.adjoin L (Set.range h_loc_19901)) (a : K) :=
    is_algebraic_over_adjoin E τ hE hτ
  have h_mem_602 : ∀ a ∈ T₁, a ∈ E := by
    intro a ha
    simp only [T₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with (⟨i, rfl⟩ | ⟨b, -, rfl⟩) | ha
    · exact (f i).2
    · exact b.2
    · exact hsub (hne_106 a ha)
  have h_mem_704 : ∀ a ∈ T₁, IsAlgebraic (IntermediateField.adjoin kf (Set.range h_loc_19901)) a := fun a ha =>
    (h_loc_22408 a ha).2 (h_loc_3934 ⟨a, h_mem_602 a ha⟩)
  let D' : Fin p → Derivation kf K K := fun a => (D a).restrictScalars kf
  let S' : Finset kf := S.subtype (· ∈ kf)
  let h_loc_7208 : Finset K := T₀.image (fun a : E => (a : K)) ∪ period_function_space
  have h_subset_58 : h_loc_7208 ⊆ T₁ := by
    intro a ha
    simp only [h_loc_7208, T₁, Finset.mem_union] at ha ⊢
    tauto
  obtain ⟨G₀', h_arg_9430, h_arg_10691, hFH⟩ := number_field_valuation_of_domain_map kf K p m r r' h_loc_19901 complex_function_space t D' u S' h_loc_7208 hk ht
    (hτ.restrictScalars hinj) eq_zero_of_rat_mul_integral (hg.restrictScalars hinj)
    (fun i => h_mem_704 _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    (fun a i => hD a i)
    (fun b => ⟨(hu b).1, fun i => (h_loc_18509 _ ((hu b).2 i)).1 (hne_106 _ ((hu b).2 i))⟩)
    (fun a ha => h_mem_704 a (h_subset_58 ha))
  have h_le_8714 : IntermediateField.adjoin kf (Set.range h_loc_19901 ∪ Set.range complex_function_space) ≤ E.restrictScalars kf := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  have h_mem_760 : ∀ a ∈ G₀', a ∈ E := fun a ha =>
    (h_arg_10691 a ha).elim (fun h => h_mem_602 a (h_subset_58 h)) fun h => h_le_8714 h
  refine ⟨r, fun i => (t i : L), G, G₀'.subtype (· ∈ E), ht.1.map' (f := kf.val) Subtype.val_injective,
    fun a ha => Finset.mem_subtype.2 (h_arg_9430 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))),
    fun d => ?_⟩
  obtain ⟨C, hC⟩ := hFH C₁ d
  refine ⟨C, fun F _ _ z T hd h_mem_1416 h_mem_1605 hq hlo_168 a ha => ?_⟩
  have hz : ∀ a ∈ G₀', a ∈ z.A := fun a ha => h_mem_1605 ⟨a, h_mem_760 a ha⟩ (Finset.mem_subtype.2 ha)
  have hB : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have h_mem_2436 : ∑ c ∈ S', logHeight₁ (z.val (algebraMap kf K c)) =
      ∑ c ∈ S, logHeight₁ (z.val (algebraMap L K c)) :=
    Finset.sum_subtype_of_mem (fun c => logHeight₁ (z.val (algebraMap L K c))) fun c hc => h_mem_1874 c (by simp [hc])
  obtain ⟨a', b', hab⟩ := h_loc_21359 F z T h_mem_1416 (fun a ha => hz a (h_arg_9430 (Finset.mem_union_right _ ha))) hlo_168
  exact hC F z _ hd hB hz hq ⟨a', b', by rw [h_mem_2436]; exact hab⟩ a (Finset.mem_subtype.1 ha)

end w_arith.ValuedFieldExtensions_1

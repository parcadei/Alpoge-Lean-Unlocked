import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace subfield_property_of_polynomial_valuation

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem comap_valuation_eq_one_iff_1 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a : E) :
    (O.comap φ).valuation a = 1 ↔ O.valuation (φ a) = 1 := by
  have h1 := comap_valuation_le_iff_7 φ O a 1
  have h2 := comap_valuation_le_iff_7 φ O 1 a
  simp only [map_one] at h1 h2
  constructor
  · intro h
    exact le_antisymm (h1.1 h.le) (h2.1 h.ge)
  · intro h
    exact le_antisymm (h1.2 h.le) (h2.2 h.ge)

end subfield_property_of_polynomial_valuation

theorem subfield_property_of_polynomial_valuation : extension_degree_condition := by
  intro extension_algebra_condition trdeg centre integral_submodule_inequalities finiteSupport restriction refine base_condition_10 intermediate_field_condition_67
  rintro L K _ _ _ _ X E hX ⟨Y₀⟩
  classical
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨p, hp⟩ := trdeg L E ⟨Y₀⟩
  obtain ⟨T, h_loc_18017, hT⟩ := intermediate_field_condition_67 L K X E Y₀ n p hn hp hX
  have hS : {O : ValuationSubring K | projective_image_valuation_subring_condition X O ∧ ∃ a ∈ T, O.valuation a ≠ 1}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet fun a ha =>
      finiteSupport L K X a fun h0 => h_loc_18017 (h0 ▸ ha)) ?_
    rintro O ⟨hO, a, ha, wed_100⟩
    exact Set.mem_biUnion (x := a) ha ⟨hO, wed_100⟩
  let valuation_subring_coordinate_criterion : ValuationSubring K → Fin (p - 1) → E := fun O =>
    if h : IsDivisorial_1 L p (O.comap (algebraMap E K)) then Classical.choose h.2.2 else 0
  have hzf : ∀ O, IsDivisorial_1 L p (O.comap (algebraMap E K)) →
      SeparatedBasisData L (O.comap (algebraMap E K)) (valuation_subring_coordinate_criterion O) := by
    intro O h
    have hs := (Classical.choose_spec h.2.2).2
    have he : valuation_subring_coordinate_criterion O = Classical.choose h.2.2 := by simp only [valuation_subring_coordinate_criterion, h, dite_true]
    rw [he]
    exact hs
  let coordinate_transform_condition : Finset E := hS.toFinset.biUnion fun O => Finset.univ.image (valuation_subring_coordinate_criterion O)
  obtain ⟨Y₁, h_arg_9026, h_loc_480⟩ := refine L E Y₀ coordinate_transform_condition
  obtain ⟨Y, hY, h_arg_13244⟩ := extension_algebra_condition L E Y₁
  refine ⟨Y, hY, fun O hO => ?_⟩
  by_cases htop : O.comap (algebraMap E K) = ⊤
  · exact Or.inl htop
  right
  have height_ratio_le := integral_submodule_inequalities L K X n O hn hX hO
  have hL : ∀ a : L, algebraMap L E a ∈ O.comap (algebraMap E K) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact height_ratio_le.1 a
  obtain ⟨b, q, -, hq⟩ := centre L E Y (O.comap (algebraMap E K)) hL
  have h_loc_84 : ∀ a ∈ Y.exists_chart_for_parameter_fiber b, a ∈ O.comap (algebraMap E K) := fun a ha =>
    hq (mem_local_ring_of_mem_ring q ha)
  obtain ⟨b₁, hb₁⟩ := h_arg_13244 b
  by_cases hgen : ∀ a ∈ T, O.valuation a = 1
  ·
    obtain ⟨hx, σ, hme_109⟩ := hT O hO hgen
    obtain ⟨b₀, hb₀⟩ := h_arg_9026 b₁
    have hunit : ∀ i, (O.comap (algebraMap E K)).valuation (Y₀.x i) = 1 := fun i =>
      (subfield_property_of_polynomial_valuation.comap_valuation_eq_one_iff_1 (algebraMap E K) O (Y₀.x i)).2 (hx i)
    refine base_condition_10 L E Y p b _ (fun i => Y₀.x (σ i)) hp hY htop h_loc_84 ?_ ?_
    · intro P hP
      rw [subfield_property_of_polynomial_valuation.comap_valuation_eq_one_iff_1, ← MvPolynomial.aeval_algebraMap_apply]
      exact hme_109 P hP
    · intro i
      refine ⟨Y₀.x (σ i) / Y₀.x b₀, hb₁ (hb₀ (coordinate_ratio_mem_field Y₀ b₀ _)), Y₀.x 0 / Y₀.x b₀,
        hb₁ (hb₀ (coordinate_ratio_mem_field Y₀ b₀ _)), ?_, ?_⟩
      · rw [map_div₀, hunit 0, hunit b₀, div_one]
      · have := Y₀.x_ne b₀
        rw [Y₀.x_zero]
        field_simp
  ·
    simp only [not_forall] at hgen
    obtain ⟨a, ha, hva⟩ := hgen
    have h_loc_13705 : O ∈ {O : ValuationSubring K | projective_image_valuation_subring_condition X O ∧ ∃ a ∈ T, O.valuation a ≠ 1} :=
      ⟨hO, a, ha, hva⟩
    have hme_109 := hzf O (restriction L K E n p O hn hp height_ratio_le htop)
    refine base_condition_10 L E Y p b _ (valuation_subring_coordinate_criterion O) hp hY htop h_loc_84 hme_109 fun i => ?_
    have hmem : valuation_subring_coordinate_criterion O i ∈ coordinate_transform_condition := Finset.mem_biUnion.2
      ⟨O, hS.mem_toFinset.2 h_loc_13705, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hunit : (O.comap (algebraMap E K)).valuation (valuation_subring_coordinate_criterion O i) = 1 := by
      have := hme_109 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      rwa [MvPolynomial.aeval_X] at this
    rcases h_loc_480 b₁ _ hmem with h | h
    · exact ⟨valuation_subring_coordinate_criterion O i, hb₁ h, 1, one_mem _, map_one _, (div_one _).symm⟩
    · refine ⟨1, one_mem _, (valuation_subring_coordinate_criterion O i)⁻¹, hb₁ h, ?_, ?_⟩
      · rw [map_inv₀, hunit, inv_one]
      · rw [one_div, inv_inv]

end w_arith.ValuedFieldExtensions_1

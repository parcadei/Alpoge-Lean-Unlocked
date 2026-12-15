module
public import P.NumberFieldValuationHypothesis_M82260
public import P.ExistsGenericEvaluation_M78470
public import P.ExistsAuxiliaryOfOrbitApproximation_M04533

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial HomogeneousCoefficientSystem

theorem number_field_valuation_condition_2 : number_field_valuation_hypothesis_2 := by
  intro S H hH
  classical
  obtain ⟨d, L, _, _, _, _, W, b, y, hb, hy, hW, h_loc_4118, hd⟩ :=
    number_field_valuation_hypothesis_2.exists_point_extension_data S (H : Set (S.G.FieldValuedPoint S.E)) H.zero_mem
  have eva_108 : (S.binary_witt_polynomials W).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h1 : S.point_specialization_condition (S.binary_witt_polynomials W) W := (SmoothHomogeneousPresentation.IntermediateNumberFields.point_condition_iff_specialises S W W).2 fun _ _ _ h => h
    rw [hem] at h1
    have h2 := h1 (X b) 1 (isHomogeneous_X S.E b) (by simp)
    obtain ⟨u, hu, hrep⟩ := hy.exists_nonzero_smul_of_common_image (FieldValuedPoint.base_change_compatible_rep W)
    rw [hrep] at h2
    simp [hb.2.1, hu] at h2
  obtain ⟨p₀, hp₀⟩ := eva_108
  have h_mem_1655 : p₀ ∈ H := number_field_valuation_hypothesis_2.specialization_of_point_condition S hH hW hp₀
  set Z := W + S.const L (-p₀) with h_arg_7554
  have int_109 : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) Z := number_field_valuation_hypothesis_2.point_specialization_translate_1 S H hW (H.neg_mem h_mem_1655)
  have h0 : (0 : S.G.FieldValuedPoint S.E) ∈ S.binary_witt_polynomials Z := by
    have h := SmoothHomogeneousPresentation.IntermediateNumberFields.specialises_add_const S hp₀ (-p₀)
    rwa [show S.const S.E (-p₀) = -p₀ from S.G.map_point_self S.homogeneous (-p₀), add_neg_cancel] at h
  obtain ⟨b', y', hb', hy'⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous Z
  have h_loc_13288 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y')) := by
    obtain ⟨b'', v, h_loc_13971, wed_100⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous (-W)
    have e1 := local_valuation_condition_6.base_change_of_field_point (E := S.E) S.G S.homogeneous wed_100 0
      (by rw [map_zero, zero_sub, neg_neg]; exact hy) hb.2.1
    have hv' : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z).BaseChangeCompatibility v := by
      have : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z = -W := by
        rw [h_arg_7554]
        show S.const L (-p₀) - (W + S.const L (-p₀)) = -W
        abel
      rw [this]
      exact wed_100
    exact h_loc_4118.trans (e1.trans (local_valuation_condition_6.base_change_of_field_point (E := S.E) S.G S.homogeneous hy' (-p₀) hv' h_loc_13971.2.1))
  have hsub : ∀ z ∈ S.binary_witt_polynomials Z, ∀ w ∈ S.binary_witt_polynomials Z, ∀ c ∈ S.binary_witt_polynomials Z, z + w - c ∈ S.binary_witt_polynomials Z := fun z hz w hw c hc =>
    number_field_valuation_hypothesis_2.subgroup_specialization_base_change S H hH hd int_109 hy' hb' h_loc_13288 int_109 hz hw hc
  let H₀ : AddSubgroup (S.G.FieldValuedPoint S.E) :=
    { carrier := S.binary_witt_polynomials Z
      zero_mem' := h0
      add_mem' := fun {a c} ha hc => by simpa using hsub a ha c hc 0 h0
      neg_mem' := fun {a} ha => by simpa using hsub 0 h0 0 h0 a ha }
  have h_loc_107 : S.binary_witt_polynomials Z = H₀ := rfl
  obtain ⟨K₀, P₀, hgen, is_unit_of_matrix_base_change⟩ := SmoothHomogeneousPresentation.IntermediateNumberFields.exists_field_of_definition S Z
  refine ⟨H₀, fun p hp => number_field_valuation_hypothesis_2.specialization_of_point_condition S hH int_109 hp, ?_,
    number_field_valuation_hypothesis_2.projective_degree_base_change S H hH hd int_109 hy' hb' h_loc_13288 H₀ h_loc_107, K₀, inferInstance, inferInstance,
    inferInstance, inferInstance, P₀, hgen, ?_⟩
  · obtain ⟨n, C, hcov, hC⟩ := number_field_valuation_hypothesis_2.uniform_bound_on_compact_flats S (H : Set (S.G.FieldValuedPoint S.E))
    have h_loc_15655 : ∀ j, ∀ c ∈ C j, c ∈ H := fun j c hc => by
      obtain ⟨K, _, _, _, _, η, hη, h_arg_10696⟩ := hC j
      exact number_field_valuation_hypothesis_2.specialization_of_point_condition S hH hη (h_arg_10696 ▸ hc)
    have h_loc_21661 : ∀ j, ∀ w ∈ C j, ∀ c ∈ C j, w - c ∈ H₀ := fun j w hw c hc => by
      obtain ⟨K, _, _, _, _, η, hη, h_arg_10696⟩ := hC j
      rw [h_arg_10696] at hw hc
      have := number_field_valuation_hypothesis_2.subgroup_specialization_base_change S H hH hd int_109 hy' hb' h_loc_13288 hη h0 hw hc
      rwa [zero_add] at this
    let f : Fin n → ↥H ⧸ H₀.addSubgroupOf H := fun j =>
      if h : (C j).Nonempty then QuotientAddGroup.mk ⟨h.some, h_loc_15655 j _ h.some_mem⟩ else 0
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨j, hj⟩ := hcov p p.2
      have eva_108 : (C j).Nonempty := ⟨p, hj⟩
      refine ⟨j, ?_⟩
      simp only [f, dif_pos eva_108]
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have := h_loc_21661 j p hj eva_108.some eva_108.some_mem
      simpa [neg_add_eq_sub] using this
    haveI : Finite (↥H ⧸ H₀.addSubgroupOf H) := Finite.of_surjective f hf
    exact AddSubgroup.finiteIndex_of_finite_quotient
  · rw [← SmoothHomogeneousPresentation.IntermediateNumberFields.witt_polynomials_map_invariant S K₀.val P₀, is_unit_of_matrix_base_change]; exact h_loc_107

end Corollaries_1.LogCotangent_1

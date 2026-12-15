module
public import P.MonicRelationFromPointwiseBounds_M49545
public import P.MonicRelationFromPointwiseBounds_M06574

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {R S : Type} [CommRing R] [CommRing S] {ψ φ : Type}

namespace WeightedBranchData

variable (t : WeightedBranchData s ψ φ R) (c : PivotPairData s ψ φ)

theorem map_points_comp {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.map_abelian_variety_points f).map_abelian_variety_points g = t.map_abelian_variety_points (g.comp f) := by
  simp only [map_abelian_variety_points, BranchCoordinateData.map_points_comp, WeightedCoefficientTable.map_points_comp, PrimitiveElementDerivationData.map_points_comp,
    RingHom.comp_apply]

theorem map_small (f : R →+* S) (i : φ) : (t.map_abelian_variety_points f).small c i = f (t.small c i) := by
  unfold small
  split_ifs <;> rfl

theorem point_polynomial_map (f : R →+* S) (i : φ) : (t.map_abelian_variety_points f).polynomial_component c i = f (t.polynomial_component c i) := by
  unfold polynomial_component
  split_ifs <;> rfl

theorem finite_place_relation_bound (i : ψ ⊕ φ) : (t.relation_generator_set c i).Finite := by
  rcases i with i | i
  · exact PrimitiveElementDerivationData.finite_place_relation_bound _ _ _ _
  · exact ((((t.classes.finite_place_relation_bound _ _ i).union ((Set.toFinite _).image _)).union (Set.finite_range _)).union
      (Set.finite_range _)).insert _

theorem map_relation_generator_set (f : R →+* S) (i : ψ ⊕ φ) : (t.map_abelian_variety_points f).relation_generator_set c i = f '' t.relation_generator_set c i := by
  rcases i with i | i
  · exact PrimitiveElementDerivationData.map_relation_generator_set _ _ _ _ f
  · simp only [relation_generator_set, Set.image_insert_eq, Set.image_union, map_small]
    rw [← WeightedCoefficientTable.map_relation_generator_set, ← Set.range_comp, ← Set.range_comp, Set.image_image]
    simp only [Function.comp_def, ← BranchCoordinateData.tangent_minor_map]
    rfl

theorem map_point_coordinate (f : R →+* S) (i : ψ ⊕ φ) : (t.map_abelian_variety_points f).encard_ge_of_short_vector c i = f (t.encard_ge_of_short_vector c i) := by
  rcases i with i | i
  · rfl
  · simp only [encard_ge_of_short_vector, point_polynomial_map, map_mul, map_pow]
    rfl

theorem exists_finite_descent_data [Finite ψ] [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : WeightedBranchData s ψ φ A, t'.map_abelian_variety_points A.subtype = t := by
  rcases t with ⟨b, k, P, u, v⟩
  obtain ⟨AnalyticActionHypotheses, h_le_452, hb⟩ := b.exists_finite_descent_data
  obtain ⟨h_loc_12492, h_lt_1098, hk⟩ := k.exists_finite_descent_data
  choose SmallParameterValuation h_loc_8148 hP using fun i => (P i).exists_finite_descent_data
  refine ⟨AnalyticActionHypotheses ∪ h_loc_12492 ∪ (⋃ i, SmallParameterValuation i) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => u x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => v x.1 x.2.1 x.2.2),
    (((h_le_452.union h_lt_1098).union (Set.finite_iUnion h_loc_8148)).union (Set.finite_range _)).union (Set.finite_range _),
    fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (by simp [hx])
  obtain ⟨k', hk'⟩ := hk A fun x hx => hA (by simp [hx])
  choose P' hP' using fun i => hP i A fun x hx => hA (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hx⟩))))
  refine ⟨⟨b', k', P', fun x i j => ⟨u x i j, hA (Or.inl (Or.inr ⟨(x, i, j), rfl⟩))⟩,
    fun x i j => ⟨v x i j, hA (Or.inr ⟨(x, i, j), rfl⟩)⟩⟩, ?_⟩
  simp only [map_abelian_variety_points, hb', hk', hP']
  rfl

variable {t c}

theorem IsNormalizedClassScaling.small_mul_scale_eq_one (h : t.IsNormalizedClassScaling c) (i : φ) : t.small c i * t.polynomial_component c i = 1 := by
  unfold small polynomial_component
  split_ifs
  · exact h.base.mul_inverse_eq_one
  · rw [mul_comm]; exact h.base.mul_inverse_eq_one

theorem IsNormalizedClassScaling.is_unit_normalized_scaling (h : t.IsNormalizedClassScaling c) (i : ψ ⊕ φ) : IsUnit (t.encard_ge_of_short_vector c i) := by
  rcases i with i | i
  · exact IsUnit.of_mul_eq_one t.base.U (by rw [mul_comm]; exact h.base.mul_inverse_eq_one)
  · exact (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.small_mul_scale_eq_one i)).mul
      ((IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.base.mul_inverse)).pow _)

theorem IsNormalizedClassScaling.map (h : t.IsNormalizedClassScaling c) (f : R →+* S) : (t.map_abelian_variety_points f).IsNormalizedClassScaling c where
  base := h.base.map f
  classes := h.classes.map h.base f
  pair i := (h.pair i).map f
  matrix_induction_step i := by
    change f _ = f _ ^ _
    rw [h.matrix_induction_step, map_pow]
  middle_index_condition i k hk := by
    change f _ = f _ ^ _
    rw [h.middle_index_condition i k hk, map_pow]
  part i j k hjk := by
    rw [map_small, show (t.map_abelian_variety_points f).base = t.base.map_abelian_variety_points f from rfl, BranchCoordinateData.map_point_value,
      BranchCoordinateData.map_point_value]
    change (f _ - f _) * _ = _ * f _
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h.part i j k hjk]
  size_le_3 i j k hjk := by
    rw [map_small]
    change f _ * f _ = _
    rw [← map_mul, h.size_le_3 i j k hjk]

theorem IsNormalizedClassScaling.monic_relation_from_pointwise_bounds {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : ring_hom_family_condition f) (h : ∀ o, (t.map_abelian_variety_points (f o)).IsNormalizedClassScaling c) : t.IsNormalizedClassScaling c := by
  have hb : t.base.IsNormalizedClassScaling := BranchCoordinateData.IsNormalizedClassScaling.monic_relation_from_pointwise_bounds hf fun o => (h o).base
  refine ⟨hb, WeightedCoefficientTable.IsNormalizedClassScaling.monic_relation_from_pointwise_bounds hf hb fun o => (h o).classes,
    fun i => PrimitiveElementDerivationData.IsNormalizedClassScaling.monic_relation_from_pointwise_bounds hf fun o => (h o).pair i, fun i => hf.eq fun o => ?_,
    fun i k hk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_⟩
  · have := (h o).matrix_induction_step i
    rw [map_pow]
    exact this
  · have := (h o).middle_index_condition i k hk
    rw [map_pow]
    exact this
  · have := (h o).part i j k hjk
    rw [map_small, show (t.map_abelian_variety_points (f o)).base = t.base.map_abelian_variety_points (f o) from rfl, BranchCoordinateData.map_point_value,
      BranchCoordinateData.map_point_value] at this
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    exact this
  · have := (h o).size_le_3 i j k hjk
    rw [map_small] at this
    rw [map_mul]
    exact this

end WeightedBranchData

end w_arith.scalar_extension_condition_1

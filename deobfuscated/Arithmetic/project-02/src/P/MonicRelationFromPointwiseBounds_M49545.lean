module
public import P.MonicRelationFromPointwiseBounds_M28838
public import P.EncardGeOfShortVector_M56525

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {R S : Type} [CommRing R] [CommRing S] {φ : Type}

namespace WeightedCoefficientTable

variable (t : WeightedCoefficientTable s φ R) (c : WeightedLineSystem s φ) (b : BranchCoordinateData s R)

theorem map_points_comp {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.map_abelian_variety_points f).map_abelian_variety_points g = t.map_abelian_variety_points (g.comp f) := by
  cases t
  simp only [map_abelian_variety_points, AdjoinedPolynomialFamily.ring_map_comp_compatible, RingHom.comp_apply]

theorem finite_place_relation_bound (i : φ) : (t.relation_generator_set c b i).Finite := by
  exact (Set.Finite.biUnion (Set.toFinite _) fun η _ => (t.table i η).finite_adjoined_polynomial_family).insert _

theorem map_relation_generator_set (f : R →+* S) (i : φ) : (t.map_abelian_variety_points f).relation_generator_set c (b.map_abelian_variety_points f) i = f '' t.relation_generator_set c b i := by
  simp only [relation_generator_set, map_abelian_variety_points, BranchCoordinateData.map_abelian_variety_points, AdjoinedPolynomialFamily.generators_map_eq_image, Set.image_insert_eq, Set.image_iUnion₂,
    map_pow]

theorem exists_finite_descent_data [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : WeightedCoefficientTable s φ A, t'.map_abelian_variety_points A.subtype = t := by
  refine ⟨(⋃ i, ⋃ η, (t.table i η).exists_sum_mul_of_mem_gen) ∪ ⋃ i, Set.range (t.scale i),
    (Set.finite_iUnion fun i => Set.finite_iUnion fun η => (t.table i η).finite_adjoined_polynomial_family).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  choose table' h_arg_1397 using fun i η => AdjoinedPolynomialFamily.exists_polynomial_over_subfield_1 (A := A) (t := t.table i η)
    fun x hx => hA (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
  refine ⟨⟨fun i j => ⟨t.scale i j, hA (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩, table'⟩, ?_⟩
  cases t
  simp only [map_abelian_variety_points, h_arg_1397, Subring.coe_subtype]

variable {t c b}

theorem IsNormalizedClassScaling.map (hb : b.IsNormalizedClassScaling) (h : t.IsNormalizedClassScaling c b) (f : R →+* S) :
    (t.map_abelian_variety_points f).IsNormalizedClassScaling c (b.map_abelian_variety_points f) := by
  intro i η hη
  have := (h i η hη).map (s.polynomial_index_degree_pos η) (BranchCoordinateData.polynomial_index_degree_conditions hb.branch _ η) f
  rw [← BranchCoordinateData.map_linear_forms_comparison] at this
  exact this

theorem IsNormalizedClassScaling.monic_relation_from_pointwise_bounds {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : ring_hom_family_condition f) (hb : b.IsNormalizedClassScaling)
    (h : ∀ o, (t.map_abelian_variety_points (f o)).IsNormalizedClassScaling c (b.map_abelian_variety_points (f o))) : t.IsNormalizedClassScaling c b := by
  intro i η hη
  refine AdjoinedPolynomialFamily.MonicRelationCertificate.monic_relation_from_pointwise_bounds hf (s.polynomial_index_degree_pos η) (BranchCoordinateData.polynomial_index_degree_conditions hb.branch _ η) fun o => ?_
  rw [← BranchCoordinateData.map_linear_forms_comparison]
  exact h o i η hη

end WeightedCoefficientTable

namespace WeightedThetaTable

variable (t : WeightedThetaTable s φ R) (c : PivotLineSystem s φ)

theorem map_points_comp {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.map_abelian_variety_points f).map_abelian_variety_points g = t.map_abelian_variety_points (g.comp f) := by
  cases t
  simp only [map_abelian_variety_points, BranchCoordinateData.map_points_comp, WeightedCoefficientTable.map_points_comp, RingHom.comp_apply]

theorem finite_place_relation_bound (i : φ) : (t.relation_generator_set c i).Finite := by
  exact ((t.classes.finite_place_relation_bound c.toWeightedLineSystem t.base i).union (Set.finite_range _)).union (Set.finite_range _)

theorem map_relation_generator_set (f : R →+* S) (i : φ) : (t.map_abelian_variety_points f).relation_generator_set c i = f '' t.relation_generator_set c i := by
  simp only [relation_generator_set, Set.image_union, ← Set.range_comp]
  rw [show (t.map_abelian_variety_points f).classes = t.classes.map_abelian_variety_points f from rfl, show (t.map_abelian_variety_points f).base = t.base.map_abelian_variety_points f from rfl,
    WeightedCoefficientTable.map_relation_generator_set]
  rfl

theorem map_point_coordinate (f : R →+* S) (i : φ) : (t.map_abelian_variety_points f).encard_ge_of_short_vector c i = f (t.encard_ge_of_short_vector c i) := by
  simp only [encard_ge_of_short_vector, map_abelian_variety_points, BranchCoordinateData.map_abelian_variety_points, map_mul, map_pow]

theorem exists_finite_descent_data [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : WeightedThetaTable s φ A, t'.map_abelian_variety_points A.subtype = t := by
  obtain ⟨AnalyticActionHypotheses, h_le_452, hb⟩ := t.base.exists_finite_descent_data
  obtain ⟨hypersurface_coefficient_family, hZc, hc⟩ := t.classes.exists_finite_descent_data
  refine ⟨AnalyticActionHypotheses ∪ hypersurface_coefficient_family ∪ (⋃ i, Set.range (t.θ i)) ∪ ⋃ i, Set.range (t.M i),
    ((h_le_452.union hZc).union (Set.finite_iUnion fun i => Set.finite_range _)).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (Or.inl (Or.inl (Or.inl hx)))
  obtain ⟨c', hc'⟩ := hc A fun x hx => hA (Or.inl (Or.inl (Or.inr hx)))
  refine ⟨⟨b', c', fun i j => ⟨t.θ i j, hA (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩)))⟩,
    fun i j => ⟨t.M i j, hA (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩⟩, ?_⟩
  cases t
  simp only [map_abelian_variety_points, hb', hc', Subring.coe_subtype]

variable {t c}

theorem IsNormalizedClassScaling.is_unit_normalized_scaling (h : t.IsNormalizedClassScaling c) (i : φ) : IsUnit (t.encard_ge_of_short_vector c i) := by
  exact (IsUnit.of_mul_eq_one_right _ h.base.mul_inverse_eq_one).mul ((IsUnit.of_mul_eq_one_right _ h.base.mul_inverse).pow _)

theorem IsNormalizedClassScaling.map (h : t.IsNormalizedClassScaling c) (f : R →+* S) : (t.map_abelian_variety_points f).IsNormalizedClassScaling c := by
  refine ⟨h.base.map f, h.classes.map h.base f, fun i => ?_, fun i a => ?_, fun i j hj hj' => ?_, fun i a => ?_⟩
  · simp only [map_abelian_variety_points, WeightedCoefficientTable.map_abelian_variety_points, h.scale_inr_true, map_one]
  · simp only [map_abelian_variety_points, WeightedCoefficientTable.map_abelian_variety_points, BranchCoordinateData.map_abelian_variety_points, ← map_mul, ← map_pow, h.theta_mul_scale]
  · simp only [map_abelian_variety_points, WeightedCoefficientTable.map_abelian_variety_points, BranchCoordinateData.map_abelian_variety_points, ← map_pow, h.middle_index_condition i j hj hj']
  · have := congrArg f (h.dual i a)
    simp only [map_sum, map_mul, map_pow, apply_ite f, map_zero] at this
    simpa only [map_abelian_variety_points, WeightedCoefficientTable.map_abelian_variety_points, BranchCoordinateData.map_abelian_variety_points, AdjoinedPolynomialFamily.map_abelian_variety_points, coeff_map] using this

theorem IsNormalizedClassScaling.monic_relation_from_pointwise_bounds {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : ring_hom_family_condition f) (h : ∀ o, (t.map_abelian_variety_points (f o)).IsNormalizedClassScaling c) : t.IsNormalizedClassScaling c := by
  have hb : t.base.IsNormalizedClassScaling := BranchCoordinateData.IsNormalizedClassScaling.monic_relation_from_pointwise_bounds hf fun o => (h o).base
  refine ⟨hb, WeightedCoefficientTable.IsNormalizedClassScaling.monic_relation_from_pointwise_bounds hf hb fun o => (h o).classes, fun i => hf.eq fun o => ?_,
    fun i a => hf.eq fun o => ?_, fun i j hj hj' => hf.eq fun o => ?_, fun i a => hf.eq fun o => ?_⟩
  · have := (h o).scale_inr_true i
    simp only [map_abelian_variety_points, WeightedCoefficientTable.map_abelian_variety_points] at this
    rw [this, map_one]
  · have := (h o).theta_mul_scale i a
    simp only [map_abelian_variety_points, WeightedCoefficientTable.map_abelian_variety_points, BranchCoordinateData.map_abelian_variety_points, ← map_mul, ← map_pow] at this
    exact this
  · have := (h o).middle_index_condition i j hj hj'
    simp only [map_abelian_variety_points, WeightedCoefficientTable.map_abelian_variety_points, BranchCoordinateData.map_abelian_variety_points, ← map_pow] at this
    exact this
  · have := (h o).dual i a
    simp only [map_abelian_variety_points, WeightedCoefficientTable.map_abelian_variety_points, BranchCoordinateData.map_abelian_variety_points, AdjoinedPolynomialFamily.map_abelian_variety_points, coeff_map] at this
    simp only [map_sum, map_mul, map_pow, apply_ite (f o), map_zero]
    exact this

end WeightedThetaTable

end w_arith.scalar_extension_condition_1

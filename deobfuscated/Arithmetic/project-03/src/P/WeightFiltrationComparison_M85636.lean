module
public import P.FinitePlaceLeOneOfMem_M72150
public import P.ExistsCommonNumberField_M37099
public import P.Value_M01369
public import P.LocalPolynomialReduction_M93453
public import P.CoordinateDataOfFieldCondition_M12445
public import P.WeightedPhaseMem_M37002

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω : Type}

theorem LocalHeightFamily.weight_filtration_comparison (V : LocalHeightFamily hT s d Ω) {b : BranchCoordinateData s V.dedekind_fiber}
    (hb : ∀ o, (V.C o).GaloisRestrictionWitness (V.f o) (b.map_abelian_variety_points (V.value_1 o))) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : PrimitiveElementDerivationData V.dedekind_fiber, ∀ o, (P.map_abelian_variety_points (V.value_1 o)).IsNormalizedClassScaling (b.map_abelian_variety_points (V.value_1 o)) A B s.weighted_basis_size ∧
      ∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.value_1 o b.U) ≤ 1 →
        ∀ z ∈ (P.map_abelian_variety_points (V.value_1 o)).relation_generator_set (b.map_abelian_variety_points (V.value_1 o)) A s.weighted_basis_size, FinitePlace.mk l z ≤ 1 := by
  have key : ∀ o, coeff_eq_one_and_nat_degree_le (s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one) ((V.C o).frame_polynomial A B) ∧
      IsCoprime ((V.C o).frame_polynomial A B) ((V.C o).scaled_ball_mean_le_integral A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).coprime_reduction_pair (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.exists_primitive_fraction_bounds A B (fun o => (key o).1) (fun o => (key o).2)
  refine ⟨P, fun o => ⟨LocalPolynomialData.PrimitiveFractionBounds.polynomial_condition_of_genus_bound (hP o) (hb o) (key o).1, fun l hl hp hU z hz => ?_⟩⟩
  have hf : ∀ i, V.f o i ∈ (V.X o).dis_101 l hl i.1.1 := fun i => by
    rw [← (V.C o).scaled_chart_eq_coordinate (V.admissible o) hl hT]
    exact LocalFrameFamily.discrete_iff_forall_chart.1 ((V.reduced o i.1).mem i.2) l
  have hcan : (V.C o).PrimitiveFractionBounds ((V.C o).pair l).1 ((V.C o).pair l).2 (P.map_abelian_variety_points (V.value_1 o)) := by
    rw [hp]
    exact hP o
  have hle := LocalPolynomialData.PrimitiveFractionBounds.finite_place_le_one_of_mem (V.admissible o) hl hcan (hb o) hf hU
  rw [hp] at hle
  exact hle z hz

end w_arith.scalar_extension_condition_1

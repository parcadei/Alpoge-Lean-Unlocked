import P.OrthogonalTripotentDecomposition_M32657
import P.ExistsFiniteTranscendenceBasis_M54753

set_option autoImplicit false
namespace UniformBounds_1.IntermediateFieldBases_1
open IntermediateField ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

theorem fg_adjoin_and_is_transcendence_basis (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (s0 : UniformBounds_1.intermediate_field_continuity_condition_4) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) : UniformBounds_1.parabolic_automorphism_condition := by
  classical
  intro k F L _ _ _ _ _ _ _ _ K _ _ j hG fg halg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨complex_function_space, n, z, D, m, g, tb, du, m0, symmetric_shear_conjugation, tendsto_inv_pow_at_top_zero, r1⟩ := hG
  have hz : OrthogonalTripotentDecomposition z D := ⟨complex_function_space, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have al := algebraic_adjoin_embedding_bound j z tb.isAlgebraic_field halg
  obtain ⟨τ, _, y, hy⟩ := exists_finite_transcendence_basis _ al
  obtain ⟨D', hD, -⟩ := (exists_homogeneous_of_bounded_polynomial F L fg τ y hy).1
  obtain ⟨φ, base_change_morphism, hφ⟩ := s0 k F L K j (Fin n) τ z D y D' hz hD halg
  refine (exi_138 F L fg τ y D' hD (Fin n) (j ∘ z)).2 al m m0 (φ ^ m * j g)
    (mul_ne_zero (pow_ne_zero _ base_change_morphism) ((map_ne_zero j).2 symmetric_shear_conjugation)) fun O hO => ?_
  have key : ∀ g', GT.Regular_1 D m g' → ∃ v : τ → L, (∀ i, v i ∈ O) ∧
      O.valuation (φ ^ m * j g') ≤ O.valuation (eval_complexity_bound D' v) ^ m := by
    intro g' r
    have ex : ∃ (a : K) (u : Fin n → K), j a ∈ O ∧ (∀ i, j (u i) ∈ O) ∧ g' = a * eval_complexity_bound D u ^ m := by
      rcases comap_dvr_or_range_integral O hO.1 (j : K →+* L) with h | h
      · refine ⟨g', z, h _, fun i => h _, ?_⟩
        unfold eval_complexity_bound
        rw [du, Matrix.det_one, one_pow, mul_one]
      · obtain ⟨a, u, e⟩ := r _ h fun c => by
          show j (algebraMap k K c) ∈ O
          rw [j.commutes, IsScalarTower.algebraMap_apply k F L]
          exact hO.2 _
        exact ⟨a, fun i => u i, a.2, fun i => (u i).2, e⟩
    obtain ⟨a, u, ha, hu, rfl⟩ := ex
    obtain ⟨v, wed_100, h⟩ := hφ O hO u hu
    rw [one_mul, pow_one] at h
    refine ⟨v, wed_100, ?_⟩
    rw [map_mul j, map_pow j, mul_left_comm, ← mul_pow, map_mul, map_pow]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (pow_le_pow_left' h m)
  show EtaleSolution D' O m _ (max 1 (ValuedFieldExtensions_6.sup_coordinate_valuation O (j ∘ z)))⁻¹
  rcases le_or_gt (ValuedFieldExtensions_6.sup_coordinate_valuation O (j ∘ z)) 1 with c | c
  · obtain ⟨v, wed_100, h⟩ := key g tendsto_inv_pow_at_top_zero
    exact ⟨v, wed_100, by rwa [max_eq_left c, inv_one, one_mul]⟩
  · obtain ⟨i₀, -, -⟩ := Finset.lt_sup_iff.1 c
    obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ fun i => O.valuation ((j ∘ z) i)
    have e' : ValuedFieldExtensions_6.sup_coordinate_valuation O (j ∘ z) = O.valuation (j (z i)) := e
    obtain ⟨v, wed_100, h⟩ := key _ (r1 i)
    refine ⟨v, wed_100, ?_⟩
    rw [max_eq_right c.le, le_inv_mul_iff₀ (one_pos.trans c), e', mul_comm, ← map_mul, mul_assoc, ← map_mul]
    exact h

end UniformBounds_1.IntermediateFieldBases_1

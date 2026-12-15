import P.Bounded_M94421
import P.TendstoOfFlatValuationTransfer_M27544

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

namespace IntermediateFieldGeometry
open GeometricExtension

theorem valuation_comparison_of_linear_forms {Φ : MarkedFamilyRationalFunctions} {y : Φ.X} (h : Φ.admissible_place y) (h' : y ∉ Set.range Φ.z) : ∃ u f g : Φ.K,
    D (Base Φ.π) Φ.K f = g • Φ.θ ∧ f ∈ localRing_1 y ∧ IntegralDifferentialBasis y Φ.s u ∧ IntegralDifferentialBasis y Φ.r (u * g ^ Φ.k) := by
  obtain ⟨f, m, e, s, valuation_eq_of_uniformization⟩ := h
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, j, triple_sub_one_mul_eq_zero⟩ := Φ.presentation y
  have valuation_ideal_data_of_condition := ((scheme_theoretic_result bound_index Φ.toEtaleMarkedSchemeFamily).2.2 _).2.2 h'
  have un := valuation_eq_one_of_mul_eq_one valuation_eq_of_uniformization valuation_ideal_data_of_condition
  have up : is_unit_at y ((e * Φ.f y) ^ Φ.k) :=
    ⟨pow_ne_zero _ un.1, pow_mem un.2.1 _, inv_pow (e * Φ.f y) Φ.k ▸ pow_mem un.2.2 _⟩
  have eq : ∀ j, u * (e * Φ.c y) ^ Φ.k * Φ.r j = (e * Φ.f y) ^ Φ.k * (u * Φ.log_abs_eq_neg_weight_mul_ord y ^ Φ.k * Φ.r j) := fun j => by
    have := valuation_ideal_data_of_condition.1
    simp only [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord, mul_pow, div_pow]
    field_simp
  exact ⟨u, f, _, s, m, u1, fun j => eq j ▸ mul_mem up.2.1 (mem_subfield_of_algebraic_sequence j), j, eq j ▸ valuation_eq_one_of_mul_eq_one up triple_sub_one_mul_eq_zero⟩

end IntermediateFieldGeometry

open GeometricExtension in
theorem polynomial_relation_of_finite_intermediate_fields (_ : FiniteIntermediateFieldHypotheses) : polynomial_relation_condition_1 := by
  intro K Ω _ _ _ _ Φ δ S L d μ wed_100 hd
  obtain ⟨f670928, fa⟩ := scheme_submodule_tests bound_index L Ω (algebraMap L Ω)
  obtain ⟨q, hq⟩ := fa _ S.q fun w v => ⟨⟨w, wed_100 v⟩, rfl⟩
  obtain ⟨un, eigenvalue_valuation_eq_of_integral_left_mul⟩ := (bound_index.dedekind_integrality _ _ q).2.2 Ω (algebraMap L Ω)
  rw [hq] at un eigenvalue_valuation_eq_of_integral_left_mul
  have up : ∀ {f z}, has_rational_function_value q f z → has_rational_function_value S.q f z := fun v => (eigenvalue_valuation_eq_of_integral_left_mul _ _).2 ⟨_, v, rfl⟩
  obtain ⟨u, f, g, s, m, ⟨a1, i, a2⟩, evr_100, j, blm_100⟩ := IntermediateFieldGeometry.valuation_comparison_of_linear_forms (un ▸ S.smooth) (un ▸ S.off)
  choose a ha using fun i => ex (a1 i)
  choose b hb using fun i => ex (evr_100 i)
  obtain ⟨x, hx⟩ := ex m
  have a0 : (a i : Ω) ≠ 0 := by simpa using (lattice_condition_mul_vec_iff (ha i)).2 a2
  have exi_122 : (b j : Ω) ≠ 0 := by simpa using (lattice_condition_mul_vec_iff (hb j)).2 blm_100
  have cr := fun i j => S.cross u f g _ _ _ i j s (up hx) (up (ha i)) (up (hb j))
  have eA : ∀ i, S.A i = μ ^ Φ.k * (S.B j / b j) * ((d x ^ Φ.k * a i : L) : Ω) := fun i => by
    have := cr i j
    rw [hd, mul_pow] at this
    push_cast
    field_simp
    linear_combination this
  obtain ⟨i', hi⟩ := Function.ne_iff.1 S.a_ne_zero_1
  rw [eA] at hi
  obtain ⟨⟨m0, n0⟩, x0⟩ := (mul_ne_zero_iff.1 hi).imp_left mul_ne_zero_iff.1
  have eB : ∀ j', S.B j' = S.B j / b j * b j' := fun j' => by
    have := cr i j'
    rw [eA, hd, mul_pow] at this
    push_cast at this x0
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero m0 (left_ne_zero_of_mul x0)) a0) ?_
    linear_combination -this
  refine ⟨⟨q, S.p, fun i => d x ^ Φ.k * a i, b, (cancel_epi (spec (algebraMap L Ω))).1 ?_, un ▸ S.smooth, un ▸ S.off,
    fun z => x0 (congrArg Subtype.val (congrFun z i')), fun z => exi_122 (congrArg Subtype.val (congrFun z j)), ?_⟩, _, n0,
    eA, eB⟩
  · rw [← Category.assoc, hq, S.base, ← Category.assoc _ (spec _), ← Spec.map_comp]
    rfl
  · intro u f g f' a' b' i₁ j₁ s v1 v2 v3
    have := S.cross u f g _ _ _ i₁ j₁ s (up v1) (up v2) (up v3)
    rw [eA, eB j₁, hd, mul_pow] at this
    refine Subtype.ext (mul_left_cancel₀ (mul_ne_zero m0 n0) ?_)
    push_cast at this ⊢
    linear_combination this

end w_arith.UniformTestBounds.separates_subsets

module
public import P.Value_M32450
import P.PlaneInterpolationBound_M82382

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {κ : Type} [Fintype κ] {N n m : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] {L : FiberLineRelation κ k}
  {t : AdjoinedPolynomialFamily κ N k} {x y : K}

omit [Fintype κ] in
private theorem FiberLineRelation.bounded_residue_coordinates_unique (L : FiberLineRelation κ k) (x : K) :
    L.exists_geometric_bound_of_generators x = algebraMap k K L.element_1 * (aeval x L.π - algebraMap k K L.b) := by
  rw [FiberLineRelation.exists_geometric_bound_of_generators, FiberLineRelation.one_or_variable_of_coordinate, map_mul, map_sub, aeval_C, aeval_C]

omit [Fintype κ] in
private theorem FiberLineRelation.PolynomialUnitConditions.aeval_affine_coordinate (hL : L.PolynomialUnitConditions n m) (x : K) :
    aeval x L.π = aeval (L.exists_geometric_bound_of_generators x) (C L.ρ * X + C L.b) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, FiberLineRelation.bounded_residue_coordinates_unique, ← mul_assoc, ← map_mul, hL.unit,
    map_one, one_mul, sub_add_cancel]

omit [Fintype κ] in
theorem FiberLineRelation.PolynomialUnitConditions.coordinate_field_eq_of_enumeration (hL : L.PolynomialUnitConditions n m) (x : K) : k⟮L.exists_geometric_bound_of_generators x⟯ = k⟮aeval x L.π⟯ := by
  refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
  · rw [FiberLineRelation.bounded_residue_coordinates_unique]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (sub_mem (mem_adjoin_simple_self k _) (IntermediateField.algebraMap_mem _ _))
  · rw [hL.aeval_affine_coordinate, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ _)

omit [Fintype κ] in
theorem FiberLineRelation.PolynomialUnitConditions.transcendental_plane_coordinate (hL : L.PolynomialUnitConditions n m) (hm : 0 < m) (h : PlaneFunctionFieldPresentation x y L.G) :
    Transcendental k (L.exists_geometric_bound_of_generators x) := by
  have H := h.transcendental_aeval_of_positive_degree hm hL.projection_polynomial_condition
  rw [hL.aeval_affine_coordinate x] at H
  exact (transcendental_aeval_iff.1 H).1

omit [Fintype κ] in
theorem FiberLineRelation.PolynomialUnitConditions.finrank_eq_product_of_presentation (hL : L.PolynomialUnitConditions n m) (hn : 0 < n) (hm : 0 < m)
    (h : PlaneFunctionFieldPresentation x y L.G) : finrank k⟮L.exists_geometric_bound_of_generators x⟯ K = n * m := by
  rw [hL.coordinate_field_eq_of_enumeration x]
  exact h.finrank_over_polynomial_value hL.generator_polynomial_condition hn hm hL.projection_polynomial_condition

private theorem trace_congr_intermediate_field {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

omit [Fintype κ] in
private theorem FiberLineRelation.dvd_cleared_substitution (h : PlaneFunctionFieldPresentation x y L.G) (hD : aeval (L.exists_geometric_bound_of_generators x) L.D ≠ 0) {e : ℕ}
    {χ : k[X][Y]} (hχ : coeff_eq_one_and_nat_degree_le e χ) (c : κ) :
    L.G ∣ ∑ j ∈ Finset.range (e + 1), C ((χ.coeff j).comp L.one_or_variable_of_coordinate) * L.num c ^ j *
      C (L.D.comp L.one_or_variable_of_coordinate) ^ (L.wt c * (e - j)) ↔ aevalAeval (L.exists_geometric_bound_of_generators x) (L.value_1 x y c) χ = 0 := by
  have h_loc_18213 : aeval x L.one_or_variable_of_coordinate = L.exists_geometric_bound_of_generators x := rfl
  rw [← h.laurent_aeval_eq_zero_iff]
  conv_rhs => rw [as_sum_range_C_mul_X_pow' χ (Nat.lt_succ_of_le hχ.2)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_comp, h_loc_18213]
  suffices hs : (∑ j ∈ Finset.range (e + 1), aeval (L.exists_geometric_bound_of_generators x) (χ.coeff j) * aevalAeval x y (L.num c) ^ j *
      aeval (L.exists_geometric_bound_of_generators x) L.D ^ (L.wt c * (e - j))) = aeval (L.exists_geometric_bound_of_generators x) L.D ^ (L.wt c * e) *
      ∑ j ∈ Finset.range (e + 1), aeval (L.exists_geometric_bound_of_generators x) (χ.coeff j) * L.value_1 x y c ^ j by
    rw [hs, mul_eq_zero, or_iff_right (pow_ne_zero _ hD)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_le_7686 : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hw : L.wt c * e = L.wt c * (e - j) + L.wt c * j := by rw [← mul_add, Nat.sub_add_cancel h_le_7686]
  have h_le_2821 : aeval (L.exists_geometric_bound_of_generators x) L.D ^ (L.wt c * j) ≠ 0 := pow_ne_zero _ hD
  rw [FiberLineRelation.value_1, div_pow, ← pow_mul, hw, pow_add]
  field_simp

private theorem FiberLineRelation.prod_value_pow_eq_div (x y : K) (γ : κ → Fin N) :
    ∏ c, L.value_1 x y c ^ (γ c : ℕ) = aevalAeval x y (∏ c, L.num c ^ (γ c : ℕ)) /
      aeval (L.exists_geometric_bound_of_generators x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
  simp only [FiberLineRelation.value_1, div_pow, ← pow_mul, Finset.prod_div_distrib, map_prod, map_pow,
    Finset.prod_pow_eq_pow_sum]

private theorem FiberLineRelation.trace_prod_value_pow (hL : L.PolynomialUnitConditions n m) (hn : 0 < n) (hm : 0 < m)
    (h : PlaneFunctionFieldPresentation x y L.G) (γ : κ → Fin N) :
    algebraMap k⟮L.exists_geometric_bound_of_generators x⟯ K (Algebra.trace k⟮L.exists_geometric_bound_of_generators x⟯ K (∏ c, L.value_1 x y c ^ (γ c : ℕ))) =
      (aeval (L.exists_geometric_bound_of_generators x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)))⁻¹ *
        aeval (L.exists_geometric_bound_of_generators x) ((bivariate_auxiliary_univariate_polynomial n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)) := by
  have hd : algebraMap k⟮L.exists_geometric_bound_of_generators x⟯ K (aeval (AdjoinSimple.gen k (L.exists_geometric_bound_of_generators x)) L.D ^ (∑ c, L.wt c * (γ c : ℕ))) =
      aeval (L.exists_geometric_bound_of_generators x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
    rw [map_pow, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  conv_lhs => rw [L.prod_value_pow_eq_div, div_eq_inv_mul, ← hd, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul,
    map_mul, map_inv₀, hd]
  rw [trace_congr_intermediate_field (hL.coordinate_field_eq_of_enumeration x), h.trace_aeval_eq_aeval_trace hL.generator_polynomial_condition hn hm hL.projection_polynomial_condition, aeval_comp,
    ← hL.aeval_affine_coordinate]

private theorem FiberLineRelation.clear_weighted_denominators (hL : L.PolynomialUnitConditions n m) (hn : 0 < n) (hm : 0 < m) (h : PlaneFunctionFieldPresentation x y L.G)
    (hD : aeval (L.exists_geometric_bound_of_generators x) L.D ≠ 0) (hT : Transcendental k (L.exists_geometric_bound_of_generators x)) (τ : k[X]) (γ : κ → Fin N) :
    τ * L.D ^ (∑ c, L.wt c * (γ c : ℕ)) =
        (bivariate_auxiliary_univariate_polynomial n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b) ↔
      Algebra.trace k⟮L.exists_geometric_bound_of_generators x⟯ K (∏ c, L.value_1 x y c ^ (γ c : ℕ)) =
        aeval (AdjoinSimple.gen k (L.exists_geometric_bound_of_generators x)) τ := by
  rw [← (algebraMap k⟮L.exists_geometric_bound_of_generators x⟯ K).injective.eq_iff, L.trace_prod_value_pow hL hn hm h γ,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hD),
    ← map_pow, ← map_mul, (transcendental_iff_injective.1 hT).eq_iff]
  exact ⟨fun e => by rw [← e, mul_comm], fun e => by rw [e, mul_comm]⟩

theorem AdjoinedPolynomialFamily.polynomial_trace_realization (hL : L.PolynomialUnitConditions n m) (hn : 0 < n) (hm : 0 < m) (h : PlaneFunctionFieldPresentation x y L.G)
    (hD : L.D ≠ 0) :
    t.MonicRelationCertificate L n m ↔ (∀ c, coeff_eq_one_and_nat_degree_le (n * m) (t.χ c)) ∧ t.PolynomialTraceRealization (L.exists_geometric_bound_of_generators x) (L.value_1 x y) := by
  have hT := hL.transcendental_plane_coordinate hm h
  have hne_103 : aeval (L.exists_geometric_bound_of_generators x) L.D ≠ 0 := fun h0 => hD (transcendental_iff.1 hT _ h0)
  constructor
  · intro hc
    exact ⟨hc.monic, fun c => (L.dvd_cleared_substitution h hne_103 (hc.monic c) c).1 (hc.eqn c),
      fun γ => (L.clear_weighted_denominators hL hn hm h hne_103 hT (t.τ γ) γ).1 (hc.trace γ)⟩
  · rintro ⟨h_monic_17, hh⟩
    exact ⟨h_monic_17, fun c => (L.dvd_cleared_substitution h hne_103 (h_monic_17 c) c).2 (hh.eqn c),
      fun γ => (L.clear_weighted_denominators hL hn hm h hne_103 hT (t.τ γ) γ).2 (hh.trace γ)⟩

end w_arith.scalar_extension_condition_1

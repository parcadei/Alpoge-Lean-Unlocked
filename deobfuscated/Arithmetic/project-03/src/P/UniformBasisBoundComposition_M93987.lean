module
public import P.ExistsUniformLineBound_M30303
public import P.QuotientEvalMkX_M20649
public import P.FramePoleRelation_M52815

@[expose] public section

noncomputable section

open Ari_102 has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module w_arith.V.EffectiveForm_1
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

theorem WeightedThetaTable.IsNormalizedClassScaling.uniform_basis_bound_composition {s : WeightedBasisData} {φ A : Type} [CommRing A] {t : WeightedThetaTable s φ A}
    {c : PivotLineSystem s φ} {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} (h : t.IsNormalizedClassScaling c) (hs : s.UniformBasisBound (G^[i] b))
    (hc : c.UniformBasisBound (G^[i] b)) (exists_weighted_homogeneous_monic_relation : t.UniformBasisBound (weighted_degree_filtration_3 A) (G^[i] b)) :
    indexed_set_condition (G^[i + 20] b) (t.relation_generator_set c) (t.encard_ge_of_short_vector c) := by
  classical
  set K₀ := Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * s.scaled_genus_degree_succ with hK₀
  obtain ⟨D, hD, hDf⟩ := WeightedCoefficientTable.IsNormalizedClassScaling.exists_uniform_line_bound hG h.base h.classes exists_weighted_homogeneous_monic_relation.classes
  have hk : s.σ.eight_times_genus_sub_one + c.A + 13 + D * (3 + K₀) ≤ G^[i + 20] b := by
    have hF : Fintype.card (dimension_indexed_polynomial_indices s.σ.g) ≤ G^[i + 11] b :=
      Fintype.card_eq_nat_card.trans_le (card_polynomial_index_le hG hs.model.prime_matrix_condition_of_siegel_geometry)
    have hT : s.scaled_genus_degree_succ ≤ G^[i + 11] b := hG.up (hs.degree_bound_le_iterate_1 hG) (by omega)
    have hK : K₀ ≤ G^[i + 12] b := hG.mat_101 hF hT
    have h3 : 3 + K₀ ≤ G^[i + 13] b := hG.lev_100 (hG.exists_uniform_auxiliary_threshold (i := i + 10) (by norm_num)) hK
    have h_loc_18421 : D * (3 + K₀) ≤ G^[i + 14] b := hG.mat_101 (hG.up hD (by omega)) h3
    have hP : s.σ.eight_times_genus_sub_one ≤ G^[i + 14] b := hG.up (hs.model.genus_expression_le_iterate_add_three hG) (by omega)
    have hA : c.A ≤ G^[i + 14] b := hG.up hc.unit_action (by omega)
    have h₁ : s.σ.eight_times_genus_sub_one + c.A ≤ G^[i + 15] b := hG.lev_100 hP hA
    have h₂ : s.σ.eight_times_genus_sub_one + c.A + 13 ≤ G^[i + 16] b :=
      hG.lev_100 h₁ (hG.exists_uniform_auxiliary_threshold (i := i + 13) (by norm_num))
    have h₃ : s.σ.eight_times_genus_sub_one + c.A + 13 + D * (3 + K₀) ≤ G^[i + 17] b :=
      hG.lev_100 h₂ (hG.up h_loc_18421 (by omega))
    exact hG.up h₃ (by omega)
  refine indexed_set_condition.mono ?_ hk
  rcases isEmpty_or_nonempty φ with hφ | ⟨⟨f₀⟩⟩
  · exact fun p _ _ _ => ⟨1, one_ne_zero, fun f => (IsEmpty.false f).elim⟩
  intro p _ hp x₀
  have hp3 : 3 ≤ p := by omega
  obtain ⟨m, j, hM, hj, hj', hmp⟩ := exists_bounded_quotient_remainder (n := 4) (by norm_num) hp3
  have hg := s.σ.two_le
  let w : ValuationUnitChart s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  have hC : ∀ x : WittCoordinatePoint p A, Nonempty (WeierstrassLevelStructure (t.map_abelian_variety_points x.exists_surjective_residue_map_1).base.core) := fun x =>
    (h.map x.exists_surjective_residue_map_1).base.core.nonempty_weierstrass_level_structure (polynomial_condition_of_lt_char _ (by omega))
  let BoundedCoefficientFamily : ∀ x : WittCoordinatePoint p A, WeierstrassLevelStructure (t.map_abelian_variety_points x.exists_surjective_residue_map_1).base.core := fun x => (hC x).some
  have hf : ∀ x : WittCoordinatePoint p A, power_span_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) (BoundedCoefficientFamily x).ξ 4 ≤
      Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) (Set.range ((t.map_abelian_variety_points x.exists_surjective_residue_map_1).indexed_field_coordinate (BoundedCoefficientFamily x))) :=
    fun x =>
    (h.map x.exists_surjective_residue_map_1).base.power_span_le_span (BoundedCoefficientFamily x) (ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le)
  have hα : ∀ x : WittCoordinatePoint p A, ∀ f, local_value_condition_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) (BoundedCoefficientFamily x).ξ ((t.map_abelian_variety_points x.exists_surjective_residue_map_1).indexed_field_coordinate (BoundedCoefficientFamily x))
      (fun a => if a = c.pivot then 1 else 0) ((t.map_abelian_variety_points x.exists_surjective_residue_map_1).valuation_evaluation c (BoundedCoefficientFamily x) f) := fun x f =>
    (h.map x.exists_surjective_residue_map_1).pivot_polynomial_relation (BoundedCoefficientFamily x) f
  have hη : power_span_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) (BoundedCoefficientFamily x₀).ξ j ≤ Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (Set.range fun a => (t.map_abelian_variety_points x₀.exists_surjective_residue_map_1).base.polynomial_coordinate (BoundedCoefficientFamily x₀) ⟨w, a⟩) :=
    (h.map x₀.exists_surjective_residue_map_1).base.power_span_le_span (BoundedCoefficientFamily x₀) w
  have h_loc_19121 := (t.map_abelian_variety_points x₀.exists_surjective_residue_map_1).base.coefficient_mem_power_span (BoundedCoefficientFamily x₀) ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, c.pivot⟩
  have hδ : (if c.pivot = c.pivot then (1 : PrimeLocalAnalysis.padic_matrix_set_transform p) else 0) ≠ 0 := by simp
  obtain ⟨τ, a, eva_108⟩ := local_value_condition_1.power_span_decomposition_bound
    ((t.map_abelian_variety_points x₀.exists_surjective_residue_map_1).base.valuation_condition_of_reconstruction (BoundedCoefficientFamily x₀))
    ((t.map_abelian_variety_points x₀.exists_surjective_residue_map_1).base.curve_polynomial_of_transcendental (BoundedCoefficientFamily x₀)) (n := 4) (m := m) (j := j) (by norm_num) hj hM (hf x₀)
    hη (hα x₀ f₀) h_loc_19121 hδ
  let Φ : prime_submodule p A := fun x => valuation_scalar_value (PrimeLocalAnalysis.padic_matrix_set_transform p) (BoundedCoefficientFamily x).ξ
    (((∏ n, (t.map_abelian_variety_points x.exists_surjective_residue_map_1).indexed_field_coordinate (BoundedCoefficientFamily x) (τ n)) *
      (t.map_abelian_variety_points x.exists_surjective_residue_map_1).base.polynomial_coordinate (BoundedCoefficientFamily x) ⟨w, a⟩) • (t.map_abelian_variety_points x.exists_surjective_residue_map_1).valuation_evaluation c (BoundedCoefficientFamily x) f₀ ^ p)
  refine ⟨Φ, eva_108, fun f => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, 8 * p = 8 * m + c.A + p + r := ⟨8 * p - (8 * m + c.A + p), by omega⟩
  choose Q h_loc_25165 hQ using fun l => hDf p f (c.line f l) (c.shifted_point_mem_ball f l) (c.polynomial_index_exponent p f l τ ⟨w, a⟩)
  have int_109 : t.classes.relation_generator_set c.toWeightedLineSystem t.base f ⊆ t.relation_generator_set c f := fun z hz =>
    Set.mem_union_left _ (Set.mem_union_left _ hz)
  have h_loc_9611 : ∀ z ∈ t.relation_generator_set c f, constant_degree_atlas p z ∈ witt_evaluation_submodule p (t.relation_generator_set c f) 1 := fun z hz => constant_mem_witt_submodule hz
  have hcoeff : ∀ l, (Q l).coeff (p * (c.index f l + 1) - 1) ∈
      witt_evaluation_submodule p (t.relation_generator_set c f) (D * (m + 1 + p + p * K₀ + 1)) := by
    intro l
    have hle : D * (∑ i, c.polynomial_index_exponent p f l τ ⟨w, a⟩ i + 1) ≤ D * (m + 1 + p + p * K₀ + 1) :=
      Nat.mul_le_mul_left D (by have := c.weighted_degree_upper_bound p f l τ ⟨w, a⟩; rw [← hK₀] at this; omega)
    by_cases hi : p * (c.index f l + 1) - 1 ≤ D * (∑ i, c.polynomial_index_exponent p f l τ ⟨w, a⟩ i + 1)
    · exact witt_evaluation_submodule_mono int_109 (by omega) (((h_loc_25165 l) _).1 hi)
    · rw [((h_loc_25165 l) _).2 (by omega)]
      exact Submodule.zero_mem _
  refine ⟨constant_degree_atlas p (t.base.computable_inv ^ c.ε f) ^ r * (∏ n, constant_degree_atlas p (t.θ f (τ n))) *
      ∑ l, constant_degree_atlas p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1), ?_, ?_⟩
  · have h1 : constant_degree_atlas p (t.base.computable_inv ^ c.ε f) ^ r ∈ witt_evaluation_submodule p (t.relation_generator_set c f) (r * 1) :=
      pow_mem_witt_evaluation_submodule_1 (h_loc_9611 _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _)))) r
    have h2 : ∏ n, constant_degree_atlas p (t.θ f (τ n)) ∈ witt_evaluation_submodule p (t.relation_generator_set c f) (∑ _n : Fin m, 1) :=
      coeff_pow_mem_witt_evaluation _ fun n _ => h_loc_9611 _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨τ n, rfl⟩))
    have h3 : ∑ l, constant_degree_atlas p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1) ∈
        witt_evaluation_submodule p (t.relation_generator_set c f) (p * 1 + D * (m + 1 + p + p * K₀ + 1)) :=
      Submodule.sum_mem _ fun l _ =>
        mul_mem_witt_evaluation_submodule (pow_mem_witt_evaluation_submodule_1 (h_loc_9611 _ (Set.mem_union_right _ ⟨l, rfl⟩)) p) (hcoeff l)
    refine witt_evaluation_submodule_mono subset_rfl ?_ (mul_mem_witt_evaluation_submodule (mul_mem_witt_evaluation_submodule h1 h2) h3)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hN : D * (m + 1 + p + p * K₀ + 1) ≤ D * (3 + K₀) * p := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left D (by nlinarith)
    nlinarith
  · funext x
    have hx := (t.map_abelian_variety_points x.exists_surjective_residue_map_1).base.valuation_condition_of_reconstruction (BoundedCoefficientFamily x)
    have hmono := prod_mul_mem_power_span (k := PrimeLocalAnalysis.padic_matrix_set_transform p) (x := (BoundedCoefficientFamily x).ξ) (n := 4) (j := j)
      (f := fun n => (t.map_abelian_variety_points x.exists_surjective_residue_map_1).indexed_field_coordinate (BoundedCoefficientFamily x) (τ n))
      (fun n => (t.map_abelian_variety_points x.exists_surjective_residue_map_1).base.coefficient_mem_power_span (BoundedCoefficientFamily x) ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, τ n⟩)
      ((t.map_abelian_variety_points x.exists_surjective_residue_map_1).base.coefficient_mem_power_span (BoundedCoefficientFamily x) ⟨w, a⟩)
    have h4 : 4 * m + j + p = p * 4 + 1 := hM
    have h_loc_2456 : (t.map_abelian_variety_points x.exists_surjective_residue_map_1).encard_ge_of_short_vector c f = x.exists_surjective_residue_map_1 (t.encard_ge_of_short_vector c f) := by
      simp only [WeightedThetaTable.encard_ge_of_short_vector, WeightedThetaTable.map_abelian_variety_points, BranchCoordinateData.map_abelian_variety_points, map_mul, map_pow]
    change valuation_scalar_value _ _ _ = _
    rw [local_value_condition_1.valuation_scalar_eq_on_power_span hx h4 (hf x) (hα x f₀) (hα x f) hmono,
      (h.map x.exists_surjective_residue_map_1).prime_degree_relation (BoundedCoefficientFamily x) f τ ⟨w, a⟩ (show 6 ≤ j by omega) (show j ≤ 9 by omega)
        (show 4 * m + j + p = p * 4 + 1 from hM) hr (fun l => hQ l x (BoundedCoefficientFamily x)), h_loc_2456]
    have hL : ∀ z, constant_degree_atlas p z x = x.exists_surjective_residue_map_1 z := fun _ => rfl
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, Finset.sum_apply, coeff_map, Pi.evalRingHom_apply, hL,
      map_pow]
    rfl


end w_arith.scalar_extension_condition_1

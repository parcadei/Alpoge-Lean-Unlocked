module
public import P.ExistsUniformLineBound_M30303
public import P.SumEqSingleOfEqNeutral_M25259
import all P.SumEqSingleOfEqNeutral_M25259

@[expose] public section

noncomputable section

open Ari_102 has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module w_arith.scalar_extension_condition_1.prime_poly_ring w_arith.V.EffectiveForm_1
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {ψ φ A : Type} [CommRing A] {t : WeightedBranchData s ψ φ A} {c : PivotPairData s ψ φ}
  {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ}
include hG

theorem WeightedBranchData.IsNormalizedClassScaling.uniform_prime_pair_index_bound (h : t.IsNormalizedClassScaling c) (hT : FramePoleHypotheses) (hs : s.UniformBasisBound (G^[i] b))
    (exists_weighted_homogeneous_monic_relation : t.UniformBasisBound (weighted_degree_filtration_3 A) (G^[i] b)) :
    ∃ k ≤ G^[i + 15] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j j' : chart_finite_index s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∀ C : ∀ x : WittCoordinatePoint p A, BranchCoordinateAlgebra t.base x,
        constant_degree_atlas p (t.small c f) ^ p *
          constant_degree_atlas p (t.classes.scale f (.inl j) ^ m * t.classes.scale f (.inl j')) *
          (fun x => (C x).padic_matrix_coefficient j j' m) ∈ witt_evaluation_submodule p (t.relation_generator_set c (.inr f)) (k * p) := by
  classical
  obtain ⟨D, h_le_3096, hD⟩ := WeightedCoefficientTable.IsNormalizedClassScaling.exists_uniform_line_bound hG h.base h.classes exists_weighted_homogeneous_monic_relation.classes
  have hr : Fintype.card (Fin s.β.r) ≤ G^[i] b := by rw [Fintype.card_fin]; exact hs.branch.values
  have hpd : s.σ.eight_times_genus_sub_one * s.β.d ≤ G^[i + 4] b :=
    hG.mat_101 (hs.model.genus_expression_le_iterate_add_three hG) (hG.up hs.branch.degree (by omega))
  have hsq : 20 * Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 4] b := by
    have h2 : Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 3] b := by rw [sq]; exact hG.up (hG.mat_101 hr hr) (by omega)
    exact hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) h2
  have h_le_6227 : 4 * D ≤ G^[i + 6] b := hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 3) (by norm_num)) h_le_3096
  have hk : s.σ.eight_times_genus_sub_one * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1 ≤ G^[i + 15] b := by
    have e1 := hG.lev_100 hpd hsq
    have e2 := hG.lev_100 e1 (hG.exists_uniform_auxiliary_threshold (i := i + 3) (by norm_num : 3 ≤ 1000))
    have spe_100 := hG.lev_100 e2 (hG.up h_le_6227 (by omega))
    exact hG.up (hG.step_succ_le_step spe_100) (by omega)
  refine ⟨s.σ.eight_times_genus_sub_one * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1, hk,
    fun p _ hkp f j₁ j₂ m hm C => ?_⟩
  have hp : s.σ.eight_times_genus_sub_one * s.β.d < p := by omega
  have h_le_4506 : 4 ≤ j₁.1.1 := (Finset.mem_Icc.1 j₁.1.2).1
  have hmp : m ≤ p + 1 := by nlinarith
  have eval2_smul_of_is_homogeneous : t.small c f ∈ t.relation_generator_set c (.inr f) := Set.mem_insert _ _
  have nonvanishing_on_closed_ball_of_frequently : t.classes.relation_generator_set c.toWeightedLineSystem t.base f ⊆ t.relation_generator_set c (.inr f) := fun z hz =>
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl hz)))
  choose res hres hlo_133 using fun x => valuation_scalar_eq_res_trace (k := PrimeLocalAnalysis.padic_matrix_set_transform p)
    (BranchCoordinateAlgebra.affine_line_valuation_condition (C x) h.base)
  set sc : WittCoordinatePoint p A → dimension_indexed_polynomial_indices s.σ.g → PrimeLocalAnalysis.padic_matrix_set_transform p := fun x => (t.classes.map_abelian_variety_points x.exists_surjective_residue_map_1).scale f
  have hinj : ∀ x : WittCoordinatePoint p A, Function.Injective fun l => (x (t.base.value_1 l)).coeff 0 := fun x =>
    ((h.base.map x.exists_surjective_residue_map_1).polynomial_coefficient_relation (C x).has_100).injective
  have h_loc_12721 : ∀ q ∈ c.index_sets f,
      (fun x : WittCoordinatePoint p A => FramePoleData.cross_ratio (fun l => (x (t.base.value_1 l)).coeff 0) q) ∈
        (prime_local_pole_data p (t.relation_generator_set c (.inr f))).level 1 := by
    intro q hq
    have he : (fun x : WittCoordinatePoint p A => FramePoleData.cross_ratio (fun l => (x (t.base.value_1 l)).coeff 0) q) =
        constant_degree_atlas p (t.base.tangent_minor_cross_identity q) := by
      funext x
      have e := BranchCoordinateData.supremum_eq_max_value (h.base.map x.exists_surjective_residue_map_1).branch (c.ne_of_mem f q hq)
      rw [BranchCoordinateData.tangent_minor_map] at e
      exact e.symm
    rw [he]
    exact constant_mem_witt_submodule (Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))))
  have valuation_polynomial_data : constant_degree_atlas p (t.small c f) ^ p ∈ (prime_local_pole_data p (t.relation_generator_set c (.inr f))).level p := by
    have ten_101 := pow_mem_witt_evaluation_submodule_1 (constant_mem_witt_submodule (p := p) eval2_smul_of_is_homogeneous) p
    rw [mul_one] at ten_101
    exact ten_101
  have h_loc_84 : ∀ (T : Finset (Fin s.β.r)) (i' j' : Fin s.β.r), FramePoleData.AnalyticLocalSection (c.index_sets f) T i' j' →
      ∃ G ∈ FramePoleData.filtered_polynomial_submodule (prime_local_pole_data p (t.relation_generator_set c (.inr f))) (D * (m + 2)), ∀ x : WittCoordinatePoint p A,
        (C x).affine_coordinate_element (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
            algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮(C x).affine_line_coordinate⟯
              ((x (t.base.value_1 j')).coeff 0 - (x (t.base.value_1 i')).coeff 0) ^ (p + 1) *
            aeval ((AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) (C x).affine_line_coordinate -
                algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮(C x).affine_line_coordinate⟯ ((x (t.base.value_1 i')).coeff 0)) /
                algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮(C x).affine_line_coordinate⟯
                  ((x (t.base.value_1 j')).coeff 0 - (x (t.base.value_1 i')).coeff 0))
              (FramePoleData.witt_auxiliary_polynomial_1 (FramePoleData.cross_ratio fun l => (x (t.base.value_1 l)).coeff 0) T i' j') ^ (p + 1) =
          aeval ((AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) (C x).affine_line_coordinate -
                algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮(C x).affine_line_coordinate⟯ ((x (t.base.value_1 i')).coeff 0)) /
                algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮(C x).affine_line_coordinate⟯
                  ((x (t.base.value_1 j')).coeff 0 - (x (t.base.value_1 i')).coeff 0))
            (G.map (Pi.evalRingHom (fun _ => PrimeLocalAnalysis.padic_matrix_set_transform p) x)) := by
    intro T i' j' hc
    let v : polynomial_index_space (Fin s.β.r) := ⟨(T, i', j'), hc.1, hc.2.1, hc.2.2.1⟩
    obtain ⟨Q, hQ, h_loc_23490⟩ := hD p f (.inr v) (c.right_mem_lines f v hc) (Pi.single (.inl j₁) m + Pi.single (.inl j₂) 1)
    rw [sum_eq_single_of_eq_neutral] at hQ
    refine ⟨Q, filtered_polynomial_mem_of_subset nonvanishing_on_closed_ball_of_frequently hQ, fun x => ?_⟩
    have hQx := h_loc_23490 x (C x).has_100
    rw [prod_pow_add_single_1] at hQx
    exact (C x).trace_polynomial_relation h.base (sc x) hm v hQx rfl rfl
  have key := hT.finite_prime_condition_25 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (Fin s.β.r) (WittCoordinatePoint p A) (prime_local_pole_data p (t.relation_generator_set c (.inr f)))
    (fun l x => x (t.base.value_1 l)) (fun x => (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮(C x).affine_line_coordinate⟯)
    (fun x => AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) (C x).affine_line_coordinate)
    (fun x => (C x).affine_coordinate_element (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m) res
    (constant_degree_atlas p (t.small c f) ^ p) (c.index_sets f) (D * (m + 2)) hinj hres h_loc_12721 valuation_polynomial_data
    (fun i' j' hij => h.witt_coordinate_class_scaling hT p f hij) h_loc_84 Finset.univ c.root (c.inertia_action_of_finite_order f)
  have heq : constant_degree_atlas p (t.small c f) ^ p *
      constant_degree_atlas p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) *
        (fun x => (C x).padic_matrix_coefficient j₁ j₂ m) = fun x => (constant_degree_atlas p (t.small c f) ^ p) x *
          ∑ l ∈ Finset.univ, res x ((x (t.base.value_1 l)).coeff 0)
            ((C x).affine_coordinate_element (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
              aeval (AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) (C x).affine_line_coordinate)
                (FramePoleData.witt_vector_polynomial p (x (t.base.value_1 l)) - FramePoleData.witt_vector_polynomial p (x (t.base.value_1 c.root)))) := by
    funext x
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc]
    congr 1
    have hu : constant_degree_atlas p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) x =
        sc x (.inl j₁) ^ m * sc x (.inl j₂) := by
      change x.exists_surjective_residue_map_1 _ = _
      rw [map_mul, map_pow]
      rfl
    rw [hu]
    exact (C x).res_trace_of_large_prime h.base hp (hlo_133 x) _ hm c.root
  rw [heq]
  refine witt_evaluation_submodule_mono subset_rfl ?_ key
  have h1 : D * (m + 2) ≤ 4 * D * p := by
    have par_101 : m + 2 ≤ 4 * p := by omega
    calc D * (m + 2) ≤ D * (4 * p) := Nat.mul_le_mul_left D par_101
      _ = 4 * D * p := by ring
  have h2 : (20 * Fintype.card (Fin s.β.r) ^ 2 + 3) * p + 4 * D * p ≤
      (s.σ.eight_times_genus_sub_one * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1) * p := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right p (by omega)
  omega

theorem WeightedBranchData.IsNormalizedClassScaling.uniform_prime_index_bound (h : t.IsNormalizedClassScaling c) (hT : FramePoleHypotheses) (hs : s.UniformBasisBound (G^[i] b))
    (hc : c.UniformBasisBound (G^[i] b)) (exists_weighted_homogeneous_monic_relation : t.UniformBasisBound (weighted_degree_filtration_3 A) (G^[i] b)) :
    ∃ k ≤ G^[i + 20] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j : chart_finite_index s.σ.g) (m : ℕ),
      4 * (8 * s.σ.g - 8) < j.1.1 → 4 * (8 * s.σ.g - 8) * m + j.1.1 = p + 1 →
      ∀ C : ∀ x : WittCoordinatePoint p A, BranchCoordinateAlgebra t.base x, ∃ r ∈ witt_evaluation_submodule p (t.relation_generator_set c (.inr f)) (k * p),
        (fun x => (C x).padic_matrix_coefficient c.pivot_index j m) = constant_degree_atlas p (t.encard_ge_of_short_vector c (.inr f)) ^ p * r := by
  classical
  obtain ⟨k₀, h_loc_11418, hk₀⟩ := h.uniform_prime_pair_index_bound hG hT hs exists_weighted_homogeneous_monic_relation
  have h_le_3194 : 16 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
    hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) (eight_mul_genus_sub_eight_le_iterate hG hs.model.prime_matrix_condition_of_siegel_geometry)
  have hk : k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3 ≤ G^[i + 20] b := by
    have e1 := hG.lev_100 h_loc_11418 (hG.up h_le_3194 (by omega))
    have e2 := hG.lev_100 e1 (hG.up hc.unit_action (by omega))
    exact hG.up (hG.lev_100 e2 (hG.exists_uniform_auxiliary_threshold (i := i + 15) (by norm_num : 3 ≤ 1000))) (by omega)
  refine ⟨k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3, hk, fun p _ hkp f j m hj hm C => ?_⟩
  have h_le_535 : j.1.1 ≤ 8 * (8 * s.σ.g - 8) + 2 := (Finset.mem_Icc.1 j.1.2).2
  have hS := hk₀ p (by omega) f c.pivot_index j m hm C
  rw [h.matrix_induction_step f, h.middle_index_condition f j hj] at hS
  set N := (8 * s.σ.g - 8) * m with hN
  have hm' : 4 * N + j.1.1 = p + 1 := by rw [hN, ← mul_assoc]; exact hm
  set e := c.ε f
  set r' := 8 * N - c.A - p
  have hsum : 8 * N = p + r' + c.A := by omega
  have h_mem_1918 : t.base.computable_inv ^ e ∈ t.relation_generator_set c (.inr f) :=
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _))))
  refine ⟨constant_degree_atlas p (t.base.computable_inv ^ e) ^ r' * (constant_degree_atlas p (t.small c f) ^ p *
    constant_degree_atlas p ((t.base.q ^ (8 * (8 * s.σ.g - 8) * e)) ^ m * t.base.computable_inv ^ (c.A * e)) *
      fun x => (C x).padic_matrix_coefficient c.pivot_index j m), ?_, ?_⟩
  · have h1 := mul_mem_witt_evaluation_submodule (pow_mem_witt_evaluation_submodule_1 (constant_mem_witt_submodule (p := p) h_mem_1918) r') hS
    refine witt_evaluation_submodule_mono subset_rfl ?_ h1
    have hlo_128 : r' ≤ 3 * p := by omega
    nlinarith
  · have hu : constant_degree_atlas p (t.small c f) * constant_degree_atlas p (t.polynomial_component c f) = 1 := by
      rw [← map_mul, h.small_mul_scale_eq_one, map_one]
    have hq : constant_degree_atlas p t.base.q * constant_degree_atlas p t.base.computable_inv = 1 := by
      rw [← map_mul, h.base.mul_inverse, map_one]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : 8 * (8 * s.σ.g - 8) * e * m = e * (p + r' + c.A) := by rw [← hsum, hN]; ring
    simp only [WeightedBranchData.encard_ge_of_short_vector, map_mul, map_pow, ← pow_mul, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    calc (fun x => (C x).padic_matrix_coefficient c.pivot_index j m) =
        (constant_degree_atlas p (t.small c f) * constant_degree_atlas p (t.polynomial_component c f)) ^ p *
          (constant_degree_atlas p t.base.q * constant_degree_atlas p t.base.computable_inv) ^ (e * (p + r' + c.A)) *
            fun x => (C x).padic_matrix_coefficient c.pivot_index j m := by rw [hu, hq, one_pow, one_pow, one_mul, one_mul]
      _ = _ := by ring

end w_arith.scalar_extension_condition_1

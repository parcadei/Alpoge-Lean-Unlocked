module
public import P.ExistsAdjoinCoeffsOfValuationCover_M36971
public import P.MapWeightedRelation_M40247
public import P.DegreeConditionPow_M68185
public import P.UltrascaleErrorBounds_M56608
public import P.MonicRelationFromPointwiseBounds_M87933

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : WeightedRingFiltration R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {s : WeightedBasisData} {ψ φ : Type}
include hG

theorem indexed_coordinate_family_condition.normalized_scaling_map_1 (h : indexed_coordinate_family_condition ν (G^[i + 80] b) π ρ) (hs : s.UniformBasisBound (G^[i] b)) {c : PivotLineSystem s φ}
    (hc : c.UniformBasisBound (G^[i] b)) {t : WeightedThetaTable s φ R} (ht : t.UniformBasisBound ν (G^[i] b))
    (H : (t.map_abelian_variety_points ρ).IsNormalizedClassScaling c) : (t.map_abelian_variety_points π).IsNormalizedClassScaling c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have hε : ∀ f, 8 * c.ε f ≤ G^[i + 2] b := fun f => hG.exists_uniform_auxiliary_threshold (by have := c.epsilon_le_one_div_hundred f; omega)
  have hq : ∀ f, ν.size (t.base.computable_inv ^ (8 * c.ε f)) ≤ G^[i + 3] b := fun f =>
    ν.pow_le_span_bounded_monomials hG (hG.up ht.base.computable_inv (by omega)) (hε f)
  refine ⟨(h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 60) (by omega)).normalized_scaling_map hG hs ht.base H.base,
    h.uniform_basis_bound_of_map hG hs ht.base ht.classes H.classes, fun f => ?_, fun f a => ?_, fun f k hk hk' => ?_,
    fun f a => ?_⟩
  · show π _ = 1
    rw [← map_one π]
    exact key _ _ (hG.up (ht.classes.scale f _) (by omega)) (ν.one_le_log_norm_discr_sum hG) (by rw [map_one]; exact H.scale_inr_true f)
  · show π _ * π _ = π _ ^ _
    rw [← map_mul, ← map_pow]
    refine key _ _ (hG.up (ν.mat_101 hG (ht.quotient f a) (ht.classes.scale f _)) (by omega))
      (hG.up (hq f) (by omega)) ?_
    rw [map_mul, map_pow]
    exact H.theta_mul_scale f a
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.epsilon_le_one_div_hundred f)).trans (by rw [mul_one]; exact hc.unit_action)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.pow_le_span_bounded_monomials hG ht.base.computable_inv hA) (by omega)) ?_
    rw [map_pow]
    exact H.middle_index_condition f k hk hk'
  · have hcard : (Finset.univ : Finset (Fin (two_mul_sub_one_mul_pred s.σ.g 4))).card ≤ G^[i + 6] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact polynomial_index_le_iterate hG (i := i + 2) (hG.up hs.model.prime_matrix_condition_of_siegel_geometry (by omega)) (hG.exists_uniform_auxiliary_threshold (by norm_num))
    have hx : ν.size (∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.exists_smooth_cutoff_ball f l a)).coeff (c.index f l)) ≤
        G^[i + 7] b :=
      ν.bound_of_disjoint_prime_supports hG hcard fun l _ => hG.up (ν.mat_101 hG (hG.up (ht.matrix f l) (by omega))
        (ν.exp_bound_of_scale_separation hG ((ht.classes.table f _).trace _) _)) (by omega)
    have hy : ν.size (if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.weighted_basis_entry a)
        else 0) ≤ G^[i + 5] b :=
      ν.size_ite_le hG (ν.mat_101 hG (ν.mat_101 hG (hG.up ht.base.U (by omega))
        (ν.pow_le_span_bounded_monomials hG (hG.up ht.base.q (by omega)) (hε f))) (hG.up (ht.classes.scale f _) (by omega)))
        (ν.nonneg_of_filtration_level hG)
    have hxy := key _ _ (hG.up hx (by omega)) (hG.up hy (by omega)) (by
      have := H.dual f a
      simp only [WeightedThetaTable.map_abelian_variety_points, WeightedCoefficientTable.map_abelian_variety_points, BranchCoordinateData.map_abelian_variety_points, AdjoinedPolynomialFamily.map_abelian_variety_points, coeff_map] at this
      simp only [map_sum, map_mul, map_pow, apply_ite ρ, map_zero]
      exact this)
    simp only [map_sum, map_mul, map_pow, apply_ite π, map_zero] at hxy
    simp only [WeightedThetaTable.map_abelian_variety_points, WeightedCoefficientTable.map_abelian_variety_points, BranchCoordinateData.map_abelian_variety_points, AdjoinedPolynomialFamily.map_abelian_variety_points, coeff_map]
    exact hxy

theorem indexed_coordinate_family_condition.normalized_scaling_pushforward (h : indexed_coordinate_family_condition ν (G^[i + 80] b) π ρ) (hs : s.UniformBasisBound (G^[i] b)) {c : PivotPairData s ψ φ}
    (hc : c.UniformBasisBound (G^[i] b)) {t : WeightedBranchData s ψ φ R} (ht : t.UniformBasisBound ν (G^[i] b))
    (H : (t.map_abelian_variety_points ρ).IsNormalizedClassScaling c) : (t.map_abelian_variety_points π).IsNormalizedClassScaling c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have eval2_smul_of_is_homogeneous : ∀ f, ν.size (t.small c f) ≤ G^[i] b := fun f => ht.ultrascale_error_bounds hG c f
  have com_102 : ∀ k, ν.size (t.base.value_1 k) ≤ G^[i] b := fun k => ht.base.branch _
  refine ⟨(h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 60) (by omega)).normalized_scaling_map hG hs ht.base H.base,
    h.uniform_basis_bound_of_map hG hs ht.base ht.classes H.classes,
    fun f => (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 60) (by omega)).projective_branch_basis_bound hG hs ht.base (ht.pair f) hc.power (H.pair f),
    fun f => ?_, fun f k hk => ?_, fun f j k hjk => ?_, fun f j k hjk => ?_⟩
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hE : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[i + 4] b :=
      (Nat.mul_le_mul_left _ (c.epsilon_le_one_div_hundred f)).trans (by
        rw [mul_one]
        exact hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) (eight_mul_genus_sub_eight_le_iterate hG hs.model.prime_matrix_condition_of_siegel_geometry))
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.pow_le_span_bounded_monomials hG (hG.up ht.base.q (by omega)) hE) (by omega)) ?_
    rw [map_pow]
    exact H.matrix_induction_step f
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.epsilon_le_one_div_hundred f)).trans (by rw [mul_one]; exact hc.unit_action)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.pow_le_span_bounded_monomials hG ht.base.computable_inv hA) (by omega)) ?_
    rw [map_pow]
    exact H.middle_index_condition f k hk
  · have := H.part f j k hjk
    rw [WeightedBranchData.map_small, show (t.map_abelian_variety_points ρ).base = t.base.map_abelian_variety_points ρ from rfl, BranchCoordinateData.map_point_value,
      BranchCoordinateData.map_point_value] at this
    rw [WeightedBranchData.map_small, show (t.map_abelian_variety_points π).base = t.base.map_abelian_variety_points π from rfl, BranchCoordinateData.map_point_value,
      BranchCoordinateData.map_point_value]
    change (π _ - π _) * π _ ^ _ = π _ ^ _ * π _
    change (ρ _ - ρ _) * ρ _ ^ _ = ρ _ ^ _ * ρ _ at this
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul] at this
    exact key _ _ (hG.up (ν.mat_101 hG (ν.functional_sub_le_of_replacement hG (com_102 k) (com_102 j)) (ν.pow_le_span_bounded_monomials hG (hG.up (eval2_smul_of_is_homogeneous f) (by omega))
        (hG.up (hc.raise f j k) (by omega)))) (by omega))
      (hG.up (ν.mat_101 hG (ν.pow_le_span_bounded_monomials hG (eval2_smul_of_is_homogeneous f) (hc.lower f j k)) (hG.up (ht.part f j k) (by omega))) (by omega)) this
  · have := H.size_le_3 f j k hjk
    rw [WeightedBranchData.map_small] at this
    rw [WeightedBranchData.map_small]
    change π _ * π _ = _
    change ρ _ * ρ _ = _ at this
    rw [← map_mul]
    rw [← map_mul] at this
    exact key _ _ (hG.up (ν.mat_101 hG (ht.part f j k) (ht.size_le_3 f j k)) (by omega)) (hG.up (eval2_smul_of_is_homogeneous f) (by omega)) this

end w_arith.scalar_extension_condition_1

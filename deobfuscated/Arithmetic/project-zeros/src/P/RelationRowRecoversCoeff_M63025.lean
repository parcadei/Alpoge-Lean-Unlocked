module
public import P.LieWordBoundOfInjectiveSumElim_M28524
public import P.SimultaneousValuationWitnessEq_M41928
public import P.MatrixFactorZero_M50049
public import P.ConstantRadiusFamilyEstimate_M39815
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : local_measure_index W (m + 1)} {Z : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem transvection_mul_eq_update_row_1 {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (s : R) (w : Matrix ι ι R) :
    transvection a b s * w = w.updateRow a (w a + s • w b) := by
  ext k l
  by_cases hk : k = a
  · subst hk
    simp [Matrix.updateRow_self, Matrix.transvection_mul_apply_same]
  · rw [Matrix.updateRow_ne hk]
    exact Matrix.transvection_mul_apply_of_ne (i := a) (j := b) k l hk s w

private theorem relation_row_recovers_coeff {n : ℕ} {d : Fin (r + 1) → ℕ → ℝ≥0} (hd : coefficient_level_condition n d) (i : Fin (r + 1)) (j : ℕ) :
    Ari_102.number_field_zeta_condition.norm_kronecker_eq_mul (fun k : Fin n => exi_102 n d (i, k)) j = d i j := by
  rw [← coefficient_relation_eventually_eq hd i j, Finset.sum_filter]
  rfl

private theorem witt_observable_identity (hξ : local_index_and_sum_pullback S U lam m ξ) {d : Fin (r + 1) → ℕ → ℝ≥0}
    (hd : coefficient_level_condition (m + 1) d) (hrd : ∀ (i : Fin r) (j : ℕ), d i.castSucc j ≤ d i.succ j)
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (x : witt_vector_ring p) :
    ξ Z 1 (exi_102 (m + 1) d) = ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) d) := by
  have hQ := scalar_step_induction r
    (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p) =>
      IsUnit M.det → ξ Z (M * scalar_step_matrix r x) (exi_102 (m + 1) d) = ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) d))
    (fun _ => by rw [Matrix.one_mul])
    (fun M i s ih dif_105 => by
      have eva_108 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
      have h_loc_23842 : IsUnit M.det := by
        rwa [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ eva_108, one_mul] at dif_105
      have hfr : IntegralDifferentialBasis (M * scalar_step_matrix r x) :=
        ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det
          (by rw [Matrix.det_mul, det_elementary_matrix_1, mul_one]; exact h_loc_23842)
      have hs := hξ.2.finite_polynomial_system_estimate Z (M * scalar_step_matrix r x) (exi_102 (m + 1) d) i.castSucc i.succ 0 s eva_108 int_109 hfr
        (fun j => by rw [Nat.add_zero, relation_row_recovers_coeff hd, relation_row_recovers_coeff hd]; exact hrd i j)
      rw [pow_zero, one_mul] at hs
      rw [Matrix.mul_assoc, transvection_mul_eq_update_row_1]
      exact hs.trans (ih h_loc_23842)) (-x)
  have h := hQ (by rw [det_elementary_matrix_1]; exact isUnit_one)
  rw [matrix_family_mul, neg_add_cancel, matrix_factor_zero] at h
  exact h

private theorem residue_matrix_level_bound (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hξ : local_index_and_sum_pullback S U lam m ξ) (hc : coefficient_level_condition (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : coefficient_level_condition (m + 1) y) (hyf : ∀ (i : Fin r) (j : ℕ), y i.succ j ≤ y i.castSucc j)
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (x : witt_vector_ring p) :
    matrix_family_bilinear_form (signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => Z α ω)) (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) =
      sign_order_pairing p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) := by
  classical
  have hyr : coefficient_level_condition (m + 1) (y ∘ Fin.rev) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have h_loc_5812 : ∀ (i : Fin r) (j : ℕ), (y ∘ Fin.rev) i.castSucc j ≤ (y ∘ Fin.rev) i.succ j := by
    intro i j
    simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    exact hyf (Fin.rev i) j
  have exists_ad_nilpotent_eigenvector_of_row_pairings : signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => Z α ω) = ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) (y ∘ Fin.rev)) := by
    change com_125.Cone.homogeneous_mem_span_of_degree_gt S (m + 1) (eq_zero_of_forall_lie_eq_zero (y ∘ Fin.rev) U) (fun ω α => Z α ω) = _
    rw [simultaneous_valuation_witness_eq S hyr hU hUI int_109, ← hξ.2.base Z _ int_109]
    exact witt_observable_identity S hξ hyr h_loc_5812 int_109 x
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, witt_coordinate_uniformization S hU hUI ok hξ hyr hc int_109 x]
  unfold sign_order_pairing sign_order_distance
  have h := Equiv.sum_comp Fin.revPerm fun i => com_125.Cone.sum_100 p (m + 1) (eq_zero_of_forall_lie_eq_zero y U i) (eq_zero_of_forall_lie_eq_zero c U (Fin.rev i))
  simp only [Fin.revPerm_apply, Fin.rev_rev] at h
  exact h

theorem coefficient_level_bound (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hξ : local_index_and_sum_pullback S U lam m ξ) (hc : coefficient_level_condition (m + 1) c) (hfc : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero c U)) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : coefficient_level_condition (m + 1) y) (hfy : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U)) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (x : witt_vector_ring p) :
    matrix_family_bilinear_form (signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => Z α ω)) (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) =
      sign_order_pairing p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) := by
  by_cases hg : ∃ μ ∈ ima_100 p, Ari_102.Pri_101.recursive_weight_bound U μ ≠ 0
  · obtain ⟨μ, hμ, h_le_2658⟩ := hg
    refine residue_matrix_level_bound S hU hUI ok hξ hc hy (fun i j => ?_) int_109 x
    have h := hfy i j μ hμ
    simp only [eq_zero_of_forall_lie_eq_zero, Pi.smul_apply, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 h_le_2658)
  · push_neg at hg
    have length_condition : Ari_102.Pri_101.recursive_weight_bound U = 0 := by
      funext μ
      by_cases hμU : μ ∈ U
      · exact hg μ (hUI hμU)
      · simp [Ari_102.Pri_101.recursive_weight_bound, Set.indicator_of_notMem hμU]
    have hy0 : eq_zero_of_forall_lie_eq_zero y U = eq_zero_of_forall_lie_eq_zero (0 : Fin (r + 1) → ℕ → ℝ≥0) U := by
      funext i j
      simp [eq_zero_of_forall_lie_eq_zero, length_condition]
    rw [hy0]
    exact residue_matrix_level_bound S hU hUI ok hξ hc ⟨fun _ _ _ _ => le_rfl, fun _ _ _ => rfl⟩
      (fun _ _ => le_rfl) int_109 x

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11

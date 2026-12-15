module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.PairingResidueWeights_M05742
public import P.UniformizationRowSum_M79874

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem exists_theta_difference_matrix (S : DerivationEmbeddingInvariance D) {n r : ℕ} {a : SignOrderData r} (ha : sign_order_condition_1 n a) (hf : denominator_growth_condition p a) {s s' : ℤ}
    (hu : IsUnit (((s - s' : ℤ)) : ZMod (p ^ n))) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) :
    ∃ T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → T i j = 0) ∧
      (∀ i, IsUnit (T i i)) ∧
      theta_signed_value S n a Z s = com_125.Cone.homogeneous_mem_span_of_degree_gt S n (a ∘ Fin.rev) fun ω => T.mulVec (exists_unique_power_series_lift (s' : ZMod (p ^ n)) (Z ω)) := by
  have hu' : IsUnit ((s' : ZMod (p ^ n)) - (s : ZMod (p ^ n))) := by
    have e : (s' : ZMod (p ^ n)) - (s : ZMod (p ^ n)) = -(((s - s' : ℤ)) : ZMod (p ^ n)) := by
      push_cast; ring
    rw [e]
    exact hu.neg
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, h_arg_4325, hT₂, h_arg_9170⟩ :=
    PrimeMeasureTheory.exists_reversed_triangular_factors r (s' : ZMod (p ^ n)) (s : ZMod (p ^ n)) hu'
  have hx : siegel_uniformization_1 fun ω => C *ᵥ Z ω := witt_coefficient_submodule_membership.uniformization_mul_vec int_109 hC
  have dif_105 : IsUnit T₂.det := witt_coefficient_submodule_membership.is_unit_det_of_triangular hT₂ h_arg_9170
  haveI : Invertible T₂ := Matrix.invertibleOfIsUnitDet T₂ dif_105
  have h_loc_3384 : (T₂⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hT₂
  have hinv : T₂⁻¹ * T₂ = 1 := Matrix.nonsing_inv_mul T₂ dif_105
  have hdiag : ∀ j, IsUnit (T₂⁻¹ j j) := by
    intro j
    have e : (T₂⁻¹ * T₂) j j = 1 := by rw [hinv, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at e
    · exact isUnit_iff_exists_inv.2 ⟨_, e⟩
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [h_loc_3384 h, zero_mul]
      · rw [hT₂ h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨(T₂⁻¹).submatrix Fin.rev Fin.rev, fun i j hij => h_loc_3384 (Fin.rev_lt_rev.2 hij), fun i => hdiag _, ?_⟩
  have e1 : theta_signed_value S n a Z s = com_125.Cone.homogeneous_mem_span_of_degree_gt S n a fun ω => C *ᵥ Z ω := by
    have e : (fun ω => exists_unique_power_series_lift (s : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [exists_unique_power_series_lift, h1, Matrix.mulVec_mulVec]
    unfold theta_signed_value
    rw [e]
    exact triangular_unit_coordinate_relation S ha hf hT₁ h_arg_4325 hx
  rw [e1, witt_coefficient_submodule_membership.cone_invariant_under_reversal S ha hx]
  congr 1
  funext ω i
  have hy : ∀ k, exists_unique_power_series_lift (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) = (T₂ *ᵥ (C *ᵥ Z ω)) k := by
    intro k
    have e : exists_unique_power_series_lift (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) =
        ((scalar_step_matrix r (s' : ZMod (p ^ n))).submatrix Fin.rev id *ᵥ Z ω) k := rfl
    rw [e, h2, Matrix.mulVec_mulVec]
  calc ((C *ᵥ Z ω) ∘ Fin.rev) i = ((T₂⁻¹ * T₂) *ᵥ (C *ᵥ Z ω)) (Fin.rev i) := by
        rw [hinv, Matrix.one_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * (T₂ *ᵥ (C *ᵥ Z ω)) k := by
        rw [← Matrix.mulVec_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * exists_unique_power_series_lift (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) := by
        simp only [hy]
    _ = ∑ j, T₂⁻¹ (Fin.rev i) (Fin.rev j) * exists_unique_power_series_lift (s' : ZMod (p ^ n)) (Z ω) j := by
        rw [← Equiv.sum_comp Fin.revPerm]
        simp only [Fin.revPerm_apply, Fin.rev_rev]
    _ = ((T₂⁻¹).submatrix Fin.rev Fin.rev *ᵥ exists_unique_power_series_lift (s' : ZMod (p ^ n)) (Z ω)) i := rfl

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds

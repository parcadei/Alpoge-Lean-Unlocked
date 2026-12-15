import P.NatDegreePlanePolynomial_M26656

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {k d : ℕ} {κ : ℂ}

theorem monic_scale_eq_scale_roots (κ : ℂ) (u : GaloisEquivariantPlaneData k d) : monic_of_monic_specializations (u.eval_weighted_homogeneous_scale κ).2 = (monic_of_monic_specializations u.2).scaleRoots (κ ^ k) := by
  ext n
  rw [coeff_scaleRoots, nat_degree_monic_specialization]
  simp only [monic_of_monic_specializations, GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, add_mul, Finset.sum_mul]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, pow_mul, mul_comm]
  · simp

theorem weighted_scale_eval (κ : ℂ) (u : GaloisEquivariantPlaneData k d) (T : ℂ) (hk : 0 < k) :
    (u.eval_weighted_homogeneous_scale κ).F (κ ^ k * T) = (u.F T).scaleRoots (κ ^ (k + 1)) := by
  ext n
  rw [coeff_scaleRoots, nat_degree_plane_polynomial_1 hk]
  simp only [GaloisEquivariantPlaneData.F, GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    add_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun p _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, Nat.sub_zero]
    ring
  · simp
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.2.le
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := Nat.exists_eq_add_of_le p.1.2.2.le
    have hsub : k - p.1.2 = e' := by omega
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (k + 1) * e' = e + k * p.1.1 := by nlinarith
    rw [h, hsub, Nat.sub_eq_of_eq_add' he, ← pow_mul, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    ring
  · simp

theorem scale_roots_separable_iff {p : ℂ[X]} {c : ℂ} (hc : c ≠ 0) : (p.scaleRoots c).Separable ↔ p.Separable := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_scaleRoots]
  · rw [← nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
      ← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp c) (IsAlgClosed.splits _), roots_scaleRoots p hc.isUnit,
      Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hc)]

private theorem component_card_punctured_ball_scale (hκ : κ ≠ 0) (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) (β : ℂ) (r : ℝ) :
    Nat.card (ConnectedComponents ((u.eval_weighted_homogeneous_scale κ).has_100 (ball (κ ^ k * β) (‖κ ^ k‖ * r) \ {κ ^ k * β}))) =
      Nat.card (ConnectedComponents (u.has_100 (ball β r \ {β}))) := by
  have hk₁ := pow_ne_zero k hκ
  have hk₂ := pow_ne_zero (k + 1) hκ
  have e : u.has_100 (ball β r \ {β}) ≃ₜ (u.eval_weighted_homogeneous_scale κ).has_100 (ball (κ ^ k * β) (‖κ ^ k‖ * r) \ {κ ^ k * β}) := by
    refine ((Homeomorph.mulLeft₀ _ hk₁).prodCongr (Homeomorph.mulLeft₀ _ hk₂)).subtype fun z => ?_
    change _ ∧ _ ∧ _ ↔ (κ ^ k * z.1 ∈ _) ∧ ((u.eval_weighted_homogeneous_scale κ).F (κ ^ k * z.1)).Separable ∧
      ((u.eval_weighted_homogeneous_scale κ).F (κ ^ k * z.1)).IsRoot (κ ^ (k + 1) * z.2)
    rw [weighted_scale_eval κ u _ hk, scale_roots_separable_iff hk₂, IsRoot.def, IsRoot.def, scaleRoots_eval_mul,
      mul_eq_zero_iff_left (pow_ne_zero _ hk₂)]
    simp only [Set.mem_sdiff, mem_ball, mem_singleton_iff, dist_eq_norm, ← mul_sub, norm_mul,
      mul_lt_mul_iff_right₀ (norm_pos_iff.2 hk₁), mul_right_inj' hk₁]
  refine (Nat.card_congr (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => ?_).toEquiv).symm
  exact e.isConnected_preimage.2 isConnected_singleton

theorem analytic_order_scale_iff_1 (hκ : κ ≠ 0) (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) (β : ℂ) (n : ℕ) :
    (u.eval_weighted_homogeneous_scale κ).analytic_order_condition_2 (κ ^ k * β) n ↔ u.analytic_order_condition_2 β n := by
  have hc : 0 < ‖κ ^ k‖ := norm_pos_iff.2 (pow_ne_zero k hκ)
  refine ⟨fun h => (eventually_nhdsGT_zero_mul_left hc h).mono fun r hr => ?_,
    fun h => (eventually_nhdsGT_zero_mul_left (inv_pos.2 hc) h).mono fun r hr => ?_⟩
  · rw [← component_card_punctured_ball_scale hκ hk, hr]
  · rw [← component_card_punctured_ball_scale hκ hk, mul_inv_cancel_left₀ hc.ne'] at hr
    exact hr

theorem related_matrix_images_scale_iff_1 (hκ : κ ≠ 0) (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) : (u.eval_weighted_homogeneous_scale κ).RelatedMatrixImages ↔ u.RelatedMatrixImages := by
  have hk' := pow_ne_zero k hκ
  refine (mul_left_surjective₀ hk').forall.trans (forall_congr' fun β => exists_congr fun n => ?_)
  rw [analytic_order_scale_iff_1 hκ hk, monic_scale_eq_scale_roots, rootMultiplicity_scaleRoots _ hk'.isUnit.isRegular.left]

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts

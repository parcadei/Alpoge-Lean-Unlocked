import P.DisjointIndexBlocks_M18618

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

namespace prime_ramification_condition_2

variable {p : ℕ} [Fact p.Prime]

theorem lifted_basis_row_transform {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : witt_vector_ring p) {M : Matrix σ 𝒜 (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) :
    IntegralDifferentialBasis (paired_row_transform top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IntegralDifferentialBasis at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → PrimeLocalAnalysis.padic_matrix_set_transform p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, paired_row_transform, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem map_constant_difference_operator {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ] (f : R →+* witt_vector_ring p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (weighted_incidence_operator top bot (fun _ => c) w α l)) =
      paired_row_transform top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [weighted_incidence_operator, paired_row_transform, map_add, map_sum, apply_ite f, map_mul]

end prime_ramification_condition_2

theorem existence_condition_holds : prime_ramification_of_extension := by
  intro h_loc_21951 h_arg_10365 h_loc_9872 A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ hsN hH hX hT hrep
  refine (h_loc_21951 S).mono ((h_loc_21951 S).and hrep (h_loc_9872 S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, wed_100⟩, h_arg_13876, hunit, h_loc_10644⟩
  have h_loc_17764 : IntegralDifferentialBasis (paired_row_transform top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    prime_ramification_condition_2.lifted_basis_row_transform hinj _ hfr
  have h_loc_12983 : projective_direction_relation P (weighted_incidence_operator top bot (fun _ => s) w) := by
    unfold projective_direction_relation
    rw [prime_ramification_condition_2.map_constant_difference_operator]
    exact h_loc_17764
  refine ⟨h_loc_12983, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (witt_vector_ring P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.exists_residue_specialization P).M.F := fun v => S.ξ P.1 E (paired_row_transform top bot ((N v : ℤ) : witt_vector_ring P.1) M) a with h_arg_14383
  set Y := S.ξ P.1 E (paired_row_transform top bot (P.2 s) M) a with h_arg_7064
  have hy : ∀ v, S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N v : A.Pol_101)) w) a P E = y v := fun v => by
    simp only [h_arg_14383, SubobjectIntervalQuotient.field_range_le_of_ratios_generate, prime_ramification_condition_2.map_constant_difference_operator, map_intCast, hM]
  have hY : S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) a P E = Y := by
    simp only [h_arg_7064, SubobjectIntervalQuotient.field_range_le_of_ratios_generate, prime_ramification_condition_2.map_constant_difference_operator, hM]
  have h_loc_6230 : S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [h_arg_7064, SubobjectIntervalQuotient.field_range_le_of_ratios_generate, prime_ramification_condition_2.map_constant_difference_operator, hM]
    exact cont.exists_nonsingular_derivative_matrix.smul _ _ _ _ hU h_loc_17764
  set r := g_of_lefschetz_and_symmetric_operators S a 0 with h_arg_1849
  have h_loc_24771 : isi_100 Y = r := hY ▸ ((h_arg_10365 S P _ E hP h_loc_12983 hU).metric a a).2.1
  have hny : ∀ v, isi_100 (y v) = r := fun v => hy v ▸ ((h_arg_10365 S P _ E hP (wed_100 v).1 hU).metric a a).2.1
  have form_nonneg_of_mem : isi_100 (S.ξ P.1 E M a) = r := ((h_arg_10365 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.map_105 P (z v)) (y v) ≤ e := fun v => hy v ▸ (wed_100 v).2 E hE
  have h_inj_110 : Function.Injective fun v => residue_point_over_closure (N v : ZMod P.1) := ResidueIntegration_1.injective_of_injective_mod.comp h_arg_13876
  have exists_eval_growth_lipschitz := (interpolate_dist_and_size_le (A.exists_residue_specialization P).mass P.1 h_inj_110 (fun v => A.map_105 P (z v)) y (witt_to_projective_point (P.2 s))).1
  have norm_le_of_local_bound := (interpolate_dist_and_size_le (A.exists_residue_specialization P).mass P.1 h_inj_110 y y (witt_to_projective_point (P.2 s))).2
  set h := perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) y (witt_to_projective_point (P.2 s)) with hh
  have h_loc_11649 := cont.has_100 E M a top bot k N y (P.2 s) hU hfr hinj hint h_arg_13876 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (paired_row_transform top bot (N v : witt_vector_ring P.1) M) a) = 0 := fun v => dist_self _
  simp only [hd, sub_zero, form_nonneg_of_mem, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_loc_11649
  have hip : k * r ^ 2 - μ ≤ matrix_family_bilinear_form h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h_loc_6109 : isi_100 h ≤ k * r := norm_le_of_local_bound.trans_eq (by simp [hny])
  have h_le_8549 : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [MetricCone.dist_sq_eq_symm_integral, MetricCone.gauss_valuation_smul, MetricCone.matrix_family_bilinear_form_smul_right, h_loc_24771, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (matrix_norm_nonneg h) h_loc_6109 2
    nlinarith
  have hsum : ∑ v, dist (A.map_105 P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [h_loc_6230]
  calc dist (A.map_105 P (C.exi_113 s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.map_105 P (C.exi_113 s)) (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (z v))
          (witt_to_projective_point (P.2 s))) +
        dist (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (z v)) (witt_to_projective_point (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

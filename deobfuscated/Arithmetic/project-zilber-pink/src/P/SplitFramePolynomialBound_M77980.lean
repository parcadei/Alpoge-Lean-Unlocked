import P.PeriodUniformization_M31849
import P.ExistsBoundedRadicalCertificate_M55802
import P.HomIntertwinesAd_M13423
import P.OneMatrixAction_M12715

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.preserves_invariant_tensors
open Matrix Finset
open L (SurjectiveParabolicLieEndomorphism affine_map_intertwines)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings)
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over)
open scoped Matrix.Norms.Frobenius

theorem parabolic_lie_automorphism_pow {n : ℕ} {L : IntegralLieBracket n} {R : Type} [CommRing R] {g : transform_compatible n R} (h : SurjectiveParabolicLieEndomorphism L g) (j : ℕ) : SurjectiveParabolicLieEndomorphism L (g ^ j) := by
  induction j with
  | zero => exact fun x => by simp
  | succ j i => rw [pow_succ]; exact i.mul h
theorem split_frame_polynomial_bound (D : IsHypersurfacePresentation) {E : transform_compatible D.n ℤ} {a₀ : complex_coordinate_condition D.n ℚ} (h : (Int.castRingHom ℚ).mapMatrix E = ad D.L ℚ a₀) :
    ∃ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = ((scaled_mul_mem_filtration D.L ℤ).det : ℚ) • a₀ := by
  have k : scaled_mul_mem_filtration D.L ℚ = (Int.castRingHom ℚ).mapMatrix (scaled_mul_mem_filtration D.L ℤ) := rfl
  have b : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun i => (D.L.c i * E).trace) = scaled_mul_mem_filtration D.L ℚ *ᵥ a₀ := funext fun i => by
    have := L.dot_killing_mul_vec_eq_trace_2 (L := D.L) (Pi.single i 1) a₀
    rw [single_one_dotProduct, ← h, show ad D.L ℚ (Pi.single i 1) = (Int.castRingHom ℚ).mapMatrix (D.L.c i) from
      (Fintype.linearCombination_apply_single ℚ _ i 1).trans (one_smul _ _), ← map_mul] at this
    exact (AddMonoidHom.map_trace (Int.castRingHom ℚ) _).trans this.symm
  refine ⟨(scaled_mul_mem_filtration D.L ℤ).adjugate *ᵥ fun i => (D.L.c i * E).trace, (funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i).trans ?_⟩
  change (Int.castRingHom ℚ).mapMatrix _ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ = _
  rw [b, mulVec_mulVec, k, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]

theorem analytic_exp_bound : polynomial_method_hypothesis_1 := by
  intro n
  obtain ⟨w, wei_121, tez_100, hw⟩ := integral_log_derivative_matrix n
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s : ℕ, (s : ℝ) = ∑ k ∈ range (n + 1), |(w k : ℝ)| :=
    ⟨∑ k ∈ range (n + 1), (w k).natAbs, by simp [Nat.cast_natAbs]⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K : ℝ) = 6 * m ^ 2 * m * (s ^ 2 + 1) := ⟨6 * m ^ 2 * m * (s ^ 2 + 1), by push_cast; rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℝ) = (1 + 6 * m ^ 2) ^ n * n := ⟨(1 + 6 * m ^ 2) ^ n * n, by push_cast; rfl⟩
  refine ⟨(3 + (K + B)) * 2, fun D nn y hy g h => ?_⟩
  have exi_136 : (D.n : ℝ) + 1 ≤ m := by rw [hm]; exact_mod_cast Nat.succ_le_succ nn
  have m1 : (1 : ℝ) ≤ m := le_trans (le_add_of_nonneg_left D.n.cast_nonneg) exi_136
  have p : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨φ, tr, adj, nil⟩ := exists_scaled_comparison_maps (P := -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y)) p.2
  have tt := L.intertwiner_mul_self p.1
  have a1 : ∀ v, φ (-ad D.L ℝ (affine_map_intertwines D.L y *ᵥ v)) = (φ (ad D.L ℝ v))ᵀ := fun v => adj _ _ (by
    rw [(L.parabolic_lie_automorphism_affine p.1).adjoint_matrix_eq tt, neg_mul_neg, mul_neg, ← mul_assoc _ (scaled_mul_mem_filtration _ _), L.transpose_ad_mul_eq_neg_mul_ad, neg_mul, neg_neg, mul_assoc, ← mul_assoc (affine_map_intertwines _ _),
      ← mul_assoc (affine_map_intertwines _ _), tt, one_mul, mul_assoc])
  have a2 : ∀ v, quadratic_forms_eq_sum_embeddings D y v = ‖φ (ad D.L ℝ v)‖ ^ 2 := fun v => by
    rw [exists_bounded_radical_certificate, ← a1, ← map_mul, tr, mul_neg, trace_neg, ← L.dot_killing_mul_vec_eq_trace_2, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
  have a3 : ∀ G G', SurjectiveParabolicLieEndomorphism D.L G → G * G' = 1 → φ (affine_map_intertwines D.L y * G' * affine_map_intertwines D.L y) = (φ G)ᵀ := fun G G' a e => adj _ _ (by
    have := congrArg (· * G') (a.scaled_mul_mem_filtration e)
    simp only [mul_assoc _ G, e, mul_one] at this
    rw [mul_neg, ← mul_assoc Gᵀ, this, neg_mul, mul_assoc, ← mul_assoc (affine_map_intertwines _ _), ← mul_assoc (affine_map_intertwines _ _), tt, one_mul, mul_assoc])
  have exists_uniform_adjoint_residual_bound : ∀ g : growth_subalgebra D.n, bifiltration_and_deriv_compatibility_of_over g.1 * bifiltration_and_deriv_compatibility_of_over g⁻¹.1 = 1 := fun g => (L.matrix_transform_mul_1 _ _).symm.trans ((congrArg exists_positive_trace_ratio g.mul_inv).trans L.trace_ratio_one)
  have hG : SurjectiveParabolicLieEndomorphism D.L (bifiltration_and_deriv_compatibility_of_over g.1) := L.hom_intertwines_ad h
  rw [a2]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ‖φ (ad D.L ℝ (aeval_eq_zero_iff_of_prime_relation g.1 y - y))‖ := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ norm_nonneg _
  have gp : ε ≤ 1 → ‖φ (bifiltration_and_deriv_compatibility_of_over g.1) * (φ (bifiltration_and_deriv_compatibility_of_over g.1))ᵀ - 1‖ ≤ 6 * m ^ 2 * ε := by
    have exists_rational_intertwiner_of_weight_vanishing : ∀ x, φ (affine_map_intertwines D.L x) = 1 + (2 : ℝ) • φ (ad D.L ℝ x) ^ 2 := fun x => by rw [affine_map_intertwines, map_add, map_one, map_smul, map_pow]
    rw [hε]
    refine field_tower_derivation_property_of_uniformity exi_136 (J := φ (ad D.L ℝ y)) (by rw [← a1, L.affine_matrix_mul_vec_self, map_neg]) (exists_rational_intertwiner_of_weight_vanishing y) (by rw [← map_mul, tt, map_one]) ?_
    rw [← map_add, ← L.ad_add_3, add_sub_cancel, ← exists_rational_intertwiner_of_weight_vanishing, ← a3 _ _ hG (exists_uniform_adjoint_residual_bound g), ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, ← hG.affine_map_intertwines (exists_uniform_adjoint_residual_bound g)]
    rfl
  rw [← hε]
  refine ⟨fun e j bound_succ_of_transfer => ?_, fun Z ⟨γ, l, e⟩ cont_diff_at_smul_fderiv_apply => ?_⟩
  · have e1 : ε ≤ 1 := by nlinarith
    have e2 : bifiltration_and_deriv_compatibility_of_over (g ^ j).1 = bifiltration_and_deriv_compatibility_of_over g.1 ^ j := (congrArg bifiltration_and_deriv_compatibility_of_over (Units.val_pow_eq_pow_val _ _)).trans (map_pow (Rat.castHom ℝ).mapMatrix _ _)
    have := norm_pow_sq_le_of_near_orthogonal ((gp e1).trans (mul_le_of_le_one_right (by positivity) e1)) j
    rw [← map_pow, ← e2, exists_bounded_radical_certificate, ← a3 _ _ (e2 ▸ parabolic_lie_automorphism_pow hG j) (exists_uniform_adjoint_residual_bound _), ← map_mul, tr, trace_mul_comm] at this
    refine this.trans (le_trans (b := (B : ℝ)) ?_ (Nat.cast_le.2 (show B ≤ (3 + (K + B)) * 2 by omega)))
    rw [hB]
    exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) bound_succ_of_transfer) (by exact_mod_cast nn) (by positivity) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (scaled_mul_mem_filtration D.L ℤ).det.natAbs := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ Nat.cast_nonneg _
  have ScaledDerivationConditions : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Z + d + 2 := ⟨_, rfl⟩
  rw [← hd, ← hY, pow_mul, ← mul_pow, sq_lt_one_iff₀ (by rw [hY]; positivity), pow_add, mul_assoc] at cont_diff_at_smul_fderiv_apply
  have shifted_commutator_sandwich_eq_zero : Y ^ 3 * (K * ε) < 1 := by
    refine lt_of_le_of_lt ?_ cont_diff_at_smul_fderiv_apply
    have : (K : ℝ) ≤ Y ^ (K + B) := le_trans (b := 2 ^ (K + B)) (by exact_mod_cast (Nat.le_add_right K B).trans Nat.lt_two_pow_self.le)
      (pow_le_pow_left₀ two_pos.le (by linarith) _)
    have : 0 ≤ Y := by linarith
    gcongr
  obtain ⟨η, hη⟩ : ∃ η, η = 6 * m ^ 2 * ε := ⟨_, rfl⟩
  rw [hK, show 6 * m ^ 2 * m * (s ^ 2 + 1) * ε = (s ^ 2 + 1) * (η * m) by rw [hη]; ring] at shifted_commutator_sandwich_eq_zero
  have eta_pos : ε ≤ η := hη ▸ le_mul_of_one_le_left ε0 (by nlinarith)
  have h_le_2666 : η ≤ η * m := le_mul_of_one_le_right (ε0.trans eta_pos) m1
  have h_le_4011 : 0 ≤ η * m := (ε0.trans eta_pos).trans h_le_2666
  have h_le_4886 : η * m ≤ 1 := ((le_mul_of_one_le_left h_le_4011 (by nlinarith [sq_nonneg (s : ℝ)])).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))).trans shifted_commutator_sandwich_eq_zero.le
  replace gp := hη ▸ gp (by linarith)
  choose T hT using (((L.canonical_heights D 3).1 γ).1 l).2
  have e0 : γ.1 = 1 + 3 • of T := Matrix.ext fun i j => (eq_add_of_sub_eq' (hT i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
  obtain ⟨N, hN⟩ : ∃ N, N = (Int.castRingHom ℚ).mapMatrix (3 • of T) := ⟨_, rfl⟩
  have e1 : g.1 = 1 + N := by rw [← e, hN, ← map_one (Int.castRingHom ℚ).mapMatrix, ← map_add, ← e0]; rfl
  have e2 : φ (bifiltration_and_deriv_compatibility_of_over g.1) = 1 + φ (bifiltration_and_deriv_compatibility_of_over N) := by
    rw [← map_one φ, ← map_add, e1]; exact congrArg φ ((map_add (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg (· + _) (map_one _)))
  have n1 : IsNilpotent N := hN ▸ ((nil _ (small (gp.trans (h_le_2666.trans h_le_4886)) (e2.trans (congrArg _ ((congrArg φ (Matrix.ext fun i j => by
    simp [hN, bifiltration_and_deriv_compatibility_of_over])).trans (map_smul _ _ _)))))).smul 3).map _
  have power_growth_estimate_of_le_pow := exists_right_inverse_in_group exi_136 gp e2 (isNilpotent_trace_of_isNilpotent ((n1.map (Rat.castHom ℝ).mapMatrix).map φ)).eq_zero
  have polynomial_bound_by_sixth_power := pow_eq_zero_of_le nn (nilpotent_matrix_pow_dim_eq_zero n1)
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := nilpotent_polynomial_sum (w := fun k => w k) polynomial_bound_by_sixth_power (by simp [wei_121]) (by simpa using tez_100)
  obtain ⟨a₀, ha⟩ := L.exists_ad_eq_of_derivation D.mem (hw _ (L.matrix_to_derivation_polynomial D.L ℚ) N _ polynomial_bound_by_sixth_power rfl (e1 ▸ parabolic_lie_automorphism_pow h.1))
  obtain ⟨a, complex_linear_part_basis⟩ := split_frame_polynomial_bound D (E := ∑ k ∈ range (n + 1), w k • (3 • of T) ^ k) (a₀ := a₀) (by
    simp only [map_sum, map_zsmul, map_pow, ← hN, ← ha, Int.cast_smul_eq_zsmul])
  have spe_100 := (congrArg (ad D.L ℚ) complex_linear_part_basis).trans (L.ad_smul_of_comm_ring _ _)
  rw [← ha] at spe_100
  refine ⟨a, spe_100 ▸ f1.smul _, spe_100 ▸ Submodule.smul_mem _ _ (by simpa only [Units.val_pow_eq_pow_val, e1] using map_ring_bifiltration_exp_mul_exp), ?_, fun z => ?_⟩
  · have finite_prime_condition_of_max_valuation_diff : φ (ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))) = ((scaled_mul_mem_filtration D.L ℤ).det : ℝ) • ∑ k ∈ range (n + 1), (w k : ℝ) • φ (bifiltration_and_deriv_compatibility_of_over N) ^ k := by
      rw [L.ad_rat_cast_2, spe_100]
      change φ ((Rat.castHom ℝ).mapMatrix _) = _
      simp only [Int.cast_smul_eq_zsmul, map_zsmul, map_sum, map_pow]
      rfl
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_weighted_power_sum_le (A := φ (bifiltration_and_deriv_compatibility_of_over N)) (w := fun k => w k) (by nlinarith [norm_nonneg (φ (bifiltration_and_deriv_compatibility_of_over N))]) (by simp [wei_121])
      (range (n + 1))) 2
    rw [← hs', mul_pow] at this
    rw [a2, finite_prime_condition_of_max_valuation_diff, norm_smul, mul_pow, Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← hd, ← mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul ?_ (this.trans (mul_le_mul (by linarith) power_growth_estimate_of_le_pow (sq_nonneg _) (by positivity))) (sq_nonneg _)
      (pow_nonneg (by linarith) _)) shifted_commutator_sandwich_eq_zero
    rw [pow_succ' Y]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ d0 (by linarith) _) (sq_nonneg _) (by linarith)
  · rw [z, show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (0 : complex_coordinate_condition D.n ℤ) = 0 from funext fun _ => Int.cast_zero, L.ad_zero_2] at spe_100
    have := f2 ((smul_eq_zero.1 spe_100.symm).resolve_left fun z => L.killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det _).symm.trans z))
    exact Units.ext (by rw [e1, this, add_zero, Units.val_one])
end finite_scale_index.finitary_prime_condition.preserves_invariant_tensors

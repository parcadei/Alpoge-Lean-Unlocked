module

public import P.FinitePlaceSumPermLe_M41889
public import P.NegMulErrorBound_M48366
public import P.UpInjective_M65725
public import P.LogCardBoxLeSq_M95600
public import P.LiftedCoordinateUpdate_M42605
public import P.BoundedParameterSetFamily_M69850
public import P.AnalyticBoundsLogModulus_M09855

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

theorem error_bound_two_le_three {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : 7 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_le_3817 : (7 : ℝ) ^ (14 : ℕ) ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (7 : ℝ) ≤ 10) 14).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT.1
  have h7 : (7 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    calc (7 : ℝ) = ((7 : ℝ) ^ (14 : ℕ)) ^ ((1 : ℝ) / 14) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ ((1 : ℝ) / 14) := Real.rpow_le_rpow (by positivity) h_le_3817 (by norm_num)
      _ ≤ sc.T ^ ((2 : ℝ) / 27) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hsplit : prime_power_residue_family_condition.neg_mul_error_bound sc 2 = prime_power_residue_family_condition.neg_mul_error_bound sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹ := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_neg adj_101.le, ← Real.rpow_add adj_101]
    norm_num
  have h3 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := Real.rpow_nonneg adj_101.le _
  have hpos : 0 < sc.T ^ ((2 : ℝ) / 27) := Real.rpow_pos_of_pos adj_101 _
  rw [hsplit]
  calc 7 * (prime_power_residue_family_condition.neg_mul_error_bound sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹) = prime_power_residue_family_condition.neg_mul_error_bound sc 3 * (7 / sc.T ^ ((2 : ℝ) / 27)) := by ring
    _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 * 1 := by gcongr; rw [div_le_one hpos]; exact h7
    _ = prime_power_residue_family_condition.neg_mul_error_bound sc 3 := mul_one _

theorem transform_box_combine {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {Q' q' : σ → ℕ} (b : Box Q') (c : Box q') :
    e.transform_box (combine_residue_families_1 b c) = combine_residue_families_1 (e.transform_box b) (e.transform_box c) := by
  funext α
  by_cases h : e.residue_index_condition_1 α <;> simp [endpoint_order_condition.transform_box, combine_residue_families_1, h]

theorem action_le_congr {w : com_125.FlatUltrafilterModel} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : Inv_100 w Γ}
    {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (he : ∀ b c, act b c = act' b c) : Le act' ξ y δ := by
  have h_loc_24996 : act = act' := funext fun b => funext fun c => he b c
  subst h_loc_24996
  exact h

theorem endpoint_modulus_comparison_1 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590] {e : endpoint_order_condition Pl h_arg_11590 σ}
    {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)]
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a q) (h_loc_11852 : e.AuxiliarySizeBounds a Q) (polynomial_differentiation : a ≤ 2) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hlo : 3 ≤ sc.lo)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_le_6175 : 1 ≤ Hn)
    (weight_difference_bound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (blo_104 : 4 ≤ J)
    (h_loc_12039 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_le_2286 : ∀ α, Real.log (e.skew_adjoint_of_hermitian_contraction a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {t : ℝ≥0} (ht : 1 ≤ t) (complex_evaluation_subring R' : ℕ) {st st' : σ → ℕ → ℝ → ℝ≥0} (h_loc_9413 : ∀ α, w.InvariantPairApproximation sc (Q α) (st α))
    (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q α) (st' α)) (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π)))
    (Z : Inv_100 w (Box q)) {d e₁ : ℝ}
    (hle : Le combine_residue_families_1 (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t complex_evaluation_subring fun v =>
        exi_108 (e.finite_polynomial_system_estimate (ν v)) (e.prime_system_estimate (ν v)) (Inv_100.wei_100 fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100)) Z d)
    (h_loc_19040 : SquareCornerBounds (exi_108 (e.ex a wi) (e.extended_padic_condition h_loc_11852 wi)
        (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t complex_evaluation_subring fun v =>
          exi_108 (e.finite_polynomial_system_estimate (ν v)) (e.prime_system_estimate (ν v)) (Inv_100.wei_100 fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100)))
        (box_index_data e h_loc_11852 (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)) e₁) :
    Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)
      (exists_annihilator_mod_principal 1 e.transform_box e.restrict_series_degree (square_corner_bounds_map 1 (e.box_place_color a wi) (exi_108 (e.ex a wi) (e.extended_padic_condition ha wi) Z)))
      (d + 2 * e₁ + prime_power_residue_family_condition.neg_mul_error_bound sc 3 * Real.sqrt (Fintype.card σ) + 10 / t) := by
  classical
  rcases isEmpty_or_nonempty σ with h_loc_19962 | h_loc_5199
  · have hsub : ∀ M : σ → ℕ, Subsingleton (Box M) := fun M => ⟨fun x y => funext fun α => isEmptyElim α⟩
    refine ⟨fun c => ⟨fun x y _ => @Subsingleton.elim _ (hsub _) x y,
      fun x => ⟨x, @Subsingleton.elim _ (hsub _) _ _⟩⟩, fun A X h_le_5470 => ?_⟩
    have hA : (fun o => combine_residue_families_1 (A o) (X o)) = A := funext fun o => @Subsingleton.elim _ (hsub _) _ _
    rw [hA, dist_self]
    have hd : 0 ≤ d := le_trans dist_nonneg (hle.2 (fun o => e.ex a wi (A o)) (fun o => e.ex a wi (X o))
      (FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_5470 ((Equiv.ofBijective _ (extension_bijective e h_loc_11852 wi)).prodCongr
        (Equiv.ofBijective _ (extension_bijective e ha wi)))))
    have he : 0 ≤ e₁ := le_trans dist_nonneg (h_loc_19040 A ((uniform_pair_iff (E := A) (E' := X)).1 h_le_5470).1)
    have h3 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 * Real.sqrt (Fintype.card σ) :=
      mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _) (Real.sqrt_nonneg _)
    have exc_101 : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    linarith
  · have tangent_size_one_of_height_axioms : ∀ α, q α ≤ Q α := fun α => by
      have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
      have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
      exact_mod_cast this
    have harnack_imaginary_part : 0 < a := ha.1
    have h1 := square_corner_action_bound (action_bound_of_square_error (action_le_reindex (family_le_reindex hle
      (Equiv.ofBijective _ (extension_bijective e h_loc_11852 wi))) (e.extended_padic_condition ha wi)) h_loc_19040) 1 (e.box_place_color a wi)
    have hn2 : SquareCornerBounds (add (square_corner_bounds_map 1 (e.box_place_color a wi) (exists_bounded_local_ideal_expansion : Inv_100 w (Box (e.skew_adjoint_of_hermitian_contraction a q))))
        (exi_108 (e.ex a wi) (e.extended_padic_condition ha wi) Z))
        (square_corner_bounds_map 1 (e.box_place_color a wi) (exi_108 (e.ex a wi) (e.extended_padic_condition ha wi) Z)) 0 := by
      intro X _
      simp [add, square_corner_bounds_map, exists_bounded_local_ideal_expansion, Inv_100.combine_siegel_families, zero_box_add_1, binary_sum_comm]
    have h2 := le_of_square_corner_bounds (le_add_right_1 (endpoint_residue_estimate ha h_loc_11852 polynomial_differentiation hT hσ hw hwH h_le_6175 weight_difference_bound blo_104 h_loc_12039 hQ h_loc_21966 J' h_loc_19163)
      (exi_108 (e.ex a wi) (e.extended_padic_condition ha wi) Z)) hn2
    have h4 := ResidueEnumeration.residue_box_addition_bound ha h_loc_11852 polynomial_differentiation hT hσ hQ h_loc_21966 h_le_2286 wi J' h_loc_19163 (le_comp_add h1 h2)
    have h5 := injective_fiber_map_estimate h4 h4.1 1 e.transform_box e.transform_box (fun u v => combine_residue_families_1 v u)
      (fun u => (combine_residue_coordinates_bijective (Q := e.skew_adjoint_of_hermitian_contraction a Q) u).1) (fun b c => by
        rw [FiniteResidues_2.transform_box_substitution_one, transform_box_combine])
    have abv_100 := action_bound_of_square_error h5
      (endpoint_modulus_comparison ha h_loc_11852 polynomial_differentiation hT hlo hσ hw hwH h_le_6175 weight_difference_bound blo_104 h_loc_12039 hQ h_loc_21966 J' h_loc_19163)
    have h_loc_9582 := action_le_congr (act' := combine_residue_families_1) (le_comp_add abv_100
      (endpoint_modulus_comparison_2 ha h_loc_11852 polynomial_differentiation hT hσ hw hwH h_le_6175 weight_difference_bound blo_104 h_loc_12039 hQ h_loc_21966 J' h_loc_19163 Z))
      (fun b c => substitution_neg_inverse e harnack_imaginary_part (fun π => tangent_size_one_of_height_axioms _) b c)
    have h_loc_102 := injective_fiber_map_estimate h_loc_9582 (fun c => combine_residue_coordinates_bijective c) 1 e.restrict_series_degree e.restrict_series_degree (fun u v => combine_residue_families_1 v u)
      (fun u => (combine_residue_coordinates_bijective (Q := e.skew_adjoint_of_hermitian_contraction a Q) u).1) (fun b c => restrict_degree_combine_residues e b c)
    have h_loc_5274 := action_bound_of_square_error (projective_image_relation h_loc_102 1)
      (endpoint_modulus_transfer ha h_loc_11852 polynomial_differentiation hT hσ hw hwH h_le_6175 weight_difference_bound blo_104 h_loc_12039 hQ h_loc_21966 J' h_loc_19163)
    refine family_le_mono h_loc_5274 ?_
    have h_loc_18887 := mul_le_mul_of_nonneg_right (error_bound_two_le_three hT) (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    have exc_101 : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    nlinarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

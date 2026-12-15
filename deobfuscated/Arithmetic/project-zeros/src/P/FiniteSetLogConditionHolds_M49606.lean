module
public import P.FiniteMeasureScaleBounds_M03453
public import P.TransformRootCertificateCoordinates_M48431
public import P.SmulFinsetSumCharacter_M98908
public import P.ValuationDistOfPrimeSelection_M87767
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SquareCornerBoundsWeightedProduct_M67120

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueSetDensity

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

def finite_set_log_condition_1 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q Q₂ : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → h * sc.T ^ 2 * Q₂ ≤ Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer →
    Real.log RationalGradedStabilizer ≤ US → 2 * Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_arg_10194 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
    ∀ J₂ : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q₂ ((root_enumeration_of_admissible_scale (β := β) h η k₀ x).concatenate_intervals h η),
      Le combine_residue_families_1 (change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)
        ((C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))

theorem finite_set_log_condition_holds : finite_set_log_condition_1 := by
  obtain ⟨c₁, hK1⟩ := reindex_root_certificate.finite_measure_bounds_of_scale_parameters
  obtain ⟨c₂, hK2⟩ := reindex_root_certificate.exists_finite_scale_parameters
  obtain ⟨h_loc_8047, C₅, h_loc_11136⟩ := reindex_root_certificate.valuation_dist_of_prime_selection
  refine ⟨max c₁ (max c₂ h_loc_8047), |C₅| + 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q Q₂ _ _ _ R₀ hN hR h_le_4957 hQ h_loc_492 h_loc_19705 h_le_4890 bounded_integral_weighted_coeff h_arg_11600 h_arg_811
    hY hR₁ hR₂ J J₂
  have hR1 := hR.mono (le_max_left c₁ (max c₂ h_loc_8047))
  have h_le_389 := hR.mono ((le_max_left c₂ h_loc_8047).trans (le_max_right c₁ (max c₂ h_loc_8047)))
  have h_loc_20317 := hR.mono ((le_max_right c₂ h_loc_8047).trans (le_max_right c₁ (max c₂ h_loc_8047)))
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_3914 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_nonneg (by linarith) _
  have hΘ : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.weight_coordinate_le_theta
  have h_loc_3961 : 0 ≤ (r : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) hΘ
  have hη : 0 ≤ η := hN.inv_sq_pos.le
  by_cases first_period_eq : Fintype.card (AdmissibleScale Φ β r) = 0
  · haveI : IsEmpty (AdmissibleScale Φ β r) := Fintype.card_eq_zero_iff.mp first_period_eq
    refine ⟨fun _ => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩, fun A X _ => ?_⟩
    rw [show (fun o => combine_residue_families_1 (A o) (X o)) = A from funext fun o => Subsingleton.elim _ _, dist_self]
    simp [first_period_eq]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr first_period_eq))
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) hR.env.cubic_splitting_bound
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le h_le_3732 (one_le_pow₀ pol_110)
  have h_loc_5239 : (Q₂ : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h_loc_16353) hQ
  have h_loc_13687 : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q := hY.trans (mul_le_mul_of_nonneg_left h_loc_5239 sc.tau_pos.le)
  have hS : reindex_root_certificate.rational_scale_bound β r sc h_arg_10194 US RationalGradedStabilizer Q := ⟨h_le_4957, h_loc_492, h_loc_19705, h_le_4890, h_loc_13687⟩
  obtain ⟨invariant_pair_approx, h_loc_16190⟩ := hK1 hN hR1 h_loc_492 h_loc_19705 J
  have hB := hK2 hN h_le_389 hS hR₁ hR₂ J invariant_pair_approx h_loc_16190
  have hL := fun α => h_loc_11136 hN h_loc_20317 hS hQ bounded_integral_weighted_coeff h_arg_11600 h_arg_811 hY invariant_pair_approx J₂ α
  have hc := FiniteIndexData.family_le_reindex (FiniteIndexData.action_le_reindex (FiniteIndexData.weighted_product_estimate_1 hL)
    (FiniteIndexData.uniform_fibers_of_equiv (reindex_root_certificate.scale_box_equiv_1 β r Φ Q₂))) (reindex_root_certificate.scale_box_equiv_1 β r Φ Q)
  have hc' : Le combine_residue_families_1 (FiniteIndexData.exi_108 (reindex_root_certificate.scale_box_equiv_1 β r Φ Q) (FiniteIndexData.uniform_fibers_of_equiv (reindex_root_certificate.scale_box_equiv_1 β r Φ Q))
      (Inv_100.wei_100 fun α => reindex_root_certificate.eval_sum_elim_eq_algebra_map_mul h η β r k₀ Q invariant_pair_approx α))
      (FiniteIndexData.exi_108 (reindex_root_certificate.scale_box_equiv_1 β r Φ Q₂) (FiniteIndexData.uniform_fibers_of_equiv (reindex_root_certificate.scale_box_equiv_1 β r Φ Q₂))
        (Inv_100.wei_100 fun α => Inv_100.wei_100 fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) => (J₂ (α, b.2)).toEquivariantApproximation.toInv_100)) _ := hc
  have hn1 : SquareCornerBounds (FiniteIndexData.exi_108 (reindex_root_certificate.scale_box_equiv_1 β r Φ Q) (FiniteIndexData.uniform_fibers_of_equiv (reindex_root_certificate.scale_box_equiv_1 β r Φ Q))
      (Inv_100.wei_100 fun α => reindex_root_certificate.eval_sum_elim_eq_algebra_map_mul h η β r k₀ Q invariant_pair_approx α))
      (change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := fun X hX => by
    rw [dist_comm]; exact hB X hX
  have hn2 : SquareCornerBounds (FiniteIndexData.exi_108 (reindex_root_certificate.scale_box_equiv_1 β r Φ Q₂) (FiniteIndexData.uniform_fibers_of_equiv (reindex_root_certificate.scale_box_equiv_1 β r Φ Q₂))
      (Inv_100.wei_100 fun α => Inv_100.wei_100 fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) => (J₂ (α, b.2)).toEquivariantApproximation.toInv_100))
      (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100) 0 := fun X hX => by
    rw [dist_comm]
    exact Full_1.FiniteDecomposition.square_corner_bounds_weighted_product (q := fun _ : AdmissibleScale Φ β r => Q₂) (fun x => (J₂ x).toEquivariantApproximation.toInv_100) X hX
  have hfin := FiniteIndexData.le_of_square_corner_bounds (FiniteIndexData.action_bound_of_square_error hc' hn1) hn2
  refine FiniteIndexData.family_le_mono hfin ?_
  set h_loc_23174 : ℝ := C₅ * prime_power_residue_family_condition.neg_mul_error_bound sc 6 + C₅ * η * Real.sqrt (r * Θ * (coordinates_of_weight_operator β r + 1)) with h_arg_5024
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  have hMN : (Fintype.card (AdmissibleScale Φ β r) : ℝ) = (N : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    simp only [hN', Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hsum : Real.sqrt (∑ _α : Φ × Fin (r + 1), h_loc_23174 ^ 2) = Real.sqrt N * |h_loc_23174| := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hsum]
  have hu1 : (1 : ℝ) ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (coordinates_of_weight_operator β r)]))
  have hsq : Real.sqrt (r * Θ * (coordinates_of_weight_operator β r + 1)) = Real.sqrt (r * Θ) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) :=
    Real.sqrt_mul h_loc_3961 _
  have h_mem_1607 : Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) = Real.sqrt N * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    rw [hMN, Real.sqrt_mul (Nat.cast_nonneg _)]
  have form_nonneg_of_mem : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hNM : Real.sqrt N ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [h_mem_1607]; exact le_mul_of_one_le_right form_nonneg_of_mem hu1
  have ha0 : 0 ≤ Real.sqrt ((r : ℝ) * Θ) := Real.sqrt_nonneg _
  have habs : |h_loc_23174| ≤ |C₅| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 + |C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1))) := by
    have hpos : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1)) := by positivity
    have : h_loc_23174 = C₅ * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1))) := by
      rw [h_arg_5024, hsq]; ring
    rw [this, abs_mul, abs_of_nonneg hpos, mul_add]
  have f1 := mul_le_mul_of_nonneg_left habs form_nonneg_of_mem
  have f2 : Real.sqrt N * (|C₅| * prime_power_residue_family_condition.neg_mul_error_bound sc 6) ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) * (|C₅| * prime_power_residue_family_condition.neg_mul_error_bound sc 6) :=
    mul_le_mul_of_nonneg_right hNM (mul_nonneg (abs_nonneg _) h_le_3914)
  have map_ring_bifiltration_exp_mul_exp : Real.sqrt N * (|C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1)))) =
      |C₅| * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [h_mem_1607]; ring
  have lie_bracket_matrix_intertwine : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := le_mul_of_one_le_right h_le_3914 hM1
  have bracket_eq_zero_of_fixed : 0 ≤ η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by positivity
  have bracket_map_of_fixed_vector : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by positivity
  nlinarith [f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, abs_nonneg C₅]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueSetDensity

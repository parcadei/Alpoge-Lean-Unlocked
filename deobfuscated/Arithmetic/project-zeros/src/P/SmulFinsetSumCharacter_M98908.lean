module

public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.FiniteMeasureScaleBounds_M03453
public import P.TransformRootCertificateCoordinates_M48431
public import P.LatticePointZeroOne_M61340
public import P.FiniteIndexBoundsMono_M22007
public import P.SmulFinsetSumCharacter_M60441
public import P.ExistsChartForParameterFiber_M97304
public import P.InvariantPairEstimate_M07945
public import P.AdjacentNormDifferenceLe_M58997
public import P.SquareCornerBoundsWeightedProduct_M67120
public import P.ConstantSquareCornerBounds_M88703
public import P.ExistsBoundAfterMatrixMap_M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.FiniteMeasureSums

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem valuation_sub_mul_lt_of_close {Γ : Type} [Fintype Γ] {y y' y'' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e)
    (h' : SquareCornerBounds y' y'' e') : SquareCornerBounds y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem square_corner_bounds_mono_1 {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e) (he : e ≤ e') :
    SquareCornerBounds y y' e' := fun X hX => (h X hX).trans he

theorem smul_finset_sum_character {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • prime_power_fiber_scaling_finset_sum s x = prime_power_fiber_scaling_finset_sum s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact MetricCone.smul_zero_1 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [MetricCone.smul_metric_cone_box, ih]

theorem smul_family_corner_bounds {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : padic_coefficient_condition f) (G : ∀ α, Inv_100 w (Γ α)) :
    SquareCornerBounds (Inv_100.smul c (exi_108 f hf (Inv_100.wei_100 G))) (exi_108 f hf (Inv_100.wei_100 fun α => Inv_100.smul c (G α))) 0 := by
  intro X _
  show dist (c • prime_power_fiber_scaling_finset_sum Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [smul_finset_sum_character, dist_self]

theorem square_corner_bounds_affine_line {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : padic_coefficient_condition f) (z : Fin k → Inv_100 w Γ) :
    SquareCornerBounds (FiniteIndexData.has_100 hν pt t R fun v => exi_108 f hf (z v)) (exi_108 f hf (FiniteIndexData.has_100 hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.FiniteMeasureSums

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem exists_finite_scale_parameters : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 → rational_scale_bound β r sc h_arg_10194 US RationalGradedStabilizer Q →
    scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ (J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η))
      (invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer (preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      SquareCornerBounds (Inv_100.smul (scale_threshold β r : ℝ≥0) (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx)
          ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) →
        SquareCornerBounds (change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
          (FiniteIndexData.exi_108 (scale_box_equiv_1 β r Φ Q) (FiniteIndexData.uniform_fibers_of_equiv _)
            (Inv_100.wei_100 fun α => eval_sum_elim_eq_algebra_map_mul h η β r k₀ Q invariant_pair_approx α)) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  obtain ⟨relation_idempotent_presentation, h_mem_999⟩ := exists_finite_scale_bound
  refine ⟨max relation_idempotent_presentation 1, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q _ _ R₀ hN hR hS hR₀ h_arg_8060 J invariant_pair_approx blo_104
  obtain ⟨-, -, -, h_loc_1031⟩ := h_mem_999 hN (hR.mono (le_max_left relation_idempotent_presentation 1)) hS J
  have aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hR.env.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aev_102.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_2977 : (2 : ℝ) ≤ (scale_threshold β r : ℝ) := by
    have : 2 ≤ scale_threshold β r := by unfold scale_threshold; have := hN.one_le_rank; omega
    exact_mod_cast this
  have h_loc_2794 : sc.T ≤ h := by
    have h1 : sc.T ^ (max relation_idempotent_presentation 1) ≤ h := hR.env.cubic_splitting_bound
    have h2 : sc.T ≤ sc.T ^ (max relation_idempotent_presentation 1) := le_self_pow₀ pol_110 (by omega)
    linarith
  have exc_101 : 0 ≤ scale_by_seven_fifths h * scale_threshold β r := by unfold scale_by_seven_fifths; have := hN.h_pos; positivity
  have trace_bound_of_entry_bounds : ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ) = scale_by_seven_fifths h * scale_threshold β r := Real.coe_toNNReal _ exc_101
  have h_loc_10696 : sc.T ≤ ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ) := by
    rw [trace_bound_of_entry_bounds]; unfold scale_by_seven_fifths; nlinarith
  have h_lt_269 : (0 : ℝ≥0) < Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) := by
    have : (0 : ℝ) < ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ) := by linarith
    exact_mod_cast this
  set t : ℝ≥0 := Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) with h_arg_10601
  have h_le_6537 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast h_lt_269
  have hG₀ : sc.G ^ 2 ≤ (R₀ : ℝ) / t := by
    rw [le_div_iff₀ h_le_6537, trace_bound_of_entry_bounds]; nlinarith [sq_nonneg sc.G]
  have hGK : sc.G ^ 2 ≤ (ultrascale_index h β r sc : ℝ) / t := by
    rw [le_div_iff₀ h_le_6537, trace_bound_of_entry_bounds]
    have hc := Nat.le_ceil (scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2)
    have : (ultrascale_index h β r sc : ℝ) = (⌈scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2⌉₊ : ℝ) + 2 := by
      unfold ultrascale_index; push_cast; ring
    rw [this]; nlinarith
  set M : ℕ := Fintype.card (AdmissibleScale Φ β r) with h_arg_5284
  have h_loc_7959 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.step_bound
  have hK1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have h_le_2943 : Fintype.card (Φ × Fin (r + 1)) ≤ M :=
    Fintype.card_le_of_surjective Prod.fst fun a => ⟨(a, 0), rfl⟩
  have hz : ∀ (v : Fin 3) (α : Φ × Fin (r + 1)), wit_102 (Inv_100.smul ((scale_threshold β r : ℝ≥0)⁻¹)
      (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => Q) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => RationalGradedStabilizer) (2 * r : ℝ≥0) fun b => invariant_pair_approx (α, b.2))))
      ((ultrascale_index h β r sc : ℝ) / t) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    intro v α
    haveI : Nonempty Φ := ⟨α.1⟩
    have h_loc_18014 : coordinates_of_weight_operator β r + 2 * r + 1 ≤ M := by
      have e : M = Fintype.card Φ * (r + 1) * (coordinates_of_weight_operator β r + 1) := by
        rw [h_arg_5284]; simp only [AdmissibleScale, Fintype.card_prod, Fintype.card_fin]
      have h1 : 1 ≤ Fintype.card Φ := Fintype.card_pos
      have h2 : 1 ≤ coordinates_of_weight_operator β r := Nat.ceil_pos.2 (by have := hN.beta_condition; have := hN.one_le_rank; positivity)
      rw [e]
      calc coordinates_of_weight_operator β r + 2 * r + 1 ≤ (r + 1) * (coordinates_of_weight_operator β r + 1) := by
            nlinarith [Nat.le_mul_of_pos_right r h2]
        _ ≤ Fintype.card Φ * (r + 1) * (coordinates_of_weight_operator β r + 1) := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ h1
    have h_loc_14222 : ((coordinates_of_weight_operator β r : ℝ) + 2 * r + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have : ((coordinates_of_weight_operator β r : ℝ) + 2 * r + 1) ≤ (M : ℝ) := by exact_mod_cast h_loc_18014
      linarith
    have wed_100 : ∀ u : ℤ, some (projective_residue_finset v) = some u → |u| ≤ 2 := by
      intro u hu
      fin_cases v <;> simp [projective_residue_finset] at hu <;> subst hu <;> norm_num
    have h_loc_9364 : (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      have : (1 : ℝ≥0) ≤ (scale_threshold β r : ℝ≥0) := by
        have : (2 : ℝ≥0) ≤ (scale_threshold β r : ℝ≥0) := by exact_mod_cast h_le_2977
        exact le_trans (by norm_num) this
      exact_mod_cast inv_le_one_of_one_le₀ this
    have hρ : (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (coordinates_of_weight_operator β r : ℕ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      push_cast at h_loc_9364 ⊢
      linarith
    have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
      have hs := hS.2.2.2.2
      have h_mem_2499 : 0 ≤ sc.τ * Q := mul_nonneg sc.tau_pos.le (Nat.cast_nonneg _)
      rcases le_or_gt 0 (10 * sc.Y ^ sc.n) with ha | ha
      · nlinarith
      · nlinarith
    have h_loc_969 : (Q : ℝ) ≤ RationalGradedStabilizer := by
      have hs := hS.1
      have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ coordinates_of_weight_operator β r := one_le_pow₀ (by norm_num)
      have h5 : (1 : ℝ) ≤ (coordinates_of_weight_operator β r + 1 : ℝ) := by linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ _)]
      have abv_100 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
      have h7 : (1 : ℝ) ≤ (4 : ℝ) ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h5) abv_100
      nlinarith
    have exh_100 : Real.log RationalGradedStabilizer + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
      have := Real.log_le_log h_lt_421 h_loc_969
      linarith [hS.2.2.2.1]
    have hnm : (Fintype.card (Unit × Fin (coordinates_of_weight_operator β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
      have : (0 : ℝ) ≤ 2 * r := by positivity
      linarith
    exact CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono
      (complex_period_condition.invariant_pair_estimate (Q := fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => RationalGradedStabilizer)
        (Q' := fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => Q) aev_102 (some (projective_residue_finset v)) wed_100 (2 * r : ℝ≥0)
        ((scale_threshold β r : ℝ≥0)⁻¹) hρ (fun b => invariant_pair_approx (α, b.2)) (fun _ => hQ') (fun _ => exh_100) hnm) hGK
  have h_loc_1720 : ∀ i : Fin 3, SquareCornerBounds (change_box_modulus (Φ := Φ) (β := β) (r := r) (some (projective_residue_finset i)) Q
      (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
      (exi_108 (scale_box_equiv_1 β r Φ Q) (FiniteIndexData.uniform_fibers_of_equiv _) (Inv_100.wei_100 fun α =>
        Inv_100.smul ((scale_threshold β r : ℝ≥0)⁻¹)
          (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => Q) (some (projective_residue_finset i)) (2 * r : ℝ≥0)
            (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => RationalGradedStabilizer) (2 * r : ℝ≥0) fun b => invariant_pair_approx (α, b.2)))))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M) := by
    intro i
    have e1 := SquareCornerBounds.smul ((scale_threshold β r : ℝ≥0)⁻¹)
      (complex_period_condition.square_corner_comparison (q' := fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset i)) (2 * r : ℝ≥0) blo_104)
    have e2 := complex_period_condition.square_corner_comparison (q' := fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset i)) (2 * r : ℝ≥0)
      (Full_1.FiniteDecomposition.square_corner_bounds_weighted_product (q := fun _ : AdmissibleScale Φ β r => RationalGradedStabilizer)
        (fun x => Inv_100.smul (((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (invariant_pair_approx x).toEquivariantApproximation.toInv_100))
    have spe_100 := complex_period_condition.scale_box_transport (q := fun _ : AdmissibleScale Φ β r => RationalGradedStabilizer) (q' := fun _ : AdmissibleScale Φ β r => Q)
      (some (projective_residue_finset i)) (2 * r : ℝ≥0) (fun α => Inv_100.wei_100 fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) =>
        Inv_100.smul (((coordinates_of_weight_operator β r - (b.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (invariant_pair_approx (α, b.2)).toEquivariantApproximation.toInv_100)
    have finite_prime_condition_of_max_valuation_diff := SquareCornerBounds.smul ((scale_threshold β r : ℝ≥0)⁻¹) (FiniteMeasureSums.valuation_sub_mul_lt_of_close e2 spe_100)
    have integral_polynomial_hypothesis_of_aux_conditions := FiniteMeasureSums.smul_family_corner_bounds ((scale_threshold β r : ℝ≥0)⁻¹) _
      (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : AdmissibleScale Φ β r => Q))
      (fun α => complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => Q) (some (projective_residue_finset i)) (2 * r : ℝ≥0)
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => RationalGradedStabilizer) (2 * r : ℝ≥0) fun b => invariant_pair_approx (α, b.2)))
    refine FiniteMeasureSums.square_corner_bounds_mono_1 (FiniteMeasureSums.valuation_sub_mul_lt_of_close (FiniteMeasureSums.valuation_sub_mul_lt_of_close e1 finite_prime_condition_of_max_valuation_diff) integral_polynomial_hypothesis_of_aux_conditions) ?_
    have h_lt_505 : (0 : ℝ) < (scale_threshold β r : ℝ) := by linarith
    push_cast
    field_simp
    simp
  have c1 := invariant_family_complexity projective_residue_finset_injective lattice_point_zero_one (by norm_num) h_lt_269
    (le_max_left R₀ (Fintype.card (Φ × Fin (r + 1)) * ultrascale_index h β r sc))
    (fun i => change_box_modulus (Φ := Φ) (β := β) (r := r) (some (projective_residue_finset i)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
    (o := 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) fun i => CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono (h_loc_1031 i) hG₀
  have c2 := SquareCornerBounds.has_100 projective_residue_finset_injective lattice_point_zero_one (by norm_num) h_lt_269
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * ultrascale_index h β r sc)) h_loc_1720
  have curve_point_vanishing_of_fiber_hypotheses := FiniteMeasureSums.square_corner_bounds_affine_line projective_residue_finset_injective (0, 1) t
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * ultrascale_index h β r sc)) (scale_box_equiv_1 β r Φ Q) (FiniteIndexData.uniform_fibers_of_equiv _)
    fun i => Inv_100.wei_100 fun α => Inv_100.smul ((scale_threshold β r : ℝ≥0)⁻¹)
      (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => Q) (some (projective_residue_finset i)) (2 * r : ℝ≥0)
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => RationalGradedStabilizer) (2 * r : ℝ≥0) fun b => invariant_pair_approx (α, b.2)))
  have integer_ring_criterion_of_saturation := SquareCornerBounds.exi_108 (FiniteIndexData.uniform_fibers_of_equiv (scale_box_equiv_1 β r Φ Q))
    (invariant_family_product_bound projective_residue_finset_injective lattice_point_zero_one (by norm_num) h_lt_269
      (le_max_right R₀ (Fintype.card (Φ × Fin (r + 1)) * ultrascale_index h β r sc)) _ hz)
  refine FiniteMeasureSums.square_corner_bounds_mono_1
    (FiniteMeasureSums.valuation_sub_mul_lt_of_close c1 (FiniteMeasureSums.valuation_sub_mul_lt_of_close c2 (FiniteMeasureSums.valuation_sub_mul_lt_of_close curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation))) ?_
  obtain ⟨auxiliary_height_bound, evr_100, -, -, -, -⟩ := complex_period_condition.PrimeConfiguration.neg_mul_error_comparison aev_102
  have h_loc_2938 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    rw [complex_period_condition.PrimeConfiguration.neg_mul_error_bound_eq, complex_period_condition.PrimeConfiguration.neg_mul_error_bound_eq]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_1666 : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    rw [complex_period_condition.PrimeConfiguration.neg_mul_error_bound_eq, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by rw [complex_period_condition.PrimeConfiguration.neg_mul_error_bound_eq]; exact Real.rpow_nonneg (by linarith) _
  have exists_strip_exp_power : 1 / (t : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le adj_101 h_loc_10696
  set K := sc.T ^ (1 / 1000 : ℝ) with h_loc_10744
  have hsq : Real.sqrt M ≤ K := by
    have hs0 := Real.sqrt_nonneg (M : ℝ)
    have det_eq_weight_two_minor := Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    nlinarith
  have hB : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ K := by
    have : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ M := by exact_mod_cast h_le_2943
    linarith
  have hB0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have h_le_5355 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ K * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    have := mul_le_mul_of_nonneg_right hK1 h_le_2983
    linarith
  have shifted_commutator_sandwich_eq_zero : prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200 :=
    calc prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * K := mul_le_mul h_loc_2938 hsq (Real.sqrt_nonneg _) h_le_2983
      _ = K * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := mul_comm _ _
      _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200 := auxiliary_height_bound
  have mul_106 : 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ 2 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200) := by
    have h1 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * K := mul_le_mul_of_nonneg_left hB h_le_2983
    have h2 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * K = K * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := mul_comm _ _
    have h3 : 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Fintype.card (Φ × Fin (r + 1)) =
        2 * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ 22 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200) := by
    have h1 : 1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * K :=
      mul_le_mul (exists_strip_exp_power.trans h_le_1666) hB hB0 h_le_2983
    have h2 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * K = K * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := mul_comm _ _
    have h3 : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) =
        22 * (1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have scaled_product_le_scaled_sq : 4 * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ≤ 8 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200) := by linarith
  have connected_invariant_open_comparison : 4 / (t : ℝ) + 2 / (t : ℝ) ≤ 6 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200) := by
    have h3 : 4 / (t : ℝ) + 2 / (t : ℝ) = 6 * (1 / (t : ℝ)) := by ring
    rw [h3]
    linarith
  have hfin : 4 * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) + (4 / (t : ℝ) + 2 / (t : ℝ)) + prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M +
      2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Fintype.card (Φ × Fin (r + 1)) + 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤
      prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    linarith
  refine le_trans (le_of_eq ?_) hfin
  ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

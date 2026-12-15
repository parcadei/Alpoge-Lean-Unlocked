module

public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.FiniteMeasureScaleBounds_M03453
import P.ScaleParameterLowerBounds_M69197
import P.ScaleWeightBound_M71348
import P.PrimeMeasureLiftBound_M72663
import P.PairingResidueWeights_M05742
import P.UniformizationRowSum_M79874
import P.NonnegativeFamilyBoundSmul_M33010
import P.ConcatenateIntervalsBound_M72443
import P.UniformizationRowSum_M01645
import P.InvFunApplyProjectiveLift_M51185
import P.FinsetSumCharacterCongr_M94857
import P.MatrixFamilyPairingComm_M10674
import P.PrimePowerLiftConditionReindex_M74183
import P.ObservableRelationPrimePowerZeroOne_M31879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

private theorem nonnegative_family_of_degree_le {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound m b) (hmn : m ≤ n) :
    com_125.nonnegative_function_family_bound n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

private def unit_fin_function_equiv (q m : ℕ) : (Unit × Fin (m + 1) → ZMod q) ≃ (Fin (m + 1) → ZMod q) where
  toFun x l := x ((), l)
  invFun y u := y u.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem exists_fiber_coordinate (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : marked_geometric_fiber, s.exists_multiple_of_eigenvalue_mem p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]⟩

private theorem marked_fiber_images_ne {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some x) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem projective_residue_fiber {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (projective_residue_finset v)) := by
  intro a b hab
  have eval2_smul_of_is_homogeneous : ∀ a b : Fin 3, |projective_residue_finset b - projective_residue_finset a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, projective_residue_finset b - projective_residue_finset a = 0 → a = b := by decide
  by_contra eva_108
  exact marked_fiber_images_ne hp (fun h => eva_108 (hinj a b h)) (eval2_smul_of_is_homogeneous a b) hab

private theorem marked_fiber_observable_apply {w : com_125.FlatUltrafilterModel} {m n : ℕ} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (a : Unit → SignOrderData m)
    (E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) (v : marked_geometric_fiber) :
    complex_period_condition.marked_fiber_observable (w := w) P n a E v = optional_residue_weight (w.sys P hP) n (a ()) (fun o l => E o ((), l)) v := by
  unfold complex_period_condition.marked_fiber_observable
  rw [dif_pos hP, Finset.univ_unique]
  exact finset_sum_character_singleton _ _

private theorem transform_root_certificate_coordinates {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    complex_period_condition.sign_order_of_weights (2 * r : ℝ≥0) (fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) => preserves_sum_symplectic_forms h η β r k₀ i (b.2 : ℕ)) () =
      DiscreteScaleBounds.sign_order_of_bounds (coordinates_of_weight_operator β r) ((transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η)
        ((coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η) := by
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((coordinates_of_weight_operator β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [complex_period_condition.sign_order_of_weights, preserves_sum_symplectic_forms, root_certificate_at, RootEnumerationCertificate.concatenate_intervals, DiscreteScaleBounds.sign_order_of_bounds, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem uniform_residue_section_estimate {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n m : ℕ} {a : SignOrderData m} (ha : sign_order_condition_1 n a) (g : residue_coordinate_space) {E : characteristic_locus → Fin (m + 1) → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 E) (u : marked_geometric_fiber) : g • optional_residue_weight S n a E u = optional_residue_weight S n a (prime_power_lift_condition_reindex g E) u := by
  cases u with
  | none => exact (com_125.Cone.equivariant_of_nonnegative_bounds S (fun i => ha _)).eqv g E hE
  | some v => exact (com_125.Cone.equivariant_of_nonnegative_bounds S ha).eqv g _ (witt_coefficient_submodule_membership.uniformization_int_smul hE _)

theorem measure_scale_bounds_of_parameters : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      observable_family_close (prime_power_residue_family_condition.neg_mul_error_bound sc 1) (residue_weight_element h η β r k₀ w sc.n i P)
              (fun E => (((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ •
                complex_period_condition.marked_fiber_observable (w := w) P sc.n (fun _ : Unit => weight_sign_order h η β r k₀ i) E (some 0)) ∧
        observable_family_close (prime_power_residue_family_condition.neg_mul_error_bound sc 1) (residue_weight_element h η β r k₀ w sc.n i P)
          (fun E => complex_period_condition.marked_fiber_observable (w := w) P sc.n (fun _ : Unit => fun _ => induction_majorant h η r k₀) E (some 0)) ∧
        Eqv (residue_weight_element h η β r k₀ w sc.n i P) ∧
        (∀ E, siegel_uniformization_1 E → bou_100 E (residue_weight_element h η β r k₀ w sc.n i P E)) := by
  classical
  obtain ⟨c, hc⟩ := UniformWeightBounds.scale_parameter_lower_bounds
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U h_arg_10194 US zc hN h_le_8075 P hP i
  obtain ⟨h_le_3419, h_loc_1238, h_loc_18809, h_loc_13194, hlo_101⟩ := hc hN h_le_8075 P hP
  have h_le_1176 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := h_le_8075.r_le
  obtain ⟨L, h_le_3234, -, h_le_986, h_ne_zero_1086, hLc, h_le_2504, h_loc_6215, h_le_4603, h_loc_10337, hc₀, h_le_995⟩ :=
    scale_window_subset hN (p := (P : ℕ)) (n := sc.n) h_le_3419 h_loc_1238 hrn le_rfl h_loc_18809 i
  have h_le_5827 : 1 ≤ scale_threshold β r := by unfold scale_threshold; have := hN.one_le_rank; omega
  have hρ : (0 : ℝ) < (scale_threshold β r : ℝ) := by exact_mod_cast h_le_5827
  have h_loc_11090 : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; have := hN.h_pos; positivity
  have coefficient_norm_4 : L.a = mem_103 h β r * ((scale_threshold β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, mem_103,
      Real.coe_toNNReal _ (mul_nonneg h_loc_11090.le hρ.le), h_le_3234]
    field_simp
  have h_loc_12196 : ((3 : ℕ) : ℝ≥0) * mem_103 h β r ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    unfold mem_103
    exact (Real.toNNReal_pos.2 (mul_pos h_loc_11090 hρ)).ne'
  let N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v))
  let ℓ : OnePoint (ZMod (P : ℕ)) → marked_geometric_fiber := fun u =>
    if hu : ∃ v : Fin 3, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v)) = u then some (projective_residue_finset hu.choose)
    else (exists_fiber_coordinate (P : ℕ) u).choose
  have hℓ : ∀ u, (ℓ u).exists_multiple_of_eigenvalue_mem (P : ℕ) = u := by
    intro u
    simp only [ℓ]
    split_ifs with hu
    · exact hu.choose_spec
    · exact (exists_fiber_coordinate (P : ℕ) u).choose_spec
  have hNcard : N.card = 3 := by
    simp only [N]
    rw [Finset.card_image_of_injective _ (projective_residue_fiber h_le_1176)]
    simp
  have h_loc_4168 : sign_order_condition_1 sc.n (DiscreteScaleBounds.sign_order_of_bounds (coordinates_of_weight_operator β r) L.b L.c) := fun l =>
    nonnegative_family_of_degree_le (DiscreteScaleBounds.ArithmeticMatrixMeasure.sign_order_family_bound L.nonnegative_family_bound_at_b L.nonnegative_family_bound_at_c l) (by rw [h_le_986]; exact hrn)
  have h_loc_8178 : sign_order_condition_1 sc.n ((L.a : ℝ≥0) • DiscreteScaleBounds.sign_order_of_bounds (coordinates_of_weight_operator β r) L.b L.c) := fun l =>
    DiscreteScaleBounds.ArithmeticMatrixMeasure.nonnegative_family_bound_smul_4 (h_loc_4168 l) L.a
  have h_loc_23014 : ∀ E : characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
      siegel_uniformization_1 fun o l => E o ((), l) :=
    fun E hE => hE.comp (Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv (unit_fin_function_equiv ((P : ℕ) ^ sc.n) (coordinates_of_weight_operator β r)))
  have hlo_133 : ∀ E : characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
      residue_weight_element h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ •
        PrimePolynomialMeasure.marked_projective_value (w.sys P h_le_1176) L (coordinates_of_weight_operator β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) (some 0) := by
    intro E hE
    have int_109 := h_loc_23014 E hE
    have exists_ad_nilpotent_eigenvector_of_row_pairings : complex_period_condition.projective_reduction_1 (P : ℕ) (0, 1) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some 0) := by
      simp [complex_period_condition.projective_reduction_1, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    unfold residue_weight_element PrimePolynomialMeasure.marked_projective_value
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹)) ?_
    refine PrimeMeasureEstimates_1.real_place_factor_congr_1 _ (fun u hu => ?_) _
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ v' : Fin 3, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v')) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v)) :=
      ⟨v, rfl⟩
    have h_ne_zero_144 : ℓ (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v))) = some (projective_residue_finset hex.choose) := dif_pos hex
    simp only [complex_period_condition.extended_residue_parameter, MetricCone.box_zero_eq_top]
    rw [dif_pos hex, h_ne_zero_144, optional_residue_weight_smul (w.sys P h_le_1176) h_loc_4168 L.a int_109, marked_fiber_observable_apply P h_le_1176, transform_root_certificate_coordinates hN.one_le_rank,
      ← h_ne_zero_1086, ← hLc, coefficient_norm_4]
  have key : ∀ transform_compatible : SignOrderData (coordinates_of_weight_operator β r), sign_order_condition_1 sc.n transform_compatible →
      (∀ l j μ, μ ∈ PrimePolynomialMeasure.real_parameter_region L.a → PrimePolynomialMeasure.sign_order_data_of_two_families (coordinates_of_weight_operator β r) L.a L.b L.c l j μ ≤ transform_compatible l j μ) →
      (∀ l j μ, μ ∉ PrimePolynomialMeasure.real_parameter_region L.a → transform_compatible l j μ = transform_compatible 0 j μ) →
      (∀ j μ, μ ∉ PrimePolynomialMeasure.real_parameter_region L.a → j < L.Gen_100 → L.c 0 μ ≠ 0 →
        3 * (L.a : ℝ) * ((2 * r : ℝ) + coordinates_of_weight_operator β r / 2) + μ * coordinates_of_weight_operator β r / 2 ≤ transform_compatible 0 j μ) →
      ∀ E E' : characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (exi_114 E E') →
        dist (residue_weight_element h η β r k₀ w sc.n i P (fun ω => E ω + E' ω) ⊞₂
            (((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ • optional_residue_weight (w.sys P h_le_1176) sc.n transform_compatible (fun o l => E' o ((), l)) (some 0))
          (residue_weight_element h η β r k₀ w sc.n i P E ⊞₂
            (((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ • optional_residue_weight (w.sys P h_le_1176) sc.n transform_compatible (fun o l => E' o ((), l)) (some 0)) ≤
          prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
    intro transform_compatible h_arg_14575 hhi hcst hei_109 E E' h_loc_108
    rw [hlo_133 _ (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (PrimeAverages.uniformization_add_left h_loc_108)), hlo_133 _ (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_108),
      ← MetricCone.smul_metric_cone_box, ← MetricCone.smul_metric_cone_box, MetricCone.dist_smul_smul, dist_comm]
    have h_loc_13196 : siegel_uniformization_1 fun ω => ((fun l => E ω ((), l)), (fun l => E' ω ((), l))) :=
      PrimeAverages.uniformization_comp h_loc_108 (Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv (unit_fin_function_equiv _ _))
        (Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv (unit_fin_function_equiv _ _))
    have h_loc_11950 := PrimePolynomialMeasure.prime_measure_lift_bound (w.sys P h_le_1176) w.exists_int_of_linear_tests sc.one_le_parameter h_le_1176 h_loc_13194 L hNcard ℓ hℓ h_loc_13196 h_le_2504 h_arg_14575 hhi hcst
      hc₀ hei_109 (some 0)
    calc _ ≤ (((((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(PrimePolynomialMeasure.prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n)) :=
          mul_le_mul_of_nonneg_left h_loc_11950 (NNReal.coe_nonneg _)
      _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := hlo_101
  have h_loc_1912 : Eqv (residue_weight_element h η β r k₀ w sc.n i P) := by
    intro g E hE
    rw [hlo_133 E hE, hlo_133 _ (hE.prime_power_lift_condition_reindex g), smul_comm g]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹)) ?_
    unfold PrimePolynomialMeasure.marked_projective_value
    rw [smul_real_place_factor]
    refine PrimeMeasureEstimates_1.real_place_factor_congr_1 _ (fun u _ => ?_) _
    simp only [MetricCone.box_zero_eq_top]
    exact uniform_residue_section_estimate (w.sys P h_le_1176) h_loc_8178 g (h_loc_23014 E hE) (ℓ u)
  have h_loc_11788 : com_125.nonnegative_function_family_bound sc.n (induction_majorant h η r k₀) := by
    unfold induction_majorant
    refine nonnegative_family_of_degree_le (RootEnumerationCertificate.concatenate_intervals_bound_1 (k₀ := k₀) (k₁ := integer_threshold η) ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩ h η) hrn
    · intro a b hab
      dsimp only
      split_ifs with hb ha
      · exact le_rfl
      · exact absurd ⟨lt_of_le_of_lt hab hb.1, hb.2⟩ ha
      · simp
      · exact le_rfl
    · split_ifs <;> simp
    · exact if_neg fun hh => absurd hh.1 (not_lt.2 hj)
    · split_ifs at hjk with hh
      · exact hh.2
      · exact absurd rfl hjk
  have hle : ∀ l j μ, weight_sign_order h η β r k₀ i l j μ ≤
      ((((3 : ℕ) : ℝ≥0) * mem_103 h β r) • fun _ : Fin (coordinates_of_weight_operator β r + 1) => induction_majorant h η r k₀) l j μ := by
    intro l j μ
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using LogRatio.prime_weight_product_formula hN i l j μ
  refine ⟨?_, ?_, h_loc_1912, fun E hE => h_loc_1912.exists_base_coordinates_of_galois_stable_line hE⟩
  · intro E E' h_loc_108
    simp only [marked_fiber_observable_apply P h_le_1176]
    exact key _ h_loc_6215 h_le_4603 h_loc_10337 h_le_995 E E' h_loc_108
  · intro E E' h_loc_108
    have hZ' := h_loc_23014 E' (FiniteMeasureModels.uniformization_right h_loc_108)
    have h_loc_11017 : complex_period_condition.marked_fiber_observable (w := w) P sc.n (fun _ : Unit => fun _ => induction_majorant h η r k₀) E' (some 0) =
        (((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ • optional_residue_weight (w.sys P h_le_1176) sc.n
          ((((3 : ℕ) : ℝ≥0) * mem_103 h β r) • fun _ : Fin (coordinates_of_weight_operator β r + 1) => induction_majorant h η r k₀)
          (fun o l => E' o ((), l)) (some 0) := by
      rw [marked_fiber_observable_apply P h_le_1176, optional_residue_weight_smul (w.sys P h_le_1176) (fun _ => h_loc_11788) _ hZ', smul_smul, inv_mul_cancel₀ h_loc_12196,
        one_smul]
    simp only [h_loc_11017]
    exact key _ (fun l => DiscreteScaleBounds.ArithmeticMatrixMeasure.nonnegative_family_bound_smul_4 h_loc_11788 _)
      (fun l j μ hμ => (h_le_4603 l j μ hμ).trans (hle l j μ)) (fun _ _ _ _ => rfl)
      (fun j μ hμ hj hc => (h_le_995 j μ hμ hj hc).trans (NNReal.coe_le_coe.2 (hle 0 j μ))) E E' h_loc_108

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

module

public import P.SmallRangeSequence_M22798
public import P.ResidueValueNeBase_M40698
public import P.SiegelUniformizationSwap_M73360
public import P.GaloisFamilyEstimate_M56282
public import P.UniformCoordinateExtensionBound_M28228
public import P.EndpointModulusEstimate_M97389
public import P.UniformizationWeightedBound_M47864
public import P.ResidueErrorComparison_M97700
public import P.ExistsUniformWeightPowerBound_M38826
public import P.ValuationConditionComp_M44757
public import P.WeightedFiberComparison_M05796
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ValuationMatrixLeSqrt_M33990
public import P.FiniteMeasureScaleBoundsTransfer_M84872
public import P.ProfileComparisonNonneg_M16642

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticFamilyMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticFamilyBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem prime_family_galois_estimate {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ} {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → galois_weight_type L)
    (hc : 1 ≤ c) (hS : ∀ k, SublatticeShiftAndTailConditions w sc c B m (S k)) (hsum : SublatticeShiftAndTailConditions w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → galois_weight_pairing_2 m (S k) (S l) = 0) (hei_103 : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (h_loc_17468 : 2 ≤ Fintype.card κ) (hq : SmallRangeSequence w sc m q)
    (hq' : SmallRangeSequence w sc m q') (hlo_172 : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : characteristic_locus → mem_of_coordinate_extension w.D q')
    (h_loc_24608 : κ → characteristic_locus → mem_of_coordinate_extension w.D q) (hU : siegel_uniformization_1 (exi_114 X fun o k => h_loc_24608 k o)) :
    ∀ P ∈ sc.ω.S, ∃ (E : κ × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n))
      (E' : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n)),
      w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n sc.τ E (fun k => w.conjugate_integer_family 1 (h_loc_24608 k)) ∧
      w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n sc.τ E' (fun _ => w.conjugate_integer_family 1 X) ∧
      dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (S i.1 i.2) (E i)) ⊞₂
          w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)))
        ((prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) =>
            w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n ((∑ k, S k) p.2) (E' p)) ⊞₂ w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o))) ≤
        sc.e * sc.T ^ 2 ∧
      |matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (S i.1 i.2) (E i))
               (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)))| ≤ sc.e * sc.T ^ 2 := by
  classical
  intro P hP
  obtain ⟨k₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hm1, hmn, g, h_loc_2635, -, -⟩ := hS k₀
  have h_loc_2631 : P ∈ w.GermExpressionBound := h_loc_2635.2.2.1.2.1 hP
  rw [RationalUltrascale.depth_index hm1 hmn]
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_le_4907 := sc.tau_pos
  have he0 := sc.ramification_index_pos
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have extension_size_le : w.extension_set_of_finset ^ 10 ≤ sc.T := h_loc_2635.2.2.2
  have hc1 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have h_le_3210 : (sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_le_8537 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by positivity) hcard 4).trans h_le_3210.le
  have val_151 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : 1 ≤ Fintype.card κ)
  have h_mem_1543 : (Fintype.card κ : ℝ) ≤ sc.T := (le_self_pow₀ val_151 (by norm_num)).trans h_le_8537
  have h_loc_9582 : 8 * (Fintype.card κ : ℝ) * Fintype.card w.D ≤ sc.T := total_degree_ge_eight hT val_151 h_le_8537 exists_normalized_moment_derivative hdc extension_size_le
  have h_loc_10425 : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / sc.T := prime_power_div_modulus_le w hc (hS k₀) hq' hP
  have h_loc_21562 : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / sc.T := prime_power_div_modulus_le w hc (hS k₀) hq hP
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one adj_101]; linarith)
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one adj_101).2 (by linarith))
    linarith [sc.tau_eq_1]
  have h_loc_24018 : sc.τ / sc.T ≤ sc.τ / 100 := div_le_div_of_nonneg_left h_le_4907.le (by norm_num) hT
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have lie_103 : 0 < ((P : ℕ) ^ m) := pow_pos P.2.pos m
  have h_loc_7281 : 2 * ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q := by
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ 1 / 100 := h_loc_21562.trans (h_loc_24018.trans (by linarith))
    rw [div_le_iff₀ tan_101] at this
    linarith
  have h_loc_15244 : ((P : ℕ) ^ m) ≤ q := by exact_mod_cast (show ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q by linarith)
  have h_loc_12520 : ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) ≤ q := Nat.mul_div_le q ((P : ℕ) ^ m)
  have h_lt_991 : q < ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) + ((P : ℕ) ^ m) := by
    have h1 := Nat.div_add_mod q ((P : ℕ) ^ m)
    have h2 := Nat.mod_lt q lie_103
    omega
  have h_loc_4821 : (q : ℝ) ≤ 2 * (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by
    have : (q : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) + (((P : ℕ) ^ m) : ℕ) := by exact_mod_cast h_lt_991
    linarith
  have h_ne_zero_463 : (0 : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by linarith
  haveI : NeZero ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) := ⟨by exact_mod_cast h_ne_zero_463.ne'⟩
  obtain ⟨h_arg_13168, hU', h_le_4758⟩ := ArithmeticFamilyChoice.uniform_coordinate_extension_bound w h_loc_15244 X h_loc_24608 hU
  have h_loc_20901 : (P : ℕ) ^ m ≤ q' := by
    have h_ne_zero_1227 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ 1 := h_loc_10425.trans (h_loc_24018.trans (by linarith))
    rw [div_le_one h_ne_zero_1227] at this
    exact_mod_cast this
  obtain ⟨E', h_loc_1873, hind, blo_104, h_loc_13119⟩ := EquivariantFieldMeasure.residue_value_ne_base w h_loc_2631 (n := m) (q := ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)))
    (q' := q') (Or.inl (Dvd.intro _ rfl)) h_loc_20901 X h_arg_13168 hU'
  have h_le_8375 : 8 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    linarith [mul_le_mul_of_nonneg_right val_151 (show (0 : ℝ) ≤ 8 * Fintype.card w.D by positivity)]
  have t1 : (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / 8 := by
    calc (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q'
        = (Fintype.card w.D : ℝ) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q') := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (sc.τ / sc.T) := mul_le_mul_of_nonneg_left h_loc_10425 (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ adj_101 (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left h_le_8375 h_le_4907.le]
  have t2 : (Fintype.card w.D : ℝ) * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ h_ne_zero_463]
    have := mul_le_mul_of_nonneg_left h_loc_4821 h_le_4907.le
    linarith
  have matrix_submodule_bound_combined : (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / 8 := by
    calc (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q
        = ((Fintype.card κ : ℝ) * Fintype.card w.D) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q) := by ring
      _ ≤ ((Fintype.card κ : ℝ) * Fintype.card w.D) * (sc.τ / sc.T) :=
          mul_le_mul_of_nonneg_left h_loc_21562 (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ adj_101 (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left h_loc_9582 h_le_4907.le]
  have h_loc_3909 : Loc (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o) :=
    Loc.comp' hU.1 (fun p k => translate_coordinates (w.is_transcendence_basis_sum_elim 1) (p.2 k) (-com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) p.1))
  have h_loc_1658 : Loc (fun o k => w.galois_translate 1 (h_arg_13168 k) (fun o' => -w.conjugate_integer_family 1 X o') o) :=
    Loc.comp' hU'.1 (fun p k => translate_coordinates (w.is_transcendence_basis_sum_elim 1) (p.2 k) (-com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) p.1))
  have h_loc_6245 : Function.Injective (fun (z : κ → mem_of_coordinate_extension w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) (k : κ) (j : w.D) => (((z k j).val : ℕ) : ZMod q)) := by
    intro z z' h
    funext k j
    have h1 := congrFun (congrFun h k) j
    simp only at h1
    apply ZMod.val_injective
    have a1 : (((z k j).val : ℕ) : ZMod q).val = (z k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le h_loc_12520)
    have a2 : (((z' k j).val : ℕ) : ZMod q).val = (z' k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le h_loc_12520)
    rw [← a1, ← a2, h1]
  have hΓ : Real.log (Fintype.card (κ → mem_of_coordinate_extension w.D q)) ≤ sc.T ^ 2 := by
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    have h1 := mul_le_mul h_mem_1543 hq.2 (by positivity) adj_101.le
    have h2 : sc.T * sc.T = sc.T ^ 2 := by ring
    linarith
  have hδ : thi_100 (fun o => (fun k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o) ≠
      fun k j => (((w.galois_translate 1 (h_arg_13168 k) (fun o' => -w.conjugate_integer_family 1 X o') o j).val : ℕ) : ZMod q)) ≤ sc.T * sc.τ := by
    refine (NumberFieldIntegration_5.endpoint_modulus_estimate_1 w h_loc_12520 X h_loc_24608 h_arg_13168 hU').trans ?_
    have integral_base_of_positive_level : (Fintype.card κ : ℝ) * Fintype.card w.D * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ Fintype.card κ * (sc.τ / 4) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left t2 (by positivity)
    have : (Fintype.card κ : ℝ) * (sc.τ / 4) ≤ sc.T * (sc.τ / 4) := mul_le_mul_of_nonneg_right h_mem_1543 (by positivity)
    have h5 := h_le_4758.trans matrix_submodule_bound_combined
    have abv_100 : sc.τ ≤ sc.T * sc.τ := le_mul_of_one_le_left h_le_4907.le (by linarith)
    linarith
  have hdy : dist (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o))
      (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W fun o k => w.galois_translate 1 (h_arg_13168 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ≤ 4 * sc.e / Real.sqrt sc.T := by
    refine (w.residue_measure_estimate P _ _).trans ?_
    rw [← subspace_bound_condition.PoleBoundData.AdelicMeasure_3.valuation_condition_comp w.W _ h_loc_6245 (fun o k => w.galois_translate 1 (h_arg_13168 k) (fun o' => -w.conjugate_integer_family 1 X o') o)]
    exact entropy_stability_small_error w sc h_loc_3909 (Loc.comp' h_loc_1658 fun z k j => (((z k j).val : ℕ) : ZMod q)) hδ le_rfl hΓ
  have h_le_7105 : 1 ≤ Real.sqrt sc.T := Real.one_le_sqrt.2 (by linarith)
  have h_loc_18716 : 4 * sc.e / Real.sqrt sc.T ≤ 4 * sc.e := div_le_self (by positivity) h_le_7105
  have h_loc_13532 : ∀ i : κ × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound m (S i.1 i.2) := fun i => by
    obtain ⟨-, -, g', -, -, h_loc_24644⟩ := hS i.1
    exact (h_loc_24644 i.2).1
  have h_le_3549 : ∀ (i : κ × (L ≃ₐ[ℚ] L)) j μ, S i.1 i.2 j μ ≤ 1 := fun i j μ => by
    obtain ⟨-, -, g', -, -, h_loc_24644⟩ := hS i.1
    exact (h_loc_24644 i.2).2.2 j μ
  have h_loc_2977 : ∀ k l τ, k ≠ l → profile_comparison m (S k τ) (S l τ) = 0 := by
    intro k l τ exists_compatible_local_transform
    have h0 := hdisj k l exists_compatible_local_transform
    unfold galois_weight_pairing_2 at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => profile_comparison_nonneg _ _ _)).1 h0 τ (Finset.mem_univ _)
  have h_ne_40 : ∀ k l τ, k ≠ l → com_125.Cone.sum_100 (P : ℕ) m (S k τ) (S l τ) = 0 := fun k l τ exists_compatible_local_transform => by
    rw [com_125.inner_product_eq_profile_comparison w.exists_int_of_linear_tests (le_refl _) 
      (ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.ArithmeticPrimeCones.weight_support_between_one_prime hc (hS k) hP τ)
      (ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.ArithmeticPrimeCones.weight_support_between_one_prime hc (hS l) hP τ)]
    exact h_loc_2977 k l τ exists_compatible_local_transform
  have h_loc_19829 : siegel_uniformization_1 (fun o i => E' i o) := by convert h_loc_1873.1
  have h_loc_18719 := GlobalVolumeBounds.galois_family_estimate w h_loc_2631 (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_loc_13532 h_le_3549 (fun i => hei_103 i.1 i.2) h_ne_40 (FiniteMeasureModels.uniformization_right (PrimeIndependence.siegel_uniformization_swap_1 w X h_arg_13168 hU')) E' h_loc_19829 hind
    (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → mem_of_coordinate_extension w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.pow_100 P m (i.2 • com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (z i.1))) blo_104
  have hIp := GlobalVolumeBounds.galois_weight_family_estimate w h_loc_2631 (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_loc_13532 h_le_3549 (fun i => hei_103 i.1 i.2) h_ne_40 (FiniteMeasureModels.uniformization_right (PrimeIndependence.siegel_uniformization_swap_1 w X h_arg_13168 hU')) E' h_loc_19829
    hind (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → mem_of_coordinate_extension w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.pow_100 P m (i.2 • com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (z i.1))) blo_104
  refine ⟨fun i o => E' ((), i.2) o + w.pow_100 P m (i.2 • com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (w.galois_translate 1 (h_arg_13168 i.1) (fun o' => -w.conjugate_integer_family 1 X o') o)),
    E', ?_, ?_, ?_, ?_⟩
  · have h := residue_coordinate_comparison_1 w h_loc_13119 h_le_4758
    exact ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith)⟩
  · exact ⟨h_loc_1873.1, fun α τ' => (h_loc_1873.2 α τ').trans (by linarith)⟩
  · refine (dist_add_le_of_eq _ _ _
      (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W fun o k => w.galois_translate 1 (h_arg_13168 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ?_).trans ?_
    · simp only [Finset.sum_apply]
      exact h_loc_18719
    · have h_loc_21978 : (8 : ℝ) ≤ sc.T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
      linarith [mul_le_mul_of_nonneg_left h_loc_21978 he0.le]
  · refine (bilinear_form_dist_bound _ _ _ hIp).trans ?_
    have hnb := uniformization_weighted_bound w P (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_loc_13532 h_le_3549 _ blo_104
    have exh_100 : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
      obtain ⟨-, h_loc_19448⟩ := sc.exists_computable_growth_exponent P hP
      have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      have hlo_200 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have h_loc_2689 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_loc_19448
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      calc (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmn' hlo_200
        _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_loc_2689 (by positivity)
        _ ≤ sc.T := sc.log_bound_eq
    have hsq : Real.sqrt ((m : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt exh_100
    have h_le_1152 : (Fintype.card (κ × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card κ * Fintype.card w.D := by
      rw [Fintype.card_prod, Nat.cast_mul, GaloisExtension_5.card_galois_eq_card_index w]
    have h_lt_1298 : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (S i.1 i.2)
        (fun o => E' ((), i.2) o + w.pow_100 P m (i.2 • com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (w.galois_translate 1 (h_arg_13168 i.1) (fun o' => -w.conjugate_integer_family 1 X o') o)))) ≤
        Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T := by
      rw [← h_le_1152]
      exact hnb.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have h_loc_23778 : 0 < Real.sqrt sc.T := by linarith
    calc _ ≤ (Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T) * (4 * sc.e / Real.sqrt sc.T) :=
          mul_le_mul h_lt_1298 hdy dist_nonneg (by positivity)
      _ = 4 * (Fintype.card κ * Fintype.card w.D) * sc.e := by field_simp
      _ ≤ sc.e * sc.T ^ 2 := by
          have h_loc_10516 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          have h4 : 4 * ((Fintype.card κ : ℝ) * Fintype.card w.D) ≤ sc.T ^ 2 := by linarith
          linarith [mul_le_mul_of_nonneg_right h4 he0.le]

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticFamilyMeasure

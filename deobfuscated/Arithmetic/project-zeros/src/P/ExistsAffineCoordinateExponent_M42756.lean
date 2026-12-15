module

public import P.ExistsResidueSpecialization_M80458
public import P.AdmissibleRayOfLocalBounds_M55187

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticResidueCount
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem exists_affine_coordinate_exponent : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
      (H : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      siegel_uniformization_1 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      siegel_uniformization_1 (exi_114 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (exi_114 (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω))) ∧
      siegel_uniformization_1 (exi_114 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (fun ω (i : ι) => E.add_residue_representatives (E.combine_residues_mod_target r (D i) (H i) E.top)
            (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) ∧
      siegel_uniformization_1 (exi_114 (fun ω (i : ι) => E.combine_residues_mod_target r (D i) (H i) E.top ω)
          (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) ∧
      (∀ i, thi_100 (fun o => E.exists_residue_specialization r (X i) o ≠ E.exists_residue_specialization r (E.add_residue_representatives (E.combine_residues_mod_target r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o) ≤ E.sc.τ / 8) ∧
      (∀ i, thi_100 (fun o => E.w.conjugate_integer_family 1 (E.add_residue_representatives (E.combine_residues_mod_target r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o ≠
          1 * E.w.conjugate_integer_family 1 (E.combine_residues_mod_target r (D i) (H i) E.top) o +
            exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (X i o - fun j => (((D i o j).val : ℕ) : ZMod (q i)))) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i : ι, mem_of_coordinate_extension E.w.D (q i))) ≤ E.sc.T ^ 2 ∧
      Real.log (Fintype.card (ι → mem_of_coordinate_extension E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  intro κ
  refine ⟨κ + 8, fun E h_loc_852 ι _ _ m r q _ X D H hι hr h_le_8100 hq hU => ?_⟩
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hrc : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_le_2910 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
    exact_mod_cast le_trans (le_trans hr h_le_2910) (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.slice_count r := by
    simp only [BlowupSequenceOpenCover.top, BlowupSequenceOpenCover.slice_count, ← pow_add, Nat.add_sub_cancel' hrc]
  have h1 := AdelicVolume_3.siegel_uniformization_unit_shear X D H hU
  have h3 : siegel_uniformization_1 (exi_114 (fun ω (i : ι) => E.combine_residues_mod_target r (D i) (H i) E.top ω)
      (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) := by
    have key := FiniteMeasureModels.siegel_uniformization_comp_equiv h1 (AdelicVolume_3.split_coordinate_equiv_3 (D := E.w.D) q hN)
    convert key using 1
    funext ω
    ext i j <;> simp [AdelicVolume_3.split_coordinate_equiv_3, AdelicVolume_3.residue_product_equiv_1,
      AdelicVolume_3.admissible_ray_of_local_bounds, BlowupSequenceOpenCover.combine_residues_mod_target, BlowupSequenceOpenCover.exists_residue_specialization, AdelicVolume_3.basis_coordinates_mod_lift]
  have h2 : siegel_uniformization_1 (exi_114 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
      (fun ω (i : ι) => E.add_residue_representatives (E.combine_residues_mod_target r (D i) (H i) E.top)
        (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) := by
    have key := FiniteMeasureModels.siegel_uniformization_comp_equiv h3 (AdelicVolume_3.swap_coordinate_equiv (D := E.w.D) q E.top)
    convert key using 1
    funext ω
    ext i j <;> simp [AdelicVolume_3.swap_coordinate_equiv, BlowupSequenceOpenCover.add_residue_representatives]
  obtain ⟨hcR, hZT, _⟩ := h_loc_852
  have h_diff : (0 : ℝ) < E.Z := by linarith [E.number_field_measure_eq]
  have h_loc_18319 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have h_loc_11775 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hdP : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    have hp : ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    calc (Fintype.card E.w.D : ℝ) * Real.log E.P = Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) := by
          rw [Real.log_pow]
      _ ≤ Real.log E.Z := Real.log_le_log (pow_pos (by linarith) _) hp
      _ ≤ E.Z := by linarith [Real.log_le_sub_one_of_pos h_diff]
  have hT : E.Z ^ (κ + 8) ≤ E.sc.T := hZT
  have h_le_8627 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ map_zeta_ratio (by omega)) hT
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
  have h_loc_13288 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1l : 1 ≤ Real.log (E.P : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    nlinarith
  have h_loc_14286 : 16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    obtain ⟨⟨⟨_, h_mem_1684⟩, hW⟩, _⟩ := E.log_terms_le_fractional_powers
    obtain ⟨_, _, h_loc_22088, h_le_6179, _⟩ := hW
    have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
    have h_ne_zero_1079 : E.nat_matrix_to_real ≠ 0 := by omega
    have h_mem_2083 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ pol_110 h_ne_zero_1079) h_loc_22088
    have h_le_1699 : (1 : ℝ) ≤ E.g.β := le_trans pol_110 h_mem_2083
    have h_loc_8098 : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ h_loc_8098 h_ne_zero_1079) h_le_6179
    have h_le_468 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.lower_scale_sq_le_prime_pow
      simpa [BlowupSequenceOpenCover.Υ] using this
    have h_ne_zero_1056 : 0 < E.g.β := by linarith
    have hτ : E.g.β⁻¹ ≤ E.sc.τ := h_mem_1684
    have pri_105 : 0 < E.g.β⁻¹ := inv_pos.2 h_ne_zero_1056
    have hsq : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have key : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
    have polynomial_relation_iff : 16 * E.sc.T ≤ E.sc.T ^ 2 := by nlinarith [E.sc.hundred_le_thirtieth_power]
    calc 16 * (Fintype.card E.w.D : ℝ) ≤ 16 * E.sc.T := by linarith
      _ ≤ E.sc.T ^ 2 := polynomial_relation_iff
      _ ≤ E.g.β * E.sc.T ^ 2 := by nlinarith
      _ = E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 := key.symm
      _ ≤ E.sc.τ * E.Υ := by
        apply mul_le_mul hτ (le_trans hsq h_le_468) (by positivity) (le_trans pri_105.le hτ)
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · intro i
    have hXD : siegel_uniformization_1 (exi_114 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
        (fun ω (i : ι) => D i ω)) := by
      obtain ⟨hA, hBC, hI⟩ := uniform_pair_iff.1 h1
      exact uniform_pair_iff.2 ⟨hA, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hBC,
        hI.mono (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)⟩
    have hw1 := AdelicVolume_3.basis_coordinate_uniformization (E.w.is_transcendence_basis_sum_elim 1) (q := fun _ => E.P ^ r) hXD i
    have exists_norm_reduction := AdelicVolume_3.basis_coordinate_uniformization (E.w.is_transcendence_basis_sum_elim 1) (N := fun _ => E.top) h3 i
    have exists_linear_derivation_matrix := AdelicVolume_3.measure_or_le_add hw1 exists_norm_reduction
    have hdvd : E.P ^ r ∣ E.top := ⟨E.slice_count r, hN⟩
    refine le_trans (AdelicVolume_3.locus_measure_mono ?_) (le_trans exists_linear_derivation_matrix ?_)
    · intro o eva_108
      by_contra hc
      push_neg at hc
      obtain ⟨e1, e2⟩ := hc
      apply eva_108
      funext j
      have c1 := congrArg (fun t => (E.w.is_transcendence_basis_sum_elim 1).repr t j) e1
      have c2 := congrArg (fun t => (E.w.is_transcendence_basis_sum_elim 1).repr t j) e2
      simp only [map_add, Finsupp.add_apply, com_125.Field.repr_lift_apply] at c1 c2
      simp only [Pi.sub_apply] at c1 c2
      have h_loc_7735 : (((X i o j).val : ℕ) : ℤ) =
          ((X i o j - (((D i o j).val : ℕ) : ZMod (q i))).val : ℤ) + ((D i o j).val : ℤ) := by
        rw [← c1, sub_add_cancel]
      have h_loc_10948 : ((((E.combine_residues_mod_target r (D i) (H i) E.top o j).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = D i o j := by
        simp only [BlowupSequenceOpenCover.combine_residues_mod_target]
        rw [AdelicVolume_3.cast_val_eq_of_dvd hdvd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
        simp only [BlowupSequenceOpenCover.exists_residue_specialization, com_125.Field.Quantitative_1.FlatUltrafilterModel.conjugate_integer_family]
        exact AdelicVolume_3.basis_coordinates_mod_lift _ _ _
      simp only [BlowupSequenceOpenCover.exists_residue_specialization, BlowupSequenceOpenCover.add_residue_representatives, basis_coordinates_mod, com_125.Field.Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, com_125.Field.repr_lift_apply, Pi.sub_apply]
      rw [h_loc_7735, c2, Int.cast_add, Int.cast_add, h_loc_10948]
      push_cast [ZMod.natCast_zmod_val]
      ring
    · have h_le_6670 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have h_loc_7122 : (0 : ℝ) < E.Υ := by linarith
      have tan_101 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have htop : (0 : ℝ) < E.top := by   exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hS : ((E.P ^ r : ℕ) : ℝ) *     (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast (h_le_8100 i).2.1
      have h_loc_1951 : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
      have h_loc_2087 : (0 : ℝ) ≤ ((E.P ^ r  : ℕ) : ℝ) := by positivity
      have h_loc_20298 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
      have h_loc_17197 : ((E.P ^ r : ℕ) : ℝ) * E.Υ ≤ q i := le_trans (mul_le_mul_of_nonneg_left h_loc_20298 h_loc_2087) hS
      have e1 : (Fintype.card E.w.D :     ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ tan_101 h_loc_7122]
        nlinarith [mul_le_mul_of_nonneg_left h_loc_17197 has_matrix_derivative_at_ratio]
      have e2 : (Fintype.card E.w.D :     ℝ) * q i / E.top ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ htop h_loc_7122]
        nlinarith [mul_le_mul_of_nonneg_left h_loc_1951 has_matrix_derivative_at_ratio]
      have spe_100 : 2 * ((Fintype.card E.w.D : ℝ) / E.Υ) ≤ E.sc.τ / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ h_loc_7122 (by norm_num)]
        linarith
      push_cast at e1 e2 ⊢
      linarith
  · intro i
    have hw := AdelicVolume_3.basis_coordinate_uniformization (E.w.is_transcendence_basis_sum_elim 1) (N := fun _ => E.top) h3 i
    have htop : (0 : ℝ) < E.top := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_loc_1951 : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
    have tan_101 : (0 : ℝ) ≤ q i := by positivity
    have aev_102 : (Fintype.card E.w.D : ℝ) * q i / E.top ≤ E.sc.τ / 8 := by
      rw [div_le_div_iff₀ htop (by norm_num)]
      have h_le_4907 : 0 ≤ E.sc.τ := E.sc.tau_pos.le
      nlinarith [mul_le_mul_of_nonneg_left h_loc_1951 h_le_4907, mul_le_mul_of_nonneg_left h_loc_14286 tan_101]
    simp only [one_mul]
    exact le_trans hw aev_102
  ·
    have hκ : E.Z ^ κ ≤ E.Z ^ (κ + 8) := pow_le_pow_right₀ map_zeta_ratio (by omega)
    have h_loc_20584 : siegel_uniformization_1 (fun o (i : ι) => X i o) :=
      FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω => ((fun i : ι => D i ω), fun i : ι => H i ω)) hU
    refine (com_125.Field.MatrixSplittingConditions.entropy_and_log_card_bounds h_loc_20584 (S := E.sc.T) (by linarith [E.sc.hundred_le_thirtieth_power]) ?_ ?_).2
    · intro i
      have h_le_468 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
      have hqt : q i ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ h_le_468) (hq i)
      have tan_101 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have exh_100 : Real.log (q i) ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
        calc Real.log (q i) ≤ Real.log (E.top : ℝ) := Real.log_le_log tan_101 (by exact_mod_cast hqt)
          _ = ⌈E.Z ^ 5⌉₊ * Real.log E.P := by simp [BlowupSequenceOpenCover.top, Real.log_pow]
      have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h_le_210 : E.Z ^ 5 + 1 ≤ 2 * E.Z ^ 5 := by nlinarith [one_le_pow₀ (n := 5) map_zeta_ratio]
      calc (Fintype.card E.w.D : ℝ) * Real.log (q i)
          ≤ (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log E.P) := by gcongr
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
        _ ≤ (2 * E.Z ^ 5) * E.Z := by gcongr; linarith
        _ ≤ E.Z ^ (κ + 8) := by
          have : 2 * E.Z ^ 5 * E.Z ≤ E.Z ^ 7 := by
            have : (2 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
            nlinarith [pow_pos h_diff 6]
          exact le_trans this (pow_le_pow_right₀ map_zeta_ratio (by omega))
        _ ≤ E.sc.T := hT
    · exact le_trans hι (le_trans hκ hT)
  ·
    have hcard : Real.log (Fintype.card (ι → mem_of_coordinate_extension E.w.D (E.P ^ r))) =
        Fintype.card ι * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P)) := by
      simp [Fintype.card_pi, ZMod.card, Real.log_pow]
      left
      ring
    rw [hcard]
    calc (Fintype.card ι : ℝ) * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P))
        ≤ E.Z ^ κ * (E.Z ^ 3 * E.Z) := by gcongr
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + 5) := pow_le_pow_right₀ map_zeta_ratio (by omega)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticResidueCount

end

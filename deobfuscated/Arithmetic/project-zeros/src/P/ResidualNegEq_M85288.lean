module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.IndependentPairApproximation_M55734
public import P.ResidueAlgebraMapMul_M37888
public import P.ExistsAffineErrorExponent_M28371
public import P.CoordinateExtensionMeasureEstimate_M04437
public import P.ResidueSpecializationApply_M58901

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalHaarMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residual_neg_eq {D O : Type} [Fintype D] [CommRing O] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : D → ZMod q) (hx : ∀ j, x j ≠ 0) :
    exists_uniform_adjoint_residual_bound b (-x) = -exists_uniform_adjoint_residual_bound b x + ∑ j, (q : ℤ) • b j := by
  simp only [com_125.Field.exists_uniform_adjoint_residual_bound]
  have h : ∀ j, (((-x) j).val : ℤ) = (q : ℤ) - ((x j).val : ℤ) := by
    intro j
    have wed_100 : ((-x) j).val = q - (x j).val := by
      rw [Pi.neg_apply]
      haveI : NeZero (x j) := ⟨hx j⟩
      exact ZMod.val_neg_of_ne_zero (x j)
    rw [wed_100, Nat.cast_sub (ZMod.val_le (x j))]
  simp only [h, sub_smul, Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 800000 in
theorem small_range_coordinate_estimate {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ} (R : EquivariantArithmeticFamily w sc c B)
    {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (hz : thi_100 (fun o => ∃ j, X o j = 0) ≤ sc.τ / 8) :
    dist (R.pow_100 a q (fun o => -X o)) (R.pow_100 a q X) ≤ sc.e * sc.T ^ 2 := by
  have hXZ : siegel_uniformization_1 (exi_114 X (fun _ : characteristic_locus => ())) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.prodPUnit (mem_of_coordinate_extension w.D q)).symm
  have hX' : siegel_uniformization_1 (fun o => -X o) := FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.neg (mem_of_coordinate_extension w.D q))
  have hU : siegel_uniformization_1 (fun _ : characteristic_locus => ()) := FiniteMeasureModels.uniformization_right hXZ
  have hH : H (fun _ : characteristic_locus => ()) ≤ sc.T ^ 2 := by
    rw [siegel_uniformization_1.H hU]; simp only [Fintype.card_unit, Nat.cast_one, Real.log_one]; positivity
  have hpr : thi_100 (fun o => w.conjugate_integer_family 1 (fun o => -X o) o ≠ (-1 : 𝓞 L) * w.conjugate_integer_family 1 X o +
      ∑ j, (q : ℤ) • w.is_transcendence_basis_sum_elim 1 j) ≤ sc.τ / 8 := by
    refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono ?_) hz
    intro o ho
    by_contra eva_108
    push Not at eva_108
    apply ho
    change com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (-X o) = -1 * com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o) + ∑ j, (q : ℤ) • w.is_transcendence_basis_sum_elim 1 j
    rw [residual_neg_eq (w.is_transcendence_basis_sum_elim 1) (X o) eva_108, neg_one_mul]
  have h := R.independent_pair_approximation hc ha hq hq hXZ hX' hH (-1) (Or.inr (Or.inl rfl))
    (fun _ : Unit => ∑ j, (q : ℤ) • w.is_transcendence_basis_sum_elim 1 j) hpr
  simpa only [valuation_matrix_const, box_zero_eq_top] using h

theorem measure_exists_zero_coordinate_le : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ (e : ℕ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)),
    siegel_uniformization_1 X → thi_100 (fun o => ∃ j, X o j = 0) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e X hX => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have h_le_6670 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.log_terms_le_fractional_powers.1
  obtain ⟨-, -, h_loc_22088, h_le_6179, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) hcR
  have h_loc_2699 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_loc_22088
  have analytic_polynomial_condition_of_special_linear : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_le_6179
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.lower_scale_sq_le_prime_pow
    simp only [BlowupSequenceOpenCover.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.five_le_of_matrix_bound
    have ten_101 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have int_109 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have h_mem_831 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_le_5311 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h_loc_21296 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ analytic_polynomial_condition_of_special_linear.le
    rwa [inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear.ne'] at this
  have hPe : 1 ≤ E.P ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
  have h_loc_1951 : (E.Υ : ℝ) ^ 2 ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_left _ hPe
    exact_mod_cast this
  have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
  have rat_norm_inv_two_le_one : 2 ≤ E.P ^ e * E.Υ ^ 2 := by
    have h4 : (100 : ℝ) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 4]
    have : (2 : ℝ) ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have bounded_field_representation_one : (1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  haveI : NeZero (1 : ZMod (E.P ^ e * E.Υ ^ 2)) := ⟨fun h => by rw [h, ZMod.val_zero] at bounded_field_representation_one; exact absurd bounded_field_representation_one (by norm_num)⟩
  have hneg1 : (-1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = E.P ^ e * E.Υ ^ 2 - 1 := by
    rw [ZMod.val_neg_of_ne_zero, bounded_field_representation_one]
  have himp : ∀ o, (∃ j, X o j = 0) →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val := by
    rintro o ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj, zero_sub, hneg1]
  refine (com_125.ModularMeasure_12.event_weight_mono himp).trans ?_
  refine (com_125.Field.PrimeResidue_3.finite_union_le_sum _ _).trans ?_
  have hj : ∀ j, thi_100 (fun o => E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val) ≤
      1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    intro j
    have h_loc_10274 : siegel_uniformization_1 (fun o => X o j - 1) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 2)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have h1 := siegel_uniformization_1.comp hX (prime_condition_of_surjective _ hs)
      have h2 := FiniteMeasureModels.siegel_uniformization_comp_equiv h1 (Equiv.subRight (1 : ZMod (E.P ^ e * E.Υ ^ 2)))
      convert h2 using 1
      funext o
      rfl
    have := com_125.ModularMeasure_12.uniform_upper_tail_le h_loc_10274 (E.P ^ e * E.Υ ^ 2 - 1)
    rwa [Nat.sub_sub_self (by omega), Nat.cast_one] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_lt_1171 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast h_le_6670
  calc (Fintype.card E.w.D : ℝ) * (1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ))
        ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) (h_le_5311.trans h_loc_1951)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_loc_21296 (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

theorem combined_coordinate_comparison (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (twisted_real_part_cosine_bound : r ≤ e)
    (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (hU : siegel_uniformization_1 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.coordinate_extension_condition (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X)
      (fun ω j => -X ω j) T) := by
  have h0 : siegel_uniformization_1 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU
  have hp := FieldDensityBounds.witt_coordinate_extension_estimate_1 E r e X Y H T twisted_real_part_cosine_bound h0
  let f : mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × (mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) ≃
      mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4) × mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → mem_of_coordinate_extension E.w.D (E.P ^ e)) :=
    { toFun := fun p => (p.2.1, -p.1, p.2.2)
      invFun := fun p => (-p.2.1, p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact ArithmeticMeasure_1.coordinate_extension_measure_estimate E _ _ T (FiniteMeasureModels.siegel_uniformization_comp_equiv hp f)

theorem residue_specialization_neg_1 (E : BlowupSequenceOpenCover L) {r e : ℕ} (twisted_real_part_cosine_bound : r ≤ e) (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2))
    (H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (o : characteristic_locus) :
    E.exists_residue_specialization r (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) o = E.exists_residue_specialization r (fun ω j => -X ω j) o := by
  have h_loc_19758 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ twisted_real_part_cosine_bound) _
  funext j
  conv_lhs => rw [PlaceDistributions.residue_specialization_apply_1]
  simp only [BlowupSequenceOpenCover.combine_residues_mod_target]
  rw [ArithmeticMeasure_1.cast_val_eq_cast_hom h_loc_19758, map_natCast]
  push_cast
  rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalHaarMeasure

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem exists_uniform_affine_coordinate_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : galois_weight_type L) (b : ι → galois_weight_type L)
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
      (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.EncodingSizeBounds m s₀ (E.P ^ e) → E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.EncodingSizeBounds m (b z) (E.P ^ e)) →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₀ → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (b z)) →
      E.RelativeDifferentialPointData m r (E.P ^ e) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4) →
      siegel_uniformization_1 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.pow_100 s₀ _ (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))
          (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.pow_100 s₀ _ X ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_loc_6413⟩ := BlowupSequenceOpenCover.exists_uniform_affine_relation_bounds (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, hz⟩ := LocalHaarMeasure.measure_exists_zero_coordinate_le (L := L)
  obtain ⟨c₃, he⟩ := GaloisPrimeMeasure.exists_affine_error_exponent (L := L) (k + 1)
  refine ⟨k', max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ twisted_real_part_cosine_bound _ hF0 h_arg_2872 _ h_arg_2471
    h_ne_zero_193 hlo_118 hR1 hRb hS integral_polynomial_data_1 hU => ?_⟩
  have hc : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have h_loc_22772 : E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, h_arg_2471.2.2.2.2⟩
  have hS2 : E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 2) := ArithmeticMeasure_1.relative_point_data_reduce_power E hS integral_polynomial_data_1
  have hJ1 := ArithmeticMeasure_1.residue_lift_comparison E twisted_real_part_cosine_bound X Y H H' T hU
  have hJ2 := LocalHaarMeasure.combined_coordinate_comparison E twisted_real_part_cosine_bound X Y H H' T hU
  have h_loc_8809 : ∀ i, E.EncodingSizeBounds m (ArithmeticMeasure_1.prepend_two_weights s₁ s₀ b i)
      (ArithmeticMeasure_1.finite_type_of_open_fiber_point (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact h_arg_2471
    · exact h_loc_22772
    · exact h_ne_zero_193 z
  have h_loc_23354 : ∀ i, E.EncodingSizeBounds m (ArithmeticMeasure_1.prepend_two_weights s₁ s₀ b i)
      (ArithmeticMeasure_1.finite_type_of_open_fiber_point (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact h_arg_2471
    · exact h_arg_2872
    · exact h_ne_zero_193 z
  have h1 : dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.pow_100 s₀ _ (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))
      (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.pow_100 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [ArithmeticMeasure_1.extension_coordinate_pair_relation E m s₁ s₀ b _ _ _ _ _ T h_loc_8809 hJ1, ArithmeticMeasure_1.extension_coordinate_pair_relation E m s₁ s₀ b _ _ _ _ _ T h_loc_23354 hJ2]
    refine h_loc_6413 E (hE.mono (by omega)) m r _ _ _ _ _ (ArithmeticMeasure_1.elliptic_relation_descent E hcard) h_loc_8809 h_loc_23354 ?_ ?_ ?_ hJ1 hJ2 ?_
    · rintro (_ | _ | z)
      · exact hR1
      · exact hlo_118
      · exact hRb z
    · rintro (_ | _ | z)
      · exact integral_polynomial_data_1
      · exact integral_polynomial_data_1
      · exact hS
    · rintro (_ | _ | z)
      · exact integral_polynomial_data_1
      · exact hS2
      · exact hS
    · intro i
      have hτ : 0 < E.sc.τ := E.sc.tau_pos
      have h0 : ∀ o, E.exists_residue_specialization r (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e)
          (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
          E.exists_residue_specialization r (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o := by
        intro o
        rcases i with _ | _ | z
        · rfl
        · exact LocalHaarMeasure.residue_specialization_neg_1 E twisted_real_part_cosine_bound X H' o
        · rfl
      have h_loc_23187 : (fun o => E.exists_residue_specialization r (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e)
          (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
          E.exists_residue_specialization r (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o) = fun _ => False := by
        funext o
        simp only [h0 o, ne_eq, not_true_eq_false]
      rw [h_loc_23187]
      simp only [thi_100, Set.ofPred_false, measureReal_empty]
      linarith
  have hX : siegel_uniformization_1 X := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1
    (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU)
  have hn := LocalHaarMeasure.small_range_coordinate_estimate E.ℛ hc (ArithmeticMeasure_1.uniformization_of_encoding_bounds E h_arg_2872) h_arg_2872.2.2.2.2 hX
    (hz E (hE.mono (by omega)) e X hX)
  have h2 : dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.pow_100 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))
      (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.pow_100 s₀ _ X ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T)) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _).trans ?_
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hn
  have h3 := he E (hE.mono (by omega))
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hfin : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have hu : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    have hzi : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    nlinarith
  linarith [dist_triangle
    (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.pow_100 s₀ _ (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))
    (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.pow_100 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))
    (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.pow_100 s₀ _ X ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures

end

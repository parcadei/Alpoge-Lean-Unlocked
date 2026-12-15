module

public import P.SquareCornerBounds_M67794
public import P.PrimeFamilyCoordinateBound_M46013
public import P.ExistsAnnihilatorModPrincipal_M27961
public import P.CardGaloisEqCardIndex_M53327
public import P.EntropyLeLogCardOfLoc_M03106
public import P.LocalComponentLifting_M51577

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem padic_point_proximity_mono {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e e' δ δ' : ℝ} (h : PadicPointProximity w ω y x e δ) (he : e ≤ e') (hδ : δ ≤ δ') : PadicPointProximity w ω y x e' δ' := by
  obtain ⟨g, hg0, has_independent_restrictions, hm⟩ := h
  exact ⟨g, hg0, has_independent_restrictions.trans he, indexed_polynomial_family_parameter_condition.hol_101.mono ω hm hδ fun P _ hP => hP.trans (by linarith)⟩

open Classical in
theorem enter {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n N k M r : ℕ}
    (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_arg_5299 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (h_loc_13194 : ∀ P ∈ ω.S, r < (P : ℕ)) {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] (h_ne_zero_406 : q₃ = q₂ * m) (h_loc_15676 : ContainsSpecialLinear_1 ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (hq₂ : w.EncodingSizeBounds ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂)
    (h_arg_3372 : EncodingSizeBounds ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₃)
    (hK : prime_family_estimate ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • local_section_transform_1 (n := k) f h η r ν.1 ν.2.1)
    {B₁ e₁ : ℝ} (hB : B₁ ≤ G) (he : e₁ ≤ 1)
    (hQ : w.exists_derivation_over_algebraic_extension.BaseChangeCompatibility ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • local_section_transform_1 (n := k) f h η r ν.1 ν.2.1) (fun _ => q₃) B₁ e₁)
    (v : ℤ) (wed_100 : 1 ≤ v ∧ v ≤ 3) :
    SquareCornerBounds w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • local_section_transform_1 (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
      (S ^ 5) (B₁ + S ^ 31) (e₁ + 1 / S) (S⁻¹ ^ 11) := by
  intro Z int_109
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  haveI : NeZero m := ⟨fun h0 => by
    have h4 : (0 : ℝ) < 4 ^ r * S ^ 30 := by positivity
    rw [h0] at hm
    push_cast at hm
    linarith⟩
  obtain ⟨U₀, hU₀, hI⟩ := exists_independent_subset_rank_bound ((Fin N × Fin k × Fin M) × Fin (r + 1) → mem_of_coordinate_extension w.D m) int_109.1
  have hZU : siegel_uniformization_1 (exi_114 (fun o ν => Z ν o) fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => U₀ o ν) := by
    have hZ' : siegel_uniformization_1 (fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => Z ν o) :=
      ⟨int_109.1, fun c => (int_109.2 c).trans (by congr!)⟩
    have h2 := FiniteMeasureModels.siegel_uniformization_comp_equiv (ModularMeasure_3.uniformization_of_pair_transform hU₀ hZ' hI) (Equiv.prodComm _ _)
    exact ⟨h2.1, fun c => (h2.2 c).trans (by congr!)⟩
  obtain ⟨matrix_reindex_condition, h_le_3745, hoff⟩ := hU₀.periodic_relation_of_coefficients hI
  have h_le_309 : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0]
  have h_loc_1054 : ∀ P ∈ ω.S, ∀ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) μ,
      (c₀ • local_section_transform_1 (n := k) f h η r ν.1 ν.2.1) 0 μ ≤ S.toNNReal := fun P hP ν μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]
    exact (hK.1 P hP).2 ν 0 μ
  have hX := MatrixMeasure_9.coordinate_extension_vector_estimate w h_ne_zero_406 v Z (fun ν o => U₀ o ν) hZU
  obtain ⟨y, hy, h_loc_8553⟩ := exists_prime_weight_approximation hreg.2.1 (hQ _ hX)
  have hat : ∀ P, P ∈ ω.S → ∃ E' : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D → characteristic_locus → ZMod ((P : ℕ) ^ n),
      com_125.prime_power_residue_condition_1 (local_component_lifting S) E' (fun ν => Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (MatrixMeasure_9.residue_coordinate_map w q₂ m q₃ v Z (fun ν o => U₀ o ν) ν)) ∧
      ∀ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
        w.prime_power_approximation_1 P n (local_component_lifting S) E (fun ν => w.conjugate_integer_family 1 (Z ν)) →
        dist (ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_annihilator_mod_principal (w.A.res P) matrix_reindex_condition S.toNNReal
            (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun ν => c₀ • local_section_transform_1 (n := k) f h η r ν.1 ν.2.1) E'))
          (galois_residue_profile w P n (fun β i => c₀ • local_section_transform_1 (n := k) f h η r β i)
            (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := fun P hP =>
    MatrixMeasure_9.prime_family_coordinate_bound hreg (fun β i => c₀ • local_section_transform_1 (n := k) f h η r β i) hK hcard h_ne_zero_406 h_loc_15676 hm h_arg_3372 v wed_100 Z
      (fun ν o => U₀ o ν) hZU matrix_reindex_condition h_le_3745 hoff S.toNNReal h_le_309 h_loc_1054 hP
  choose! E' h_loc_1873 h_arg_1865 using hat
  have hc := h_loc_8553 E' h_loc_1873
  have h_ne_57 : isi_100 (matrix_reindex_condition.top w.W) ^ 2 ≤ S ^ 2 := by
    rw [h_le_3745.top, local_value_sq_eq h_le_3745.exists_column_choice_for_det_product]
    refine (com_125.entropy_le_log_card_of_loc h_le_3745.exists_column_choice_for_det_product).trans ?_
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hd : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D ≤ S := by
      rw [← com_125.Field.IntegralBasisPrimeParameters.card_galois_eq_card_index w]
      simpa [Fintype.card_prod, Nat.cast_mul] using hcard
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have hle_124 : 0 ≤ Real.log m := Real.log_nonneg hm1
    rcases isEmpty_or_nonempty ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) with hE | hN
    · have hc0 := Fintype.card_eq_zero (α := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D)
      have h0 : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D = 0 := by
        simp only [Fintype.card_prod] at hc0 ⊢
        have h_le_6229 : ((Fintype.card (Fin N) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D) : ℕ) : ℝ) = 0 := by exact_mod_cast hc0
        push_cast at h_le_6229 ⊢
        linarith [h_le_6229, show ((Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D)) = (Fintype.card (Fin N) : ℝ) *
            (Fintype.card (Fin k) * Fintype.card (Fin M) * Fintype.card (Fin (r + 1))) * Fintype.card w.D by ring]
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S ^ 2 := by rw [h0, zero_mul]; positivity
    · obtain ⟨α⟩ := hN
      have hq := (h_arg_3372 α).1
      have parabolic_lie_automorphism_iff_real : (m : ℝ) ≤ q₃ := by
        rw [h_ne_zero_406]
        push_cast
        have : (1 : ℝ) ≤ q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)
        nlinarith
      have exh_100 : Real.log m ≤ S := (Real.log_le_log (by linarith) parabolic_lie_automorphism_iff_real).trans hq
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S * S := mul_le_mul hd exh_100 hle_124 hS0
        _ = S ^ 2 := by ring
  have h_loc_3245 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨y', hy', hc'⟩ := PadicPointProximity.exists_annihilator_mod_principal hreg hy h_loc_3245 hB hc matrix_reindex_condition h_ne_57 h_le_309
  refine ⟨y', ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩, fun E hE => ?_⟩
  · have neg_three_quarters_lt_im : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_le_2079 : 2 * S ^ 4 ≤ S ^ 5 := by
      rw [pow_succ]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < S) 4]
    linarith
  · have h_le_2541 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  · have h_cont_63 := PadicPointProximity.move hc' (η := 1 / (2 * S)) (by positivity) fun P hP => h_arg_1865 P hP (E P) (hE P hP)
    refine padic_point_proximity_mono h_cont_63 ?_ ?_
    · have : 1 / (2 * S) ≤ 1 / S := by gcongr; linarith
      linarith
    · have mul_vec_mem_kernel : (0 : ℝ) ≤ S⁻¹ := inv_nonneg.mpr hS0
      have hi1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have := pow_le_pow_of_le_one mul_vec_mem_kernel hi1 (show 11 ≤ 12 by norm_num)
      linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds

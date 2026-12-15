module
public import P.ExistsUniformDifferentialPointBound_M52908
public import P.AbsNormEqPowAndDegreeBounds_M16074
public import P.RelativeDifferentialPointBound_M01265
public import P.MeasureFinsetUnionLeSum_M49769
public import P.DistinctCoordinateModuliAux_M12049
public import P.ExtendResidueCoordinatesVal_M98836
public import P.GeneratorsMemKerOfSpanEq_M26374
public import P.CardCoordinateExtension_M32419
public import P.SevenLeScale_M02033

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.MinkowskiMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

theorem observable_of_factorization {Γ Δ : Type} {Y : characteristic_locus → Δ} {Z : characteristic_locus → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    observable_relation Y Z := by
  intro ω ω' hz
  rw [h, h, hz]

theorem finite_group_coordinate_comparison {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {X : characteristic_locus → A} {Y : characteristic_locus → B} {Z : characteristic_locus → C}
    (h : siegel_uniformization_1 (exi_114 (exi_114 X Y) Z)) : siegel_uniformization_1 (exi_114 (exi_114 X Z) Y) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h
    ((Equiv.prodAssoc A B C).trans
      ((Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C)).trans (Equiv.prodAssoc A C B).symm))

end com_125.Field.Quantitative_1.subspace_bound_condition.MinkowskiMeasure

namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field
open com_125.Field.Quantitative_1.subspace_bound_condition.GaloisAction_12 com_125.Field.Quantitative_1.subspace_bound_condition.MinkowskiMeasure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_galois_ball_threshold_3 (hH : galois_field_measure_condition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.SmallRangeSequence N), (∀ α, K.RelativeDifferentialPointData (N α)) →
    ∀ iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α), siegel_uniformization_1 (fun o α => iterated_ratio_closure α o) →
    ∀ {Δ : Type} (W : characteristic_locus → Δ), Loc W →
      Indep (residue_coordinates p (iterated_ratio_closure α₀)) (fun o => (W o, fun α : {α // α ≠ α₀} => iterated_ratio_closure α o)) →
    ∃ L₀ : characteristic_locus → mem_of_coordinate_extension w.D (N α₀), siegel_uniformization_1 L₀ ∧ residue_coordinates p L₀ = residue_coordinates p (iterated_ratio_closure α₀) ∧
      Indep L₀ (fun o => (W o, fun α : {α // α ≠ α₀} => iterated_ratio_closure α o)) ∧
      dist (w.map_105 p (K.U.small_range_observable N hN (Function.update iterated_ratio_closure α₀ L₀))) (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) ≤
        6 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨cm, commute_adjoin_of_commute_pow⟩ := exists_ultrascale_ball_threshold_2 hH
  refine ⟨max cm 1, fun c hc cF w sc g measure_eq_2 σ p κ _ _ K α₀ N _ hN h_le_8100 iterated_ratio_closure h_le_610 Δ W hW hE => ?_⟩
  have mv := commute_adjoin_of_commute_pow c (le_trans (le_max_left _ _) hc) cF w sc g measure_eq_2 σ p κ K α₀
  have hY : 1 ≤ sc.Y := by linarith [sc.seven_le_scale]
  obtain ⟨N₁, ρ, hsN, h_arg_13166, h_lt_60, h_le_296, first_period_eq, h_arg_2714, h_loc_11732, h_arg_5869, h_arg_3607, h_arg_4534, h_arg_4942, h_arg_3780, h_arg_6882, h_arg_9357, hls, h_loc_14403⟩ :=
    relative_differential_point_bound K (le_trans (le_max_right _ _) hc) (h_le_8100 α₀) hY
  haveI : NeZero N₁ := ⟨h_arg_5869.1⟩
  haveI : NeZero ρ := ⟨h_arg_3607.1⟩
  haveI : NeZero (N α₀ / K.Γ ^ 2) := ⟨h_arg_4534.1⟩
  haveI : NeZero (N₁ / K.Γ ^ 2) := ⟨Nat.pos_iff_ne_zero.1 h_arg_2714⟩
  haveI h_loc_25007 : ∀ α, NeZero (Function.update N α₀ N₁ α) := ne_zero_update N α₀ N₁
  have hS0 : ∀ α, K.finite_scale_condition (N α) := fun α => K.finite_scale_of_differential_data (h_le_8100 α)
  have hS1 : ∀ α, K.finite_scale_condition (Function.update N α₀ N₁ α) := by
    intro α
    by_cases h : α = α₀
    · subst h; rw [Function.update_self]; exact h_arg_5869
    · rw [Function.update_of_ne h]; exact hS0 α
  have hA1 : K.U.SmallRangeSequence (Function.update N α₀ N₁) := K.small_range_sequence_of_bounds hS1
  have hoff : ∀ α, α ≠ α₀ → N α = Function.update N α₀ N₁ α := fun α h => (Function.update_of_ne h _ _).symm
  have hsplit := distinct_coordinate_moduli_aux α₀ h_le_610
  obtain ⟨h_loc_4062, hOu, h_loc_20689⟩ := uniform_pair_iff.1 hsplit
  obtain ⟨R₁, h_loc_3733, h_arg_4270⟩ := exists_independent_subset_rank_bound (mem_of_coordinate_extension w.D (N₁ / K.Γ ^ 2)) h_le_610.1
  have h_loc_6659 : Indep R₁ (exi_114 (iterated_ratio_closure α₀) (omit_coordinate iterated_ratio_closure α₀)) :=
    h_arg_4270.mono (FiniteMeasureModels.random_variable_relation_refl _) (observable_of_factorization (fun t => (t α₀, fun α : {α // α ≠ α₀} => t α))
      fun _ => rfl)
  have hasc := h_loc_6659.indep_pair_reassoc h_loc_20689
  have h_loc_18525 : Indep (iterated_ratio_closure α₀) R₁ :=
    (h_loc_6659.mono (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)).symm
  have h_loc_5299 : Indep (exi_114 (iterated_ratio_closure α₀) R₁) (omit_coordinate iterated_ratio_closure α₀) :=
    hasc.1.mono (observable_of_factorization (fun t => (t.2, t.1)) fun _ => rfl) (FiniteMeasureModels.random_variable_relation_refl _)
  set X₁ : characteristic_locus → mem_of_coordinate_extension w.D N₁ := fun ω => extend_residue_coordinates (K.Γ ^ 2) (N₁ := N₁) (iterated_ratio_closure α₀ ω) (R₁ ω) with hX₁
  set IsSymplecticLatticeComparison : characteristic_locus → mem_of_coordinate_extension w.D (N α₀ / K.Γ ^ 2) := fun ω => quotient_scale_coordinate (K.Γ ^ 2) (N₁ := N₁) (iterated_ratio_closure α₀ ω) (R₁ ω) with h_loc_12931
  obtain ⟨h_arg_8339, h_arg_12167⟩ := uniform_extension_of_indep hsN h_arg_13166 h_loc_4062 h_loc_3733 h_loc_18525 h_loc_5299
  set T1 := update_coordinate_family iterated_ratio_closure α₀ X₁ with pol_110
  have h_loc_23506 : siegel_uniformization_1 fun o => ((fun α => T1 α o), IsSymplecticLatticeComparison o) :=
    omit_coordinate_trace_identity iterated_ratio_closure α₀ (uniform_pair_iff.2 ⟨h_arg_8339, hOu, h_arg_12167⟩)
  have h_loc_21911 : p.1.ι (σ • (((K.Γ ^ 2 : ℕ) : 𝓞 L))) = 0 := by
    obtain ⟨k, hk⟩ := K.exists_place_index_pow
    have val_151 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have h0 : p.1.ι (((p.1.P : ℕ) : 𝓞 L)) = 0 := RingHom.mem_ker.1 (prime_mem_ker p.1.ι)
    have hP0 : (p.1.P : ℕ) ≠ 0 := p.1.P.2.ne_zero
    rw [K.frob, hk]
    simp only [place_index]
    rw [← pow_mul, Nat.cast_pow, map_pow, h0]
    simp [val_151, hP0]
  have h_loc_24612 : thi_100 (fun o => w.conjugate_integer_family 1 (iterated_ratio_closure α₀) o ≠ w.conjugate_integer_family 1 (T1 α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.conjugate_integer_family 1 IsSymplecticLatticeComparison o) ≤
      sc.τ / 4 := by
    have e := ratio_closure_observable (w.is_transcendence_basis_sum_elim 1) iterated_ratio_closure α₀ X₁
    have hp := residue_lift_uniformization (w.is_transcendence_basis_sum_elim 1) hsN h_arg_13166 h_loc_4062 h_loc_3733 h_loc_18525
    refine le_trans (le_of_eq ?_) (hp.trans h_arg_6882)
    congr 1
    funext o
    rw [show w.conjugate_integer_family 1 (T1 α₀) o = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X₁ o) from congrFun e o]
  have dA := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff T1 iterated_ratio_closure
    (fun α h => (update_field_heq_of_ne iterated_ratio_closure α₀ X₁ h).symm) (N α₀ / K.Γ ^ 2) IsSymplecticLatticeComparison h_arg_4534 (by rw [Function.update_self]; exact h_arg_4942)
    h_loc_23506 h_le_610 _ h_loc_21911 hls h_loc_24612
  obtain ⟨π, h_mem_300, h_arg_4451, h_arg_14276⟩ := exists_auxiliary_integer w.toMaskedCoefficientBounds w.radial_contraction.short w.radial_contraction.initial_index_pos_1 w.radial_contraction.initial_mass_le_extension p
    (by simpa [place_index] using K.lt_place_index)
  have hπ' : Ideal.span {π, ((K.Γ ^ 2 : ℕ) : 𝓞 L)} = RingHom.ker p.1.ι := by
    obtain ⟨k, hk⟩ := K.exists_place_index_pow
    have val_151 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have := h_arg_14276 (k * 2) (by omega)
    rw [hk, ← pow_mul, Nat.cast_pow]
    exact this
  have h_loc_11206 : Loc (exi_114 W (exi_114 (fun o α => iterated_ratio_closure α o) R₁)) := hW.exi_114 (h_le_610.1.exi_114 h_loc_3733.1)
  obtain ⟨is_regular_within_at, h_arg_3621, h_arg_12309⟩ := exists_independent_subset_rank_bound (mem_of_coordinate_extension w.D ρ × mem_of_coordinate_extension w.D (N α₀ / K.Γ ^ 2)) h_loc_11206
  set R : characteristic_locus → mem_of_coordinate_extension w.D ρ := fun ω => (is_regular_within_at ω).1 with hR
  set Z' : characteristic_locus → mem_of_coordinate_extension w.D (N α₀ / K.Γ ^ 2) := fun ω => (is_regular_within_at ω).2 with hZ'
  have h_loc_8600 : siegel_uniformization_1 (exi_114 R Z') := h_arg_3621
  obtain ⟨h_loc_7275, h_arg_8384, h_arg_10380⟩ := uniform_pair_iff.1 h_loc_8600
  have h_loc_738 : Indep R (exi_114 W (exi_114 (fun o α => iterated_ratio_closure α o) R₁)) :=
    h_arg_12309.mono (observable_of_factorization (fun t => t.1) fun _ => rfl) (FiniteMeasureModels.random_variable_relation_refl _)
  have h_loc_3824 : Indep (exi_114 (exi_114 W (exi_114 (fun o α => iterated_ratio_closure α o) R₁)) R) Z' :=
    ((show Indep (exi_114 W (exi_114 (fun o α => iterated_ratio_closure α o) R₁)) (exi_114 R Z') from h_arg_12309.symm).indep_pair_reassoc h_arg_10380).1
  set X₂ : characteristic_locus → mem_of_coordinate_extension w.D N₁ := fun ω => translate_coordinates (w.is_transcendence_basis_sum_elim 1) (X₁ ω) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (R ω)) with hX₂
  have h_loc_8264 : Indep X₁ (omit_coordinate iterated_ratio_closure α₀) := h_arg_12167.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _) (FiniteMeasureModels.random_variable_relation_refl _)
  have h_loc_16678 : siegel_uniformization_1 (exi_114 X₁ (omit_coordinate iterated_ratio_closure α₀)) := uniform_pair_iff.2 ⟨FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_arg_8339, hOu, h_loc_8264⟩
  have hQR : Indep (exi_114 X₁ (omit_coordinate iterated_ratio_closure α₀)) R :=
    (h_loc_738.mono (FiniteMeasureModels.random_variable_relation_refl _)
      (observable_of_factorization (fun b => (extend_residue_coordinates (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2,
        fun α : {α // α ≠ α₀} => b.2.1 α)) fun _ => rfl)).symm
  have h_loc_21072 : siegel_uniformization_1 (exi_114 X₂ (omit_coordinate iterated_ratio_closure α₀)) :=
    (Indep.finite_polynomial_system_estimate h_loc_16678 hQR fun r => Equiv.prodCongr
      (Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₁ (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) r))) (Equiv.refl _)).1
  have h_loc_16324 : siegel_uniformization_1 fun o => ((fun α => T1 α o), R o) :=
    omit_coordinate_trace_identity iterated_ratio_closure α₀ (finite_group_coordinate_comparison (uniform_pair_iff.2 ⟨h_loc_16678, h_loc_7275, hQR⟩))
  set adjoint_translation_formula := update_coordinate_family iterated_ratio_closure α₀ X₂ with polynomial_relation_iff
  have h_loc_12820 : siegel_uniformization_1 fun o α => adjoint_translation_formula α o := omit_coordinate_uniformization iterated_ratio_closure α₀ h_loc_21072
  have h_loc_24088 : p.1.ι (σ • π) = 0 := by
    rw [K.frob, RingHom.mem_ker.1 h_mem_300]
    exact zero_pow p.1.P.2.ne_zero
  have h_loc_6918 : Real.log (1 + NumberField.house (π : L)) ≤ sc.T ^ 2 := by
    refine le_trans (Real.log_le_log (by linarith [NumberField.house_nonneg (π : L)]) ?_) h_loc_14403
    have : NumberField.house (π : L) ≤ w.extension_set_of_finset * (place_index p : ℕ) := by simpa [place_index] using h_arg_4451
    linarith
  have extension_size_le : 0 ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  have hB : ∀ ω j, |(((w.is_transcendence_basis_sum_elim 1).repr (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (R ω)) j : ℤ) : ℝ)| ≤
      w.extension_set_of_finset * ((w.extension_set_of_finset * (place_index p : ℕ)) * (w.extension_set_of_finset * Fintype.card w.D * ρ)) := by
    intro ω j
    have h1 := (w.radial_contraction.house 1 (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (R ω))).1 j
    have h2 : NumberField.house (((π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (R ω) : 𝓞 L)) : L) ≤
        NumberField.house (π : L) * NumberField.house ((exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (R ω) : 𝓞 L) : L) := by
      push_cast
      exact NumberField.house_mul_le _ _
    have h3 := FlatUltrafilterModel.house_basis_sum_le w 1 (R ω)
    have h_loc_16092 : NumberField.house (π : L) ≤ w.extension_set_of_finset * (place_index p : ℕ) := by simpa [place_index] using h_arg_4451
    have h4 : NumberField.house (π : L) * NumberField.house ((exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (R ω) : 𝓞 L) : L) ≤
        (w.extension_set_of_finset * (place_index p : ℕ)) * (w.extension_set_of_finset * Fintype.card w.D * ρ) :=
      mul_le_mul h_loc_16092 h3 (NumberField.house_nonneg _) (by positivity)
    calc _ ≤ w.extension_set_of_finset * NumberField.house (((π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (R ω) : 𝓞 L)) : L) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h4) extension_size_le
  have h_loc_21670 : Indep X₁ fun ω => π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (R ω) :=
    h_loc_738.symm.mono (observable_of_factorization (fun b => extend_residue_coordinates (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2) fun _ => rfl)
      (observable_of_factorization (fun r => π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) r) fun _ => rfl)
  have h_loc_16472 : thi_100 (fun o => w.conjugate_integer_family 1 (adjoint_translation_formula α₀) o ≠ w.conjugate_integer_family 1 (T1 α₀) o + π * w.conjugate_integer_family 1 R o) ≤ sc.τ / 4 := by
    have e1 := ratio_closure_observable (w.is_transcendence_basis_sum_elim 1) iterated_ratio_closure α₀ X₁
    have e2 := ratio_closure_observable (w.is_transcendence_basis_sum_elim 1) iterated_ratio_closure α₀ X₂
    have hp := GaloisAction_12.modular_shift_error_bound (w.is_transcendence_basis_sum_elim 1) (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_arg_8339) h_loc_21670 hB
    refine le_trans (le_of_eq ?_) (hp.trans h_arg_9357)
    congr 1
    funext o
    rw [show w.conjugate_integer_family 1 (T1 α₀) o = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X₁ o) from congrFun e1 o,
      show w.conjugate_integer_family 1 (adjoint_translation_formula α₀) o = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X₂ o) from congrFun e2 o]
  have h_le_1636 := mv (Function.update N α₀ N₁) (Function.update N α₀ N₁) hA1 hA1 hS1 hS1 (fun α _ => rfl) T1 adjoint_translation_formula
    (fun α h => (update_field_heq_of_ne iterated_ratio_closure α₀ X₂ h).trans (update_field_heq_of_ne iterated_ratio_closure α₀ X₁ h).symm) ρ R h_arg_3607
    (by rw [Function.update_self]; exact h_arg_3780) h_loc_16324 h_loc_12820 π h_loc_24088 h_loc_6918 h_loc_16472
  have hNM : N α₀ = K.Γ ^ 2 * (N α₀ / K.Γ ^ 2) := (Nat.mul_div_cancel' hsN).symm
  have hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) = (((iterated_ratio_closure α₀ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) :=
    fun ω j => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (extend_residue_coordinates_mod hsN h_arg_13166 _ _ j)
  set L₀ : characteristic_locus → mem_of_coordinate_extension w.D (N α₀) := fun ω => transport_residue_coordinate (w.is_transcendence_basis_sum_elim 1) π (K.Γ ^ 2) (N α₀) (X₁ ω) (R ω) (Z' ω) with h_lt_952
  have hi : Indep (fun ω => (R ω, Z' ω))
      (fun ω => ((W ω, fun α : {α // α ≠ α₀} => iterated_ratio_closure α ω), iterated_ratio_closure α₀ ω, X₁ ω)) :=
    h_arg_12309.mono (observable_of_factorization (fun t => (t.1, t.2)) fun _ => rfl)
      (observable_of_factorization (fun b => ((b.1, fun α : {α // α ≠ α₀} => b.2.1 α), b.2.1 α₀,
        extend_residue_coordinates (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2)) fun _ => rfl)
  obtain ⟨h_arg_8004, h_arg_1749⟩ := residue_lift_of_span_ker p.1.ι (w.is_transcendence_basis_sum_elim 1) hπ' hNM h_arg_13166 h_lt_60 h_loc_4062 hX h_loc_8600 hE.2.1 hi hE
  have h_loc_23324 : siegel_uniformization_1 (exi_114 L₀ (omit_coordinate iterated_ratio_closure α₀)) :=
    uniform_pair_iff.2 ⟨h_arg_8004, hOu, h_arg_1749.mono (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.coordinate_pair_relation W _)⟩
  have h_loc_369 := siegel_uniformization_update iterated_ratio_closure α₀ h_loc_23324
  have h_loc_5911 : Indep (exi_114 X₂ (omit_coordinate iterated_ratio_closure α₀)) Z' :=
    h_loc_3824.mono (observable_of_factorization (fun v => (translate_coordinates (w.is_transcendence_basis_sum_elim 1) (extend_residue_coordinates (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2)
      (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) v.2), fun α : {α // α ≠ α₀} => v.1.2.1 α)) fun _ => rfl) (FiniteMeasureModels.random_variable_relation_refl _)
  have h_loc_23226 : siegel_uniformization_1 fun o => ((fun α => adjoint_translation_formula α o), Z' o) :=
    omit_coordinate_trace_identity iterated_ratio_closure α₀ (finite_group_coordinate_comparison (uniform_pair_iff.2 ⟨h_loc_21072, h_arg_8384, h_loc_5911⟩))
  have h_integrable_8 : Indep Z' fun ω => (X₁ ω, R ω) :=
    (h_loc_3824.mono (observable_of_factorization (fun v => (extend_residue_coordinates (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2, v.2)) fun _ => rfl)
      (FiniteMeasureModels.random_variable_relation_refl _)).symm
  have h_loc_14693 : thi_100 (fun o => w.conjugate_integer_family 1 (Function.update iterated_ratio_closure α₀ L₀ α₀) o ≠
      w.conjugate_integer_family 1 (adjoint_translation_formula α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.conjugate_integer_family 1 Z' o) ≤ sc.τ / 4 := by
    have e2 := ratio_closure_observable (w.is_transcendence_basis_sum_elim 1) iterated_ratio_closure α₀ X₂
    have hp := coordinate_interpolation_bound (w.is_transcendence_basis_sum_elim 1) π hNM h_arg_13166 h_arg_8384 h_integrable_8
    refine le_trans (le_of_eq ?_) (hp.trans h_arg_6882)
    congr 1
    funext o
    rw [Function.update_self, show w.conjugate_integer_family 1 (adjoint_translation_formula α₀) o = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X₂ o) from congrFun e2 o]
  have bounded_relation_complexity_of_projection := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff adjoint_translation_formula (Function.update iterated_ratio_closure α₀ L₀)
    (fun α h => by rw [Function.update_of_ne h]; exact (update_field_heq_of_ne iterated_ratio_closure α₀ X₂ h).symm) (N α₀ / K.Γ ^ 2) Z' h_arg_4534
    (by rw [Function.update_self]; exact h_arg_4942) h_loc_23226 h_loc_369 _ h_loc_21911 hls h_loc_14693
  refine ⟨L₀, h_arg_8004, ?_, h_arg_1749, ?_⟩
  · funext o
    exact coordinate_lift_of_dvd p.1.ι (w.is_transcendence_basis_sum_elim 1) hπ' hNM h_arg_13166 (hX o) (R o) (Z' o)
  · have t1 := dist_triangle (w.map_105 p (K.U.small_range_observable N hN (Function.update iterated_ratio_closure α₀ L₀)))
      (w.map_105 p (K.U.small_range_observable (Function.update N α₀ N₁) hA1 adjoint_translation_formula)) (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure))
    have t2 := dist_triangle (w.map_105 p (K.U.small_range_observable (Function.update N α₀ N₁) hA1 adjoint_translation_formula))
      (w.map_105 p (K.U.small_range_observable (Function.update N α₀ N₁) hA1 T1)) (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure))
    rw [dist_comm] at dA
    linarith

end com_125.Field.Quantitative_1.subspace_bound_condition

module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.UniformizationCoordinateBound_M75362

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.FieldCovolume
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_witt_family_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b : ι → galois_weight_type L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
      (H : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.EncodingSizeBounds m (b i) (q i)) → (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      siegel_uniformization_1 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      dist (E.residue_family_element b q X ⊞₂ witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω))
        (E.residue_family_element b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂
          witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 6, ?_⟩
  intro E hE ι _ _ m r b q _ X D H hι hr h_loc_9256 h_loc_23479 h_arg_12887 hU
  obtain ⟨hcR, hZc, -⟩ := hE
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have adj_101 : 0 < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ map_zeta_ratio (by omega)) hZc
  have hc : 1 ≤ E.nat_matrix_to_real := by omega
  have hXD : siegel_uniformization_1 (exi_114 (fun o (i : ι) => X i o) (fun o (i : ι) => D i o)) := by
    have h2 := FiniteMeasureModels.siegel_uniformization_comp_equiv hU (Equiv.prodAssoc _ _ _).symm
    exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun o (i : ι) => H i o) h2
  have h_loc_2139 : ∀ i, siegel_uniformization_1 (exi_114 (X i) (D i)) := fun i => by
    have hb := prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun i => mem_of_coordinate_extension E.w.D (q i)) i).prodMap
      (Pi.evalAddMonoidHom (fun _ : ι => mem_of_coordinate_extension E.w.D (E.P ^ r)) i))
      (fun p => ⟨(Pi.single i p.1, Pi.single i p.2), by simp⟩)
    exact Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.comp hXD hb
  have hX' : ∀ i, siegel_uniformization_1 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) := fun i =>
    ProductMeasure.uniformization_coordinate_bound (h_loc_2139 i)
  have hH : Ari_102.PrimeLocalAnalysis.H (fun o (i : ι) => D i o) ≤ E.sc.T ^ 2 := by
    rw [siegel_uniformization_1.H (FiniteMeasureModels.uniformization_right hXD)]
    have hcard : (Fintype.card (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) : ℝ) =
        (((E.P : ℝ) ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [ZMod.card, com_125.Field.mem_of_coordinate_extension]
    rw [hcard, Real.log_pow, Real.log_pow, Real.log_pow]
    have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by
      have : 1 ≤ E.P := le_trans (by norm_num) E.five_le_of_matrix_bound
      exact_mod_cast this
    have h_le_110 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    have h_le_3633 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
      have hlo_148 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := by simpa [BlowupSequenceOpenCover.P] using E.pow_le
      have h2 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
        Real.log_le_log (by positivity) hlo_148
      rw [Real.log_pow] at h2
      exact h2.trans (Real.log_le_self (by linarith))
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log (E.P : ℝ)))
        = (Fintype.card ι : ℝ) * r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ κ * E.Z ^ 3 * E.Z := by
          have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
          have h1 : (Fintype.card ι : ℝ) * r ≤ E.Z ^ κ * E.Z ^ 3 :=
            mul_le_mul hι hr (by positivity) (by positivity)
          exact mul_le_mul h1 h_le_3633 h0 (by positivity)
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + k + 6) := pow_le_pow_right₀ map_zeta_ratio (by omega)
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_loc_1740 : ∀ i, thi_100 (fun o => E.w.conjugate_integer_family 1 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) o ≠
      (1 : 𝓞 L) * E.w.conjugate_integer_family 1 (X i) o + (fun (i : ι) (z : ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) =>
        -(com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (z i))) i ((fun o (i : ι) => D i o) o)) ≤ E.sc.τ / 8 := by
    intro i
    have hind : Ari_102.PrimeLocalAnalysis.Indep (X i) (fun ω => -(com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (D i ω))) :=
      (uniform_pair_iff.1 (h_loc_2139 i)).2.2.mono (fun ω ω' h => h) (fun ω ω' h => by rw [h])
    have hB : ∀ ω j, |(((E.w.is_transcendence_basis_sum_elim 1).repr (-(com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (D i ω))) j : ℤ) : ℝ)| ≤
        ((E.P ^ r : ℕ) : ℝ) := by
      intro ω j
      rw [map_neg, Finsupp.neg_apply, ProductMeasure.integer_lift_apply]
      have := (D i ω j).val_lt
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast this.le
    have hp := com_125.Field.Quantitative_1.subspace_bound_condition.GaloisAction_12.modular_shift_error_bound (E.w.is_transcendence_basis_sum_elim 1)
      (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (h_loc_2139 i)) hind hB
    refine le_trans (le_of_eq ?_) (hp.trans (ProductMeasure.log_parameter_bound E (h_loc_23479 i) hc hZT))
    congr 1
    funext ω
    simp only [com_125.Field.Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, one_mul, ProductMeasure.translate_coordinates_neg (E.w.is_transcendence_basis_sum_elim 1), ← sub_eq_add_neg]
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    le_trans hι (le_trans (pow_le_pow_right₀ map_zeta_ratio (by omega : κ ≤ κ + k + 6)) hZc)
  have key := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_sum_family E.ℛ hν hc
    (fun i => ⟨(h_loc_9256 i).1, (h_loc_9256 i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (h_loc_9256 i).2.2.2.1⟩)
    (fun i => (h_loc_9256 i).2.2.2.2) (fun i => (h_loc_9256 i).2.2.2.2) (X := X)
    (X' := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) hXD hX' hH (fun _ => 1)
    (fun _ => Or.inl rfl) (fun i z => -(com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (z i))) h_loc_1740
  unfold BlowupSequenceOpenCover.residue_family_element
  rw [dist_comm]
  refine key.trans ?_
  obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.log_terms_le_fractional_powers
  have h_diff : 0 ≤ E.Z := by linarith
  have h_mem_1604 : E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ E.nat_matrix_to_real := by
    calc E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ k * E.sc.T ^ 2 := by gcongr
      _ = E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 (by omega)
  have h_lt_1098 : 0 < E.Z ^ k := by positivity
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ ≤ (E.Z ^ k * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ = (E.Z ^ k)⁻¹ := by field_simp

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.FieldCovolume

end

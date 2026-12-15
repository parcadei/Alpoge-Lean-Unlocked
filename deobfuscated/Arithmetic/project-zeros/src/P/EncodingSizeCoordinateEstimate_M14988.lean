module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.PolarFamilyComparison_M02951
public import P.UniformizedPolarFamilyBound_M00967
public import P.ResidueAlgebraMapMul_M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticCounting
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem encoding_size_coordinate_estimate (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → galois_weight_type L)
    (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)) (blo_104 : E.coordinate_extension_condition X)
    (ha : ∀ z, E.EncodingSizeBounds m (a z) (q z)) (x : ι) :
    E.residue_family_element a q X = E.ℛ.pow_100 (a x) (q x) (X x) ⊞₂
      E.residue_family_element (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1) := by
  have h_loc_15161 : ∀ z, siegel_uniformization_1 (X z) := fun z => ((joint_iff_marginals_and_independence (E := X)).1 blo_104).1 z
  have hT : ∀ z, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a z) :=
    fun z => ⟨(ha z).1, (ha z).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (ha z).2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun z => E.ℛ.pow_100 (a z) (q z) (X z) with hy
  have hN : ∀ z, mem_polar_cone_1 (y z) := fun z => E.ℛ.preserved_under_nonneg_shift (X z) (hT z) (ha z).2.2.2.2 (h_loc_15161 z)
  have hF : ∀ z, bou_100 (X z) (y z) := fun z => E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (h_loc_15161 z)
  let e : Option {z // z ≠ x} ≃ ι := Equiv.optionSubtypeNe x
  have h_loc_19144 : siegel_uniformization_1 (fun o (i : Option {z // z ≠ x}) => X (e i) o) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv blo_104 (Equiv.piCongrLeft (fun z => mem_of_coordinate_extension E.w.D (q z)) e).symm
  have h1 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_polar_family blo_104 y hN hF e
  have h2 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_estimate h_loc_19144 (y ∘ e) (fun i => hN (e i)) (fun i => hF (e i))
  unfold BlowupSequenceOpenCover.residue_family_element
  rw [← h1, h2]
  rfl

theorem witt_affine_coordinate_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ) (z : E.w.W.M.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a i) (q i)) →
      siegel_uniformization_1 (fun ω => ((fun i => X i ω), V ω)) → E.ultrafilter_bounded z → bou_100 V z →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := BlowupSequenceOpenCover.exists_annihilator_mod_principal (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := BlowupSequenceOpenCover.joint_coordinate_measure (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ν _ _ m a q _ X Γ _ V z hν h_loc_9256 h_loc_2253 hz hzV
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_max_right _ _)
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.number_field_measure_eq
  have h_le_1571 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg h_diff.le κ
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  suffices H : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → galois_weight_type L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a' i) (q' i)) →
      siegel_uniformization_1 (fun ω => ((fun i => X' i ω), V ω)) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a' q' X')) (E.S.dist_le_of_rare_residue_error z) ≤ (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := H _ a q X le_rfl hν h_loc_9256 h_loc_2253
    have h2 : (Fintype.card ν : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hν hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h_diff.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X' hc _ _ _
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hc
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.residue_family_element a' q' X' = 0 := by
      unfold BlowupSequenceOpenCover.residue_family_element
      simp [prime_power_fiber_scaling_finset_sum]
    have hr : E.S.dist_le_of_rare_residue_error (0 : E.w.W.M.F) = 0 := by
      have h := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value (S := E.S) (0 : E.w.W.M.F)
      simp only [isi_100, dist_self] at h
      exact dist_eq_zero.mp h
    rw [hs, hr, h0, Nat.cast_zero, zero_mul]
    simp only [matrix_family_bilinear_form, isi_100, dist_self]
    rw [dist_comm]
    norm_num
  | succ n ih =>
    intro ν' _ _ a' q' _ X' hc hν' hF hU
    rcases isEmpty_or_nonempty ν' with hem | eva_108
    · exact ih a' q' X' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF hU
    obtain ⟨x⟩ := eva_108
    have blo_104 : E.coordinate_extension_condition X' := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun ω i => X' i ω) (E' := V) hU
    have h_loc_874 := encoding_size_coordinate_estimate E m a' q' X' blo_104 hF x
    let T' : characteristic_locus → ∀ z : {z // z ≠ x}, mem_of_coordinate_extension E.w.D (q' z.1) := fun ω z => X' z.1 ω
    have hP : siegel_uniformization_1 (fun ω => (X' x ω, (T' ω, V ω))) :=
      FiniteMeasureModels.siegel_uniformization_comp_equiv hU ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => mem_of_coordinate_extension E.w.D (q' z)))
        (Equiv.refl Γ)).trans (Equiv.prodAssoc _ _ _))
    have hU' : siegel_uniformization_1 (fun ω => ((fun z : {z // z ≠ x} => X' z.1 ω), V ω)) :=
      FiniteMeasureModels.uniformization_right (E := X' x) (E' := fun ω => (T' ω, V ω)) hP
    have hJs : E.coordinate_extension_condition (fun z : {z // z ≠ x} => X' z.1) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := T') (E' := V) hU'
    have hXs : ∀ z : {z // z ≠ x}, siegel_uniformization_1 (X' z.1) :=
      fun z => ((joint_iff_marginals_and_independence (E := fun z : {z // z ≠ x} => X' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have h_mem_563 := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1) (by omega) hcs
      (fun z => hF z.1) hU'
    have hT : ∀ z, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (hF z).2.2.2.1⟩
    have h_loc_19559 : bou_100 (fun ω => (T' ω, V ω))
        (E.residue_family_element (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) :=
      (ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_set_family hJs _
        (fun z => E.ℛ.preserved_under_nonneg_shift (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have h_loc_17331 : bou_100 (fun ω => (T' ω, V ω)) z := hzV.mono (fun o o' h => congrArg Prod.snd h)
    have htS : E.ultrafilter_bounded (E.residue_family_element (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) := by
      have ht := hTS E h_loc_11752 (μ := Empty) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X' z.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs
        (by simpa using h_le_1571) (fun z => hF z.1) hXs (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl)
        (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, prime_power_fiber_scaling_finset_sum Finset.univ u = 0 := fun u => by simp [prime_power_fiber_scaling_finset_sum]
      simp only [one_smul, h0, MetricCone.box_zero_eq_top] at ht
      exact ht
    have hs := hST E h_loc_9427 m (q' x) (a' x) (X' x) (fun ω => (T' ω, V ω)) _ z (hF x) hP h_loc_19559 h_loc_17331 htS hz
    rw [h_loc_874]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticCounting

end

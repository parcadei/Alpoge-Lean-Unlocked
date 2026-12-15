module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.PolarFamilyComparison_M02951
public import P.UniformizedPolarFamilyBound_M00967
public import P.ResidueAlgebraMapMul_M37888
public import P.SumCharacterMap_M52599

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDensity_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem encoding_size_estimate_1 (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → galois_weight_type L)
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

theorem log_card_coordinate_maps_le (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (κ r : ℕ)
    (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) (hr : (r : ℝ) ≤ E.Z ^ 3) :
    Real.log (Fintype.card (ι → mem_of_coordinate_extension E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hD : Nonempty E.w.D := E.w.ω.index_nonempty
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have h_loc_13041 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP : (E.P : ℝ) ≤ E.Z := (le_self_pow₀ (by linarith) Fintype.card_ne_zero).trans h_loc_13041
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP2 _
    linarith
  have h_le_110 : Real.log E.P ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcard : (Fintype.card (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) : ℝ) =
      ((E.P : ℝ) ^ r) ^ (Fintype.card E.w.D * Fintype.card ι) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
    push_cast
    ring
  rw [hcard, Real.log_pow, Real.log_pow]
  have hle_124 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h_diff : 0 ≤ E.Z := by linarith
  calc ((Fintype.card E.w.D * Fintype.card ι : ℕ) : ℝ) * (r * Real.log E.P)
      = (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log E.P)) := by push_cast; ring
    _ ≤ E.Z ^ κ * (E.Z * (E.Z ^ 3 * E.Z)) := by
        gcongr
    _ = E.Z ^ (κ + 5) := by ring

theorem exists_witt_extension_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b : ι → galois_weight_type L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
      (H : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.EncodingSizeBounds m (b i) (q i)) → (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      siegel_uniformization_1 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q X)) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω))) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := BlowupSequenceOpenCover.exists_annihilator_mod_principal (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := BlowupSequenceOpenCover.joint_coordinate_measure (L := L) (κ + 5)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r b q _ X D H hι hr hb _ _ hU
  haveI : E.w.W.IsDense := Ext.is_dense_of_hypotheses E.w.toExt
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_max_right _ _)
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  have h0 : ∀ u : Empty → E.w.W.M.F, prime_power_fiber_scaling_finset_sum Finset.univ u = 0 := fun u => by simp [prime_power_fiber_scaling_finset_sum]
  have h_loc_6837 : E.S.dist_le_of_rare_residue_error (0 : E.w.W.M.F) = 0 := by
    have h := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value (S := E.S) (0 : E.w.W.M.F)
    simp only [isi_100, dist_self] at h
    exact dist_eq_zero.mp h
  set mul_eq_zero_1 : characteristic_locus → (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with h_loc_20087
  obtain ⟨-, h_loc_8322, -⟩ := uniform_pair_iff.1 hU
  obtain ⟨h_loc_14607, -, -⟩ := uniform_pair_iff.1 h_loc_8322
  set BoundedIntegralSolution := witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω) with h_finite_24
  have h_loc_604 : bou_100 mul_eq_zero_1 BoundedIntegralSolution := (bounded_parameter_set_of_loc h_loc_14607.1).mono (fun o o' h => congrArg Prod.fst h)
  have h_loc_6506 : E.ultrafilter_bounded BoundedIntegralSolution := by
    have ht := hTS E h_loc_11752 (ν := Empty) (μ := Unit) m (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
      (fun _ => ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) (fun _ ω i => D i ω) (fun _ => 0) (fun _ => 1)
      (by simp; positivity) (by simp; exact one_le_pow₀ map_zeta_ratio) (fun j => j.elim) (fun j => j.elim)
      (fun _ => h_loc_14607) (fun _ => log_card_coordinate_maps_le E κ r hι hr) (fun j => j.elim) (fun _ => le_rfl)
    simp only [one_smul, h0, MetricCone.zero_box_add_1, PrimeLocalAnalysis.sum_character_const, Finset.card_univ, Fintype.card_unit,
      Nat.cast_one] at ht
    rw [h_finite_24]
    exact ht
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → galois_weight_type L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a' i) (q' i)) →
      siegel_uniformization_1 (fun ω => ((fun i => X'' i ω), mul_eq_zero_1 ω)) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a' q' X'')) (E.S.dist_le_of_rare_residue_error BoundedIntegralSolution) ≤ (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ b q X le_rfl hι hb hU
    have h2 : (Fintype.card ι : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hι hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h_diff.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X'' hcd _ _ _
    have hc0 : Fintype.card ν' = 0 := Nat.le_zero.mp hcd
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp hc0
    have hs : E.residue_family_element a' q' X'' = 0 := by
      unfold BlowupSequenceOpenCover.residue_family_element
      simp [prime_power_fiber_scaling_finset_sum]
    rw [hs, h_loc_6837, hc0, Nat.cast_zero, zero_mul]
    simp only [matrix_family_bilinear_form, isi_100, dist_self]
    rw [dist_comm]
    norm_num
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF h_ne_zero_462
    rcases isEmpty_or_nonempty ν' with hem | eva_108
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF h_ne_zero_462
    obtain ⟨x⟩ := eva_108
    have blo_104 : E.coordinate_extension_condition X'' := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun ω i => X'' i ω) (E' := mul_eq_zero_1) h_ne_zero_462
    have h_loc_874 := encoding_size_estimate_1 E m a' q' X'' blo_104 hF x
    let T' : characteristic_locus → (∀ z : {z // z ≠ x}, mem_of_coordinate_extension E.w.D (q' z.1)) × _ := fun ω => ((fun z => X'' z.1 ω), mul_eq_zero_1 ω)
    have hP : siegel_uniformization_1 (fun ω => (X'' x ω, T' ω)) :=
      FiniteMeasureModels.siegel_uniformization_comp_equiv h_ne_zero_462 ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => mem_of_coordinate_extension E.w.D (q' z)))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    have double_le_scaled_pow : siegel_uniformization_1 (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), mul_eq_zero_1 ω)) :=
      FiniteMeasureModels.uniformization_right (E := X'' x) (E' := T') hP
    have hJs : E.coordinate_extension_condition (fun z : {z // z ≠ x} => X'' z.1) :=
      FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun ω (z : {z // z ≠ x}) => X'' z.1 ω) (E' := mul_eq_zero_1) double_le_scaled_pow
    have hXs : ∀ z : {z // z ≠ x}, siegel_uniformization_1 (X'' z.1) :=
      fun z => ((joint_iff_marginals_and_independence (E := fun z : {z // z ≠ x} => X'' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have h_mem_563 := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) (by omega) hcs
      (fun z => hF z.1) double_le_scaled_pow
    have hT : ∀ z, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (hF z).2.2.2.1⟩
    set com_108 := E.residue_family_element (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) with h_mem_588
    have h_loc_19559 : bou_100 T' com_108 :=
      (ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_set_family hJs _
        (fun z => E.ℛ.preserved_under_nonneg_shift (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have h_loc_9290 : bou_100 T' BoundedIntegralSolution := h_loc_604.mono (fun o o' h => congrArg Prod.snd h)
    have h_loc_7232 : E.ultrafilter_bounded com_108 := by
      have ht := hTS E h_loc_11752 (μ := Empty) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X'' z.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0)
        (hcs.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))) (by simp; positivity)
        (fun z => hF z.1) hXs (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      simp only [one_smul, h0, MetricCone.box_zero_eq_top] at ht
      rw [h_mem_588]
      unfold BlowupSequenceOpenCover.residue_family_element
      exact ht
    have hs := hST E h_loc_9427 m (q' x) (a' x) (X'' x) T' com_108 BoundedIntegralSolution (hF x) hP h_loc_19559 h_loc_9290 h_loc_7232 h_loc_6506
    rw [h_loc_874]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDensity_2

end

module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.PolarFamilyComparison_M02951
public import P.UniformizedPolarFamilyBound_M00967
public import P.OneLeLowerScale_M82776
public import P.ResidueSpecializationApply_M88534
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.SumCharacterMap_M52599

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bounded_parameter_set_finset_sum_character_2 (E : BlowupSequenceOpenCover L) {Γ : Type} {Z : characteristic_locus → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, bou_100 Z (u i)) : bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  suffices h : ∀ l : List σ, bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => pri_109 g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ModularMeasure_3.exists_uniform_witt_bound_1 (hu x) ih

theorem encoding_coordinate_bound (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → galois_weight_type L)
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

theorem log_card_equivariant_maps_le (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (κ r : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hr : (r : ℝ) ≤ E.Z ^ 3) : Real.log (Fintype.card (ι → mem_of_coordinate_extension E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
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

theorem exists_witt_coordinate_threshold : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → galois_weight_type L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
      (H : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.EncodingSizeBounds m (b i) (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      siegel_uniformization_1 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (fun i => E.combine_residues_mod_target r (D i) (H i) E.top))) ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (fun i => E.combine_residues_mod_target r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := BlowupSequenceOpenCover.exists_annihilator_mod_principal (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := BlowupSequenceOpenCover.joint_coordinate_measure (L := L) (κ + 5)
  obtain ⟨c₃, h_le_13⟩ := AdelicMeasure_10.small_range_of_differential_data (L := L)
  obtain ⟨c₄, h_loc_10601⟩ := NumberFieldIntegration_1.uniform_slice_pair (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc h_le_8100 htop hU
  haveI : E.w.W.IsDense := Ext.is_dense_of_hypotheses E.w.toExt
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_ne_zero_608 : E.AffineRelationSystem c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_le_1571 : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 5) :=
    hι.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set mul_eq_zero_1 : characteristic_locus → (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with h_loc_20087
  obtain ⟨h_loc_20584, h_loc_8322, h_arg_3836⟩ := uniform_pair_iff.1 hU
  obtain ⟨h_loc_14607, h_loc_19585, h_arg_10211⟩ := uniform_pair_iff.1 h_loc_8322
  have hU' : siegel_uniformization_1 (fun ω => ((fun i => fun j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))), mul_eq_zero_1 ω)) := by
    let e : ((∀ i, mem_of_coordinate_extension E.w.D (q i)) × (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))) ≃
        ((∀ i, mem_of_coordinate_extension E.w.D (q i)) × (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv hU e
  have h_linIndep_34 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ map_zeta_ratio (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have h_loc_7275 : ∀ i, siegel_uniformization_1 (E.combine_residues_mod_target r (D i) (H i) E.top) := by
    intro i
    refine h_loc_10601 E h_ne_zero_608 r (D i) (H i) hr (uniform_pair_iff.2 ⟨((joint_iff_marginals_and_independence (E := D)).1 h_loc_14607).1 i,
      ((joint_iff_marginals_and_independence (E := H)).1 h_loc_19585).1 i, ?_⟩)
    exact h_arg_10211.mono (fun o o' h => congrFun h i) (fun o o' h => congrFun h i)
  have h_loc_18759 : ∀ i, E.EncodingSizeBounds m (c i) E.top := by
    intro i
    obtain ⟨h1, h2, h3, h_mem_1067, -⟩ := hc i
    have h_le_468 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h_loc_10654 : q i ≤ E.top :=
      (Nat.le_mul_of_pos_right (q i) (Nat.pos_of_ne_zero (NeZero.ne E.Υ))).trans (htop i)
    have hq : (q i : ℝ) ≤ E.top := by exact_mod_cast h_loc_10654
    obtain ⟨s1, s2, -⟩ := h_le_8100 i
    have h_loc_23778 : E.RelativeDifferentialPointData m r E.top := ⟨s1.trans hq, s2.trans h_loc_10654, Or.inr rfl⟩
    exact ⟨h1, h2, h3, h_mem_1067, h_le_13 E h_loc_13482 m r E.top h1 h3 h2 hr h_loc_23778⟩
  have h_loc_6340 : ∀ i, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (hc i).2.2.2.1⟩
  set v := E.residue_family_element c (fun _ => E.top) (fun i => E.combine_residues_mod_target r (D i) (H i) E.top) with wed_100
  have h_loc_16187 : bou_100 mul_eq_zero_1 v := by
    refine bounded_parameter_set_finset_sum_character_2 E _ _ fun i => ?_
    refine (E.ℛ.fix _ (h_loc_6340 i) (h_loc_18759 i).2.2.2.2 (h_loc_7275 i)).mono ?_
    intro o o' h
    have hD : D i o = D i o' := congrFun (congrArg Prod.fst h) i
    have hH : H i o = H i o' := congrFun (congrArg Prod.snd h) i
    show E.combine_residues_mod_target r (D i) (H i) E.top o = E.combine_residues_mod_target r (D i) (H i) E.top o'
    unfold BlowupSequenceOpenCover.combine_residues_mod_target BlowupSequenceOpenCover.exists_residue_specialization
    simp only [Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, hD, hH]
  have h_loc_17048 : E.ultrafilter_bounded v := by
    have ht := hTS E h_loc_11752 (μ := Empty) m c (fun _ => E.top) (fun i => E.combine_residues_mod_target r (D i) (H i) E.top)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) h_le_1571 (by simp; positivity) h_loc_18759 h_loc_7275
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, prime_power_fiber_scaling_finset_sum Finset.univ u = 0 := fun u => by simp [prime_power_fiber_scaling_finset_sum]
    simp only [one_smul, h0, MetricCone.box_zero_eq_top] at ht
    exact ht
  set BoundedIntegralSolution := witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω) with h_finite_24
  have h_loc_604 : bou_100 mul_eq_zero_1 BoundedIntegralSolution := (bounded_parameter_set_of_loc h_loc_14607.1).mono (fun o o' h => congrArg Prod.fst h)
  have h_loc_834 : mem_polar_cone_1 BoundedIntegralSolution := mem_polar_cone_of_local h_loc_14607.1
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → galois_weight_type L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a' i) (q' i)) →
      siegel_uniformization_1 (fun ω => ((fun i => X'' i ω), mul_eq_zero_1 ω)) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a' q' X'' ⊞₂ BoundedIntegralSolution)) (E.S.dist_le_of_rare_residue_error v) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error BoundedIntegralSolution) (E.S.dist_le_of_rare_residue_error v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) le_rfl hι hb hU'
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
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hcd
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.residue_family_element a' q' X'' = 0 := by
      unfold BlowupSequenceOpenCover.residue_family_element
      simp [prime_power_fiber_scaling_finset_sum]
    rw [hs, MetricCone.zero_box_add_1, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF h_ne_zero_462
    rcases isEmpty_or_nonempty ν' with hem | eva_108
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF h_ne_zero_462
    obtain ⟨x⟩ := eva_108
    have blo_104 : E.coordinate_extension_condition X'' := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun ω i => X'' i ω) (E' := mul_eq_zero_1) h_ne_zero_462
    have h_loc_874 := encoding_coordinate_bound E m a' q' X'' blo_104 hF x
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
    have h_loc_5388 : bou_100 T' v := h_loc_16187.mono (fun o o' h => congrArg Prod.snd h)
    have h_loc_12542 : siegel_uniformization_1 (X'' x) := ((joint_iff_marginals_and_independence (E := X'')).1 blo_104).1 x
    have h_le_3333 : mem_polar_cone_1 (E.ℛ.pow_100 (a' x) (q' x) (X'' x)) := E.ℛ.preserved_under_nonneg_shift (X'' x) (hT x) (hF x).2.2.2.2 h_loc_12542
    have h_ne_zero_818 : bou_100 (X'' x) (E.ℛ.pow_100 (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 h_loc_12542
    have h_loc_20502 := (indep_dist_and_assoc (uniform_pair_iff.1 hP).2.2 h_le_3333 h_ne_zero_818 h_loc_19559 h_loc_9290).2
    have h_loc_7232 : E.ultrafilter_bounded (com_108 ⊞₂ BoundedIntegralSolution) := by
      have ht := hTS E h_loc_11752 (μ := Unit) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X'' z.1) (fun _ => ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) (fun _ ω i => D i ω) (fun _ => 1) (fun _ => 1)
        (hcs.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))) (by simp; exact one_le_pow₀ map_zeta_ratio)
        (fun z => hF z.1) hXs (fun _ => h_loc_14607) (fun _ => log_card_equivariant_maps_le E κ r hι hr) (fun _ => le_rfl)
        (fun _ => le_rfl)
      simp only [one_smul, PrimeLocalAnalysis.sum_character_const, Finset.card_univ, Fintype.card_unit, Nat.cast_one] at ht
      rw [h_mem_588, h_finite_24]
      unfold BlowupSequenceOpenCover.residue_family_element
      exact ht
    have hs := hST E h_loc_9427 m (q' x) (a' x) (X'' x) T' (com_108 ⊞₂ BoundedIntegralSolution) v (hF x) hP (ModularMeasure_3.exists_uniform_witt_bound_1 h_loc_19559 h_loc_9290)
      h_loc_5388 h_loc_7232 h_loc_17048
    rw [h_loc_874, ← h_loc_20502]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_7

end

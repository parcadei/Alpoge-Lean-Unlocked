module
public import P.CombineCoordinateFamilies_M58192
public import P.ExistsUniformWittBound_M26608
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
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_12

theorem bounded_parameter_set_finset_sum_character_2 (E : BlowupSequenceOpenCover L) {Γ : Type} {Z : characteristic_locus → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, bou_100 Z (u i)) : bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  suffices h : ∀ l : List σ, bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => pri_109 g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ModularMeasure_3.exists_uniform_witt_bound_1 (hu x) ih

end NumberFieldMeasure_12

namespace NumberFieldMeasure_12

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

end NumberFieldMeasure_12

namespace NumberFieldMeasure_15

theorem coordinate_moduli_estimate : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → galois_weight_type L) (s : galois_weight_type L) (G : Matrix ι ι ℤ)
      (coordinate_field_condition_var h_loc_24982 : ι → ℕ) [∀ i, NeZero (coordinate_field_condition_var i)] [∀ i, NeZero (h_loc_24982 i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)) (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.EncodingSizeBounds m (a i) (coordinate_field_condition_var i)) → (∀ i, E.EncodingSizeBounds m s (h_loc_24982 i)) → (∀ i, E.EncodingSizeBounds m (c i) E.top) →
      (∀ i, E.P ^ r ∣ coordinate_field_condition_var i) → (∀ i, E.P ^ r ∣ h_loc_24982 i) → (∀ i, h_loc_24982 i * E.Υ ≤ coordinate_field_condition_var i) → (∀ i, coordinate_field_condition_var i * E.Υ ≤ E.top) →
      siegel_uniformization_1 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var (fun i => combine_coordinate_families (X i) (D i)) ⊞₂ E.residue_family_element (fun _ => s) h_loc_24982 D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r D H))) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) h_loc_24982 D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r D H))) +
          (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := BlowupSequenceOpenCover.exists_annihilator_mod_principal (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := BlowupSequenceOpenCover.joint_coordinate_measure (L := L) (κ + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r a c s G coordinate_field_condition_var h_loc_24982 _ _ X D H hι hr _ dif_105 ha hs hc _ h_loc_22298 _ _ hU
  haveI : E.w.W.IsDense := Ext.is_dense_of_hypotheses E.w.toExt
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_max_right _ _)
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_le_1571 : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 1) :=
    hι.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set mul_eq_zero_1 : characteristic_locus → (∀ i, mem_of_coordinate_extension E.w.D (h_loc_24982 i)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with h_loc_20087
  obtain ⟨_, h_loc_8322, _⟩ := uniform_pair_iff.1 hU
  obtain ⟨h_loc_14607, _, _⟩ := uniform_pair_iff.1 h_loc_8322
  have h_loc_20039 : ∀ i, siegel_uniformization_1 (D i) := fun i => ((joint_iff_marginals_and_independence (E := D)).1 h_loc_14607).1 i
  have hU' : siegel_uniformization_1 (fun ω => ((fun i => combine_coordinate_families (X i) (D i) ω), mul_eq_zero_1 ω)) := by
    let e : ((∀ i, mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) × (∀ i, mem_of_coordinate_extension E.w.D (h_loc_24982 i)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))) ≃
        ((∀ i, mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) × (∀ i, mem_of_coordinate_extension E.w.D (h_loc_24982 i)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (coordinate_field_condition_var i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (coordinate_field_condition_var i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv hU e
  have h_linIndep_34 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ map_zeta_ratio (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have h_loc_4062 : E.coordinate_extension_condition (witt_matrix_coordinates E G r D H) := ResidueRepresentatives.slice_coordinate_family_bound E G r D H h_linIndep_34 h_loc_22298 dif_105 h_loc_8322
  have h_loc_7275 : ∀ i, siegel_uniformization_1 (witt_matrix_coordinates E G r D H i) := fun i => ((joint_iff_marginals_and_independence (E := witt_matrix_coordinates E G r D H)).1 h_loc_4062).1 i
  have h_loc_6340 : ∀ i, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (hc i).2.2.2.1⟩
  have h_loc_23778 : ∀ i, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m s :=
    fun i => ⟨(hs i).1, (hs i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (hs i).2.2.2.1⟩
  set v := E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r D H) with wed_100
  have h_loc_16187 : bou_100 mul_eq_zero_1 v := by
    refine NumberFieldMeasure_12.bounded_parameter_set_finset_sum_character_2 E _ _ fun i => ?_
    refine (E.ℛ.fix _ (h_loc_6340 i) (hc i).2.2.2.2 (h_loc_7275 i)).mono ?_
    intro o o' h
    have hD : ∀ j, D j o = D j o' := fun j => congrFun (congrArg Prod.fst h) j
    have hH : ∀ j, H j o = H j o' := fun j => congrFun (congrArg Prod.snd h) j
    show witt_matrix_coordinates E G r D H i o = witt_matrix_coordinates E G r D H i o'
    unfold witt_matrix_coordinates BlowupSequenceOpenCover.matrix_prime_power_coordinates BlowupSequenceOpenCover.exists_residue_specialization
    simp only [Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, hD, hH]
  have h_loc_17048 : E.ultrafilter_bounded v := by
    have ht := hTS E h_loc_11752 (μ := Empty) m c (fun _ => E.top) (witt_matrix_coordinates E G r D H)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) h_le_1571 (by simp; positivity) hc h_loc_7275
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, prime_power_fiber_scaling_finset_sum Finset.univ u = 0 := fun u => by simp [prime_power_fiber_scaling_finset_sum]
    simp only [one_smul, h0, MetricCone.box_zero_eq_top] at ht
    exact ht
  set B := E.residue_family_element (fun _ => s) h_loc_24982 D with hB
  have h_loc_21781 : bou_100 mul_eq_zero_1 B :=
    NumberFieldMeasure_12.bounded_parameter_set_finset_sum_character_2 E _ _ fun i =>
      (E.ℛ.fix (D i) (h_loc_23778 i) (hs i).2.2.2.2 (h_loc_20039 i)).mono (fun o o' h => congrFun (congrArg Prod.fst h) i)
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → galois_weight_type L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a' i) (q' i)) →
      siegel_uniformization_1 (fun ω => ((fun i => X'' i ω), mul_eq_zero_1 ω)) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a' q' X'' ⊞₂ B)) (E.S.dist_le_of_rare_residue_error v) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error B) (E.S.dist_le_of_rare_residue_error v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ a coordinate_field_condition_var (fun i => combine_coordinate_families (X i) (D i)) le_rfl hι ha hU'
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
    have hs0 : E.residue_family_element a' q' X'' = 0 := by
      unfold BlowupSequenceOpenCover.residue_family_element
      simp [prime_power_fiber_scaling_finset_sum]
    rw [hs0, MetricCone.zero_box_add_1, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF h_ne_zero_462
    rcases isEmpty_or_nonempty ν' with hem | eva_108
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF h_ne_zero_462
    obtain ⟨x⟩ := eva_108
    have blo_104 : E.coordinate_extension_condition X'' := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun ω i => X'' i ω) (E' := mul_eq_zero_1) h_ne_zero_462
    have h_loc_874 := NumberFieldMeasure_12.encoding_size_estimate_1 E m a' q' X'' blo_104 hF x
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
    have h_loc_15325 : bou_100 T' B := h_loc_21781.mono (fun o o' h => congrArg Prod.snd h)
    have h_loc_5388 : bou_100 T' v := h_loc_16187.mono (fun o o' h => congrArg Prod.snd h)
    have h_loc_12542 : siegel_uniformization_1 (X'' x) := ((joint_iff_marginals_and_independence (E := X'')).1 blo_104).1 x
    have h_le_3333 : mem_polar_cone_1 (E.ℛ.pow_100 (a' x) (q' x) (X'' x)) := E.ℛ.preserved_under_nonneg_shift (X'' x) (hT x) (hF x).2.2.2.2 h_loc_12542
    have h_ne_zero_818 : bou_100 (X'' x) (E.ℛ.pow_100 (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 h_loc_12542
    have h_loc_20502 := (indep_dist_and_assoc (uniform_pair_iff.1 hP).2.2 h_le_3333 h_ne_zero_818 h_loc_19559 h_loc_15325).2
    have h_loc_7232 : E.ultrafilter_bounded (com_108 ⊞₂ B) := by
      let Q : {z // z ≠ x} ⊕ ι → ℕ := Sum.elim (fun z => q' z.1) h_loc_24982
      let A : {z // z ≠ x} ⊕ ι → galois_weight_type L := Sum.elim (fun z => a' z.1) (fun _ => s)
      haveI hQ : ∀ i, NeZero (Q i) := fun i => match i with
        | .inl z => (inferInstance : NeZero (q' z.1))
        | .inr i => (inferInstance : NeZero (h_loc_24982 i))
      let sequence_index_bound : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (Q i) := fun i =>
        Sum.rec (motive := fun i => characteristic_locus → mem_of_coordinate_extension E.w.D (Q i)) (fun z => X'' z.1) (fun i => D i) i
      have hAD : siegel_uniformization_1 (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω))) := by
        have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv double_le_scaled_pow (Equiv.prodAssoc _ _ _).symm
        exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω)))
          (E' := fun ω (i : ι) => H i ω) h1
      have h_le_3757 : siegel_uniformization_1 (fun o i => sequence_index_bound i o) := by
        have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hAD (Equiv.sumPiEquivProdPi (fun i => mem_of_coordinate_extension E.w.D (Q i))).symm
        convert h using 1
        funext o i
        cases i <;> rfl
      have h_loc_22942 : ∀ i, siegel_uniformization_1 (sequence_index_bound i) := fun i => ((joint_iff_marginals_and_independence (E := sequence_index_bound)).1 h_le_3757).1 i
      have hFs : ∀ i, E.EncodingSizeBounds m (A i) (Q i) := by
        rintro (z | i)
        · exact hF z.1
        · exact hs i
      have hTs : ∀ i, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (A i) :=
        fun i => ⟨(hFs i).1, (hFs i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (hFs i).2.2.2.1⟩
      have h_le_2894 : ∀ i, mem_polar_cone_1 (E.ℛ.pow_100 (A i) (Q i) (sequence_index_bound i)) :=
        fun i => E.ℛ.preserved_under_nonneg_shift (sequence_index_bound i) (hTs i) (hFs i).2.2.2.2 (h_loc_22942 i)
      have definable_irreducible_chart_criterion : ∀ i, bou_100 (sequence_index_bound i) (E.ℛ.pow_100 (A i) (Q i) (sequence_index_bound i)) :=
        fun i => E.ℛ.fix (sequence_index_bound i) (hTs i) (hFs i).2.2.2.2 (h_loc_22942 i)
      have hsplit := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_pairing_bound h_le_3757 (fun i => E.ℛ.pow_100 (A i) (Q i) (sequence_index_bound i)) h_le_2894 definable_irreducible_chart_criterion
      have nor_101 : (Fintype.card ({z // z ≠ x} ⊕ ι) : ℝ) ≤ E.Z ^ (κ + 1) := by
        rw [Fintype.card_sum, Nat.cast_add, pow_succ]
        have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
        have h2 : 2 * E.Z ^ κ ≤ E.Z ^ κ * E.Z := by nlinarith [pow_pos h_diff κ]
        linarith
      have ht := hTS E h_loc_11752 (μ := Empty) m A Q sequence_index_bound (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0)
        nor_101 (by simp; positivity) hFs h_loc_22942 (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, prime_power_fiber_scaling_finset_sum Finset.univ u = 0 := fun u => by simp [prime_power_fiber_scaling_finset_sum]
      have ht' : E.ultrafilter_bounded (prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.ℛ.pow_100 (A i) (Q i) (sequence_index_bound i)) := by
        simpa only [one_smul, h0, MetricCone.box_zero_eq_top] using ht
      rw [hsplit] at ht'
      rw [h_mem_588, hB]
      unfold BlowupSequenceOpenCover.residue_family_element
      exact ht'
    have hs1 := hST E h_loc_9427 m (q' x) (a' x) (X'' x) T' (com_108 ⊞₂ B) v (hF x) hP (ModularMeasure_3.exists_uniform_witt_bound_1 h_loc_19559 h_loc_15325)
      h_loc_5388 h_loc_7232 h_loc_17048
    rw [h_loc_874, ← h_loc_20502]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end NumberFieldMeasure_15

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end

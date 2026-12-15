module

public import P.SmoothHomogeneousPresentation_M15920
public import P.MemRealSliceIff_M14346
public import P.PolarFamilyComparison_M02951
public import P.UniformizedPolarFamilyBound_M00967

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrix_family_bilinear_form_symm {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : matrix_family_bilinear_form x y = matrix_family_bilinear_form y x := by
  unfold matrix_family_bilinear_form
  rw [dist_comm]
  ring

theorem witt_root_map_zero (E : BlowupSequenceOpenCover L) : E.exists_multiple_of_eigenvalue_mem 0 = 0 := by
  funext τ k μ
  simp [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]

theorem chain_of_filtered_submodule (E : BlowupSequenceOpenCover L) {m r i : ℕ} {G : ℕ → PolynomialListBounds L} (hG : E.filtered_submodule_condition m r G) (hi : i ≤ r) :
    E.ProjectiveKobayashiChain m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (lt_of_lt_of_le hj hi), fun j hj => hG.2.2 j (le_trans hj hi)⟩, rfl⟩

theorem coordinate_extension_encoding_bound (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → galois_weight_type L)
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

theorem affine_coordinate_card_bound : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a i) (q i)) →
      (∀ i, siegel_uniformization_1 (X i)) → E.ultrafilter_bounded (E.residue_family_element a q X) := by
  intro κ
  obtain ⟨c, h⟩ := BlowupSequenceOpenCover.joint_coordinate_measure (L := L) κ
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν ha hX
  have int_109 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.number_field_measure_eq) κ
  have ht := h E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hν
    (by simpa using int_109) ha hX (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have h0 : ∀ u : Empty → E.w.W.M.F, prime_power_fiber_scaling_finset_sum Finset.univ u = 0 := fun u => by simp [prime_power_fiber_scaling_finset_sum]
  simp only [one_smul, h0, MetricCone.box_zero_eq_top] at ht
  exact ht

theorem polynomial_list_coordinate_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (t : ι → ℕ × ℕ)
      (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)) (x : ι),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → SmoothHomogeneousPresentation E m r₁ r₂ F F' → MarkedSubalgebraFamily E m r₁ r₂ t q → E.coordinate_extension_condition X →
      ((t x).1 = 0 ∨ (t x).2 = 0) →
      E.polynomial_family_statistic F F' t q X ≤
        E.polynomial_family_statistic F F' (fun z : {z // z ≠ x} => t z.1) (fun z => q z.1) (fun z => X z.1) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h_loc_6021⟩ := BlowupSequenceOpenCover.exists_annihilator_mod_principal (L := L) k
  obtain ⟨c₂, h_le_8740⟩ := affine_coordinate_card_bound (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X x hcard hS hP blo_104 hx
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_max_right _ _)
  have h_loc_15316 : ∀ {G : ℕ → PolynomialListBounds L} {r i : ℕ}, E.filtered_submodule_condition m r G → i ≤ r → ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (G i)) (q z) :=
    fun hG hi z => ⟨hS.1, hS.2.2.1, hS.2.1, NumberFieldMeasures.power_series_condition_of_eigenvalue E (chain_of_filtered_submodule E hG hi), hP.2.2 z⟩
  have ha : ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F (t z).1)) (q z) := fun z => h_loc_15316 hS.2.2.2.2.1 (hP.1 z).1 z
  have hb : ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) (q z) := fun z => h_loc_15316 hS.2.2.2.2.2.1 (hP.1 z).2 z
  let T' : characteristic_locus → ∀ z : {z // z ≠ x}, mem_of_coordinate_extension E.w.D (q z.1) := fun ω z => X z.1 ω
  have h_loc_6447 : siegel_uniformization_1 (fun ω => (X x ω, T' ω)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv blo_104 (Equiv.piSplitAt x (fun z => mem_of_coordinate_extension E.w.D (q z)))
  have hJs : E.coordinate_extension_condition (fun z : {z // z ≠ x} => X z.1) := FiniteMeasureModels.uniformization_right (E := X x) (E' := T') h_loc_6447
  have hXs : ∀ z : {z // z ≠ x}, siegel_uniformization_1 (X z.1) :=
    fun z => ((joint_iff_marginals_and_independence (E := fun z : {z // z ≠ x} => X z.1)).1 hJs).1 z
  have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hcard
  have hfix : ∀ a : ι → galois_weight_type L, (∀ z, E.EncodingSizeBounds m (a z) (q z)) →
      bou_100 T' (E.residue_family_element (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) := fun a ha' =>
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_set_family hJs _
      (fun z => E.ℛ.preserved_under_nonneg_shift (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
      (fun z => E.ℛ.fix (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
  have polynomial_growth_of_matrix_bounds : ∀ a : ι → galois_weight_type L, (∀ z, E.EncodingSizeBounds m (a z) (q z)) →
      E.ultrafilter_bounded (E.residue_family_element (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) :=
    fun a ha' => h_le_8740 E h_loc_11752 m _ _ _ hcs (fun z => ha' z.1) hXs
  let a₁ : ι → galois_weight_type L := fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)
  let b₁ : ι → galois_weight_type L := fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)
  unfold BlowupSequenceOpenCover.polynomial_family_statistic
  rw [coordinate_extension_encoding_bound E m a₁ q X blo_104 ha x, coordinate_extension_encoding_bound E m b₁ q X blo_104 hb x]
  rcases hx with h1 | h2
  · have h0 : E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F (t x).1)) (q x) (X x) = 0 := by
      rw [h1, hS.2.2.2.2.1.1, witt_root_map_zero, E.ℛ.zero]
    rw [h0, MetricCone.zero_box_add_1, matrix_family_bilinear_form_symm]
    refine (h_loc_6021 E h_loc_9427 m (q x) (E.exists_multiple_of_eigenvalue_mem (F' (t x).2)) (X x) T' _ _ (hb x) h_loc_6447 (hfix b₁ hb) (hfix a₁ ha)
      (polynomial_growth_of_matrix_bounds b₁ hb) (polynomial_growth_of_matrix_bounds a₁ ha)).trans (le_of_eq ?_)
    rw [matrix_family_bilinear_form_symm]
  · have h0 : E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F' (t x).2)) (q x) (X x) = 0 := by
      rw [h2, hS.2.2.2.2.2.1.1, witt_root_map_zero, E.ℛ.zero]
    rw [h0, MetricCone.zero_box_add_1]
    exact h_loc_6021 E h_loc_9427 m (q x) (E.exists_multiple_of_eigenvalue_mem (F (t x).1)) (X x) T' _ _ (ha x) h_loc_6447 (hfix a₁ ha) (hfix b₁ hb)
      (polynomial_growth_of_matrix_bounds a₁ ha) (polynomial_growth_of_matrix_bounds b₁ hb)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10

end

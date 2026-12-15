module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.UniformSingleCoordinate_M44247
public import P.PairingActionInvariant_M21962
public import P.ResidueAlgebraMapMul_M37888
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mixed_radix_lt {P r K a b : ℕ} (hP : 0 < P) (hr : r ≤ K) (ha : a < P ^ r) (hb : b < P ^ (K - r)) :
    a + P ^ r * b < P ^ K := by
  have hpos : 0 < P ^ r := pow_pos hP r
  calc a + P ^ r * b < P ^ r + P ^ r * b := by omega
    _ = P ^ r * (b + 1) := by ring
    _ ≤ P ^ r * P ^ (K - r) := Nat.mul_le_mul_left _ hb
    _ = P ^ K := by rw [← pow_add, Nat.add_sub_cancel' hr]

theorem degree_le_ceil_fifth_power (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_le_2910 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ int_109 (by norm_num)
  exact_mod_cast (hr.trans h_le_2910).trans (Nat.le_ceil _)

theorem residue_specialization_eq_self (E : BlowupSequenceOpenCover L) (r : ℕ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (o : characteristic_locus) : E.exists_residue_specialization r X o = X o :=
  basis_coordinates_mod_lift_1 (E.w.is_transcendence_basis_sum_elim 1) (X o)

theorem combine_coordinates_apply (E : BlowupSequenceOpenCover L) (r : ℕ) {q'' : ℕ} (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
    (H : characteristic_locus → mem_of_coordinate_extension E.w.D q'') (N : ℕ) :
    E.combine_residues_mod_target r Ê H N = fun ω j => (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N) := by
  funext ω j
  simp only [BlowupSequenceOpenCover.combine_residues_mod_target, residue_specialization_eq_self]

def combine_slice_coordinates (E : BlowupSequenceOpenCover L) (r : ℕ) : mem_of_coordinate_extension E.w.D (E.P ^ r) × mem_of_coordinate_extension E.w.D (E.slice_count r) → mem_of_coordinate_extension E.w.D E.top :=
  fun x j => (((x.1 j).val + E.P ^ r * (x.2 j).val : ℕ) : ZMod E.top)

theorem slice_recombination_lt_top (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (a : ZMod (E.P ^ r)) (b : ZMod (E.slice_count r)) :
    a.val + E.P ^ r * b.val < E.top :=
  mixed_radix_lt E.p.1.P.prop.pos hr a.val_lt b.val_lt

theorem residue_map_bijective_of_rank_bound (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) :
    Function.Bijective (combine_slice_coordinates E r) := by
  have hpos : 0 < E.P ^ r := pow_pos E.p.1.P.prop.pos r
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    have key : ∀ j, (x j).val = (x' j).val ∧ (y j).val = (y' j).val := by
      intro j
      have h1 := congrArg ZMod.val (congrFun hxy j)
      simp only [combine_slice_coordinates] at h1
      rw [ZMod.val_cast_of_lt (slice_recombination_lt_top E hr _ _), ZMod.val_cast_of_lt (slice_recombination_lt_top E hr _ _)] at h1
      have hm := congrArg (· % E.P ^ r) h1
      have hd := congrArg (· / E.P ^ r) h1
      simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos,
        Nat.mod_eq_of_lt (x j).val_lt, Nat.mod_eq_of_lt (x' j).val_lt,
        Nat.div_eq_of_lt (x j).val_lt, Nat.div_eq_of_lt (x' j).val_lt, zero_add] at hm hd
      exact ⟨hm, hd⟩
    refine Prod.ext (funext fun j => ZMod.val_injective _ (key j).1) (funext fun j => ZMod.val_injective _ (key j).2)
  · rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    simp only [mem_of_coordinate_extension, Nat.card_prod, Nat.card_fun, Nat.card_zmod, BlowupSequenceOpenCover.slice_count, BlowupSequenceOpenCover.top]
    rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' hr]

theorem uniform_combined_coordinates (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) {Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)}
    {H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)} (h : siegel_uniformization_1 (fun ω => (Ê ω, H ω))) : siegel_uniformization_1 (E.combine_residues_mod_target r Ê H E.top) := by
  have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.ofBijective _ (residue_map_bijective_of_rank_bound E hr))
  rw [combine_coordinates_apply]
  exact h1

theorem conjugate_integer_lift_eq (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
    (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (o : characteristic_locus) :
    E.w.conjugate_integer_family 1 (E.combine_residues_mod_target r Ê H E.top) o = E.w.conjugate_integer_family 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 H o := by
  rw [combine_coordinates_apply]
  show com_125.Field.exists_uniform_adjoint_residual_bound _ _ = com_125.Field.exists_uniform_adjoint_residual_bound _ _ + _ * com_125.Field.exists_uniform_adjoint_residual_bound _ _
  simp only [com_125.Field.exists_uniform_adjoint_residual_bound, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_cast_of_lt (slice_recombination_lt_top E hr _ _)]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem encoding_size_bounds_exponent : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a : galois_weight_type L) (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r))
      (A : characteristic_locus → mem_of_coordinate_extension E.w.D E.top), E.EncodingSizeBounds m a E.top → (r : ℝ) ≤ E.Z ^ 3 →
      siegel_uniformization_1 (fun ω => (Ê ω, H ω)) → siegel_uniformization_1 A →
      thi_100 (fun ω => E.w.conjugate_integer_family 1 A ω ≠ E.w.conjugate_integer_family 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 H ω) ≤ E.sc.τ / 4 →
      dist (E.commute_or_bounded_common_multiple a E.top A) (E.commute_or_bounded_common_multiple a E.top (E.combine_residues_mod_target r Ê H E.top)) ≤ (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m r a Ê H A h_loc_15316 hr h_loc_18263 hA hpr
  have h_le_8202 := degree_le_ceil_fifth_power E hr
  have hX' := uniform_combined_coordinates E h_le_8202 h_loc_18263
  have ha : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨h_loc_15316.1, h_loc_15316.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_15316.2.2.2.1⟩
  have hq : SmallRangeSequence E.w E.sc m E.top := h_loc_15316.2.2.2.2
  have hc : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) hE.1
  have h_loc_19329 : thi_100 (fun o => E.w.conjugate_integer_family 1 A o ≠ E.w.conjugate_integer_family 1 (E.combine_residues_mod_target r Ê H E.top) o) ≤ E.sc.τ / 2 := by
    rw [FiniteMeasureModels.frame_matrix_congr (B := fun o => E.w.conjugate_integer_family 1 A o ≠ E.w.conjugate_integer_family 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) *
      E.w.conjugate_integer_family 1 H o) fun o => by rw [conjugate_integer_lift_eq E h_le_8202]]
    linarith [E.sc.tau_pos]
  have hd := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.uniform_coordinate_extension_estimate E.ℛ hc ha hq hq hA hX' h_loc_19329
  have hT : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have he : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ :=
    E.log_terms_le_fractional_powers.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hE.1))
  calc dist (E.commute_or_bounded_common_multiple a E.top A) (E.commute_or_bounded_common_multiple a E.top (E.combine_residues_mod_target r Ê H E.top))
      ≤ dist (E.ℛ.pow_100 a E.top A) (E.ℛ.pow_100 a E.top (E.combine_residues_mod_target r Ê H E.top)) := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _
    _ ≤ E.sc.e * E.sc.T ^ 2 := hd
    _ ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = (E.sc.T ^ 2)⁻¹ := by field_simp

theorem exists_uniform_witt_bound_1 : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a : galois_weight_type L) (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (H₁ H₂ : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
      E.EncodingSizeBounds m a E.top → (r : ℝ) ≤ E.Z ^ 3 → siegel_uniformization_1 (fun ω => (Ê ω, H₁ ω, H₂ ω)) →
      bou_100 (fun ω => (Ê ω, H₁ ω, H₂ ω))
        (E.commute_or_bounded_common_multiple a E.top (E.combine_residues_mod_target r Ê H₁ E.top) ⊞₂ E.commute_or_bounded_common_multiple a E.top (E.combine_residues_mod_target r Ê H₂ E.top)) := by
  refine ⟨1, ?_⟩
  intro E _ m r a Ê H₁ H₂ h_loc_15316 hr hU g hg
  have h_le_8202 := degree_le_ceil_fifth_power E hr
  have ha : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨h_loc_15316.1, h_loc_15316.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_15316.2.2.2.1⟩
  have hq : SmallRangeSequence E.w E.sc m E.top := h_loc_15316.2.2.2.2
  obtain ⟨h_loc_23810, hH, hI⟩ := (uniform_pair_iff (E := Ê) (E' := exi_114 H₁ H₂)).mp hU
  have h_loc_18263 : ∀ {H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)}, observable_relation H (exi_114 H₁ H₂) → siegel_uniformization_1 H →
      siegel_uniformization_1 (fun ω => (Ê ω, H ω)) := fun hf hu =>
    (uniform_pair_iff (E := Ê)).mpr ⟨h_loc_23810, hu, hI.mono (FiniteMeasureModels.random_variable_relation_refl Ê) hf⟩
  have hX₁ := uniform_combined_coordinates E h_le_8202 (h_loc_18263 (FiniteMeasureModels.observable_relation_prime_power_zero_one H₁ H₂) (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hH))
  have hX₂ := uniform_combined_coordinates E h_le_8202 (h_loc_18263 (FiniteMeasureModels.coordinate_pair_relation H₁ H₂) (FiniteMeasureModels.uniformization_right hH))
  have hcomp : ∀ ω, Ê (g.1.symm ω) = Ê ω ∧ H₁ (g.1.symm ω) = H₁ ω ∧ H₂ (g.1.symm ω) = H₂ ω := by
    intro ω
    have h1 := congrFun hg ω
    simp only [prime_power_lift_condition_reindex, Function.comp_apply, Prod.mk.injEq] at h1
    exact h1
  have wed_100 : ∀ {H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)}, (∀ ω, H (g.1.symm ω) = H ω) →
      prime_power_lift_condition_reindex g (E.combine_residues_mod_target r Ê H E.top) = E.combine_residues_mod_target r Ê H E.top := by
    intro H h_le_7456
    rw [combine_coordinates_apply]
    funext ω
    simp only [prime_power_lift_condition_reindex, Function.comp_apply]
    rw [(hcomp ω).1, h_le_7456 ω]
  have hf₁ := E.ℛ.fix (E.combine_residues_mod_target r Ê H₁ E.top) ha hq hX₁ g (wed_100 fun ω => (hcomp ω).2.1)
  have hf₂ := E.ℛ.fix (E.combine_residues_mod_target r Ê H₂ E.top) ha hq hX₂ g (wed_100 fun ω => (hcomp ω).2.2)
  show g • (E.S.dist_le_of_rare_residue_error _ ⊞₂ E.S.dist_le_of_rare_residue_error _) = E.S.dist_le_of_rare_residue_error _ ⊞₂ E.S.dist_le_of_rare_residue_error _
  rw [smul_box_add, ← ExtendedRiemannHypothesis_1.EquivariantResidueModel.compatible_valuation_smul E.S g, ← ExtendedRiemannHypothesis_1.EquivariantResidueModel.compatible_valuation_smul E.S g, hf₁, hf₂]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1

end

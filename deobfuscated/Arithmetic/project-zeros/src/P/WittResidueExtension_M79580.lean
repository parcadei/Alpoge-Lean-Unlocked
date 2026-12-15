module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.NumField_Measure_M01237
public import P.CoordinateExtensionMeasureEstimate_M04437
public import P.ResidueSpecializationApply_M88676

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalHaar
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem witt_residue_extension : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (c₁ c₀ : galois_weight_type L) (c : ν → galois_weight_type L)
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
      (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ν → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.EncodingSizeBounds m c₁ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m c₀ (E.P ^ e) → E.EncodingSizeBounds m c₀ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.EncodingSizeBounds m (c z) (E.P ^ e)) →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ c₁ → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ c₀ → (∀ z, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (c z)) →
      E.RelativeDifferentialPointData m r (E.P ^ e) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 2) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4) →
      siegel_uniformization_1 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 c₁ _ X ⊞₂ E.ℛ.pow_100 c₀ _ Y ⊞₂ E.residue_family_element c (fun _ => E.P ^ e) T))
        (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 c₁ _ X ⊞₂ E.ℛ.pow_100 c₀ _ (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) ⊞₂
          E.residue_family_element c (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c', hM⟩ := exists_uniform_affine_relation_bounds (L := L) (κ + 1) k
  refine ⟨k', c', fun E hE ν _ _ m r e c₁ c₀ cc X Y H T hν hr twisted_real_part_cosine_bound hf1 eq_zero_of_rat_mul_integral h_arg_2549 hfc hR1 hlo_118 h_le_7125 hS0 hS2 integral_polynomial_data_1 hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have has_matrix_derivative_at_ratio : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ twisted_real_part_cosine_bound
  have h_loc_19758 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right has_matrix_derivative_at_ratio _
  have hres : E.exists_residue_specialization r (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) = E.exists_residue_specialization r Y := by
    funext o j
    rw [GaloisMeasureFamilies.residue_specialization_eq_cast_hom E r h_loc_19758]
    simp only [BlowupSequenceOpenCover.combine_residues_mod_target, map_natCast]
    push_cast
    have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  let sum_range_mul_projector : mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → mem_of_coordinate_extension E.w.D (E.P ^ e)) →+ mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × (ν → mem_of_coordinate_extension E.w.D (E.P ^ e)) :=
    AddMonoidHom.mk' (fun x => (x.1, x.2.1, x.2.2.2)) (fun _ _ => rfl)
  have hfp : Function.Surjective sum_range_mul_projector := by
    rintro ⟨x, y, t⟩
    exact ⟨(x, y, 0, t), rfl⟩
  have h_loc_10173 : siegel_uniformization_1 (fun o => (X o, Y o, fun z => T z o)) := siegel_uniformization_1.comp hU (prime_condition_of_surjective sum_range_mul_projector hfp)
  have blo_104 : E.coordinate_extension_condition (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) X Y T) := ArithmeticMeasure_1.coordinate_extension_measure_estimate E X Y T h_loc_10173
  let FiniteSystemHypotheses : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → mem_of_coordinate_extension E.w.D (E.P ^ e)) := fun ω => (X ω, fun z => T z ω)
  let e₁ : (mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → mem_of_coordinate_extension E.w.D (E.P ^ e))) ≃ (mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → mem_of_coordinate_extension E.w.D (E.P ^ e))) :=
    { toFun := fun x => ((x.2.1, x.2.2.1), (x.1, x.2.2.2)),
      invFun := fun x => (x.2.1, x.1.1, x.1.2, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : siegel_uniformization_1 (exi_114 (exi_114 Y H) FiniteSystemHypotheses) := siegel_uniformization_comp_equiv hU e₁
  obtain ⟨h_loc_20723, hR, hI⟩ := uniform_pair_iff.1 h0
  have hrp := ArithmeticVolume_5.residue_specialization_uniformization E r has_matrix_derivative_at_ratio Y H h_loc_20723
  have h_loc_24996 : observable_relation (exi_114 (E.exists_residue_specialization r Y) H) (exi_114 Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.exists_residue_specialization r Y ω = E.exists_residue_specialization r Y ω' := by
      funext j
      rw [GaloisMeasureFamilies.residue_specialization_apply_1, GaloisMeasureFamilies.residue_specialization_apply_1, h1]
    show (E.exists_residue_specialization r Y ω, H ω) = (E.exists_residue_specialization r Y ω', H ω')
    rw [h3, h2]
  have h1 : siegel_uniformization_1 (exi_114 (exi_114 (E.exists_residue_specialization r Y) H) FiniteSystemHypotheses) := uniform_pair_iff.2 ⟨hrp, hR, hI.mono h_loc_24996 (random_variable_relation_refl _)⟩
  have h3 := ArithmeticMeasure_1.lifted_coordinate_bound E twisted_real_part_cosine_bound (E.exists_residue_specialization r Y) H X T h1
  have hJ' : E.coordinate_extension_condition (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) X (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) T) :=
    ArithmeticMeasure_1.coordinate_extension_measure_estimate E X (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) T h3
  have h_loc_15316 : ∀ i, E.EncodingSizeBounds m (ArithmeticMeasure_1.prepend_two_weights c₁ c₀ cc i)
      (ArithmeticMeasure_1.finite_type_of_open_fiber_point (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, eq_zero_of_rat_mul_integral, hfc z]
  have h_loc_4263 : ∀ i, E.EncodingSizeBounds m (ArithmeticMeasure_1.prepend_two_weights c₁ c₀ cc i)
      (ArithmeticMeasure_1.finite_type_of_open_fiber_point (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, h_arg_2549, hfc z]
  have h_mem_1440 : ∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (ArithmeticMeasure_1.prepend_two_weights c₁ c₀ cc i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, hlo_118, h_le_7125 z]
  have h_le_8100 : ∀ i, E.RelativeDifferentialPointData m r (ArithmeticMeasure_1.finite_type_of_open_fiber_point (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have h_loc_18761 : ∀ i, E.RelativeDifferentialPointData m r
      (ArithmeticMeasure_1.finite_type_of_open_fiber_point (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, integral_polynomial_data_1, hS0]
  have hpr : ∀ i, thi_100 (fun o => E.exists_residue_specialization r (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) X Y T i) o ≠
      E.exists_residue_specialization r (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) X (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) ≤
      E.sc.τ / 8 := by
    intro i
    have h0 : thi_100 (fun o => E.exists_residue_specialization r (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) X Y T i) o ≠
        E.exists_residue_specialization r (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) X (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) = 0 := by
      rcases i with _ | _ | z
      · show thi_100 (fun o => E.exists_residue_specialization r X o ≠ E.exists_residue_specialization r X o) = 0
        simp [thi_100]
      · show thi_100 (fun o => E.exists_residue_specialization r Y o ≠ E.exists_residue_specialization r (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) o) = 0
        rw [hres]
        simp [thi_100]
      · show thi_100 (fun o => E.exists_residue_specialization r (T z) o ≠ E.exists_residue_specialization r (T z) o) = 0
        simp [thi_100]
    rw [h0]
    have := E.sc.tau_pos
    linarith
  have key := hM E hE m r (ArithmeticMeasure_1.prepend_two_weights c₁ c₀ cc)
    (ArithmeticMeasure_1.finite_type_of_open_fiber_point (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e))
    (ArithmeticMeasure_1.finite_type_of_open_fiber_point (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e))
    (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) X Y T)
    (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) X (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) T)
    (ArithmeticMeasure_1.elliptic_relation_descent E hν) h_loc_15316 h_loc_4263 h_mem_1440 h_le_8100 h_loc_18761 blo_104 hJ' hpr
  rw [ArithmeticMeasure_1.extension_coordinate_pair_relation E m c₁ c₀ cc _ _ _ X Y T h_loc_15316 blo_104,
    ArithmeticMeasure_1.extension_coordinate_pair_relation E m c₁ c₀ cc _ _ _ X (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) T h_loc_4263 hJ']
  exact key

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalHaar

end

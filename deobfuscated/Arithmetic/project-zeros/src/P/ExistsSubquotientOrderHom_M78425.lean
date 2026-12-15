module

public import P.BasedComparisonFamily_M86498

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.LocalIntegration_2
open MetricCone Had_100 EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}

theorem scalar_retraction_unique_up_to_equiv_1 {X Y Y' Z : EquivariantVectorCovectorFamily a} (h : ScalarRetractionFamily X Y Z) (h' : ScalarRetractionFamily X Y' Z) : Eqv Y Y' :=
  ⟨h.evaluation_of_pole_order_neg_one.1.trans h'.evaluation_of_pole_order_neg_one.1.symm, h.evaluation_of_pole_order_neg_one.2.trans h'.evaluation_of_pole_order_neg_one.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
  (hM : M.paired_integrals_eq_diagonal = 1)
include hM
theorem line_derivative_pairing_congr {P R R' V V' : EquivariantVectorCovectorFamily a} (hP : P.equivariant_pair_condition) (hR : R.equivariant_pair_condition) (hV : ScalarRetractionFamily P V R)
    (hV' : ScalarRetractionFamily P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : has_line_deriv_at_pairing V V' = has_line_deriv_at_pairing V V := by
  obtain ⟨⟨W, hW⟩, ⟨U, hU⟩⟩ := And.intro h h'
  have hVW := scalar_retraction_cancel hV hV' hW
  have local_operators_commute := (theta_transformation_from_retraction hV).symm
  have h_loc_10890 := hVW.1.symm
  have h_loc_20961 := hW.local_sections_of_radial_contraction (theta_law_of_scalar_retraction hV) h_loc_10890
  have h_loc_18038 := hU.theta_law_of_scalar_retraction_1 h_loc_20961 (theta_transformation_smul_left hV.1 _)
  have e := line_deriv_pairing_smul_left (p : ℝ≥0) P V
  have r := pairing_le_self_pairings hM hP hR local_operators_commute
  rw [pairing_comm_1 P R, hV.has_line_deriv_at_pairing (theta_transformation_refl P) hV.1.symm, pairing_comm_1 V P] at r
  push_cast at e
  linarith [hW.has_line_deriv_at_pairing (theta_law_of_scalar_retraction hV) h_loc_10890, hU.has_line_deriv_at_pairing h_loc_20961 h_loc_18038, hV.has_line_deriv_at_pairing hV.1 (theta_transformation_refl V),
    hV.has_line_deriv_at_pairing local_operators_commute (theta_law_of_scalar_retraction hV).symm, hV.has_line_deriv_at_pairing (theta_transformation_refl P) hV.1.symm,
    hVW.has_line_deriv_at_pairing (theta_transformation_refl V) h_loc_10890, h_loc_10890.line_derivative_pairing_nonnegative, h_loc_18038.line_derivative_pairing_nonnegative,
    pairing_comm_1 P R, pairing_comm_1 V P, pairing_comm_1 V R, pairing_comm_1 V V']

theorem exists_subquotient_order_hom {X P₀ : EquivariantVectorCovectorFamily a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → EquivariantVectorCovectorFamily a) (hP : P₀.equivariant_pair_condition)
    (compatibility_eq : theta_transformation_law P₀ X) (base : ∀ t ∈ D, theta_transformation_law (Q t) X)
    (compat : ∀ s ∈ D, ∀ t ∈ D, theta_transformation_law (Q s) (Q t)) (place_outside : ∀ t ∈ D, (Q t).equivariant_pair_condition)
    (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (BasedComparisonFamily X P₀ lo D) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set c : ℝ≥0 := (p : ℝ≥0) - 1 with hc
  have hc₀ : c ≠ 0 := (tsub_pos_of_lt hp).ne'
  have cc : ∀ Y : EquivariantVectorCovectorFamily a, c • c⁻¹ • Y = Y := fun Y => by
    rw [EquivariantVectorCovectorFamily.smul_smul_1, mul_inv_cancel₀ hc₀, EquivariantVectorCovectorFamily.one_smul_family]
  have hex : ∀ t, ∃ Y, t ∈ D → ScalarRetractionFamily P₀ Y (Q t) := fun t => by
    by_cases ht : t ∈ D
    · exact (ge t ht).imp fun _ h _ => h
    · exact ⟨P₀, fun h => (ht h).elim⟩
  choose Y hY using hex
  have weierstrass_coordinate_data : ∀ t ∈ D, ∀ W, theta_transformation_law P₀ W → theta_transformation_law (Q t) W → theta_transformation_law (Y t) W :=
    fun t ht _ h₀ h => (hY t ht).theta_law_of_scalar_retraction_1 h₀ h
  refine ⟨⟨fun t => c⁻¹ • Y t, Q, compatibility_eq,
    fun t ht => theta_transformation_smul_left (weierstrass_coordinate_data t ht X compatibility_eq (base t ht)) _,
    fun t ht => theta_transformation_smul_left (weierstrass_coordinate_data t ht P₀ (theta_transformation_refl P₀) (ge t ht).local_sections_of_radial_contraction.symm) _,
    fun s hs t ht =>
      (weierstrass_coordinate_data s hs _ (hY t ht).1 (weierstrass_coordinate_data t ht _ (ge s hs).local_sections_of_radial_contraction (compat t ht s hs)).symm).smul _ _,
    fun s hs t ht hst => ?_, fun s hs t ht hst => ?_, fun t ht hlt => ?_, fun t ht hle => ?_,
    fun t ht => (cc (Y t)).symm ▸ hY t ht, lower, upper⟩⟩
  · obtain ⟨W, hW⟩ := mono s hs t ht hst
    exact Le.smul ⟨W, scalar_retraction_cancel (hY s hs) (hY t ht) hW⟩ _
  · simp only [line_deriv_pairing_smul_left, line_deriv_pairing_smul_right,
      line_derivative_pairing_congr hM hP (place_outside s hs) (hY s hs) (hY t ht) (mono s hs t ht hst) (le t ht)]
  · have e := scalar_retraction_unique_up_to_equiv_1 (bot t ht hlt ▸ hY t ht) (scalar_retraction_zero (theta_transformation_refl P₀))
    simp [line_deriv_pairing_smul_left, line_deriv_pairing_smul_right, pairing_congr e e]
  · have h₂ : ScalarRetractionFamily P₀ (c • P₀) ((p : ℝ≥0) • P₀) := by
      simpa only [EquivariantVectorCovectorFamily.one_smul_family, hc, add_tsub_cancel_of_le hp.le] using scalar_retraction_add P₀ 1 c
    have e := frame_smul_equiv (scalar_retraction_unique_up_to_equiv_1 (top t ht hle ▸ hY t ht) h₂) c⁻¹
    rwa [EquivariantVectorCovectorFamily.smul_smul_1, inv_mul_cancel₀ hc₀, EquivariantVectorCovectorFamily.one_smul_family] at e

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2

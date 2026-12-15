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

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
include hM
theorem line_derivative_pairing_congr {P R R' V V' : EquivariantVectorCovectorFamily a} (hP : P.equivariant_pair_condition) (hR : R.equivariant_pair_condition) (hV : ScalarRetractionFamily P V R)
    (hV' : ScalarRetractionFamily P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : has_line_deriv_at_pairing V V' = has_line_deriv_at_pairing V V := by
  have local_operators_commute := (theta_transformation_from_retraction hV).symm
  have h_loc_12888 := theta_law_of_scalar_retraction hV
  have h_loc_20961 : theta_transformation_law R' V := (hV.theta_law_of_scalar_retraction_1 (theta_transformation_from_retraction hV').symm h.local_sections_of_radial_contraction).symm
  have h₁ := h.pairing_le_of_theta_law h_loc_12888 h_loc_20961
  have h₂ := h'.pairing_le_of_theta_law h_loc_20961 (theta_transformation_smul_left hV.1 _)
  have h₃ := pairing_le_self_pairings hM hP hR local_operators_commute
  have h₄ := line_derivative_pairing_add hV (theta_transformation_refl P) hV.1.symm
  have h₅ := hV.has_line_deriv_at_pairing local_operators_commute h_loc_12888.symm
  have h₆ := hV.has_line_deriv_at_pairing hV.1 (theta_transformation_refl V)
  have h₇ := hV'.has_line_deriv_at_pairing hV.1 (hV'.theta_law_of_scalar_retraction_1 hV.1 h_loc_20961)
  rw [line_deriv_pairing_smul_left, NNReal.coe_natCast] at h₂
  rw [pairing_comm_1 V R] at h₅
  rw [pairing_comm_1 V V']
  rw [h₅, h₄] at h₃
  linarith

theorem exists_subquotient_order_hom {X P₀ : EquivariantVectorCovectorFamily a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → EquivariantVectorCovectorFamily a) (hP : P₀.equivariant_pair_condition)
    (compatibility_eq : theta_transformation_law P₀ X) (base : ∀ t ∈ D, theta_transformation_law (Q t) X) (compat : ∀ s ∈ D, ∀ t ∈ D, theta_transformation_law (Q s) (Q t))
    (place_outside : ∀ t ∈ D, (Q t).equivariant_pair_condition) (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (BasedComparisonFamily X P₀ lo D) := by
  have hex : ∀ t, ∃ V, t ∈ D → ScalarRetractionFamily P₀ V (Q t) := fun t => by
    by_cases h : t ∈ D
    · exact (ge t h).imp fun V hV _ => hV
    · exact ⟨P₀, fun h' => absurd h' h⟩
  choose V hV using hex
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : (p : ℝ≥0) - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
  have h_mem_2071 : ∀ s ∈ D, ∀ t ∈ D, theta_transformation_law (V s) (Q t) := fun s hs t ht =>
    (hV s hs).theta_law_of_scalar_retraction_1 (ge t ht).local_sections_of_radial_contraction (compat s hs t ht)
  exact ⟨{
    E := fun t => ((p : ℝ≥0) - 1)⁻¹ • V t
    Q := Q
    compatibility_eq := compatibility_eq
    base := fun t ht => theta_transformation_smul_left ((hV t ht).theta_law_of_scalar_retraction_1 compatibility_eq (base t ht)) _
    pointwise_prime_bound := fun t ht => theta_transformation_smul_left (hV t ht).1.symm _
    compat := fun s hs t ht => ((hV t ht).theta_law_of_scalar_retraction_1 (hV s hs).1 (h_mem_2071 s hs t ht).symm).symm.smul _ _
    mono := fun s hs t ht h => by
      obtain ⟨W, hW⟩ := mono s hs t ht h
      exact Le.smul ⟨W, scalar_retraction_cancel (hV s hs) (hV t ht) hW⟩ _
    ske_100 := fun s hs t ht h => by
      simp only [line_deriv_pairing_smul_left, line_deriv_pairing_smul_right]
      rw [line_derivative_pairing_congr hM hP (place_outside s hs) (hV s hs) (hV t ht) (mono s hs t ht h) (le t ht)]
    bot := fun t ht h => by
      have h₁ := scalar_retraction_unique_up_to_equiv_1 (bot t ht h ▸ hV t ht) (scalar_retraction_zero (theta_transformation_refl P₀))
      simp [line_deriv_pairing_smul_left, line_deriv_pairing_smul_right, pairing_congr h₁ h₁]
    top := fun t ht h => by
      have h₀ := scalar_retraction_add P₀ 1 ((p : ℝ≥0) - 1)
      rw [EquivariantVectorCovectorFamily.one_smul_family, add_tsub_cancel_of_le hp.le] at h₀
      have h₁ := frame_smul_equiv (scalar_retraction_unique_up_to_equiv_1 (top t ht h ▸ hV t ht) h₀) ((p : ℝ≥0) - 1)⁻¹
      rwa [EquivariantVectorCovectorFamily.smul_smul_1, inv_mul_cancel₀ hc, EquivariantVectorCovectorFamily.one_smul_family] at h₁
    sum := fun t ht => by
      rw [EquivariantVectorCovectorFamily.smul_smul_1, mul_inv_cancel₀ hc, EquivariantVectorCovectorFamily.one_smul_family]
      exact hV t ht
    lower := lower
    upper := upper }⟩

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2

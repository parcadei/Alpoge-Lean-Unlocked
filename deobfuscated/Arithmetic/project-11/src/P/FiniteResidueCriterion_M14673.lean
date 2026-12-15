import P.ResidueSpecializationBilinearBound_M13328
import P.DistNormalizedEqAbsShift_M98400
import P.DistNormalizeLeOfZero_M88122
import P.MatrixFamilyPairingComm_M10674
import P.UniformCriterionIffCongruent_M26108
import P.PrimeCutoffConditionHolds_M89334
import P.IntegerTupleProbability_M81879
import P.MeasureOrLeAdd_M66921

noncomputable section

namespace ExplicitBounds_1.meromorphic_valuation_condition_2

open Ari_102 Ari_102.number_field_zeta_condition MetricCone

def residue_field_condition_8 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (w : rational_place_family_1 A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ),
      period_derivation_condition S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → period_derivation_condition S Z w y e' p' m'

theorem finite_residue_criterion : residue_field_condition_8 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP h_loc_24806 E hE => (h P hP h_loc_24806 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

def residue_field_finiteness_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (w : rational_place_family_1 A n σ) (y : A.M.F) (e p m : ℝ), period_derivation_condition S Z w y e p m →
      period_derivation_condition S Z (fun P E => (w P E).exists_maximal_ideal_of_valuation) y.exists_maximal_ideal_of_valuation e p m

theorem finite_residue_field_criterion : residue_field_finiteness_condition := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  rw [PrimeLocalAnalysis.Lift.map_residue_centered]
  exact (Mri_100.dist_normalize_le_of_zero (show Ari_102.paired_integrals_eq_diagonal ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
    (h P hP h_loc_24806 E hE)

def prime_reduction_condition_5 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (w : rational_place_family_1 A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → residue_measure) (π :
          ℝ),
      period_derivation_condition S Z w y e p m → residue_family_comparison_1 Z Z' π → period_derivation_condition S Z' w y e (p - π) m

theorem finite_residue_estimate_1 : prime_reduction_condition_5 := by
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => h P hP h_loc_24806 E ?_⟩
  simpa using residue_measure_formula _ Z' Z E (p - π) π hE (residue_family_comparison_symm Z Z' π hoff)

def prime_residue_map_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (w : rational_place_family_1 A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
      period_derivation_condition S Z w y e p m → dist y' y ≤ e' → period_derivation_condition S Z w y' (e + e') p m

theorem finite_residue_comparison : prime_residue_map_condition := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  have h_loc_10644 : dist (A.map_105 P y') (A.map_105 P y) ≤ dist y' y := by
    simpa using (DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul y' y
  linarith [dist_triangle (A.map_105 P y') (A.map_105 P y) (w P E), h P hP h_loc_24806 E hE]

def prime_residue_image_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (w : rational_place_family_1 A n σ) (y : A.M.F) (e p m : ℝ) (w' : rational_place_family_1 A n σ) (e' :
          ℝ),
      period_derivation_condition S Z w y e p m →
    (∀ P ∈ S.finite_place_sum_bound, ∀ E, siegel_uniformization_1 (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        period_derivation_condition S Z w' y (e + e') p m

theorem residue_configuration_bound : prime_residue_image_condition := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  linarith [dist_triangle (A.map_105 P y) (w P E) (w' P E), h P hP h_loc_24806 E hE, hw P hP E hE.1]

def prime_residue_fiber_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (w : rational_place_family_1 A n σ) (y : A.M.F) (e p m : ℝ), period_derivation_condition S Z w y e p m →
      prime_cutoff_compatible S w → (∀ α, Loc (Z α)) →
    S.prime_interval_estimate m fun P => ∀ (g : configuration_permutation_subgroup) E, modular_event_bound ((P : ℕ) ^ n) (permute_configuration_1 g Z) E p →
        dist (A.map_105 P (g • y)) (w P E) ≤ e

theorem prime_residue_fiber_condition_holds : prime_residue_fiber_condition := by
  intro A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 g E hE => ?_⟩
  have int_109 : permute_configuration_1 g⁻¹ (permute_configuration_1 g Z) = Z := funext
      fun α => PrimeLocalAnalysis.FiniteSetMeasure.reindex_inv_reindex_1 g (Z α)
  have hle_121 : modular_event_bound ((P : ℕ) ^ n) Z (fun α => prime_power_lift_condition_reindex g⁻¹ (E α)) p := by
    simpa [int_109] using finite_residue_type_property _ (permute_configuration_1 g Z) E p hE (fun α => (hL α).prime_power_lift_condition_reindex g) g⁻¹
  have h_loc_108 : (fun α => prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ (E α))) = E := funext fun α => by
    simpa using PrimeLocalAnalysis.FiniteSetMeasure.reindex_inv_reindex_1 g⁻¹ (E α)
  have key := hw P hP (fun α => prime_power_lift_condition_reindex g⁻¹ (E α)) g hle_121.1
  rw [h_loc_108] at key
  have h_loc_10644 : A.map_105 P (g • y) = g • A.map_105 P y := DenseRationalPlaceSystem.residue_map_permute P g y
  rw [← key, h_loc_10644, _root_.dist_smul]
  exact h P hP h_loc_24806 _ hle_121

def modular_family_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (w : rational_place_family_1 A n σ) (y : A.M.F) (e p m : ℝ) (g : configuration_permutation_subgroup), period_derivation_condition S Z w y e
          p m →
      prime_cutoff_compatible S w → (∀ α, Loc (Z α)) → period_derivation_condition S (permute_configuration_1 g Z) w (g • y) e p m

theorem residue_cardinality_estimate : modular_family_condition := by
  intro A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h⟩ := prime_residue_fiber_condition_holds S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP h_loc_24806 E hE => h P hP h_loc_24806 g E hE⟩

def prime_residue_card_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → residue_measure) (Y : τ → residue_measure) (v :
          rational_place_family_1 A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    period_derivation_condition S Y v y e p m →
    S.prime_interval_estimate m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    period_derivation_condition S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

theorem modular_prime_estimate : prime_residue_card_condition := by
  intro A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ h hΦ
  refine prime_index_criterion S _ _ _ _ (prime_cutoff_condition_holds S _ _ _ _ h hΦ) le_rfl fun P _ hP E hE => ?_
  exact hP.1 _ (residue_mass_condition_holds _ Z E p Y (Φ P) hE hP.2.1 hP.2.2)

def prime_residue_extension_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (w : rational_place_family_1 A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (semiring_polynomial : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.finite_place_sum_bound, LipschitzWith 1 (semiring_polynomial P)) → (∀ P ∈ S.finite_place_sum_bound, ∀ x, A.map_105 P (f x) = semiring_polynomial P (A.map_105 P
        x)) →
    period_derivation_condition S Z w y e p m → period_derivation_condition S Z (fun P E => semiring_polynomial P (w P E)) (f y) e p m

theorem finite_prime_configuration_bound : prime_residue_extension_condition := by
  intro A d n S σ _ _ Z w y e p m f semiring_polynomial hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP h_loc_24806 E hE)

def prime_residue_dimension_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (w : rational_place_family_1 A n σ) (y : A.M.F) (e p m : ℝ) (w' : rational_place_family_1 A n σ) (y' :
          A.M.F)
      (e' m' : ℝ),
    period_derivation_condition S Z w y e p m → period_derivation_condition S Z w' y' e' p m' → S.ArithmeticComplexityBounds y → S.ArithmeticComplexityBounds y' →
    period_derivation_condition S Z
        (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.residue_constant_2) p (m + m' + S.residue_scale)

theorem finite_residue_dimension_criterion : prime_residue_dimension_condition := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  refine prime_index_criterion S _ _ _ _ (prime_cutoff_condition_holds S _ _ _ _ (prime_cutoff_condition_holds S _ _ _ _ h h')
    (residue_specialization_bilinear_bound S y y' hy hy')) le_rfl fun P _ ⟨⟨hw, hw'⟩, ht⟩ E hE => ?_
  linarith [hw E hE, hw' E hE, ht.2.1, dist_translate_scaled_sum (A.map_105 P y) (A.map_105 P y') (w P E) (w' P E),
    dist_triangle (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') (w P E ⊞₂ w' P E)]

def prime_residue_bound_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (w : rational_place_family_1 A n σ) (y : A.M.F) (e p m : ℝ) (w' : rational_place_family_1 A n σ) (y' :
          A.M.F)
      (e' m' m'' : ℝ),
    period_derivation_condition S Z w y e p m → period_derivation_condition S Z w' y' e' p m' → S.ArithmeticComplexityBounds y → S.ArithmeticComplexityBounds y' → SmoothHomogeneousFamily S Z p m'' →
    m + m' + m'' + S.residue_scale < S.finite_place_sum_bound.card →
    ∃ P ∈ S.finite_place_sum_bound, ∃ E, siegel_uniformization_1
        (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.residue_constant_2

theorem finite_residue_selection : prime_residue_bound_condition := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' int_109 hlt
  obtain ⟨P, hP, ⟨⟨hw, hw'⟩, ⟨E, hE⟩⟩, ht⟩ := prime_number_bound S _ _
    (prime_cutoff_condition_holds S _ _ _ _ (prime_cutoff_condition_holds S _ _ _ _ (prime_cutoff_condition_holds S _ _ _ _ h h') int_109)
      (residue_specialization_bilinear_bound S y y' hy hy')) hlt
  have h_loc_10644 : dist (A.map_105 P y) (A.map_105 P y') ≤ dist y y' := by
    simpa using (DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul y y'
  refine ⟨P, hP, E, hE.1, abs_le.2 ⟨?_, ?_⟩⟩ <;>
  linarith [hw E hE, hw' E hE, ht.2.2.1,
    dist_triangle4 (w P E) (A.map_105 P y) (A.map_105 P y') (w' P E),
    dist_triangle4 (A.map_105 P y) (w P E) (w' P E) (A.map_105 P y'), dist_comm (w P E) (A.map_105 P y),
    dist_comm (w' P E) (A.map_105 P y')]

end ExplicitBounds_1.meromorphic_valuation_condition_2

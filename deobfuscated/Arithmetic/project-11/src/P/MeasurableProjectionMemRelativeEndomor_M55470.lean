import P.MeasureBoundOfPrimeDecomposition_M57609
import P.TransformSubmoduleMono_M07586
import P.ArithmeticAction_M79861

open MeasureTheory
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101 Ari_102.int_102 Ari_102.Pri_101.prime_power_bound_condition

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ}

private def bounded_arithmetic_family (P : HomogeneousEliminationData) (D : ℕ) (H : Set (B → ℕ)) : Set (Ari_100 B) :=
  {ω | ∃ h ∈ H, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β}

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem exists_translated_threshold (P : HomogeneousEliminationData) (D : ℕ) {ω : Ari_100 B} (hω : ω ∈ P.BoundedProductRing) :
    ∃ h : B → ℕ, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β := by
  refine ⟨fun β => (TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β).toNat, fun β => ?_⟩
  have wed_100 := (hω.1 β).2
  have hx := (hω.2 β).1
  simp only [elliptic_quotient_parameter] at wed_100
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simp only [TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt]
  omega

private theorem measurable_projection_mem_relative_endomorphisms (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) {E : Set (Ari_100 B)}
    (hE : MeasurableSet E) :
    X.e E ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) :=
  ⟨(X.event_measure_properties.2.2.2.2 _).1 (X.C.cell_compatible_of_measurable P.measurable_set_arithmetic_family) E hE,
    (X.event_measure_properties.2.2.2.2 _).1 (X.C.cell_compatible_of_measurable (P.measurable_set_arithmetic_family.diff P.measurable_set_bounded_product_ring)) E hE⟩

private def threshold_endomorphism (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (E : Set (Ari_100 B)) : (X.transform_compatible P).toint_102.admissible_endomorphisms :=
  PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P) (X.e E)

private theorem map_top_inter_cell (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) {E : Set (Ari_100 B)}
    (hE : MeasurableSet E) :
    Sub.transform_submodule (threshold_endomorphism X P E) ⊤ = X.trdeg_of_independent_coordinate_polynomials P (X.C.cell (E ∩ P.represents_uniformized_map)) := by
  have hM : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 B)) := P.measurable_set_arithmetic_family
  have cut : (X.M P).transform_submodule (X.e E) = X.C.cell (E ∩ P.represents_uniformized_map) := by
    rw [TranslatedThresholdFamily.M, ← X.event_measure_properties.2.2.2.1 P.represents_uniformized_map hM, ← Sub.transform_submodule_mul, ← X.event_measure_properties.2.1 E P.represents_uniformized_map hE hM,
      X.event_measure_properties.2.2.2.1 _ (hE.inter hM)]
  rw [← PrimeSubmodules.residue_specialization_top (X.matrix_submodule_le P), threshold_endomorphism,
    PrimeSubmodules.transform_submodule_arithmetic_action (measurable_projection_mem_relative_endomorphisms X P hE) le_rfl, cut]

private theorem threshold_image_le_valuation_bound (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) {S : Ω.Sub Unit}
    (hS : X.C.filtration_pair_compatible_1 S) {E : Set (Ari_100 B)} (hE : MeasurableSet E) :
    (X.trdeg_of_independent_coordinate_polynomials P S).transform_submodule (threshold_endomorphism X P E) ≤ X.trdeg_of_independent_coordinate_polynomials P S := by
  have hM : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 B)) := P.measurable_set_arithmetic_family
  have key : ∀ T : Ω.Sub Unit, X.C.filtration_pair_compatible_1 T → T.transform_submodule (X.e E) ≤ T := fun T hT =>
    (X.event_measure_properties.2.2.2.2 T).1 hT E hE
  have hMk : (X.M P).transform_submodule (X.e E) ≤ X.M P := key _ (X.C.cell_compatible_of_measurable hM)
  have h_le_2489 : (X.matrix_submodule P).transform_submodule (X.e E) ≤ X.matrix_submodule P :=
    key _ (X.C.cell_compatible_of_measurable (hM.diff P.measurable_set_bounded_product_ring))
  have hSM : (S ⊓ X.M P).transform_submodule (X.e E) ≤ S ⊓ X.M P :=
    le_inf ((MatrixMeasure_10.transform_submodule_mono _ inf_le_left).trans (key S hS))
      ((MatrixMeasure_10.transform_submodule_mono _ inf_le_right).trans hMk)
  rw [TranslatedThresholdFamily.trdeg_of_independent_coordinate_polynomials, ← PrimeSubmodules.interval_map_inf_sup (X.matrix_submodule_le P) S, threshold_endomorphism,
    PrimeSubmodules.transform_submodule_arithmetic_action (measurable_projection_mem_relative_endomorphisms X P hE) (sup_le inf_le_right (X.matrix_submodule_le P))]
  exact (interval_subspace_map (X.matrix_submodule_le P) Unit).mono
    ((Sub.transform_submodule_galois_connection (X.e E)).l_sup.trans_le (sup_le_sup hSM h_le_2489))

theorem polynomial_measure_condition_holds_1 : polynomial_measure_condition_1 := by
  intro p _ B _ _ j Ω κ X P D G hG S hS i
  have hM : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 B)) := P.measurable_set_arithmetic_family
  have hK : MeasurableSet (P.represents_uniformized_map \ P.BoundedProductRing : Set (Ari_100 B)) := hM.diff P.measurable_set_bounded_product_ring
  have h_linIndep_45 : Measurable (TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D : Ari_100 B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  have hlo_133 : ∀ H : Set (B → ℕ), MeasurableSet (bounded_arithmetic_family (p := p) P D H) := fun H =>
    h_linIndep_45 (MeasurableSet.of_discrete (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
  set E := bounded_arithmetic_family (p := p) P D {i}
  set F := bounded_arithmetic_family (p := p) P D {i}ᶜ
  have hE : MeasurableSet E := hlo_133 _
  have hF : MeasurableSet F := hlo_133 _
  have one : threshold_endomorphism X P E + threshold_endomorphism X P Eᶜ = 1 := by
    rw [threshold_endomorphism, threshold_endomorphism,
      ← PrimeSubmodules.witt_action_add (measurable_projection_mem_relative_endomorphisms X P hE) (measurable_projection_mem_relative_endomorphisms X P hE.compl),
      ← X.event_measure_properties.2.2.1 _ _ hE hE.compl disjoint_compl_right, Set.union_compl_self, X.event_measure_properties.1,
      PrimeSubmodules.one_matrix_action]
  have h_le_5769 : Sub.transform_submodule (threshold_endomorphism X P E) ⊤ ≤ G.fg_adjoin_and_is_transcendence_basis {i} := by
    rw [map_top_inter_cell X P hE, hG]
    exact (interval_subspace_map (X.matrix_submodule_le P) Unit).mono
      (X.C.cell_mono_of_ae_le (hE.inter hM) hE Set.inter_subset_left.eventuallyLE)
  have sub : Eᶜ ∩ P.represents_uniformized_map ⊆ F ∩ P.represents_uniformized_map ∪ P.represents_uniformized_map \ P.BoundedProductRing := by
    rintro ω ⟨hω, h_le_1914⟩
    by_cases hR : ω ∈ P.BoundedProductRing
    · obtain ⟨h, common_divisor_coordinates⟩ := exists_translated_threshold (p := p) P D hR
      refine Or.inl ⟨⟨h, fun hi => hω ⟨i, rfl, fun β => ?_⟩, common_divisor_coordinates⟩, h_le_1914⟩
      rw [common_divisor_coordinates β, Set.mem_singleton_iff.1 hi]
    · exact Or.inr ⟨h_le_1914, hR⟩
  have cells : X.C.cell (Eᶜ ∩ P.represents_uniformized_map) ⊓ X.M P ≤ X.C.cell F ⊓ X.M P ⊔ X.matrix_submodule P := by
    rw [TranslatedThresholdFamily.M, TranslatedThresholdFamily.matrix_submodule, ← X.C.cell_inter _ _ hF hM, ← X.C.cell_union _ _ (hF.inter hM) hK]
    exact inf_le_left.trans
      (X.C.cell_mono_of_ae_le (hE.compl.inter hM) ((hF.inter hM).union hK) sub.eventuallyLE)
  have associated_submodule_formula : Sub.transform_submodule (threshold_endomorphism X P Eᶜ) ⊤ ≤ G.fg_adjoin_and_is_transcendence_basis {i}ᶜ := by
    rw [map_top_inter_cell X P hE.compl, hG, PrimeSubmodules.quotient_le_iff_le_sup]
    exact cells
  have frame_matrix_empty : G.thi_100 ∅ = 0 := by simp [MonodromySubspaceConditions.thi_100]
  have derivation_zero_of_zero_on_generators : G.π i * threshold_endomorphism X P Eᶜ = 0 := by
    rw [← MatrixMeasure_10.transform_top_eq_bot_iff, ← le_bot_iff, Sub.transform_submodule_mul]
    refine (MatrixMeasure_10.transform_submodule_mono _ associated_submodule_formula).trans (le_of_eq ?_)
    rw [MonodromySubspaceConditions.fg_adjoin_and_is_transcendence_basis, ← Sub.transform_submodule_mul, ← G.frame_matrix_singleton, G.frame_matrix_mul, Set.inter_compl_self, frame_matrix_empty,
      MatrixMeasure_10.transform_top_eq_bot_iff]
  have h_loc_12668 : G.thi_100 {i}ᶜ * threshold_endomorphism X P E = 0 := by
    rw [← MatrixMeasure_10.transform_top_eq_bot_iff, ← le_bot_iff, Sub.transform_submodule_mul]
    refine (MatrixMeasure_10.transform_submodule_mono _ h_le_5769).trans (le_of_eq ?_)
    rw [MonodromySubspaceConditions.fg_adjoin_and_is_transcendence_basis, ← Sub.transform_submodule_mul, G.frame_matrix_mul, Set.compl_inter_self, frame_matrix_empty,
      MatrixMeasure_10.transform_top_eq_bot_iff]
  have split : G.π i + G.thi_100 {i}ᶜ = 1 := by
    rw [← G.frame_matrix_singleton, ← G.frame_matrix_disjoint_union disjoint_compl_right, Set.union_compl_self, G.frame_measure_univ]
  have eq : G.π i = threshold_endomorphism X P E :=
    calc G.π i = G.π i * (threshold_endomorphism X P E + threshold_endomorphism X P Eᶜ) := by rw [one, mul_one]
      _ = G.π i * threshold_endomorphism X P E := by rw [mul_add, derivation_zero_of_zero_on_generators, add_zero]
      _ = (G.π i + G.thi_100 {i}ᶜ) * threshold_endomorphism X P E := by rw [add_mul, h_loc_12668, add_zero]
      _ = threshold_endomorphism X P E := by rw [split, one_mul]
  rw [eq]
  exact threshold_image_le_valuation_bound X P hS hE

end w_arith.PrimeSumEstimates

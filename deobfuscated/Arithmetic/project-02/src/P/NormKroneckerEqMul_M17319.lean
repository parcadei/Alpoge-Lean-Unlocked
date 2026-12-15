module

public import P.CardLeValuationSublevelCard_M21864
public import P.MeasurableSetArithmeticFamily_M59107
import P.ArithmeticAction_M79861
import P.TransformSubmoduleMono_M07586
import P.PowUnit_M60539

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ}

namespace TranslatedThresholdFamily
variable (X : TranslatedThresholdFamily p Ω j κ)
theorem event_measure_properties : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.transform_submodule (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.filtration_pair_compatible_1 S ↔ ∀ E, MeasurableSet E → Sub.transform_submodule (X.e E) S ≤ S := (exists_multiplicative_probability X.C).choose_spec
theorem matrix_submodule_le (P : HomogeneousEliminationData) : X.matrix_submodule P ≤ X.M P :=
  X.C.cell_mono_of_ae_le (P.measurable_set_arithmetic_family.diff P.measurable_set_bounded_product_ring) P.measurable_set_arithmetic_family Set.sdiff_subset.eventuallyLE
abbrev transform_compatible (P : HomogeneousEliminationData) : Fin_101.{0} (preserves_product_and_polynomial p) := Ω.interval_rank_measure (X.matrix_submodule P) (X.M P) (X.matrix_submodule_le P)
abbrev trdeg_of_independent_coordinate_polynomials (P : HomogeneousEliminationData) (S : Ω.Sub Unit) : (X.transform_compatible P).Sub Unit := interval_subspace_map (X.matrix_submodule_le P) Unit S
def exists_polynomial_relation_of_finrank_lt (P : HomogeneousEliminationData) (D : ℕ) (ω : Ari_100 B) (β : B) : ℤ := ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem weighted_integral_bound {E F : Set (Ari_100 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cell_mono_of_ae_le hE hF h.eventuallyLE

private theorem cell_transform_eq_inter {E F : Set (Ari_100 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).transform_submodule (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.event_measure_properties.2.2.2.1 F hF, ← Sub.transform_submodule_mul, ← X.event_measure_properties.2.1 E F hE hF, X.event_measure_properties.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toint_102.admissible_endomorphisms) (E : Set (Ari_100 B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).transform_submodule f ≤ X.C.cell E

variable {X} in
private theorem Stab.intertwining_of_right_inverse {f : Ω.toint_102.admissible_endomorphisms} {E F : Set (Ari_100 B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [X.C.cell_inter E F hE.1 hF.1]
  exact le_inf ((MatrixMeasure_10.transform_submodule_mono f inf_le_left).trans hE.2) ((MatrixMeasure_10.transform_submodule_mono f inf_le_right).trans hF.2)

variable {X} in
private theorem Stab.homogeneous_ideal_linear_specialization {f : Ω.toint_102.admissible_endomorphisms} {E F : Set (Ari_100 B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [X.C.cell_union E F hE.1 hF.1]
  exact (Sub.transform_submodule_galois_connection f).l_sup.trans_le (sup_le_sup hE.2 hF.2)

private theorem stab_finset_inter {f : Ω.toint_102.admissible_endomorphisms} {E : B → Set (Ari_100 B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨MeasurableSet.univ, le_top.trans X.C.cell_univ.ge⟩
  | insert β s _ ih => simpa only [Finset.set_biInter_insert] using (hE β).intertwining_of_right_inverse ih

private theorem stab_finset_union {f : Ω.toint_102.admissible_endomorphisms} {E : B → Set (Ari_100 B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by rw [X.C.cell_empty]; exact (Sub.transform_submodule_galois_connection f).l_bot.le⟩
  | insert β s _ ih => simpa only [Finset.set_biUnion_insert] using (hE β).homogeneous_ideal_linear_specialization ih

private theorem stab_of_commute_projection {f : Ω.toint_102.admissible_endomorphisms} {E : Set (Ari_100 B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E := by
  refine ⟨hE, ?_⟩
  rw [← X.event_measure_properties.2.2.2.1 E hE, ← Sub.transform_submodule_mul, h.eq]
  exact MatrixMeasure_10.transform_mul_le_transform _ _

omit [Fintype B] [DecidableEq B] in
private theorem measurable_fst_apply (β : B) : Measurable fun ω : Ari_100 B => (ω β).1 := (measurable_pi_apply β).fst
omit [Fintype B] [DecidableEq B] in
private theorem measurable_second_coordinate (β : B) : Measurable fun ω : Ari_100 B => (ω β).2 := (measurable_pi_apply β).snd

private theorem mem_of_preserves_threshold_cells (P : HomogeneousEliminationData) {f : Ω.toint_102.admissible_endomorphisms}
    (wed_100 : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (elliptic_quotient_parameter ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).transform_submodule f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) := by
  have sum_mul_map_sub_sum : ∀ β (a : ℝ), X.Stab f {ω | a ≤ elliptic_quotient_parameter ω β} := fun β a =>
    have hF : MeasurableSet {v : B → ℝ | a ≤ v β} := measurableSet_le measurable_const (measurable_pi_apply β)
    X.stab_of_commute_projection (measurable_quotient_parameter hF) (wed_100 _ hF)
  have variable_degree_and_coeff_le : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (measurable_second_coordinate β), hx β a⟩
  have hM : X.Stab f P.represents_uniformized_map := by
    convert X.stab_finset_inter (fun β => (sum_mul_map_sub_sum β P.A).intertwining_of_right_inverse (variable_degree_and_coeff_le β 0)) Finset.univ using 1
    ext ω
    simp [HomogeneousEliminationData.represents_uniformized_map]
  have hK : X.Stab f (P.represents_uniformized_map \ P.BoundedProductRing) := by
    convert hM.intertwining_of_right_inverse (X.stab_finset_union (fun β => (sum_mul_map_sub_sum β (P.A + P.Δ)).homogeneous_ideal_linear_specialization (variable_degree_and_coeff_le β P.R)) Finset.univ) using 1
    ext ω
    simp only [HomogeneousEliminationData.represents_uniformized_map, HomogeneousEliminationData.BoundedProductRing, HomogeneousEliminationData.prime_arithmetic_families, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    refine and_congr_right fun h => ⟨fun h' => ?_, fun ⟨β, hβ⟩ h' => ?_⟩
    · by_contra ne
      simp only [not_exists, not_or, not_le] at ne
      exact h' ⟨fun β => ⟨(h β).1, (ne β).1⟩, fun β => ⟨(h β).2, (ne β).2⟩⟩
    · exact hβ.elim (h'.1 β).2.not_ge (h'.2 β).2.not_ge
  exact ⟨hM.2, hK.2⟩

private theorem measurable_event_mem_matrix_space (P : HomogeneousEliminationData) {E : Set (Ari_100 B)} (hE : MeasurableSet E) : X.e E ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) :=
  ⟨(X.event_measure_properties.2.2.2.2 _).1 (X.C.cell_compatible_of_measurable P.measurable_set_arithmetic_family) E hE,
    (X.event_measure_properties.2.2.2.2 _).1 (X.C.cell_compatible_of_measurable (P.measurable_set_arithmetic_family.diff P.measurable_set_bounded_product_ring)) E hE⟩

private theorem cell_valuation_mono (P : HomogeneousEliminationData) {E F : Set (Ari_100 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.BoundedProductRing ⊆ F) : X.trdeg_of_independent_coordinate_polynomials P (X.C.cell E) ≤ X.trdeg_of_independent_coordinate_polynomials P (X.C.cell F) := by
  have hM : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 B)) := P.measurable_set_arithmetic_family
  have hK := hM.diff P.measurable_set_bounded_product_ring
  rw [PrimeSubmodules.quotient_le_iff_le_sup, M, matrix_submodule, ← X.C.cell_inter _ _ hE hM, ← X.C.cell_inter _ _ hF hM,
    ← X.C.cell_union _ _ (hF.inter hM) hK]
  refine X.weighted_integral_bound (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.BoundedProductRing
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

private def exists_unique_adic_variable_lift (P : HomogeneousEliminationData) (E : Set (Ari_100 B)) : (X.transform_compatible P).toint_102.admissible_endomorphisms := PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P) (X.e E)

private theorem lift_top_eq_cell (P : HomogeneousEliminationData) {E : Set (Ari_100 B)} (hE : MeasurableSet E) :
    Sub.transform_submodule (X.exists_unique_adic_variable_lift P E) ⊤ = X.trdeg_of_independent_coordinate_polynomials P (X.C.cell E) := by
  have hM : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 B)) := P.measurable_set_arithmetic_family
  have cut : (X.M P).transform_submodule (X.e E) = X.C.cell (E ∩ P.represents_uniformized_map) := X.cell_transform_eq_inter hE hM
  rw [← PrimeSubmodules.residue_specialization_top (X.matrix_submodule_le P), exists_unique_adic_variable_lift, PrimeSubmodules.transform_submodule_arithmetic_action (X.measurable_event_mem_matrix_space P hE) le_rfl, cut]
  exact le_antisymm (X.cell_valuation_mono P (hE.inter hM) hE fun ω hω => hω.1.1)
    (X.cell_valuation_mono P hE (hE.inter hM) fun ω hω => ⟨hω.1, fun β => ⟨(hω.2.1 β).1, (hω.2.2 β).1⟩⟩)

private theorem measure_zero_of_disjoint_bounded_ring (P : HomogeneousEliminationData) {E : Set (Ari_100 B)} (hE : MeasurableSet E) (h : E ∩ P.BoundedProductRing ⊆ ∅) : X.exists_unique_adic_variable_lift P E = 0 := by
  rw [← MatrixMeasure_10.transform_top_eq_bot_iff, X.lift_top_eq_cell P hE, ← le_bot_iff, ← interval_map_bot (X.matrix_submodule_le P) Unit, ← X.C.cell_empty]
  exact X.cell_valuation_mono P hE .empty h

private theorem lift_inter (P : HomogeneousEliminationData) {E F : Set (Ari_100 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    X.exists_unique_adic_variable_lift P (E ∩ F) = X.exists_unique_adic_variable_lift P E * X.exists_unique_adic_variable_lift P F := by
  rw [exists_unique_adic_variable_lift, X.event_measure_properties.2.1 E F hE hF, PrimeSubmodules.matrix_mul_action_eq_comp_apply (X.measurable_event_mem_matrix_space P hE) (X.measurable_event_mem_matrix_space P hF), exists_unique_adic_variable_lift, exists_unique_adic_variable_lift]

private theorem lift_disjoint_union (P : HomogeneousEliminationData) {E F : Set (Ari_100 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : X.exists_unique_adic_variable_lift P (E ∪ F) = X.exists_unique_adic_variable_lift P E + X.exists_unique_adic_variable_lift P F := by
  rw [exists_unique_adic_variable_lift, X.event_measure_properties.2.2.1 E F hE hF h, PrimeSubmodules.witt_action_add (X.measurable_event_mem_matrix_space P hE) (X.measurable_event_mem_matrix_space P hF), exists_unique_adic_variable_lift, exists_unique_adic_variable_lift]

private theorem lift_eq_of_set_eq (P : HomogeneousEliminationData) {E F : Set (Ari_100 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.BoundedProductRing = F ∩ P.BoundedProductRing) : X.exists_unique_adic_variable_lift P E = X.exists_unique_adic_variable_lift P F := by
  have hR : MeasurableSet (P.BoundedProductRing : Set (Ari_100 B)) := P.measurable_set_bounded_product_ring
  have cut : ∀ E, MeasurableSet E → X.exists_unique_adic_variable_lift P E = X.exists_unique_adic_variable_lift P (E ∩ P.BoundedProductRing) := fun E hE => by
    conv_lhs => rw [← Set.inter_union_sdiff E P.BoundedProductRing]
    rw [X.lift_disjoint_union P (hE.inter hR) (hE.diff hR) (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right),
      X.measure_zero_of_disjoint_bounded_ring P (hE.diff hR) fun ω hω => hω.1.2 hω.2, add_zero]
  rw [cut E hE, cut F hF, h]

variable (p) in
private def exi_113 (P : HomogeneousEliminationData) (D : ℕ) (H : Set (B → ℕ)) : Set (Ari_100 B) := {ω | ∃ h ∈ H, ∀ β, exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_polynomial_criterion (D : ℕ) (k : B → ℤ) : MeasurableSet (field_tower_polynomial_criterion (p := p) D k) := by
  have m : Measurable fun (ω : Ari_100 B) β => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
    Measurable.of_eval fun β => ((measurable_fst_apply β).mul_const _).floor
  exact m (MeasurableSet.of_discrete (s := {k' | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_set_finite_fiber (P : HomogeneousEliminationData) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (exi_113 p P D H) := by
  have m : Measurable (exists_polynomial_relation_of_finrank_lt (p := p) P D : Ari_100 B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_fst_apply β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p) in
private def norm_kronecker_eq_mul (P : HomogeneousEliminationData) (D : ℕ) (h : B → ℕ) : B → ℤ := fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem fiber_singleton_eq_cell (P : HomogeneousEliminationData) (D : ℕ) (h : B → ℕ) : exi_113 p P D {h} = field_tower_polynomial_criterion (p := p) D (norm_kronecker_eq_mul p P D h) := by
  ext ω
  simp only [exi_113, field_tower_polynomial_criterion, norm_kronecker_eq_mul, exists_polynomial_relation_of_finrank_lt, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' fun β => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem exceptional_set_union_bound (P : HomogeneousEliminationData) (D : ℕ) (H H' : Set (B → ℕ)) :
    exi_113 p P D (H ∪ H') = exi_113 p P D H ∪ exi_113 p P D H' := by
  ext ω
  simp only [exi_113, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem exceptional_fiber_comparison (P : HomogeneousEliminationData) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (exi_113 p P D H) (exi_113 p P D H') := by
  rw [Set.disjoint_left]
  rintro ω ⟨a, ha, complex_linear_part_basis⟩ ⟨b, hb, antilinear_part_eq⟩
  obtain rfl : a = b := funext fun β => Nat.cast_injective (R := ℤ) ((complex_linear_part_basis β).symm.trans (antilinear_part_eq β))
  exact Set.disjoint_left.1 h ha hb

variable (p B) in
private def box (P : HomogeneousEliminationData) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem box_mem_bounded_product_region (P : HomogeneousEliminationData) (D : ℕ) {ω : Ari_100 B} (hω : ω ∈ P.BoundedProductRing) : ω ∈ exi_113 p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have absolute_value_extension_estimate : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have wed_100 := hω.1 β
    have hx := hω.2 β
    simp only [elliptic_quotient_parameter] at wed_100
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [wed_100.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [wed_100.2, hx.1]) hq)⟩
  refine ⟨fun β => (exists_polynomial_relation_of_finrank_lt (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := absolute_value_extension_estimate β
    rw [Finset.mem_range, exists_polynomial_relation_of_finrank_lt]
    omega
  · have := absolute_value_extension_estimate β
    simp only [exists_polynomial_relation_of_finrank_lt]
    omega

omit [Fact p.Prime] in
private theorem fiber_inter_bounded_ring (P : HomogeneousEliminationData) (D : ℕ) (H : Set (B → ℕ)) :
    exi_113 p P D (H ∩ box B p P D) ∩ P.BoundedProductRing = exi_113 p P D H ∩ P.BoundedProductRing := by
  refine Set.Subset.antisymm (fun ω ⟨⟨h, hh, e⟩, hω⟩ => ⟨⟨h, hh.1, e⟩, hω⟩) fun ω ⟨⟨h, hh, e⟩, hω⟩ => ?_
  obtain ⟨h', hh', e'⟩ := box_mem_bounded_product_region (p := p) P D hω
  obtain rfl : h = h' := funext fun β => Nat.cast_injective (R := ℤ) ((e β).symm.trans (e' β))
  exact ⟨⟨h, ⟨hh, hh'⟩, e⟩, hω⟩

private theorem lift_fiber (P : HomogeneousEliminationData) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.exists_unique_adic_variable_lift P (exi_113 p P D {h}) = X.exists_unique_adic_variable_lift P (exi_113 p P D s) := by
  induction s using Finset.induction_on with
  | empty => exact (X.measure_zero_of_disjoint_bounded_ring P (measurable_set_finite_fiber P D _) fun ω ⟨⟨h, hh, _⟩, _⟩ => by simp at hh).symm
  | insert h s hs ih =>
    rw [Finset.sum_insert hs, ih, Finset.coe_insert, Set.insert_eq, exceptional_set_union_bound, X.lift_disjoint_union P
      (measurable_set_finite_fiber P D _) (measurable_set_finite_fiber P D _) (exceptional_fiber_comparison P D (Set.disjoint_singleton_left.2 hs))]

private theorem mem_box_of_lift_ne_zero (P : HomogeneousEliminationData) (D : ℕ) (h : B → ℕ) (ne : X.exists_unique_adic_variable_lift P (exi_113 p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hh
  refine ne (X.measure_zero_of_disjoint_bounded_ring P (measurable_set_finite_fiber P D _) ?_)
  rw [← fiber_inter_bounded_ring]
  rintro ω ⟨⟨h', ⟨rfl, hb⟩, -⟩, -⟩
  exact hh hb

private def compact_product_measure_estimate (P : HomogeneousEliminationData) (D : ℕ) : (B → ℕ) →₀ (X.transform_compatible P).toint_102.admissible_endomorphisms :=
  Finsupp.onFinset (box B p P D) (fun h => X.exists_unique_adic_variable_lift P (exi_113 p P D {h})) (X.mem_box_of_lift_ne_zero P D)

private theorem sum_product_components_eq_one (P : HomogeneousEliminationData) (D : ℕ) : (X.compact_product_measure_estimate P D).sum (fun _ f => f) = 1 := by
  rw [compact_product_measure_estimate, Finsupp.onFinset_sum _ fun _ => rfl, lift_fiber,
    X.lift_eq_of_set_eq P (measurable_set_finite_fiber P D _) .univ, exists_unique_adic_variable_lift, X.event_measure_properties.1, PrimeSubmodules.one_matrix_action]
  rw [Set.univ_inter, Set.inter_eq_right]
  exact fun ω => box_mem_bounded_product_region P D

private def parabolic_conjugation_integrality (P : HomogeneousEliminationData) (D : ℕ) : MonodromySubspaceConditions (X.transform_compatible P) (B → ℕ) where
  π := X.compact_product_measure_estimate P D
  idem h := (X.lift_inter P (measurable_set_finite_fiber P D _) (measurable_set_finite_fiber P D _)).symm.trans (by rw [Set.inter_self]; rfl)
  ske_100 h h' ne := (X.lift_inter P (measurable_set_finite_fiber P D _) (measurable_set_finite_fiber P D _)).symm.trans (by
    rw [(exceptional_fiber_comparison P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.measure_zero_of_disjoint_bounded_ring P .empty Set.inter_subset_left)
  total := X.sum_product_components_eq_one P D

private theorem arithmetic_action_on_coordinates (P : HomogeneousEliminationData) (D : ℕ) (h : B → ℕ) :
    (X.parabolic_conjugation_integrality P D).π h = PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P) (X.e (field_tower_polynomial_criterion (p := p) D (norm_kronecker_eq_mul p P D h))) := by
  rw [← fiber_singleton_eq_cell]
  rfl

private theorem fiber_cell_height_bound (P : HomogeneousEliminationData) (D : ℕ) (H : Set (B → ℕ)) :
    (X.parabolic_conjugation_integrality P D).fg_adjoin_and_is_transcendence_basis H = X.trdeg_of_independent_coordinate_polynomials P (X.C.cell (exi_113 p P D H)) := by
  classical
  have pr : (X.parabolic_conjugation_integrality P D).thi_100 H = X.exists_unique_adic_variable_lift P (exi_113 p P D H) := by
    change (X.compact_product_measure_estimate P D).sum _ = _
    rw [compact_product_measure_estimate, Finsupp.onFinset_sum _ fun _ => by simp, ← Finset.sum_filter, lift_fiber]
    refine X.lift_eq_of_set_eq P (measurable_set_finite_fiber P D _) (measurable_set_finite_fiber P D _) ?_
    rw [← fiber_inter_bounded_ring P D H, Finset.coe_filter, Set.inter_comm H]
    rfl
  rw [MonodromySubspaceConditions.fg_adjoin_and_is_transcendence_basis, pr, X.lift_top_eq_cell P (measurable_set_finite_fiber P D H)]

private theorem exists_bounded_automorphy_factor (P : HomogeneousEliminationData) {D : ℕ} {F : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p) → Ω.toint_102.admissible_endomorphisms} (hF : X.endomorphism_degree_condition D F)
    (keep : ∀ ξ, F ξ ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P)) :
    ∃ co : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ (X.transform_compatible P).toint_102.admissible_endomorphisms, (∀ ξ, PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P) (F ξ) = complex_coordinate_components co ξ) ∧
      ∀ I h h', (X.parabolic_conjugation_integrality P D).π h' * co I * (X.parabolic_conjugation_integrality P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β := by
  refine PrimeSubmodules.polynomial_relation_of_independent_subfamily (X.parabolic_conjugation_integrality P D) _ (fun I h h' => ∀ β, h' β * p ^ j β = h β * p ^ j β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β)
    fun h h' => ?_
  obtain ⟨co, supp, val⟩ := hF (norm_kronecker_eq_mul p P D h) (norm_kronecker_eq_mul p P D h')
  have m := X.measurable_event_mem_matrix_space P (measurable_polynomial_criterion (p := p) D (norm_kronecker_eq_mul p P D h))
  have m' := X.measurable_event_mem_matrix_space P (measurable_polynomial_criterion (p := p) D (norm_kronecker_eq_mul p P D h'))
  have mem : ∀ I, co I ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) :=
    PrimeSubmodules.etale_eval_mem_minimal_prime (p := p) co (Subalgebra.toSubmodule _) fun ξ =>
      (Subalgebra.mem_toSubmodule _).2 (val ξ ▸ mul_mem (mul_mem m' (keep ξ)) m)
  refine ⟨co.mapRange _ PrimeSubmodules.zero_matrix_action, fun I hI β => ?_, fun ξ => ?_⟩
  · have := supp I (Finsupp.support_mapRange hI) β
    simp only [norm_kronecker_eq_mul] at this
    zify
    linear_combination -this
  · rw [PrimeSubmodules.components_map_range _ co mem, ← val, PrimeSubmodules.matrix_mul_action_eq_comp_apply (mul_mem m' (keep ξ)) m, PrimeSubmodules.matrix_mul_action_eq_comp_apply m' (keep ξ), arithmetic_action_on_coordinates, arithmetic_action_on_coordinates]

private theorem projection_eq_zero_of_gap {D c : ℕ} {f : Ω.toint_102.admissible_endomorphisms} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).transform_submodule f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) : X.e (field_tower_polynomial_criterion (p := p) D k') * f * X.e (field_tower_polynomial_criterion (p := p) D k) = 0 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have m : ∀ a : ℝ, MeasurableSet {ω : Ari_100 B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (measurable_fst_apply β)
  have up : X.C.cell (field_tower_polynomial_criterion (p := p) D k) ≤ X.C.cell {ω | k β / (p : ℝ) ^ D ≤ (ω β).1} :=
    X.weighted_integral_bound (measurable_polynomial_criterion D k) (m _) fun ω hω => (div_le_iff₀ hq).2 (hω β ▸ Int.floor_le _)
  rw [← MatrixMeasure_10.transform_top_eq_bot_iff, Sub.transform_submodule_mul, Sub.transform_submodule_mul, X.event_measure_properties.2.2.2.1 _ (measurable_polynomial_criterion D k),
    ← le_bot_iff]
  refine (MatrixMeasure_10.transform_submodule_mono _ ((MatrixMeasure_10.transform_submodule_mono f up).trans (hf _))).trans ?_
  rw [X.cell_transform_eq_inter (measurable_polynomial_criterion D k') (m _), ← X.C.cell_empty]
  refine X.weighted_integral_bound ((measurable_polynomial_criterion D k').inter (m _)) .empty fun ω hω => ?_
  have low : k β / (p : ℝ) ^ D - c / (p : ℝ) ^ D ≤ (ω β).1 := hω.2
  rw [← sub_div, div_le_iff₀ hq] at low
  have : k β - c ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ := Int.le_floor.2 (by exact_mod_cast low)
  rw [hω.1 β] at this
  omega
end TranslatedThresholdFamily

namespace WittUnitFamily
variable {X : TranslatedThresholdFamily p Ω j κ} {D c : ℕ} (u : WittUnitFamily X D c) (P : HomogeneousEliminationData)
private theorem first_component_mem_matrix_space (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) : (u.U ξ).1 ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) :=
  X.mem_of_preserves_threshold_cells P (u.measurable_family_eq ξ) fun β a => (u.residue_bound_eq ξ β a).le

private theorem inv_mem_of_residue_ne_zero (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) : (u.U ξ)⁻¹.1 ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) :=
  X.mem_of_preserves_threshold_cells P (fun F hF => (u.measurable_family_eq ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.residue_bound_eq ξ β a]
    rw [← Sub.transform_submodule_mul, Units.inv_mul, Sub.transform_submodule_one]

private def transform_unit (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) : (X.transform_compatible P).toint_102.admissible_endomorphismsˣ := PrimeSubmodules.interval_unit (u.U ξ) (u.first_component_mem_matrix_space P ξ) (u.inv_mem_of_residue_ne_zero P ξ)

private theorem parabolic_projection_mul_eq_zero (ξ ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (h h' : B → ℕ) (β : B) (hh : h β + (c + 1) < h' β) :
    (X.parabolic_conjugation_integrality P D).π h' * ((u.transform_unit P ε)⁻¹ * (u.transform_unit P ξ)⁻¹ * u.transform_unit P (ξ + ε)).1 * (X.parabolic_conjugation_integrality P D).π h = 0 := by
  have m := fun h => X.measurable_event_mem_matrix_space P (TranslatedThresholdFamily.measurable_polynomial_criterion (p := p) D (TranslatedThresholdFamily.norm_kronecker_eq_mul p P D h))
  have m768693 := mul_mem (u.inv_mem_of_residue_ne_zero P ε) (u.inv_mem_of_residue_ne_zero P ξ)
  have com_124 := mul_mem m768693 (u.first_component_mem_matrix_space P (ξ + ε))
  have eq : ((u.transform_unit P ε)⁻¹ * (u.transform_unit P ξ)⁻¹ * u.transform_unit P (ξ + ε)).1 =
      PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P) ((u.U ε)⁻¹.1 * (u.U ξ)⁻¹.1 * (u.U (ξ + ε)).1) := by
    rw [PrimeSubmodules.matrix_mul_action_eq_comp_apply m768693 (u.first_component_mem_matrix_space P _), PrimeSubmodules.matrix_mul_action_eq_comp_apply (u.inv_mem_of_residue_ne_zero P ε) (u.inv_mem_of_residue_ne_zero P ξ)]
    rfl
  rw [eq, TranslatedThresholdFamily.arithmetic_action_on_coordinates, TranslatedThresholdFamily.arithmetic_action_on_coordinates, ← PrimeSubmodules.matrix_mul_action_eq_comp_apply (m h') com_124, ← PrimeSubmodules.matrix_mul_action_eq_comp_apply (mul_mem (m h') com_124) (m h),
    ← Units.val_mul, ← Units.val_mul, X.projection_eq_zero_of_gap (u.automorphy_factor_action ξ ε β) (by simp only [TranslatedThresholdFamily.norm_kronecker_eq_mul]; omega), PrimeSubmodules.zero_matrix_action]
end WittUnitFamily

theorem exists_prime_rich_interval {X : TranslatedThresholdFamily p Ω j κ} {D c : ℕ} (u : WittUnitFamily X D c) (P : HomogeneousEliminationData) :
    ∃ w : SubobjectIntervalQuotient (X.transform_compatible P) j (c + 1),
      (∀ H : Set (B → ℕ), w.G.fg_adjoin_and_is_transcendence_basis H = X.trdeg_of_independent_coordinate_polynomials P (X.C.cell {ω | ∃ h ∈ H, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.trdeg_of_independent_coordinate_polynomials P S).transform_submodule (w.U ξ).1 = X.trdeg_of_independent_coordinate_polynomials P (S.transform_submodule (u.U ξ).1) := by
  obtain ⟨co, val, hom⟩ := X.exists_bounded_automorphy_factor P u.poly (u.first_component_mem_matrix_space P)
  obtain ⟨homogeneous_coeff_of_weighted_homogeneous, val', hom'⟩ := X.exists_bounded_automorphy_factor P u.uniform_fiber_lower_bound (u.inv_mem_of_residue_ne_zero P)
  have zero : u.transform_unit P 0 = 1 := Units.ext ((congrArg (fun v : Ω.toint_102.admissible_endomorphismsˣ => PrimeSubmodules.arithmeticAction_1 _ v.1) u.zero).trans PrimeSubmodules.one_matrix_action)
  exact ⟨⟨X.parabolic_conjugation_integrality P D, u.transform_unit P, zero, co, homogeneous_coeff_of_weighted_homogeneous, val, val', fun I h h' ne => ne.elim (hom I h h') (hom' I h h'),
    u.parabolic_projection_mul_eq_zero P⟩, X.fiber_cell_height_bound P D, fun ξ S hS => PrimeSubmodules.transform_submodule_arithmetic_action (u.first_component_mem_matrix_space P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem translated_relation_at_index (P : HomogeneousEliminationData) (D : ℕ) {ω : Ari_100 B} {β : B} {h : ℕ} (e : TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', HomogeneousEliminationData.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem prime_power_complexity_bound (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [bounded_complexity_of_uniform_implication, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem translated_relation_of_degree (P : HomogeneousEliminationData) {D s : ℕ} (hs : s ≤ p ^ D) {ω : Ari_100 B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D := by
    simpa using prime_power_complexity_bound (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [bounded_complexity_of_uniform_implication, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (translated_relation_at_index P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

namespace IntervalQuotientLift
variable {M : Fin_101.{0} (preserves_product_and_polynomial p)} {c s : ℕ} {w : SubobjectIntervalQuotient M j c} {η : ℝ} (g : IntervalQuotientLift w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bot_1 : g.lift ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos_1 (L := g.N.Sub Unit) ((g.multiplier_le_cubic ⊥).trans_eq (by rw [bottom_weight_eq_zero, mul_zero]))
end IntervalQuotientLift

private theorem TranslatedThresholdFamily.ratio_multiplier_le_one (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (S : Ω.Sub Unit) : eta_100 (X.trdeg_of_independent_coordinate_polynomials P S) ≤ 1 := by
  have top : eta_100 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cell_univ, ← val_eq_ratio_multiplier, X.C.val_cell _ .univ, X.law, probReal_univ]
  have h₁ : eta_100 (S ⊓ X.M P) ≤ eta_100 (⊤ : Ω.Sub Unit) := subspace_measure_strict_mono.monotone le_top
  have h₂ : 0 ≤ eta_100 (S ⊓ X.matrix_submodule P) := ENNReal.toReal_nonneg
  rw [PrimeSubmodules.exists_restricted_matrix_bounds]
  linarith

private theorem linear_fraction_zero_eq_sum (T : Finset B) (ω : Ari_100 B) : polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [polynomial_expression_bound_map_of_monomials, exists_bounded_eliminant_of_invariant_family, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Mod
variable {X : TranslatedThresholdFamily p Ω j κ} {P : HomogeneousEliminationData} {D c s : ℕ} {η : ℝ} {w : SubobjectIntervalQuotient (X.transform_compatible P) j (c + 1)} (g : IntervalQuotientLift w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.fg_adjoin_and_is_transcendence_basis H = X.trdeg_of_independent_coordinate_polynomials P (X.C.cell {ω | ∃ h ∈ H, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measure_complexity_sublevel_bound (d : B → ℕ) :
    MeasurableSet (P.BoundedProductRing ∩ {ω : Ari_100 B | ∀ β, |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2}) := by
  refine P.measurable_set_bounded_product_ring.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_coordinates).sub_const _).abs measurable_const

include hw
private theorem transcendence_basis_le_valuation_bound {H : Set (B → ℕ)} {F : Set (Ari_100 B)} (hF : MeasurableSet F)
    (h : TranslatedThresholdFamily.exi_113 p P D H ∩ P.BoundedProductRing ⊆ F) : w.G.fg_adjoin_and_is_transcendence_basis H ≤ X.trdeg_of_independent_coordinate_polynomials P (X.C.cell F) :=
  (hw H).trans_le (X.cell_valuation_mono P (TranslatedThresholdFamily.measurable_set_finite_fiber P D H) hF h)

private theorem singleton_le_lift_cell (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.fg_adjoin_and_is_transcendence_basis {d} ≤ g.lift (X.trdeg_of_independent_coordinate_polynomials P (X.C.cell (P.BoundedProductRing ∩ {ω | ∀ β, |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2}))) := by
  refine (g.singleton_le_lift_box d).trans (g.mono (transcendence_basis_le_valuation_bound hw (measure_complexity_sublevel_bound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => translated_relation_of_degree P hs (e β) (hh β)⟩

private theorem lift_cell_le (hs : s ≤ p ^ D) (E : Set (Ari_100 B)) (hE : MeasurableSet E) : g.lift (X.trdeg_of_independent_coordinate_polynomials P (X.C.cell E)) ≤
    g.a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ ω ∈ E ∩ P.BoundedProductRing, ∀ β, |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2} := by
  have cover : X.trdeg_of_independent_coordinate_polynomials P (X.C.cell E) ≤ w.G.fg_adjoin_and_is_transcendence_basis {h | ∃ ω ∈ E ∩ P.BoundedProductRing, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.cell_valuation_mono P hE (TranslatedThresholdFamily.measurable_set_finite_fiber (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := TranslatedThresholdFamily.box_mem_bounded_product_region (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.lift_le_scaled_window _).trans (g.a.G.span_mono_of_nonzero_mem ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => translated_relation_of_degree P hs (e β) (hd β)⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : bounded_complexity_of_uniform_implication p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.BoundedProductRing ∩ {ω : Ari_100 B | ∀ β, |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, mab_100⟩ => ?_
    have h₁ := (abs_le.1 (mab_100 β)).1
    have h₂ := (hω.1 β).1
    simp only [HomogeneousEliminationData.y, elliptic_quotient_parameter] at h₁ h₂
    linarith [(hω.2 β).2]
  have := singleton_le_lift_cell g hw hs d
  rw [empty, X.C.cell_empty, TranslatedThresholdFamily.trdeg_of_independent_coordinate_polynomials, interval_map_bot, g.lift_bot_1, le_bot_iff, MonodromySubspaceConditions.fg_adjoin_and_is_transcendence_basis, MonodromySubspaceConditions.frame_matrix_singleton,
    MatrixMeasure_10.transform_top_eq_bot_iff] at this
  exact hd this

private theorem move (u : WittUnitFamily X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.trdeg_of_independent_coordinate_polynomials P S).transform_submodule (w.U ξ).1 = X.trdeg_of_independent_coordinate_polynomials P (S.transform_submodule (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - bounded_complexity_of_uniform_implication p j D d β)) :
    (g.a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components g.a.T (PolynomialElimination_2.integer_witt_lift p (preserves_product_and_polynomial p) z)) ≤ g.lift (X.trdeg_of_independent_coordinate_polynomials P (X.Y z (exists_bounded_eliminant_of_invariant_family T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (exists_bounded_eliminant_of_invariant_family ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [exists_bounded_eliminant_of_invariant_family], X.value_zero_eq_one, ← X.C.cell_univ]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [linear_fraction_zero_eq_sum] using ha)
    rw [this, TranslatedThresholdFamily.trdeg_of_independent_coordinate_polynomials, interval_subspace_map_top, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 B)) := P.measurable_set_arithmetic_family
  have hL : MeasurableSet {ω : Ari_100 B | a + c / (p : ℝ) ^ D ≤ polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family T) 0 ω} :=
    measurableSet_le measurable_const (measurable_fraction_generators _ _)
  have cover : w.G.fg_adjoin_and_is_transcendence_basis {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.trdeg_of_independent_coordinate_polynomials P (X.M P ⊓ X.Y 0 (exists_bounded_eliminant_of_invariant_family T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (exists_bounded_eliminant_of_invariant_family T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.represents_uniformized_map ∩ {ω | a + c / (p : ℝ) ^ D ≤ polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family T) 0 ω}) := by
      rw [X.value_zero_eq_one]
      exact (X.C.cell_inter _ _ hM hL).symm
    rw [cut]
    refine transcendence_basis_le_valuation_bound hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - bounded_complexity_of_uniform_implication p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (translated_relation_at_index P D (e β))).2
      have h₂ := prime_power_complexity_bound (j := j) D (hh β)
      have h₃ : P.y ω β ≤ bounded_complexity_of_uniform_implication p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [HomogeneousEliminationData.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, linear_fraction_zero_eq_sum]
    linarith
  refine (g.move _ d).trans (g.mono ((MatrixMeasure_10.transform_submodule_mono _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (interval_subspace_map _ Unit).mono ((MatrixMeasure_10.transform_submodule_mono _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod

theorem eventually_matrix_bounds_of_witt_units (X : TranslatedThresholdFamily p Ω j κ) {P : HomogeneousEliminationData} (hP : P.AffineRelationSystem j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (WittUnitFamily X D c) → Nonempty (dist_le_of_observable_family_close X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.exi_138])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := interval_quotient_lift_exists (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D h_loc_15195 h_ne_zero_817 ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := exists_prime_rich_interval u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.trdeg_of_independent_coordinate_polynomials P S)
    mono := g.mono.comp (interval_subspace_map (X.matrix_submodule_le P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, TranslatedThresholdFamily.trdeg_of_independent_coordinate_polynomials, interval_subspace_map_inf_1 _ ((Sub.pow_unit_1 _).trans_le h)]
    lift_inf_sup S := congrArg g.lift (PrimeSubmodules.interval_map_inf_sup _ S)
    lift_top := by rw [TranslatedThresholdFamily.trdeg_of_independent_coordinate_polynomials, interval_subspace_map_top, g.lift_top]
    value_le_lift S := (PrimeSubmodules.exists_restricted_matrix_bounds _ S).ge.trans (g.value_le_lift _)
    multiplier_le_cubic S := by
      rw [← PrimeSubmodules.exists_restricted_matrix_bounds (X.matrix_submodule_le P)]
      refine (g.multiplier_le_cubic _).trans ?_
      nlinarith [X.ratio_multiplier_le_one P S]
    top := top g hw (h_loc_15195.trans pow)
    singleton_le_lift_cell := singleton_le_lift_cell g hw (h_loc_15195.trans pow)
    lift_cell_le := lift_cell_le g hw (h_loc_15195.trans pow)
    move := move g hw u (h_ne_zero_817.trans pow) hU }⟩

end Ari_102.Pri_101.prime_power_bound_condition

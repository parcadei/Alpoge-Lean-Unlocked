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

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ}

namespace TranslatedThresholdFamily
omit [DecidableEq B] in
private theorem measurable_set_elimination_family (P : HomogeneousEliminationData) : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 B)) := by
  unfold HomogeneousEliminationData.represents_uniformized_map elliptic_quotient_parameter; measurability

omit [DecidableEq B] in
private theorem measurable_set_bounded_product (P : HomogeneousEliminationData) : MeasurableSet (P.BoundedProductRing : Set (Ari_100 B)) := by
  unfold HomogeneousEliminationData.BoundedProductRing HomogeneousEliminationData.prime_arithmetic_families elliptic_quotient_parameter; measurability

variable (X : TranslatedThresholdFamily p Ω j κ)
theorem event_measure_properties : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.transform_submodule (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.filtration_pair_compatible_1 S ↔ ∀ E, MeasurableSet E → Sub.transform_submodule (X.e E) S ≤ S :=
  (exists_multiplicative_probability X.C).choose_spec
theorem matrix_submodule_le (P : HomogeneousEliminationData) : X.matrix_submodule P ≤ X.M P :=
  X.C.cell_mono_of_ae_le ((measurable_set_elimination_family P).diff (measurable_set_bounded_product P)) (measurable_set_elimination_family P) Set.diff_subset.eventuallyLE
abbrev transform_compatible (P : HomogeneousEliminationData) : Fin_101.{0} (preserves_product_and_polynomial p) := Ω.interval_rank_measure (X.matrix_submodule P) (X.M P) (X.matrix_submodule_le P)
abbrev trdeg_of_independent_coordinate_polynomials (P : HomogeneousEliminationData) (S : Ω.Sub Unit) : (X.transform_compatible P).Sub Unit := interval_subspace_map (X.matrix_submodule_le P) Unit S
def exists_polynomial_relation_of_finrank_lt (P : HomogeneousEliminationData) (D : ℕ) (ω : Ari_100 B) (β : B) : ℤ :=
  ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem weighted_integral_bound {E F : Set (Ari_100 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.cell_mono_of_ae_le hE hF h.eventuallyLE

private theorem cell_transform_eq_inter {E F : Set (Ari_100 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).transform_submodule (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.event_measure_properties.2.2.2.1 F hF, ← Sub.transform_submodule_mul, ← X.event_measure_properties.2.1 E F hE hF,
    X.event_measure_properties.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toint_102.admissible_endomorphisms) (E : Set (Ari_100 B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).transform_submodule f ≤ X.C.cell E

variable {X} in
private theorem Stab.intertwining_of_right_inverse {f : Ω.toint_102.admissible_endomorphisms} {E F : Set (Ari_100 B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∩ F) :=
  ⟨hE.1.inter hF.1, by
    rw [X.C.cell_inter _ _ hE.1 hF.1]
    exact le_inf (((Sub.transform_submodule_galois_connection f).monotone_l inf_le_left).trans hE.2)
      (((Sub.transform_submodule_galois_connection f).monotone_l inf_le_right).trans hF.2)⟩

variable {X} in
private theorem Stab.homogeneous_ideal_linear_specialization {f : Ω.toint_102.admissible_endomorphisms} {E F : Set (Ari_100 B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∪ F) :=
  ⟨hE.1.union hF.1, by
    rw [X.C.cell_union _ _ hE.1 hF.1, (Sub.transform_submodule_galois_connection f).l_sup]; exact sup_le_sup hE.2 hF.2⟩

private theorem stab_finset_inter {f : Ω.toint_102.admissible_endomorphisms} {E : B → Set (Ari_100 B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.cell_univ]⟩
  | insert b s _ ih => rw [Finset.set_biInter_insert]; exact (hE b).intertwining_of_right_inverse ih

private theorem stab_finset_union {f : Ω.toint_102.admissible_endomorphisms} {E : B → Set (Ari_100 B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.cell_empty, (Sub.transform_submodule_galois_connection f).l_bot]⟩
  | insert b s _ ih => rw [Finset.set_biUnion_insert]; exact (hE b).homogeneous_ideal_linear_specialization ih

private theorem stab_of_commute_projection {f : Ω.toint_102.admissible_endomorphisms} {E : Set (Ari_100 B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E :=
  ⟨hE, by
    rw [← X.event_measure_properties.2.2.2.1 E hE, ← Sub.transform_submodule_mul, h.eq]; exact MatrixMeasure_10.transform_mul_le_transform _ _⟩

private theorem mem_of_preserves_threshold_cells (P : HomogeneousEliminationData) {f : Ω.toint_102.admissible_endomorphisms}
    (wed_100 : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (elliptic_quotient_parameter ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).transform_submodule f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) := by
  have v : ∀ β (a : ℝ), X.Stab f {ω | a ≤ elliptic_quotient_parameter ω β} := fun β a =>
    X.stab_of_commute_projection (by unfold elliptic_quotient_parameter; measurability)
      (wed_100 {x | a ≤ x β} (measurableSet_le measurable_const (measurable_pi_apply β)))
  have x : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (by fun_prop), hx β a⟩
  have hM : X.Stab f P.represents_uniformized_map := by
    convert X.stab_finset_inter (fun β => (v β P.A).intertwining_of_right_inverse (x β 0)) Finset.univ using 1
    ext; simp [HomogeneousEliminationData.represents_uniformized_map]
  have hK : X.Stab f (P.represents_uniformized_map \ P.BoundedProductRing) := by
    convert hM.intertwining_of_right_inverse (X.stab_finset_union (fun β => (v β (P.A + P.Δ)).homogeneous_ideal_linear_specialization (x β P.R)) Finset.univ)
      using 1
    ext ω; simp only [HomogeneousEliminationData.represents_uniformized_map, HomogeneousEliminationData.BoundedProductRing, HomogeneousEliminationData.prime_arithmetic_families, Set.mem_diff, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_setOf_eq, Set.mem_union, Finset.mem_univ, exists_const]; grind
  exact show _ ∧ _ from ⟨hM.2, hK.2⟩

private theorem measurable_event_mem_matrix_space (P : HomogeneousEliminationData) {E : Set (Ari_100 B)} (hE : MeasurableSet E) :
    X.e E ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) :=
  show _ ∧ _ from ⟨(X.event_measure_properties.2.2.2.2 _).1 (X.C.cell_compatible_of_measurable (measurable_set_elimination_family P)) E hE,
    (X.event_measure_properties.2.2.2.2 _).1 (X.C.cell_compatible_of_measurable ((measurable_set_elimination_family P).diff (measurable_set_bounded_product P))) E hE⟩

private theorem cell_valuation_mono (P : HomogeneousEliminationData) {E F : Set (Ari_100 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.BoundedProductRing ⊆ F) : X.trdeg_of_independent_coordinate_polynomials P (X.C.cell E) ≤ X.trdeg_of_independent_coordinate_polynomials P (X.C.cell F) := by
  refine (PrimeSubmodules.quotient_le_iff_le_sup _).2 ?_
  rw [TranslatedThresholdFamily.M, TranslatedThresholdFamily.matrix_submodule, ← X.C.cell_inter _ _ hE (measurable_set_elimination_family P), ← X.C.cell_inter _ _ hF (measurable_set_elimination_family P),
    ← X.C.cell_union _ _ (hF.inter (measurable_set_elimination_family P)) ((measurable_set_elimination_family P).diff (measurable_set_bounded_product P))]
  refine X.weighted_integral_bound (hE.inter (measurable_set_elimination_family P)) ((hF.inter (measurable_set_elimination_family P)).union ((measurable_set_elimination_family P).diff (measurable_set_bounded_product P)))
    fun ω ⟨e, m⟩ => ?_
  by_cases g : ω ∈ P.BoundedProductRing
  exacts [.inl ⟨h ⟨e, g⟩, m⟩, .inr ⟨m, g⟩]

private def exists_unique_adic_variable_lift (P : HomogeneousEliminationData) (E : Set (Ari_100 B)) : (X.transform_compatible P).toint_102.admissible_endomorphisms :=
  PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P) (X.e E)

private theorem lift_top_eq_cell (P : HomogeneousEliminationData) {E : Set (Ari_100 B)} (hE : MeasurableSet E) :
    Sub.transform_submodule (X.exists_unique_adic_variable_lift P E) ⊤ = X.trdeg_of_independent_coordinate_polynomials P (X.C.cell E) := by
  rw [exists_unique_adic_variable_lift, ← PrimeSubmodules.residue_specialization_top (X.matrix_submodule_le P), PrimeSubmodules.transform_submodule_arithmetic_action (X.measurable_event_mem_matrix_space P hE) le_rfl,
    show (X.M P).transform_submodule (X.e E) = _ from X.cell_transform_eq_inter hE (measurable_set_elimination_family P)]
  exact le_antisymm (X.cell_valuation_mono P (hE.inter (measurable_set_elimination_family P)) hE fun _ h => h.1.1)
    (X.cell_valuation_mono P hE (hE.inter (measurable_set_elimination_family P)) fun _ h => ⟨h.1, fun β => ⟨(h.2.1 β).1, (h.2.2 β).1⟩⟩)

private theorem measure_zero_of_disjoint_bounded_ring (P : HomogeneousEliminationData) {E : Set (Ari_100 B)} (hE : MeasurableSet E)
    (h : E ∩ P.BoundedProductRing ⊆ ∅) : X.exists_unique_adic_variable_lift P E = 0 :=
  MatrixMeasure_10.transform_top_eq_bot_iff.1 <| by
    rw [X.lift_top_eq_cell P hE]
    exact le_bot_iff.1 ((X.cell_valuation_mono P hE .empty h).trans_eq
      (by rw [X.C.cell_empty]; exact interval_map_bot _ _))

private theorem lift_inter (P : HomogeneousEliminationData) {E F : Set (Ari_100 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) : X.exists_unique_adic_variable_lift P (E ∩ F) = X.exists_unique_adic_variable_lift P E * X.exists_unique_adic_variable_lift P F := by
  rw [exists_unique_adic_variable_lift, exists_unique_adic_variable_lift, exists_unique_adic_variable_lift, X.event_measure_properties.2.1 E F hE hF, PrimeSubmodules.matrix_mul_action_eq_comp_apply (X.measurable_event_mem_matrix_space P hE) (X.measurable_event_mem_matrix_space P hF)]

private theorem lift_disjoint_union (P : HomogeneousEliminationData) {E F : Set (Ari_100 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : Disjoint E F) : X.exists_unique_adic_variable_lift P (E ∪ F) = X.exists_unique_adic_variable_lift P E + X.exists_unique_adic_variable_lift P F := by
  rw [exists_unique_adic_variable_lift, exists_unique_adic_variable_lift, exists_unique_adic_variable_lift, X.event_measure_properties.2.2.1 E F hE hF h, PrimeSubmodules.witt_action_add (X.measurable_event_mem_matrix_space P hE) (X.measurable_event_mem_matrix_space P hF)]

private theorem lift_eq_of_set_eq (P : HomogeneousEliminationData) {E F : Set (Ari_100 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.BoundedProductRing = F ∩ P.BoundedProductRing) : X.exists_unique_adic_variable_lift P E = X.exists_unique_adic_variable_lift P F := by
  have k : ∀ G, MeasurableSet G → X.exists_unique_adic_variable_lift P G = X.exists_unique_adic_variable_lift P (G ∩ P.BoundedProductRing) := fun G hG => by
    rw [← add_zero (X.exists_unique_adic_variable_lift P (G ∩ P.BoundedProductRing)), ← X.measure_zero_of_disjoint_bounded_ring P (hG.diff (measurable_set_bounded_product P)) fun _ h => h.1.2 h.2,
      ← X.lift_disjoint_union P (hG.inter (measurable_set_bounded_product P)) (hG.diff (measurable_set_bounded_product P))
        (Set.disjoint_left.2 fun _ a b => b.2 a.2), Set.inter_union_diff]
  rw [k E hE, k F hF, h]

variable (p) in
private def exi_113 (P : HomogeneousEliminationData) (D : ℕ) (H : Set (B → ℕ)) : Set (Ari_100 B) :=
  {ω | ∃ h ∈ H, ∀ β, exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_floor_scaled (D : ℕ) : Measurable fun (ω : Ari_100 B) (β : B) => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
  measurable_pi_iff.2 fun _ => Measurable.floor (by fun_prop)

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_polynomial_criterion (D : ℕ) (k : B → ℤ) : MeasurableSet (field_tower_polynomial_criterion (p := p) D k) :=
  measurable_floor_scaled (p := p) D (MeasurableSet.of_discrete (s := {k' : B → ℤ | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_set_finite_fiber (P : HomogeneousEliminationData) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet (exi_113 p P D H) :=
  measurable_floor_scaled (p := p) D (MeasurableSet.of_discrete
    (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - k β = h β}))

variable (p) in
private def norm_kronecker_eq_mul (P : HomogeneousEliminationData) (D : ℕ) (h : B → ℕ) : B → ℤ :=
  fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem fiber_singleton_eq_cell (P : HomogeneousEliminationData) (D : ℕ) (h : B → ℕ) :
    exi_113 p P D {h} = field_tower_polynomial_criterion (p := p) D (norm_kronecker_eq_mul p P D h) := by
  ext; simp only [exi_113, field_tower_polynomial_criterion, norm_kronecker_eq_mul, exists_polynomial_relation_of_finrank_lt, Set.mem_singleton_iff, exists_eq_left, Set.mem_setOf_eq]
  exact forall_congr' fun _ => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem exceptional_fiber_comparison (P : HomogeneousEliminationData) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (exi_113 p P D H) (exi_113 p P D H') :=
  Set.disjoint_left.2 fun _ ⟨a, ha, complex_linear_part_basis⟩ ⟨b, hb, antilinear_part_eq⟩ => Set.disjoint_left.1 h ha
    ((funext fun β => Nat.cast_injective ((complex_linear_part_basis β).symm.trans (antilinear_part_eq β)) : a = b) ▸ hb)

variable (p B) in
private def box (P : HomogeneousEliminationData) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem box_mem_bounded_product_region (P : HomogeneousEliminationData) (D : ℕ) {ω : Ari_100 B} (hω : ω ∈ P.BoundedProductRing) :
    ω ∈ exi_113 p P D (box B p P D) := by
  have b : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have := hω.1 β; have := hω.2 β; unfold elliptic_quotient_parameter at *
    exact ⟨Int.floor_mono (by gcongr; linarith), Int.floor_mono (by gcongr; linarith)⟩
  refine ⟨fun β => (exists_polynomial_relation_of_finrank_lt (p := p) P D ω β).toNat,
    Fintype.mem_piFinset.2 fun β => Finset.mem_range.2 ?_, fun β => ?_⟩ <;>
    have := b β <;> (try dsimp only) <;> unfold exists_polynomial_relation_of_finrank_lt <;> omega

omit [Fact p.Prime] in
private theorem fiber_inter_bounded_ring (P : HomogeneousEliminationData) (D : ℕ) (H : Set (B → ℕ)) :
    exi_113 p P D (H ∩ box B p P D) ∩ P.BoundedProductRing = exi_113 p P D H ∩ P.BoundedProductRing := by
  ext ω
  refine ⟨fun ⟨⟨h, hh, e⟩, r⟩ => ⟨⟨h, hh.1, e⟩, r⟩, fun ⟨⟨h, hh, e⟩, r⟩ => ⟨?_, r⟩⟩
  obtain ⟨h', hb, e'⟩ := box_mem_bounded_product_region P D r
  exact ⟨h, ⟨hh, (funext fun β => Nat.cast_injective ((e β).symm.trans (e' β)) : h = h') ▸ hb⟩, e⟩

private theorem lift_fiber (P : HomogeneousEliminationData) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.exists_unique_adic_variable_lift P (exi_113 p P D {h}) = X.exists_unique_adic_variable_lift P (exi_113 p P D s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (X.measure_zero_of_disjoint_bounded_ring P (measurable_set_finite_fiber P D _) fun _ ⟨⟨_, h, _⟩, _⟩ => by simp at h).symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← X.lift_disjoint_union P (measurable_set_finite_fiber P D _)
      (measurable_set_finite_fiber P D _) (exceptional_fiber_comparison P D (Set.disjoint_singleton_left.2 ha))]
    congr 1; ext; simp [exi_113, or_and_right, exists_or]

private theorem mem_box_of_lift_ne_zero (P : HomogeneousEliminationData) (D : ℕ) (h : B → ℕ) (ne : X.exists_unique_adic_variable_lift P (exi_113 p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hb
  refine ne (X.measure_zero_of_disjoint_bounded_ring P (measurable_set_finite_fiber P D _) ?_)
  rw [← fiber_inter_bounded_ring, Set.singleton_inter_eq_empty.2 hb]
  exact fun _ ⟨⟨_, h, _⟩, _⟩ => h

private def compact_product_measure_estimate (P : HomogeneousEliminationData) (D : ℕ) : (B → ℕ) →₀ (X.transform_compatible P).toint_102.admissible_endomorphisms :=
  Finsupp.onFinset (box B p P D) (fun h => X.exists_unique_adic_variable_lift P (exi_113 p P D {h})) (X.mem_box_of_lift_ne_zero P D)

private theorem sum_product_components_eq_one (P : HomogeneousEliminationData) (D : ℕ) : (X.compact_product_measure_estimate P D).sum (fun _ f => f) = 1 := by
  rw [compact_product_measure_estimate, Finsupp.onFinset_sum _ fun _ => rfl, X.lift_fiber,
    X.lift_eq_of_set_eq P (measurable_set_finite_fiber P D _) .univ (by
      ext ω; exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨box_mem_bounded_product_region P D h.2, h.2⟩⟩),
    exists_unique_adic_variable_lift, X.event_measure_properties.1, PrimeSubmodules.one_matrix_action]

private def parabolic_conjugation_integrality (P : HomogeneousEliminationData) (D : ℕ) : MonodromySubspaceConditions (X.transform_compatible P) (B → ℕ) where
  π := X.compact_product_measure_estimate P D
  idem h := (X.lift_inter P (measurable_set_finite_fiber P D _) (measurable_set_finite_fiber P D _)).symm.trans
    (by rw [Set.inter_self]; rfl)
  ske_100 h h' ne := (X.lift_inter P (measurable_set_finite_fiber P D _) (measurable_set_finite_fiber P D _)).symm.trans (by
    rw [(exceptional_fiber_comparison P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.measure_zero_of_disjoint_bounded_ring P .empty Set.inter_subset_left)
  total := X.sum_product_components_eq_one P D

private theorem arithmetic_action_on_coordinates (P : HomogeneousEliminationData) (D : ℕ) (h : B → ℕ) :
    (X.parabolic_conjugation_integrality P D).π h = PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P) (X.e (field_tower_polynomial_criterion (p := p) D (norm_kronecker_eq_mul p P D h))) :=
  congrArg (PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P) ∘ X.e) (fiber_singleton_eq_cell P D h)

private theorem fiber_cell_height_bound (P : HomogeneousEliminationData) (D : ℕ) (H : Set (B → ℕ)) :
    (X.parabolic_conjugation_integrality P D).fg_adjoin_and_is_transcendence_basis H = X.trdeg_of_independent_coordinate_polynomials P (X.C.cell (exi_113 p P D H)) := by
  classical
  have e : (X.parabolic_conjugation_integrality P D).thi_100 H = ∑ h ∈ box B p P D, if h ∈ H then X.exists_unique_adic_variable_lift P (exi_113 p P D {h}) else 0 :=
    Finsupp.onFinset_sum (X.mem_box_of_lift_ne_zero P D) fun _ => ite_self _
  rw [MonodromySubspaceConditions.fg_adjoin_and_is_transcendence_basis, e, ← Finset.sum_filter, X.lift_fiber,
    X.lift_eq_of_set_eq P (measurable_set_finite_fiber P D _) (measurable_set_finite_fiber P D H) (by
      rw [← fiber_inter_bounded_ring P D H]; congr 2; ext; simp [and_comm]),
    X.lift_top_eq_cell P (measurable_set_finite_fiber P D H)]

private theorem exists_bounded_automorphy_factor (P : HomogeneousEliminationData) {D : ℕ} {F : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p) → Ω.toint_102.admissible_endomorphisms}
    (hF : X.endomorphism_degree_condition D F) (keep : ∀ ξ, F ξ ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P)) :
    ∃ co : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ (X.transform_compatible P).toint_102.admissible_endomorphisms,
      (∀ ξ, PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P) (F ξ) = complex_coordinate_components co ξ) ∧
      ∀ I h h', (X.parabolic_conjugation_integrality P D).π h' * co I * (X.parabolic_conjugation_integrality P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β := by
  refine PrimeSubmodules.polynomial_relation_of_independent_subfamily (X.parabolic_conjugation_integrality P D) _ _ fun h h' => ?_
  obtain ⟨co, hw, wed_100⟩ := hF (norm_kronecker_eq_mul p P D h) (norm_kronecker_eq_mul p P D h')
  have scaled_det_eq_of_mem_span := fun k => X.measurable_event_mem_matrix_space P (measurable_polynomial_criterion (p := p) D k)
  have m : ∀ I, co I ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) := PrimeSubmodules.etale_eval_mem_minimal_prime co
    (relative_endomorphism_algebra _ _).toSubmodule fun ξ => by
      rw [← wed_100, Subalgebra.mem_toSubmodule]; exact mul_mem (mul_mem (scaled_det_eq_of_mem_span _) (keep ξ)) (scaled_det_eq_of_mem_span _)
  refine ⟨co.mapRange (PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P)) PrimeSubmodules.zero_matrix_action,
    fun I hI β => ?_, fun ξ => ?_⟩
  · have := hw I (Finsupp.support_mapRange hI) β; simp only [norm_kronecker_eq_mul] at this
    zify; linear_combination (-1 : ℤ) * this
  · rw [X.arithmetic_action_on_coordinates, X.arithmetic_action_on_coordinates, ← PrimeSubmodules.matrix_mul_action_eq_comp_apply (scaled_det_eq_of_mem_span _) (keep ξ),
      ← PrimeSubmodules.matrix_mul_action_eq_comp_apply (mul_mem (scaled_det_eq_of_mem_span _) (keep ξ)) (scaled_det_eq_of_mem_span _), wed_100, PrimeSubmodules.components_map_range _ _ m]

private theorem projection_eq_zero_of_gap {D c : ℕ} {f : Ω.toint_102.admissible_endomorphisms} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).transform_submodule f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) :
    X.e (field_tower_polynomial_criterion (p := p) D k') * f * X.e (field_tower_polynomial_criterion (p := p) D k) = 0 := by
  have prime_ideal_matrix_lift : ∀ a : ℝ, MeasurableSet {ω : Ari_100 B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (by fun_prop)
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  refine MatrixMeasure_10.transform_top_eq_bot_iff.1 (le_bot_iff.1 ?_)
  rw [Sub.transform_submodule_mul, Sub.transform_submodule_mul, X.event_measure_properties.2.2.2.1 _ (measurable_polynomial_criterion D k)]
  refine ((Sub.transform_submodule_galois_connection _).monotone_l (((Sub.transform_submodule_galois_connection f).monotone_l
    (X.weighted_integral_bound (measurable_polynomial_criterion D k) (prime_ideal_matrix_lift (k β / (p : ℝ) ^ D)) fun ω hω => ?_)).trans
      (hf _))).trans ?_
  · rw [Set.mem_setOf_eq, div_le_iff₀ q, ← hω β]; exact Int.floor_le _
  rw [X.cell_transform_eq_inter (measurable_polynomial_criterion D k') (prime_ideal_matrix_lift _), ← X.C.cell_empty]
  refine X.weighted_integral_bound ((measurable_polynomial_criterion D k').inter (prime_ideal_matrix_lift _)) .empty fun ω ⟨e, l⟩ => ?_
  rw [Set.mem_setOf_eq, ← sub_div, div_le_iff₀ q] at l
  have := Int.le_floor.2 (show ((k β - c : ℤ) : ℝ) ≤ (ω β).1 * (p : ℝ) ^ D by push_cast; exact l)
  rw [e β] at this; omega
end TranslatedThresholdFamily

namespace WittUnitFamily
variable {X : TranslatedThresholdFamily p Ω j κ} {D c : ℕ} (u : WittUnitFamily X D c) (P : HomogeneousEliminationData)
private theorem first_component_mem_matrix_space (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) :
    (u.U ξ).1 ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) :=
  X.mem_of_preserves_threshold_cells P (u.measurable_family_eq ξ) fun β a => (u.residue_bound_eq ξ β a).le

private theorem inv_mem_of_residue_ne_zero (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) :
    (u.U ξ)⁻¹.1 ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) :=
  X.mem_of_preserves_threshold_cells P (fun F hF => (u.measurable_family_eq ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.residue_bound_eq ξ β a]
    rw [← Sub.transform_submodule_mul, Units.inv_mul, Sub.transform_submodule_one]

private def transform_unit (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) : (X.transform_compatible P).toint_102.admissible_endomorphismsˣ :=
  PrimeSubmodules.interval_unit (u.U ξ) (u.first_component_mem_matrix_space P ξ) (u.inv_mem_of_residue_ne_zero P ξ)

private theorem parabolic_projection_mul_eq_zero (ξ ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (h h' : B → ℕ) (β : B)
    (hh : h β + (c + 1) < h' β) :
    (X.parabolic_conjugation_integrality P D).π h' * ((u.transform_unit P ε)⁻¹ * (u.transform_unit P ξ)⁻¹ * u.transform_unit P (ξ + ε)).1 * (X.parabolic_conjugation_integrality P D).π h = 0 := by
  have w : ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 ∈ relative_endomorphism_algebra (X.matrix_submodule P) (X.M P) := by
    simpa only [Units.val_mul] using mul_mem (mul_mem (u.inv_mem_of_residue_ne_zero P ε) (u.inv_mem_of_residue_ne_zero P ξ)) (u.first_component_mem_matrix_space P _)
  have : ((u.transform_unit P ε)⁻¹ * (u.transform_unit P ξ)⁻¹ * u.transform_unit P (ξ + ε)).1 =
      PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P) ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 := by
    simp only [Units.val_mul]
    rw [PrimeSubmodules.matrix_mul_action_eq_comp_apply (mul_mem (u.inv_mem_of_residue_ne_zero P ε) (u.inv_mem_of_residue_ne_zero P ξ)) (u.first_component_mem_matrix_space P _),
      PrimeSubmodules.matrix_mul_action_eq_comp_apply (u.inv_mem_of_residue_ne_zero P ε) (u.inv_mem_of_residue_ne_zero P ξ)]; rfl
  rw [X.arithmetic_action_on_coordinates, X.arithmetic_action_on_coordinates, this, ← PrimeSubmodules.matrix_mul_action_eq_comp_apply (X.measurable_event_mem_matrix_space P (TranslatedThresholdFamily.measurable_polynomial_criterion D _)) w,
    ← PrimeSubmodules.matrix_mul_action_eq_comp_apply (mul_mem (X.measurable_event_mem_matrix_space P (TranslatedThresholdFamily.measurable_polynomial_criterion D _)) w)
      (X.measurable_event_mem_matrix_space P (TranslatedThresholdFamily.measurable_polynomial_criterion D _)),
    X.projection_eq_zero_of_gap (u.automorphy_factor_action ξ ε β) (by simp only [TranslatedThresholdFamily.norm_kronecker_eq_mul]; omega), PrimeSubmodules.zero_matrix_action]
end WittUnitFamily

theorem exists_prime_rich_interval {X : TranslatedThresholdFamily p Ω j κ} {D c : ℕ} (u : WittUnitFamily X D c) (P : HomogeneousEliminationData) :
    ∃ w : SubobjectIntervalQuotient (X.transform_compatible P) j (c + 1),
      (∀ H : Set (B → ℕ),
        w.G.fg_adjoin_and_is_transcendence_basis H = X.trdeg_of_independent_coordinate_polynomials P (X.C.cell {ω | ∃ h ∈ H, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.trdeg_of_independent_coordinate_polynomials P S).transform_submodule (w.U ξ).1 = X.trdeg_of_independent_coordinate_polynomials P (S.transform_submodule (u.U ξ).1) := by
  obtain ⟨co, co_mul_vec_eq_map_of_real_mul_vec, hh⟩ := X.exists_bounded_automorphy_factor P u.poly (u.first_component_mem_matrix_space P)
  obtain ⟨homogeneous_coeff_of_weighted_homogeneous, h_le_7921, hh'⟩ := X.exists_bounded_automorphy_factor P u.uniform_fiber_lower_bound (u.inv_mem_of_residue_ne_zero P)
  exact ⟨⟨X.parabolic_conjugation_integrality P D, u.transform_unit P, Units.ext ((congrArg (fun v : Ω.toint_102.admissible_endomorphismsˣ =>
      PrimeSubmodules.arithmeticAction_1 (X.matrix_submodule_le P) v.1) u.zero).trans PrimeSubmodules.one_matrix_action), co, homogeneous_coeff_of_weighted_homogeneous, co_mul_vec_eq_map_of_real_mul_vec, h_le_7921,
    fun I h h' ne => ne.elim (hh I h h') (hh' I h h'), u.parabolic_projection_mul_eq_zero P⟩,
    X.fiber_cell_height_bound P D, fun ξ S hS => PrimeSubmodules.transform_submodule_arithmetic_action (u.first_component_mem_matrix_space P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem translated_relation_at_index (P : HomogeneousEliminationData) (D : ℕ) {ω : Ari_100 B} {β : B} {h : ℕ}
    (e : TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have := congrArg (Int.cast : ℤ → ℝ) e; push_cast [TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt] at this
  have := Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.floor_le ((ω β).1 * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)
  rw [abs_lt, HomogeneousEliminationData.y, sub_mul]; constructor <;> linarith

omit [Fintype B] [DecidableEq B] in
private theorem scaled_complexity_mul_powers (D : ℕ) (d : B → ℕ) (β : B) :
    bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  unfold bounded_complexity_of_uniform_implication; rw [pow_add]; field_simp

omit [Fintype B] [DecidableEq B] in
private theorem prime_power_complexity_bound (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) : (h : ℝ) ≤ bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D + c :=
  le_of_mul_le_mul_right (by rw [add_mul, scaled_complexity_mul_powers]; exact_mod_cast l)
    (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)

omit [Fintype B] [DecidableEq B] in
private theorem translated_relation_of_degree (P : HomogeneousEliminationData) {D s : ℕ} (hs : s ≤ p ^ D) {ω : Ari_100 B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2 := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  have bracket_quadratic_form_le : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ p1
  have derivation_coordinate_eq_sum : (1 : ℝ) ≤ (p : ℝ) ^ j β := one_le_pow₀ p1
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have exists_square_decomposition_of_quartic : (d β : ℝ) ≤ h * (p : ℝ) ^ j β + s := by exact_mod_cast l.2
  have a := abs_lt.1 (translated_relation_at_index P D e)
  have evr_100 : (h : ℝ) ≤ bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D := by
    simpa using prime_power_complexity_bound (c := 0) D (by simpa using l.1)
  have blm_100 : bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := le_of_mul_le_mul_right
    (by rw [scaled_complexity_mul_powers, add_mul]; nlinarith) (by linarith)
  rw [abs_le]; constructor <;> nlinarith

namespace IntervalQuotientLift
variable {M : Fin_101.{0} (preserves_product_and_polynomial p)} {c s : ℕ} {w : SubobjectIntervalQuotient M j c} {η : ℝ} (g : IntervalQuotientLift w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S T h => by
  rw [← inf_eq_left.2 h, g.lift_inf]; exact inf_le_right

omit [Fintype B] in
private theorem lift_bot_1 : g.lift ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos_1 ((g.multiplier_le_cubic ⊥).trans (by rw [bottom_weight_eq_zero, mul_zero]))
end IntervalQuotientLift

private theorem TranslatedThresholdFamily.valuation_bound_top (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) : X.trdeg_of_independent_coordinate_polynomials P ⊤ = ⊤ :=
  top_unique ((PrimeSubmodules.residue_specialization_top _).symm.trans_le ((interval_subspace_map _ Unit).mono le_top))

private theorem TranslatedThresholdFamily.ratio_multiplier_le_one (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (S : Ω.Sub Unit) : eta_100 (X.trdeg_of_independent_coordinate_polynomials P S) ≤ 1 := by
  have t : eta_100 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cell_univ, ← val_eq_ratio_multiplier, X.C.val_cell _ .univ, X.law, admissible_polynomial_family_estimate]; simp
  refine (PrimeSubmodules.exists_restricted_matrix_bounds _ S).trans_le ?_
  linarith [subspace_measure_strict_mono.monotone (le_top : S ⊓ X.M P ≤ ⊤),
    subspace_measure_strict_mono.monotone (bot_le : ⊥ ≤ S ⊓ X.matrix_submodule P), bottom_weight_eq_zero (M := Ω) (ι := Unit)]

private theorem linear_fraction_zero_eq_sum (T : Finset B) (ω : Ari_100 B) : polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [polynomial_expression_bound_map_of_monomials, exists_bounded_eliminant_of_invariant_family, apply_ite, ite_mul, Finset.sum_ite_mem]

section Mod
variable {X : TranslatedThresholdFamily p Ω j κ} {P : HomogeneousEliminationData} {D c s : ℕ} {η : ℝ} {w : SubobjectIntervalQuotient (X.transform_compatible P) j (c + 1)}
  (g : IntervalQuotientLift w s η) (hw : ∀ H : Set (B → ℕ),
    w.G.fg_adjoin_and_is_transcendence_basis H = X.trdeg_of_independent_coordinate_polynomials P (X.C.cell {ω | ∃ h ∈ H, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measure_complexity_sublevel_bound (d : B → ℕ) :
    MeasurableSet (P.BoundedProductRing ∩ {ω : Ari_100 B | ∀ β, |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2}) :=
  (TranslatedThresholdFamily.measurable_set_bounded_product P).inter (by unfold HomogeneousEliminationData.y; measurability)

include hw
private theorem transcendence_basis_le_valuation_bound {H : Set (B → ℕ)} {F : Set (Ari_100 B)} (hF : MeasurableSet F)
    (h : TranslatedThresholdFamily.exi_113 p P D H ∩ P.BoundedProductRing ⊆ F) : w.G.fg_adjoin_and_is_transcendence_basis H ≤ X.trdeg_of_independent_coordinate_polynomials P (X.C.cell F) :=
  (hw H).trans_le (X.cell_valuation_mono P (TranslatedThresholdFamily.measurable_set_finite_fiber P D H) hF h)

private theorem singleton_le_lift_cell (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.fg_adjoin_and_is_transcendence_basis {d} ≤
      g.lift (X.trdeg_of_independent_coordinate_polynomials P (X.C.cell (P.BoundedProductRing ∩ {ω | ∀ β, |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2}))) :=
  (g.singleton_le_lift_box d).trans (g.mono (transcendence_basis_le_valuation_bound hw (measure_complexity_sublevel_bound d)
    fun _ ⟨⟨_, l, e⟩, r⟩ => ⟨r, fun β => translated_relation_of_degree P hs (e β) (l β)⟩))

private theorem lift_cell_le (hs : s ≤ p ^ D) (E : Set (Ari_100 B)) (hE : MeasurableSet E) :
    g.lift (X.trdeg_of_independent_coordinate_polynomials P (X.C.cell E)) ≤
      g.a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ ω ∈ E ∩ P.BoundedProductRing, ∀ β, |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2} := by
  refine (g.mono ?_).trans
    ((g.lift_le_scaled_window {h | ∃ ω ∈ E ∩ P.BoundedProductRing, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β}).trans
      (g.a.G.span_mono_of_nonzero_mem fun d ⟨h, ⟨ω, m, e⟩, l⟩ _ =>
        ⟨ω, m, fun β => translated_relation_of_degree P hs (e β) (l β)⟩))
  rw [hw]
  refine X.cell_valuation_mono P hE (TranslatedThresholdFamily.measurable_set_finite_fiber P D _) fun ω m => ?_
  obtain ⟨h, -, e⟩ := TranslatedThresholdFamily.box_mem_bounded_product_region P D m.2
  exact ⟨h, ⟨ω, m, e⟩, e⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    bounded_complexity_of_uniform_implication p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra hlt
  have : P.BoundedProductRing ∩ {ω : Ari_100 B | ∀ β, |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2} = ∅ :=
    Set.subset_empty_iff.1 fun ω ⟨r, n⟩ => hlt <| by
      obtain ⟨⟨a1, a2⟩, evr_100, blm_100⟩ := And.intro (r.1 β) (r.2 β)
      obtain ⟨c1, c2⟩ := abs_le.1 (n β)
      unfold HomogeneousEliminationData.y elliptic_quotient_parameter at *; linarith
  refine hd (MatrixMeasure_10.transform_top_eq_bot_iff.1 (le_bot_iff.1 ?_))
  rw [← g.a.G.frame_matrix_singleton, ← MonodromySubspaceConditions.fg_adjoin_and_is_transcendence_basis]
  refine (singleton_le_lift_cell g hw hs d).trans_eq ?_
  rw [this, X.C.cell_empty, show X.trdeg_of_independent_coordinate_polynomials P ⊥ = ⊥ from interval_map_bot _ _, g.lift_bot_1]

private theorem move (u : WittUnitFamily X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.trdeg_of_independent_coordinate_polynomials P S).transform_submodule (w.U ξ).1 = X.trdeg_of_independent_coordinate_polynomials P (S.transform_submodule (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - bounded_complexity_of_uniform_implication p j D d β)) :
    (g.a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components g.a.T (PolynomialElimination_2.integer_witt_lift p (preserves_product_and_polynomial p) z)) ≤
      g.lift (X.trdeg_of_independent_coordinate_polynomials P (X.Y z (exists_bounded_eliminant_of_invariant_family T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [X.fix _ _ _ _ fun β => by simp [exists_bounded_eliminant_of_invariant_family], X.value_zero_eq_one,
      Set.eq_univ_of_forall (s := {ω : Ari_100 B | a ≤ polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family ∅) 0 ω}) fun ω => by
        simpa [polynomial_expression_bound_map_of_monomials, exists_bounded_eliminant_of_invariant_family] using ha, X.C.cell_univ, X.valuation_bound_top,
      g.lift_top]
    exact le_top
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have left_mul_linear_map : MeasurableSet {ω : Ari_100 B | a + c / (p : ℝ) ^ D ≤ polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family T) 0 ω} :=
    measurableSet_le measurable_const (by unfold polynomial_expression_bound_map_of_monomials; fun_prop)
  have incl : TranslatedThresholdFamily.exi_113 p P D {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ∩ P.BoundedProductRing ⊆
      P.represents_uniformized_map ∩ {ω | a + c / (p : ℝ) ^ D ≤ polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family T) 0 ω} := fun ω ⟨⟨h, l, e⟩, r⟩ => by
    refine ⟨fun β => ⟨(r.1 β).1, (r.2 β).1⟩, ?_⟩
    have hb : ∀ β, P.A + P.Δ - 3 - bounded_complexity_of_uniform_implication p j D d β + 2 ≤ (ω β).1 := fun β => by
      have h1 := (abs_lt.1 (translated_relation_at_index P D (e β))).2
      have h2 := prime_power_complexity_bound D (l β)
      unfold HomogeneousEliminationData.y at h1; push_cast at h2; nlinarith
    have s := Finset.sum_le_sum fun β (_ : β ∈ T) => hb β
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at s
    have : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
    have : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one q).2 (by linarith)
    rw [Set.mem_setOf_eq, linear_fraction_zero_eq_sum]; linarith
  refine (g.move _ d).trans (g.mono (((Sub.transform_submodule_galois_connection _).monotone_l
    (transcendence_basis_le_valuation_bound hw ((TranslatedThresholdFamily.measurable_set_elimination_family P).inter left_mul_linear_map) incl)).trans ?_))
  rw [hU _ _ (X.weighted_integral_bound ((TranslatedThresholdFamily.measurable_set_elimination_family P).inter left_mul_linear_map) (TranslatedThresholdFamily.measurable_set_elimination_family P) Set.inter_subset_left)]
  refine (interval_subspace_map _ Unit).mono (((Sub.transform_submodule_galois_connection _).monotone_l ?_).trans
    ((u.pt z T _).trans_eq (by rw [add_sub_cancel_right])))
  rw [X.value_zero_eq_one]; exact X.weighted_integral_bound ((TranslatedThresholdFamily.measurable_set_elimination_family P).inter left_mul_linear_map) left_mul_linear_map Set.inter_subset_right
end Mod

theorem eventually_matrix_bounds_of_witt_units (X : TranslatedThresholdFamily p Ω j κ) {P : HomogeneousEliminationData} (hP : P.AffineRelationSystem j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (WittUnitFamily X D c) → Nonempty (dist_le_of_observable_family_close X P D) := by
  have h_ne_zero_33 : 0 < P.Δ := pos_of_mul_pos_right (by linarith [hP.exi_138]) hP.ε_pos.le
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) :=
    mul_pos (pow_pos hP.ε_pos 2) (mul_pos hP.r_pos (pow_pos h_ne_zero_33 _))
  obtain ⟨s, hs⟩ := interval_quotient_lift_exists (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop (max s (c + 2))] with D hD ⟨u⟩
  have hq : D < p ^ D := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hs' : s ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := exists_prime_rich_interval u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift := fun S => g.lift (X.trdeg_of_independent_coordinate_polynomials P S)
    mono := g.mono.comp (interval_subspace_map _ Unit).mono
    lift_inf := fun S S' h => by
      rw [show X.trdeg_of_independent_coordinate_polynomials P (S ⊓ S') = X.trdeg_of_independent_coordinate_polynomials P S ⊓ X.trdeg_of_independent_coordinate_polynomials P S' from
        interval_subspace_map_inf_1 (X.matrix_submodule_le P) (by rw [Sub.pow_unit_1]; exact h), g.lift_inf]
    lift_inf_sup := fun S => congrArg g.lift (PrimeSubmodules.interval_map_inf_sup _ S)
    lift_top := by simp only [X.valuation_bound_top, g.lift_top]
    value_le_lift := fun S => (PrimeSubmodules.exists_restricted_matrix_bounds _ S).symm.trans_le (g.value_le_lift _)
    multiplier_le_cubic := fun S => (g.multiplier_le_cubic _).trans (by
      rw [← PrimeSubmodules.exists_restricted_matrix_bounds (X.matrix_submodule_le P) S]; nlinarith [X.ratio_multiplier_le_one P S])
    top := top g hw hs'
    singleton_le_lift_cell := singleton_le_lift_cell g hw hs'
    lift_cell_le := lift_cell_le g hw hs'
    move := move g hw u (by omega) hU }⟩

end Ari_102.Pri_101.prime_power_bound_condition

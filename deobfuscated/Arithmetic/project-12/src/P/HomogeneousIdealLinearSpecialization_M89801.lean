module

public import P.OneLeRelationPrimePow_M92652

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_5
open Fin_101 int_102

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] {C : Fin_102 Ω L} {g : L ≃o L}
variable (C g) in
def preserves_edge_data (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem preserves_edge_data.intertwining_of_right_inverse {E F : Set Ω} (hE : preserves_edge_data C g E) (hF : preserves_edge_data C g F) : preserves_edge_data C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.cell_inter E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem preserves_edge_data.homogeneous_ideal_linear_specialization {E F : Set Ω} (hE : preserves_edge_data C g E) (hF : preserves_edge_data C g F) : preserves_edge_data C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.cell_union E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem preserves_edge_data.nonempty_closed_convex_intersection {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, preserves_edge_data C g (E β)) : preserves_edge_data C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.cell_univ, g.map_top]⟩ (fun _ a _ b => a.intertwining_of_right_inverse b)
    fun β _ => h β
theorem preserves_edge_data.auxiliary_bounds_of_cover {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, preserves_edge_data C g (E β)) : preserves_edge_data C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.cell_empty, g.map_bot]⟩ (fun _ a _ b => a.homogeneous_ideal_linear_specialization b)
    fun β _ => h β
end Fixed

section h_arg_1154
variable {B : Type} [Fintype B] [DecidableEq B]
theorem linear_form_diagonal_single (β : B) (ω : Ari_100 B) : polynomial_expression_bound_map_of_monomials (Pi.single β 1) (Pi.single β 1) ω = elliptic_quotient_parameter ω β := by
  rw [polynomial_expression_bound_map_of_monomials, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [elliptic_quotient_parameter]
theorem linear_form_right_single (β : B) (ω : Ari_100 B) : polynomial_expression_bound_map_of_monomials 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [polynomial_expression_bound_map_of_monomials, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
theorem linear_generators_zero (t : B → ℝ≥0) (ω : Ari_100 B) : polynomial_expression_bound_map_of_monomials 0 t ω = ∑ β, t β * (ω β).2 := by simp [polynomial_expression_bound_map_of_monomials]
omit [DecidableEq B] in
theorem linear_form_right_zero (s : B → ℝ≥0) (ω : Ari_100 B) : polynomial_expression_bound_map_of_monomials s 0 ω = ∑ β, s β * (ω β).1 := by simp [polynomial_expression_bound_map_of_monomials]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ} (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData)

theorem extend_algebraically_independent_coordinates (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, eta_100 (g S) = eta_100 S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.Pol_101 P) = X.Pol_101 P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → preserves_edge_data X.C g {ω | c ≤ polynomial_expression_bound_map_of_monomials s t ω} := fun s t c h =>
    ⟨measurable_set_level_ge s t c, by rw [← X.value_zero_eq_one, hg, X.fix z s t c h]⟩
  have v : ∀ β c, preserves_edge_data X.C g {ω | c ≤ elliptic_quotient_parameter ω β} := fun β c => by
    simpa only [linear_form_diagonal_single] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, preserves_edge_data X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [linear_form_right_single] using level 0 (Pi.single β 1) 0 zero_le
  have sum : preserves_edge_data X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [linear_generators_zero] using level 0 1 P.N zero_le
  have M : preserves_edge_data X.C g P.represents_uniformized_map := by
    rw [HomogeneousEliminationData.represents_uniformized_map, Set.ofPred_forall]
    exact .nonempty_closed_convex_intersection fun β => (v β P.A).intertwining_of_right_inverse (x β)
  have out : preserves_edge_data X.C g {ω | ∃ β, P.A + P.Δ ≤ elliptic_quotient_parameter ω β} := by
    rw [Set.ofPred_exists]
    exact .auxiliary_bounds_of_cover fun β => v β _
  exact ⟨g, len, hg, M.2, (M.intertwining_of_right_inverse (out.homogeneous_ideal_linear_specialization sum)).2⟩

theorem cell_bound_eq_measure_real {E : Set (Ari_100 B)} (hE : MeasurableSet E) : eta_100 (X.C.cell E) = (admissible_polynomial_family_estimate j κ).real E := by
  rw [← X.law]
  exact X.C.val_cell E hE

theorem uniformization_set_inclusion (s t : B → ℝ≥0) (c : ℝ) :
    eta_100 (X.M P ⊓ X.Y 0 s t c ⊔ X.Pol_101 P) = (admissible_polynomial_family_estimate j κ).real (P.represents_uniformized_map ∩ {ω | c ≤ polynomial_expression_bound_map_of_monomials s t ω} ∪ P.prime_function_set) := by
  have inter := P.measurable_set_arithmetic_family.inter (measurable_set_level_ge s t c)
  rw [← cell_bound_eq_measure_real X (inter.union P.measurable_set_prime_functions), X.C.cell_union _ _ inter P.measurable_set_prime_functions,
    X.C.cell_inter _ _ P.measurable_set_arithmetic_family (measurable_set_level_ge s t c), X.value_zero_eq_one]
  rfl

theorem intersection_join_estimate (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    eta_100 (X.M P ⊓ X.Y z s t c ⊔ X.Pol_101 P) = (admissible_polynomial_family_estimate j κ).real (P.represents_uniformized_map ∩ {ω | c ≤ polynomial_expression_bound_map_of_monomials s t ω} ∪ P.prime_function_set) := by
  obtain ⟨g, len, hg, hM, hO⟩ := extend_algebraically_independent_coordinates X P z
  rw [← uniformization_set_inclusion X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.Pol_101 P), g.map_sup, g.map_inf, hg, hM, hO]

omit [DecidableEq B] in
theorem prime_family_bounds_of_not_mem {ω : Ari_100 B} (h : ω ∈ P.represents_uniformized_map) (h' : ω ∉ P.prime_function_set) :
    ω ∈ P.prime_arithmetic_families ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩

theorem equivariant_family_estimate (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    eta_100 (X.M P ⊓ X.Y z (exists_bounded_eliminant_of_invariant_family T) 0 (T.card * P.A - θ) ⊔ X.Pol_101 P) - eta_100 (X.Pol_101 P) ≤
      (admissible_polynomial_family_estimate j κ).real (P.arithmetic_families_of_functions (EquivariantDomainMap (fun β => exists_bounded_eliminant_of_invariant_family T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [intersection_join_estimate, TranslatedThresholdFamily.Pol_101, cell_bound_eq_measure_real X P.measurable_set_prime_functions, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.prime_function_set
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := prime_family_bounds_of_not_mem P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, linear_form_right_zero, sum_indicator_mul_eq_sum] at hω
  have theta_addition_condition_of_plane_curve := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [elliptic_quotient_parameter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at theta_addition_condition_of_plane_curve
  rw [sum_indicator_mul_eq_sum]
  linarith

theorem intersection_measure_difference_bound (t : B → ℝ≥0) (γ : ℝ) : eta_100 (X.M P ⊓ X.Y 0 0 t γ ⊔ X.Pol_101 P) - eta_100 (X.Pol_101 P) ≤
    X.analytic_at_of_local_condition P - (admissible_polynomial_family_estimate j κ).real (P.arithmetic_families_of_functions (EquivariantDomainMap (fun β => t β) (γ - 1) P.N)) := by
  have le : X.Pol_101 P ≤ X.M P :=
    X.C.cell_mono_of_ae_le P.measurable_set_prime_functions P.measurable_set_arithmetic_family Set.inter_subset_left.eventuallyLE
  have disjoint_span_image_1 : Disjoint (P.represents_uniformized_map ∩ {ω | γ ≤ polynomial_expression_bound_map_of_monomials 0 t ω} ∪ P.prime_function_set) (P.arithmetic_families_of_functions (EquivariantDomainMap (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, linear_generators_zero] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.represents_uniformized_map ∩ {ω | γ ≤ polynomial_expression_bound_map_of_monomials 0 t ω} ∪ P.prime_function_set ∪ P.arithmetic_families_of_functions (EquivariantDomainMap (fun β => t β) (γ - 1) P.N) ⊆ P.represents_uniformized_map :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := admissible_polynomial_family_estimate j κ) sub
  rw [measureReal_union disjoint_span_image_1 (P.measurable_set_arithmetic_family_1 (measurable_set_equivariant_domain _ _ _))] at add
  rw [intersection_join_estimate, TranslatedThresholdFamily.analytic_at_of_local_condition, Con_101.rel, inf_eq_right.2 le, val_eq_ratio_multiplier, val_eq_ratio_multiplier, TranslatedThresholdFamily.M, cell_bound_eq_measure_real X P.measurable_set_arithmetic_family]
  linarith
end h_arg_1154

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_5

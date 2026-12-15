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
theorem preserves_edge_data.intertwining_of_right_inverse {E F : Set Ω} (hE : preserves_edge_data C g E) (hF : preserves_edge_data C g F) :
    preserves_edge_data C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.cell_inter _ _ hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem preserves_edge_data.homogeneous_ideal_linear_specialization {E F : Set Ω} (hE : preserves_edge_data C g E) (hF : preserves_edge_data C g F) :
    preserves_edge_data C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.cell_union _ _ hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem preserves_edge_data.nonempty_closed_convex_intersection {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, preserves_edge_data C g (E β)) :
    preserves_edge_data C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by simp [C.cell_univ]⟩ (fun _ ha _ hb => ha.intertwining_of_right_inverse hb)
    fun β _ => h β
theorem preserves_edge_data.auxiliary_bounds_of_cover {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, preserves_edge_data C g (E β)) :
    preserves_edge_data C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by simp [C.cell_empty]⟩ (fun _ ha _ hb => ha.homogeneous_ideal_linear_specialization hb)
    fun β _ => h β
end Fixed

section h_arg_1154
variable {B : Type} [Fintype B] [DecidableEq B]
theorem linear_form_diagonal_single (β : B) (ω : Ari_100 B) :
    polynomial_expression_bound_map_of_monomials (Pi.single β 1) (Pi.single β 1) ω = elliptic_quotient_parameter ω β := by
  rw [polynomial_expression_bound_map_of_monomials, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [elliptic_quotient_parameter]
theorem linear_form_right_single (β : B) (ω : Ari_100 B) : polynomial_expression_bound_map_of_monomials 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [polynomial_expression_bound_map_of_monomials, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
omit [DecidableEq B] in
theorem linear_generators_zero (t : B → ℝ≥0) (ω : Ari_100 B) : polynomial_expression_bound_map_of_monomials 0 t ω = ∑ β, t β * (ω β).2 := by
  simp [polynomial_expression_bound_map_of_monomials]
omit [DecidableEq B] in
theorem linear_form_right_zero (s : B → ℝ≥0) (ω : Ari_100 B) : polynomial_expression_bound_map_of_monomials s 0 ω = ∑ β, s β * (ω β).1 := by
  simp [polynomial_expression_bound_map_of_monomials]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ} (X : TranslatedThresholdFamily p Ω j κ)
  (P : HomogeneousEliminationData)

theorem extend_algebraically_independent_coordinates (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, eta_100 (g S) = eta_100 S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.Pol_101 P) = X.Pol_101 P := by
  obtain ⟨g, hlg, hY⟩ := X.move z
  have hfix : ∀ s t c, s ≤ t → preserves_edge_data X.C g {ω | c ≤ polynomial_expression_bound_map_of_monomials s t ω} := fun s t c hst =>
    ⟨measurable_set_level_ge s t c, by rw [← X.value_zero_eq_one, hY, X.fix z s t c hst]⟩
  have wed_100 : ∀ c β, preserves_edge_data X.C g {ω | c ≤ elliptic_quotient_parameter ω β} := fun c β => by
    simpa only [linear_form_diagonal_single] using hfix (Pi.single β 1) (Pi.single β 1) c le_rfl
  have hx : ∀ β, preserves_edge_data X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [linear_form_right_single] using hfix 0 (Pi.single β 1) 0 zero_le
  have hn : preserves_edge_data X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [linear_generators_zero] using hfix 0 1 P.N zero_le
  have h_loc_6413 : preserves_edge_data X.C g P.represents_uniformized_map := by
    convert preserves_edge_data.nonempty_closed_convex_intersection fun β => (wed_100 P.A β).intertwining_of_right_inverse (hx β) using 1
    ext ω
    simp [HomogeneousEliminationData.represents_uniformized_map]
  have h_loc_7541 : preserves_edge_data X.C g P.prime_function_set := by
    convert h_loc_6413.intertwining_of_right_inverse ((preserves_edge_data.auxiliary_bounds_of_cover fun β => wed_100 (P.A + P.Δ) β).homogeneous_ideal_linear_specialization hn) using 1
    ext ω
    simp [HomogeneousEliminationData.prime_function_set]
  exact ⟨g, hlg, hY, h_loc_6413.2, h_loc_7541.2⟩

theorem cell_bound_eq_measure_real {E : Set (Ari_100 B)} (hE : MeasurableSet E) : eta_100 (X.C.cell E) = (admissible_polynomial_family_estimate j κ).real E := by
  rw [← val_eq_ratio_multiplier, X.C.val_cell E hE, X.law]

theorem intersection_join_estimate (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    eta_100 (X.M P ⊓ X.Y z s t c ⊔ X.Pol_101 P) =
      (admissible_polynomial_family_estimate j κ).real (P.represents_uniformized_map ∩ {ω | c ≤ polynomial_expression_bound_map_of_monomials s t ω} ∪ P.prime_function_set) := by
  obtain ⟨g, hlg, hY, hM, hO⟩ := extend_algebraically_independent_coordinates X P z
  have h_loc_6413 := P.measurable_set_arithmetic_family (B := B)
  have hL := measurable_set_level_ge s t c
  rw [← hY, ← hM, ← hO, ← g.map_inf, ← g.map_sup, hlg, X.value_zero_eq_one, TranslatedThresholdFamily.M, TranslatedThresholdFamily.Pol_101,
    ← X.C.cell_inter _ _ h_loc_6413 hL,
    ← X.C.cell_union _ _ (h_loc_6413.inter hL) P.measurable_set_prime_functions,
    cell_bound_eq_measure_real X ((h_loc_6413.inter hL).union P.measurable_set_prime_functions)]

omit [DecidableEq B] in
theorem prime_family_bounds_of_not_mem {ω : Ari_100 B} (h : ω ∈ P.represents_uniformized_map) (h' : ω ∉ P.prime_function_set) :
    ω ∈ P.prime_arithmetic_families ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  simp only [HomogeneousEliminationData.prime_function_set, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, not_and, not_or,
    not_exists, not_le] at h'
  obtain ⟨h1, h2⟩ := h' h
  exact ⟨fun β => ⟨(h β).1, h1 β⟩, fun β => (h β).2, h2⟩

theorem equivariant_family_estimate (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    eta_100 (X.M P ⊓ X.Y z (exists_bounded_eliminant_of_invariant_family T) 0 (T.card * P.A - θ) ⊔ X.Pol_101 P) - eta_100 (X.Pol_101 P) ≤
      (admissible_polynomial_family_estimate j κ).real (P.arithmetic_families_of_functions (EquivariantDomainMap (fun β => exists_bounded_eliminant_of_invariant_family T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [intersection_join_estimate, TranslatedThresholdFamily.Pol_101, cell_bound_eq_measure_real X P.measurable_set_prime_functions, sub_le_iff_le_add]
  refine (measureReal_mono fun ω hω => or_iff_not_imp_right.2 fun hO => ?_).trans
    (measureReal_union_le _ _)
  obtain ⟨hM, hc⟩ := hω.resolve_right hO
  obtain ⟨height_bound_scaled_monomial, hx, hN⟩ := prime_family_bounds_of_not_mem P hM hO
  refine ⟨height_bound_scaled_monomial, hx, hN, ?_⟩
  have hz := linear_form_right_zero (exists_bounded_eliminant_of_invariant_family T) ω
  show ∑ β, (exists_bounded_eliminant_of_invariant_family T β : ℝ) * (ω β).2 ≤ _
  rw [sum_indicator_mul_eq_sum] at hz ⊢
  have hs := T.sum_le_card_nsmul (fun β => (ω β).1 + (ω β).2) _
    fun β _ => (height_bound_scaled_monomial β).2.le
  rw [Finset.sum_add_distrib, nsmul_eq_mul, mul_add] at hs
  have hT : (T.card : ℝ) ≤ Fintype.card B := by exact_mod_cast T.card_le_univ
  linarith [mul_le_mul_of_nonneg_right hT hΔ, hc.out]

theorem intersection_measure_difference_bound (t : B → ℝ≥0) (γ : ℝ) :
    eta_100 (X.M P ⊓ X.Y 0 0 t γ ⊔ X.Pol_101 P) - eta_100 (X.Pol_101 P) ≤
      X.analytic_at_of_local_condition P - (admissible_polynomial_family_estimate j κ).real (P.arithmetic_families_of_functions (EquivariantDomainMap (fun β => t β) (γ - 1) P.N)) := by
  have h_loc_6413 := P.measurable_set_arithmetic_family (B := B)
  have h_loc_7541 := P.measurable_set_prime_functions (B := B)
  rw [intersection_join_estimate, TranslatedThresholdFamily.analytic_at_of_local_condition, Con_101.rel, TranslatedThresholdFamily.M, TranslatedThresholdFamily.Pol_101, ← X.C.cell_inter _ _ h_loc_6413 h_loc_7541,
    Set.inter_eq_right.2 (fun _ h => h.1 : P.prime_function_set ⊆ _), val_eq_ratio_multiplier, val_eq_ratio_multiplier, cell_bound_eq_measure_real X h_loc_7541,
    cell_bound_eq_measure_real X h_loc_6413]
  set R := P.represents_uniformized_map ∩ {ω | γ ≤ polynomial_expression_bound_map_of_monomials 0 t ω} ∪ P.prime_function_set
  set K := P.arithmetic_families_of_functions (EquivariantDomainMap (fun β => t β) (γ - 1) P.N)
  have hdisj : Disjoint R K := Set.disjoint_left.2 fun ω h1 h2 => by
    obtain ⟨height_bound_scaled_monomial, -, hN, hs⟩ := h2
    rcases h1 with ⟨-, hγ⟩ | ⟨-, ⟨β, hβ⟩ | hβ⟩
    · linarith [linear_generators_zero t ω, hγ.out]
    · linarith [(height_bound_scaled_monomial β).2, hβ]
    · linarith [hβ.out]
  have hsub : R ∪ K ⊆ P.represents_uniformized_map := Set.union_subset
    (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    fun ω h β => ⟨(h.1 β).1, h.2.1 β⟩
  have hK := P.measurable_set_arithmetic_family_1 (measurable_set_equivariant_domain (fun β => (t β : ℝ)) (γ - 1) P.N)
  have h1 := measureReal_union (μ := admissible_polynomial_family_estimate j κ) hdisj hK
  have h2 := measureReal_mono (μ := admissible_polynomial_family_estimate j κ) hsub
  linarith
end h_arg_1154

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_5

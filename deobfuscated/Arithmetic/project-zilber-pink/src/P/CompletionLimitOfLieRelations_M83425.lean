module

public import P.ArithmeticFunctionFamilyOfIntertwining_M16955
public import P.NormKroneckerEqMul_M17319
public import P.LieWeightRatioFormula_M64368
import P.MonomialSmulMemGeneratedDegree_M13836
import P.ProjectionFixedOnRange_M50209

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem eliminant_insert {β : σ} {T : Finset σ} (h : β ∉ T) :
    exists_bounded_eliminant_of_invariant_family (insert β T) = Pi.single β 1 + exists_bounded_eliminant_of_invariant_family T := by
  funext x
  by_cases e : x = β <;> simp [exists_bounded_eliminant_of_invariant_family, e, h]
namespace ModularDivisibilityData
variable (d : ModularDivisibilityData ζ κ j E)

private theorem analytic_relation_fraction_step (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    analytic_relation_fraction ζ j E z (exists_bounded_eliminant_of_invariant_family (insert β T)) 0 = (d.ranked_value_space_of_polynomial_relations β (z β)).up ⊞₂ analytic_relation_fraction ζ j E z (exists_bounded_eliminant_of_invariant_family T) 0 := by
  rw [eliminant_insert h, ← d.fraction_single_eval z β, ← d.analytic_relation_fraction_add, add_zero]
include d in
private theorem relation_fraction_congr {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    analytic_relation_fraction ζ j E z (exists_bounded_eliminant_of_invariant_family T) 0 = analytic_relation_fraction ζ j E z' (exists_bounded_eliminant_of_invariant_family T) 0 := by
  induction T using Finset.induction_on with
  | empty =>
    rw [d.exists_base_coordinates_of_galois_stable_line z, d.exists_base_coordinates_of_galois_stable_line z'] <;> intro <;> simp [exists_bounded_eliminant_of_invariant_family]
  | @insert β T hβ ih =>
    rw [d.analytic_relation_fraction_step z hβ, d.analytic_relation_fraction_step z' hβ, h β (Finset.mem_insert_self β T),
      ih fun γ hγ => h γ (Finset.mem_insert_of_mem hγ)]
private theorem completion_limit_of_lie_relations (β β' : σ) (h : β ≠ β') (w w') :
    (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.ranked_value_space_of_polynomial_relations β' w').up ∧ (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.ranked_value_space_of_polynomial_relations β' w').exi_145 :=
  d.ranked_value_spaces_compatible h w w'
variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, WittUnitExpansion (d.ranked_value_space_of_polynomial_relations β) D c)

private def witt_lift_unit (ξ : Pri_101.PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) : (Moc_101 W.M)ˣ :=
  unit_over_family d.completion_limit_of_lie_relations (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem witt_lift_unit_val (ξ : Pri_101.PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) :
    (witt_lift_unit u ξ).1 = ordered_product fun β => ((u β).U (ξ β)).1 := rfl
private theorem witt_lift_unit_inv_val (ξ : Pri_101.PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) :
    (witt_lift_unit u ξ)⁻¹.1 = ordered_product fun β => ((u β).U (ξ β))⁻¹.1 := rfl
private theorem witt_lift_zero_eq_one : witt_lift_unit u 0 = 1 :=
  Units.ext (by simp [witt_lift_unit_val, WittUnitExpansion.U_zero, ordered_product_one])
private theorem prime_subset_of_ranked_relations {f : σ → WittVector p (preserves_product_and_polynomial p) → Moc_101 W.M}
    {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → Moc_101 W.M}
    (hf : ∀ β ξ, Over (d.ranked_value_space_of_polynomial_relations β) (f β ξ)) (transfer_invariant_valuation_predicate : ∀ β, GradedWittAction (d.ranked_value_space_of_polynomial_relations β 0) D (f β) (co β)) :
    d.exists_iterate_stable_prime_subset.endomorphism_degree_condition D fun ξ => ordered_product fun β => f β (ξ β) := by
  intro k k'
  obtain ⟨co, hw, hF⟩ := generated_degree_bound_list_prod
    (fun β => (transfer_invariant_valuation_predicate β).frame_conjugation_bound (k' β) (k β)) Finset.univ.toList
  refine ⟨co, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [hw I hI β, Finset.sum_map_toList]
    simp [Finset.univ_sum_single]
  have exists_invariant_of_bounded_degree : ∀ β (i : ℤ), Over (d.ranked_value_space_of_polynomial_relations β) ((d.ranked_value_space_of_polynomial_relations β 0).thi_100 p D i) := fun _ _ => Over.fif_100 0 _
  have el := d.exists_iterate_stable_prime_subset.level_set_projection_formula d.cone_condition.tail_cell_eq_step d.cone_condition.cell_neg_ge_eq_step D
  rw [el, el,
    ordered_product_mul d.completion_limit_of_lie_relations (fun β => exists_invariant_of_bounded_degree β (k' β)) (fun β => hf β (ξ β)),
    ordered_product_mul d.completion_limit_of_lie_relations (fun β => (exists_invariant_of_bounded_degree β (k' β)).mul (hf β (ξ β))) (fun β => exists_invariant_of_bounded_degree β (k β))]
  exact hF ξ
private theorem witt_lift_stabilizes {S : W.M.Sub Unit} (h : ∀ β w, (d.ranked_value_space_of_polynomial_relations β w).filtration_pair_compatible_1 S)
    (ξ : Pri_101.PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) : Stab (witt_lift_unit u ξ).1 S :=
  stabilizes_list_prod (fun β => (u β).stabilizer_of_filtration_compatible (ξ β) (h β)) _
private theorem witt_lift_commutes_with_projection (ξ : Pri_101.PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) {F : Set (σ → ℝ)}
    (hF : MeasurableSet F) : Commute (witt_lift_unit u ξ).1 (d.exists_iterate_stable_prime_subset.e (elliptic_quotient_parameter ⁻¹' F)) :=
  d.exists_iterate_stable_prime_subset.commute_projection_of_stabilizes_compl (measurable_quotient_parameter hF) (witt_lift_stabilizes u (fun β w => d.filtration_compatible_cell β w hF) ξ)
    (witt_lift_stabilizes u (fun β w => d.filtration_compatible_cell β w hF.compl) ξ)
private theorem witt_lift_preserves_threshold_cell (ξ : Pri_101.PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).transform_submodule (witt_lift_unit u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  have k : ∀ β' w, (d.ranked_value_space_of_polynomial_relations β' w).weighted_witt_matrix_condition (d.exists_conjugate_stabilizer β).up := fun β' w =>
    d.relation_fraction_single 0 β ▸ d.local_affine_relation β' w 0 (s := 0) rfl
  rw [d.cone_condition.cell_upper_tail_eq_step]
  exact congrArg (·.step a) (uni_112 (u := witt_lift_unit u ξ) (x := (d.exists_conjugate_stabilizer β).up) fun a' =>
    witt_lift_stabilizes u (fun β' w => k β' w a') ξ)
variable (hc : 0 ≤ c)
include hc

private theorem ranked_space_shift_bound (ξ ε : Pri_101.PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) (β : σ) :
    MatrixNormScaling ((witt_lift_unit u ε)⁻¹ * (witt_lift_unit u ξ)⁻¹ * witt_lift_unit u (ξ + ε)).1 (d.ranked_value_space_of_polynomial_relations β 0).up (d.ranked_value_space_of_polynomial_relations β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have exists_invariant_of_bounded_degree := fun β ξ => (u β).over ξ
  rw [Units.val_mul, Units.val_mul, witt_lift_unit_inv_val, witt_lift_unit_inv_val, witt_lift_unit_val,
    ordered_product_mul d.completion_limit_of_lie_relations (fun β => (exists_invariant_of_bounded_degree β _).exi_104) (fun β => (exists_invariant_of_bounded_degree β _).exi_104),
    ordered_product_mul d.completion_limit_of_lie_relations (fun β => ((exists_invariant_of_bounded_degree β _).exi_104).mul (exists_invariant_of_bounded_degree β _).exi_104) (fun β => exists_invariant_of_bounded_degree β _)]
  refine (matrix_norm_scaling_list_prod_1 (c := c / (p : ℝ) ^ D) (fun β' => ?_) Finset.univ.toList).mono (by simp)
  by_cases hb : β' = β
  · subst hb
    exact (square_bounds_iff_scaling.1 ((u β').automorphy_factor_action (ξ β') (ε β'))).1
  refine (MatrixNormScaling.matrix_norm_scaling_refl fun a => ?_).mono (div_nonneg hc (by positivity))
  have s := ((u β').trace_span_of_paired_scalars _ fun z => (d.completion_limit_of_lie_relations β' β hb z 0).1 a).1
  exact ((s _).2.mul (s _).2).mul (s _).1
private theorem analytic_relation_single_coordinate_bound {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0)
    (off : ∀ β', β' ≠ β → z' β' = z β') (T : Finset σ) :
    MatrixNormScaling ((u β).U (z' β)).1 (analytic_relation_fraction ζ j E z (exists_bounded_eliminant_of_invariant_family T) 0) (analytic_relation_fraction ζ j E z' (exists_bounded_eliminant_of_invariant_family T) 0)
      (c / (p : ℝ) ^ D) := by
  have fix := fun T (hT : β ∉ T) => MatrixNormScaling.matrix_norm_scaling_refl fun a =>
    (u β).stabilizer_of_filtration_compatible (z' β) fun w => d.local_affine_relation β w z (s := exists_bounded_eliminant_of_invariant_family T) (t := 0) (if_neg hT) a
  by_cases hT : β ∈ T
  · rw [← Finset.insert_erase hT, d.analytic_relation_fraction_step z (Finset.notMem_erase β T),
      d.analytic_relation_fraction_step z' (Finset.notMem_erase β T),
      relation_fraction_congr d (T := T.erase β) fun γ hγ => off γ (Finset.ne_of_mem_erase hγ), h₀, Int.cast_zero]
    exact ((square_bounds_iff_scaling.1 ((u β).pt (z' β))).1.box (fix _ (Finset.notMem_erase β T))).mono
      (add_zero _).le
  rw [← relation_fraction_congr d fun γ hγ => (off γ fun e => hT (e ▸ hγ)).symm]
  exact (fix T hT).mono (div_nonneg hc (by positivity))
private theorem matrix_norm_scaling_list_prod (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    MatrixNormScaling (l.map fun β => ((u β).U (z β)).1).prod (analytic_relation_fraction ζ j E 0 (exists_bounded_eliminant_of_invariant_family T) 0)
      (analytic_relation_fraction ζ j E (fun β => if β ∈ l then z β else 0) (exists_bounded_eliminant_of_invariant_family T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil =>
    rw [show (fun β : σ => if β ∈ ([] : List σ) then z β else 0) = 0 by funext; simp]
    simpa using MatrixNormScaling.matrix_norm_scaling_refl fun a => Stab.tendsto_of_flat_valuation_transfer ((analytic_relation_fraction ζ j E 0 (exists_bounded_eliminant_of_invariant_family T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have := (analytic_relation_single_coordinate_bound u hc (z := fun γ => if γ ∈ l then z γ else 0)
      (z' := fun γ => if γ ∈ β :: l then z γ else 0) (if_neg hβ)
      (fun γ hγ => by simp [hγ]) T).mul (ih hl)
    simpa [add_one_mul, add_comm] using this
private theorem analytic_fraction_shift_bound (z : σ → ℤ) (T : Finset σ) :
    MatrixNormScaling (witt_lift_unit u (Pri_101.PolynomialElimination_2.integer_witt_lift p (preserves_product_and_polynomial p) z)).1 (analytic_relation_fraction ζ j E 0 (exists_bounded_eliminant_of_invariant_family T) 0)
      (analytic_relation_fraction ζ j E z (exists_bounded_eliminant_of_invariant_family T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have := matrix_norm_scaling_list_prod u hc z T (Finset.nodup_toList Finset.univ)
  simp at this
  exact this
end ModularDivisibilityData

theorem ModularDivisibilityData.eventually_nonempty_witt_unit_family (d : ModularDivisibilityData ζ κ j E) (hp : p ≠ 2) :
    ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (WittUnitFamily d.exists_iterate_stable_prime_subset D c) := by
  choose c hc using fun β => eventually_exists_witt_expansion hp (d.b.X β) (d.b.eta_100 β)
  obtain ⟨C, hC⟩ := Finite.exists_le fun β => ⌈c β⌉₊
  refine ⟨Fintype.card σ * C, ?_⟩
  filter_upwards [Filter.eventually_all.2 hc] with D hD
  let u β : WittUnitExpansion (d.ranked_value_space_of_polynomial_relations β) D C := (hD β).some.mono ((Nat.le_ceil _).trans (Nat.cast_le.2 (hC β)))
  exact ⟨{
    U := ModularDivisibilityData.witt_lift_unit u
    zero := ModularDivisibilityData.witt_lift_zero_eq_one u
    poly := ModularDivisibilityData.prime_subset_of_ranked_relations (fun β => (u β).over)
      fun β => (u β).eventually_filtration_succ_eq
    uniform_fiber_lower_bound := ModularDivisibilityData.prime_subset_of_ranked_relations (fun β ξ => ((u β).over ξ).exi_104) fun β => (u β).inverse_witt_action
    measurable_family_eq := fun ξ _ hF => ModularDivisibilityData.witt_lift_commutes_with_projection u ξ hF
    residue_bound_eq := ModularDivisibilityData.witt_lift_preserves_threshold_cell u
    automorphy_factor_action := fun ξ ε β a => by
      rw [show d.exists_iterate_stable_prime_subset.C = d.C from rfl, d.cone_condition.tail_cell_eq_step, d.cone_condition.tail_cell_eq_step]
      exact (ModularDivisibilityData.ranked_space_shift_bound u C.cast_nonneg ξ ε β).mono (by rw [Nat.cast_mul, mul_div_assoc]) a
    pt := fun z T a => (ModularDivisibilityData.analytic_fraction_shift_bound u C.cast_nonneg z T).mono
      (by rw [Nat.cast_mul, mul_div_assoc]) a }⟩
end Ari_102.Pri_101.prime_power_bound_condition

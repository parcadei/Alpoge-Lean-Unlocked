module

public import P.NormalizedWeightCoordinates_M66759

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteIncidence
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J PrimeAdicLiftingHypotheses T T' : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype T] [Fintype T']
  {A : finite_window x w} (CompatibleTorsionAction : finite_index_family_3 J PrimeAdicLiftingHypotheses T x w) (exists_unique_adic_variable_lift : PrimeAdicLiftingHypotheses ↪ T) (em : CompatibleLevelCorrespondences x ↪ Fin w) (e : (Option (arithmetic_compatibility_of_three_comparisons x) ⊕ PrimitiveIdempotentData x) ⊕ T ↪ T')

def finite_family_condition_34 : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F), lifting_coefficient_condition (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, CompatibleTorsionAction κ (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def exists_uniform_etale_bound (m : J → CompatibleLevelCorrespondences x → F) (θ : J → arithmetic_compatibility_of_three_comparisons x × Fin w → F) (σ : J × HomogeneousMonomialCircuit x w → F) (f : Bool × BoundedLieFiltration J x → F) : uniform_lie_comparison J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def exists_uniform_exponent_for_scaled_adjoint (Y : PrimitiveIdempotentData x → weighted_index_family J T x w → F) (f : Bool × BoundedLieFiltration J x → F) : binary_lie_comparison_property J T x w → F := Sum.elim (fun q => Y q.1 q.2) f

lemma sum_reindex_differential_data (G : (uniform_lie_comparison J x w → F) → DifferentialHeightData) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (exists_uniform_etale_bound m θ σ f) := by
  rw [sum_fun_sum_type]
  refine (sum_curry_eq_sum fun v : J → period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F => ∑ f, G (Sum.elim (fun q => v q.1 q.2) f)).trans ?_
  rw [sum_fun_sum_equiv, sum_fun_sum_equiv]
  refine sum_congr rfl fun m _ => sum_comm.trans ?_
  exact (sum_curry_eq_sum fun σ : J → HomogeneousMonomialCircuit x w → F => ∑ θ, ∑ f, G (exists_uniform_etale_bound m θ (fun q => σ q.1 q.2) f)).symm
lemma sum_reindex_height_data (G : (binary_lie_comparison_property J T x w → F) → DifferentialHeightData) : ∑ a, G a = ∑ Y, ∑ f, G (exists_uniform_exponent_for_scaled_adjoint Y f) := by
  rw [sum_fun_sum_type]
  exact sum_curry_eq_sum fun Y : PrimitiveIdempotentData x → weighted_index_family J T x w → F => ∑ f, G (exists_uniform_exponent_for_scaled_adjoint Y f)

lemma coefficient_product_eq_indicator_mul (h1 : coefficient_order_condition A) (z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F) : galois_double_theta_translate A CompatibleTorsionAction z * IntegralFieldRealization (commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z) =
    algebraic_independent_of_adjoin_eq_top ((fun q => z (.inr (.inr q))) = exists_common_number_field_1 fun κ k => z (.inr (.inl (κ, k)))) *
    (differential_height_data_of_coordinates_1 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧ ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (bool_pair_map (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j, .inl k))))) *
      projective_residue_value A (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, trdeg_of_independent_coordinate_polynomials CompatibleTorsionAction (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        IntegralFieldRealization fun k => z (.inr (.inl (κ, k))))) := by
  rw [galois_double_theta_translate, integral_realization_of_orbit_coordinates, mul_assoc, mul_assoc, comap_height_product_bound CompatibleTorsionAction exists_unique_adic_variable_lift em h1]

structure IndexedFunctionCompatibility (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (m : J → CompatibleLevelCorrespondences x → F) (Y : PrimitiveIdempotentData x → weighted_index_family J T x w → F) (f₁ f₂ : Bool × BoundedLieFiltration J x → F) :
    Prop where
  exists_orbit_parameters : lifting_coefficient_condition c
  ok : ∀ j, level_correspondence_condition (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (bool_pair_map c j)
  one : f₁ = lie_filtration_coordinate c m
  two : f₂ = exists_common_number_field_1 Y
  tr : ∃ σ, ∀ κ, trdeg_of_independent_coordinate_polynomials CompatibleTorsionAction c m σ κ (Y κ) * IntegralFieldRealization (Y κ) ≠ 0

lemma torsion_action_on_blocks (h1 : coefficient_order_condition A) {z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F} (h : galois_double_theta_translate A CompatibleTorsionAction z * IntegralFieldRealization (commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z) ≠ 0) :
    IndexedFunctionCompatibility CompatibleTorsionAction (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q)))) fun q => z (.inr (.inr q)) := by
  simp only [coefficient_product_eq_indicator_mul CompatibleTorsionAction exists_unique_adic_variable_lift em e h1, mul_ne_zero_iff] at h
  obtain ⟨a, b, ⟨c, d⟩, f⟩ := h
  exact ⟨(of_indicator_ne_zero c).1, fun j => (support_constraints_of_nonzero_residue h1 d j).1, fun j => funext fun k => congrFun ((of_indicator_ne_zero c).2 j) (.inl k),
    of_indicator_ne_zero b, of_indicator_ne_zero a, _, fun κ => prod_ne_zero_iff.1 f κ (mem_univ _)⟩

lemma IndexedFunctionCompatibility.torsion_comap_height_product (h4 : finite_family_condition_34 CompatibleTorsionAction) {c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {m : J → CompatibleLevelCorrespondences x → F} {Y Y' : PrimitiveIdempotentData x → weighted_index_family J T x w → F}
    {f₁ f₂} (h : IndexedFunctionCompatibility CompatibleTorsionAction c m Y f₁ f₂) {σ} (h' : ∀ κ, FiniteIncidence.trdeg_of_independent_coordinate_polynomials CompatibleTorsionAction c m σ κ (Y' κ) * IntegralFieldRealization (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = exists_common_number_field_1 Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]
  ext ⟨b, j | ⟨κ, j, s⟩⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (matrix_base_change_criterion (L := Unit) (positive_trace_bool_pair c h.exists_orbit_parameters) h.ok h.eq κ).1
  exact congrArg₂ (· * ·) (a ..).symm ((hρ _ _ (h₀ κ) (j, s, b)).trans (hρ _ _ (h' κ) (j, s, b)).symm)

lemma sum_residual_independence (h1 : coefficient_order_condition A) (h4 : finite_family_condition_34 CompatibleTorsionAction) {z₀ : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F} (h : galois_double_theta_translate A CompatibleTorsionAction z₀ * IntegralFieldRealization (commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z₀) ≠ 0)
    (z : finite_pair_index J PrimeAdicLiftingHypotheses x w → F) :
    ∑ a₁, ∑ a₂, algebraic_independent_of_adjoin_eq_top ((fun q => Sum.elim (Sum.elim z a₁) a₂ (orbit_function_of_coordinates q)) = fun q => z₀ (orbit_function_of_coordinates q)) *
      (galois_double_theta_translate A CompatibleTorsionAction (Sum.elim (Sum.elim z a₁) a₂) * IntegralFieldRealization (commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e (Sum.elim (Sum.elim z a₁) a₂))) =
    algebraic_independent_of_adjoin_eq_top ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A CompatibleTorsionAction (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := torsion_action_on_blocks CompatibleTorsionAction exists_unique_adic_variable_lift em e h1 h
  have nm : ∀ m θ σ f₁ (Y : PrimitiveIdempotentData x → weighted_index_family J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (exists_uniform_etale_bound m θ σ f₁)) (exists_uniform_exponent_for_scaled_adjoint Y f₂) (orbit_function_of_coordinates q)) = fun q => z₀ (orbit_function_of_coordinates q)) ↔
      (f₂ = fun q => z₀ (.inr (.inr q))) ∧ (f₁ = fun q => z₀ (.inl (.inr (.inr q)))) ∧
      (m = fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true)))) := fun m θ σ f₁ Y f₂ => by
    simp only [funext_iff, Sum.forall (α := _ ⊕ J × CompatibleLevelCorrespondences x), Sum.forall (α := J × _), Sum.forall (α := PrimitiveIdempotentData x × _),
      Sum.forall (α := Bool × BoundedLieFiltration J x), Prod.forall (α := J), Prod.forall (α := PrimitiveIdempotentData x), orbit_function_of_coordinates, exists_uniform_etale_bound, exists_uniform_exponent_for_scaled_adjoint, Sum.elim_inl,
      Sum.elim_inr]
    tauto
  simp only [sum_reindex_differential_data, sum_reindex_height_data, nm]
  simp only [coefficient_product_eq_indicator_mul CompatibleTorsionAction exists_unique_adic_variable_lift em e h1, Sum.elim_inl, Sum.elim_inr, exists_uniform_etale_bound, exists_uniform_exponent_for_scaled_adjoint, differential_height_data_of_coordinates_1]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  swap
  · simp only [hc, false_and, and_false, false_indicator_eq_zero, zero_mul, sum_const_zero]
  simp only [hc, ← indicator_mul_indicator, mul_assoc, ← mul_sum, sum_indicator_eq_mul, indicator_true, one_mul, Core]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_pi_prod_eq_prod_sum, sum_mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
  have e1 : (∀ j, Sum.elim (m j) (θ j) = Sum.elim (m (bool_pair_map c j)) (θ (bool_pair_map c j))) ↔ ∀ j, θ j = θ (bool_pair_map c j) :=
    forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j))
  rw [prod_mul_distrib (f := fun _ => algebraic_independent_of_adjoin_eq_top _), prod_indicator_eq_indicator_forall, indicator_eq_one_of_true L.one, indicator_eq_one_of_true L.exists_orbit_parameters, indicator_congr e1]
  by_cases a : ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true))))
  swap
  · simp only [indicator_eq_zero_of_not a, zero_mul, mul_zero]
  by_cases n : ∏ κ, trdeg_of_independent_coordinate_polynomials CompatibleTorsionAction c m (fun j k => σ (j, k)) κ (Y κ) * IntegralFieldRealization (Y κ) = 0
  · simp only [n, mul_zero]
  rw [indicator_eq_one_of_true (L.torsion_comap_height_product CompatibleTorsionAction h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]
  ring

lemma branched_fiber_indicator_sum (h0 : relation_supported_on A) (h1 : coefficient_order_condition A) (h2 : cut_out_in_weight_sum_prod A) (h3 : branched_fiber_weight_cutout CompatibleTorsionAction γ) (h4 : finite_family_condition_34 CompatibleTorsionAction) (ν : NormalizedWeightCoordinates J PrimeAdicLiftingHypotheses x → F)
    (h : Bool) : CutOutInWeight_1 (Sum.elim (fun _ => false) fun q : Bool × J × BranchedFiberData x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, local_exponent_sum_sub_correction x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : finite_pair_index J PrimeAdicLiftingHypotheses x w → F => ∑ a₁, ∑ a₂, algebraic_independent_of_adjoin_eq_top ((fun q => Sum.elim (Sum.elim z a₁) a₂ (orbit_function_of_coordinates q)) = ν) *
        (galois_double_theta_translate A CompatibleTorsionAction (Sum.elim (Sum.elim z a₁) a₂) * IntegralFieldRealization (commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases n : ∃ z₀ : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F, (fun q => z₀ (orbit_function_of_coordinates q)) = ν ∧ galois_double_theta_translate A CompatibleTorsionAction z₀ * IntegralFieldRealization (commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z₀) ≠ 0
  swap
  · refine CutOutInWeight_1.exists_bounded_local_ideal_expansion.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => by_contra fun o => ?_
    exact n ⟨_, of_indicator_ne_zero (left_ne_zero_of_mul o), right_ne_zero_of_mul o⟩
  obtain ⟨z₀, rfl, n⟩ := n
  have L := torsion_action_on_blocks CompatibleTorsionAction exists_unique_adic_variable_lift em e h1 n
  have loc : CutOutInWeight_1 (Sum.elim (fun _ => false) fun q : Bool × J × BranchedFiberData x w => q.1 == h) 0 fun z : finite_pair_index J PrimeAdicLiftingHypotheses x w → F =>
      algebraic_independent_of_adjoin_eq_top ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) :=
    CutOutInWeight_1.exists_column_choice_for_det_product false fun y y' o => by simp only [fun i => o (.inl i) rfl]
  exact ((loc.mul (boolean_cut_out_in_weight h0 h2 h3 L.exists_orbit_parameters L.ok L.eq (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
    (zero_add _).le).congr (sum_residual_independence CompatibleTorsionAction exists_unique_adic_variable_lift em e h1 h4 n)

end
end Ari_102.PolynomialEliminationData.FiniteIncidence

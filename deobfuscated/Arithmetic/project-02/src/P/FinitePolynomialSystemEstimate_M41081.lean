module

public import P.PairedIntegralsEqDiagonal_M48326

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

theorem siegel_uniformization_1.paired_local_ray_condition {n : ℕ} {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L')) :
    siegel_uniformization_1 fun ω (a : Fin 2 × Fin n) => (admissible_ray_of_local_bounds p a.2 ∘ ![L, L'] a.1) ω := by
  have bij : Function.Bijective fun (x : Fin 2 → ZMod (p ^ n)) (a : Fin 2 × Fin n) => admissible_ray_of_local_bounds p a.2 (x a.1) :=
    (Equiv.curry _ _ _).symm.bijective.comp (residue_digits_bijective n).comp_left
  exact h.uniform_pair_to_vector.comp (uniform_fibers_of_equiv (Equiv.ofBijective _ bij))
theorem PrimeMeasureIndependence.two_generator_linear_combination {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : characteristic_locus → R) :
    polynomial_expression_bound_map_of_monomials a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [polynomial_expression_bound_map_of_monomials]

namespace PrimeLinearModel
open PrimeLinearIndependence_1 PrimeMeasureIndependence
variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
  {ϱ h_loc_11591 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ReductionCompatible W (j + 1)}
include h hG
private theorem Lift.energy_gap_le_perturbed_norm_sq (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') (g : fib_100 p j) :
    fiber_weight_condition_1 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_loc_11591 : ℝ)) (q (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) ⊞₂ q' (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) ∧
    O.transfer_invariant_valuation_predicate (q (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) ⊞₂ q' (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) =
      O.transfer_invariant_valuation_predicate (ϱ • G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) ⊞₂ h_loc_11591 • G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) ⊞₂
        (O.Z.F γ (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) ⊞₂ O.Z.F γ' (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1))) := by
  have mem : ∀ (c : ℝ≥0) i, c • G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ∈ local_model_submodule_2 G g := fun c i => ((single_weight_up h hG g i).smul h hG c).pow_mul_mem_of_span_mul_le
  refine ⟨(hq.lift_single_coordinate_1 h hG g 0).box h hG (hq'.lift_single_coordinate_1 h hG g 1), ?_⟩
  rw [O.transfer_add_1 h hG (hq.lift_single_coordinate_1 h hG g 0).pow_mul_mem_of_span_mul_le (hq'.lift_single_coordinate_1 h hG g 1).pow_mul_mem_of_span_mul_le, hq.transfer_even_coordinate_form h hG (reduce_fiber_coordinate_ne_zero g 0),
    hq'.transfer_even_coordinate_form h hG (reduce_fiber_coordinate_ne_zero g 1), O.transfer_add_1 h hG (mem ϱ 0) (mem h_loc_11591 1), O.map_nnreal_smul_1, O.map_nnreal_smul_1,
    O.tensor_subspace_add h hG (O.tensor_subspace_of_ne_zero h hG g hq.frame_vanishing_and_independence (reduce_fiber_coordinate_ne_zero g 0)) (O.tensor_subspace_of_ne_zero h hG g hq'.frame_vanishing_and_independence (reduce_fiber_coordinate_ne_zero g 1))]
private theorem Lift.finite_polynomial_system_estimate (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') (h_loc_1054 : ϱ ≤ h_loc_11591) (m : ℕ)
    (nonempty_fundamental_interval_measure : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1)) {L L'} (hL : siegel_uniformization_1 (exi_114 L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have h₀ := uniformization_even_coordinate_pair (1 : fib_100 p j)
  obtain ⟨σ, rfl, rfl⟩ := h₀.weight_three_modular_form_comparison hL
  rw [← hq.equivariant_filtration_assignment_of_approx.eqv σ _ h₀.exists_level_three_translate, ← hq'.equivariant_filtration_assignment_of_approx.eqv σ _ h₀.snd, ← smul_box_add]
  refine (congrArg (· ⊞₂ _) (hq.equivariant_filtration_assignment_of_approx.eqv σ _ (h₀.siegel_uniformization_add_right_function (m • ·)).exists_level_three_translate).symm).trans
    ((smul_box_add _ _ _).symm.trans (congrArg (σ • ·) ?_))
  have disjoint_average_norm_dist_bounds : reduce_finsupp_mod_prime (lie_preservation_equations 0 + (m : ZMod (p ^ (j + 1))) • lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p j) =
      Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1 := by
    rw [reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, reduce_lie_equation, reduce_lie_equation, ray_zero_eq_cast, map_natCast]
  obtain ⟨g, g₀, g₁⟩ := exists_fiber_index_with_endpoints (a := lie_preservation_equations 0 + (m : ZMod (p ^ (j + 1))) • lie_preservation_equations 1) (b := (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p j))
    (by rw [disjoint_average_norm_dist_bounds, reduce_lie_equation]; exact finite_coordinate_shear _)
  have h_loc_925 : even_coordinate_form (exists_fraction_of_adjoin_eq g 0) = fun ω => even_coordinate_form (exists_fraction_of_adjoin_eq 1 0) ω + m • even_coordinate_form (exists_fraction_of_adjoin_eq 1 1) ω := by
    simp only [g₀, even_coordinate_form, form_add_period, gram_form_smul, nsmul_eq_mul]
    rfl
  have h_loc_11562 : even_coordinate_form (exists_fraction_of_adjoin_eq g 1) = even_coordinate_form (exists_fraction_of_adjoin_eq 1 1) := congrArg even_coordinate_form g₁
  have flat : ∀ {x : ReductionCompatible W (j + 1)}, Eqv x → Le x x →
      ϱ • x (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) ⊞₂ h_loc_11591 • x (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) = ϱ • x (even_coordinate_form (exists_fraction_of_adjoin_eq 1 0)) ⊞₂ h_loc_11591 • x (even_coordinate_form (exists_fraction_of_adjoin_eq 1 1)) := fun hx le => by
    rw [h_loc_925, h_loc_11562]
    exact (le.smul_mono_of_nonnegative h_loc_1054).local_data_add_nsmul (hx.smul ϱ) (hx.smul h_loc_11591) m h₀
  obtain ⟨lift_single_coordinate_1, transfer_invariant_valuation_predicate⟩ := hq.energy_gap_le_perturbed_norm_sq h hG hq' g
  obtain ⟨h_arg_7330, h_arg_7159⟩ := hq.energy_gap_le_perturbed_norm_sq h hG hq' 1
  have up := hG.lifted_filtration_properties h j.le_succ
  rw [flat up.1.eqv up.2.1, g₀, g₁, disjoint_average_norm_dist_bounds, reduce_lie_equation, nonempty_fundamental_interval_measure, ← reduce_lie_equation (j := j), ← reduce_lie_equation (j := j), ← g₀] at transfer_invariant_valuation_predicate
  rw [← h_loc_925]
  rw [g₁] at lift_single_coordinate_1
  exact O.valuation_transfer_injective h hG (lift_single_coordinate_1.congr h hG (by rw [reindexed_weighted_element_two_single, reindexed_weighted_element_two_single, flat valuation_assignment_equivariant valuation_matrix_le_self])).pow_mul_mem_of_span_mul_le h_arg_7330.pow_mul_mem_of_span_mul_le
    (transfer_invariant_valuation_predicate.trans h_arg_7159.symm)
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') (h_loc_1054 : ϱ ≤ h_loc_11591)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun _ _ hE => by
  simpa using hq.finite_polynomial_system_estimate h hG hq' h_loc_1054 1 (by simpa using O.Z.normalized_action_compare hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hγ) hE
theorem lift_smul_up (O : PrimeLinearModel D η l G) (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.exists_successor_lift h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (h_loc_1054 : ϱ ≤ h_loc_11591) {L L'} (hL : siegel_uniformization_1 (exi_114 L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ h_loc_11591 • G.up (j + 1) L' = q L ⊞₂ h_loc_11591 • G.up (j + 1) L' := by
  simpa using hq.finite_polynomial_system_estimate h hG (O.lift_smul_up h hG h_loc_11591) h_loc_1054 p (by simp) hL
private theorem Lift.lift_triangular_action (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (hs : admissible_ray_of_local_bounds p 0 (g 0 1) = 0) :
    q (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  have hy := O.lift_smul_up h hG ϱ
  have le : Le (fun E => ϱ • G.up (j + 1) E) q := hy.mono h hG hq le_rfl fun _ _ => zero_le
  have smul : ∀ (c : ZMod (p ^ (j + 1))) a, polynomial_expression_bound_map_of_monomials (c • a) ![E₁, E₂] = fun ω => c * polynomial_expression_bound_map_of_monomials a ![E₁, E₂] ω := fun c a => by
    simp [two_generator_linear_combination, mul_add, mul_assoc]
  have add : ∀ a b, polynomial_expression_bound_map_of_monomials (a + b) ![E₁, E₂] = fun ω => polynomial_expression_bound_map_of_monomials a ![E₁, E₂] ω + polynomial_expression_bound_map_of_monomials b ![E₁, E₂] ω := fun a b => by
    funext ω
    simp only [two_generator_linear_combination, Pi.add_apply]
    ring
  refine (modular_row_induction {0} (fun g => siegel_uniformization_1 (exi_114 (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂])) ∧
    q (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂)
    ?_ ?_ ?_ ?_ g hg (by simpa [Fin.forall_fin_two] using hs)).2
  · simpa [two_generator_linear_combination] using hE
  · simp only [Fin.forall_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one,
      Matrix.updateRow_ne one_ne_zero, smul]
    refine fun g => ⟨fun β ⟨u, e⟩ => ⟨u.finite_polynomial_system_estimate fun _ => β.mulLeft, ?_⟩,
      fun β ⟨u, e⟩ => ⟨(u.swap.finite_polynomial_system_estimate fun _ => β.mulLeft).swap, ?_⟩⟩
    · rw [hq.exists_adjoin_coeffs_of_valuation_cover h hG β u.exists_level_three_translate, e]
    · rw [← e]
      exact congrArg _ (hy.exists_adjoin_coeffs_of_valuation_cover h hG β u.snd)
  · rintro g l l' ne mem ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ : l = 1 ∧ l' = 0 := by revert l l'; decide
    rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add]
    refine ⟨(u.swap.siegel_uniformization_add_right_function id).swap, ?_⟩
    rw [← e, binary_sum_comm, binary_sum_comm (q _)]
    exact le _ _ u.swap
  · rintro g l l' ne ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0 := by revert l l'; decide
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne one_ne_zero, add, smul]
      exact ⟨u.siegel_uniformization_add_right_function (p * ·), (hq.shift h hG le_rfl u).trans e⟩
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add, smul]
      refine ⟨(u.swap.siegel_uniformization_add_right_function (p * ·)).swap, ?_⟩
      rw [← e, binary_sum_comm, binary_sum_comm (q _)]
      simpa using le.local_data_add_nsmul hy.equivariant_filtration_assignment_of_approx.eqv hq.equivariant_filtration_assignment_of_approx.eqv p u.swap
theorem Lift.lift_projective_direction (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => admissible_ray_of_local_bounds p 0 (g 0 0) = 0
      | (s : ZMod p) => admissible_ray_of_local_bounds p 0 (g 0 1) = s * admissible_ray_of_local_bounds p 0 (g 0 0)) :
    q (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂]) =
      scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  suffices key : ∃ g' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))), IsUnit g'.det ∧ admissible_ray_of_local_bounds p 0 (g' 0 1) = 0 ∧
      ∀ i, polynomial_expression_bound_map_of_monomials (g i) ![E₁, E₂] = polynomial_expression_bound_map_of_monomials (g' i) ![projective_linear_combination E₁ E₂ s, projective_cases E₁ E₂ s] by
    obtain ⟨g', unit, line, e⟩ := key
    rw [e, e]
    exact hq.lift_triangular_action h hG (uniformization_projective_transform hE s).1 g' ((Matrix.isUnit_iff_isUnit_det _).2 unit) line
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hg
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨Matrix.of fun i => ![g i 1, g i 0], ?_, hs, fun i => ?_⟩
    · convert hg.neg using 1
      simp [Matrix.det_fin_two]
    · simp [two_generator_linear_combination, projective_linear_combination, projective_cases, add_comm]
  | coe s =>
    refine ⟨Matrix.of fun i => ![g i 0, g i 1 - s.val * g i 0], ?_, ?_, fun i => ?_⟩
    · convert hg using 1
      simp [Matrix.det_fin_two]
      ring
    · change admissible_ray_of_local_bounds p 0 (g 0 1 - (s.val : ZMod (p ^ (j + 1))) * g 0 0) = 0
      simp only [ray_zero_eq_cast] at hs ⊢
      rw [map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, hs, sub_self]
    · funext ω
      simp [two_generator_linear_combination, projective_linear_combination, projective_cases]
      ring
set_option linter.unusedSectionVars false in
theorem Lift.integrable_character_sum (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') {L L'} (hL : siegel_uniformization_1 (exi_114 L L')) :
    filtration_integrability_condition (q L) ∧ filtration_integrability_condition (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.meromorphic_data; omega
  refine ⟨(SquareCornerBounds.admissible_ray_of_local_bounds hL.exists_level_three_translate hp (measurable_bounded_transform hq.frame_vanishing_and_independence) (hq.mab_100 L hL.exists_level_three_translate)).2, ?_⟩
  have one : ∀ α, polynomial_expression_bound_map_of_monomials ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] = ![L, L'] α := by
    simp [Fin.forall_fin_two, two_generator_linear_combination]
  have digit : ∀ α i, linear_combination_digit i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      admissible_ray_of_local_bounds p i ∘ ![L, L'] α := by
    simp [Fin.forall_fin_two, linear_combination_digit, polynomial_expression_bound_map_of_monomials, ray_zero_eq_cast, funext_iff]
  set c : Fin 2 → ℕ → ℝ → ℝ≥0 := ![localized_weight_1 η l j ϱ γ, localized_weight_1 η l j h_loc_11591 γ']
  have frame_vanishing_and_independence : ∀ α i, measurable_bounded_on_fundamental_interval p (c α i) := Fin.forall_fin_two.2 ⟨measurable_bounded_transform hq.frame_vanishing_and_independence, measurable_bounded_transform hq'.frame_vanishing_and_independence⟩
  have mab_100 := exists_chart_for_parameter_fiber (D := D) hL.uniform_pair_to_vector 1 isUnit_one c frame_vanishing_and_independence ![q L, q' L']
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hL.exists_level_three_translate, hq'.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hL.snd⟩)
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.mab_100 L hL.exists_level_three_translate, hq'.mab_100 L' hL.snd⟩) hp
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat hL.paired_local_ray_condition
  have tail := D.integrable_character_sum hp hL.paired_local_ray_condition (fun a => c a.1 a.2) fun a => frame_vanishing_and_independence a.1 a.2
  rw [flat.sum_character_prod_type fun a => mem _ a (frame_vanishing_and_independence _ _)] at tail
  rw [sum_character_eq_pair zero_ne_one (u := ![q L, q' L']) (by decide) (by simp)] at mab_100
  simp only [digit, fun α => flat.character_sum_range_eq_fin (w := fun i => D.indicator_transform_at_six (c α i) (admissible_ray_of_local_bounds p i ∘ ![L, L'] α))
    fun i hi => mem _ (α, ⟨i, hi⟩) (frame_vanishing_and_independence α i)] at mab_100
  obtain ⟨law, norm, -⟩ := mab_100.exists_computable_theta_level
  change filtration_integrability_condition (![q L, q' L'] 0 ⊞₂ ![q L, q' L'] 1)
  rw [filtration_integrability_condition, law, norm]
  exact tail
end PrimeLinearModel

end Ari_102.PrimeLocalAnalysis

module

public import P.PairedIntegralsEqDiagonal_M56107

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Le
export _root_.Ari_102.PrimeLocalAnalysis.Le (local_data_add_nsmul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Le
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
export _root_.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 (prime_power_lift_condition_reindex)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (residue_digits_bijective finset_sum_character_congr_1 valuation_matrix_le_self)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

theorem siegel_uniformization_1.paired_local_ray_condition {n : ℕ} {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L')) :
    siegel_uniformization_1 fun ω (a : Fin 2 × Fin n) => (admissible_ray_of_local_bounds p a.2 ∘ ![L, L'] a.1) ω :=
  h.uniform_pair_to_vector.comp (uniform_fibers_of_equiv ((Equiv.arrowCongr (Equiv.refl _)
    (Equiv.ofBijective _ (residue_digits_bijective n))).trans (Equiv.curry (Fin 2) (Fin n) (ZMod p)).symm))
theorem PrimeMeasureIndependence.two_generator_linear_combination {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : characteristic_locus → R) :
    polynomial_expression_bound_map_of_monomials a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
namespace PrimeLinearModel
open PrimeLinearIndependence_1 PrimeMeasureIndependence
variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
  {ϱ h_loc_11591 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ReductionCompatible W (j + 1)}
include h hG
private theorem Lift.energy_gap_le_perturbed_norm_sq (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') (g : fib_100 p j) :
    fiber_weight_condition_1 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_loc_11591 : ℝ))
      (q (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) ⊞₂ q' (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) ∧
    O.transfer_invariant_valuation_predicate (q (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) ⊞₂ q' (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) =
      O.transfer_invariant_valuation_predicate (ϱ • G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) ⊞₂ h_loc_11591 • G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) ⊞₂
        (O.Z.F γ (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) ⊞₂ O.Z.F γ' (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1))) := by
  have m := hq.lift_single_coordinate_1 h hG g 0
  have m' := hq'.lift_single_coordinate_1 h hG g 1
  refine ⟨m.box h hG m', ?_⟩
  have d₀ := reduce_fiber_coordinate_ne_zero g 0
  have d₁ := reduce_fiber_coordinate_ne_zero g 1
  rw [O.transfer_add_1 h hG m.pow_mul_mem_of_span_mul_le m'.pow_mul_mem_of_span_mul_le, hq.transfer_even_coordinate_form h hG d₀, hq'.transfer_even_coordinate_form h hG d₁,
    O.tensor_subspace_add h hG (O.tensor_subspace_of_ne_zero h hG g hq.frame_vanishing_and_independence d₀) (O.tensor_subspace_of_ne_zero h hG g hq'.frame_vanishing_and_independence d₁),
    O.transfer_add_1 h hG ((single_weight_up h hG g 0).smul h hG ϱ).pow_mul_mem_of_span_mul_le ((single_weight_up h hG g 1).smul h hG h_loc_11591).pow_mul_mem_of_span_mul_le,
    O.map_nnreal_smul_1, O.map_nnreal_smul_1]
private theorem Lift.finite_polynomial_system_estimate (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') (h_loc_1054 : ϱ ≤ h_loc_11591) (m : ℕ)
    (nonempty_fundamental_interval_measure : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂
        O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1))
    {L L'} (hL : siegel_uniformization_1 (exi_114 L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have u₀ := uniformization_even_coordinate_pair (1 : fib_100 p j)
  obtain ⟨σ, rfl, rfl⟩ := u₀.weight_three_modular_form_comparison hL
  obtain ⟨g, g₀, g₁⟩ := exists_fiber_index_with_endpoints (a := (lie_preservation_equations 0 + (m : ZMod (p ^ (j + 1))) • lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p j))
    (b := lie_preservation_equations 1) (by rw [reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, reduce_lie_equation, reduce_lie_equation]; exact finite_coordinate_shear _)
  have f₀ : even_coordinate_form (exists_fraction_of_adjoin_eq g 0) = fun ω => even_coordinate_form (exists_fraction_of_adjoin_eq 1 0) ω + m • even_coordinate_form (exists_fraction_of_adjoin_eq 1 1) ω := by
    funext ω
    simp only [even_coordinate_form, g₀, form_add_period, gram_form_smul, is_algebraic_of_polynomial_relation, nsmul_eq_mul]
  have f₁ : even_coordinate_form (exists_fraction_of_adjoin_eq g 1) = even_coordinate_form (exists_fraction_of_adjoin_eq 1 1) := by rw [g₁, is_algebraic_of_polynomial_relation]
  change q (prime_power_lift_condition_reindex σ fun ω => even_coordinate_form (exists_fraction_of_adjoin_eq 1 0) ω + m • even_coordinate_form (exists_fraction_of_adjoin_eq 1 1) ω) ⊞₂ q' (prime_power_lift_condition_reindex σ (even_coordinate_form (exists_fraction_of_adjoin_eq 1 1))) =
    q (prime_power_lift_condition_reindex σ (even_coordinate_form (exists_fraction_of_adjoin_eq 1 0))) ⊞₂ q' (prime_power_lift_condition_reindex σ (even_coordinate_form (exists_fraction_of_adjoin_eq 1 1)))
  rw [← hq.equivariant_filtration_assignment_of_approx.eqv σ _ (u₀.siegel_uniformization_add_right_function (m • ·)).exists_level_three_translate, ← hq'.equivariant_filtration_assignment_of_approx.eqv σ _ u₀.snd,
    ← hq.equivariant_filtration_assignment_of_approx.eqv σ _ u₀.exists_level_three_translate, ← smul_box_add, ← smul_box_add]
  congr 1
  have P := hq.energy_gap_le_perturbed_norm_sq h hG hq' g
  have P₁ := hq.energy_gap_le_perturbed_norm_sq h hG hq' 1
  rw [f₀, f₁] at P
  have sh : ∀ x : ReductionCompatible W (j + 1), Eqv x → Le x x →
      ϱ • x (fun ω => even_coordinate_form (exists_fraction_of_adjoin_eq 1 0) ω + m • even_coordinate_form (exists_fraction_of_adjoin_eq 1 1) ω) ⊞₂ h_loc_11591 • x (even_coordinate_form (exists_fraction_of_adjoin_eq 1 1)) =
        ϱ • x (even_coordinate_form (exists_fraction_of_adjoin_eq 1 0)) ⊞₂ h_loc_11591 • x (even_coordinate_form (exists_fraction_of_adjoin_eq 1 1)) := fun x e l =>
    Le.local_data_add_nsmul (e.smul ϱ) (e.smul h_loc_11591) (l.smul_mono_of_nonnegative h_loc_1054) m u₀
  have theta : reindexed_weighted_element W even_embedding g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_loc_11591 : ℝ)) =
      reindexed_weighted_element W even_embedding (1 : fib_100 p j) (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_loc_11591 : ℝ)) := by
    rw [reindexed_weighted_element_two_single, reindexed_weighted_element_two_single, f₀, f₁]
    exact sh _ valuation_assignment_equivariant valuation_matrix_le_self
  refine O.valuation_transfer_injective h hG (P.1.congr h hG theta).pow_mul_mem_of_span_mul_le P₁.1.pow_mul_mem_of_span_mul_le ?_
  have up := hG.lifted_filtration_properties h j.le_succ
  rw [P.2, P₁.2, sh _ up.1.eqv up.2.1, g₀, g₁, is_algebraic_of_polynomial_relation, is_algebraic_of_polynomial_relation, reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, reduce_lie_equation,
    reduce_lie_equation, ray_zero_eq_cast, map_natCast, nonempty_fundamental_interval_measure]
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') (h_loc_1054 : ϱ ≤ h_loc_11591)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun L L' hL => by
  simpa using hq.finite_polynomial_system_estimate h hG hq' h_loc_1054 1 (by simpa using O.Z.normalized_action_compare hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hγ) hL
theorem lift_smul_up (O : PrimeLinearModel D η l G) (ϱ : ℝ≥0) :
    O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.exists_successor_lift h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (h_loc_1054 : ϱ ≤ h_loc_11591) {L L'} (hL : siegel_uniformization_1 (exi_114 L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ h_loc_11591 • G.up (j + 1) L' =
      q L ⊞₂ h_loc_11591 • G.up (j + 1) L' := by
  simpa [nsmul_eq_mul] using hq.finite_polynomial_system_estimate h hG (O.lift_smul_up h hG h_loc_11591) h_loc_1054 p (by simp) hL
private theorem Lift.trace_span_of_paired_scalars (hq : O.Lift ϱ γ q) (E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1)))
    (a b c d : ZMod (p ^ (j + 1))) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (hb : admissible_ray_of_local_bounds p 0 b = 0)
    (hu : IsUnit (a * d - b * c)) {F₁ F₂} (h₁ : F₁ = fun ω => a * E₁ ω + b * E₂ ω)
    (h₂ : F₂ = fun ω => c * E₁ ω + d * E₂ ω) :
    q F₁ ⊞₂ ϱ • G.up (j + 1) F₂ = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have up := hG.lifted_filtration_properties h j.le_succ
  have derivation_eq_on_transcendence_basis := ray_zero_eq_cast (p := p) (j := j)
  have hd := (is_unit_iff_reduction_ne_zero _).1 hu
  rw [derivation_eq_on_transcendence_basis, map_sub, map_mul, map_mul, ← derivation_eq_on_transcendence_basis b, hb, zero_mul, sub_zero, ← derivation_eq_on_transcendence_basis, ← derivation_eq_on_transcendence_basis] at hd
  obtain ⟨u, rfl⟩ := (is_unit_iff_reduction_ne_zero a).2 (left_ne_zero_of_mul hd)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, (m : ZMod (p ^ (j + 1))) = ↑u⁻¹ * b ∧ (m : ZMod p) = 0 := by
    refine ⟨_, ZMod.natCast_zmod_val _, ?_⟩
    have := derivation_eq_on_transcendence_basis (↑u⁻¹ * b)
    rw [map_mul, ← derivation_eq_on_transcendence_basis b, hb, mul_zero] at this
    simpa [admissible_ray_of_local_bounds] using this
  obtain ⟨w, hw⟩ : IsUnit (d - c * m) := (is_unit_iff_reduction_ne_zero _).2 (by
    rw [derivation_eq_on_transcendence_basis, map_sub, map_mul, map_natCast, hm', mul_zero, sub_zero, ← derivation_eq_on_transcendence_basis]
    exact right_ne_zero_of_mul hd)
  have hle_121 := hE.siegel_uniformization_add_right_function (m • ·)
  have hW : siegel_uniformization_1 (exi_114 (fun ω => (w : ZMod (p ^ (j + 1))) * E₂ ω) fun ω => E₁ ω + m • E₂ ω) :=
    hle_121.swap.finite_polynomial_system_estimate fun _ => Units.mulLeft w
  have e₁ : F₁ = fun ω => ↑u * (E₁ ω + m • E₂ ω) := h₁.trans (funext fun ω => by
    rw [nsmul_eq_mul, hm]
    linear_combination (-(b * E₂ ω)) * u.mul_inv)
  have e₂ : F₂ = fun ω => ↑w * E₂ ω + c.val • (E₁ ω + m • E₂ ω) := h₂.trans (funext fun ω => by
    rw [nsmul_eq_mul, nsmul_eq_mul, hw, ZMod.natCast_zmod_val]
    ring)
  rw [e₁, e₂, hq.exists_adjoin_coeffs_of_valuation_cover h hG u hle_121.exists_level_three_translate, binary_sum_comm (q fun ω => E₁ ω + m • E₂ ω),
    Le.local_data_add_nsmul (up.1.eqv.smul ϱ) hq.equivariant_filtration_assignment_of_approx.eqv
      ((O.lift_smul_up h hG ϱ).mono h hG hq le_rfl fun _ _ => zero_le) _ hW,
    up.2.2.2.1 w E₂ hE.snd, binary_sum_comm (ϱ • G.up (j + 1) E₂)]
  exact hq.finite_polynomial_system_estimate h hG (O.lift_smul_up h hG ϱ) le_rfl m (by rw [hm', zero_smul, add_zero]) hE
theorem Lift.lift_projective_direction (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => admissible_ray_of_local_bounds p 0 (g 0 0) = 0
      | (s : ZMod p) => admissible_ray_of_local_bounds p 0 (g 0 1) = s * admissible_ray_of_local_bounds p 0 (g 0 0)) :
    q (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂]) =
      scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd := (Matrix.isUnit_iff_isUnit_det (A := g)).1 hg
  rw [Matrix.det_fin_two] at hd
  rw [two_generator_linear_combination, two_generator_linear_combination]
  cases s using OnePoint.rec with
  | infty =>
    exact hq.trace_span_of_paired_scalars h hG E₂ E₁ (g 0 1) (g 0 0) (g 1 1) (g 1 0) hE.swap hs
      (by convert hd.neg using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
  | coe s =>
    refine hq.trace_span_of_paired_scalars h hG (fun ω => E₁ ω + (s.val : ZMod (p ^ (j + 1))) * E₂ ω) E₂ (g 0 0)
      (g 0 1 - s.val * g 0 0) (g 1 0) (g 1 1 - s.val * g 1 0) (hE.siegel_uniformization_add_right_function (s.val * ·)) ?_
      (by convert hd using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
    rw [ray_zero_eq_cast, map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, ← ray_zero_eq_cast,
      ← ray_zero_eq_cast]
    exact sub_eq_zero.2 hs
set_option linter.unusedSectionVars false in
theorem Lift.integrable_character_sum (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') {L L'} (hL : siegel_uniformization_1 (exi_114 L L')) :
    filtration_integrability_condition (q L) ∧ filtration_integrability_condition (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.meromorphic_data; omega
  set h_loc_3605 := ![localized_weight_1 η l j ϱ γ, localized_weight_1 η l j h_loc_11591 γ']
  have hγ : ∀ α i, measurable_bounded_on_fundamental_interval p (h_loc_3605 α i) :=
    Fin.forall_fin_two.2 ⟨measurable_bounded_transform hq.frame_vanishing_and_independence, measurable_bounded_transform hq'.frame_vanishing_and_independence⟩
  refine ⟨(SquareCornerBounds.admissible_ray_of_local_bounds hL.exists_level_three_translate hp (hγ 0) (hq.mab_100 L hL.exists_level_three_translate)).2, ?_⟩
  have xs : ∀ α, SquareCornerBounds (invariant_form_matrix W (j + 1) (![L, L'] α)) (![q L, q' L'] α)
      (residue_profile_mem D (j + 1) (h_loc_3605 α) (![L, L'] α)) :=
    Fin.forall_fin_two.2 ⟨hq.mab_100 L hL.exists_level_three_translate, hq'.mab_100 L' hL.snd⟩
  have fx : ∀ α, bou_100 (![L, L'] α) (![q L, q' L'] α) :=
    Fin.forall_fin_two.2 ⟨hq.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hL.exists_level_three_translate, hq'.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hL.snd⟩
  have one : ∀ α, polynomial_expression_bound_map_of_monomials ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      ![L, L'] α := fun α => funext fun ω => by simp [polynomial_expression_bound_map_of_monomials, Matrix.one_apply]
  have h_loc_6907 : ∀ α i, linear_combination_digit i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      admissible_ray_of_local_bounds p i ∘ ![L, L'] α := fun α i => funext fun ω => by
    simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Matrix.one_apply, apply_ite (admissible_ray_of_local_bounds p 0), ray_zero_eq_cast]
  have mab_100 := exists_chart_for_parameter_fiber (D := D) hL.uniform_pair_to_vector 1 isUnit_one h_loc_3605 hγ ![q L, q' L']
    (fun α => by rw [one]; exact fx α) (fun α => by rw [one]; exact xs α) hp
  simp only [h_loc_6907] at mab_100
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun a : Fin 2 × Fin (j + 1) => admissible_ray_of_local_bounds p a.2 ∘ ![L, L'] a.1)
    hL.paired_local_ray_condition
  have sub := D.integrable_character_sum hp (E := fun a : Fin 2 × Fin (j + 1) => admissible_ray_of_local_bounds p a.2 ∘ ![L, L'] a.1)
    hL.paired_local_ray_condition (fun a => h_loc_3605 a.1 a.2) fun a => hγ _ _
  rw [flat.sum_character_prod_type fun a => mem _ a (hγ _ _)] at sub
  rw [finset_sum_character_congr_1 fun α _ => flat.character_sum_range_eq_fin fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i),
    sum_character_eq_pair (zero_ne_one (α := Fin 2)) (fun α _ => by fin_cases α <;> simp)
      (by simp)] at mab_100
  rw [filtration_integrability_condition] at sub ⊢
  rwa [← mab_100.exists_computable_theta_level.1, ← mab_100.exists_computable_theta_level.2.1] at sub
end PrimeLinearModel

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis

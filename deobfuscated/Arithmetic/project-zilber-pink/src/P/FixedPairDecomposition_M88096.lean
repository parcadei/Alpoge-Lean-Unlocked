module

public import P.MapAevalEqZeroOfKerLe_M70199
public import P.IndicatorTransformAtSix_M28240
public import P.TransferPairSumEqCardSmul_M37220

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
export _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures (sum_pair_eq_binary_sum square_corner_bounds_symm_1 valuation_sub_mul_lt_of_close)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (CompatibleScaleExtensions finite_point_modification_zero independent_shift_identity)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l : ℝ}

theorem reduce_lift_eq (c : ZMod p) : admissible_ray_of_local_bounds p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have hc : c.val < p ^ (j + 1) :=
    (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [admissible_ray_of_local_bounds, ZMod.val_cast_of_lt hc, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem digit_zero_one : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  have e : (((1 : ZMod p).val : ℕ) : ZMod (p ^ (j + 1))) = 1 := by rw [ZMod.val_one, Nat.cast_one]
  rw [← e, reduce_lift_eq]
theorem reduce_finsupp_mod_prime_add (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (a + b) = reduce_finsupp_mod_prime a + reduce_finsupp_mod_prime b := by
  exact Finsupp.ext fun l => residue_digit_zero_add (a l) (b l)
theorem reduce_finsupp_smul_1 (c : ZMod (p ^ (j + 1))) (a : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (c • a) = admissible_ray_of_local_bounds p 0 c • reduce_finsupp_mod_prime a := by
  exact Finsupp.ext fun l => residue_zero_mul c (a l)
theorem linear_independent_reduced_pair (g : fib_100 p j) {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g a), reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g b)] := by
  obtain ⟨definable_vector_combination, -, hb, -⟩ := exists_surjective_reduction_mod_prime (p := p) (n := j)
  have := (linear_independent_single_pair (p := p) h).map' (definable_vector_combination g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, reduce_lie_equation]
theorem reduce_fiber_coordinate_ne_zero (g : fib_100 p j) (a : ℕ) : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g a) ≠ 0 := by
  simpa using (linear_independent_reduced_pair g (a := a) (b := a + 1) (by omega)).ne_zero 0
omit [Fact p.Prime] in
theorem even_coordinate_pair_relation {g : fib_100 p j} {a b : ℕ} {x : weighted_polynomial_submodule_of_lattice_pairs p j} (h : x ∈ GermExpressionBound g {a, b}) :
    observable_relation (even_coordinate_form x) (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) (even_coordinate_form (exists_fraction_of_adjoin_eq g b))) := by
  simp only [GermExpressionBound, Finset.coe_pair, Set.image_pair] at h
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h
  intro ω ω' e
  have e₁ : even_coordinate_form (exists_fraction_of_adjoin_eq g a) ω = even_coordinate_form (exists_fraction_of_adjoin_eq g a) ω' := congrArg Prod.fst e
  have e₂ : even_coordinate_form (exists_fraction_of_adjoin_eq g b) ω = even_coordinate_form (exists_fraction_of_adjoin_eq g b) ω' := congrArg Prod.snd e
  simp only [even_coordinate_form, form_add_period, gram_form_smul] at e₁ e₂ ⊢
  rw [e₁, e₂]
abbrev commuting_span_involution_bound (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def prime_power_matrix (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, commuting_span_involution_bound j (6 : ZMod p); 1, commuting_span_involution_bound j (2 : ZMod p)]
theorem involution_span_difference_bound (h : HomogeneousEliminationData p η l) : IsUnit (commuting_span_involution_bound j (6 : ZMod p) - commuting_span_involution_bound j (2 : ZMod p)) := by
  rw [is_unit_iff_reduction_ne_zero]
  intro z
  have e := residue_digit_zero_add (p := p) (commuting_span_involution_bound j (6 : ZMod p) - commuting_span_involution_bound j (2 : ZMod p)) (commuting_span_involution_bound j (2 : ZMod p))
  rw [sub_add_cancel, z, zero_add, reduce_lift_eq, reduce_lift_eq] at e
  exact four_ne_zero_1 h (by linear_combination e)
theorem prime_power_matrix_is_unit (h : HomogeneousEliminationData p η l) : IsUnit (prime_power_matrix p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, prime_power_matrix, Matrix.det_fin_two_of]
  convert (involution_span_difference_bound (j := j) h).neg using 1
  ring
structure Base (g : fib_100 p j) : Prop where
  log_height_ratio_le : exists_fraction_of_adjoin_eq g 0 + commuting_span_involution_bound j (6 : ZMod p) • exists_fraction_of_adjoin_eq g 1 = lie_preservation_equations 0
  two : exists_fraction_of_adjoin_eq g 0 + commuting_span_involution_bound j (2 : ZMod p) • exists_fraction_of_adjoin_eq g 1 = lie_preservation_equations 1
  sp : GermExpressionBound g {0, 1} = GermExpressionBound 1 {0, 1}

theorem algebraic_dependence_over_adjoin (h : HomogeneousEliminationData p η l) : ∃ g : fib_100 p j, Base g := by
  obtain ⟨u, hu⟩ := involution_span_difference_bound (j := j) h
  set valuation_extension_of_approximation := commuting_span_involution_bound j (6 : ZMod p)
  set c2 := commuting_span_involution_bound j (2 : ZMod p)
  obtain ⟨Y, h_le_8416⟩ : ∃ Y : weighted_polynomial_submodule_of_lattice_pairs p j, Y = (↑u⁻¹ : ZMod (p ^ (j + 1))) • (lie_preservation_equations 0 - lie_preservation_equations 1) := ⟨_, rfl⟩
  have hY : (valuation_extension_of_approximation - c2) • Y = lie_preservation_equations 0 - lie_preservation_equations 1 := by rw [h_le_8416, smul_smul, ← hu, Units.mul_inv, one_smul]
  have eval_zero_combination_eq_sq := sub_add_cancel (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j) (valuation_extension_of_approximation • Y)
  have e2 : lie_preservation_equations 0 - valuation_extension_of_approximation • Y + c2 • Y = lie_preservation_equations 1 := by linear_combination (norm := module) -hY
  have w : LinearIndependent (ZMod p)
      ![reduce_finsupp_mod_prime (lie_preservation_equations 0 - valuation_extension_of_approximation • Y + valuation_extension_of_approximation • Y), reduce_finsupp_mod_prime (lie_preservation_equations 0 - valuation_extension_of_approximation • Y + c2 • Y)] := by
    rw [eval_zero_combination_eq_sq, e2, reduce_lie_equation, reduce_lie_equation]; exact linear_independent_single_pair zero_ne_one
  rw [reduce_finsupp_mod_prime_add, reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, reduce_finsupp_smul_1, reduce_lift_eq, reduce_lift_eq] at w
  obtain ⟨g, symmetric_shear_conjugation, g1⟩ := PrimeMeasureIndependence.exists_fiber_index_with_endpoints (a := lie_preservation_equations 0 - valuation_extension_of_approximation • Y) (b := Y)
    ((LinearIndependent.pair_add_smul_add_smul_iff (a := (1 : ZMod p)) (b := 6) (c := 1)
      (d := 2)).1
      (by simpa using w)).1
  have e0 : lie_preservation_equations 0 ∈ GermExpressionBound (1 : fib_100 p j) {0, 1} := exists_finite_eval_expansion 1 (by simp)
  have e1 : lie_preservation_equations 1 ∈ GermExpressionBound (1 : fib_100 p j) {0, 1} := exists_finite_eval_expansion 1 (by simp)
  have h_le_4947 : Y ∈ GermExpressionBound (1 : fib_100 p j) {0, 1} := h_le_8416 ▸ Submodule.smul_mem _ _ (sub_mem e0 e1)
  have dominates_ackermann_of_graded_generators : exists_fraction_of_adjoin_eq g 0 + valuation_extension_of_approximation • exists_fraction_of_adjoin_eq g 1 = lie_preservation_equations 0 := by rw [symmetric_shear_conjugation, g1]; exact eval_zero_combination_eq_sq
  have s2 : exists_fraction_of_adjoin_eq g 0 + c2 • exists_fraction_of_adjoin_eq g 1 = lie_preservation_equations 1 := by rw [symmetric_shear_conjugation, g1]; exact e2
  have m : ∀ c, exists_fraction_of_adjoin_eq g 0 + c • exists_fraction_of_adjoin_eq g 1 ∈ GermExpressionBound g {0, 1} := fun c =>
    add_mem (exists_finite_eval_expansion g (by simp)) (Submodule.smul_mem _ c (exists_finite_eval_expansion g (by simp)))
  refine ⟨g, dominates_ackermann_of_graded_generators, s2, germ_span_eq_of_mutual_mem ?_ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  · exact ⟨symmetric_shear_conjugation ▸ sub_mem e0 (Submodule.smul_mem _ _ h_le_4947), g1 ▸ h_le_4947⟩
  · exact ⟨by show lie_preservation_equations 0 ∈ GermExpressionBound g {0, 1}; rw [← dominates_ackermann_of_graded_generators]; exact m _,
      by show lie_preservation_equations 1 ∈ GermExpressionBound g {0, 1}; rw [← s2]; exact m _⟩
namespace Base
variable {g : fib_100 p j} (hg : Base g)
include hg
theorem even_form_six_identity : prime_power_residue_family p j 0 = fun ω => even_coordinate_form (exists_fraction_of_adjoin_eq g 0) ω + commuting_span_involution_bound j (6 : ZMod p) * even_coordinate_form (exists_fraction_of_adjoin_eq g 1) ω := by
  funext ω
  show even_coordinate_form (lie_preservation_equations 0) ω = _
  rw [← hg.log_height_ratio_le]
  simp only [even_coordinate_form, form_add_period, gram_form_smul]
theorem even_form_two_identity : prime_power_residue_family p j 1 = fun ω => even_coordinate_form (exists_fraction_of_adjoin_eq g 0) ω + commuting_span_involution_bound j (2 : ZMod p) * even_coordinate_form (exists_fraction_of_adjoin_eq g 1) ω := by
  funext ω
  show even_coordinate_form (lie_preservation_equations 1) ω = _
  rw [← hg.two]
  simp only [even_coordinate_form, form_add_period, gram_form_smul]
theorem linear_map_of_spanning_kernel : polynomial_expression_bound_map_of_monomials (prime_power_matrix p j 0) ![even_coordinate_form (exists_fraction_of_adjoin_eq g 0), even_coordinate_form (exists_fraction_of_adjoin_eq g 1)] = prime_power_residue_family p j 0 := by
  rw [hg.even_form_six_identity]
  funext ω
  simp [polynomial_expression_bound_map_of_monomials, prime_power_matrix, Fin.sum_univ_two]
theorem eval_even_forms_eq_residue_family : polynomial_expression_bound_map_of_monomials (prime_power_matrix p j 1) ![even_coordinate_form (exists_fraction_of_adjoin_eq g 0), even_coordinate_form (exists_fraction_of_adjoin_eq g 1)] = prime_power_residue_family p j 1 := by
  rw [hg.even_form_two_identity]
  funext ω
  simp [polynomial_expression_bound_map_of_monomials, prime_power_matrix, Fin.sum_univ_two]
theorem smooth_curve_pair_function : observable_relation (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) (relation_term_family p j 0 1) := by
  have m : ∀ l ∈ ({0, 1} : Finset ℕ), exists_fraction_of_adjoin_eq g l ∈ GermExpressionBound (1 : fib_100 p j) {0, 1} := fun l hl =>
    hg.sp ▸ exists_finite_eval_expansion g hl
  intro ω ω' e
  exact Prod.ext (even_coordinate_pair_relation (m 0 (by simp)) ω ω' e) (even_coordinate_pair_relation (m 1 (by simp)) ω ω' e)
theorem reduction_at_six_eq_single : projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  have e := congrArg reduce_finsupp_mod_prime hg.log_height_ratio_le
  have d : admissible_ray_of_local_bounds p 0 (commuting_span_involution_bound j (6 : ZMod p)) = 6 := reduce_lift_eq _
  rw [reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, d, reduce_lie_equation] at e
  exact e
theorem reduce_mod_prime_eq_single : projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  have e := congrArg reduce_finsupp_mod_prime hg.two
  have d : admissible_ray_of_local_bounds p 0 (commuting_span_involution_bound j (2 : ZMod p)) = 2 := reduce_lift_eq _
  rw [reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, d, reduce_lie_equation] at e
  exact e
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem uniformization_swap_trace {a : characteristic_locus → Γ} {b : characteristic_locus → Δ} {c : characteristic_locus → Θ} (h : siegel_uniformization_1 (exi_114 (exi_114 a b) c)) :
    siegel_uniformization_1 (exi_114 b (exi_114 a c)) := by
  exact uniform_comp_bijective h (((Equiv.prodComm Γ Δ).prodCongr (Equiv.refl Θ)).trans
    (Equiv.prodAssoc Δ Γ Θ)).bijective
theorem dense_action_trace_bound [W.IsDense] [AddCommGroup Γ] {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • witt_lift_matrix_condition W E) {L A : characteristic_locus → Γ} {Y : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 (exi_114 L Y) A))
    {y : W.M.F}
    (hN : mem_polar_cone_1 y) (hy : bou_100 Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • witt_lift_matrix_condition W A = (y ⊞₂ x L) ⊞₂ ϱ • witt_lift_matrix_condition W A := by
  obtain ⟨h_arg_8920, eval_det_mul_det_mem, i⟩ := uniform_pair_iff.1 h
  have hL := (uniform_pair_iff.1 h_arg_8920).1
  have h_loc_760 : Indep L A := i.mono (observable_relation_prime_power_zero_one L Y) fun _ _ e => e
  have iY := (uniform_pair_iff.1 (uniformization_swap_trace h)).2.2
  have transformed_component : bou_100 (exi_114 L A) (ϱ • witt_lift_matrix_condition W A) :=
    ((box_cone_and_is_closed_of_bounded_parameters A).1.smul ϱ _ (bounded_parameter_set_of_loc eval_det_mul_det_mem.1)).mono (coordinate_pair_relation L A)
  rw [← (indep_dist_and_assoc iY hN hy ((hx.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_add_left (uniform_pair_iff.2
      ⟨hL, eval_det_mul_det_mem, h_loc_760⟩))).1).mono fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e) transformed_component).2,
    ← (indep_dist_and_assoc iY hN hy ((hx.exists_base_coordinates_of_galois_stable_line hL).mono (observable_relation_prime_power_zero_one L A)) transformed_component).2,
    (independent_shift_identity hx hle hL h_loc_760 fun a => a : x (fun ω => L ω + A ω) ⊞₂ _ = _)]

private theorem dense_residue_pair_comparison [W.IsDense] {x y : (characteristic_locus → ZMod (p ^ (j + 1))) → W.M.F} {ϱ : ℝ≥0}
    (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (lx : Le x fun E => ϱ • witt_lift_matrix_condition W E) (ly : Le y fun E => ϱ • witt_lift_matrix_condition W E)
    {E₁ E₂ A : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 (exi_114 E₁ E₂) A)) {τ : residue_coordinate_space}
    (t₁ : prime_power_lift_condition_reindex τ E₁ = fun ω => E₁ ω + A ω) (t₂ : prime_power_lift_condition_reindex τ E₂ = E₂) (is_term_binary_apply : prime_power_lift_condition_reindex τ A = A)
    (v : OnePoint (ZMod p)) :
    τ • (scaled_pair_sum x y E₁ E₂ v ⊞₂ ϱ • witt_lift_matrix_condition W A) = scaled_pair_sum x y E₁ E₂ v ⊞₂ ϱ • witt_lift_matrix_condition W A := by
  obtain ⟨u, eval_det_mul_det_mem, i⟩ := uniform_pair_iff.1 hE
  obtain ⟨l, c, -⟩ := uniformization_projective_transform (p := p) u v
  obtain ⟨h_loc_24651, theta_coefficient_1, -⟩ := uniform_pair_iff.1 l
  rw [smul_box_add, smul_comm τ ϱ, smul_local_observable τ eval_det_mul_det_mem.1, is_term_binary_apply, scaled_pair_sum, smul_box_add, hx.eqv τ _ h_loc_24651, hy.eqv τ _ theta_coefficient_1]
  cases v with
  | infty =>
    erw [t₁, t₂]
    exact dense_action_trace_bound hy.eqv ly hE (hx.preserved_under_nonneg_shift _ h_loc_24651) (hx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651)
  | coe s =>
    have t : prime_power_lift_condition_reindex τ (projective_linear_combination (p := p) E₁ E₂ s) = fun ω => projective_linear_combination (p := p) E₁ E₂ s ω + A ω :=
      funext fun ω => by
        have a : E₁ (τ.1.symm ω) = E₁ ω + A ω := congrFun t₁ ω
        have b : E₂ (τ.1.symm ω) = E₂ ω := congrFun t₂ ω
        show E₁ (τ.1.symm ω) + _ * E₂ (τ.1.symm ω) = E₁ ω + _ * E₂ ω + A ω
        rw [a, b]
        ring
    rw [t, show prime_power_lift_condition_reindex τ (projective_cases (p := p) E₁ E₂ s) = _ from t₂, binary_sum_comm (x _), binary_sum_comm (x _)]
    exact dense_action_trace_bound hx.eqv lx (uniform_pair_iff.2 ⟨l, eval_det_mul_det_mem, i.mono c fun _ _ e => e⟩)
      (hy.preserved_under_nonneg_shift _ theta_coefficient_1) (hy.eqv.exists_base_coordinates_of_galois_stable_line theta_coefficient_1)
end Shift

variable {D : CommonMeasureFamily W} {G : ReductionCompatible W j}
structure FixedPairDecomposition (O : PrimeLinearModel D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : bou_100 (relation_term_family p j 0 1) u
  lift_single_coordinate_1 : fiber_weight_condition_1 G 1 (finite_prime_weights {0, 1} c) u
  transfer_invariant_valuation_predicate : O.transfer_invariant_valuation_predicate u = c • (O.G' (lie_preservation_equations 0) ⊞₂ O.G' (lie_preservation_equations 1)) ⊞₂
    (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  mab_100 : SquareCornerBounds (prime_coordinate W j) u (coefficient_bound_of_algebraic_independence D η l j c a (prime_power_residue_family p j 0) ⊞₂ coefficient_bound_of_algebraic_independence D η l j c a' (prime_power_residue_family p j 1))
  shift : ∃ τ : residue_coordinate_space, prime_power_lift_condition_reindex τ (prime_power_residue_family p j 0) = (fun ω => prime_power_residue_family p j 0 ω + prime_power_residue_family p j 2 ω) ∧
    prime_power_lift_condition_reindex τ (prime_power_residue_family p j 1) = (fun ω => prime_power_residue_family p j 1 ω + prime_power_residue_family p j 2 ω) ∧ prime_power_lift_condition_reindex τ (prime_power_residue_family p j 2) = prime_power_residue_family p j 2 ∧
    τ • (c • witt_lift_matrix_condition W (prime_power_residue_family p j 2) ⊞₂ u) = c • witt_lift_matrix_condition W (prime_power_residue_family p j 2) ⊞₂ u

theorem uniform_observable_of_uniform_pair : siegel_uniformization_1 (exi_114 (relation_term_family p j 0 1) (prime_power_residue_family p j 2)) := by
  exact ((general_position_of_ne_1 (p := p) (j := j) zero_ne_one).exi_114 (prime_power_residues_general_position 2)
    (by simp [prime_index_block, log_index_eq_iff])).eventually_norm_sub_fderiv_le_second_variable
variable [W.IsDense] (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
include h hG
theorem transfer_pair_reduction (g : fib_100 p j) {a b : ℕ} (hab : a ≠ b) :
    O.G' (exists_fraction_of_adjoin_eq g a) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g b) = O.transfer_invariant_valuation_predicate (fiber_reduction_term G g {a, b}) := by
  rw [fiber_reduction_term, sum_pair_eq_binary_sum hab,
    O.transfer_add_1 h hG (PrimeLinearModel.single_weight_up h hG g a).pow_mul_mem_of_span_mul_le (PrimeLinearModel.single_weight_up h hG g b).pow_mul_mem_of_span_mul_le]
variable {O}
theorem has_100 {h_arg_3299 h_arg_7021 : ℝ → ℝ≥0} (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) {S : Set ℝ} (hS : MeasurableSet S)
    {x : ReductionCompatible W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : fib_100 p j} (hg : Base g) :
    FixedPairDecomposition O (prime_power_modulus_comparison p l) (S.indicator h_arg_3299) (S.indicator h_arg_7021) (real_place_factor p (projective_residues p)
      (scaled_pair_sum x (fun E => l.toNNReal • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) (6 : ZMod p)) := by
  have hE := uniformization_reindex_1 g zero_ne_one
  have hy := O.lift_smul_up h hG l.toNNReal
  obtain ⟨h_le_5781, mat_105, h_arg_2720⟩ := uniform_pair_iff.1 (uniform_observable_of_uniform_pair (p := p) (j := j))
  have ind := h_arg_2720.mono hg.smooth_curve_pair_function fun _ _ e => e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    refine bou_100.mono (fun σ hσ => ?_) hg.smooth_curve_pair_function
    rw [smul_real_place_factor]
    exact congrArg (real_place_factor p (projective_residues p) · _) (funext fun v =>
      (joint_parameter_comparison hx.equivariant_filtration_assignment_of_approx.eqv hy.equivariant_filtration_assignment_of_approx.eqv (uniformization_projective_transform hE v).1).mono (uniformization_projective_transform hE v).2.1 σ hσ)
  ·
    have fib := fiber_weight_condition_1.exi_113 h hG (g := g) (projective_residues p)
      (fun v _ => (hx.transfer_invariant_coordinate_pair h hG g v).1) (6 : ZMod p)
    refine transfer_condition_of_germ_eq h hG hg.sp ?_
    convert fib using 1
    rw [pair_weight_eq_add_single zero_ne_one, Finset.sum_const, prime_power_modulus_comparison, card_residue_set_eq_three h]
    ext i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, NNReal.coe_mul,
      NNReal.coe_natCast, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  ·
    rw [hx.transfer_pair_sum_eq_card_smul h hG g (projective_residues p) (6 : ZMod p),
      hb.has_100 _ O.Z _ _ (linear_independent_reduced_pair g zero_ne_one) S hS, hg.reduction_at_six_eq_single, hg.reduce_mod_prime_eq_single,
      transfer_pair_reduction O h hG g zero_ne_one, fiber_reduction_congr h hG g 1 {0, 1} {0, 1} hg.sp,
      ← transfer_pair_reduction O h hG 1 zero_ne_one]
    rfl
  ·
    have n₁ := (hx.residue_measure_average_identity h hG hE (projective_residues p) (card_residue_set_eq_three h).ge (six_not_mem_projective_residues h)).1
    rw [hb.inp_100 D h hS _ hE, observable_family_value, sum_eq_pair_add_sum_erase] at n₁
    have n₂ := chart_ratio_unit_and_transition D (le_trans (by norm_num) h.meromorphic_data) hE (prime_power_matrix_is_unit (j := j) h)
      (γ := localized_weight_1 η l j (prime_power_modulus_comparison p l) (S.indicator h_arg_3299))
      (γ' := localized_weight_1 η l j (prime_power_modulus_comparison p l) (S.indicator h_arg_7021))
      (fun i => measurable_bounded_transform (hb.hp.ind_100 hS) i)
      (fun i => measurable_bounded_transform (hb.hm.ind_100 hS) i)
    rw [hg.linear_map_of_spanning_kernel, hg.eval_even_forms_eq_residue_family] at n₂
    simp only [prime_power_matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      digit_zero_one, reduce_lift_eq] at n₂
    have h_loc_15161 : prime_coordinate W j = invariant_form_matrix W (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) ⊞₂ invariant_form_matrix W (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) := by
      have e := (observable_eq_range_character_sum (W := W) (siegel_uniformization_pair hE) (prime_power_matrix p j) (prime_power_matrix_is_unit (j := j) h)).1
      have row : (fun α => polynomial_expression_bound_map_of_monomials (prime_power_matrix p j α) ![even_coordinate_form (exists_fraction_of_adjoin_eq g 0), even_coordinate_form (exists_fraction_of_adjoin_eq g 1)]) =
          ![prime_power_residue_family p j 0, prime_power_residue_family p j 1] := by
        funext α
        fin_cases α
        exacts [hg.linear_map_of_spanning_kernel, hg.eval_even_forms_eq_residue_family]
      rw [row, observable_family_value, observable_family_value, sum_eq_pair_add_sum_erase, sum_eq_pair_add_sum_erase] at e
      exact e
    rw [h_loc_15161]
    exact valuation_sub_mul_lt_of_close n₁ (square_corner_bounds_symm_1 n₂)
  ·
    let τ : residue_coordinate_space := lie_representation_of_adjoint_generation _ even_embedding (finite_polynomial_system_estimate p j (a := 0) (b := 2) (c := 1) (d := 2) (by omega))
    have act : ∀ a : weighted_polynomial_submodule_of_lattice_pairs p j, prime_power_lift_condition_reindex τ (even_coordinate_form a) = fun ω => even_coordinate_form a ω + (a 0 + a 1) * prime_power_residue_family p j 2 ω :=
      fun a => by
        rw [even_coordinate_form_equivariant, paired_transvection_apply]
        funext ω
        simp only [prime_power_residue_family, even_coordinate_form, form_add_period, gram_form_smul]
        ring
    have h_loc_1077 := involution_span_difference_bound (j := j) h
    have h_loc_502 := congrArg (fun v : weighted_polynomial_submodule_of_lattice_pairs p j => v 0 + v 1) hg.log_height_ratio_le
    have k₂ := congrArg (fun v : weighted_polynomial_submodule_of_lattice_pairs p j => v 0 + v 1) hg.two
    generalize commuting_span_involution_bound j (6 : ZMod p) = valuation_extension_of_approximation at h_loc_502 h_loc_1077
    generalize commuting_span_involution_bound j (2 : ZMod p) = c2 at k₂ h_loc_1077
    simp at h_loc_502 k₂
    have S1 : exists_fraction_of_adjoin_eq g 1 0 + exists_fraction_of_adjoin_eq g 1 1 = 0 := h_loc_1077.mul_right_eq_zero.1 (by linear_combination h_loc_502 - k₂)
    have S0 : exists_fraction_of_adjoin_eq g 0 0 + exists_fraction_of_adjoin_eq g 0 1 = 1 := by linear_combination k₂ - c2 * S1
    have t₂ : prime_power_lift_condition_reindex τ (prime_power_residue_family p j 2) = prime_power_residue_family p j 2 := by rw [act]; funext; simp
    refine ⟨τ, by rw [act]; funext; simp, by rw [act]; funext; simp, t₂, ?_⟩
    have K : real_place_factor p (projective_residues p) (fun _ => l.toNNReal • witt_lift_matrix_condition W (prime_power_residue_family p j 2)) (6 : ZMod p) =
        prime_power_modulus_comparison p l • witt_lift_matrix_condition W (prime_power_residue_family p j 2) := by
      let B := fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) 2
      have top : B.top W = witt_lift_matrix_condition W (prime_power_residue_family p j 2) := (even_embedding_coordinate_form 1 2).top
      have := finite_modification_add_smul p ((projective_residues p).map (exists_intermediate_field_with_indep_generators p)) (fun _ => (0 : W.M.F))
        (exists_intermediate_field_with_indep_generators p ((6 : ZMod p) : OnePoint (ZMod p))) B.adj_100 (fun _ _ => (box_cone_of_compatible_pair B.adj_100).zero)
        (fun _ => l.toNNReal)
      rw [finite_point_modification_zero, zero_box_add_1, Finset.sum_const, Finset.card_map, nsmul_eq_mul, top] at this
      simp only [zero_box_add_1] at this
      exact this
    have box := hx.scaled_pair_sum_of_lift h hG hE (projective_residues p) ind (fun _ => l.toNNReal • witt_lift_matrix_condition W (prime_power_residue_family p j 2))
      (fun _ _ => (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (bounded_parameter_set_of_loc mat_105.1)) (6 : ZMod p)
    rw [K] at box
    rw [binary_sum_comm (prime_power_modulus_comparison p l • _), ← box, smul_real_place_factor]
    exact congrArg (real_place_factor p (projective_residues p) · _) (funext (dense_residue_pair_comparison hx.equivariant_filtration_assignment_of_approx hy.equivariant_filtration_assignment_of_approx hx.le hy.le
      (uniform_pair_iff.2 ⟨hE, mat_105, ind⟩) (by rw [act, S0]; funext; simp)
      (by rw [act, S1]; funext; simp) t₂))
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures

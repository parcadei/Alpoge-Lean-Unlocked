module

public import P.MapAevalEqZeroOfKerLe_M67855
public import P.IndicatorTransformAtSix_M02152
public import P.TransferPairSumEqCardSmul_M69044

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l : ℝ}

theorem reduce_lift_eq (c : ZMod p) : admissible_ray_of_local_bounds p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have : c.val < p ^ (j + 1) := (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [admissible_ray_of_local_bounds, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem digit_zero_one : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  simpa [ZMod.val_one] using reduce_lift_eq (p := p) (j := j) 1
theorem reduce_finsupp_mod_prime_add (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (a + b) = reduce_finsupp_mod_prime a + reduce_finsupp_mod_prime b := Finsupp.ext fun l => residue_digit_zero_add (a l) (b l)
theorem reduce_finsupp_smul_1 (c : ZMod (p ^ (j + 1))) (a : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (c • a) = admissible_ray_of_local_bounds p 0 c • reduce_finsupp_mod_prime a :=
  Finsupp.ext fun l => residue_zero_mul c (a l)
theorem linear_independent_reduced_pair (g : fib_100 p j) {a b : ℕ} (h : a ≠ b) : LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g a), reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g b)] := by
  obtain ⟨c, -, hc, -⟩ := exists_surjective_reduction_mod_prime (p := p) (n := j)
  have := (linear_independent_single_pair (p := p) h).map' (c g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext i
  fin_cases i <;> simp [← hc, reduce_lie_equation]
theorem reduce_fiber_coordinate_ne_zero (g : fib_100 p j) (a : ℕ) : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g a) ≠ 0 := (linear_independent_reduced_pair g a.succ_ne_self.symm).ne_zero 0
omit [Fact p.Prime] in
theorem even_coordinate_pair_relation {g : fib_100 p j} {a b : ℕ} {x : weighted_polynomial_submodule_of_lattice_pairs p j} (h : x ∈ GermExpressionBound g {a, b}) :
    observable_relation (even_coordinate_form x) (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) (even_coordinate_form (exists_fraction_of_adjoin_eq g b))) := by
  rw [GermExpressionBound, Finset.coe_pair, Set.image_pair, Submodule.mem_span_pair] at h
  obtain ⟨c, c', rfl⟩ := h
  rw [even_coordinate_form, form_add_period, gram_form_smul, gram_form_smul]
  exact observable_relation_comp_1 (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) (even_coordinate_form (exists_fraction_of_adjoin_eq g b))) fun y => c * y.1 + c' * y.2

abbrev commuting_span_involution_bound (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def prime_power_matrix (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, commuting_span_involution_bound j (6 : ZMod p); 1, commuting_span_involution_bound j (2 : ZMod p)]
theorem involution_span_difference_bound (h : HomogeneousEliminationData p η l) : IsUnit (commuting_span_involution_bound j (6 : ZMod p) - commuting_span_involution_bound j (2 : ZMod p)) := by
  rw [is_unit_iff_reduction_ne_zero]
  intro e
  have := residue_digit_zero_add (commuting_span_involution_bound j (6 : ZMod p) - commuting_span_involution_bound j (2 : ZMod p)) (commuting_span_involution_bound j (2 : ZMod p))
  rw [e, sub_add_cancel, reduce_lift_eq, reduce_lift_eq] at this
  exact four_ne_zero_1 h (by linear_combination this)
theorem prime_power_matrix_is_unit (h : HomogeneousEliminationData p η l) : IsUnit (prime_power_matrix p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, prime_power_matrix, Matrix.det_fin_two_of]
  simpa using (involution_span_difference_bound h).neg

structure Base (g : fib_100 p j) : Prop where
  log_height_ratio_le : exists_fraction_of_adjoin_eq g 0 + commuting_span_involution_bound j (6 : ZMod p) • exists_fraction_of_adjoin_eq g 1 = lie_preservation_equations 0
  two : exists_fraction_of_adjoin_eq g 0 + commuting_span_involution_bound j (2 : ZMod p) • exists_fraction_of_adjoin_eq g 1 = lie_preservation_equations 1
  sp : GermExpressionBound g {0, 1} = GermExpressionBound 1 {0, 1}

theorem algebraic_dependence_over_adjoin (h : HomogeneousEliminationData p η l) : ∃ g : fib_100 p j, Base g := by
  obtain ⟨k, hk⟩ := linear_independent_of_local_matrix (p := p) (n := j)
    ![lie_preservation_equations 0 + commuting_span_involution_bound j (6 : ZMod p) • lie_preservation_equations 1, lie_preservation_equations 0 + commuting_span_involution_bound j (2 : ZMod p) • lie_preservation_equations 1] (by
      have : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : finite_coordinate_space p) + (6 : ZMod p) • Finsupp.single 1 1,
          Finsupp.single 0 1 + (2 : ZMod p) • Finsupp.single 1 1] := by
        rw [LinearIndependent.pair_iff]
        intro s t e
        have e₀ : s + t = 0 := by simpa using DFunLike.congr_fun e 0
        have e₁ : s * 6 + t * 2 = 0 := by simpa using DFunLike.congr_fun e 1
        have : s = 0 := (mul_eq_zero.1 (by linear_combination e₁ - 2 * e₀ : 4 * s = 0)).resolve_left (four_ne_zero_1 h)
        exact ⟨this, by simpa [this] using e₀⟩
      convert this using 1
      funext i
      fin_cases i <;> simp only [reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, reduce_lie_equation, reduce_lift_eq, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]) Fin.valEmbedding
  have log_height_ratio_le : exists_fraction_of_adjoin_eq k⁻¹ 0 + commuting_span_involution_bound j (6 : ZMod p) • exists_fraction_of_adjoin_eq k⁻¹ 1 = lie_preservation_equations 0 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 0).symm
  have two : exists_fraction_of_adjoin_eq k⁻¹ 0 + commuting_span_involution_bound j (2 : ZMod p) • exists_fraction_of_adjoin_eq k⁻¹ 1 = lie_preservation_equations 1 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 1).symm
  refine ⟨k⁻¹, log_height_ratio_le, two, germ_span_eq_of_mutual_mem ?_ ?_⟩
  · obtain ⟨u, hu⟩ := involution_span_difference_bound (j := j) h
    have m₁ : exists_fraction_of_adjoin_eq k⁻¹ 1 ∈ GermExpressionBound (1 : fib_100 p j) {0, 1} := by
      have : exists_fraction_of_adjoin_eq k⁻¹ 1 = (u⁻¹ : (ZMod (p ^ (j + 1)))ˣ).1 • (lie_preservation_equations 0 - lie_preservation_equations 1) := by
        rw [← log_height_ratio_le, ← two, add_sub_add_left_eq_sub, ← sub_smul, ← hu, smul_smul, Units.inv_mul, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (exists_finite_eval_expansion 1 (l := 0) (by simp)) (exists_finite_eval_expansion 1 (l := 1) (by simp)))
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨eq_sub_of_add_eq log_height_ratio_le ▸ sub_mem (exists_finite_eval_expansion 1 (l := 0) (by simp)) (Submodule.smul_mem _ _ m₁), m₁⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨show lie_preservation_equations 0 ∈ _ from log_height_ratio_le ▸ add_mem (exists_finite_eval_expansion _ (by simp)) (Submodule.smul_mem _ _ (exists_finite_eval_expansion _ (by simp))),
      show lie_preservation_equations 1 ∈ _ from two ▸ add_mem (exists_finite_eval_expansion _ (by simp)) (Submodule.smul_mem _ _ (exists_finite_eval_expansion _ (by simp)))⟩

namespace Base
variable {g : fib_100 p j} (hg : Base g)
include hg
theorem even_form_six_identity : prime_power_residue_family p j 0 = fun ω => even_coordinate_form (exists_fraction_of_adjoin_eq g 0) ω + commuting_span_involution_bound j (6 : ZMod p) * even_coordinate_form (exists_fraction_of_adjoin_eq g 1) ω := by
  rw [prime_power_residue_family, ← hg.log_height_ratio_le, even_coordinate_form, form_add_period, gram_form_smul]
theorem even_form_two_identity : prime_power_residue_family p j 1 = fun ω => even_coordinate_form (exists_fraction_of_adjoin_eq g 0) ω + commuting_span_involution_bound j (2 : ZMod p) * even_coordinate_form (exists_fraction_of_adjoin_eq g 1) ω := by
  rw [prime_power_residue_family, ← hg.two, even_coordinate_form, form_add_period, gram_form_smul]
theorem linear_map_of_spanning_kernel : polynomial_expression_bound_map_of_monomials (prime_power_matrix p j 0) ![even_coordinate_form (exists_fraction_of_adjoin_eq g 0), even_coordinate_form (exists_fraction_of_adjoin_eq g 1)] = prime_power_residue_family p j 0 := by
  rw [hg.even_form_six_identity]; funext ω; simp [polynomial_expression_bound_map_of_monomials, prime_power_matrix]
theorem eval_even_forms_eq_residue_family : polynomial_expression_bound_map_of_monomials (prime_power_matrix p j 1) ![even_coordinate_form (exists_fraction_of_adjoin_eq g 0), even_coordinate_form (exists_fraction_of_adjoin_eq g 1)] = prime_power_residue_family p j 1 := by
  rw [hg.even_form_two_identity]; funext ω; simp [polynomial_expression_bound_map_of_monomials, prime_power_matrix]
theorem smooth_curve_pair_function : observable_relation (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) (relation_term_family p j 0 1) := fun a b e =>
  Prod.ext (even_coordinate_pair_relation (g := 1) (hg.sp ▸ exists_finite_eval_expansion g (by simp)) a b e) (even_coordinate_pair_relation (g := 1) (hg.sp ▸ exists_finite_eval_expansion g (by simp)) a b e)
theorem reduction_at_six_eq_single : projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  rw [← reduce_lie_equation (j := j), ← hg.log_height_ratio_le, reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, reduce_lift_eq]; rfl
theorem reduce_mod_prime_eq_single : projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  rw [← reduce_lie_equation (j := j), ← hg.two, reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, reduce_lift_eq]; rfl
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem uniformization_swap_trace {a : characteristic_locus → Γ} {b : characteristic_locus → Δ} {c : characteristic_locus → Θ} (h : siegel_uniformization_1 (exi_114 (exi_114 a b) c)) : siegel_uniformization_1 (exi_114 b (exi_114 a c)) :=
  uniform_comp_bijective h (f := fun x => (x.1.2, x.1.1, x.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => ((x.2.1, x.1), x.2.2), fun _ => rfl, fun _ => rfl⟩)

theorem dense_action_trace_bound [W.IsDense] [AddCommGroup Γ] {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • witt_lift_matrix_condition W E) {L A : characteristic_locus → Γ} {Y : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 (exi_114 L Y) A)) {y : W.M.F}
    (hN : mem_polar_cone_1 y) (hy : bou_100 Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • witt_lift_matrix_condition W A = (y ⊞₂ x L) ⊞₂ ϱ • witt_lift_matrix_condition W A := by
  obtain ⟨-, u, i⟩ := uniform_pair_iff.1 (uniformization_swap_trace h)
  obtain ⟨h_loc_24651, eval_det_mul_det_mem, -⟩ := uniform_pair_iff.1 u
  have transformed_component : bou_100 (exi_114 L A) (ϱ • witt_lift_matrix_condition W A) := ((box_cone_and_is_closed_of_bounded_parameters A).1.smul ϱ _ (bounded_parameter_set_of_loc eval_det_mul_det_mem.1)).mono (coordinate_pair_relation L A)
  rw [← (indep_dist_and_assoc i hN hy ((hx.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_add_left u)).1).mono
      (observable_relation_comp_1 (exi_114 L A) fun x => x.1 + x.2)) transformed_component).2,
    ← (indep_dist_and_assoc i hN hy ((hx.exists_base_coordinates_of_galois_stable_line h_loc_24651).mono (observable_relation_prime_power_zero_one L A)) transformed_component).2, hle L A u]
end Shift

variable {D : CommonMeasureFamily W} {G : ReductionCompatible W j}
structure FixedPairDecomposition (O : PrimeLinearModel D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : bou_100 (relation_term_family p j 0 1) u
  lift_single_coordinate_1 : fiber_weight_condition_1 G 1 (finite_prime_weights {0, 1} c) u
  transfer_invariant_valuation_predicate : O.transfer_invariant_valuation_predicate u = c • (O.G' (lie_preservation_equations 0) ⊞₂ O.G' (lie_preservation_equations 1)) ⊞₂ (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  mab_100 : SquareCornerBounds (prime_coordinate W j) u (coefficient_bound_of_algebraic_independence D η l j c a (prime_power_residue_family p j 0) ⊞₂ coefficient_bound_of_algebraic_independence D η l j c a' (prime_power_residue_family p j 1))
  shift : ∃ τ : residue_coordinate_space, prime_power_lift_condition_reindex τ (prime_power_residue_family p j 0) = (fun ω => prime_power_residue_family p j 0 ω + prime_power_residue_family p j 2 ω) ∧
    prime_power_lift_condition_reindex τ (prime_power_residue_family p j 1) = (fun ω => prime_power_residue_family p j 1 ω + prime_power_residue_family p j 2 ω) ∧ prime_power_lift_condition_reindex τ (prime_power_residue_family p j 2) = prime_power_residue_family p j 2 ∧
    τ • (c • witt_lift_matrix_condition W (prime_power_residue_family p j 2) ⊞₂ u) = c • witt_lift_matrix_condition W (prime_power_residue_family p j 2) ⊞₂ u

theorem uniform_observable_of_uniform_pair : siegel_uniformization_1 (exi_114 (relation_term_family p j 0 1) (prime_power_residue_family p j 2)) :=
  ((general_position_of_ne_1 zero_ne_one).exi_114 (prime_power_residues_general_position 2) (by simp [prime_index_block, log_index_eq_iff])).eventually_norm_sub_fderiv_le_second_variable

variable [W.IsDense] (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
include h hG
theorem transfer_pair_reduction (g : fib_100 p j) {a b : ℕ} (hab : a ≠ b) : O.G' (exists_fraction_of_adjoin_eq g a) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g b) = O.transfer_invariant_valuation_predicate (fiber_reduction_term G g {a, b}) := by
  rw [fiber_reduction_term, sum_pair_eq_binary_sum hab]
  exact (fiber_map_dist_and_add h hG O.T (mem_fiber_of_witness ((O.exists_successor_lift h hG).lift_single_coordinate_1 h hG g a))
    (mem_fiber_of_witness ((O.exists_successor_lift h hG).lift_single_coordinate_1 h hG g b))).2.1.symm

variable {O}
theorem has_100 {h_arg_3299 h_arg_7021 : ℝ → ℝ≥0} (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) {S : Set ℝ} (hS : MeasurableSet S) {x : ReductionCompatible W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : fib_100 p j} (hg : Base g) :
    FixedPairDecomposition O (prime_power_modulus_comparison p l) (S.indicator h_arg_3299) (S.indicator h_arg_7021) (real_place_factor p (projective_residues p)
      (scaled_pair_sum x (fun E => l.toNNReal • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) (6 : ZMod p)) := by
  have hE := uniformization_reindex_1 g zero_ne_one
  have ny := equivariant_filtration_smul_1 (O.exists_successor_lift h hG).equivariant_filtration_assignment_of_approx l.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), bou_100 (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)))
      (scaled_pair_sum x (fun E => l.toNNReal • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) v) := fun v =>
    (joint_parameter_comparison hx.equivariant_filtration_assignment_of_approx.eqv ny.eqv (uniformization_projective_transform hE v).1).mono (uniformization_projective_transform hE v).2.1
  refine ⟨((closed_fiber_cone_of_bounded _).fib _ _ _ fun v _ => fix v).mono hg.smooth_curve_pair_function, transfer_condition_of_germ_eq h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := fiber_weight_condition_1.exi_113 h hG (projective_residues p) (fun v _ => (hx.transfer_invariant_coordinate_pair h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [pair_weight_eq_add_single zero_ne_one, prime_power_modulus_comparison, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.transfer_pair_sum_eq_card_smul h hG, hb.has_100 _ _ _ _ (linear_independent_reduced_pair g zero_ne_one) S hS, hg.reduction_at_six_eq_single, hg.reduce_mod_prime_eq_single,
      transfer_pair_reduction O h hG g zero_ne_one, fiber_reduction_congr h hG g 1 _ _ hg.sp, ← transfer_pair_reduction O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.residue_measure_average_identity h hG hE (projective_residues p) (card_residue_set_eq_three h).ge (six_not_mem_projective_residues h)).1
    have n₂ := chart_ratio_unit_and_transition D (by linarith [h.meromorphic_data]) hE (prime_power_matrix_is_unit h)
      (measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := prime_power_modulus_comparison p l) (hb.hp.ind_100 hS))
      (measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := prime_power_modulus_comparison p l) (hb.hm.ind_100 hS))
    have e := (observable_eq_range_character_sum (W := W) (siegel_uniformization_pair hE) _ (prime_power_matrix_is_unit h)).1
    rw [observable_family_value, observable_family_value, sum_eq_pair_add_sum_erase, sum_eq_pair_add_sum_erase, hg.linear_map_of_spanning_kernel, hg.eval_even_forms_eq_residue_family] at e
    rw [hb.inp_100 D h hS _ hE, observable_family_value, sum_eq_pair_add_sum_erase] at n₁
    rw [hg.linear_map_of_spanning_kernel, hg.eval_even_forms_eq_residue_family] at n₂
    simp only [prime_power_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, digit_zero_one, reduce_lift_eq] at n₂
    rw [prime_coordinate, e]
    exact valuation_sub_mul_lt_of_close n₁ (square_corner_bounds_symm_1 n₂)
  · obtain ⟨-, eval_det_mul_det_mem, iA⟩ := uniform_pair_iff.1 (uniform_observable_of_uniform_pair (p := p) (j := j))
    have i := iA.mono hg.smooth_curve_pair_function fun _ _ e => e
    have u₃ := uniform_pair_iff.2 ⟨hE, eval_det_mul_det_mem, i⟩
    obtain ⟨h_loc_6993, -, iX⟩ := uniform_pair_iff.1 (u₃.comp (uniform_fibers_of_equiv (Equiv.prodAssoc _ _ _)) :
      siegel_uniformization_1 (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) (prime_power_residue_family p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := exists_reindex_of_indep h_loc_6993 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, even_coordinate_form (exists_fraction_of_adjoin_eq g 0) (τ.1.symm ω) = even_coordinate_form (exists_fraction_of_adjoin_eq g 0) ω + prime_power_residue_family p j 2 ω := congrFun t₁
    have rin_100 : ∀ ω, even_coordinate_form (exists_fraction_of_adjoin_eq g 1) (τ.1.symm ω) = even_coordinate_form (exists_fraction_of_adjoin_eq g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have is_term_binary_apply : prime_power_lift_condition_reindex τ (prime_power_residue_family p j 2) = prime_power_residue_family p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, is_term_binary_apply, ?_⟩
    · rw [hg.even_form_six_identity]; funext ω; simp only [Function.comp_apply, tX, rin_100]; ring
    · rw [hg.even_form_two_identity]; funext ω; simp only [Function.comp_apply, tX, rin_100]; ring
    rw [binary_sum_comm, prime_power_modulus_comparison, ← real_place_factor_shift eval_det_mul_det_mem i.symm _ _ fun v _ => fix v]
    refine (closed_fiber_cone_fixed_points {τ}).fib _ _ _ (fun v wed_100 _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 wed_100
    obtain ⟨h_loc_24651, fL, -⟩ := uniformization_projective_transform hE (s : OnePoint (ZMod p))
    obtain ⟨h_arg_525, h_arg_4556, -⟩ := uniform_pair_iff.1 h_loc_24651
    have h_loc_24011 : prime_power_lift_condition_reindex τ (projective_linear_combination (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) (s : OnePoint (ZMod p))) =
        fun ω => projective_linear_combination (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) (s : OnePoint (ZMod p)) ω + prime_power_residue_family p j 2 ω := by
      funext ω; simp only [projective_linear_combination, Function.comp_apply, tX, rin_100]; ring
    rw [e, Function.Embedding.coeFn_mk, scaled_pair_sum, smul_box_add, smul_box_add, hx.equivariant_filtration_assignment_of_approx.eqv τ _ h_arg_525, ny.eqv τ _ h_arg_4556, smul_comm, smul_local_observable τ eval_det_mul_det_mem.1,
      is_term_binary_apply, h_loc_24011, show prime_power_lift_condition_reindex τ (projective_cases (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) (s : OnePoint (ZMod p))) = _ from funext rin_100,
      binary_sum_comm (x _), binary_sum_comm (x _)]
    exact dense_action_trace_bound hx.equivariant_filtration_assignment_of_approx.eqv hx.le (uniform_pair_iff.2 ⟨h_loc_24651, eval_det_mul_det_mem, i.mono fL fun _ _ e => e⟩) (ny.preserved_under_nonneg_shift _ h_arg_4556)
      (ny.eqv.exists_base_coordinates_of_galois_stable_line h_arg_4556)

end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures

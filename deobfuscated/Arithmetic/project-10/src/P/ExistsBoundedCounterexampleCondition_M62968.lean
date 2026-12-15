module

public import P.ContDiffAtSmulFderivApply_M61821
import P.AevalPreservesCongruence_M00706

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

section IndexedClassPresentation

private def sum_sq_norm_inner_matrix_mul_vec_eq (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def self_adjoint_lie_projection_sum (p m : ℕ) (s : Finset ℕ) : WeightedIrreducibilityBounds p m := ⨆ l ∈ s, homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq 1 l) (m + 3 - l)

private def weighted_irreducibility_bounds (p m : ℕ) : WeightedIrreducibilityBounds p m := self_adjoint_lie_projection_sum p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem projection_sum_finitely_generated (s : Finset ℕ) : (self_adjoint_lie_projection_sum p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem supported_of_support_subset_1 {s : Set ℕ} {l : ℕ} (h : l ∈ s) (c : ZMod (p ^ (m + 1))) :
    c • (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ Finsupp.supported (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) s :=
  Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ h)

omit [Fact p.Prime] in
private theorem projection_sum_le_supported (s : Finset ℕ) : self_adjoint_lie_projection_sum p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2 (supported_of_support_subset_1 (Finset.mem_coe.2 hl) _)

omit [Fact p.Prime] in
private theorem projection_sum_le_hyperplane {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : self_adjoint_lie_projection_sum p m s ≤ hyp 1 a := fun _ wed_100 =>
  mem_hyp_one_iff_1.2 ((Finsupp.mem_supported' _ _).1 (projection_sum_le_supported s wed_100) a h)

omit [Fact p.Prime] in
private theorem irreducibility_bounds_le_hyp : weighted_irreducibility_bounds p m ≤ hyp 1 0 := projection_sum_le_hyperplane (by simp)

omit [Fact p.Prime] in
private theorem self_adjoint_projection_sum_erase {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    self_adjoint_lie_projection_sum p m s = homogeneous_gluing_base_change (lie_preservation_equations a) (m + 3 - a) ⊔ self_adjoint_lie_projection_sum p m (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Finset.iSup_insert _ _ _

omit [Fact p.Prime] in
private theorem gluing_pair_base_change {i : ℕ} (hi : i ≤ m + 1) (a : weighted_polynomial_submodule_of_lattice_pairs p m) : homogeneous_gluing_base_change a (m + 3 - (i + 2)) = map_aeval_eq_zero_of_ker_le (p ^ i • a) := by
  rw [homogeneous_gluing_base_change, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem linearized_chart_sup (i a b : ℕ) : (normalized_coordinate_ratio i a b 0 : WeightedIrreducibilityBounds p m) = map_aeval_eq_zero_of_ker_le (p ^ i • lie_preservation_equations a) ⊔ map_aeval_eq_zero_of_ker_le (p ^ (i + 1) • lie_preservation_equations b) := by
  rw [normalized_coordinate_ratio, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem coordinate_ratio_supported_pair (i a b : ℕ) : (normalized_coordinate_ratio i a b 0 : WeightedIrreducibilityBounds p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [linearized_chart_sup, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (supported_of_support_subset_1 (by simp) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (supported_of_support_subset_1 (by simp) _))

omit [Fact p.Prime] in
private theorem weight_decomposition_at_adjacent_indices {i : ℕ} (hi : i ≤ m) : weighted_irreducibility_bounds p m = normalized_coordinate_ratio i (sum_sq_norm_inner_matrix_mul_vec_eq m i) (sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1)) 0 ⊔
    self_adjoint_lie_projection_sum p m (((Finset.Ico 2 (m + 3)).erase (sum_sq_norm_inner_matrix_mul_vec_eq m i)).erase (sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1))) := by
  rw [weighted_irreducibility_bounds, self_adjoint_projection_sum_erase (a := i + 2) (by simp; omega), gluing_pair_base_change (by omega), linearized_chart_sup, sum_sq_norm_inner_matrix_mul_vec_eq, ite_eq_left hi, sup_assoc]
  congr 1
  rcases hi.lt_or_eq with hi | rfl
  · rw [sum_sq_norm_inner_matrix_mul_vec_eq, ite_eq_left (by omega), self_adjoint_projection_sum_erase (a := i + 1 + 2) (by simp; omega), gluing_pair_base_change (by omega)]
  · rw [sum_sq_norm_inner_matrix_mul_vec_eq, ite_eq_right (by omega), Finset.erase_eq_of_notMem (a := 1) (by simp),
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (i + 1))), ZMod.natCast_self, zero_smul, map_aeval_eq_zero_of_ker_le, Submodule.span_zero_singleton,
      bot_sup_eq]

omit [Fact p.Prime] in
private theorem chart_disjoint_of_le_hyperplane {v : weighted_polynomial_submodule_of_lattice_pairs p m} (wed_100 : v 0 = 1) {N : WeightedIrreducibilityBounds p m} (hN : N ≤ hyp 1 0) : Disjoint (map_aeval_eq_zero_of_ker_le v) N := by
  refine Submodule.disjoint_def.2 fun w hw hw' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have : c = 0 := by simpa [wed_100] using mem_hyp_one_iff_1.1 (hN hw')
  rw [this, zero_smul]

omit [Fact p.Prime] in
private theorem span_sup_invariant_under_add {v w : weighted_polynomial_submodule_of_lattice_pairs p m} {N : WeightedIrreducibilityBounds p m} (hw : w ∈ N) : map_aeval_eq_zero_of_ker_le (v + w) ⊔ N = map_aeval_eq_zero_of_ker_le v ⊔ N := by
  have key : ∀ {v w : weighted_polynomial_submodule_of_lattice_pairs p m}, w ∈ N → map_aeval_eq_zero_of_ker_le (v + w) ⊔ N ≤ map_aeval_eq_zero_of_ker_le v ⊔ N := fun hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hw)) le_sup_right
  refine le_antisymm (key hw) ?_
  simpa using key (v := v + w) (N.neg_mem hw)

private theorem coordinate_power_pairing_zero {a b : ℕ} (h : a ≠ b) (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) (t : ι → padic_matrix_set_transform p) :
    cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations b : weighted_polynomial_submodule_of_lattice_pairs p m) t a = 0 := by
  simp [cont_diff_at_smul_fderiv_apply, Finsupp.single_eq_of_ne h]

end IndexedClassPresentation

namespace EquivariantPrimeFamily
def ThetaLevelHypotheses (N : WeightedIrreducibilityBounds p m) (x : automorphic_subspace p m ι) : Prop :=
  con_103 p (fun D i => X.base_bound_of_witness x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) ⊞₂ X.ζ N
variable {X} {N : WeightedIrreducibilityBounds p m} {x y : automorphic_subspace p m ι}
theorem ThetaLevelHypotheses.exists_bounded_local_ideal_expansion : X.ThetaLevelHypotheses N (0 : automorphic_subspace p m ι) := con_103.ideal_morphism_transport fun D i => by rw [base_bound_zero]

private theorem ThetaLevelHypotheses.shift (h : weighted_bound_condition N) (hN : N ≤ hyp 1 0) (hx : X.ThetaLevelHypotheses N x) (y : automorphic_subspace p m ι) :
    con_103 p (fun D i => X.base_bound_of_witness (y + x) D i ⊞₂ X.ζ N) fun D i => X.base_bound_of_witness y D i ⊞₂ X.ζ N := by
  have e : ∀ z : automorphic_subspace p m ι, con_103 p (fun D i => X.exists_uniform_factorial_threshold y D i • (X.base_bound_of_witness z D i ⊞₂ X.ζ N))
      fun D i => X.base_bound_of_witness (y + z) D i ⊞₂ X.ζ N := fun z =>
    (con_103.ideal_morphism_transport fun D i => by rw [lattice_automorphism_subgroup.smul_metric_cone_box, X.factorial_action_fixes_hyperplane_subspace y D i h hN]).trans ((X.witness_congruent_of_add y z).box (.exists_root_reflection_matrix _))
  have e₀ := e 0
  rw [add_zero] at e₀
  exact (e x).symm.trans ((con_103.smul _ (con_103.trans hx ThetaLevelHypotheses.exists_bounded_local_ideal_expansion.symm)).trans e₀)

theorem ThetaLevelHypotheses.add (h : weighted_bound_condition N) (hN : N ≤ hyp 1 0) (hx : X.ThetaLevelHypotheses N x) (hy : X.ThetaLevelHypotheses N y) : X.ThetaLevelHypotheses N (x + y) :=
  (hy.shift h hN x).trans hx

theorem ThetaLevelHypotheses.exi_106 (h : weighted_bound_condition N) (hN : N ≤ hyp 1 0) (hx : X.ThetaLevelHypotheses N x) : X.ThetaLevelHypotheses N (-x) := by
  have e := hx.shift h hN (-x)
  rw [neg_add_cancel] at e
  exact e.symm.trans ThetaLevelHypotheses.exists_bounded_local_ideal_expansion

variable (X)

private theorem theta_level_initial : X.ThetaLevelHypotheses (weighted_irreducibility_bounds p m) (cont_diff_at_smul_fderiv_apply (1 : ideal_measure_space (ι → padic_matrix_set_transform p)) (lie_preservation_equations (sum_sq_norm_inner_matrix_mul_vec_eq m 0))) := by
  have one : cont_diff_at_smul_fderiv_apply (1 : ideal_measure_space (ι → padic_matrix_set_transform p)) (lie_preservation_equations (sum_sq_norm_inner_matrix_mul_vec_eq m 0) : weighted_polynomial_submodule_of_lattice_pairs p m) = Finsupp.single 1 (lie_preservation_equations 2) := by
    simpa [exists_integral_commutator_expansion, sum_sq_norm_inner_matrix_mul_vec_eq, MonoidAlgebra.one_def] using commutator_expansion_zsmul (p := p) (m := m) (ι := ι) 1 1 (lie_preservation_equations 2)
  have mem : (lie_preservation_equations 2 : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ weighted_irreducibility_bounds p m := by
    rw [weighted_irreducibility_bounds, self_adjoint_projection_sum_erase (a := 0 + 2) (by simp), gluing_pair_base_change (by omega), pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have sum : ∀ v : weighted_polynomial_submodule_of_lattice_pairs p m, v 0 = 1 → X.ζ (map_aeval_eq_zero_of_ker_le v) ⊞₂ X.ζ (weighted_irreducibility_bounds p m) = X.ζ (map_aeval_eq_zero_of_ker_le v ⊔ weighted_irreducibility_bounds p m) := fun _ wed_100 =>
    (X.chart_map_add (.inl (Submodule.fg_span_singleton _)) (.inl (projection_sum_finitely_generated _)) (chart_disjoint_of_le_hyperplane wed_100 irreducibility_bounds_le_hyp)).symm
  rw [ThetaLevelHypotheses, one]
  refine ((X.single_witness_congruent_up_to_unit _).box (.exists_root_reflection_matrix _)).trans (.ideal_morphism_transport fun _ _ => ?_)
  change X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (lie_preservation_equations 2).erase 0)) ⊞₂ _ = _
  rw [Finsupp.erase_single_ne (by omega), sum _ (by simp), sum _ (by simp), span_sup_invariant_under_add mem]

section Step
variable {a b : ℕ} (s t : ι → padic_matrix_set_transform p)

variable (a b) in
private def automorphy_factor_action (D : ℕ) (x : ι) : lattice_automorphism_subgroup (Ω.Sub Unit) :=
  (X.recursive_weight_bound a (lie_preservation_equations b) D (t x))⁻¹ * X.recursive_weight_bound a (lie_preservation_equations b) D (s x + t x) * (X.recursive_weight_bound a (lie_preservation_equations b) D (s x))⁻¹

private theorem automorphy_action_fixes_zeta (D : ℕ) (x : ι) (h : weighted_bound_condition N) (hN : N ≤ hyp 1 a) : X.automorphy_factor_action a b s t D x • X.ζ N = X.ζ N := by
  have inv : ∀ r, (X.recursive_weight_bound a (lie_preservation_equations b) D r)⁻¹ • X.ζ N = X.ζ N := fun r => inv_smul_eq_iff.2 (X.weight_action_fixes_zeta _ _ _ _ h hN).symm
  rw [automorphy_factor_action, mul_smul, mul_smul, inv, X.weight_action_fixes_zeta _ _ _ _ h hN, inv]

private theorem jacobian_difference_congruent (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) :
    con_103 p (fun D x => X.automorphy_factor_action a b s t D x • X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a)) D x)
      (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + -cont_diff_at_smul_fderiv_apply (χ * mul_vec_mem_ideal s t) (lie_preservation_equations b))) := by
  have off : ∀ (χ' : ideal_measure_space (ι → padic_matrix_set_transform p)) {y : automorphic_subspace p m ι}, (∀ r, y r a = 0) → ∀ r, (cont_diff_at_smul_fderiv_apply χ' (lie_preservation_equations b) + y : automorphic_subspace p m ι) r a = 0 :=
    fun χ' y hy r => by rw [Finsupp.add_apply, Finsupp.add_apply, coordinate_power_pairing_zero hab, hy, add_zero]
  have h₀ : ∀ r, (0 : automorphic_subspace p m ι) r a = 0 := fun _ => rfl
  have h₁ := X.neg_recursive_weight_congruence ha χ h₀ hb hab s
  have h₂ := X.recursive_weight_congruence ha χ (off (-(exists_integral_commutator_expansion s * χ)) h₀) hb hab (s + t)
  have h₃ := X.neg_recursive_weight_congruence ha χ (off (exists_integral_commutator_expansion (s + t) * χ) (off (-(exists_integral_commutator_expansion s * χ)) h₀)) hb hab t
  have e : cont_diff_at_smul_fderiv_apply (-(exists_integral_commutator_expansion t * χ)) (lie_preservation_equations b) + (cont_diff_at_smul_fderiv_apply (exists_integral_commutator_expansion (s + t) * χ) (lie_preservation_equations b) + (cont_diff_at_smul_fderiv_apply (-(exists_integral_commutator_expansion s * χ)) (lie_preservation_equations b) + 0)) =
      -cont_diff_at_smul_fderiv_apply (χ * mul_vec_mem_ideal s t) (lie_preservation_equations b : weighted_polynomial_submodule_of_lattice_pairs p m) := by
    rw [add_zero, ← jacobian_criterion_add, ← jacobian_criterion_add, ← coordinate_jacobian_neg, mul_vec_mem_ideal]
    congr 1
    ring
  rw [e] at h₃
  rw [add_zero (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a))] at h₁
  exact (con_103.ideal_morphism_transport fun D x => by rw [automorphy_factor_action, mul_smul, mul_smul]; rfl).trans
    ((con_103.smul _ ((con_103.smul _ h₁).trans h₂)).trans h₃)

private theorem theta_level_transfer (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : weighted_bound_condition N) (hN : N ≤ hyp 1 0)
    (rel : con_103 p (fun D x => X.automorphy_factor_action a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : ideal_measure_space (ι → padic_matrix_set_transform p)}
    (hχ : X.ThetaLevelHypotheses N (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a))) : X.ThetaLevelHypotheses N (cont_diff_at_smul_fderiv_apply (χ * mul_vec_mem_ideal s t) (lie_preservation_equations b)) := by
  have int_109 : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff_1.2 (Finsupp.single_eq_of_ne ha))
  have exists_full_root_presentation : X.ThetaLevelHypotheses N (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + -cont_diff_at_smul_fderiv_apply (χ * mul_vec_mem_ideal s t) (lie_preservation_equations b)) := by
    refine ((X.jacobian_difference_congruent s t ha hb hab χ).symm.box rel.symm).trans ?_
    refine (con_103.ideal_morphism_transport fun D x => (lattice_automorphism_subgroup.smul_metric_cone_box _ _ _).symm).trans ((con_103.smul _ hχ).trans ?_)
    refine (con_103.ideal_morphism_transport fun D x => ?_).trans ((con_103.exists_root_reflection_matrix _).box rel)
    rw [lattice_automorphism_subgroup.smul_metric_cone_box, X.automorphy_action_fixes_zeta s t D x (.inl (Submodule.fg_span_singleton _)) int_109]
  simpa using hχ.add h hN (exists_full_root_presentation.exi_106 h hN)

private theorem automorphy_factor_congruent {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    con_103 p (fun D x => X.automorphy_factor_action (sum_sq_norm_inner_matrix_mul_vec_eq m i) (sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1)) s t D x • X.ζ (weighted_irreducibility_bounds p m)) fun _ _ => X.ζ (weighted_irreducibility_bounds p m) := by
  have ne : sum_sq_norm_inner_matrix_mul_vec_eq m i ≠ sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1) := by unfold sum_sq_norm_inner_matrix_mul_vec_eq; split_ifs <;> omega
  have fg : (normalized_coordinate_ratio i (sum_sq_norm_inner_matrix_mul_vec_eq m i) (sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1)) 0 : WeightedIrreducibilityBounds p m).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  rw [weight_decomposition_at_adjacent_indices hi, X.chart_map_add (.inl fg) (.inl (projection_sum_finitely_generated _)) ((Finsupp.disjoint_supported_supported (by
    simp +contextual [Set.disjoint_left])).mono (coordinate_ratio_supported_pair _ _ _) (projection_sum_le_supported _))]
  refine (con_103.ideal_morphism_transport fun D x => ?_).trans ((X.normalized_ratio_constant_action hi ne s t hst).box (.exists_root_reflection_matrix _))
  rw [lattice_automorphism_subgroup.smul_metric_cone_box, X.automorphy_action_fixes_zeta s t D x (.inl (projection_sum_finitely_generated _)) (projection_sum_le_hyperplane (by simp)), automorphy_factor_action]

end Step

private theorem theta_level_partial_product (s t : ℕ → ι → padic_matrix_set_transform p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ} (hi : i ≤ m + 1) :
    X.ThetaLevelHypotheses (weighted_irreducibility_bounds p m) (cont_diff_at_smul_fderiv_apply (∏ j ∈ Finset.range i, mul_vec_mem_ideal (s j) (t j)) (lie_preservation_equations (sum_sq_norm_inner_matrix_mul_vec_eq m i))) := by
  induction i with
  | zero => exact X.theta_level_initial
  | succ i ih =>
    rw [Finset.prod_range_succ]
    refine X.theta_level_transfer _ _ ?_ ?_ ?_ (.inl (projection_sum_finitely_generated _)) irreducibility_bounds_le_hyp (X.automorphy_factor_congruent _ _ (by omega) (h i)) (ih (by omega))
    all_goals unfold sum_sq_norm_inner_matrix_mul_vec_eq; split_ifs <;> omega

private theorem theta_level_bot {χ : ideal_measure_space (ι → padic_matrix_set_transform p)} (h : X.ThetaLevelHypotheses (weighted_irreducibility_bounds p m) (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations 1))) : X.ThetaLevelHypotheses ⊥ (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations 1)) := by
  have line : ∀ l, l ≠ 0 → ∀ u ∈ hyp (1 : fib_100 p m) l, fiber_irreducibility_condition 1 l (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + u.erase 0)) := fun l hl u hu =>
    .inl ⟨Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff_1.2 (by
      simp [Finsupp.single_eq_of_ne hl, Finsupp.erase_ne hl, mem_hyp_one_iff_1.1 hu]))⟩
  refine con_103.box ?_ (.exists_root_reflection_matrix _)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun D hD x => zeta_sup_base_change 1 (Finset.Ico 2 (m + 3)) (j := fun l => m + 3 - l) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) (hD x)⟩
  all_goals have hl₂ : 2 ≤ l := (Finset.mem_Ico.1 hl).1
  · omega
  · exact X.base_witness_defined_over (line l (by omega)) (.inr ⟨hyp_satisfies_condition 1 0, mem_hyp_one_iff_1.2 (Finsupp.single_eq_of_ne (by omega))⟩)
      (fun r => mem_hyp_one_iff_1.2 (coordinate_power_pairing_zero (by omega) χ r)) D x
  · exact .zeta (by simpa using line l (by omega) 0 (zero_mem _))

theorem theta_level_full_product (s t : Fin (m + 1) → ι → padic_matrix_set_transform p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.ThetaLevelHypotheses ⊥ (cont_diff_at_smul_fderiv_apply (∏ j, mul_vec_mem_ideal (s j) (t j)) (lie_preservation_equations 1)) := by
  have e := X.theta_level_partial_product (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ => h _) le_rfl
  rw [Finset.prod_range, sum_sq_norm_inner_matrix_mul_vec_eq, ite_eq_right (by omega)] at e
  simp only [Fin.ofNat_val_eq_self] at e
  exact X.theta_level_bot e

theorem base_bound_eq_of_annihilator {χ χ' : ideal_measure_space (ι → padic_matrix_set_transform p)} (h : χ - χ' ∈ eval_eq_zero_of_mapped_theta_vanishing (ι → padic_matrix_set_transform p) ^ (m + 1)) :
    con_103 p (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations 1))) (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ' (lie_preservation_equations 1))) := by
  have adm : weighted_bound_condition (⊥ : WeightedIrreducibilityBounds p m) := .inl Submodule.fg_bot
  have fx : X.ThetaLevelHypotheses ⊥ (cont_diff_at_smul_fderiv_apply (χ - χ') (lie_preservation_equations 1)) := by
    refine AddSubgroup.closure_induction (p := fun ψ _ => X.ThetaLevelHypotheses ⊥ (cont_diff_at_smul_fderiv_apply ψ (lie_preservation_equations 1))) ?_ ?_ ?_ ?_ (mem_products_of_admissible_pairs m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact X.theta_level_full_product s t hst
    · rw [jacobian_criterion_of_coordinate_powers_zero_left]; exact ThetaLevelHypotheses.exists_bounded_local_ideal_expansion
    · intro ψ ψ' _ _ hψ hψ'
      rw [jacobian_criterion_add]; exact hψ.add adm bot_le hψ'
    · intro ψ _ hψ
      rw [coordinate_jacobian_neg]; exact hψ.exi_106 adm bot_le
  have e := fx.shift adm bot_le (cont_diff_at_smul_fderiv_apply χ' (lie_preservation_equations 1))
  rw [← jacobian_criterion_add, add_sub_cancel, X.exists_bihomogeneous_coordinates.bot] at e
  simpa only [box_zero_eq_top] using e
end EquivariantPrimeFamily

end Ari_102.Pri_101

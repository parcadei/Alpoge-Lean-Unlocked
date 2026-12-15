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
private theorem projection_sum_le_supported (s : Finset ℕ) :
    self_adjoint_lie_projection_sum p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ hl))

omit [Fact p.Prime] in
private theorem projection_sum_le_hyperplane {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : self_adjoint_lie_projection_sum p m s ≤ hyp 1 a :=
  (projection_sum_le_supported s).trans fun _ wed_100 => mem_hyp_one_iff_1.2 ((Finsupp.mem_supported' _ _).1 wed_100 a h)

omit [Fact p.Prime] in
private theorem self_adjoint_projection_sum_erase {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    self_adjoint_lie_projection_sum p m s = homogeneous_gluing_base_change (lie_preservation_equations a) (m + 3 - a) ⊔ self_adjoint_lie_projection_sum p m (s.erase a) := by
  unfold self_adjoint_lie_projection_sum
  conv_lhs => rw [← Finset.insert_erase h]
  rw [Finset.iSup_insert]
  rfl

omit [Fact p.Prime] in
private theorem gluing_pair_base_change {i : ℕ} (hi : i ≤ m + 1) (a : weighted_polynomial_submodule_of_lattice_pairs p m) :
    homogeneous_gluing_base_change a (m + 3 - (i + 2)) = map_aeval_eq_zero_of_ker_le (p ^ i • a) := by
  rw [homogeneous_gluing_base_change, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem coordinate_ratio_supported_pair (i a b : ℕ) :
    (normalized_coordinate_ratio i a b 0 : WeightedIrreducibilityBounds p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [normalized_coordinate_ratio, _root_.zero_smul, add_zero]
  refine sup_le ?_ ?_ <;>
    exact (Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (Finsupp.single_mem_supported _ _ (by simp)) _)

omit [Fact p.Prime] in
private theorem weight_decomposition_at_adjacent_indices {i : ℕ} (hi : i ≤ m) : weighted_irreducibility_bounds p m = normalized_coordinate_ratio i (sum_sq_norm_inner_matrix_mul_vec_eq m i) (sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1)) 0 ⊔
    self_adjoint_lie_projection_sum p m (((Finset.Ico 2 (m + 3)).erase (sum_sq_norm_inner_matrix_mul_vec_eq m i)).erase (sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1))) := by
  have h0 : sum_sq_norm_inner_matrix_mul_vec_eq m i = i + 2 := by unfold sum_sq_norm_inner_matrix_mul_vec_eq; split <;> omega
  rw [weighted_irreducibility_bounds, h0, self_adjoint_projection_sum_erase (a := i + 2) (Finset.mem_Ico.2 ⟨by omega, by omega⟩),
    gluing_pair_base_change (i := i) (by omega), normalized_coordinate_ratio, _root_.zero_smul,
    add_zero, sup_assoc]
  congr 1
  rcases Nat.lt_or_ge i m with h | h
  · have h1 : sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1) = i + 3 := by unfold sum_sq_norm_inner_matrix_mul_vec_eq; split <;> omega
    rw [h1,
      self_adjoint_projection_sum_erase (a := i + 3) (Finset.mem_erase.2 ⟨by omega, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩),
      gluing_pair_base_change (i := i + 1) (by omega)]
  · have h1 : sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1) = 1 := by unfold sum_sq_norm_inner_matrix_mul_vec_eq; split <;> omega
    have e1 : (p ^ (i + 1) • lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) = 0 := by
      rw [show i + 1 = m + 1 by omega,     ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))),
        ZMod.natCast_self, _root_.zero_smul]
    have hs : ((Finset.Ico 2 (m + 3)).erase (i + 2)).erase 1 =
        (Finset.Ico 2 (m + 3)).erase (i    + 2) :=
      Finset.erase_eq_self.2 (by simp)
    rw [h1, e1, show map_aeval_eq_zero_of_ker_le (0 : weighted_polynomial_submodule_of_lattice_pairs p m) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl, bot_sup_eq,
      hs]

omit [Fact p.Prime] in
private theorem other_chart_le_hyperplane {v : weighted_polynomial_submodule_of_lattice_pairs p m} {c : ℕ} (h : v c = 0) : map_aeval_eq_zero_of_ker_le v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff_1.2 h)

omit [Fact p.Prime] in
private theorem chart_disjoint_of_le_hyperplane {v : weighted_polynomial_submodule_of_lattice_pairs p m} (wed_100 : v 0 = 1) {N : WeightedIrreducibilityBounds p m} (hN : N ≤ hyp 1 0) :
    Disjoint (map_aeval_eq_zero_of_ker_le v) N := by
  rw [Submodule.disjoint_def]
  intro w hw hw'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c = 0 := by simpa [wed_100] using mem_hyp_one_iff_1.1 (hN hw')
  rw [hc, _root_.zero_smul]

omit [Fact p.Prime] in
private theorem span_sup_invariant_under_add {v w : weighted_polynomial_submodule_of_lattice_pairs p m} {N : WeightedIrreducibilityBounds p m} (hw : w ∈ N) :
    map_aeval_eq_zero_of_ker_le (v + w) ⊔ N = map_aeval_eq_zero_of_ker_le v ⊔ N := by
  have key : ∀ {v w : weighted_polynomial_submodule_of_lattice_pairs p m}, w ∈ N → map_aeval_eq_zero_of_ker_le (v + w) ⊔ N ≤ map_aeval_eq_zero_of_ker_le v ⊔ N := fun {v w} hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self v) hw)) le_sup_right
  have k' := key (v := v + w) (neg_mem hw)
  rw [add_neg_cancel_right] at k'
  exact le_antisymm (key hw) k'

end IndexedClassPresentation

namespace EquivariantPrimeFamily
def ThetaLevelHypotheses (N : WeightedIrreducibilityBounds p m) (x : automorphic_subspace p m ι) : Prop :=
  con_103 p (fun D i => X.base_bound_of_witness x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) ⊞₂ X.ζ N
variable {X} {N : WeightedIrreducibilityBounds p m} {x y : automorphic_subspace p m ι}
theorem ThetaLevelHypotheses.exists_bounded_local_ideal_expansion : X.ThetaLevelHypotheses N (0 : automorphic_subspace p m ι) :=
  con_103.ideal_morphism_transport fun D i => by rw [X.base_bound_zero]

private theorem ThetaLevelHypotheses.shift (h : weighted_bound_condition N) (hN : N ≤ hyp 1 0) (hx : X.ThetaLevelHypotheses N x) (y : automorphic_subspace p m ι) :
    con_103 p (fun D i => X.base_bound_of_witness (y + x) D i ⊞₂ X.ζ N) fun D i => X.base_bound_of_witness y D i ⊞₂ X.ζ N := by
  have L : ∀ z, con_103 p (fun D i => X.exists_uniform_factorial_threshold y D i • (X.base_bound_of_witness z D i ⊞₂ X.ζ N))
      fun D i => X.base_bound_of_witness (y + z) D i ⊞₂ X.ζ N := fun z =>
    (con_103.ideal_morphism_transport fun D i => by rw [lattice_automorphism_subgroup.smul_metric_cone_box, X.factorial_action_fixes_hyperplane_subspace y D i h hN]).trans
      ((X.witness_congruent_of_add y z).box (con_103.exists_root_reflection_matrix fun _ _ => X.ζ N))
  unfold ThetaLevelHypotheses at hx
  refine (L x).symm.trans ((hx.smul (X.exists_uniform_factorial_threshold y)).trans ?_)
  simpa only [add_zero, X.base_bound_zero] using L 0

theorem ThetaLevelHypotheses.add (h : weighted_bound_condition N) (hN : N ≤ hyp 1 0) (hx : X.ThetaLevelHypotheses N x) (hy : X.ThetaLevelHypotheses N y) :
    X.ThetaLevelHypotheses N (x + y) :=
  (ThetaLevelHypotheses.shift h hN hy x).trans hx

theorem ThetaLevelHypotheses.exi_106 (h : weighted_bound_condition N) (hN : N ≤ hyp 1 0) (hx : X.ThetaLevelHypotheses N x) : X.ThetaLevelHypotheses N (-x) := by
  have S := ThetaLevelHypotheses.shift h hN hx (-x)
  rw [neg_add_cancel] at S
  exact S.symm.trans (con_103.ideal_morphism_transport fun D i => by rw [X.base_bound_zero])

variable (X)

private theorem theta_level_initial : X.ThetaLevelHypotheses (weighted_irreducibility_bounds p m) (cont_diff_at_smul_fderiv_apply (1 : ideal_measure_space (ι → padic_matrix_set_transform p)) (lie_preservation_equations (sum_sq_norm_inner_matrix_mul_vec_eq m 0))) := by
  have h0 : sum_sq_norm_inner_matrix_mul_vec_eq m 0 = 2 := by unfold sum_sq_norm_inner_matrix_mul_vec_eq; split <;> omega
  have e : cont_diff_at_smul_fderiv_apply (1 : ideal_measure_space (ι → padic_matrix_set_transform p)) (lie_preservation_equations (sum_sq_norm_inner_matrix_mul_vec_eq m 0) : weighted_polynomial_submodule_of_lattice_pairs p m) = Finsupp.single 1 (lie_preservation_equations 2) := by
    simpa [h0, monodromy_comparison_identity] using commutator_expansion_zsmul (p := p) (m := m) (1 : ℤ) (1 : ι → padic_matrix_set_transform p) (lie_preservation_equations 2)
  have mem : (lie_preservation_equations 2 : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ weighted_irreducibility_bounds p m := by
    rw [weighted_irreducibility_bounds, self_adjoint_projection_sum_erase (a := 2) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), gluing_pair_base_change (i := 0) (by omega),
      pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have z (v : weighted_polynomial_submodule_of_lattice_pairs p m) (wed_100 : v 0 = 1) : X.ζ (map_aeval_eq_zero_of_ker_le v ⊔ weighted_irreducibility_bounds p m) = X.ζ (map_aeval_eq_zero_of_ker_le v) ⊞₂ X.ζ (weighted_irreducibility_bounds p m) :=
    X.chart_map_add (.inl (Submodule.fg_span_singleton _)) (.inl (projection_sum_finitely_generated _))
      (chart_disjoint_of_le_hyperplane wed_100 (projection_sum_le_hyperplane (by simp)))
  unfold ThetaLevelHypotheses
  rw [e]
  refine ((X.single_witness_congruent_up_to_unit (lie_preservation_equations 2)).box (con_103.exists_root_reflection_matrix fun _ _ => X.ζ (weighted_irreducibility_bounds p m))).trans (con_103.ideal_morphism_transport fun D i => ?_)
  show X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (lie_preservation_equations 2 : weighted_polynomial_submodule_of_lattice_pairs p m).erase 0)) ⊞₂ X.ζ (weighted_irreducibility_bounds p m) = _
  rw [Finsupp.erase_single_ne (by decide : (0 : ℕ) ≠ 2),
    ← z _ (by simp), span_sup_invariant_under_add mem, z _ (by simp)]

section Step
variable {a b : ℕ} (s t : ι → padic_matrix_set_transform p)

variable (a b) in
private def automorphy_factor_action (D : ℕ) (x : ι) : lattice_automorphism_subgroup (Ω.Sub Unit) :=
  (X.recursive_weight_bound a (lie_preservation_equations b) D (t x))⁻¹ * X.recursive_weight_bound a (lie_preservation_equations b) D (s x + t x) * (X.recursive_weight_bound a (lie_preservation_equations b) D (s x))⁻¹

private theorem automorphy_action_fixes_zeta (D : ℕ) (x : ι) (h : weighted_bound_condition N) (hN : N ≤ hyp 1 a) :
    X.automorphy_factor_action a b s t D x • X.ζ N = X.ζ N := by
  have g := fun r => X.weight_action_fixes_zeta a (lie_preservation_equations b) D r h hN
  rw [automorphy_factor_action, mul_smul, mul_smul, inv_smul_eq_iff.2 (g (s x)).symm, g,
    inv_smul_eq_iff.2 (g (t x)).symm]

private theorem jacobian_difference_congruent (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) :
    con_103 p (fun D x => X.automorphy_factor_action a b s t D x • X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a)) D x)
      (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + -cont_diff_at_smul_fderiv_apply (χ * mul_vec_mem_ideal s t) (lie_preservation_equations b))) := by
  have h0 : ∀ u, (0 : automorphic_subspace p m ι) u a = 0 := fun _ => rfl
  have h1 := translated_automorphic_evaluation_zero hab (-(exists_integral_commutator_expansion s * χ)) h0
  have h2 := translated_automorphic_evaluation_zero hab (exists_integral_commutator_expansion (s + t) * χ) h1
  refine (con_103.ideal_morphism_transport fun D x => ?_).trans
    ((((X.neg_recursive_weight_congruence ha χ h0 hb hab s).smul fun D x => X.recursive_weight_bound a (lie_preservation_equations b) D (s x + t x)).smul
      fun D x => (X.recursive_weight_bound a (lie_preservation_equations b) D (t x))⁻¹).trans
    (((X.recursive_weight_congruence ha χ h1 hb hab (s + t)).smul fun D x => (X.recursive_weight_bound a (lie_preservation_equations b) D (t x))⁻¹).trans
      ((X.neg_recursive_weight_congruence ha χ h2 hb hab t).trans (con_103.ideal_morphism_transport fun D x => congrArg (X.base_bound_of_witness · D x)
        (by rw [add_zero, ← jacobian_criterion_add, ← jacobian_criterion_add, ← coordinate_jacobian_neg, mul_vec_mem_ideal]; congr 2; ring)))))
  rw [automorphy_factor_action, mul_smul, mul_smul, add_zero]

private theorem theta_level_transfer (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : weighted_bound_condition N)
    (hN : N ≤ hyp 1 0)
    (rel : con_103 p (fun D x => X.automorphy_factor_action a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : ideal_measure_space (ι → padic_matrix_set_transform p)}
    (hχ : X.ThetaLevelHypotheses N (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a))) : X.ThetaLevelHypotheses N (cont_diff_at_smul_fderiv_apply (χ * mul_vec_mem_ideal s t) (lie_preservation_equations b)) := by
  have H : X.ThetaLevelHypotheses N (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + -cont_diff_at_smul_fderiv_apply (χ * mul_vec_mem_ideal s t) (lie_preservation_equations b)) := by
    have hz : (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) : WeightedIrreducibilityBounds p m) ≤ hyp 1 a :=
      other_chart_le_hyperplane (Finsupp.single_eq_of_ne ha)
    unfold ThetaLevelHypotheses at hχ ⊢
    refine ((X.jacobian_difference_congruent s t ha hb hab χ).box rel).symm.trans ?_
    refine (con_103.ideal_morphism_transport fun D x => (lattice_automorphism_subgroup.smul_metric_cone_box _ _ _).symm).trans
      ((hχ.smul (X.automorphy_factor_action a b s t)).trans ?_)
    refine (con_103.ideal_morphism_transport fun D x => ?_).trans ((con_103.exists_root_reflection_matrix fun _ _ => X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))).box rel)
    rw [lattice_automorphism_subgroup.smul_metric_cone_box, X.automorphy_action_fixes_zeta s t D x (.inl (Submodule.fg_span_singleton _)) hz]
  simpa using (ThetaLevelHypotheses.exi_106 h hN H).add h hN hχ

private theorem automorphy_factor_congruent {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    con_103 p (fun D x => X.automorphy_factor_action (sum_sq_norm_inner_matrix_mul_vec_eq m i) (sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1)) s t D x • X.ζ (weighted_irreducibility_bounds p m))
      fun _ _ => X.ζ (weighted_irreducibility_bounds p m) := by
  have hab : sum_sq_norm_inner_matrix_mul_vec_eq m i ≠ sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1) := by unfold sum_sq_norm_inner_matrix_mul_vec_eq; split <;> split <;> omega
  have ideal_condition_of_matrix_condition : weighted_bound_condition (normalized_coordinate_ratio i (sum_sq_norm_inner_matrix_mul_vec_eq m i) (sum_sq_norm_inner_matrix_mul_vec_eq m (i + 1)) 0 : WeightedIrreducibilityBounds p m) :=
    .inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  rw [weight_decomposition_at_adjacent_indices hi, X.chart_map_add ideal_condition_of_matrix_condition (.inl (projection_sum_finitely_generated _))
    ((Finsupp.disjoint_supported_supported (by simp)).mono (coordinate_ratio_supported_pair _ _ _)
      (projection_sum_le_supported _))]
  exact (con_103.ideal_morphism_transport fun D x => lattice_automorphism_subgroup.smul_metric_cone_box _ _ _).trans ((X.normalized_ratio_constant_action hi hab s t hst).box
    (con_103.ideal_morphism_transport fun D x => X.automorphy_action_fixes_zeta s t D x (.inl (projection_sum_finitely_generated _)) (projection_sum_le_hyperplane (by simp))))

end Step

private theorem theta_level_partial_product (s t : ℕ → ι → padic_matrix_set_transform p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ}
    (hi : i ≤ m + 1) :
    X.ThetaLevelHypotheses (weighted_irreducibility_bounds p m) (cont_diff_at_smul_fderiv_apply (∏ j ∈ Finset.range i, mul_vec_mem_ideal (s j) (t j)) (lie_preservation_equations (sum_sq_norm_inner_matrix_mul_vec_eq m i))) := by
  induction i with
  | zero => rw [Finset.prod_range_zero]; exact X.theta_level_initial
  | succ i ih =>
    rw [Finset.prod_range_succ]
    exact X.theta_level_transfer (s i) (t i) (by unfold sum_sq_norm_inner_matrix_mul_vec_eq; split <;> omega) (by unfold sum_sq_norm_inner_matrix_mul_vec_eq; split <;> omega)
      (by unfold sum_sq_norm_inner_matrix_mul_vec_eq; split <;> split <;> omega) (.inl (projection_sum_finitely_generated _)) (projection_sum_le_hyperplane (by simp))
      (X.automorphy_factor_congruent (s i) (t i) (by omega) (h i)) (ih (by omega))

private theorem theta_level_bot {χ : ideal_measure_space (ι → padic_matrix_set_transform p)} (h : X.ThetaLevelHypotheses (weighted_irreducibility_bounds p m) (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations 1))) :
    X.ThetaLevelHypotheses ⊥ (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations 1)) := by
  obtain ⟨c, hc⟩ := h
  refine con_103.box ⟨c, hc.mono fun D hD i => X.zeta_sup_base_change 1 (Finset.Ico 2 (m + 3))
    (j := fun l => m + 3 - l) (fun l hl => by simp at hl; omega)
    (fun l hl => ?_) (fun l hl => ?_) (hD i)⟩
    (con_103.exists_root_reflection_matrix _)
  all_goals
    have exc_100 : 2 ≤ l := (Finset.mem_Ico.1 hl).1
    have hlo_200 : l ≠ 0 := by omega
  · refine X.base_witness_defined_over (W := hyp 1 l) (fun u hu => .inl ⟨Submodule.fg_span_singleton _,
      other_chart_le_hyperplane ?_⟩)
      (.inr ⟨hyp_satisfies_condition 1 0, mem_hyp_one_iff_1.2 (Finsupp.single_eq_of_ne hlo_200.symm)⟩)
      (fun t => by
        rw [jacobian_coordinate_eq_coeff_smul]
        exact zsmul_mem (mem_hyp_one_iff_1.2 (Finsupp.single_eq_of_ne (show l ≠ 1 by omega))) _)
      D i
    simpa [Finsupp.erase_ne hlo_200, Finsupp.single_eq_of_ne hlo_200] using mem_hyp_one_iff_1.1 hu
  · exact Over.zeta (X := X) (.inl ⟨Submodule.fg_span_singleton _,
      other_chart_le_hyperplane (Finsupp.single_eq_of_ne hlo_200)⟩)

theorem theta_level_full_product (s t : Fin (m + 1) → ι → padic_matrix_set_transform p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.ThetaLevelHypotheses ⊥ (cont_diff_at_smul_fderiv_apply (∏ j, mul_vec_mem_ideal (s j) (t j)) (lie_preservation_equations 1)) := by
  have e :=
    X.theta_level_partial_product (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ _ => h _ _) le_rfl
  rw [show sum_sq_norm_inner_matrix_mul_vec_eq m (m + 1) = 1 by unfold sum_sq_norm_inner_matrix_mul_vec_eq; split <;> omega, Finset.prod_range] at e
  simpa only [Fin.ofNat_val_eq_self] using X.theta_level_bot e

theorem base_bound_eq_of_annihilator {χ χ' : ideal_measure_space (ι → padic_matrix_set_transform p)} (h : χ - χ' ∈ eval_eq_zero_of_mapped_theta_vanishing (ι → padic_matrix_set_transform p) ^ (m + 1)) :
    con_103 p (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations 1))) (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ' (lie_preservation_equations 1))) := by
  have A : weighted_bound_condition (⊥ : WeightedIrreducibilityBounds p m) := .inl Submodule.fg_bot
  have B : (⊥ : WeightedIrreducibilityBounds p m) ≤ hyp 1 0 := bot_le
  have F : X.ThetaLevelHypotheses ⊥ (cont_diff_at_smul_fderiv_apply (χ - χ') (lie_preservation_equations 1)) := by
    have hc := mem_products_of_admissible_pairs m h
    generalize χ - χ' = z at hc ⊢
    induction hc using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨s, t, hst, rfl⟩ := hx; exact X.theta_level_full_product s t hst
    | zero => rw [jacobian_criterion_of_coordinate_powers_zero_left]; exact ThetaLevelHypotheses.exists_bounded_local_ideal_expansion
    | add x y _ _ hx hy => rw [jacobian_criterion_add]; exact hx.add A B hy
    | neg x _ hx => rw [coordinate_jacobian_neg]; exact hx.exi_106 A B
  have S := ThetaLevelHypotheses.shift A B F (cont_diff_at_smul_fderiv_apply χ' (lie_preservation_equations 1))
  rw [← jacobian_criterion_add, add_sub_cancel] at S
  simpa only [X.exists_bihomogeneous_coordinates.bot, box_zero_eq_top] using S
end EquivariantPrimeFamily

end Ari_102.Pri_101

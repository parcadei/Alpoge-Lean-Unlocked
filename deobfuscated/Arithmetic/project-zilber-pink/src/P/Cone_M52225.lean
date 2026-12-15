module

public import P.FrameSquareEqGaloisWeight_M11194
public import P.MeasureEqOfScaleTests_M42182
import P.MemLpTwoOfBoundedOnInterval_M55175
import P.ExistsTranslateDistSq_M81484

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 EquivariantPrimeFamilies PrimeMeasure_16

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}

private theorem map_preserves_bilinear_form (g : residue_linear_subgroup p) (x y : M.F) : matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) y = matrix_family_bilinear_form x (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ y) := by
  conv_rhs => rw [← bilinear_form_invariant g, ← AdmissibleSubobjectAction.action_mul_apply_1, mul_inv_cancel, AdmissibleSubobjectAction.unit_action_apply]

private theorem exists_ne_pair (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  obtain ⟨v, w, wed_100, hw, hvw⟩ := exists_two_other_projective_points s
  exact (em (t = v)).elim (fun h => ⟨w, hw, by rwa [h]⟩) fun h => ⟨v, wed_100, h⟩

private theorem half_smul_two_smul (x : M.F) : (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • x) = x := by
  rw [← mul_smul, show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, one_smul]

namespace FundamentalIntervalMeasure
open EquivariantVectorCovectorFamily
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} (B : FundamentalIntervalMeasure X)
include hM
private theorem weight_kernel_const_shift (l : ℝ≥0) (s) : X.star l (exists_intermediate_field_with_indep_generators p s) =
    (2 : ℝ≥0) • (B.frame_vanishing_and_independence ((galois_weight_type.const l).root_enumeration_certificate_at_scale_1.add (galois_weight_type.const l).galois_weight_kernel)).change_box_modulus s := by
  rw [EquivariantVectorCovectorFamily.star_eq_smul_star_one hM, ((B.constant_frame_equiv_smul l).star hM 1 _).symm, frame_star_eq_shift hM B, change_box_modulus_smul_weight]

theorem normalized_action_pair_condition {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K] {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
    {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} (hN : N.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b} (B : FundamentalIntervalMeasure X)
    (B' : FundamentalIntervalMeasure X') (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.change_box_modulus s, X'.change_box_modulus s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (exists_intermediate_field_with_indep_generators p s), X'.star l (exists_intermediate_field_with_indep_generators p s)) ∈ 𝒦) (γ s) :
    ((B.frame_vanishing_and_independence γ).change_box_modulus s, (B'.frame_vanishing_and_independence γ).change_box_modulus s) ∈ 𝒦 := by
  have := B.fin; have := B'.fin
  have hm : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [Measure.add_apply, B.supp, B'.supp]
  obtain ⟨u, finite_family_of_valuation_bound, -⟩ := exists_ne_pair s s
  rw [← B.weight_pair_zero γ s u, ← B'.weight_pair_zero γ s u]
  refine measure_bound_of_interval_support (B.m + B'.m) hm (fun γ γ' => ∀ s t, s ≠ t →
    (B.galois_weight_pair γ γ' s t, B'.galois_weight_pair γ γ' s t) ∈ 𝒦) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ γ (.const 0) s u finite_family_of_valuation_bound
  · intro γ γ' δ δ' e h s t hst
    rw [← B.galois_weight_pair_congr hst e, ← B'.galois_weight_pair_congr hst e]; exact h s t hst
  · intro γ γ' δ δ' h₁ h₂ s t hst
    rw [B.weight_pair_add hst, B'.weight_pair_add hst]; exact hb (_, _) (h₁ s t hst) (_, _) (h₂ s t hst)
  · intro c γ γ' h s t hst; rw [B.weight_pair_smul, B'.weight_pair_smul]; exact hs c (_, _) (h s t hst)
  · intro γ γ' h s t hst; rw [B.weight_pair_swap, B'.weight_pair_swap]; exact h t s hst.symm
  · intro γ γ' h s t hst
    obtain ⟨u, finite_family_of_valuation_bound, htu⟩ := exists_ne_pair s t
    have := hs (1 / 2) _ (hb (_, _) (h s t hst) (_, _) (h s u finite_family_of_valuation_bound))
    rw [B.weight_pair_zero, B'.weight_pair_zero]
    rwa [B.double_weight_pair hst finite_family_of_valuation_bound htu, B'.double_weight_pair hst finite_family_of_valuation_bound htu, half_smul_two_smul, half_smul_two_smul] at this
  · intro γ γ' h s t hst
    rw [← hc.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, δ', hδ, mab_100⟩ := h (ε ^ 2) (by positivity)
    refine ⟨_, hδ s t hst, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨B.weight_pair_approx hst hm (Measure.le_add_right le_rfl) hε mab_100,
      B'.weight_pair_approx hst hm (Measure.le_add_left le_rfl) hε mab_100⟩
  · intro s t _; rw [B.weight_pair_zero, B'.weight_pair_zero, B.one.change_box_modulus, B'.one.change_box_modulus]; exact hl s
  · intro l _ s t _
    have := hs (1 / 2) _ (hf l s)
    rw [B.weight_pair_zero, B'.weight_pair_zero]
    rwa [weight_kernel_const_shift hM B, weight_kernel_const_shift hN B', half_smul_two_smul, half_smul_two_smul] at this

theorem con_100 (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.change_box_modulus s ∈ 𝒦)
    (hf : ∀ l s, X.star l (exists_intermediate_field_with_indep_generators p s) ∈ 𝒦) (γ s) : (B.frame_vanishing_and_independence γ).change_box_modulus s ∈ 𝒦 :=
  normalized_action_pair_condition hM hM B B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x hx => hs c x.1 hx)
    (fun _ hx _ hy => hb _ hx _ hy) hl hf γ s

private theorem frame_pairing_change_modulus {u : M.F} (h : ∀ s, 0 ≤ matrix_family_bilinear_form (X.change_box_modulus s) u) (γ s) :
    0 ≤ matrix_family_bilinear_form ((B.frame_vanishing_and_independence γ).change_box_modulus s) u := by
  refine con_100 hM B {z | 0 ≤ matrix_family_bilinear_form z u} (nonempty_closed_convex_halfspace u).1 (nonnegative_halfspace_smul u) (halfspace_add_mem u) h
    (fun l t => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (sum_pairing_le_modified_pairing (u := u) ..)
  simp only [bilinear_form_smul_left]; exact mul_nonneg l.2 (h _)

theorem filtration_compatibility_of_chart_tests (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, etale_chart_condition p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 →
      Mri_100.filtration_pair_compatible_1 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : etale_chart_condition p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) ((B.frame_vanishing_and_independence γ).F d) = 0 ∧ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) ((B.frame_vanishing_and_independence γ).H φ) = 0 := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_projective_frame_action hφ hd
  obtain ⟨N, hN⟩ := exists_translate_dist_sq g (n := n) (hg₂ ▸ hn)
  have transformed_pair_mem : ∀ l > N, ∀ s, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (a.adjoint_sub_eq_smul_imaginary_unit (g * residue_elementary_transform p 1 l) (X.change_box_modulus s)) = 0 :=
    fun l hl => bilinear_form_vanishes_on_box_change X _ fun s t hst =>
      h _ _ ((projective_point_condition_2 t).chart_action_reindex _) (hN l hl t) (by
        change projective_functional t ((g * residue_elementary_transform p 1 l).1.symm ((g * residue_elementary_transform p 1 l).1 (projective_line_vector_1 s))) ≠ 0
        rw [LinearEquiv.symm_apply_apply]; exact mt projective_pairing_eq_zero_iff.1 (Ne.symm hst))
  obtain ⟨hF, hH⟩ := components_zero_mem (B.frame_vanishing_and_independence γ) (nonempty_closed_convex_halfspace (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ (Mri_100.algebraic_independent_of_adjoin_eq_top S))).1 (nonnegative_halfspace_smul _)
    (halfspace_add_mem _) N fun l hl s => by
      change 0 ≤ matrix_family_bilinear_form _ _
      rw [map_preserves_bilinear_form, ← AdmissibleSubobjectAction.action_mul_apply_1, ← mul_inv_rev]
      refine frame_pairing_change_modulus hM B (fun s => ?_) γ s
      rw [← map_preserves_bilinear_form, matrix_family_pairing_comm]; exact (transformed_pair_mem l hl s).ge
  have upper_half_plane_twist : a.adjoint_sub_eq_smul_imaginary_unit g ((B.frame_vanishing_and_independence γ).f 0) = (B.frame_vanishing_and_independence γ).F d := by
    rw [← (B.frame_vanishing_and_independence γ).map_smul_of_ne_zero _ d (inv_ne_zero hd), ← hg₁]; exact (B.frame_vanishing_and_independence γ).equivariant_on_nonzero g _ (exponent_ne_zero_1 0)
  have scaled_pairing_coeff_square_bound : a.adjoint_sub_eq_smul_imaginary_unit g ((B.frame_vanishing_and_independence γ).h 0) = (B.frame_vanishing_and_independence γ).H φ := by
    rw [← hg₂]; exact (B.frame_vanishing_and_independence γ).dual_equivariant g _ (coordinate_functional_condition 0)
  have := ((B.frame_vanishing_and_independence γ).compatible_pair_of_eval_ne_zero hφ hd).bilinear_le_adjoint_transform (Mri_100.algebraic_independent_of_adjoin_eq_top S)
  rw [← upper_half_plane_twist, ← scaled_pairing_coeff_square_bound] at this ⊢
  simp only [matrix_family_pairing_comm (Mri_100.algebraic_independent_of_adjoin_eq_top S), map_preserves_bilinear_form] at this ⊢
  constructor <;> linarith [hF.out, hH.out]

theorem the_104 (S : M.Sub Unit)
    (h : ∀ d φ, etale_chart_condition p φ → φ d ≠ 0 → Mri_100.filtration_pair_compatible_1 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) ((B.frame_vanishing_and_independence γ).F d) = 0 ∧ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) ((B.frame_vanishing_and_independence γ).H φ) = 0 :=
  filtration_compatibility_of_chart_tests hM B 0 S (fun d φ hφ _ hd => h d φ hφ hd) γ d φ hφ (by simp) hd

end FundamentalIntervalMeasure
theorem FundamentalIntervalMeasure.ten_variable_degree_induction [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a)
    (B : FundamentalIntervalMeasure (X.coordinate_le_of_le i)) : Nonempty (FundamentalIntervalMeasure X) := by
  have hN : N.paired_integrals_eq_diagonal = 1 := (Fin_101.is_measure_preserving.paired_integrals_eq_diagonal (φ := i.hom) i.eta_100).trans hM
  have change_box_modulus : ∀ γ s, (B.frame_vanishing_and_independence γ).change_box_modulus s ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit := fun γ s =>
    FundamentalIntervalMeasure.con_100 hN B _ (is_closed_embedding_range i) (smul_mem_embedding_range i) (add_mem_embedding_range i)
      (fun s => ⟨_, (EquivariantVectorCovectorFamily.change_box_modulus_map i X s).symm⟩)
      (fun l s => ⟨_, (EquivariantVectorCovectorFamily.coordinate_star hM i X l _).symm⟩) γ s
  choose P hP using fun γ => exists_equivariant_coordinate_lift i (change_box_modulus γ)
  have inj : ∀ {Y Z : EquivariantVectorCovectorFamily a}, (Y.coordinate_le_of_le i).Eqv (Z.coordinate_le_of_le i) → Y.Eqv Z := fun h =>
    ⟨adjoint_map_injective i h.1, adjoint_map_injective i h.2⟩
  have pair_eq_code_of_equality : ∀ γ, i.adjoint_sub_eq_smul_imaginary_unit ((P γ).f 0) = (B.frame_vanishing_and_independence γ).f 0 := fun γ => (hP γ).1
  have h0 : ∀ γ, i.adjoint_sub_eq_smul_imaginary_unit ((P γ).h 0) = (B.frame_vanishing_and_independence γ).h 0 := fun γ => (hP γ).2
  have hP' : ∀ γ, (B.frame_vanishing_and_independence γ).Eqv ((P γ).coordinate_le_of_le i) := fun γ => ⟨(pair_eq_code_of_equality γ).symm, (h0 γ).symm⟩
  have has_line_deriv_at_pairing : ∀ γ γ', (P γ).has_line_deriv_at_pairing (P γ') = (B.frame_vanishing_and_independence γ).has_line_deriv_at_pairing (B.frame_vanishing_and_independence γ') := fun γ γ' => by
    rw [EquivariantVectorCovectorFamily.has_line_deriv_at_pairing, ← map_preserves_bilinear_form_1 _ (i.eta_100 Unit) ((P γ).f 0)]; exact congrArg₂ matrix_family_bilinear_form (pair_eq_code_of_equality γ) (pair_eq_code_of_equality γ')
  refine ⟨⟨B.m, B.fin, B.supp, P, fun γ γ' h_arg_8510 e => ?_, fun c γ γ' e => inj ?_,
    fun γ γ' => (has_line_deriv_at_pairing γ γ').trans (B.independent_sum_matrix_estimate γ γ'),
    inj ⟨(pair_eq_code_of_equality _).trans B.one.1, (h0 _).trans B.one.2⟩,
    fun I γ e => (EquivariantVectorCovectorFamily.equivariant_pair_coordinate_iff hM i).1 ((B.indicator_weight_condition I γ e).congr hN (hP' γ))⟩⟩
  · have s := B.add γ γ' h_arg_8510 e
    have box : ∀ x y : M.F, i.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y) = i.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ i.adjoint_sub_eq_smul_imaginary_unit y := map_binary_sum _ (i.eta_100 Unit)
    refine ⟨(EquivariantVectorCovectorFamily.transformation_law_reindex_iff i).1 (s.1.congr (hP' γ) (hP' γ')), adjoint_map_injective i ?_,
      adjoint_map_injective i ?_⟩
    · rw [box, pair_eq_code_of_equality, pair_eq_code_of_equality, pair_eq_code_of_equality]; exact s.2.1
    · rw [box, h0, h0, h0]; exact s.2.2
  · rw [EquivariantVectorCovectorFamily.coordinate_map_smul_1]
    exact ⟨(pair_eq_code_of_equality γ').trans ((B.smul c γ γ' e).1.trans (congrArg (c • ·) (pair_eq_code_of_equality γ).symm)),
      (h0 γ').trans ((B.smul c γ γ' e).2.trans (congrArg (c • ·) (h0 γ).symm))⟩

end Ari_102.PrimeLocalAnalysis

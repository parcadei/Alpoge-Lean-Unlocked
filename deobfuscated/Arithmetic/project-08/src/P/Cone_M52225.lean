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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
namespace FundamentalIntervalMeasure
open EquivariantVectorCovectorFamily
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} (B : FundamentalIntervalMeasure X)
include hM
private theorem weight_kernel_const_shift (l : ℝ≥0) (s) : X.star l (exists_intermediate_field_with_indep_generators p s) =
    (2 : ℝ≥0) • (B.frame_vanishing_and_independence ((galois_weight_type.const l).root_enumeration_certificate_at_scale_1.add (galois_weight_type.const l).galois_weight_kernel)).change_box_modulus s := by
  rw [star_eq_smul_star_one hM, ← (B.constant_frame_equiv_smul l).star hM, B.frame_star_eq_shift hM, B.change_box_modulus_smul_weight]
theorem normalized_action_pair_condition {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
    {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} (hN : N.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b} (B : FundamentalIntervalMeasure X) (B' : FundamentalIntervalMeasure X')
    (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.change_box_modulus s, X'.change_box_modulus s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (exists_intermediate_field_with_indep_generators p s), X'.star l (exists_intermediate_field_with_indep_generators p s)) ∈ 𝒦) (γ s) :
    ((B.frame_vanishing_and_independence γ).change_box_modulus s, (B'.frame_vanishing_and_independence γ).change_box_modulus s) ∈ 𝒦 := by
  have := B.fin
  have := B'.fin
  replace hs : ∀ (c : ℝ≥0) {x : M.F} {y : N.F}, (x, y) ∈ 𝒦 → (c • x, c • y) ∈ 𝒦 := fun c _ _ h => hs c _ h
  replace hb : ∀ {x x' : M.F} {y y' : N.F}, (x, y) ∈ 𝒦 → (x', y') ∈ 𝒦 → (x ⊞₂ x', y ⊞₂ y') ∈ 𝒦 :=
    fun h h' => by simpa only using hb _ h _ h'
  have mat_110 : ∀ {x : M.F} {y : N.F}, ((2 : ℝ≥0) • x, (2 : ℝ≥0) • y) ∈ 𝒦 → (x, y) ∈ 𝒦 := fun h => by
    simpa [← mul_smul] using hs 2⁻¹ h
  have mem : ∀ {x x' : M.F} {y y' : N.F}, x = x' → y = y' → (x', y') ∈ 𝒦 → (x, y) ∈ 𝒦 := fun e e' h => e ▸ e' ▸ h
  have supp : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
    (Measure.add_apply ..).trans (add_eq_zero.2 ⟨B.supp, B'.supp⟩)
  have all := measure_bound_of_interval_support (B.m + B'.m) supp
    (fun γ γ' => ∀ s t, s ≠ t → (B.galois_weight_pair γ γ' s t, B'.galois_weight_pair γ γ' s t) ∈ 𝒦)
    (fun γ γ' δ δ' e h s t hst => mem (B.galois_weight_pair_congr hst e).symm (B'.galois_weight_pair_congr hst e).symm (h s t hst))
    (fun γ γ' δ δ' h h' s t hst =>
      mem (B.weight_pair_add hst ..) (B'.weight_pair_add hst ..) (hb (h s t hst) (h' s t hst)))
    (fun c γ γ' h s t hst => mem (B.weight_pair_smul ..) (B'.weight_pair_smul ..) (hs c (h s t hst)))
    (fun γ γ' h s t hst => mem (B.weight_pair_swap ..) (B'.weight_pair_swap ..) (h t s hst.symm))
    (fun γ γ' h s _ _ => mem (B.weight_pair_zero ..) (B'.weight_pair_zero ..) (mat_110 ?_)) (fun γ γ' h s t hst => ?_)
    (fun s t _ => mem ((B.weight_pair_zero ..).trans (B.one.change_box_modulus s)) ((B'.weight_pair_zero ..).trans (B'.one.change_box_modulus s)) (hl s))
    (fun l _ s t _ => mem (B.weight_pair_zero ..) (B'.weight_pair_zero ..)
      (mat_110 (mem (B.weight_kernel_const_shift hM l s).symm (B'.weight_kernel_const_shift hN l s).symm (hf l s)))) γ (.const 0)
  · obtain ⟨t, -, hst, -⟩ := exists_two_other_projective_points s
    exact mem (B.weight_pair_zero ..).symm (B'.weight_pair_zero ..).symm (all s t hst)
  · obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
    exact mem (B.double_weight_pair h₁ h₂ h₃ ..).symm (B'.double_weight_pair h₁ h₂ h₃ ..).symm
      (hb (h s t h₁) (h s u h₂))
  · refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, δ', hδ, mab_100⟩ := h (ε ^ 2) (by positivity)
    exact ⟨_, hδ s t hst, max_lt_iff.2 ⟨B.weight_pair_approx hst supp (Measure.le_add_right le_rfl) hε mab_100,
      B'.weight_pair_approx hst supp (Measure.le_add_left le_rfl) hε mab_100⟩⟩
theorem con_100 (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.change_box_modulus s ∈ 𝒦) (hf : ∀ l s, X.star l (exists_intermediate_field_with_indep_generators p s) ∈ 𝒦) (γ s) :
    (B.frame_vanishing_and_independence γ).change_box_modulus s ∈ 𝒦 :=
  B.normalized_action_pair_condition hM hM B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x => hs c x.1)
    (fun x hx y hy => hb x.1 hx y.1 hy) hl hf γ s
private theorem frame_pairing_change_modulus {u : M.F} (h : ∀ s, 0 ≤ matrix_family_bilinear_form (X.change_box_modulus s) u) (γ s) : 0 ≤ matrix_family_bilinear_form ((B.frame_vanishing_and_independence γ).change_box_modulus s) u := by
  refine B.con_100 hM {z | 0 ≤ matrix_family_bilinear_form z u} (nonempty_closed_convex_halfspace u).1 (nonnegative_halfspace_smul u) (halfspace_add_mem u) h (fun l s => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (sum_pairing_le_modified_pairing p _ _ _ u)
  exact nonnegative_halfspace_smul u l _ (h _)
theorem filtration_compatibility_of_chart_tests (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, etale_chart_condition p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 → Mri_100.filtration_pair_compatible_1 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : etale_chart_condition p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) ((B.frame_vanishing_and_independence γ).F d) = 0 ∧ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) ((B.frame_vanishing_and_independence γ).H φ) = 0 := by
  obtain ⟨g, hg, hg'⟩ := exists_projective_frame_action hφ hd
  obtain ⟨N, hN⟩ := exists_translate_dist_sq g (hg' ▸ hn)
  have move : ∀ g z, matrix_family_bilinear_form z (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ (Mri_100.algebraic_independent_of_adjoin_eq_top S)) = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (a.adjoint_sub_eq_smul_imaginary_unit g z) := fun g z => by
    rw [← bilinear_form_invariant (a := a) g, ← AdmissibleSubobjectAction.action_mul_apply_1, mul_inv_cancel, AdmissibleSubobjectAction.unit_action_apply, matrix_family_pairing_comm]
  have transformed_pair_mem : ∀ l > N, ∀ s, 0 ≤ matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 l) ((B.frame_vanishing_and_independence γ).change_box_modulus s)) (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ (Mri_100.algebraic_independent_of_adjoin_eq_top S)) := by
    intro l hl s
    rw [move, ← AdmissibleSubobjectAction.action_mul_apply_1, ← move]
    refine B.frame_pairing_change_modulus hM (fun s => ?_) γ s
    rw [move, bilinear_form_vanishes_on_box_change X _ fun s t hst => h _ _ ((projective_point_condition_2 t).chart_action_reindex _) (hN l hl t) ?_]
    rw [chart_action_reindex, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact projective_pairing_eq_zero_iff.not.2 hst.symm
  obtain ⟨h₁, h₂⟩ := components_zero_mem (B.frame_vanishing_and_independence γ) (nonempty_closed_convex_halfspace _).1 (nonnegative_halfspace_smul _) (halfspace_add_mem _) N transformed_pair_mem
  rw [Set.mem_ofPred_eq, move, (B.frame_vanishing_and_independence γ).equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), hg, (B.frame_vanishing_and_independence γ).map_smul_of_ne_zero _ _ (inv_ne_zero hd)] at h₁
  rw [Set.mem_ofPred_eq, move, (B.frame_vanishing_and_independence γ).dual_equivariant _ _ (coordinate_functional_condition 0), show _ ∘ₗ _ = φ from hg'] at h₂
  have := ((B.frame_vanishing_and_independence γ).compatible_pair_of_eval_ne_zero hφ hd).bilinear_le_adjoint_transform (Mri_100.algebraic_independent_of_adjoin_eq_top S)
  constructor <;> linarith
theorem the_104 (S : M.Sub Unit) (h : ∀ d φ, etale_chart_condition p φ → φ d ≠ 0 → Mri_100.filtration_pair_compatible_1 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) ((B.frame_vanishing_and_independence γ).F d) = 0 ∧ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) ((B.frame_vanishing_and_independence γ).H φ) = 0 :=
  B.filtration_compatibility_of_chart_tests hM 0 S (fun d φ h₁ _ h₂ => h d φ h₁ h₂) γ d φ hφ (by simp) hd
end FundamentalIntervalMeasure
theorem FundamentalIntervalMeasure.ten_variable_degree_induction [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a)
    (B : FundamentalIntervalMeasure (X.coordinate_le_of_le i)) : Nonempty (FundamentalIntervalMeasure X) := by
  have transformed_pair_mem := B.con_100 ((total_mass_eq_of_measure_map i.siegel_value_le_of_polynomial_map.toMeasurePreservingSubmoduleMap).trans hM) _ (is_closed_embedding_range i) (smul_mem_embedding_range i)
    (add_mem_embedding_range i) (fun s => ⟨_, (EquivariantVectorCovectorFamily.change_box_modulus_map i X s).symm⟩) fun l s => ⟨_, (EquivariantVectorCovectorFamily.coordinate_star hM i X l _).symm⟩
  choose Z int_109 using fun γ => exists_equivariant_coordinate_lift i (transformed_pair_mem γ)
  have hf : ∀ γ, i.adjoint_sub_eq_smul_imaginary_unit ((Z γ).f 0) = (B.frame_vanishing_and_independence γ).f 0 := fun γ => (int_109 γ).1
  have hh : ∀ γ, i.adjoint_sub_eq_smul_imaginary_unit ((Z γ).h 0) = (B.frame_vanishing_and_independence γ).h 0 := fun γ => (int_109 γ).2
  have back : ∀ γ, (B.frame_vanishing_and_independence γ).Eqv ((Z γ).coordinate_le_of_le i) := fun γ => ⟨(hf γ).symm, (hh γ).symm⟩
  have box : ∀ x y, i.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y) = i.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ i.adjoint_sub_eq_smul_imaginary_unit y := map_binary_sum _ _
  have smul : ∀ (c : ℝ≥0) x, i.adjoint_sub_eq_smul_imaginary_unit (c • x) = c • i.adjoint_sub_eq_smul_imaginary_unit x := map_cone_smul _ _
  have inj := adjoint_map_injective i
  refine ⟨⟨B.m, B.fin, B.supp, Z, fun γ γ' h_arg_8510 e => ?_, fun c γ γ' e => ?_, fun γ γ' => ?_,
    ⟨inj ((hf _).trans B.one.1), inj ((hh _).trans B.one.2)⟩, fun I γ e => ?_⟩⟩
  · obtain ⟨h₀, h₁, h₂⟩ := B.add γ γ' h_arg_8510 e
    exact ⟨(EquivariantVectorCovectorFamily.transformation_law_reindex_iff i).1 (h₀.congr (back γ) (back γ')), inj (by rw [box, hf, hf, hf, h₁]),
      inj (by rw [box, hh, hh, hh, h₂])⟩
  · obtain ⟨h₁, h₂⟩ := B.smul c γ γ' e
    exact ⟨inj ((hf _).trans (h₁.trans (by rw [EquivariantVectorCovectorFamily.f, EquivariantVectorCovectorFamily.smul_family_apply, EquivariantVectorCovectorFamily.f, EquivariantVectorCovectorFamily.smul_family_apply, smul, hf]))),
      inj ((hh _).trans (h₂.trans (by rw [EquivariantVectorCovectorFamily.h, EquivariantVectorCovectorFamily.covector_eval_smul, EquivariantVectorCovectorFamily.h, EquivariantVectorCovectorFamily.covector_eval_smul, smul, hh])))⟩
  · rw [← B.independent_sum_matrix_estimate, EquivariantVectorCovectorFamily.has_line_deriv_at_pairing, EquivariantVectorCovectorFamily.has_line_deriv_at_pairing, ← hf, ← hf]
    exact (map_preserves_bilinear_form_1 _ _ _ _).symm
  · exact (EquivariantVectorCovectorFamily.equivariant_pair_coordinate_iff hM i).1
      ((B.indicator_weight_condition I γ e).congr ((total_mass_eq_of_measure_map i.siegel_value_le_of_polynomial_map.toMeasurePreservingSubmoduleMap).trans hM) (back γ))

end Ari_102.PrimeLocalAnalysis

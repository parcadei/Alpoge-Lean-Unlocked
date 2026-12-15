import P.ExistsLimitPolynomialSystem_M02621
import P.FgAdjoinAndIsTranscendenceBasis_M94398

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.Top.U
open Matrix Module finite_scale_index.L
variable {m : ℕ} {D G H : IsHypersurfacePresentation} {y z : complex_coordinate_condition D.n ℝ} {E : BoundedLieFiltration}

theorem weighted_submodule_bot_iff : D.aev_100 (D.subobject_of_weighted_submodule z) = ⊥ ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ z) *ᵥ (ψ ∘ z) = 0 := by
  refine Submodule.span_eq_bot.trans ⟨fun h φ ψ => ?_, fun h => ?_⟩
  · have := mem_real_span_of_rational_duals.1 (mem_residue_set_sinf.2 fun _ => And.right : z ∈ derivation_residue_set (D.subobject_of_weighted_submodule z))
    exact h _ ⟨_, this φ, _, this ψ, rfl⟩
  · have a : ∀ x, (∀ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ x *ᵥ (ψ ∘ z) = 0) →
        ∀ v ∈ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z), ad D.L ℚ x *ᵥ v = 0 := fun x b v c =>
      Submodule.span_le (p := LinearMap.ker (ad D.L ℚ x).mulVecLin).2 (Set.range_subset_iff.2 b) c
    have b := fun x c => a x fun ψ => by rw [ad_mul_vec_eq_neg_swap, a _ (h ψ) x c, neg_zero]
    have c : D.subobject_of_weighted_submodule z ≤ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z) :=
      sInf_le ⟨fun x u v w => (b x u v w).symm ▸ zero_mem _, mem_real_span_of_rational_duals.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩⟩
    rintro _ ⟨x, u, v, w, rfl⟩
    exact b x (c u) v (c w)
theorem linear_map_comp_zero {n : ℕ} (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ (0 : complex_coordinate_condition n ℝ) = 0 := funext fun _ => φ.map_zero
theorem map_coefficients_of_algebra_compatibility {κ : Type} {k : κ → ℕ} {β : ∀ i, Matrix (Fin (k i)) (Fin D.n) ℚ} (hy : y ∈ D.X)
    (h : ∀ x, (∀ i, β i *ᵥ x = 0) → ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0) {v} (a : ∀ i, exists_positive_trace_ratio (β i) *ᵥ ad D.L ℝ y *ᵥ v = 0) : ad D.L ℝ y *ᵥ v = 0 := by
  have : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = 0 := ad_mem_of_mem_derivation_residue (W := ⊥) (U := ⨅ i, LinearMap.ker (β i).mulVecLin)
    (fun x b => h x ((Submodule.mem_iInf _).1 b)) _ (mem_real_span_of_rational_duals.2 fun φ => (Submodule.mem_iInf _).2 fun i =>
      (linear_map_comp_rat_mul_vec φ _ _).symm.trans (by rw [a, linear_map_comp_zero]))
  have b := ad_sq_eq_neg hy (x := ad D.L ℝ y *ᵥ v) ⟨v, rfl⟩
  rw [this, mulVec_zero] at b
  exact neg_eq_zero.1 b.symm
theorem matrix_condition_base_change_1 {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {α} (h : rectangular_matrix_condition L L' α) : rectangular_matrix_condition L L' (exists_positive_trace_ratio α) := h.derivation_valuation_bound_mono ℝ
theorem affine_lie_morphism_comp {α z β z'} (a : AffineLieMorphism D G α z) (b : AffineLieMorphism G H β z') : AffineLieMorphism D H (β * α) (exists_positive_trace_ratio β *ᵥ z + z') := by
  refine ⟨rectangular_matrix_condition.mul a.lie b.lie, ⟨?_, weighted_submodule_bot_iff.2 fun φ ψ => ?_⟩, fun y h => ?_, fun x e y h =>
    map_coefficients_of_algebra_compatibility (κ := Unit) (β := fun _ => α) h (fun x c => a.ker x (c ()) y h) fun _ => ?_⟩
  · rw [matrix_transform_mul_1, ← Matrix.mul_assoc, ad_add_3, Matrix.add_mul, b.exists_common_valuation_denominator.1, add_zero, ← matrix_condition_base_change_1 b.lie, Matrix.mul_assoc, a.exists_common_valuation_denominator.1,
      Matrix.mul_zero]
  · have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad H.L ℚ (ψ ∘ z') *ᵥ β *ᵥ x = 0 := fun ψ x => by
      rw [← linear_map_ad_mul_vec, ← lifted_matrix_mul_vec, mulVec_mulVec, b.exists_common_valuation_denominator.1, zero_mulVec, linear_map_comp_zero]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (exists_positive_trace_ratio β *ᵥ z + z') = β *ᵥ (ψ ∘ z) + ψ ∘ z' := fun ψ => by
      rw [← linear_map_comp_rat_mul_vec]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, ad_add_3, add_mulVec, mulVec_add, mulVec_add, c, ← rectangular_matrix_condition.exists_integral_commutator_expansion b.lie, weighted_submodule_bot_iff.1 a.exists_common_valuation_denominator.2, weighted_submodule_bot_iff.1 b.exists_common_valuation_denominator.2, ad_mul_vec_eq_neg_swap, c]
    simp
  · rw [matrix_transform_mul_1, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]
    exact b.mem _ (a.mem y h)
  · have := b.ker (α *ᵥ x) (by rwa [mulVec_mulVec]) _ (a.mem y h)
    rwa [← lifted_matrix_mul_vec, ad_add_3, add_mulVec, mulVec_mulVec (cartier_operator_of_perfect_field x) (ad G.L ℝ z), a.exists_common_valuation_denominator.1, zero_mulVec, add_zero, ← (matrix_condition_base_change_1 a.lie).exists_integral_commutator_expansion] at this
theorem affine_lie_morphism_of_linear_action (hc : Lie.bounded_convex_lie_chart_laws) {α J} (h : rectangular_matrix_condition D.L G.L α) (i : Function.Injective α.mulVec) (a : J ∈ D.X) (b : exists_positive_trace_ratio α *ᵥ J ∈ homogeneous_system_of_integral_extension G.L)
    (c : G.y₀ ∈ prime_quotient_substitution_relations G.L (exists_positive_trace_ratio α *ᵥ J)) : AffineLieMorphism D G α 0 := by
  refine ⟨h, ⟨by rw [ad_zero_2, Matrix.zero_mul], weighted_submodule_bot_iff.2 fun φ ψ => by rw [linear_map_comp_zero ψ, mulVec_zero]⟩, fun y u => ?_, fun x e y _ => ?_⟩
  · rw [add_zero]
    exact (connectedComponentIn_eq c).le ((matrix_condition_base_change_1 h).mollify_support_and_fderiv hc b ((connectedComponentIn_eq a).le u))
  · rw [i (e.trans (mulVec_zero α).symm), show cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
theorem range_mul_vec_is_subalgebra {α} (h : rectangular_matrix_condition G.L D.L α) : D.Sub (LinearMap.range α.mulVecLin) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, h.exists_integral_commutator_expansion x y⟩

namespace LieDirectSumDecomposition
variable {F : Fin m → IsHypersurfacePresentation} {ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ} {π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ} (d : LieDirectSumDecomposition D F ι π)
include d
theorem base_point_free_of_frame_comparison : ∑ j, exists_positive_trace_ratio (ι j) * exists_positive_trace_ratio (π j) = 1 := by
  simp only [← matrix_transform_mul_1]
  exact (polynomial_map_sum _).symm.trans (by rw [d.sum, matrix_invariant_one])
theorem thi_100 (u : ∀ j, complex_coordinate_condition (F j).n ℝ) (i) : exists_positive_trace_ratio (π i) *ᵥ ∑ j, exists_positive_trace_ratio (ι j) *ᵥ u j = u i :=
  projection_sum_inclusions (fun j => ((d.cont_diff_at_smul_fderiv_apply j).derivation_valuation_bound_mono ℝ).one) (fun i j e => by rw [← map_rational_matrix_mul_1, d.mul_vec_eq_zero_iff_of_intertwining i j e, matrix_lift_zero]) u i
theorem pow_mul_mem_of_span_mul_le : y ∈ D.X ↔ ∀ j, exists_positive_trace_ratio (π j) *ᵥ y ∈ (F j).X := ⟨fun h j => ((d.cont_diff_at_smul_fderiv_apply j).hom (d.frame_residual j)).2 y h, fun h =>
  ((isPreconnected_univ_pi (s := fun j => (F j).X) fun _ => isPreconnected_connectedComponentIn).image
    (fun u => ∑ j, exists_positive_trace_ratio (ι j) *ᵥ u j) (continuous_finsetSum _ fun j _ =>
      continuous_const.matrix_mulVec (continuous_apply j)).continuousOn).subset_connectedComponentIn
    ⟨_, fun j _ => (d.frame_residual j).symm ▸ mem_connectedComponentIn (F j).mem, shifted_gaussian_sum_le d.base_point_free_of_frame_comparison D.y₀⟩ (by
      rintro _ ⟨u, a, rfl⟩
      exact coordinate_bound_of_resolution (fun j => (d.cont_diff_at_smul_fderiv_apply j).derivation_valuation_bound_mono ℝ) d.base_point_free_of_frame_comparison fun j =>
        (congrArg (· ∈ homogeneous_system_of_integral_extension (F j).L) (d.thi_100 u j)).mpr (connectedComponentIn_subset _ _ (a j trivial)))
    ⟨_, fun j _ => h j, shifted_gaussian_sum_le d.base_point_free_of_frame_comparison y⟩⟩
theorem flat_bound_of_surjective_tests {B : Fin m → IsHypersurfacePresentation} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} {α : ∀ j, Matrix (Fin (F j).n) (Fin (B j).n) ℚ}
    {z : ∀ j, complex_coordinate_condition (F j).n ℝ} (h : ∀ j, G.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0)
    (a : ∀ j, AffineLieMorphism (B j) (F j) (α j) (z j)) : ∃ γ, (∀ j, π j * γ = α j * ρ j) ∧ AffineLieMorphism G D γ (∑ j, exists_positive_trace_ratio (ι j) *ᵥ z j) := by
  have g : ∀ i, π i * ∑ j, ι j * (α j * ρ j) = α i * ρ i := fun i => ext_of_mulVec_single fun l => by
    rw [← mulVec_mulVec, sum_mulVec]
    simp only [← mulVec_mulVec _ (ι _)]
    exact projection_sum_inclusions (fun j => (d.cont_diff_at_smul_fderiv_apply j).one) d.mul_vec_eq_zero_iff_of_intertwining _ i
  refine ⟨_, g, ?_⟩
  have e := d.thi_100 z
  generalize ∑ j, exists_positive_trace_ratio (ι j) *ᵥ z j = ζ at e
  generalize ∑ j, ι j * (α j * ρ j) = γ at g
  refine ⟨fun x => matrix_eq_of_projections_eq d.sum fun j => ?_, ⟨matrix_eq_of_projections_eq d.base_point_free_of_frame_comparison fun j => ?_, weighted_submodule_bot_iff.2 fun φ ψ => joint_projections_injective d.sum fun j => ?_⟩,
    fun y u => d.pow_mul_mem_of_span_mul_le.2 fun j => ?_, fun x u y v => map_coefficients_of_algebra_compatibility v (fun x c => k x c y v) fun j => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.cont_diff_at_smul_fderiv_apply j).proj_comp_smul_add, mulVec_mulVec, Matrix.mul_assoc _ (π j), g]
    exact rectangular_matrix_condition.mul (h j).1 (a j).lie x
  · rw [← Matrix.mul_assoc, matrix_condition_base_change_1 (d.cont_diff_at_smul_fderiv_apply j).proj_comp_smul_add, e, Matrix.mul_assoc, ← matrix_transform_mul_1, g, matrix_transform_mul_1, ← Matrix.mul_assoc, (a j).exists_common_valuation_denominator.1,
      Matrix.zero_mul, Matrix.mul_zero]
  · rw [(d.cont_diff_at_smul_fderiv_apply j).proj_comp_smul_add.exists_integral_commutator_expansion, ← linear_map_comp_rat_mul_vec, ← linear_map_comp_rat_mul_vec, e, weighted_submodule_bot_iff.1 (a j).exists_common_valuation_denominator.2, mulVec_zero]
  · rw [mulVec_add, e, mulVec_mulVec, ← matrix_transform_mul_1, g, matrix_transform_mul_1, ← mulVec_mulVec]
    exact (a j).mem _ ((h j).2 y u)
  · rw [(matrix_condition_base_change_1 (h j).1).exists_integral_commutator_expansion, lifted_matrix_mul_vec]
    exact (a j).ker _ (by rw [mulVec_mulVec, ← g, ← mulVec_mulVec, u, mulVec_zero]) _ ((h j).2 y v)
theorem gram_form_eq_quadratic_of_sum {U₀} {V : ∀ j, RootCorootAxioms (F j).n} (s : D.Sub U₀) (f : ∀ j, CommonFormallyEtaleHypersurfaceChart (F j) (V j)) (h : ∀ j, ∀ x ∈ V j, ∃ u ∈ U₀, π j *ᵥ u = x) :
    CommonFormallyEtaleHypersurfaceChart D U₀ := ⟨s, fun x _ => by
  rw [← shifted_gaussian_sum_le d.sum x]
  refine sum_mem fun j _ => (Submodule.mem_comap (f := (ι j).mulVecLin) (x := π j *ᵥ x)).1
    (Submodule.span_le.2 ?_ ((f j).2 trivial))
  rintro _ ⟨ω, a, v, b, rfl⟩
  obtain ⟨u, c, rfl⟩ := h j v b
  refine Submodule.subset_span ⟨ι j * ω * π j, fun z => ?_, u, c, by simp [Matrix.mul_assoc]⟩
  rw [Matrix.mul_assoc, (d.cont_diff_at_smul_fderiv_apply j).proj_comp_smul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.cont_diff_at_smul_fderiv_apply j).definable_formula_forall_of_reindex,
    Matrix.mul_assoc (ι j), a, ← Matrix.mul_assoc (ι j)]⟩
theorem pre (cm : Lie.complex_matrix_function_condition E) (h : ∀ j, ∃ p : FermionicVacuumRelations (F j) E, p.box_parametrization_principle) : ∃ p : FermionicVacuumRelations D E, p.box_parametrization_principle := by
  choose p hp using h
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun a : Σ j, Fin (p j).m => exists_vector_pair_of_map (J' := D.y₀) ((p a.1).P a.2) (d.cont_diff_at_smul_fderiv_apply a.1).lie_hom_of_commutator
    (by rw [← d.frame_residual]; exact (((d.cont_diff_at_smul_fderiv_apply a.1).derivation_valuation_bound_mono ℝ).definable_formula_forall_of_reindex _).symm)
    (fun i e => (((p a.1).P a.2).mem i).1 (by rw [← ((d.cont_diff_at_smul_fderiv_apply a.1).derivation_valuation_bound_mono ℂ).wei_100 (((p a.1).P a.2).e i), e, mulVec_zero])) rfl
  let s := (finSigmaFinEquiv (n := fun j => (p j).m)).symm
  have c : ∀ a b : Σ j, Fin (p j).m, a ≠ b →
      ((p a.1).U a.2).map (ι a.1).mulVecLin ≤ D.exists_common_valuation_denominator (((p b.1).U b.2).map (ι b.1).mulVecLin) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e _ ⟨u, hu, rfl⟩
    refine mem_matrix_centralizer_iff.2 ?_
    rintro _ ⟨v, wed_100, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, (d.cont_diff_at_smul_fderiv_apply j).inc, ← mulVec_mulVec, ← mulVec_mulVec]
    by_cases t : i = j
    · subst t
      rw [(d.cont_diff_at_smul_fderiv_apply i).wei_100, mem_matrix_centralizer_iff.1 ((p i).sum.2 a b (fun t => e (t ▸ rfl)) hu) v wed_100, mulVec_zero]
    · rw [mulVec_mulVec u, d.mul_vec_eq_zero_iff_of_intertwining j i t, zero_mulVec, mulVec_zero, mulVec_zero]
  refine ⟨⟨_, _, _, _, fun k => Q (s k), cm, ⟨?_, fun i j e => c _ _ (s.injective.ne e)⟩, fun k => ?_⟩, fun k => ?_⟩
  · rw [s.iSup_comp (g := fun a => ((p a.1).U a.2).map (ι a.1).mulVecLin), iSup_sigma, eq_top_iff]
    intro x _
    rw [← shifted_gaussian_sum_le d.sum x]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem j ?_
    exact (Submodule.map_iSup (ι j).mulVecLin (p j).U).le ⟨_, (p j).sum.1.ge trivial, rfl⟩
  · rw [bracket_quadratic_form_le]
    exact ((p _).prime_power_move_estimate _).imp_left (definable_formula_exists_arrays _)
  · simp only [bracket_quadratic_form_le]
    exact hp _ _
end LieDirectSumDecomposition

theorem prod_map_permuted_ratio : intermediate_field_valuation_condition_22 := fun m F => by
  obtain ⟨D, ι, π, d⟩ := exists_lie_direct_sum_decomposition F
  have p := projection_sum_inclusions (fun j => (d.cont_diff_at_smul_fderiv_apply j).one) d.mul_vec_eq_zero_iff_of_intertwining
  refine ⟨D, ι, fun j x => ⟨(d.cont_diff_at_smul_fderiv_apply j).lie_hom_of_commutator x, fun i e => ?_⟩, ⟨fun x y e => funext fun i => ?_, fun x => ⟨_, shifted_gaussian_sum_le d.sum x⟩⟩,
    fun y => d.pow_mul_mem_of_span_mul_le.trans (by simp only [d.thi_100]), fun E => d.pre⟩
  · rw [(d.cont_diff_at_smul_fderiv_apply j).inc, Matrix.mul_assoc, d.mul_vec_eq_zero_iff_of_intertwining j i e, Matrix.mul_zero]
  · exact (p x i).symm.trans ((congrArg _ e).trans (p y i))
theorem exists_alg_hom_of_relations {B : Fin m → IsHypersurfacePresentation} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} (cm : Lie.complex_matrix_function_condition E) (h : ∀ j, G.Hom (B j) (ρ j))
    (s : ∀ j, Function.Surjective (ρ j).mulVec) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0)
    (a : ∀ j, ∃ F α, AffineLieMorphism (B j) F α 0 ∧ CommonFormallyEtaleHypersurfaceChart F (LinearMap.range α.mulVecLin) ∧ ∃ p : FermionicVacuumRelations F E, p.box_parametrization_principle) :
    ∃ D α, AffineLieMorphism G D α 0 ∧ CommonFormallyEtaleHypersurfaceChart D (LinearMap.range α.mulVecLin) ∧ ∃ p : FermionicVacuumRelations D E, p.box_parametrization_principle := by
  choose F α a b c using a
  obtain ⟨D, ι, π, d⟩ := exists_lie_direct_sum_decomposition F
  obtain ⟨γ, g, l⟩ := d.flat_bound_of_surjective_tests h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at l
  refine ⟨D, γ, l, d.gram_form_eq_quadratic_of_sum (range_mul_vec_is_subalgebra l.lie) b ?_, d.pre cm c⟩
  rintro j _ ⟨x, rfl⟩
  obtain ⟨u, rfl⟩ := s j x
  exact ⟨_, ⟨u, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, g, mulVec_mulVec]⟩
end finite_scale_index.Top.U

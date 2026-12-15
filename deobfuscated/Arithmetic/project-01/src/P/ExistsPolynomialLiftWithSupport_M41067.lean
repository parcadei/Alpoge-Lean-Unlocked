import P.HomogeneousGradientEstimate_M24009
import P.ContDiffAndPolynomialOfLinearGenerator_M60878
set_option autoImplicit false

open MvPolynomial Set

namespace UniformPoints_1.FiniteFieldExtension
open UniformPoints_1.BoundedPolynomialRelation (bounded_field_relation)
theorem exists_polynomial_lift_with_support {L μ ν : Type} [Field L] {C : ℕ} {y : ν → L} {e : μ → ν} (he : Function.Injective e) {x : μ → L} (h : y ∘ e = x) {t : L} (v : bounded_field_relation C x t) : bounded_field_relation C y t := by
  obtain ⟨Q, ⟨d, c⟩, v⟩ := v
  refine ⟨rename e Q, ⟨(totalDegree_rename_le _ _).trans d, fun β => ?_⟩, by rw [aeval_rename, h, v]⟩
  by_cases z : (rename e Q).coeff β = 0
  · rw [z]
    exact Nat.zero_le _
  · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero e Q β z
    rw [coeff_rename_mapDomain e he]
    exact c u

open UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J IntermediateField in
theorem uniform_points_of_local_bounds (rel : UniformPoints_1.siegel_family_number_field_valuation_condition) (uniform_points_of_measure_bound : UniformPoints_1.number_field_polynomial_bound_16) (uniform_points_criterion : UniformPoints_1.field_polynomial_hypothesis) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (wd : SmoothHypersurfaces_1.EffectiveForm_1.dedekind_arithmetic_condition_11) (recursive_bound_iff_norm_le : UniformPoints_1.bounded_generators_with_rational_coordinates) : UniformPoints_1.bounded_generators_for_field_embeddings := by
  obtain ⟨c₀, h₀, recursive_bound_iff_norm_le⟩ := recursive_bound_iff_norm_le
  obtain ⟨c₁, h₁, rel⟩ := rel
  obtain ⟨c₂, h₂, uniform_points_of_measure_bound⟩ := uniform_points_of_measure_bound
  refine ⟨fun σ => 4 * (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1) ^ (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1), (BoundedPolynomialRelation.power_series_map_of_derivations h₁ h₂).comp h₀, fun σ => ?_⟩
  obtain ⟨le, recursive_bound_iff_norm_le⟩ := recursive_bound_iff_norm_le σ
  beta_reduce
  generalize c₀ σ = τ at le recursive_bound_iff_norm_le ⊢
  have lc : τ ≤ 4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) := by
    have := BoundedPolynomialRelation.weight_lt_of_boundary_bound (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) le_rfl
    omega
  refine ⟨le.trans lc, ?_⟩
  intro k _ _ _ L W _ _ _ _ N hN X ξ cut gen h_loc_24011 norm_kronecker_eq_mul ne eventually_zero_of_wronskian_eq_zero
  obtain ⟨w, top, H⟩ := recursive_bound_iff_norm_le k L W N hN X ξ cut gen h_loc_24011 norm_kronecker_eq_mul ne
  obtain ⟨j₀⟩ := ne
  have nonarchimedean_sum_le_one_mul : ¬ Algebra.IsAlgebraic k W := fun _ => eventually_zero_of_wronskian_eq_zero (eq_bot_of_isAlgClosed_of_isAlgebraic ⊤)
  obtain ⟨n, z, D₀, m, g, tendsto_padic_of_pow_dvd_sub, du, m0, hm, symmetric_shear_conjugation, tendsto_inv_pow_at_top_zero, r1⟩ := norm_kronecker_eq_mul
  have nN : n ≤ N := by
    obtain ⟨Y, hY⟩ := PrimeToLevelCover.is_transcendence_basis_sum_elim ξ h_loc_24011
    simpa using ((tendsto_padic_of_pow_dvd_sub.1.map' j₀.injective).cardinalMk_le_trdeg.trans hY.cardinalMk_eq_trdeg.ge).trans (Cardinal.mk_set_le Y)
  have fg : extension_valuation_condition k W := PrimeToLevelCover.fg_of_adjoin_ratios_eq_top top
  obtain ⟨Y, hY⟩ := PrimeToLevelCover.is_transcendence_basis_sum_elim w top
  obtain ⟨hn, s, ty⟩ := BoundedPolynomialRelation.exists_common_coordinate_indexing hY tendsto_padic_of_pow_dvd_sub
  obtain ⟨D, exists_valuation_comparison_family, -⟩ := (exists_homogeneous_of_bounded_polynomial k W fg (Fin n) _ ty).1
  obtain ⟨complex_block_matrix, blo_104⟩ := (exists_homogeneous_of_bounded_polynomial k W fg (Fin n) z tendsto_padic_of_pow_dvd_sub).2 _ D exists_valuation_comparison_family
  replace blo_104 := blo_104 D₀ ⟨fg, tendsto_padic_of_pow_dvd_sub, fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply⟩
  have g_of_lefschetz_and_symmetric_operators : ∀ o : Option (Fin n), PairedRepresentationBounds D m (fun _ => 1) (o.elim g (fun i => g * z i) * eval_complexity_bound D z ^ m) := fun o =>
    BoundedPolynomialRelation.homogeneous_relations_change_basis (by cases o; exacts [tendsto_inv_pow_at_top_zero, r1 _]) blo_104
  have pair_eq_code_of_equality := mul_ne_zero symmetric_shear_conjugation (pow_ne_zero m complex_block_matrix)
  have : Nonempty (Fin τ) := ⟨⟨0, by omega⟩⟩
  obtain ⟨π, li⟩ := (Fin.castLE_injective lc).hasLeftInverse
  refine ⟨n, nN.trans hN, m, hm, Sum.elim (w ∘ π) (w ∘ s), fun o => o.elim g (fun i => g * z i) * eval_complexity_bound D z ^ m, fun j => ?_⟩
  obtain ⟨a, b, ha, hb, hw⟩ := H j
  have partial_derivative_relations := rel τ k N (hN.trans le) X L ξ a b (cut.imp fun T h => ⟨fun A u => (h.1 A u).trans le, h.2⟩) gen ha hb
  have exi_122 : aeval ξ b ≠ 0 := fun e => eventually_zero_of_wronskian_eq_zero (top.symm.trans (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by
    rw [(_root_.map_eq_zero j).1 ((hw i).trans (by rw [e, div_zero]))]
    exact zero_mem _)))
  have derivation_residue_set : ∀ θ ∈ map_aeval_eq_zero_of_ker_le k w, ∃ A ≠ (0 : MvPolynomial (Fin (n + 1)) k), A.totalDegree ≤ c₁ τ ∧
      aeval (Fin.cons θ (w ∘ s) : Fin (n + 1) → W) A = 0 := fun θ h_loc_22348 => by
    have sp : ∀ x ∈ map_aeval_eq_zero_of_ker_le k w, j x ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) := fun x h =>
      Submodule.mem_comap.1 <| (Submodule.span_le (p := Submodule.comap j.toLinearMap (Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b)))).2 (range_subset_iff.2 fun i =>
        show j (w i) ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) from Submodule.subset_span ⟨i, (hw i).symm⟩) h
    obtain ⟨A, exists_preimage_of_mem_degree_zero, dA, eA⟩ := partial_derivative_relations (n + 1) (by simpa using hn) (j ∘ Fin.cons θ (w ∘ s))
      (Fin.cases (sp _ h_loc_22348) fun i => sp _ (Submodule.subset_span ⟨s i, rfl⟩)) (BoundedPolynomialRelation.exists_polynomial_relation_of_finrank_lt j ty _)
    exact ⟨A, exists_preimage_of_mem_degree_zero, dA, (_root_.map_eq_zero j).1 ((comp_aeval_apply _ j A).trans eA)⟩
  obtain ⟨d, d0, hd⟩ := uniform_points_of_measure_bound (τ + c₁ τ) τ (by omega) m (by omega) k W fg (Fin n) _ D exists_valuation_comparison_family w (range_comp_subset_range _ _) top fun θ h_loc_22348 =>
    let ⟨_, exists_preimage_of_mem_degree_zero, dA, eA⟩ := derivation_residue_set θ h_loc_22348
    BoundedPolynomialRelation.opt _ _ exists_preimage_of_mem_degree_zero (dA.trans (Nat.le_add_left _ _)) eA
  obtain ⟨κ, -, h1, h2⟩ := BoundedPolynomialRelation.bounded_polynomial_field_transfer (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) j (hN.trans le) hn (by omega) 0 ξ a b ha hb exi_122 w hw s ty.1
    (fun l => (derivation_residue_set _ (Submodule.subset_span ⟨l, rfl⟩)).imp fun A h => ⟨h.1, h.2.1.trans (by omega), h.2.2⟩)
    (fun o => o.elim g (fun i => g * z i) * eval_complexity_bound D z ^ m) d0 fun o => (BoundedPolynomialRelation.cont_diff_and_polynomial_of_linear_generators w _ _ (hd _ fun O bounded_complexity_of_uniform_implication => by
      rcases o with _ | o
      · have := (finite_bound_of_analytic_condition k W fg (Fin n) _ D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication).1.pow m
        rw [mul_one, one_pow, ← pow_mul, Fintype.card_fin] at this
        exact this.mono ((pow_le_pow_left' (log_height_monomials_le_1 (range_comp_subset_range _ _)) _).trans
          (pow_le_pow_right' (one_le_height _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))))
      · exact (g_of_lefschetz_and_symmetric_operators o O bounded_complexity_of_uniform_implication).mono (one_le_pow_of_one_le' (one_le_height _ _) _))).imp fun P h => ⟨h.1.trans (by omega), h.2⟩
  have exists_homogeneous_polynomial_over_algebra : ∀ {μ : Type} [Fintype μ] {C : ℕ} {y : μ → L} {t : L}, bounded_field_relation C y t → SmoothHypersurfaces_1.EffectiveForm_1.Val C y t := fun ⟨Q, h, e⟩ =>
    ⟨Q, (wd _ Q _).1 h.1 h.2, e⟩
  have h3 := fun l => (h1 l).imp (fun ⟨c, c0, v, e⟩ => (⟨c, c0, fun l => exists_homogeneous_polynomial_over_algebra (v l), e⟩ : SmoothHypersurfaces_1.EffectiveForm_1.NaturalScalarFamilyCondition _ _ _))
    fun ⟨t, t0, v, v'⟩ => (⟨t, t0, exists_homogeneous_polynomial_over_algebra v, exists_homogeneous_polynomial_over_algebra v'⟩ : SmoothHypersurfaces_1.EffectiveForm_1.bounded_family_relation _ _ _)
  have he := Function.injective_id.sumMap ((Fin.castLE_injective lc).sumMap (Function.injective_id (α := Fin n)))
    (α := Fin (4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1)))
  have hx : Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim (w ∘ π) (w ∘ s)) ∘ Sum.map id (Sum.map (Fin.castLE lc) id) =
      Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim w (w ∘ s)) := funext fun i => by
    rcases i with i | i | i
    exacts [rfl, congrArg (fun l => j (w l)) (li i), rfl]
  refine ⟨κ, top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨.inl (i.castLE lc), congrArg w (li i)⟩))), ty, ?_,
    ⟨Nat.pos_of_ne_zero fun e => nonarchimedean_sum_le_one_mul (tendsto_padic_of_pow_dvd_sub.isEmpty_iff_isAlgebraic.1 ⟨fun i => by have := i.2; omega⟩), m0, (_root_.map_ne_zero j).2 pair_eq_code_of_equality,
      Sum.forall.2 ⟨fun i => h3 (π i), fun i => h3 (s i)⟩, fun o => let ⟨t, t0, v, v'⟩ := h2 o; ⟨t, t0, exists_homogeneous_polynomial_over_algebra (exists_polynomial_lift_with_support he hx v), exists_homogeneous_polynomial_over_algebra (exists_polynomial_lift_with_support he hx v')⟩⟩,
    fun o p => uniform_points_criterion k W fg (Fin n) _ D exists_valuation_comparison_family m _ p (g_of_lefschetz_and_symmetric_operators o)⟩
  convert tendsto_padic_of_pow_dvd_sub.1 using 2 with i
  exact (div_eq_iff pair_eq_code_of_equality).2 (show g * z i * eval_complexity_bound D z ^ m = _ by ring)
end UniformPoints_1.FiniteFieldExtension

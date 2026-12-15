import P.ExistsAlgebraicPolynomialLift_M29799
import P.MatrixActionMemOfMapsLe_M10249

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4
open SiegelGeometry Matrix Complex MvPolynomial ConePolynomialRelations
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem exists_derivative_of_vanishing {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.NoetherianHeightHypotheses X (F.exists_valuation_comparison_family θ)) {V : Set A}
    (hV : F.Closed_1 X (F.exists_valuation_comparison_family θ) V) : ∃ δ D K, complex_intermediate_field_bound D K ∧ is_relative_polynomial_zero_locus X θ K δ V := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨_, ⟨s, hs, rfl⟩, stable_subspace_of_commuting_span⟩ := hN.wf {Y | ∃ s : Finset (A → ℂ), ↑s ⊆ T ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, by simp, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  choose k P h1 _ h3 using fun f : s => hT (hs f.2)
  obtain ⟨r, e, b, hb, H⟩ := automorphic_subspace.exists_finite_extension_of_closure (Finset.univ.biUnion fun f => (P f).coeffs)
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  refine ⟨Finset.univ.sup k, _, _, ⟨r, b, _, hb, a1, a2, rfl⟩, Set.range P, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    refine ⟨⟨k f, Finset.le_sup (Finset.mem_univ f), h1 f⟩, fun m => ?_⟩
    by_cases h0 : (P f).coeff m = 0
    · rw [h0]
      exact IntermediateField.zero_mem _
    · exact IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, coeff_mem_coeffs m h0⟩)
  · ext τ
    refine and_congr_right fun hτ => ⟨?_, fun h f hf => ?_⟩
    · rintro h _ ⟨f, rfl⟩
      exact (congrFun (h3 f) τ).symm.trans (h f (hs f.2))
    · exact (stable_subspace_of_commuting_span ⟨insert f s, by simpa [Set.insert_subset_iff, hf] using hs, rfl⟩
        (fun x hx => ⟨hx.1, fun f' hf' => hx.2 f' (Finset.mem_insert_of_mem hf')⟩)
        ⟨hτ, fun f' hf' => (congrFun (h3 ⟨f', hf'⟩) τ).trans (h _ ⟨_, rfl⟩)⟩).2 f (Finset.mem_insert_self f s)

theorem theta_level_transform_bound (f : ThetaLevelHypotheses) {M N : ℕ} {𝒯} {c C ω : ℝ} (hl : Sig_100 g M 𝒯) {Γ : Subgroup (GermExpressionBound g)} (hΓ : Over Γ M)
    (h_loc_10644 : ∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ)) (hS : matrix_transform_bounds g c C) {S : Set (WittCoordinateLift g)} (h : bounded_witt_lifts M S N)
    (hω : C * N ^ 2 ≤ ω) : subgroup_growth_condition_1 Γ ω (mem_of_iterate_smul_relation Γ S) := by
  obtain ⟨𝔥, τ, hA, hD, rfl⟩ := h
  obtain ⟨γ, hγ⟩ := h_loc_10644 τ hA.1
  obtain ⟨hcj, -, h_mem_588⟩ := f.siegel_group_condition g _ ((f.matrix_nondegenerate g).2.1 γ).1
  obtain ⟨h_arg_9587, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_mem_588 𝔥 h_arg_9587 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hτ τ hA.1
  rw [← funext ((f.matrix_nondegenerate g).1 γ.1)] at hadm hws
  obtain ⟨h_loc_12790, hdom, -⟩ := (f.siegel_matrix_data g _).2.1 h_arg_9587 (hadm hA)
  have hD' := hden γ rfl N hD
  obtain ⟨v, hb, wed_100⟩ := hS h_arg_9587 _ N hγ h_loc_12790 hD'
  have hs : ∀ (q : power_series_order_ideal g × power_series_order_ideal g) i j, cont_diff_at_complex_linear_apply v (single q.1 q.2 1) i j = v (i, j) q := fun q i j => by
    rw [cont_diff_at_complex_linear_apply, Matrix.of_apply, Finset.sum_eq_single q (fun q' _ h => by
      rw [single_apply_of_ne _ _ _ _ _ fun h' => h (Prod.ext h'.1.symm h'.2.symm), mul_zero]) (by simp)]
    simp
  refine ⟨γ⁻¹, h_arg_9587, ?_, fun A hA' => ?_⟩
  · rw [iterate_relation_of_nondegenerate f.matrix_nondegenerate hl hΓ fun _ h => h.1, hdom, ← hws, ← ((f.siegel_matrix_data g τ).2.1 𝔥 hA).2.1, Set.image_image,
      Set.image_congr fun x hx => inverse_arithmetic_action f.matrix_nondegenerate γ hx.1, Set.image_id']
  · have h1 := ((f.lie_trace_nondegenerate_1 g h_arg_9587 _ h_loc_12790).2.2.2.2.2 N v ⟨hD'.1, wed_100⟩).2.1 (toR A) (Submodule.subset_span ⟨A, hA', rfl⟩)
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hD'.1.ne'
    have e : A = ∑ q : power_series_order_ideal g × power_series_order_ideal g, (A q.1 q.2 / N) • exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v (single q.1 q.2 1)) := by
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [cont_diff_at_complex_linear_apply, toR, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h2
      have h3 : ∑ q : power_series_order_ideal g × power_series_order_ideal g, (v (i, j) q : ℚ) * A q.1 q.2 = N * A i j := by exact_mod_cast h2
      simp only [Matrix.sum_apply, Matrix.smul_apply, exists_derivation_over_algebraic_extension, Matrix.map_apply, hs, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div,
        mul_comm (A _ _), h3]
      rw [mul_div_cancel_left₀ _ hN]
    rw [e]
    refine sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(wed_100 _).1, _, rfl, fun i j => ?_⟩)
    rw [hs]
    exact (hb _ _).trans hω

end PolynomialMatrix_4

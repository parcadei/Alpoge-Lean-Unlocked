import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace valuation_subring_of_trace_realization

theorem atlas_invariant_under_adjoint {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (β : S.monodromy_comparison_condition) : M.Pol_101 (S.adj_100 β) = M.Pol_101 β := by
  ext a
  simp only [AnalyticLocalSection.Pol_101, AnalyticLocalSection.Over, S.pointwise_refl_eq_1, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem map_smul_single {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} (κ : Fin ρ → Ω) (g : F) (j : Fin ρ) :
    lie_representation_of_adjoint_generation κ (g • ((Pi.single j 1 : Fin ρ → F), (0 : F))) = (algebraMap Ω F (κ j) * g, 0) := by
  simp [lie_representation_of_adjoint_generation, Pi.single_apply, Algebra.smul_def]

theorem weighted_sum_div_identity {F : Type} [Field F] {ρ : ℕ} (minpoly_estimate x g q τ : F) (a l : Fin ρ → F) (hτ : τ ≠ 0) :
    ∑ j, a j * (minpoly_estimate * (x / g * l j)) = minpoly_estimate * x * (q / g) + minpoly_estimate * (x * (τ * (∑ j, a j * l j - q) / g) / τ) := by
  have h : ∑ j, a j * (minpoly_estimate * (x / g * l j)) = minpoly_estimate * x / g * ∑ j, a j * l j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  by_cases hg : g = 0
  · simp [hg]
  · field_simp
    ring

theorem normalized_pair_eq_derivative_or_zero {F : Type} [Field F] (a D : F → F) (p q : F) (hq : q = a p / D p) :
    (q / (p / D p), 1 / (p / D p)) = det_linear_evaluations_eq_det_mul_det a D p ∨ (q / (p / D p), 1 / (p / D p)) = 0 := by
  by_cases hp : p = 0
  · right; simp [hp]
  by_cases hD : D p = 0
  · right; simp [hD]
  left
  subst hq
  simp only [det_linear_evaluations_eq_det_mul_det, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp

theorem normalized_pair_derivative_formula {F : Type} [Field F] (a D : F → F) (φ q gen k τ : F) (hτ : τ ≠ 0) (hφ : φ ≠ 0) (hD : D φ ≠ 0)
    (hk : k = τ * (a φ - q * D φ)) :
    (q / gen, 1 / gen) = (φ * (gen * D φ)⁻¹) • det_linear_evaluations_eq_det_mul_det a D φ - (k * (gen * D φ)⁻¹ / τ, 0) := by
  by_cases hg : gen = 0
  · simp [hg]
  subst hk
  simp only [det_linear_evaluations_eq_det_mul_det, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp

end valuation_subring_of_trace_realization

open valuation_subring_of_trace_realization in
theorem valuation_intermediate_field_bound_1 : intermediate_valuation_lifting_1 := by
  intro k transcendence_basis_specialization_step L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV i hi
  obtain ⟨β, hβ⟩ := transcendence_basis_specialization_step.centre L Ω F t hB E.X b S M hP.model.pre V hV
  set τ : Ω := t - algebraMap L Ω c with h_arg_5288
  obtain ⟨exists_continuous_polynomial_divided_difference, hdt, hdc, hlift⟩ := hE.lift
  have h_loc_5726 : exists_continuous_polynomial_divided_difference τ = 1 := by simp [h_arg_5288, hdt, hdc]
  have h_le_4907 : τ ≠ 0 := fun h => by simp [h] at h_loc_5726
  have h_ne_zero_179 : algebraMap Ω F τ ≠ 0 := by simpa using h_le_4907
  have h_mem_772 : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, h_loc_5726, map_one]
  have h_loc_13017 : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have h_mem_949 : G β ≠ 0 := hG.exists_finite_bihomogeneous_relations.ne β
  obtain ⟨i', hi', hs⟩ := Finset.exists_mem_eq_sup d ⟨i, hi⟩ fun i => V.valuation i.s
  have log_height_le_of_size_bound : V.valuation i'.s = V.valuation (G β) := by
    rw [← hs]; exact hd.size β V hβ
  have hs0 : i'.s ≠ 0 := by
    intro h; rw [h, map_zero, eq_comm, map_eq_zero] at log_height_le_of_size_bound; exact h_mem_949 log_height_le_of_size_bound
  have hu : G β / i'.s ∈ V := (valuation_aeval_le_pow V hs0).1 log_height_le_of_size_bound.ge
  set T : Submodule V (F × F) :=
    Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • det_linear_evaluations_eq_det_mul_det E.a E.X.D i''.φ} with hT
  have hdl : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, (G β * z) • det_linear_evaluations_eq_det_mul_det E.a E.X.D φ ∈ T := by
    rintro φ ⟨j, hj, rfl⟩ z hz
    have hmem : i'.s • det_linear_evaluations_eq_det_mul_det E.a E.X.D j.φ ∈ T := Submodule.subset_span ⟨i', hi', j, hj, rfl⟩
    have := T.smul_mem (⟨G β / i'.s * z, mul_mem hu hz⟩ : V) hmem
    convert this using 1
    change _ = (G β / i'.s * z) • i'.s • det_linear_evaluations_eq_det_mul_det E.a E.X.D j.φ
    rw [smul_smul]
    congr 1
    field_simp
  have hcst : ∀ z ∈ V, (G β * (z / algebraMap Ω F τ), (0 : F)) ∈ T := by
    intro z hz
    obtain ⟨j, hj, h_arg_3752⟩ := hd.base
    have := hdl _ ⟨j, hj, h_arg_3752⟩ z hz
    convert this using 1
    simp only [det_linear_evaluations_eq_det_mul_det, h_mem_772, h_loc_13017, Prod.smul_mk, smul_eq_mul, zero_div, mul_zero]
    congr 1
    ring
  have hV' : ∀ β', (β' = β ∨ β' = S.adj_100 β) → ∀ a ∈ M.Pol_101 β', a ∈ V := by
    rintro β' (rfl | rfl) a ha
    · exact hβ a ha
    · exact hβ a (by rwa [atlas_invariant_under_adjoint] at ha)
  have h_loc_6259 : ∀ β', (β' = β ∨ β' = S.adj_100 β) → lie_representation_of_adjoint_generation E.κ (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β') ∈ T := by
    intro β' hβ'
    have hO := hV' β' hβ'
    have hxx : indexed_univariate_polynomial M P β' ∈ V := by
      unfold indexed_univariate_polynomial; split_ifs
      · exact hO _ (hP.model.par β').1
      · exact V.one_mem
    set p := M.par β' with h_loc_5588
    set q := E.a p / E.X.D p with h_arg_1052
    set gen := M.gen E.X β' with h_arg_8440
    set A : F := ∑ j, E.κ j • lam β' j with h_arg_14139
    have hw0 := hO _ (hc.lift β')
    set wei_121 := τ • (A - q) / gen with h_arg_11149
    have hsplit : lie_representation_of_adjoint_generation E.κ (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β') =
        (G β * indexed_univariate_polynomial M P β') • (q / gen, 1 / gen) + (G β * (indexed_univariate_polynomial M P β' * wei_121 / algebraMap Ω F τ), 0) := by
      simp only [lie_representation_of_adjoint_generation, exists_uniform_exponent_for_matrix_coefficients, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, add_zero, Pi.smul_apply]
      rw [h_arg_11149, Algebra.smul_def]
      refine Prod.ext ?_ ?_
      · simp only [Algebra.smul_def, h_arg_14139]
        exact weighted_sum_div_identity _ _ _ _ _ _ _ h_ne_zero_179
      · ring
    rw [hsplit]
    refine T.add_mem ?_ (by simpa [mul_div_assoc] using hcst _ (mul_mem hxx hw0))
    by_cases hn : β' ∈ S.filtration_data_of_injective_cast
    · have hgen : gen = p / E.X.D p := by simp [h_arg_8440, AnalyticLocalSection.gen, hn, h_loc_5588]
      rcases normalized_pair_eq_derivative_or_zero E.a E.X.D p q h_arg_1052 with h | h
      · rw [hgen, h]
        obtain ⟨j, hj, h_arg_3752⟩ := hd.node β' hn
        exact hdl _ ⟨j, hj, h_arg_3752⟩ _ hxx
      · rw [hgen, h, smul_zero]; exact T.zero_mem
    · obtain ⟨j, hj, h_mem_1838, h_loc_5542, -, hinv⟩ := hd.smooth β' hn
      have hk := hO _ (hc.keep β' j.φ h_mem_1838)
      have h_le_170 : j.φ ≠ 0 := fun h => h_loc_5542 (by simp [h])
      rw [normalized_pair_derivative_formula E.a E.X.D j.φ q gen (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) h_ne_zero_179 h_le_170 h_loc_5542
        (Algebra.smul_def _ _)]
      rw [smul_sub]
      refine T.sub_mem ?_ ?_
      · rw [smul_smul, mul_assoc]
        exact hdl _ ⟨j, hj, rfl⟩ _ (mul_mem hxx (mul_mem (hO _ h_mem_1838) (hO _ hinv)))
      · have := hcst _ (mul_mem hxx (mul_mem hk (hO _ hinv)))
        convert this using 1
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
        congr 1
        ring
  have hgen : ∀ x ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {exists_uniform_exponent_for_matrix_coefficients E.X M P lam β, exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β)}), lie_representation_of_adjoint_generation E.κ x ∈ T := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨j, rfl⟩ | hx
    · rw [map_smul_single]
      have := hcst _ (hV (τ * E.κ j) (hc.base j))
      convert this using 1
      congr 1
      rw [map_mul]
      field_simp
    · rcases hx with rfl | rfl
      · exact h_loc_6259 β (.inl rfl)
      · exact h_loc_6259 _ (.inr rfl)
  have hmem : i.g ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  rw [hd.span β V hβ] at hmem
  suffices h : ∀ x ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {exists_uniform_exponent_for_matrix_coefficients E.X M P lam β, exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β)})), lie_representation_of_adjoint_generation E.κ x ∈ T from h _ hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero =>
    have h0 : lie_representation_of_adjoint_generation E.κ (0 : GermExpressionBound F ρ) = 0 := by ext <;> simp [lie_representation_of_adjoint_generation]
    rw [h0]
    exact T.zero_mem
  | add x y _ _ hx hy => rw [← adjoint_generation_eq, map_add]; exact T.add_mem hx hy
  | smul a x _ hx =>
    have : lie_representation_of_adjoint_generation E.κ (a • x) = a • lie_representation_of_adjoint_generation E.κ x := by
      change germ_pair_linear_map E.κ ((a : F) • x) = (a : F) • germ_pair_linear_map E.κ x
      exact map_smul _ _ _
    rw [this]; exact T.smul_mem a hx

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces

import P.ExistsNormalizedGenericPoint_M39023

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.S
open SiegelGeometry.F PolynomialMatrix_4 PolynomialMatrix_4.complex_intermediate_field_bound PolynomialMatrix_4.differential_coordinate_value PolynomialMatrix_4.finite_family_element MvPolynomial IntermediateField
open SiegelGeometry (HomogeneousEliminationData)

theorem projective_image_of_spec (f : ThetaLevelHypotheses) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {is_subalgebra_orbit_image : Set A → Prop}
    {sp : A → Set A} {BoundedCoefficientFamily : Set A → ℕ → Prop} {ζ : ℂ} (hM : ProjectiveImageCriterion X θ 𝒯) (hS : Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ) (hζ : ζ ∈ Alg_100)
    {S : Set A} (h : is_subalgebra_orbit_image S) {w n : ℕ} (hw : dim X (exists_valuation_comparison_family θ) S = w)
    (hn : ∀ (c₀ : κ) (j : Fin w → κ) (s : Fin w → ℂ),
      (exists_intermediate_field_with_indep_generators θ c₀ '' {τ ∈ S | θ τ c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ τ ∘ j = s}).Countable → ∀ Q : Finset A,
      (∀ p ∈ Q, p ∈ S ∧ θ p c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ p ∘ j = s) → (∀ p ∈ Q, ∀ q ∈ Q, HomogeneousEliminationData (θ p) (θ q) → p = q) → Q.card ≤ n)
    (c : Fin (w + 2) → κ) : ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ CommonFormallyEtaleHypersurfaceChart Alg_100 ((w + 1) * n + 1) P ∧
      ∀ τ ∈ S, eval (θ τ ∘ c) P = 0 := by
  classical
  have hac : IsAlgClosed Alg_100 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hK : Countable Alg_100 := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hN := f.symplectic_shift A X (exists_valuation_comparison_family θ) (f.siegel_finiteness A κ X θ 𝒯 hM).1
  obtain ⟨sum_mul_map_sub_sum, transfer_definable_iff_from_distinguished_model⟩ := hS.sub S h
  have cl := ((f.level_subgroup_1 A κ X θ).1 S sum_mul_map_sub_sum.1).2.1 _ transfer_definable_iff_from_distinguished_model
  have sub : S ⊆ X := by obtain ⟨T, -, e⟩ := cl; rw [e]; exact Set.sep_subset _ _
  have separating_coordinates_smul : ∀ τ ∈ S, exists_column_choice_for_det_product X θ Alg_100 τ ⊆ S := fun τ hτ y hy => by
    obtain ⟨T, hT, e⟩ := cl
    rw [e] at hτ ⊢
    exact ⟨hy.1, fun u hu => hy.2 u (hT hu) (hτ.2 u hu)⟩
  have p2 := fun τ hτ => ((f.binary_polynomial_1 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 Alg_100 hac τ (sub hτ)).2
  obtain ⟨p, hp, hl⟩ := (f.binary_polynomial_1 A κ X θ 𝒯 hM).1 S Alg_100 sum_mul_map_sub_sum (Set.countable_coe_iff.1 hK)
  have alg : ∀ c₀ (j : Fin w → κ) s, AlgebraicIndependent Alg_100 s → ∀ τ ∈ S, θ τ c₀ ≠ 0 → exists_intermediate_field_with_indep_generators θ c₀ τ ∘ j = s → ∀ a,
      exists_intermediate_field_with_indep_generators θ c₀ τ a ∈ algebraicClosure (adjoin_complex_parameters Alg_100 1 s) ℂ := fun c₀ j s hs τ hτ hc e a => by
    refine mem_algebraic_closure_of_dependent (K := Alg_100) s
      (fun k hk => isAlgebraic_algebraMap (⟨k, le_adjoin_complex_parameters s hk⟩ : adjoin_complex_parameters Alg_100 1 s)) (parameter_mem_adjoin _) hs _ fun hi => ?_
    have h1 := ((p2 τ hτ c₀ hc).2 _).2 ⟨Fin.cons a j, by rw [Fin.comp_cons, e]; exact hi⟩
    have h2 := hN.2.2.2.1 _ _ (separating_coordinates_smul τ hτ)
    omega
  have deg : ∀ c₀ (j : Fin w → κ), θ p c₀ ≠ 0 → AlgebraicIndependent Alg_100 (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j) →
      complex_polynomial_ideal_degree_condition (adjoin_complex_parameters Alg_100 1 (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j)) n (θ p) := fun c₀ j hc hs => by
    have hE := countable_adjoin_complex_parameters (K := Alg_100) (ζ := 1) (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j)
    obtain ⟨d, σ, s1, -, ⟨L, a1, a2, a3⟩, s2⟩ := (f.siegel_algebra_condition_1 _ hE).2.2 κ (θ p) (hM.ne p (sub hp)) fun c₁ a => by
      rw [← local_approximation_bound.frame_representative_ratio hc]
      exact mem_algebraicClosure_iff.1 (div_mem (alg c₀ j _ hs p hp hc rfl a) (alg c₀ j _ hs p hp hc rfl c₁))
    have z := fun i => s1 i ζ (le_adjoin_complex_parameters _ hζ)
    choose q hq _ using fun i => hS.exists_independent_descent (σ i) (z i) p (sub hp)
    have inj : ∀ i i', HomogeneousEliminationData (θ (q i)) (θ (q i')) → i = i' := fun i i' e =>
      s2 i i' (homogeneous_elimination_transfer_2 (hq i).2.2 (hq i').2.2 e)
    refine ⟨L, a1, a2.trans ?_, a3⟩
    have := hn c₀ j (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j) ((Set.countable_pi (s := fun _ : κ =>
        ((algebraicClosure (adjoin_complex_parameters Alg_100 1 (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j)) ℂ).toSubfield : Set ℂ))
        fun _ => Set.countable_coe_iff.1 (countable_algebraic_closure_1 _)).mono (by
          rintro _ ⟨τ, b, rfl⟩ a
          exact alg c₀ j _ hs τ b.1 b.2.1 b.2.2 a)) (Finset.univ.image q)
      (Finset.forall_mem_image.2 fun i _ => by
        obtain ⟨a, a0, e⟩ := (hq i).2.2
        have e' : ∀ c, θ (q i) c = a * σ i (θ p c) := fun c => by simpa using congrFun e c
        refine ⟨(((((f.finite_place_chordal_laws A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hS).2.2 (σ i) (z i)).2 p (q i) (hq i)).2 _
          fun y hy => s1 i y (le_adjoin_complex_parameters _ hy)).2 S cl).1.1 hp, ?_, funext fun k => ?_⟩
        · rw [e']; exact mul_ne_zero a0 ((map_ne_zero _).2 hc)
        · have := s1 i _ (parameter_mem_adjoin (K := Alg_100) (ζ := 1) (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j) k)
          simp only [Function.comp, exists_intermediate_field_with_indep_generators, map_div₀] at this ⊢
          rw [e', e', mul_div_mul_left _ _ a0, this])
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ e => congrArg q (inj i i' e))
    rwa [Finset.card_image_of_injective _ fun i i' e => inj i i' ⟨1, one_ne_zero, by rw [e, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin] at this
  have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) Alg_100), P ≠ 0 ∧ k ≤ (w + 1) * n + 1 ∧
      P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap Alg_100 ℂ) (rename c P)) = 0 := by
    by_cases hc : θ p (c 0) = 0
    · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
    obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := exists_relation_of_general_position (A := Alg_100) (n := 1 * n) (exists_intermediate_field_with_indep_generators θ (c 0) p)
      (((p2 p hp _ hc).2 w).1 (hw.ge.trans (hN.2.2.2.1 _ _ hl))) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := deg _ j hc hj
        exact general_position_trans (general_position_adjoin_parameters one_pos (one_pow 1) _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap Alg_100 _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
      (c ∘ Fin.succ)
    obtain ⟨P, p1, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_group_hom_of_mul_on_points R r1
    refine ⟨_, P, p1, (r2.trans (by rw [one_mul])).trans (Nat.le_succ _), projection_eq_of_bracket_eq_zero, ?_⟩
    rw [← local_approximation_bound.normalized_frame_eval_eq_zero_iff (projection_eq_of_bracket_eq_zero.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← add_le_mul_add_div, ← transpose_mul_form_eq_form_mul]
    congr 2
    funext i
    exact Fin.cases (div_self hc) (fun _ => rfl) i
  obtain ⟨k, P, p1, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := this
  refine ⟨map (algebraMap Alg_100 ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap Alg_100 ℂ).injective)).2 p1,
    ⟨⟨k, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
  rw [← eval_rename, ← map_rename]
  exact (hl hτ).2 _ ⟨k, _, transpose_mul_form_eq_form_mul.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact Subtype.prop _, rfl⟩ closed_pair_orbit_bound

end differentiable_function_integral_estimate.S

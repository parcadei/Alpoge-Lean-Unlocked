import P.AlgebraicIndependentOfAdjoinEqTop_M29067
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.PolynomialMatrixEvaluation_1
open Matrix Filter Topology finite_scale_index.L Polynomial
variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {F K : Type} [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] {π : transform_compatible D.n F}
  {α : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {x : complex_coordinate_condition D.n ℚ}

theorem projective_realization_bound (q : ℚ) : algebraMap F K (algebraMap ℚ F q) = algebraMap ℚ K q :=
  DFunLike.congr_fun (Subsingleton.elim ((algebraMap F K).comp (algebraMap ℚ F)) (algebraMap ℚ K)) q
theorem map_rational_matrix_scalar_extension (a : transform_compatible D.n ℚ) : (algebraMap F K).mapMatrix (minpoly_eq_of_monic_irreducible F a) = minpoly_eq_of_monic_irreducible K a := Matrix.ext fun _ _ => projective_realization_bound _
theorem mem_adjoin_iff_exists_preimage (h : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (complex_coordinate_condition D.n ℚ)))) (W : Submodule K (complex_coordinate_condition D.n K))
    (hW : ∀ x ∈ U, algebraMap ℚ K ∘ x ∈ W) : ∀ x, (algebraMap F K).mapMatrix π *ᵥ x ∈ W :=
  top (W.comap (mulVecLin _)) (algebraMap F K) fun x => by
    show (algebraMap F K).mapMatrix π *ᵥ (algebraMap F K ∘ x) ∈ W
    rw [map_matrix_mul_vec_1]
    refine Submodule.span_le (p := (W.restrictScalars F).comap ((Algebra.linearMap F K).compLeft _)) |>.2 ?_ (h x)
    rintro _ ⟨z, hz, rfl⟩
    show algebraMap F K ∘ algebraMap ℚ F ∘ z ∈ W
    rw [show algebraMap F K ∘ algebraMap ℚ F ∘ z = algebraMap ℚ K ∘ z from funext fun _ => projective_realization_bound _]
    exact hW z hz
theorem exp_ad_mem_closure (h : HasComplexityBound D α y x) : ∃ P : ℚ[X], α = aeval (ad D.L ℚ x) P := by
  have := h.2.2.2.2.le (Algebra.self_mem_adjoin_singleton ℚ α)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem lift_zero_blocks (h : HasComplexityBound D α y x) : ∃ P : ℚ[X], ad D.L ℚ x = aeval α P := by
  have := h.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem aeval_mem_adjoin_of_coeff_mem {c} (h : c ∈ matrix_analytic_at D K) (P : ℚ[X]) : aeval c P ∈ matrix_analytic_at D K :=
  Algebra.adjoin_le (S := (matrix_analytic_at D K).restrictScalars ℚ) (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℚ c)
theorem denominator_mem_bounded_indices (h : HasComplexityBound D α y x) : minpoly_eq_of_monic_irreducible K α ∈ matrix_analytic_at D K := by
  obtain ⟨P, rfl⟩ := exp_ad_mem_closure h
  rw [← aeval_algHom_apply, adjoint_base_change]
  exact aeval_mem_adjoin_of_coeff_mem (lie_submodule_of_normalizer_reduction _) P
theorem cont_diff_and_polynomial_of_linear_generators {p c c' : transform_compatible D.n K} (ψ χ : transform_compatible D.n K →ₗ[K] transform_compatible D.n K) (h : ∀ m, ψ (p * c ^ m) = χ (p * c' ^ m)) (P : ℚ[X]) :
    ψ (p * aeval c P) = χ (p * aeval c' P) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | monomial m a => simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, LinearMap.map_smul_of_tower, h]

theorem canonical_height_estimate_of_hypotheses (el : orthogonal_splitting_polynomial_estimate) (mul_mem_both : arithmetic_polynomial_condition_91) : fixed_point_of_field_action_compatibility := by
  intro D U F K _ _ _ _ _ π t s h1 h2 c hc S hS O hO p 𝒜 B
  have cF : ind_102 π := ⟨h1, fun x => (h2 x).1, fun x => (h2 x).2.1⟩
  have submodule_size_bound : ind_102 p := cF.map (algebraMap F K)
  have G : ∀ W : Submodule K (complex_coordinate_condition D.n K), (∀ x ∈ W, ∀ y ∈ W, ad D.L K x *ᵥ y ∈ W) → (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, HasComplexityBound D α y x →
      algebraMap ℚ K ∘ x ∈ W) → ∀ x, p *ᵥ x ∈ W := fun W a b => mem_adjoin_iff_exists_preimage (fun x => (h2 x).2.2) W
    (gen el t s hc hS hO W a fun α y hy x e o => b α ⟨⟨y, hy, x, e⟩, o⟩ y hy x e)
  refine ⟨fun z az hz zp => ?_, fun ℰ δ δ' ρ h_loc_20604 mδ nd hρ tr => ?_⟩
  · have graded_coordinate_value := (isUnit_iff_isUnit_det _).2 az.1
    have := G (LinearMap.eqLocus (mulVecLin (z * p)) (mulVecLin p)) (fun x a y b => ?_) fun α a y _ x e => ad_injective (D := D) ?_
    · refine mulVec_injective (funext fun x => ?_)
      have : (z * p) *ᵥ p *ᵥ x = p *ᵥ p *ᵥ x := this x
      rwa [mulVec_mulVec, mulVec_mulVec, mul_assoc, submodule_size_bound.id] at this
    · have a : (z * p) *ᵥ x = p *ᵥ x := a
      have b : (z * p) *ᵥ y = p *ᵥ y := b
      show (z * p) *ᵥ _ = p *ᵥ _
      rw [← mulVec_mulVec] at a b ⊢
      rw [submodule_size_bound.exists_integral_commutator_expansion, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion az.2, a, b]
    · obtain ⟨P, hP⟩ := lift_zero_blocks e
      have m := denominator_mem_bounded_indices (K := K) e
      have := cont_diff_and_polynomial_of_linear_generators (p := p) (c := minpoly_eq_of_monic_irreducible K α) (c' := minpoly_eq_of_monic_irreducible K α) (LinearMap.mulLeft K z) (LinearMap.mulRight K z) (fun k => by
        show z * _ = _ * z
        induction k with
        | zero => rw [pow_zero, mul_one, zp]
        | succ k ih => rw [pow_succ', submodule_size_bound.mul m, ← mul_assoc, show z * (p * minpoly_eq_of_monic_irreducible K α) = p * minpoly_eq_of_monic_irreducible K α * z from hz α a, mul_assoc, ih, ← mul_assoc]) P
      rw [aeval_algHom_apply, ← hP, adjoint_base_change, submodule_size_bound.l] at this
      show ad D.L K ((z * p) *ᵥ _) = ad D.L K (p *ᵥ _)
      rw [← mulVec_mulVec]
      exact graded_coordinate_value.mul_right_cancel ((az.2 _).symm.trans this)
  rcases Nat.eq_zero_or_pos D.n with n0 | n0
  · haveI : IsEmpty (Fin D.n) := by rw [n0]; infer_instance
    exact ⟨1, ⟨by simp, fun _ => Subsingleton.elim _ _⟩, Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  let ι := {w : List (transform_compatible D.n ℚ) // (∀ α ∈ w, α ∈ 𝒜) ∧ w.length ≤ D.n ^ 2}
  have monodromy_sup : ∀ w : List (transform_compatible D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → minpoly_eq_of_monic_irreducible F w.prod ∈ matrix_analytic_at D F := fun w a => by
    rw [map_list_prod]
    exact list_prod_mem fun b hb => by
      obtain ⟨α, m, rfl⟩ := List.mem_map.1 hb
      obtain ⟨⟨y, -, x, e⟩, -⟩ := a α m
      exact denominator_mem_bounded_indices e
  have rc : ∀ α ∈ 𝒜, ∃ c ∈ matrix_analytic_at D K, ρ α = p * c := fun α a => by
    obtain ⟨y, hy, x, e⟩ := a.1
    obtain ⟨x', h⟩ := hρ α a y hy x e
    obtain ⟨P, hP⟩ := exp_ad_mem_closure e
    exact ⟨_, aeval_mem_adjoin_of_coeff_mem (lie_submodule_of_normalizer_reduction x') P, (h P).1 hP⟩
  have signed_coordinate_entry_1 : ∀ w : List (transform_compatible D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → ∃ c ∈ matrix_analytic_at D K, p * (w.map ρ).prod = p * c := fun w => by
    induction w with
    | nil => exact fun _ => ⟨1, one_mem _, rfl⟩
    | cons α w ih =>
      intro a
      obtain ⟨c, c1, c2⟩ := rc α (a α List.mem_cons_self)
      obtain ⟨d, d1, d2⟩ := ih fun y hy => a y (List.mem_cons_of_mem _ hy)
      exact ⟨c * d, mul_mem c1 d1, by
        rw [List.map_cons, List.prod_cons, c2, ← mul_assoc, ← mul_assoc, submodule_size_bound.id, mul_assoc, submodule_size_bound.mul c1, d2, ← submodule_size_bound.mul c1]⟩
  let a := fun w : List (transform_compatible D.n ℚ) => π * minpoly_eq_of_monic_irreducible F w.prod
  let a' := fun w : List (transform_compatible D.n ℚ) => p * (w.map ρ).prod
  have am : ∀ w v, (∀ α ∈ w, α ∈ 𝒜) → a w * a v = a (w ++ v) ∧ a' w * a' v = a' (w ++ v) := fun w v m =>
    ⟨by simp only [a]; rw [List.prod_append, map_mul, cF.mul (monodromy_sup w m)], by
      obtain ⟨c, c1, c2⟩ := signed_coordinate_entry_1 w m
      simp only [a']
      rw [List.map_append, List.prod_append, ← mul_assoc p, c2, ← submodule_size_bound.mul c1, mul_assoc]⟩
  have red : ∀ B₁ ≤ matrix_analytic_at D F, (∀ x, ad D.L F (π *ᵥ x) ∈ B₁) → ∀ c ∈ matrix_analytic_at D F, ∃ b ∈ B₁, π * b = π * c := fun B₁ le h c hc =>
    cF.algebraic_independent_of_adjoin_eq_top ((Subalgebra.toSubmodule B₁).map (LinearMap.mulLeft F π)) ⟨1, one_mem B₁, mul_one π⟩
      (fun x => ⟨_, h x, by rw [← cF.l]; exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) h1)⟩)
      (fun _ _ _ _ ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ ⟨v, v1, v2⟩ => ⟨u * v, B₁.mul_mem u1 v1, by rw [← mem_subfield_of_algebraic_sequence, ← v2]; exact cF.mul (le u1) v⟩) hc
  have sp : ∀ c ∈ matrix_analytic_at D F, π * c ∈ Submodule.span F (Set.range fun w : ι => a w.1) := fun c m => by
    obtain ⟨b, evr_100, blm_100⟩ := red (Algebra.adjoin F (minpoly_eq_of_monic_irreducible F '' 𝒜)) (Algebra.adjoin_le (by
      rintro _ ⟨α, ⟨⟨y, -, x, e⟩, -⟩, rfl⟩; exact denominator_mem_bounded_indices e)) (mem_adjoin_iff_exists_preimage (K := F) (fun x => (h2 x).2.2)
        ((Subalgebra.toSubmodule (Algebra.adjoin F (minpoly_eq_of_monic_irreducible F '' 𝒜))).comap (matrix_to_derivation_polynomial D.L F)) (gen el t s hc hS hO _ (fun x hx y hy => by
          show ad D.L F _ ∈ Algebra.adjoin F (minpoly_eq_of_monic_irreducible F '' 𝒜)
          rw [ad_mul_vec_eq_commutator]; exact sub_mem (mul_mem hx hy) (mul_mem hy hx)) fun α y hy x e o => by
          show ad D.L F _ ∈ Algebra.adjoin F (minpoly_eq_of_monic_irreducible F '' 𝒜)
          rw [← adjoint_base_change]
          exact map_mem_of_mem_adjoin_2 _ (fun b k => by
            rw [show b = α from k]
            exact Algebra.subset_adjoin (Set.mem_image_of_mem _ (show α ∈ 𝒜 from ⟨⟨y, hy, x, e⟩, o⟩)))
            (e.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)))) c m
    rw [← blm_100]
    refine Submodule.span_le (p := (Submodule.span F (Set.range fun w : ι => a w.1)).comap (LinearMap.mulLeft F π)) |>.2 ?_ (linear_coeff_smul_expansion _ _ evr_100)
    rintro _ ⟨w, tez_100, twm_100, rfl⟩
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at twm_100
    exact Submodule.subset_span ⟨⟨w, tez_100, twm_100⟩, congrArg (π * ·) (map_list_prod (minpoly_eq_of_monic_irreducible F) w)⟩
  have bounded_relation_complexity_of_projection : minpoly_eq_of_monic_irreducible F δ ∈ matrix_analytic_at D F := map_mem_of_mem_adjoin_2 _ (by rintro _ ⟨x, -, rfl⟩; rw [adjoint_base_change]; exact lie_submodule_of_normalizer_reduction _) mδ
  obtain ⟨⟨η, h_le_2666⟩, h_le_4011⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft F (⟨_, bounded_relation_complexity_of_projection⟩ : matrix_analytic_at D F))).1
    (fun u v e => Subtype.ext ((h_loc_20604.map (minpoly_eq_of_monic_irreducible F)).mul_left_cancel (congrArg Subtype.val e))) 1
  replace h_le_4011 : minpoly_eq_of_monic_irreducible F δ * η = 1 := congrArg Subtype.val h_le_4011
  have bounded_presentation_embedding : B ≤ matrix_analytic_at D F := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact lie_submodule_of_normalizer_reduction _)
  let parameter_matrix_3 := Submodule.span K (Set.range fun w : ι => (a w.1).map (algebraMap F K))
  have shifted_commutator_sandwich_eq_zero : ∀ c ∈ matrix_analytic_at D F, (algebraMap F K).mapMatrix (π * c) ∈ parameter_matrix_3 := fun c m =>
    Submodule.span_le (p := (parameter_matrix_3.restrictScalars F).comap (Algebra.ofId F K).mapMatrix.toLinearMap) |>.2
      (by rintro _ ⟨w, rfl⟩; exact Submodule.subset_span (R := K) ⟨w, rfl⟩) (sp c m)
  have mul_106 : parameter_matrix_3 * parameter_matrix_3 ≤ parameter_matrix_3 := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    have := shifted_commutator_sandwich_eq_zero _ (mul_mem (monodromy_sup w.1 w.2.1) (monodromy_sup v.1 v.2.1))
    rwa [cF.mul (monodromy_sup w.1 w.2.1), map_mul] at this
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ c ∈ matrix_analytic_at D K, p * c ∈ parameter_matrix_3 := fun c m => submodule_size_bound.algebraic_independent_of_adjoin_eq_top parameter_matrix_3 (by simpa using shifted_commutator_sandwich_eq_zero 1 (one_mem _))
    (top (parameter_matrix_3.comap (LinearMap.mulLeft K p ∘ₗ matrix_to_derivation_polynomial D.L K)) (algebraMap F K) fun x => by
      have := shifted_commutator_sandwich_eq_zero _ (lie_submodule_of_normalizer_reduction x)
      rwa [map_mul, map_matrix_ad] at this) (fun _ _ _ _ u v => mul_106 (Submodule.mul_mem_mul u v)) m
  have exists_transformed_matrix_data : ∀ ε ∈ ℰ, ∀ w : List (transform_compatible D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 →
      (ε.map (algebraMap F K) * δ' * a' w).trace = algebraMap F K (ε * minpoly_eq_of_monic_irreducible F δ * a w).trace := fun ε m w u v => by
    have := tr ε m w u v
    rwa [show (δ * w.prod).map (algebraMap ℚ F) = minpoly_eq_of_monic_irreducible F δ * minpoly_eq_of_monic_irreducible F w.prod from map_mul (minpoly_eq_of_monic_irreducible F) _ _, mul_assoc _ p, ← mul_assoc (ε * π),
      mul_assoc ε π, cF.adjoint_commutator_estimate bounded_relation_complexity_of_projection, ← mul_assoc ε, mul_assoc _ π] at this
  obtain ⟨ψ, psi_middle_block, psi_right_coordinate⟩ := mul_mem_both F K ι (ℰ × ι) D.n (fun w => a w.1) (fun w => a' w.1) (fun m => m.1.1 * minpoly_eq_of_monic_irreducible F δ * a m.2.1)
    (fun m => m.1.1.map (algebraMap F K) * δ' * a' m.2.1)
    (fun w v => by rw [← cF.mul (monodromy_sup w.1 w.2.1)]; exact sp _ (mul_mem (monodromy_sup w.1 w.2.1) (monodromy_sup v.1 v.2.1))) (fun b hb h => by
      obtain ⟨b, evr_100, rfl⟩ := Submodule.span_le (p := (Subalgebra.toSubmodule B).map (LinearMap.mulLeft F π)) |>.2 (by
        rintro _ ⟨w, rfl⟩; exact red B bounded_presentation_embedding (fun x => Algebra.subset_adjoin ⟨x, rfl⟩) _ (monodromy_sup w.1 w.2.1)) hb
      refine nd b evr_100 fun ε m b' m' => ?_
      have : (ε * minpoly_eq_of_monic_irreducible F δ * (π * (η * b')) * (π * b)).trace = 0 := Submodule.span_le (p := LinearMap.ker (traceLinearMap _ F F ∘ₗ
        LinearMap.mulRight F (π * b) ∘ₗ LinearMap.mulLeft F (ε * minpoly_eq_of_monic_irreducible F δ))) |>.2 (by rintro _ ⟨w, rfl⟩; exact h (⟨ε, m⟩, w))
        (sp _ (mul_mem h_le_2666 (bounded_presentation_embedding m')))
      rwa [mul_assoc, ← cF.mul (mul_mem h_le_2666 (bounded_presentation_embedding m')), ← mul_assoc, mul_assoc ε, ← cF.adjoint_commutator_estimate bounded_relation_complexity_of_projection, ← mul_assoc, ← mul_assoc, mul_assoc ε,
        mul_assoc π, h_le_4011, mul_one] at this)
    (fun w => by obtain ⟨c, c1, c2⟩ := signed_coordinate_entry_1 w.1 w.2.1; exact (congrArg (· ∈ parameter_matrix_3) c2).mpr (ad_mul_vec_eq_inclusion_mul_ad_mul_projection c c1)) fun ⟨ε, u⟩ w v => by
      have mem_subfield_of_algebraic_sequence := u.2.2
      have twm_100 := w.2.2
      have v2 := v.2.2
      simp only [mul_assoc _ (a u.1), mul_assoc _ (a' u.1), (am _ _ w.2.1).1, (am _ _ w.2.1).2, (am _ _ u.2.1).1, (am _ _ u.2.1).2]
      exact ⟨exists_transformed_matrix_data _ ε.2 _ (List.forall_mem_append.2 ⟨u.2.1, w.2.1⟩) (by rw [List.length_append]; omega), exists_transformed_matrix_data _ ε.2 _
        (List.forall_mem_append.2 ⟨u.2.1, List.forall_mem_append.2 ⟨w.2.1, v.2.1⟩⟩) (by simp only [List.length_append]; omega)⟩
  have q0 : ψ p = p := by simpa [a, a'] using psi_middle_block ⟨[], by simp, Nat.zero_le _⟩
  have bracket_quadratic_form_le : ∀ α ∈ 𝒜, ψ (p * minpoly_eq_of_monic_irreducible K α) = ρ α := fun α m => by
    obtain ⟨c, -, c2⟩ := rc α m
    have : ψ ((algebraMap F K).mapMatrix (π * minpoly_eq_of_monic_irreducible F [α].prod)) = p * ([α].map ρ).prod :=
      psi_middle_block ⟨[α], by simpa using m, Nat.one_le_pow _ _ n0⟩
    rwa [map_mul, map_rational_matrix_scalar_extension, List.map_singleton, List.prod_singleton, List.prod_singleton, c2, ← mul_assoc, submodule_size_bound.id, ← c2] at this
  have definable_formula_exists_arrays : ∀ c ∈ matrix_analytic_at D K, ∀ d ∈ matrix_analytic_at D K, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d) := fun c u d v => psi_right_coordinate _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection c u) _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection d v)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := algebraic_adjoin_of_dimension_gap submodule_size_bound ψ q0 definable_formula_exists_arrays fun x => by
    obtain ⟨x', h⟩ := G ((LinearMap.range (matrix_to_derivation_polynomial D.L K ∘ₗ mulVecLin p)).comap (ψ.toLinearMap ∘ₗ matrix_to_derivation_polynomial D.L K ∘ₗ mulVecLin p))
      (fun x ⟨x', u⟩ y ⟨y', v⟩ => ⟨ad D.L K x' *ᵥ y', by
        have u : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ x)) := u
        have v : ad D.L K (p *ᵥ y') = ψ (ad D.L K (p *ᵥ y)) := v
        show ad D.L K (p *ᵥ _) = ψ (ad D.L K (p *ᵥ _))
        rw [submodule_size_bound.exists_integral_commutator_expansion, submodule_size_bound.exists_integral_commutator_expansion, ad_mul_vec_eq_commutator, ad_mul_vec_eq_commutator, u, v, map_sub, ← submodule_size_bound.l, ← submodule_size_bound.l, definable_formula_exists_arrays _ (lie_submodule_of_normalizer_reduction x) _ (lie_submodule_of_normalizer_reduction y), definable_formula_exists_arrays _ (lie_submodule_of_normalizer_reduction y) _ (lie_submodule_of_normalizer_reduction x)]⟩)
      (fun α m y hy x e => by
        obtain ⟨x', h⟩ := hρ α m y hy x e
        obtain ⟨P, hP⟩ := lift_zero_blocks e
        obtain ⟨c, c1, c2⟩ := rc α m
        have := cont_diff_and_polynomial_of_linear_generators (p := p) (c := minpoly_eq_of_monic_irreducible K α) (c' := ρ α) ψ.toLinearMap LinearMap.id (fun k => by
          show ψ _ = p * _
          induction k with
          | zero => rw [pow_zero, pow_zero, mul_one, q0]
          | succ k ih =>
            rw [pow_succ, submodule_size_bound.mul (pow_mem (denominator_mem_bounded_indices e) k), definable_formula_exists_arrays _ (pow_mem (denominator_mem_bounded_indices e) k) _ (denominator_mem_bounded_indices e), ih, bracket_quadratic_form_le α m, pow_succ, mul_assoc]) P
        rw [aeval_algHom_apply, ← hP, adjoint_base_change, ← (h P).2 hP, submodule_size_bound.l, submodule_size_bound.l] at this
        exact ⟨x', this.symm⟩) x
    have h : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ p *ᵥ x)) := h
    rw [mulVec_mulVec, submodule_size_bound.id] at h
    exact ⟨x', h.symm⟩
  refine ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, fun α m => ?_⟩
  obtain ⟨y, -, x, e⟩ := m.1
  rw [← bracket_quadratic_form_le α m, u4 _ (denominator_mem_bounded_indices e), ← mul_assoc]; rfl

end finite_scale_index.analytic_matrix_data.PolynomialMatrixEvaluation_1

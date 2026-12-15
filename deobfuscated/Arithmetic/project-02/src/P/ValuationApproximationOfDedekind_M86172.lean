import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace exists_admissible_degree

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FiniteFieldFamily L}

def valuation_approximation_of_dedekind (M : AnalyticLocalSection Ω F S) (P : Finset S.monodromy_comparison_condition) (ω : F) (β : S.monodromy_comparison_condition) : F :=
  if β ∈ P ∨ S.adj_100 β ∈ P then M.par β + ω * M.par (S.adj_100 β) else 1

def eval_tagged_role {ρ : ℕ} (g : GermExpressionBound F ρ) (s : F) (e : Fin ρ → Ω) (φ : F) : ValuedLinearData Ω F ρ := ⟨g, s, e, 1, φ⟩

omit [Algebra L Ω] in
theorem mem_of_valuation_tests {b : Valuation Ω ℝ≥0} {M : AnalyticLocalSection Ω F S} {β : S.monodromy_comparison_condition}
    (hR : ∀ a, a ∈ M.Pol_101 β ↔ ∀ V : ValuationSubring F, PolynomialTraceRealization b V → (∀ a' ∈ M.Pol_101 β, a' ∈ V) → a ∈ V) {a : F}
    (h : ∀ V : ValuationSubring F, (∀ a' ∈ M.Pol_101 β, a' ∈ V) → a ∈ V) : a ∈ M.Pol_101 β :=
  (hR a).2 fun V _ hV => h V hV

omit [Field L] in
theorem mem_moved_set_iff_1 {L : Type} [Field L] {S : FiniteFieldFamily L} (β : S.monodromy_comparison_condition) : β ∈ S.filtration_data_of_injective_cast ↔ S.adj_100 β ≠ β := by
  simp [FiniteFieldFamily.filtration_data_of_injective_cast]

theorem adjoint_mem_iff {L : Type} [Field L] {S : FiniteFieldFamily L} (β : S.monodromy_comparison_condition) : S.adj_100 β ∈ S.filtration_data_of_injective_cast ↔ β ∈ S.filtration_data_of_injective_cast := by
  rw [mem_moved_set_iff_1, mem_moved_set_iff_1, S.pointwise_refl_eq_1]
  exact ne_comm

theorem smul_germ_eq_sum {ρ : ℕ} (c : F) (o : Fin ρ → F) :
    c • ((o, 0) : GermExpressionBound F ρ) = ∑ j, o j • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  ext x
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_comm]
  · simp [Prod.snd_sum]

end exists_admissible_degree

open exists_admissible_degree in
theorem valued_field_comparison_holds : intermediate_valuation_separation_1 := by
  intro k transcendence_basis_specialization_step h_loc_15221 hSp hId special_linear L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  have polynomial_product_bound_holds : LocalSectionSlopeCondition b.1 M := hP.model.pre
  have has_matrix_derivative_at_ratio : ∀ i, 0 ≤ S.d i := (h_loc_15221 L Ω F t hB hg E.X b S M hP.model P hP).1
  have hR : ∀ β a, a ∈ M.Pol_101 β ↔ ∀ V : ValuationSubring F, PolynomialTraceRealization b.1 V → (∀ a' ∈ M.Pol_101 β, a' ∈ V) → a ∈ V :=
    fun β => ((transcendence_basis_specialization_step.rings L Ω F t hB E.X b S M polynomial_product_bound_holds).2 β).2.2.1
  have hgen : ∀ β ∈ S.filtration_data_of_injective_cast, M.gen E.X (S.adj_100 β) = -M.gen E.X β :=
    fun β hβ => (k.loc.finite_valuation_condition_8 L Ω F t hB E.X b S M polynomial_product_bound_holds β hβ).1
  have discriminant_error_control := (transcendence_basis_specialization_step.discriminant_error_control L Ω F t hB E.X b S M polynomial_product_bound_holds).1
  have h_loc_18931 : ∀ β, G β ≠ 0 := hG.exists_finite_bihomogeneous_relations.ne
  obtain ⟨s₀, hs₀, h_loc_25102⟩ := hSp L Ω F t hB E.X b S M polynomial_product_bound_holds G hG.exists_finite_bihomogeneous_relations (fun i => by
    have := hG.deg i; omega)
  have side : ∀ ω : F, ω = 1 ∨ ω = -1 → ∃ (s : Finset F) (W : F → Fin ρ → F),
      (∀ σ ∈ s, ∀ β, σ / (G β * valuation_approximation_of_dedekind M P ω β * (M.gen E.X β)⁻¹) ∈ M.Pol_101 β ∧
        (if β ∈ P ∨ S.adj_100 β ∈ P then -ω * (σ / (G β * valuation_approximation_of_dedekind M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.Pol_101 β) ∧
      (∀ σ ∈ s, ∀ β, PlaneCurveAtInfinity E.X M P lam G β (W σ, σ) (σ / (G β * valuation_approximation_of_dedekind M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.adj_100 β ∈ P then -ω * (σ / (G β * valuation_approximation_of_dedekind M P ω β * (M.gen E.X β)⁻¹)) else 0)) ∧
      ∀ β, G β * valuation_approximation_of_dedekind M P ω β * (M.gen E.X β)⁻¹ ≠ 0 ∧
        ∃ σ ∈ s, σ ≠ 0 ∧ G β * valuation_approximation_of_dedekind M P ω β * (M.gen E.X β)⁻¹ / σ ∈ M.Pol_101 β := by
    intro ω hω
    obtain ⟨h_loc_9598, hqv⟩ := hId L Ω F t hB E.X b S M polynomial_product_bound_holds P hP.sub ω hω (valuation_approximation_of_dedekind M P ω) (fun β => rfl)
    have mG := ((transcendence_basis_specialization_step.mul L Ω F t hB E.X b S M polynomial_product_bound_holds).2 G hG.exists_finite_bihomogeneous_relations).2.1 _ h_loc_9598
    have h_loc_2406 := ((transcendence_basis_specialization_step.mul L Ω F t hB E.X b S M polynomial_product_bound_holds).2 _ mG.1).2.1 _ discriminant_error_control.1
    obtain ⟨s, hs, hs'⟩ := hSp L Ω F t hB E.X b S M polynomial_product_bound_holds _ h_loc_2406.1 (fun i => by
      have h1 := (h_loc_2406.2.2 i).2.1
      have h2 := (mG.2.2 i).2.1
      have h3 := (discriminant_error_control.2.2 i).1
      have := hG.deg i
      have := hqv i
      have := has_matrix_derivative_at_ratio i
      omega)
    have eva_108 : ∀ β, G β * valuation_approximation_of_dedekind M P ω β * (M.gen E.X β)⁻¹ ≠ 0 := fun β => h_loc_2406.1.ne β
    have hc : ∀ σ ∈ s, ∀ β, σ / (G β * valuation_approximation_of_dedekind M P ω β * (M.gen E.X β)⁻¹) ∈ M.Pol_101 β ∧
        (if β ∈ P ∨ S.adj_100 β ∈ P then -ω * (σ / (G β * valuation_approximation_of_dedekind M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.Pol_101 β := by
      intro σ hσ β
      refine ⟨hs σ hσ β, ?_⟩
      split_ifs
      · refine mem_of_valuation_tests (hR β) fun V hV => ?_
        have := hV _ (hs σ hσ β)
        rcases hω with rfl | rfl
        · simpa using V.neg_mem _ this
        · simpa using this
      · exact mem_of_valuation_tests (hR β) fun V _ => V.zero_mem
    have hW : ∀ σ ∈ s, ∃ W : Fin ρ → F, ∀ β, PlaneCurveAtInfinity E.X M P lam G β (W, σ)
        (σ / (G β * valuation_approximation_of_dedekind M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.adj_100 β ∈ P then -ω * (σ / (G β * valuation_approximation_of_dedekind M P ω β * (M.gen E.X β)⁻¹)) else 0) := by
      intro σ hσ
      refine special_linear L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG σ _ _ fun β => ⟨?_, ?_, ?_⟩
      · exact (hc σ hσ β).1
      · exact (hc σ hσ β).2
      · have h0 := eva_108 β
        by_cases hβ : β ∈ P ∨ S.adj_100 β ∈ P
        · have hn : β ∈ S.filtration_data_of_injective_cast := hβ.elim (fun h => hP.sub h) fun h => (adjoint_mem_iff β).1 (hP.sub h)
          have ho : S.adj_100 β ∈ P ∨ S.adj_100 (S.adj_100 β) ∈ P := by rw [S.pointwise_refl_eq_1]; exact hβ.symm
          simp only [valuation_approximation_of_dedekind, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, h2⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
          simp only [indexed_univariate_polynomial, valuation_approximation_of_dedekind, hβ, ho, ↓reduceIte, hgen β hn]
          have h_loc_24669 : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          field_simp
        · have ho : ¬(S.adj_100 β ∈ P ∨ S.adj_100 (S.adj_100 β) ∈ P) := by rw [S.pointwise_refl_eq_1]; exact fun h => hβ h.symm
          simp only [valuation_approximation_of_dedekind, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, -⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left           mul_ne_zero_iff.1
          have h_loc_24669 : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          simp only [indexed_univariate_polynomial, valuation_approximation_of_dedekind, hβ, ho, ↓reduceIte, zero_mul, add_zero]
          field_simp
    choose! W hW using hW
    exact ⟨s, W, hc, hW, fun β => ⟨eva_108 β, hs' β |>.imp fun σ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩⟩
  obtain ⟨s₁, W₁, hc₁, hW₁, hs₁⟩ := side 1 (.inl rfl)
  obtain ⟨s₂, W₂, hc₂, hW₂, hs₂⟩ := side (-1) (.inr rfl)
  obtain ⟨d, hd, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, analytic_compatibility, number_field_eq⟩ : ∃ d : Finset (ValuedLinearData Ω F ρ),
      (∀ i ∈ d, (∃ j, i = eval_tagged_role 0 0 (Pi.single j 1) 0) ∨ (∃ φ, i = eval_tagged_role 0 0 0 φ) ∨ (∃ a ∈ s₀, i = eval_tagged_role 0 a 0 0) ∨
        (∃ j, ∃ a ∈ s₀, i = eval_tagged_role (Pi.single j a, 0) 0 0 0) ∨ (∃ σ ∈ s₁, i = eval_tagged_role (W₁ σ, σ) 0 0 0) ∨
        (∃ σ ∈ s₂, i = eval_tagged_role (W₂ σ, σ) 0 0 0)) ∧
      (∀ j, eval_tagged_role 0 0 (Pi.single j 1) 0 ∈ d) ∧ eval_tagged_role 0 0 0 (algebraMap Ω F τ) ∈ d ∧
      (∀ β ∈ S.filtration_data_of_injective_cast, eval_tagged_role 0 0 0 (M.par β) ∈ d) ∧ (∀ a ∈ s₀, ∀ a' ∈ s₀, eval_tagged_role 0 0 0 (a' / a) ∈ d) ∧
      (∀ a ∈ s₀, eval_tagged_role 0 a 0 0 ∈ d) ∧ (∀ j, ∀ a ∈ s₀, eval_tagged_role (Pi.single j a, 0) 0 0 0 ∈ d) ∧
      (∀ σ ∈ s₁, eval_tagged_role (W₁ σ, σ) 0 0 0 ∈ d) ∧ (∀ σ ∈ s₂, eval_tagged_role (W₂ σ, σ) 0 0 0 ∈ d) := by
    refine ⟨(Finset.univ.image fun j : Fin ρ => eval_tagged_role 0 0 (Pi.single j 1) 0) ∪ {eval_tagged_role 0 0 0 (algebraMap Ω F τ)} ∪
      S.filtration_data_of_injective_cast.image (fun β => eval_tagged_role 0 0 0 (M.par β)) ∪ (s₀ ×ˢ s₀).image (fun p => eval_tagged_role 0 0 0 (p.2 / p.1)) ∪
      s₀.image (fun a => eval_tagged_role 0 a 0 0) ∪
      (Finset.univ ×ˢ s₀).image (fun p : Fin ρ × F => eval_tagged_role (Pi.single p.1 p.2, 0) 0 0 0) ∪
      s₁.image (fun σ => eval_tagged_role (W₁ σ, σ) 0 0 0) ∪ s₂.image (fun σ => eval_tagged_role (W₂ σ, σ) 0 0 0),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hi
      rcases hi with (((((((⟨j, -, rfl⟩ | rfl) | ⟨β, -, rfl⟩) | ⟨p, -, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩) |
        ⟨σ, hσ, rfl⟩) | ⟨σ, hσ, rfl⟩)
      · exact .inl ⟨j, rfl⟩
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨p.1, p.2, (Finset.mem_product.1 hp).2, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨σ, hσ, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨σ, hσ, rfl⟩))))
    all_goals simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    · exact fun j => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨j, Finset.mem_univ _, rfl⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (trivial)))))))
    · exact fun β hβ => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨β, hβ, rfl⟩))))))
    · exact fun a ha a' ha' => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, rfl⟩)))))
    · exact fun a ha => Or.inl (Or.inl (Or.inl (Or.inr (⟨a, ha, rfl⟩))))
    · exact fun j a ha => Or.inl (Or.inl (Or.inr (⟨(j, a), Finset.mem_product.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩)))
    · exact fun σ hσ => Or.inl (Or.inr (⟨σ, hσ, rfl⟩))
    · exact fun σ hσ => Or.inr (⟨σ, hσ, rfl⟩)
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at this
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h_loc_357 : (2 : Ω) ≠ 0 := fun h => by simp [h] at hb2
    have := (map_ne_zero (algebraMap Ω F)).2 h_loc_357
    rwa [map_ofNat] at this
  have htwo : ∀ β, (2 : F)⁻¹ ∈ M.Pol_101 β := fun β => (hR β _).2 fun V hH _ => by
    have := hH (2⁻¹) (by rw [map_inv₀, hb2, inv_one])
    rwa [map_inv₀, map_ofNat] at this
  have h_loc_789 : ∀ V : ValuationSubring F, ∀ i ∈ d, i.g ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := fun V i hi =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have h_loc_6107 : ∀ j (a c : F), c ≠ 0 →
      ((Pi.single j a : Fin ρ → F), (0 : F)) = (a / c) • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
    intro j a c hc
    rw [smul_smul, div_mul_cancel₀ _ hc]
    ext x
    · simp [Pi.single_apply]
    · simp
  refine ⟨d, ⟨fun i hi => ?_, ?_⟩, fun β V hV => ?_, fun β V hV => ?_, ⟨_, dot_product_singleton_words, rfl⟩, fun β hβ => ⟨_, ad_cube_apply_eq_ad_apply β hβ, rfl⟩,
    fun β hβ => ?_⟩
  · rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩ <;> rfl
  · ext x
    simp only [eval_sum_smul_basis, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
      · exact .inr ⟨j, rfl⟩
      all_goals exact .inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨_, dot_product_singleton_words, rfl⟩
      · exact ⟨_, m1 j, rfl⟩
  ·
    show d.sup (fun i => V.valuation i.s) = V.valuation (G β)
    obtain ⟨a, ha, ha0, h_le_2568, -⟩ := h_loc_25102 β
    refine le_antisymm (Finset.sup_le fun i hi => ?_)
      (le_trans ((valuation_aeval_le_pow V ha0).2 (hV _ h_le_2568)) (Finset.le_sup (f := fun i => V.valuation i.s) (core_condition_22 a ha)))
    rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a', ha', rfl⟩ | ⟨j, a', -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
    · simp [eval_tagged_role]
    · simp [eval_tagged_role]
    · exact (valuation_aeval_le_pow V (h_loc_18931 β)).2 (hV _ (hs₀ a' ha' β))
    · simp [eval_tagged_role]
    · simp [eval_tagged_role]
    · simp [eval_tagged_role]
  ·
    have h_loc_5209 : ∀ (g : GermExpressionBound F ρ) (a a' : F), a ∈ M.Pol_101 β → a' ∈ M.Pol_101 β → PlaneCurveAtInfinity E.X M P lam G β g a a' →
        g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
          {exists_uniform_exponent_for_matrix_coefficients E.X M P lam β, exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β)})) := by
      rintro g a a' ha ha' ⟨o, ho, rfl⟩
      rw [smul_add, smul_add, smul_comm (G β) a, smul_comm (G β) a', smul_germ_eq_sum]
      refine add_mem (add_mem (Submodule.sum_mem _ fun j _ => ?_) ?_) ?_
      · exact smul_mem_integral_differential_span (hV _ (ho j)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact smul_mem_integral_differential_span (hV _ ha) (Submodule.subset_span ⟨_, .inr (.inl rfl), rfl⟩)
      · exact smul_mem_integral_differential_span (hV _ ha') (Submodule.subset_span ⟨_, .inr (.inr rfl), rfl⟩)
    apply le_antisymm
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨j, a, ha, rfl⟩ | ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · show ((Pi.single j a : Fin ρ → F), (0 : F)) ∈ _
        rw [h_loc_6107 j a (G β) (h_loc_18931 β)]
        exact smul_mem_integral_differential_span (hV _ (hs₀ a ha β)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact h_loc_5209 _ _ _ (hc₁ σ hσ β).1 (hc₁ σ hσ β).2 (hW₁ σ hσ β)
      · exact h_loc_5209 _ _ _ (hc₂ σ hσ β).1 (hc₂ σ hσ β).2 (hW₂ σ hσ β)
    · have he : ∀ j, G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := by
        intro j
        obtain ⟨a, ha, ha0, h_le_2568, -⟩ := h_loc_25102 β
        have : G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) =
            (G β / a) • ((Pi.single j a : Fin ρ → F), (0 : F)) := by
          rw [h_loc_6107 j a (G β) (h_loc_18931 β), smul_smul, div_mul_div_cancel₀ ha0, div_self (h_loc_18931 β), one_smul]
        rw [this]
        exact smul_mem_integral_differential_span (hV _ h_le_2568) (h_loc_789 V _ (linear_independence_eq j a ha))
      have step : ∀ (g : GermExpressionBound F ρ) (o : Fin ρ → F) (u a' : F), g ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V → (∀ j, o j ∈ M.Pol_101 β) → u ≠ 0 →
          u⁻¹ ∈ M.Pol_101 β → g = G β • ((o, 0) + u • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β + a' • exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β)) →
          G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β + (a' / u) • (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β)) ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := by
        intro g o u a' hg ho hu hu' lie_bracket_eq_zero_of_ne
        have h_loc_14323 : G β • ((o, 0) : GermExpressionBound F ρ) ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := by
          rw [smul_germ_eq_sum]
          exact Submodule.sum_mem _ fun j _ => smul_mem_integral_differential_span (hV _ (ho j)) (he j)
        have h1 : g - G β • ((o, 0) : GermExpressionBound F ρ) =
            u • (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β + (a' / u) • (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β))) := by
          rw [lie_bracket_eq_zero_of_ne]
          match_scalars <;> field_simp
          ring
        have h2 : G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β + (a' / u) • (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β)) =
            u⁻¹ • (g - G β • ((o, 0) : GermExpressionBound F ρ)) := by
          rw [h1, inv_smul_smul₀ hu]
        rw [h2]
        exact smul_mem_integral_differential_span (hV _ hu') (sub_mem hg h_loc_14323)
      obtain ⟨h_loc_15711, σ₁, h_loc_6297, h_arg_11943, hu₁⟩ := hs₁ β
      obtain ⟨h_loc_23095, σ₂, h_lt_1193, h_arg_8979, hu₂⟩ := hs₂ β
      obtain ⟨o₁, ho₁, he₁⟩ := hW₁ σ₁ h_loc_6297 β
      obtain ⟨o₂, ho₂, he₂⟩ := hW₂ σ₂ h_lt_1193 β
      have X₁ := step _ o₁ _ _ (h_loc_789 V _ (analytic_compatibility σ₁ h_loc_6297)) ho₁ (div_ne_zero h_arg_11943 h_loc_15711) (by rwa [inv_div]) he₁
      have X₂ := step _ o₂ _ _ (h_loc_789 V _ (number_field_eq σ₂ h_lt_1193)) ho₂ (div_ne_zero h_arg_8979 h_loc_23095) (by rwa [inv_div]) he₂
      have h_loc_6259 : G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V ∧ G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β) ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := by
        by_cases hc : β ∈ P ∨ S.adj_100 β ∈ P
        · simp only [hc, ↓reduceIte] at X₁ X₂
          rw [mul_div_assoc, div_self (div_ne_zero h_arg_11943 h_loc_15711), mul_one, neg_one_smul, ← sub_eq_add_neg] at X₁
          rw [mul_div_assoc, div_self (div_ne_zero h_arg_8979 h_loc_23095), mul_one, neg_neg, one_smul] at X₂
          have h2 := hV _ (htwo β)
          constructor
          · have : G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β = (2 : F)⁻¹ • ((G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β - G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β)) +
                (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β + G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β))) := by
              rw [show ∀ x y : GermExpressionBound F ρ, (x - y) + (x + y) = (2 : F) • x from fun x y => by module, smul_smul,
                inv_mul_cancel₀ h_loc_7101, one_smul]
            rw [this]
            exact smul_mem_integral_differential_span h2 (add_mem X₁ X₂)
          · have : G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β) = (2 : F)⁻¹ • ((G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β + G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β)) -
                (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β - G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β))) := by
              rw [show ∀ x y : GermExpressionBound F ρ, (x + y) - (x - y) = (2 : F) • y from fun x y => by module, smul_smul,
                inv_mul_cancel₀ h_loc_7101, one_smul]
            rw [this]
            exact smul_mem_integral_differential_span h2 (sub_mem X₂ X₁)
        · simp only [hc, ↓reduceIte, zero_div, zero_smul, add_zero] at X₁
          refine ⟨X₁, ?_⟩
          by_cases hn : β ∈ S.filtration_data_of_injective_cast
          · have ho : ¬(S.adj_100 β ∈ P ∨ S.adj_100 (S.adj_100 β) ∈ P) := by rw [S.pointwise_refl_eq_1]; exact fun h => hc h.symm
            have hl : lam (S.adj_100 β) = lam β := funext fun j => by         simpa [hc] using hF.jump_1 β j
            have : exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β) = -exists_uniform_exponent_for_matrix_coefficients E.X M P lam β := by
              simp only [exists_uniform_exponent_for_matrix_coefficients, indexed_univariate_polynomial, hc, ho, ↓reduceIte, hl, hgen β hn, div_neg, neg_smul]
            rw [this, smul_neg]
            exact neg_mem X₁
          · have : S.adj_100 β = β := not_not.1 fun h => hn ((mem_moved_set_iff_1 β).2 h)
            rw [this]
            exact X₁
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with ⟨j, rfl⟩ | rfl | rfl
      · exact he j
      · exact h_loc_6259.1
      · exact h_loc_6259.2
  ·
    obtain ⟨a, ha, ha0, h_le_2568, eval2_smul_of_is_homogeneous⟩ := h_loc_25102 β
    obtain ⟨a', ha', h1, h2, h3⟩ := eval2_smul_of_is_homogeneous hβ
    refine ⟨_, number_field_polynomial_data_2 a ha a' ha', ?_, h1, h2, h3⟩
    refine mem_of_valuation_tests (hR β) fun V hV => ?_
    have := mul_mem (hV _ (hs₀ a' ha' β)) (hV _ h_le_2568)
    have e : a' / G β * (G β / a) = a' / a := by field_simp [h_loc_18931 β]
    simpa [eval_tagged_role, e] using this

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces

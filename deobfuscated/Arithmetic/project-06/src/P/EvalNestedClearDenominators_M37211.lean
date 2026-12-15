module
public import P.SectionDivisibilityRelations_M77135

@[expose] public section

noncomputable section
namespace w_arith.V.ParametricPolynomialPresentation
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

theorem exists_inv_closed_superset {K : Type} [Field K] [DecidableEq K] (E : Finset K) (hE : ∀ y ∈ E, y ≠ 0) :
    ∃ F : Finset K, E ⊆ F ∧ (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
  refine ⟨E ∪ E.image (·⁻¹), Finset.subset_union_left, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact hE y h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact inv_ne_zero (hE z hz)
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      rw [inv_inv]
      exact Finset.mem_union_left _ hz

theorem inv_mul_eq_neg_inv_mul {K : Type} [Field K] {L L' a b n m : K} (hL : L ≠ 0) (hL' : L' ≠ 0) (hn : n ≠ 0)
    (hm : m ≠ 0) (h : L' * a * n = -(L * b * m)) : L⁻¹ * a * m⁻¹ = -(L'⁻¹ * b * n⁻¹) := by
  have coefficient_norm_4 : L * L⁻¹ = 1 := mul_inv_cancel₀ hL
  have h_loc_12876 : L' * L'⁻¹ = 1 := mul_inv_cancel₀ hL'
  have hn1 : n * n⁻¹ = 1 := mul_inv_cancel₀ hn
  have hm1 : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  linear_combination (L⁻¹ * L'⁻¹ * n⁻¹ * m⁻¹) * h - (L⁻¹ * a * m⁻¹) * h_loc_12876 - (L⁻¹ * a * m⁻¹ * L' * L'⁻¹) * hn1 -
    (L'⁻¹ * b * n⁻¹) * coefficient_norm_4 - (L'⁻¹ * b * n⁻¹ * L * L⁻¹) * hm1

theorem eval_nested_clear_denominators {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (p : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_nested_mv_polynomial c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem defined_over_subfield_1 : is_defined_over_subfield := by
  intro finite generator free cover identities exchange tree X hs γ c hκ B _ ξ hξ
  classical
  obtain ⟨B', _, η, root, par, rk, pos, scaled_root_bound, hT, hη, hrk, exists_square_parameter_configuration, h_loc_13877⟩ := tree X hs B ξ hξ
  obtain ⟨ϑ, W, h_loc_23711, hW, hW', stable_subspace_of_commuting_span, hgen⟩ := generator X.K γ (Fin X.s) c X.T (finite X γ c hκ)
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), n ≠ 0 ∧ m ≠ 0 ∧ (β ≠ root →
      eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      der_108 X.D (η (par β)) * η (par β) (pos β) * n = -(der_108 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, one_ne_zero, one_ne_zero, fun h' => absurd h h'⟩
    · obtain ⟨P, h0, h1, h2, h3⟩ :=
        exchange X γ c hκ (η β) (η (par β)) (pos β) (hη β).1 (hη (par β)).1 (exists_square_parameter_configuration β h).2
      exact ⟨P, _, _, h1, h2, fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du h_loc_1751 h_ne_zero_629 h_arg_8359 hP using hex
  obtain ⟨a₀, h_loc_13222, ha₀, ha₀', hsub⟩ : ∃ a₀ h_loc_13222 : X.K, a₀ ≠ 0 ∧ h_loc_13222 ≠ 0 ∧ a₀ - h_loc_13222 = ϑ := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self]⟩
    · exact ⟨2 * ϑ, ϑ, mul_ne_zero two_ne_zero h, h, by ring⟩
  obtain ⟨F₀, hEF, h_arg_14674, h_arg_1664⟩ := exists_inv_closed_superset
    ((Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪ Finset.univ.image (fun β => der_108 X.D (η β)) ∪
      Finset.univ.image du ∪ Finset.univ.image h_loc_1751 ∪ {eval_polynomial_mv_polynomial c X.T ϑ (Polynomial.derivative W), a₀, h_loc_13222}) (by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · rcases Finset.mem_union.1 hy with hy | hy
          · rcases Finset.mem_union.1 hy with hy | hy
            · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη p.1).2.1 p.2
            · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη β).1
          · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
            exact h_ne_zero_629 β
        · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
          exact h_arg_8359 β
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hW'
        · exact ha₀
        · exact ha₀')
  have h_mem_1360 : ∀ β i, η β i ∈ F₀ := fun β i => hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have h_mem_2064 : ∀ β, (der_108 X.D (η β))⁻¹ ∈ F₀ := fun β => h_arg_1664 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have h_mem_594 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => h_arg_1664 _ (hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))
  have h_mem_1002 : ∀ β, (h_loc_1751 β)⁻¹ ∈ F₀ := fun β => h_arg_1664 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))
  have h_mem_127 : (eval_polynomial_mv_polynomial c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    h_arg_1664 _ (hEF (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have h_mem_1826 : a₀ ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have h_mem_658 : h_loc_13222 ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  choose q num hq hnum using hgen
  have h_loc_18431 : ∀ p r, eval_polynomial_mv_polynomial c X.T ϑ (p * Polynomial.C r) = eval_polynomial_mv_polynomial c X.T ϑ p * eval_nested_mv_polynomial c X.T r := fun p r => by
    simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  obtain ⟨dl, h_loc_12342, h_loc_1630⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, eval_nested_mv_polynomial c X.T dl ≠ 0 ∧
      ∀ f : {y // y ∈ F₀}, ∃ p, eval_nested_mv_polynomial c X.T dl * f.1 = eval_polynomial_mv_polynomial c X.T ϑ p := by
    refine ⟨∏ g : {y // y ∈ F₀}, q g.1, ?_, fun f => ⟨num f.1 * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g.1), ?_⟩⟩
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun g _ => hq g.1
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), h_loc_18431, ← hnum, map_prod]
      ring
  have hcases : ∀ y ∈ F₀ ∪ {eval_nested_mv_polynomial c X.T dl, (eval_nested_mv_polynomial c X.T dl)⁻¹},
      y ∈ F₀ ∨ y = eval_nested_mv_polynomial c X.T dl ∨ y = (eval_nested_mv_polynomial c X.T dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, h_mem_1492, h_arg_3715, h_mem_278, hF0, h_cont_68⟩ : ∃ F : Finset X.K, (∀ y ∈ F₀, y ∈ F) ∧
      (eval_nested_mv_polynomial c X.T dl)⁻¹ ∈ F ∧ (∀ y ∈ F, y ∈ F₀ ∨ y = eval_nested_mv_polynomial c X.T dl ∨ y = (eval_nested_mv_polynomial c X.T dl)⁻¹) ∧
      (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
    refine ⟨F₀ ∪ {eval_nested_mv_polynomial c X.T dl, (eval_nested_mv_polynomial c X.T dl)⁻¹}, fun y hy => Finset.mem_union_left _ hy,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_⟩
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact h_arg_14674 y h
      · exact h_loc_12342
      · exact inv_ne_zero h_loc_12342
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact Finset.mem_union_left _ (h_arg_1664 y h)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have h_le_2620 : ∀ f : {y // y ∈ F}, ∃ p, eval_nested_mv_polynomial c X.T dl * f.1 = eval_polynomial_mv_polynomial c X.T ϑ p := by
    intro f
    rcases h_mem_278 f.1 f.2 with h | h | h
    · obtain ⟨p, hp⟩ := h_loc_1630 ⟨f.1, h⟩
      exact ⟨p, hp⟩
    · refine ⟨Polynomial.C (dl * dl), ?_⟩
      rw [h]
      show _ = Polynomial.eval₂ (eval_nested_mv_polynomial c X.T) ϑ (Polynomial.C (dl * dl))
      rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ?_⟩
      rw [h, mul_inv_cancel₀ h_loc_12342]
      simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_one]
  choose el h_le_2620 using h_le_2620
  let 𝓜 : ProjectiveImageCriterion γ X.s {y // y ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, h_cont_68 f.1 f.2⟩
      fr := fun β i => ⟨η β i, h_mem_1492 _ (h_mem_1360 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, h_mem_1492 _ (h_mem_594 β)⟩
      u' := fun β => ⟨(h_loc_1751 β)⁻¹, h_mem_1492 _ (h_mem_1002 β)⟩
      normalized_coordinate_ratio := fun β => ⟨(der_108 X.D (η β))⁻¹, h_mem_1492 _ (h_mem_2064 β)⟩
      monic := ⟨h_loc_23711, fun _ => Polynomial.monic_X⟩
      algebraic_of_affine_coordinates := fun β => (hη β).2.2
      adjoin_bound_of_root := hrk
      step := fun β h => ⟨(exists_square_parameter_configuration β h).1, fun i hi => Subtype.ext ((exists_square_parameter_configuration β h).2 i hi)⟩ }
  let e : {y // y ∈ F} := ⟨_, h_mem_1492 _ h_mem_127⟩
  have local_valuation_transfer_of_variable_family : SectionDivisibilityRelations 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun scaled_root_bound i, ?_, ?_⟩
    · show (der_108 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [scaled_root_bound]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, inv_mul_eq_neg_inv_mul (hη β).1 (hη (par β)).1 (h_ne_zero_629 β) (h_arg_8359 β) h3⟩
      · show (du β)⁻¹ * eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_ne_zero_629 β)
      · show (h_loc_1751 β)⁻¹ * eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_arg_8359 β)
  have h_mem_738 : ∀ g, c g ∈ X.κ := fun g => by
    rw [hκ]
    exact IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {y // y ∈ F} → S),
      graded_configuration_bound (witt_constraint_polynomials c) c' → IsUnit (eval_nested_mv_polynomial c' T' 𝓜.dl) → eval_polynomial_mv_polynomial c' T' Θ 𝓜.W = 0 →
      (∀ f, eval_nested_mv_polynomial c' T' 𝓜.dl * v' f = eval_polynomial_mv_polynomial c' T' Θ (𝓜.el f)) →
      graded_configuration_bound (witt_constraint_polynomials (combined_variable_assignment c X.T ϑ Subtype.val)) (combined_variable_assignment c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {y // y ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' h_loc_23711 stable_subspace_of_commuting_span hW h_le_2620 (free X.K X.κ γ (Fin X.s) c X.T h_mem_738 X.basis.1 S c' T' hc') hunit hΘ hv'
  let uniform_bound_self_adjoint_integral_matrix : {y // y ∈ F} := ⟨a₀, h_mem_1492 _ h_mem_1826⟩
  let sa' : {y // y ∈ F} := ⟨h_loc_13222, h_mem_1492 _ h_mem_658⟩
  let exists_subst_hom_preserving_constant : {y // y ∈ F} := ⟨(eval_nested_mv_polynomial c X.T dl)⁻¹, h_arg_3715⟩
  refine ⟨{y // y ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, ?_, ?_, h_loc_12342, hW, h_le_2620, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') local_valuation_transfer_of_variable_family
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨uniform_bound_self_adjoint_integral_matrix, sa', exists_subst_hom_preserving_constant, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_exists_135 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_exists_135 (MvPolynomial.X (Sum.inr (some uniform_bound_self_adjoint_integral_matrix)) - MvPolynomial.X (Sum.inr (some sa')) - MvPolynomial.X (Sum.inr none)) (by
      simp only [witt_constraint_polynomials, RingHom.mem_ker, map_sub, aeval_X, combined_variable_assignment, Sum.elim_inr, Option.elim_some,
        Option.elim_none]
      exact sub_eq_zero.2 hsub)
    have h2 := h_exists_135 (MvPolynomial.X (Sum.inr (some exists_subst_hom_preserving_constant)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {y // y ∈ F}) 𝓜.dl - 1) (by
      simp only [witt_constraint_polynomials, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, combined_variable_assignment,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← eval_nested_clear_denominators]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_loc_12342))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, combined_variable_assignment, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← eval_nested_clear_denominators] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_exists_135 local_valuation_transfer_of_variable_family).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := h_loc_13877 β
    exact ⟨β', π, h⟩

end w_arith.V.ParametricPolynomialPresentation


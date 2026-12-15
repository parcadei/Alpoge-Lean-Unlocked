import P.ExistsUniformTraceBound_M38824

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

open exists_admissible_degree (valuation_approximation_of_dedekind)

private theorem hypersurface_bound_of_jacobian {F : Type} [Field F] {x y q ε σ l g : F} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ 0) (hy : y ≠ 0) (hq : q ≠ 0)
    (e : q = x + ε * y) : σ * (l + g / (x * y)) + σ * ε * -g / (y * (y + ε * x)) * 1 = σ * l + σ * ε * g / (x * q) * 1 := by
  rw [show y + ε * x = ε * q by rcases hε with rfl | rfl <;> rw [e] <;> ring]
  rcases hε with rfl | rfl <;> field_simp <;> rw [e] <;> ring

theorem admissibility : lift_of_valuation_and_nonresonance := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  have hM := hP.model.pre
  have hC := o.k.has_100
  have discriminant_error_control := (o.transcendence_basis_specialization_step.discriminant_error_control L Ω F t hB E.X b S M hM).1
  have symmetric_shear_conjugation : ∀ β, M.gen E.X β ≠ 0 := fun β => by simpa using discriminant_error_control.1.ne β
  have x0 := FilteredValuationUnit.indexed_polynomial_ne_zero (P := P) hM
  obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := FilteredValuationUnit.exi_114 (P := P) o hB hM (fun β => G β / M.gen E.X β) k fun ε hε => by
    obtain ⟨g1, g2⟩ := hR.2.2 ε hε (valuation_approximation_of_dedekind M P ε) fun _ => rfl
    obtain ⟨m1, -, dot_product_singleton_words⟩ := ((o.transcendence_basis_specialization_step.mul L Ω F t hB E.X b S M hM).2 _ g1).2.1 _ discriminant_error_control.1
    rw [show (fun β => G β / M.gen E.X β * valuation_approximation_of_dedekind M P ε β ^ k β) =
      (fun β => G β * valuation_approximation_of_dedekind M P ε β ^ k β) * (M.gen E.X)⁻¹ from funext fun β => by simp [div_eq_mul_inv, mul_right_comm]]
    refine ⟨m1, fun i => ?_⟩
    have := (o.twist L Ω F t hB hg E.X b S M hP.model P hP).1 i
    have := (dot_product_singleton_words i).2.1
    have := (discriminant_error_control.2.2 i).1
    have := g2 i
    omega
  have key : ∀ σ ∈ J, ∃ W : Fin ρ → F, ∀ β V, EtaleSolution M P β V → (W, σ) - σ • (lam β, 1) ∈ map_aeval_eq_zero_of_ker_le V (G β * indexed_univariate_polynomial M P β ^ k β)
      (insert ((indexed_univariate_polynomial M P β ^ 2)⁻¹ • up F (exi_101 P io (1 : Fin ρ → Ω) β)) (bounded_aeval_of_common_denominator F (1 : Fin ρ → Ω))) := fun σ hσ => by
    obtain ⟨ε, hε, hs⟩ := derivation_coordinate_eq_sum σ hσ
    have exists_homogeneous_polynomial_over_algebra := FilteredValuationUnit.valuation_approximation_eq_one hM hP.sub hε
    have q0 : ∀ β, valuation_approximation_of_dedekind M P ε β ≠ 0 := fun β h => by simpa [h] using exists_homogeneous_polynomial_over_algebra β
    have ite : ∀ β j, algebraMap Ω F (exi_101 P io 1 β j) = if (β ∈ P ∨ S.adj_100 β ∈ P) ∧ j = io β then 1 else 0 := fun β j => by
      by_cases h : β ∈ P ∨ S.adj_100 β ∈ P <;> by_cases h' : j = io β <;> simp [exi_101, h, h']
    choose W hW using fun j => FilteredValuationUnit.monodromy_comparison_of_scale_bounds o hB hM hP.sub hR hε (fun β => σ * lam β j +
      σ * ε * M.gen E.X β / (indexed_univariate_polynomial M P β * valuation_approximation_of_dedekind M P ε β) * algebraMap Ω F (exi_101 P io 1 β j)) (σ * f j) (fun β => by
        rw [hF.jump_1, ite, ite, hA.adj_100]
        simp only [valuation_extension_condition.adjoint_mem_or_iff]
        split_ifs with h
        · have a1 := x0 β
          have a2 := x0 (S.adj_100 β)
          have a3 := q0 β
          rw [(o.k.loc.finite_valuation_condition_8 L Ω F t hB E.X b S M hM β (valuation_extension_condition.mem_marked_fiber_of_mem_or_adjoint hP.sub h.1)).1]
          simp only [indexed_univariate_polynomial, valuation_approximation_of_dedekind, S.pointwise_refl_eq_1, h.1, h.1.symm, if_true] at a1 a2 a3 ⊢
          exact hypersurface_bound_of_jacobian hε a1 a2 a3 rfl
        · simp) (fun β => by
        have a1 := (hs β).2.1
        have a2 := symmetric_shear_conjugation β
        have a3 := hR.1.ne β
        have le_one_sub_inv_mul := q0 β
        have e : σ * lam β j + σ * ε * M.gen E.X β / (indexed_univariate_polynomial M P β * valuation_approximation_of_dedekind M P ε β) * algebraMap Ω F (exi_101 P io 1 β j) -
            σ * f j = G β * (valuation_approximation_of_dedekind M P ε β ^ k β * (σ / (G β / M.gen E.X β * valuation_approximation_of_dedekind M P ε β ^ k β) *
              ((lam β j - f j) / M.gen E.X β + ε / (indexed_univariate_polynomial M P β * valuation_approximation_of_dedekind M P ε β) * algebraMap Ω F (exi_101 P io 1 β j)))) := by
          field_simp
          ring
        rw [e, map_mul, map_mul, map_mul, map_pow, exists_homogeneous_polynomial_over_algebra, one_pow, one_mul]
        refine mul_le_of_le_one_right' (mul_le_one' a1 ((M.v _).map_add_le (hF.mab_100 β j) ?_))
        rw [ite]
        split_ifs <;> simp [exists_homogeneous_polynomial_over_algebra, FilteredValuationUnit.valuation_indexed_polynomial_eq_one hM, valuation_extension_condition.valuation_eq_one_of_close_to_nonzero_scalar _ hε])
      (((S.filtration_data_of_injective_cast.finite_toSet.biUnion fun β _ => FilteredValuationUnit.evaluation_at_injective_places o.k (σ * lam β j + σ * ε * M.gen E.X β /
        (indexed_univariate_polynomial M P β * valuation_approximation_of_dedekind M P ε β) * algebraMap Ω F (exi_101 P io 1 β j))).union ((FilteredValuationUnit.evaluation_at_injective_places o.k σ).union
        ((FilteredValuationUnit.evaluation_at_injective_places o.k (E.h j)).union E.X.K.hasFiniteSupport))).subset fun x hx => by
        by_cases hn : M.sp x ∈ S.filtration_data_of_injective_cast
        · exact .inl (Set.mem_biUnion hn hx)
        by_contra c
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support, ← hC.field_algebra_condition_4 Ω F] at c hx
        have a1 := (hC.field_algebra_condition_4 Ω F x _).2 (hF.reg _ x (.inl rfl) j)
        have a2 := (hC.field_algebra_condition_4 Ω F x _).2 (.inr (((o.k.loc.exists_finite_bihomogeneous_relations L Ω F t hB E.X b S M hM _).1 x (.inl rfl)).trans c.2.2.2).ge)
        have a3 : E.transfer_derivation_bounds x.R j ∈ x.R := by
          unfold Ext.transfer_derivation_bounds
          split_ifs
          exacts [x.R.zero_mem, c.2.2.1]
        have le_one_sub_inv_mul := sub_mem a3 (mul_mem a1 a2)
        rw [div_mul_cancel₀ _ (symmetric_shear_conjugation _), sub_sub_cancel] at le_one_sub_inv_mul
        rw [ite, if_neg fun h => hn (valuation_extension_condition.mem_marked_fiber_of_mem_or_adjoint hP.sub h.1), mul_zero, add_zero] at hx
        exact hx (mul_mem c.2.1 le_one_sub_inv_mul))
    refine ⟨W, fun β V hV => ?_⟩
    have a0 := mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (x0 β))
    have m1 := Submodule.sum_mem (map_aeval_eq_zero_of_ker_le V (G β * indexed_univariate_polynomial M P β ^ k β) (insert ((indexed_univariate_polynomial M P β ^ 2)⁻¹ • up F (exi_101 P io (1 : Fin ρ → Ω) β))
      (bounded_aeval_of_common_denominator F (1 : Fin ρ → Ω)))) (t := Finset.univ) fun j _ => smul_mem_scaled_chart_1 a0 (hW j β V hV) (.inr ⟨j, rfl⟩)
    have dot_product_singleton_words : σ * ε * M.gen E.X β / (indexed_univariate_polynomial M P β * valuation_approximation_of_dedekind M P ε β) * indexed_univariate_polynomial M P β ^ 2 / (G β * indexed_univariate_polynomial M P β ^ k β) ∈ V := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hR.2.1 β)
      have := mul_mem (mul_mem (hV.1 _ (hs β)) (hV.1 _ (valuation_extension_condition.sign_mem_of_monodromy M β hε))) (pow_mem (FilteredValuationUnit.quotient_mem_valuation_ring hM hε hV) n)
      have a1 := x0 β
      have a2 := symmetric_shear_conjugation β
      have a3 := hR.1.ne β
      have le_one_sub_inv_mul := q0 β
      convert this using 1
      simp only [hn, div_pow]
      field_simp
      ring
    convert add_mem m1 (smul_mem_scaled_chart_1 a0 dot_product_singleton_words (Set.mem_insert _ _)) using 1
    rw [smul_smul, mul_inv_cancel_right₀ (pow_ne_zero _ (x0 β))]
    ext j
    · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      ring
    · simp [up, Prod.snd_sum]
  choose! W hW using key
  refine ⟨J.image fun σ => (W σ, σ), fun β V hV => ⟨?_, fun g hg => ?_⟩⟩
  · rw [Finset.sup_image, ← div_mul_eq_mul_div, ← deriv_eq_sub_base_value β V hV]
    rfl
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hg
    exact hW σ hσ β V hV

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

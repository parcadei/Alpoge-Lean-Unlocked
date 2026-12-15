import P.TranslatedThresholdFamily_M90764
import P.ExistsBoundedLocalIdealExpansion_M47885

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace ProjectiveVarieties_1
theorem continuous_polynomial_condition_36.map_polynomial_of_coefficients {s n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : relation_monomials s n d → A) : map f (sum_relation_monomials x) = sum_relation_monomials fun α => f (x α) := by
  simp only [sum_relation_monomials, map_sum, map_monomial]
theorem continuous_polynomial_condition_36.exists_rescaled_parameter_bounds (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) {s n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : relation_monomials s n d → K) (y : relation_monomials s n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (dot_product_singleton_words : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : (RelationTerm s n →₀ ℕ) → A), ∀ α, (z α : Ω) = (matrix_action_on_polynomial g.val (map j (sum_relation_monomials x))).coeff α ∧ (matrix_action_on_polynomial G.val (map f (sum_relation_monomials y))).coeff α = ψ (z α) ∧ (α ∉ relation_monomials s n d → z α = 0) := by
  obtain ⟨G, hG⟩ := SmoothHypersurfaces_1.PolynomialLifting.eta_100 A g m1 dot_product_singleton_words
  choose m hm using h
  obtain ⟨v, wed_100⟩ : ∃ v : relation_monomials s n d → A, ∀ α, v α = ⟨_, m α⟩ := ⟨_, fun _ => rfl⟩
  have a1 : map A.subtype (sum_relation_monomials v) = map j (sum_relation_monomials x) := by
    rw [continuous_polynomial_condition_36.map_polynomial_of_coefficients A.subtype v, continuous_polynomial_condition_36.map_polynomial_of_coefficients j x]
    exact congrArg sum_relation_monomials (funext fun α => congrArg Subtype.val (wed_100 α))
  have a2 : map ψ (sum_relation_monomials v) = map f (sum_relation_monomials y) := by
    rw [continuous_polynomial_condition_36.map_polynomial_of_coefficients ψ v, continuous_polynomial_condition_36.map_polynomial_of_coefficients f y]
    exact congrArg sum_relation_monomials (funext fun α => (congrArg ψ (wed_100 α)).trans (hm α))
  have e1 := ((exists_subst_hom_preserving_constant s n A (sum_relation_monomials v)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((exists_subst_hom_preserving_constant s n A (sum_relation_monomials v)).2.2.2.2.2.1 _ ψ).1 G.val
  have finite_prime_condition_of_max_valuation_diff : (matrix_action_on_polynomial G.val (sum_relation_monomials v)).support ⊆ relation_monomials s n d := ((exists_subst_hom_preserving_constant s n A (sum_relation_monomials v)).2.2.2.1 d ((exists_subst_hom_preserving_constant s n A 0).2.2.2.2.1 d v).1).1 G.val
  obtain ⟨G', spe_100⟩ : ∃ G' : GL (Fin n) L, G.val.map ψ = G'.val := ⟨Matrix.GeneralLinearGroup.map ψ G, rfl⟩
  rw [hG, a1] at e1
  rw [spe_100, a2] at e2
  generalize matrix_action_on_polynomial G.val (sum_relation_monomials v) = P at e1 e2 finite_prime_condition_of_max_valuation_diff
  refine ⟨G', fun α => P.coeff α, fun α => ?_⟩
  rw [← e1, ← e2]
  exact ⟨(coeff_map A.subtype P α).symm, coeff_map ψ P α, fun a => notMem_support_iff.1 fun q => a (finite_prime_condition_of_max_valuation_diff q)⟩
attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials in
theorem valuation_of_integral_zero_set_bounds : adjoint_quadratic_local_valuation_hypothesis → SmoothHypersurfaces_1.IntegralZeroSetBounds → SmoothHypersurfaces_1.polynomial_size_dedekind_prime_condition → SmoothHypersurfaces_1.specialized_root_polynomial_size_bound → local_dedekind_condition := by
  intro exists_subst_hom_preserving_constant sp sh sr s n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (relation_monomials s n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ relation_monomials s n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ relation_monomials s n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, affine_combination_mem_target, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at affine_combination_mem_target
  obtain ⟨G, z, hz⟩ := continuous_polynomial_condition_36.exists_rescaled_parameter_bounds exists_subst_hom_preserving_constant (algebraMap K (AlgebraicClosure K)) (algebraMap F L) x y g A ψ affine_combination_mem_target.2.1 affine_combination_mem_target.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ relation_monomials s n d
  · have k := SmoothHypersurfaces_1.PolynomialLifting.exists_quartic_duplication_matrix (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) affine_combination_mem_target.1 hP (z α) (hQ α).1 (affine_combination_mem_target.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact SmoothHypersurfaces_1.PolynomialLifting.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (SmoothHypersurfaces_1.PolynomialLifting.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact SmoothHypersurfaces_1.PolynomialLifting.up SmoothHypersurfaces_1.PolynomialLifting.exists_bounded_local_ideal_expansion (SmoothHypersurfaces_1.PolynomialLifting.tendsto_of_flat_valuation_transfer H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ relation_monomials s n d, c α))))
end ProjectiveVarieties_1

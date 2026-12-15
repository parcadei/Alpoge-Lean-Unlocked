import P.PolynomialSizeBounds_M82975
import P.EtaleSolutionProductRatio_M92924

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace SmoothHypersurfaces_1
theorem PolynomialLifting.map_polynomial_of_coefficients {n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : bounded_family_indices n d → A) : map f (weighted_eval_linear x) = weighted_eval_linear fun α => f (x α) := by
  simp only [weighted_eval_linear, map_sum, map_monomial]
theorem PolynomialLifting.hom {n d : ℕ} {A : Type} [CommRing A] (x : bounded_family_indices n d → A) : (weighted_eval_linear x).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (PolynomialLifting.finrank_adjoin_le_card_of_galois_labels.1 α.2)
theorem PolynomialLifting.exists_rescaled_parameter_bounds (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) {n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : bounded_family_indices n d → K) (y : bounded_family_indices n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (dot_product_singleton_words : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : finite_family_count_condition n → A), ∀ α, (z α : Ω) = (subst g.val (map j (weighted_eval_linear x))).coeff α ∧ (subst G.val (map f (weighted_eval_linear y))).coeff α = ψ (z α) ∧ (α ∉ bounded_family_indices n d → z α = 0) := by
  obtain ⟨G, hG⟩ := PolynomialLifting.eta_100 A g m1 dot_product_singleton_words
  choose m hm using h
  have e1 := ((exists_subst_hom_preserving_constant n A (weighted_eval_linear fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((exists_subst_hom_preserving_constant n A (weighted_eval_linear fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ ψ).1 G.val
  rw [hG, PolynomialLifting.map_polynomial_of_coefficients] at e1
  rw [PolynomialLifting.map_polynomial_of_coefficients, funext hm] at e2
  have spe_100 : (Matrix.GeneralLinearGroup.map ψ G).val = G.val.map ψ := rfl
  refine ⟨Matrix.GeneralLinearGroup.map ψ G, fun α => (subst G.val (weighted_eval_linear fun α => (⟨_, m α⟩ : A))).coeff α, fun α => ⟨?_, ?_, fun a => ?_⟩⟩
  · rw [PolynomialLifting.map_polynomial_of_coefficients]
    exact (coeff_map A.subtype _ α).symm.trans (congrArg (·.coeff α) e1)
  · rw [spe_100, PolynomialLifting.map_polynomial_of_coefficients, ← e2, coeff_map]
  · exact ((exists_subst_hom_preserving_constant n A _).2.2.1 G.val d (PolynomialLifting.hom _)).coeff_eq_zero (mt PolynomialLifting.finrank_adjoin_le_card_of_galois_labels.2 a)
theorem PolynomialLifting.up {L : Type} [Field L] {H H' : ℝ} {x : L} (h : Pol_100 H x) (l : H ≤ H') : Pol_100 H' x :=
  ⟨h.1.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩, fun ι => (h.2 ι).trans l⟩
theorem PolynomialLifting.exists_bounded_local_ideal_expansion {L : Type} [Field L] : Pol_100 (1 : ℕ) (0 : L) :=
  ⟨⟨1, one_pos, le_rfl, by rw [mul_zero]; exact isIntegral_zero⟩, fun ι => by rw [map_zero, norm_zero]; exact Nat.cast_nonneg _⟩
theorem valuation_of_integral_zero_set_bounds : substitution_and_coefficient_derivation_laws → IntegralZeroSetBounds → polynomial_size_dedekind_prime_condition → specialized_root_polynomial_size_bound → local_dedekind_condition := by
  intro exists_subst_hom_preserving_constant sp sh sr n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (bounded_family_indices n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ bounded_family_indices n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ bounded_family_indices n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, affine_combination_mem_target, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at affine_combination_mem_target
  obtain ⟨G, z, hz⟩ := PolynomialLifting.exists_rescaled_parameter_bounds exists_subst_hom_preserving_constant j (algebraMap F L) x y g A ψ affine_combination_mem_target.2.1 affine_combination_mem_target.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ bounded_family_indices n d
  · have k := PolynomialLifting.exists_quartic_duplication_matrix j (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) affine_combination_mem_target.1 hP (z α) (hQ α).1 (affine_combination_mem_target.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact PolynomialLifting.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (PolynomialLifting.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact PolynomialLifting.up PolynomialLifting.exists_bounded_local_ideal_expansion (PolynomialLifting.tendsto_of_flat_valuation_transfer H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ bounded_family_indices n d, c α))))
end SmoothHypersurfaces_1

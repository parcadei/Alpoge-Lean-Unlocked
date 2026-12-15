module
public import P.ExistsChartForParameterFiber_M04861
public import P.AevalSpecializedLaw_M04989

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.compatibility_condition_2
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {E : Type} [Field E] [Algebra k E]

private theorem aeval_smul_of_is_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem evaluate_difference_coordinate (G : ω.CompleteProjectiveAdditionLaws) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous_1 σ) {P Q : G.FieldValuedPoint E} {x y : Fin (r + 1) → E} (hx : P.BaseChangeCompatibility x) (hy : Q.BaseChangeCompatibility y)
    (hPQ : (P - Q).power_series_evaluation_condition σ) (i : ι') (j : Fin G.n) : aeval x (specialize_second_block (σ i) (G.law j) y) = 0 := by
  obtain ⟨e, he⟩ := hσ i
  rw [aeval_specialized_law]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  by_cases h0 : (fun l => aeval (Sum.elim x y) (G.law j l)) = 0
  · obtain ⟨z, hz⟩ : ∃ z, (P - Q).BaseChangeCompatibility z := ⟨_, HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep _⟩
    have h1 := aeval_smul_of_is_homogeneous he (0 : E) z
    rw [zero_smul, (hz.affine_ratio_cover_compatibility hσ).1 hPQ i, mul_zero] at h1
    rw [h0]
    exact h1
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    have hs : (P - Q).BaseChangeCompatibility fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P Q x y hx hy j l hl
    exact (hs.affine_ratio_cover_compatibility hσ).1 hPQ i

theorem difference_condition_of_coordinate_equalities (hρ : Homogeneous_1 ρ) (G : ω.CompleteProjectiveAdditionLaws) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous_1 σ) {P' Q : G.FieldValuedPoint E} {x y : Fin (r + 1) → E} (hx : P'.BaseChangeCompatibility x) (hy : Q.BaseChangeCompatibility y)
    (h : ∀ i j, aeval x (specialize_second_block (σ i) (G.law j) y) = 0) : (P' - Q).power_series_evaluation_condition σ := by
  obtain ⟨j, l, hjl⟩ := G.complete E P' Q x y hx hy
  have hs : (P' - Q).BaseChangeCompatibility fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P' Q x y hx hy j l hjl
  refine (hs.affine_ratio_cover_compatibility hσ).2 fun i => ?_
  have := h i j
  rw [aeval_specialized_law] at this
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using this

theorem aeval_homogeneous_component_eq_zero_1 [Infinite E] (hρ : Homogeneous_1 ρ) (G : ω.CompleteProjectiveAdditionLaws)
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hσ : Homogeneous_1 σ) {P Q : G.FieldValuedPoint E} {x y : Fin (r + 1) → E}
    (hx : P.BaseChangeCompatibility x) (hy : Q.BaseChangeCompatibility y) (hPQ : (P - Q).power_series_evaluation_condition σ) (i : ι') (j : Fin G.n) (d : ℕ) :
    aeval x (homogeneousComponent d (specialize_second_block (σ i) (G.law j) y)) = 0 := by
  set p := specialize_second_block (σ i) (G.law j) y
  have hsum : ∀ t : E, aeval (t • x) p =
      ∑ d ∈ Finset.range (p.totalDegree + 1), t ^ d * aeval x (homogeneousComponent d p) := by
    intro t
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      aeval_smul_of_is_homogeneous (homogeneousComponent_isHomogeneous d p) t x
  set F : Polynomial E := ∑ d ∈ Finset.range (p.totalDegree + 1),
    Polynomial.C (aeval x (homogeneousComponent d p)) * Polynomial.X ^ d with h_loc_13165
  have hF : ∀ t, F.eval t = aeval (t • x) p := by
    intro t
    simp only [h_loc_13165, hsum, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ.diff (Set.finite_singleton (0 : E))).mono fun t ht => ?_
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at ht
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hF]
    exact evaluate_difference_coordinate G hσ (hx.smul ht) hy hPQ i j
  by_cases hd : d ≤ p.totalDegree
  · have := congrArg (fun q : Polynomial E => q.coeff d) hF0
    simp only [h_loc_13165, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at this
    simpa [Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero d p (by omega), map_zero]

theorem fixed_coordinates_of_difference_condition (hρ : Homogeneous_1 ρ) (G : ω.CompleteProjectiveAdditionLaws) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous_1 σ) (f : E →ₐ[k] E) {P Q : G.FieldValuedPoint E} {x y : Fin (r + 1) → E} (hx : P.BaseChangeCompatibility x)
    (hfx : ∀ l, f (x l) = x l) (hy : Q.BaseChangeCompatibility y) (hPQ : (P - Q).power_series_evaluation_condition σ) :
    ∃ Q' : G.FieldValuedPoint E, Q'.BaseChangeCompatibility (fun l => f (y l)) ∧ (P - Q').power_series_evaluation_condition σ := by
  refine ⟨G.map hρ f Q, G.base_change_compatibility_map hρ f hy, ?_⟩
  have hP : G.map hρ f P = P := by
    refine HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext ?_ hx
    have := G.base_change_compatibility_map hρ f hx
    simpa only [hfx] using this
  obtain ⟨z, hz⟩ : ∃ z, (P - Q).BaseChangeCompatibility z := ⟨_, HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep _⟩
  have hfz := G.base_change_compatibility_map hρ f hz
  rw [map_sub, hP] at hfz
  refine (hfz.affine_ratio_cover_compatibility hσ).2 fun i => ?_
  have hcomp := congrArg (fun φ : MvPolynomial (Fin (r + 1)) k →ₐ[k] E => φ (σ i)) (MvPolynomial.comp_aeval z f)
  simp only [AlgHom.comp_apply] at hcomp
  rw [← hcomp, (hz.affine_ratio_cover_compatibility hσ).1 hPQ i, map_zero]

end Corollaries_1.LogCotangent_1.compatibility_condition_2

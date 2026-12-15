import P.WeightPairingOfTwistedConjugacy_M52665
import P.LiftUniqueOfJacobian_M76406

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.Z.PolynomialExpressionBound
open Matrix MvPolynomial Filter Topology finite_scale_index.H
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)
open is_admissible_matrix (ultrafilter_limit_condition)
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height field_height_constant)
open Module (finrank)
section
variable {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x x' : ℕ → κ → ℂ} {ξ : κ → ℂ}
theorem eval_frobenius_scaling (u : κ → ℂ) (Q : MvPolynomial κ K) : eval u (MvPolynomial.map (algebraMap K ℂ) Q) = aeval u Q :=
  (eval_map _ _ _).trans (aeval_def _ _).symm
theorem is_algebraic_union_iff_dependent : ultrafilter_limit_condition K 𝒰 x ξ ↔ ∀ Q : MvPolynomial κ K, aeval ξ Q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) Q = 0 := by
  refine ⟨fun h Q => ?_, fun h P hP => ?_⟩
  · simpa only [eval_frobenius_scaling] using h _ (is_admissible_matrix.scalar_extension_property.spec_stalk_over_iff.2 ⟨Q, rfl⟩)
  · obtain ⟨Q, rfl⟩ := is_admissible_matrix.scalar_extension_property.spec_stalk_over_iff.1 hP
    simpa only [eval_frobenius_scaling] using h Q
theorem eval_aeval_sum_option (u : κ → ℂ) (P Q : MvPolynomial κ K) : aeval u (P - Q) = aeval u P - aeval u Q :=
  (aeval u : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.map_sub P Q
variable (h : ultrafilter_limit_condition K 𝒰 x ξ)
include h
theorem ultrafilter_limit_precomp (π : κ' → κ) : ultrafilter_limit_condition K 𝒰 (fun m => x m ∘ π) (ξ ∘ π) := is_algebraic_union_iff_dependent.2 fun Q => by
  simpa only [aeval_rename] using is_algebraic_union_iff_dependent.1 h (rename π Q)
theorem adjoint_chart_relation (i j : κ) : ξ i = ξ j ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = x m j := by
  have e : ∀ u : κ → ℂ, aeval u (X i - X j : MvPolynomial κ K) = 0 ↔ u i = u j := fun u =>
    (Eq.congr_left ((eval_aeval_sum_option u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (aeval_X u j)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((is_algebraic_union_iff_dependent.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem eq_one_iff_eventually_eq_one (i : κ) : ξ i = 1 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = 1 := by
  have e : ∀ u : κ → ℂ, aeval u (X i - 1 : MvPolynomial κ K) = 0 ↔ u i = 1 := fun u =>
    (Eq.congr_left ((eval_aeval_sum_option u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (map_one _)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((is_algebraic_union_iff_dependent.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem dependent_finset_prod_1 (T : Finset κ') (π : κ' → κ) : ∏ i ∈ T, ξ (π i) ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), ∏ i ∈ T, x m (π i) ≠ 0 := by
  have := is_algebraic_union_iff_dependent.1 h (∏ i ∈ T, X (π i))
  simp only [map_prod, aeval_X] at this
  exact (not_congr this).trans Ultrafilter.eventually_not.symm
theorem ultrafilter_limit_congr_1 (e : ∀ᶠ m in (𝒰 : Filter ℕ), x m = x' m) : ultrafilter_limit_condition K 𝒰 x' ξ := fun P hP =>
  (h P hP).trans (eventually_congr (e.mono fun m a => by rw [a]))
end

end finite_scale_index.Z.PolynomialExpressionBound

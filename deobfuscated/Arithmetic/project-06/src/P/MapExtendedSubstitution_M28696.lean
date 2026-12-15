import P.SiegelGeneratorOfLift_M96865
import P.ExistsSeparatingVectorOverBase_M42386

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses

namespace is_globally_integral

variable {F E γ σ : Type} [Field F] [Field E] [Algebra F E] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))

omit [Fintype σ] [DecidableEq σ] in
theorem map_extended_substitution (π : E →ₗ[F] F) (c : γ → F) (t : Fin s → F) (ϑ : F) (w : γ ⊕ Fin s → E)
    (l : σ ⊕ Fin r) :
    π (𝒮.extended_substitution (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w l) =
      𝒮.extended_substitution c t ϑ (π ∘ w) l := by
  rw [CoprimePolynomialSums.evaluation_eq_sum_single, CoprimePolynomialSums.evaluation_eq_sum_single (z := π ∘ w), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (Pi.single k 1 : γ ⊕ Fin s → E) = algebraMap F E ∘ Pi.single k 1 := by
    funext k'
    simp [Pi.single_apply, apply_ite (algebraMap F E)]
  rw [h, CoprimePolynomialSums.extended_substitution_map, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
    Function.comp_apply]

omit [DecidableEq σ] in
theorem integral_parameter_linear_projection (π : E →ₗ[F] F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {c : γ → F} {t : Fin s → F}
    {ϑ : F} (w : γ → E)
    (h : 𝒮.integral_parameter_condition ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w) :
    𝒮.integral_parameter_condition ρ c t ϑ (π ∘ w) := by
  intro i
  have h' := congrArg π (h i)
  rw [map_zero, map_sum] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.exists_geometric_bound_of_generators (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) =
      fun l => (algebraMap F E).toIntAlgHom (𝒮.exists_geometric_bound_of_generators c t ϑ l) :=
    funext fun l => CoprimePolynomialSums.generator_bound_map_comp 𝒮 _ c t ϑ l
  have hw : π ∘ Sum.elim w (0 : Fin s → E) = Sum.elim (π ∘ w) 0 := by
    funext k
    cases k <;> simp
  have hA : MvPolynomial.aeval (𝒮.exists_geometric_bound_of_generators (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ))
      (pderiv l (ρ i)) = algebraMap F E (MvPolynomial.aeval (𝒮.exists_geometric_bound_of_generators c t ϑ) (pderiv l (ρ i))) := by
    rw [hc]
    exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  have hL : π (𝒮.extended_substitution (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim w 0) l) =
      𝒮.extended_substitution c t ϑ (Sum.elim (π ∘ w) 0) l := by
    rw [map_extended_substitution, hw]
  rw [hA, CoprimePolynomialSums.generator_bound_map_comp, ← mul_assoc ((algebraMap F E) _), ← map_mul, ← Algebra.smul_def,
    map_smul, hL, smul_eq_mul, mul_assoc]

end is_globally_integral

theorem global_integrality : is_globally_integral := fun _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 ρ π c t ϑ =>
  ⟨fun w l => is_globally_integral.map_extended_substitution 𝒮 π c t ϑ w l, fun w h => is_globally_integral.integral_parameter_linear_projection 𝒮 π ρ w h⟩

end w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6

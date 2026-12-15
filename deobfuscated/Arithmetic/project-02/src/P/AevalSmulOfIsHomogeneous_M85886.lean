module
public import P.SubextensionBoundLift_M32514
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Normal.Basic

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.intermediate_degree_of_valuation_and_extension
open MvPolynomial w_arith.AmpleCotangent_1

section analytic_coordinate_bound
variable {R L n : Type} [CommRing R] [Field L] [Algebra R L] [Fintype n] (x y : n → L)

private def differentiable_on_fderiv_apply (p : MvPolynomial n R) : L := ∑ l, aeval x (pderiv l p) * y l

private theorem weight_add_eq_of_small_perturbation (p q : MvPolynomial n R) : differentiable_on_fderiv_apply x y (p + q) = differentiable_on_fderiv_apply x y p + differentiable_on_fderiv_apply x y q := by
  simp [differentiable_on_fderiv_apply, add_mul, Finset.sum_add_distrib]

private theorem directional_derivative_linear_combination {β : Type} (s : Finset β) (f : β → MvPolynomial n R) :
    differentiable_on_fderiv_apply x y (∑ i ∈ s, f i) = ∑ i ∈ s, differentiable_on_fderiv_apply x y (f i) := by
  simp only [differentiable_on_fderiv_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

private theorem polynomial_directional_derivative_mul (p q : MvPolynomial n R) :
    differentiable_on_fderiv_apply x y (p * q) = aeval x p * differentiable_on_fderiv_apply x y q + aeval x q * differentiable_on_fderiv_apply x y p := by
  simp only [differentiable_on_fderiv_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem directional_derivative_constant (c : R) : differentiable_on_fderiv_apply x y (C c : MvPolynomial n R) = 0 := by
  simp [differentiable_on_fderiv_apply]

private theorem differentiable_on_fderiv_apply_X [DecidableEq n] (j : n) : differentiable_on_fderiv_apply x y (X j : MvPolynomial n R) = y j := by
  simp [differentiable_on_fderiv_apply, pderiv_X, Pi.single_apply]

private theorem directional_derivative_constant_mul (c : R) (p : MvPolynomial n R) : differentiable_on_fderiv_apply x y (C c * p) = algebraMap R L c * differentiable_on_fderiv_apply x y p := by
  rw [polynomial_directional_derivative_mul, directional_derivative_constant]
  simp

private theorem directional_derivative_coordinate_pow_zero [DecidableEq n] {b : n} (hxb : x b = 1) (hyb : y b = 0) (m : ℕ) :
    differentiable_on_fderiv_apply x y (X b ^ m : MvPolynomial n R) = 0 := by
  induction m with
  | zero => simpa using directional_derivative_constant x y (1 : R)
  | succ m ih => rw [pow_succ, polynomial_directional_derivative_mul, ih, differentiable_on_fderiv_apply_X, hyb]; simp

private theorem directional_derivative_map {k E : Type} [CommRing k] [CommRing E] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] (p : MvPolynomial n k) : differentiable_on_fderiv_apply x y (map (algebraMap k E) p) = differentiable_on_fderiv_apply x y p := by
  simp [differentiable_on_fderiv_apply, pderiv_map, aeval_map_algebraMap]

private theorem eval_and_derivative_zero_of_mem_ideal {ι : Type} {ρ : ι → MvPolynomial n R}
    (h : ∀ i, aeval x (ρ i) = 0 ∧ differentiable_on_fderiv_apply x y (ρ i) = 0) {p : MvPolynomial n R} (hp : p ∈ Ideal.span (Set.range ρ)) :
    aeval x p = 0 ∧ differentiable_on_fderiv_apply x y p = 0 := by
  induction hp using Submodule.span_induction with
  | mem q hq => obtain ⟨i, rfl⟩ := hq; exact h i
  | zero => simp [differentiable_on_fderiv_apply]
  | add p q _ _ hp hq => exact ⟨by simp [hp.1, hq.1], by rw [weight_add_eq_of_small_perturbation, hp.2, hq.2, add_zero]⟩
  | smul a p _ hp => exact ⟨by simp [smul_eq_mul, hp.1], by rw [smul_eq_mul, polynomial_directional_derivative_mul, hp.1, hp.2]; simp⟩

end analytic_coordinate_bound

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

private theorem normalized_chart_tangent_condition (S : SmoothHomogeneousPresentation) {ι : Type} {ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k}
    (h_loc_20176 : S.presentation_equations_condition ρ₁) {L : Type} [Field L] [Algebra S.k L] {x y : Fin (S.r + 1) → L} (hxy : Tangent_1 ρ₁ x y)
    {b : Fin (S.r + 1)} (hxb : x b = 1) (hyb : y b = 0) (f : MvPolynomial (Fin (S.r + 1)) S.k)
    (hf : ∀ (P : S.G.FieldValuedPoint S.E) (z : Fin (S.r + 1) → S.E), P.BaseChangeCompatibility z → z b = 1 → aeval z f = 0) :
    differentiable_on_fderiv_apply x y f = 0 := by
  classical
  set N := f.totalDegree
  set p := ∑ j ∈ Finset.range (N + 1), X b ^ (N - j) * homogeneousComponent j f with h_arg_135
  have hp : p.IsHomogeneous N := by
    apply IsHomogeneous.sum
    intro j hj
    have h_le_4657 : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have := ((isHomogeneous_X S.k b).pow (N - j)).mul (homogeneousComponent_isHomogeneous j f)
    rwa [one_mul, Nat.sub_add_cancel h_le_4657] at this
  have hpe : ∀ z : Fin (S.r + 1) → S.E, z b = 1 → aeval z p = aeval z f := by
    intro z hz
    conv_rhs => rw [← sum_homogeneousComponent f]
    simp [h_arg_135, map_sum, hz]
    rfl
  have factorial_smul_divided_power : differentiable_on_fderiv_apply x y p = differentiable_on_fderiv_apply x y f := by
    rw [h_arg_135, directional_derivative_linear_combination]
    conv_rhs => rw [← sum_homogeneousComponent f]
    rw [directional_derivative_linear_combination]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [polynomial_directional_derivative_mul, directional_derivative_coordinate_pow_zero x y hxb hyb]
    simp [hxb]
  have hq : ∀ P : S.G.FieldValuedPoint S.E, aeval P.1.rep (X b * p) = 0 := by
    intro P
    set w : Fin (S.r + 1) → S.E := P.1.rep with h_arg_482
    by_cases hw : w b = 0
    · simp [hw]
    · have hz : P.BaseChangeCompatibility ((w b)⁻¹ • w) := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P).smul (inv_ne_zero hw)
      have h1 := hf P _ hz (by simp [hw])
      rw [← hpe _ (by simp [hw])] at h1
      have h2 := aeval_smul_of_is_homogeneous hp (w b) ((w b)⁻¹ • w)
      rw [smul_smul, mul_inv_cancel₀ hw, one_smul, h1, mul_zero] at h2
      rw [map_mul, h2, mul_zero]
  have h_loc_24861 : (X b * p).IsHomogeneous (N + 1) := by
    simpa [add_comm] using (isHomogeneous_X S.k b).mul hp
  obtain ⟨M, hM⟩ := (h_loc_20176 (X b * p) (N + 1) h_loc_24861).1 hq b
  have hρ : ∀ i, aeval x (ρ₁ i) = 0 ∧ differentiable_on_fderiv_apply x y (ρ₁ i) = 0 := fun i =>
    ⟨(hxy.2 i).1, by simpa [differentiable_on_fderiv_apply, mul_comm] using (hxy.2 i).2⟩
  have h0 := (eval_and_derivative_zero_of_mem_ideal x y hρ hM).2
  rw [polynomial_directional_derivative_mul, directional_derivative_coordinate_pow_zero x y hxb hyb, polynomial_directional_derivative_mul, differentiable_on_fderiv_apply_X] at h0
  simp [hxb, hyb] at h0
  rw [← factorial_smul_divided_power, h0]

private theorem chart_vanishing_under_endomorphism (S : SmoothHomogeneousPresentation) {b : Fin (S.r + 1)} (g : MvPolynomial (Fin (S.r + 1)) S.E)
    (hg : ∀ (P : S.G.FieldValuedPoint S.E) (z : Fin (S.r + 1) → S.E), P.BaseChangeCompatibility z → z b = 1 → aeval z g = 0)
    (τ : S.E →ₐ[S.k] S.E) {P : S.G.FieldValuedPoint S.E} {z : Fin (S.r + 1) → S.E} (hz : P.BaseChangeCompatibility z) (hzb : z b = 1) :
    ∑ α ∈ g.support, τ (g.coeff α) * α.prod (fun i e => z i ^ e) = 0 := by
  set e := AlgEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ)
  have hτ : ∀ u, τ (e.symm u) = u := fun u => e.apply_symm_apply u
  have hw := S.G.base_change_compatibility_map S.homogeneous (e.symm : S.E →ₐ[S.k] S.E) hz
  have h0 := hg _ _ hw (by simp [hzb])
  have h1 := congrArg τ h0
  rw [map_zero] at h1
  rw [← h1]
  conv_rhs => rw [g.as_sum]
  simp only [map_sum, aeval_monomial, map_mul, Algebra.algebraMap_self, RingHom.id_apply, map_finsuppProd, map_pow]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [hτ]

theorem tangent_vector_relation (S : SmoothHomogeneousPresentation) {ι : Type} {ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k}
    (h_loc_20176 : S.presentation_equations_condition ρ₁) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {x y : Fin (S.r + 1) → L} (hxy : Tangent_1 ρ₁ x y) {b : Fin (S.r + 1)} (hxb : x b = 1) (hyb : y b = 0)
    (g : MvPolynomial (Fin (S.r + 1)) S.E)
    (hg : ∀ (P : S.G.FieldValuedPoint S.E) (z : Fin (S.r + 1) → S.E), P.BaseChangeCompatibility z → z b = 1 → aeval z g = 0) :
    ∑ l, aeval x (pderiv l g) * y l = 0 := by
  classical
  change differentiable_on_fderiv_apply x y g = 0
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  set F₀ := IntermediateField.adjoin S.k (g.coeffs : Set S.E)
  haveI : FiniteDimensional S.k F₀ :=
    IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have mem : ∀ α, g.coeff α ∈ F₀ := fun α => by
    by_cases h : g.coeff α = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ (coeff_mem_coeffs α h)
  let c : (Fin (S.r + 1) →₀ ℕ) → F₀ := fun α => ⟨g.coeff α, mem α⟩
  let bind_map_algebra_map := Module.finBasis S.k F₀
  let γ := (Algebra.traceForm S.k F₀).dualBasis (traceForm_nondegenerate S.k F₀) bind_map_algebra_map
  let gt : Fin (Module.finrank S.k F₀) → MvPolynomial (Fin (S.r + 1)) S.k := fun t =>
    ∑ α ∈ g.support, monomial α (Algebra.trace S.k F₀ (c α * bind_map_algebra_map t))
  have hgt : ∀ t (P : S.G.FieldValuedPoint S.E) (z : Fin (S.r + 1) → S.E), P.BaseChangeCompatibility z → z b = 1 → aeval z (gt t) = 0 := by
    intro t P z hz hzb
    have key : ∀ σ : F₀ →ₐ[S.k] S.E, ∑ α ∈ g.support, σ (c α) * α.prod (fun i e => z i ^ e) = 0 := by
      intro σ
      rw [← chart_vanishing_under_endomorphism S g hg (σ.liftNormal S.E) hz hzb]
      refine Finset.sum_congr rfl fun α _ => ?_
      have := σ.liftNormal_commutes S.E (c α)
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
      rw [← this]
      rfl
    calc aeval z (gt t)
        = ∑ α ∈ g.support, (∑ σ : F₀ →ₐ[S.k] S.E, σ (bind_map_algebra_map t) * σ (c α)) * α.prod (fun i e => z i ^ e) := by
          simp only [gt, map_sum, aeval_monomial, trace_eq_sum_embeddings (E := S.E), map_mul]
          exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _]
      _ = ∑ σ : F₀ →ₐ[S.k] S.E, σ (bind_map_algebra_map t) * ∑ α ∈ g.support, σ (c α) * α.prod (fun i e => z i ^ e) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := Finset.sum_eq_zero fun σ _ => by rw [key σ, mul_zero]
  have hct : ∀ α t, (gt t).coeff α = Algebra.trace S.k F₀ (c α * bind_map_algebra_map t) := by
    intro α t
    simp only [gt, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have : c α = 0 := Subtype.ext (show g.coeff α = 0 by simpa using h)
      simp [this]
  have h_mem_1416 : g = ∑ t, C ((γ t : F₀) : S.E) * map (algebraMap S.k S.E) (gt t) := by
    ext α
    simp only [coeff_sum, coeff_C_mul, coeff_map, hct]
    have hrep : ∑ t, Algebra.trace S.k F₀ (c α * bind_map_algebra_map t) • γ t = c α := by
      have hr := γ.sum_repr (c α)
      have hc : ∀ t, γ.repr (c α) t = Algebra.trace S.k F₀ (c α * bind_map_algebra_map t) := fun t => by
        simp only [γ, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
      simpa only [hc] using hr
    have h2 := congrArg (algebraMap F₀ S.E) hrep
    simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply] at h2
    rw [← show algebraMap F₀ S.E (c α) = g.coeff α from rfl, ← h2]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_comm]; rfl
  rw [h_mem_1416, directional_derivative_linear_combination]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [directional_derivative_constant_mul, directional_derivative_map, normalized_chart_tangent_condition S h_loc_20176 hxy hxb hyb _ (hgt t), mul_zero]

end Corollaries_1.LogCotangent_1.intermediate_degree_of_valuation_and_extension

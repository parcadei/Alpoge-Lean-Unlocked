import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace polynomial_measure_property

open MvPolynomial
open Classical

def polynomial_expression_bound_map_of_monomials (ι : Type) [Fintype ι] : (ι → ℂ) →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i, (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ).smulRight (X i)

lemma linear_form_eq_sum_smul {ι : Type} [Fintype ι] (w : ι → ℂ) : polynomial_expression_bound_map_of_monomials ι w = ∑ i, w i • X i := by
  simp [polynomial_expression_bound_map_of_monomials]

def gram_form_eq_quadratic_of_sum {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (f fun j => if i = j then 1 else 0) * X i

lemma eval_binary_form {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (w : ι → ℂ) :
    eval w (gram_form_eq_quadratic_of_sum f) = f w := by
  rw [LinearMap.pi_apply_eq_sum_univ f w]
  simp [gram_form_eq_quadratic_of_sum, mul_comm]

lemma weighted_homogeneous_specialization_1 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) :
    (gram_form_eq_quadratic_of_sum f).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i

lemma gram_form_ne_zero_of_algebraic_independent {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (hf : f ≠ 0) : gram_form_eq_quadratic_of_sum f ≠ 0 := by
  intro h
  apply hf
  refine LinearMap.ext fun w => ?_
  simpa [h] using (eval_binary_form f w).symm

lemma prime_specialization_of_uniformizer {M ι : Type} [AddCommGroup M] [Module ℂ M] [Fintype ι]
    (φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M) (hk : ∀ q, (∀ i, φ (X i) q = 0) → q = 0)
    (s : Finset M) :
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, eval w P ≠ 0 →
      ∀ q ∈ Submodule.span ℂ (s : Set M), φ (polynomial_expression_bound_map_of_monomials ι w) q = 0 → q = 0 := by
  let R := MvPolynomial ι ℂ
  let _ : Module R M := Module.compHom M φ.toRingHom
  have eval2_smul_of_is_homogeneous : ∀ (r : R) (m : M), r • m = φ r m := fun _ _ => rfl
  have : IsScalarTower ℂ R M := ⟨fun c r m => by simp [eval2_smul_of_is_homogeneous, map_smul]⟩
  let N := Submodule.span R (s : Set M)
  have hfin := associatedPrimes.finite R N
  let V : Ideal R → Submodule ℂ (ι → ℂ) := fun p => (p.restrictScalars ℂ).comap (polynomial_expression_bound_map_of_monomials ι)
  have hex : ∀ p : Ideal R, ∃ f : (ι → ℂ) →ₗ[ℂ] ℂ, V p < ⊤ → f ≠ 0 ∧ V p ≤ LinearMap.ker f := by
    intro p
    by_cases h : V p < ⊤
    · obtain ⟨f, hf, hle⟩ := (V p).exists_le_ker_of_lt_top h
      exact ⟨f, fun _ => ⟨hf, hle⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using hex
  have hlt : ∀ p ∈ associatedPrimes R N, V p < ⊤ := by
    intro p hp
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
    obtain ⟨hpr, x, rfl⟩ := hp
    rw [lt_top_iff_ne_top]
    intro htop
    apply hpr.ne_top
    rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    have hx : x = 0 := by
      apply Subtype.ext
      apply hk
      intro i
      have hi : (fun j => if i = j then (1 : ℂ) else 0) ∈ V (Submodule.colon ⊥ {x}) := by
        rw [htop]; trivial
      have hi' : polynomial_expression_bound_map_of_monomials ι (fun j => if i = j then (1 : ℂ) else 0) = X i := by
        simp [linear_form_eq_sum_smul]
      simp only [V, Submodule.mem_comap, Submodule.restrictScalars_mem, hi',
        Submodule.mem_colon_singleton, Submodule.mem_bot] at hi
      exact congrArg Subtype.val hi
    simp [hx]
  refine ⟨∏ p ∈ hfin.toFinset, gram_form_eq_quadratic_of_sum (f p), ∑ p ∈ hfin.toFinset, 1, ?_, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    exact gram_form_ne_zero_of_algebraic_independent _ (hf p (hlt p hp)).1
  · exact IsHomogeneous.prod _ _ _ fun p _ => weighted_homogeneous_specialization_1 _
  · intro w hw q hq tan_101
    by_contra eva_108
    have h_loc_10654 : q ∈ N := Submodule.span_le_restrictScalars ℂ R (s : Set M) hq
    have hreg : ¬ IsSMulRegular N (polynomial_expression_bound_map_of_monomials ι w) := by
      intro hr
      apply eva_108
      have : (⟨q, h_loc_10654⟩ : N) = 0 := by
        apply hr
        apply Subtype.ext
        simp [eval2_smul_of_is_homogeneous, tan_101]
      exact congrArg Subtype.val this
    have hmem : polynomial_expression_bound_map_of_monomials ι w ∈ ⋃ p ∈ associatedPrimes R N, (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R N]
      exact hreg
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p, hp, hwp⟩ := hmem
    apply hw
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨p, hfin.mem_toFinset.2 hp, ?_⟩
    rw [eval_binary_form]
    exact (hf p (hlt p hp)).2 (show w ∈ V p from hwp)

end polynomial_measure_property

theorem polynomial_measure_property : differentiable_germ_condition := by
  intro M ι _ _ _ T A hc hk hA
  classical
  obtain ⟨s, rfl⟩ := hA
  let S : Set (Module.End ℂ M) := Set.range T
  have hS : S.Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact hc i j
  have := Algebra.isMulCommutative_adjoin ℂ hS
  let _ : CommRing (Algebra.adjoin ℂ S) :=
    { (inferInstance : Ring (Algebra.adjoin ℂ S)) with
      mul_comm := fun a b => this.is_comm.comm a b }
  let ψ : MvPolynomial ι ℂ →ₐ[ℂ] Algebra.adjoin ℂ S :=
    MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M := (Algebra.adjoin ℂ S).val.comp ψ
  have h_loc_6306 : ∀ i, φ (MvPolynomial.X i) = T i := by
    intro i
    simp [φ, ψ]
  obtain ⟨P, e, hP, h_loc_15897, h_loc_2631⟩ := polynomial_measure_property.prime_specialization_of_uniformizer φ
    (fun q hq => hk q fun i => by simpa [h_loc_6306] using hq i) s
  refine ⟨P, e, hP, h_loc_15897, fun w hw q hq tan_101 => h_loc_2631 w hw q hq ?_⟩
  simpa [polynomial_measure_property.linear_form_eq_sum_smul, map_sum, map_smul, h_loc_6306] using tan_101

end w_arith.PolynomialLinearAlgebra_1.Count_1

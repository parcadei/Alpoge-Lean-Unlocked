import P.LinearSystemSolutionQuotSizeBound_M25056

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Fintype (card)

structure PresentationMatrixData {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : PointedFieldExtension σ r)
    (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.Pol_100 g
  degree : ∀ i, (MultivariateArithmetic.exponential_integrability_inequality.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : 𝓛.EtaleSolution x V A
  normal : ∀ b, 𝓛.augmented_coordinate_pair_condition x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = indexed_data_of_matrices 𝒩.ε x V A ν
  named : ∀ k φ, slice_intersection_dimension_bound 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (complement_jacobian fun i => MultivariateArithmetic.exponential_integrability_inequality.subst 𝓛.c (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
    if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0) else eval_sum_vars 𝓛.c (x ∘ .inl)
    (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((indexed_data_of_matrices 𝒩.ε x V A ν).A (.inl i))
    ((indexed_data_of_matrices 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  index_property : ∀ f, (𝒩.exists_chart_for_parameter_fiber f).valuation_weight_bound W
  factorial_smul_alternating_expansion : ∀ f, (∃ p, q (nm p) = (𝒩.exists_chart_for_parameter_fiber f).exists_valuation_adapted_coordinates (indexed_data_of_matrices 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.exists_chart_for_parameter_fiber f).subset_coordinate_polynomial (indexed_data_of_matrices 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ →
      μ.1 ∈ Set.range nm
  torsion_subgroup_reduction : ∀ f, is_etale_polynomial_presentation q (𝒩.exists_chart_for_parameter_fiber f).real (some (𝒩.classes.β f))
      ((𝒩.exists_chart_for_parameter_fiber f).local_exponent_sum_sub_correction (indexed_data_of_matrices 𝒩.ε x V A ν) D W l') ∧
    ∀ i, is_etale_polynomial_presentation q (𝒩.exists_chart_for_parameter_fiber f).real (𝒩.classes.z f i)
        ((𝒩.exists_chart_for_parameter_fiber f).eval2_pderiv_sum_smul_map (indexed_data_of_matrices 𝒩.ε x V A ν) i)

def polynomial_coefficient_condition_13 : Prop := bombieri_lang_height_conjecture_1 →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PointedFieldExtension σ r) (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  PresentationMatrixData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, eval_sum_vars c z.x (𝓛.ρ i) = 0 ∧ (MultivariateArithmetic.exponential_integrability_inequality.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (complement_jacobian fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, eval_sum_vars c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else eval_sum_vars c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def presentation_matrix_polynomial_identity_condition : Prop := bombieri_lang_height_conjecture_1 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PointedFieldExtension σ r) (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  PresentationMatrixData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      eval_sum_vars c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
          eval_sum_vars c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a)
              = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def polynomial_coefficient_bound : Prop := bombieri_lang_height_conjecture_1 → coordinate_data_map_compatibility →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PointedFieldExtension σ r) (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  PresentationMatrixData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.exists_chart_for_parameter_fiber f).Regular_1 z W ∧ is_etale_polynomial_presentation v (𝒩.exists_chart_for_parameter_fiber f).real (some (𝒩.classes.β f))
    ((𝒩.exists_chart_for_parameter_fiber f).local_exponent_sum_sub_correction z D W l') ∧ ∀ i, is_etale_polynomial_presentation v (𝒩.exists_chart_for_parameter_fiber f).real (𝒩.classes.z f i)
        ((𝒩.exists_chart_for_parameter_fiber f).eval2_pderiv_sum_smul_map z i)

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData

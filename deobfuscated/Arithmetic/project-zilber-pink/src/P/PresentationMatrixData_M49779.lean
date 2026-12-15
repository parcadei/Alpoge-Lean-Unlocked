import P.CoreParameterBound_M24606
import P.EtaleSolution_M27190

noncomputable section
namespace w_arith.RelativeForm_1.ProjectiveImageCriterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.One w_arith.V.local_taylor_congruence
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

def multivariate_elimination_condition_3 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.Pol_100 g → EtaleSolution 𝓛 c₀ x V A →
  ∀ l, (∀ i, Quo_100 (polynomial_degree_bound (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, Quo_100 (polynomial_degree_bound (card σ + r) g) (Sum.elim c₀ x) (A k l)

def polynomial_image_condition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def polynomial_image_bound : Prop := bombieri_lang_height_conjecture_1 → linear_system_solution_quot_size_bound → multivariate_elimination_condition_3

structure PresentationMatrixData {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) : Prop where
  size : 𝓛.Pol_100 g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : EtaleSolution 𝓛 c₀ x V A
  normal : ∀ b, augmented_coordinate_pair_condition 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = indexed_data_of_matrices 𝒩.ε x V A ν
  named : ∀ k φ, slice_intersection_dimension_bound 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (complement_jacobian fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else eval_nested_mv_polynomial c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((indexed_data_of_matrices 𝒩.ε x V A ν).A (.inl i))
    ((indexed_data_of_matrices 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  index_property : ∀ f, (𝒩.exists_chart_for_parameter_fiber f).valuation_weight_bound W
  factorial_smul_alternating_expansion : ∀ f, (∃ p, q (nm p) = (𝒩.exists_chart_for_parameter_fiber f).exists_valuation_adapted_coordinates (indexed_data_of_matrices 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.exists_chart_for_parameter_fiber f).subset_coordinate_polynomial (indexed_data_of_matrices 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ → μ.1 ∈ Set.range nm
  torsion_subgroup_reduction : ∀ f, is_etale_polynomial_presentation q (𝒩.exists_chart_for_parameter_fiber f).real (some (𝒩.classes.β f))
      ((𝒩.exists_chart_for_parameter_fiber f).local_exponent_sum_sub_correction (indexed_data_of_matrices 𝒩.ε x V A ν) D W l') ∧
    ∀ i, is_etale_polynomial_presentation q (𝒩.exists_chart_for_parameter_fiber f).real (𝒩.classes.z f i) ((𝒩.exists_chart_for_parameter_fiber f).eval2_pderiv_sum_smul_map (indexed_data_of_matrices 𝒩.ε x V A ν) i)

def polynomial_coefficient_condition_13 : Prop := bombieri_lang_height_conjecture_1 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S),
  PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, eval_nested_mv_polynomial c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, eval_nested_mv_polynomial c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else eval_nested_mv_polynomial c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def presentation_matrix_polynomial_identity_condition : Prop := bombieri_lang_height_conjecture_1 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, eval_nested_mv_polynomial c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, eval_nested_mv_polynomial c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def polynomial_coefficient_bound : Prop := bombieri_lang_height_conjecture_1 → coordinate_data_map_compatibility → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.exists_chart_for_parameter_fiber f).Regular_1 z W ∧ is_etale_polynomial_presentation v (𝒩.exists_chart_for_parameter_fiber f).real (some (𝒩.classes.β f)) ((𝒩.exists_chart_for_parameter_fiber f).local_exponent_sum_sub_correction z D W l') ∧
    ∀ i, is_etale_polynomial_presentation v (𝒩.exists_chart_for_parameter_fiber f).real (𝒩.classes.z f i) ((𝒩.exists_chart_for_parameter_fiber f).eval2_pderiv_sum_smul_map z i)

def pointed_extension_substitution {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set F :=
  let z := indexed_data_of_matrices ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = slice_intersection_dimension_bound z k) ∨ y = aeval x (complement_jacobian fun i => subst c₀ (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else eval_nested_mv_polynomial c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : AnalyticLocalSection σ s 𝓛.s r, κ.Regular_1 z W ∧ (y = κ.exists_valuation_adapted_coordinates z ∨ (∃ i, y = κ.subset_coordinate_polynomial z i) ∨
      y = (κ.local_exponent_sum_sub_correction z D W l').1 / (κ.local_exponent_sum_sub_correction z D W l').2.1 ∨ ∃ i, y = (κ.eval2_pderiv_sum_smul_map z i).1 / (κ.eval2_pderiv_sum_smul_map z i).2.1))}

def pointed_polynomial_specialization_condition : Prop := bombieri_lang_height_conjecture_1 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.Pol_100 g → EtaleSolution 𝓛 c₀ x V A → r' ≤ card σ →
  (∀ b l, Quo_100 g (Sum.elim c' x) (ν b l)) →
  let P := pointed_extension_substitution 𝓛 c₀ ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ auxiliary_monomial_count_bound (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, Quo_100 (pointed_extension_degree_bound (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y

def polynomial_degree_hypothesis : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A, 𝓛.Pol_100 g → EtaleSolution 𝓛 c₀ x V A → (∀ i, Bounded_1 g (lifted_relation_family 𝓛 γ' i)) ∧
    polynomial_coordinate_family_condition (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim c₀ c') (lifted_relation_family 𝓛 γ' i)) x

def polynomial_degree_condition_155 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (𝓜 : ProjectiveImageCriterion γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → F) (wei_130 : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), projective_ideal_condition 𝓜 I → q ∘ co = x →
  PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f) ∧ eval_nested_mv_polynomial (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    eval_nested_mv_polynomial (Sum.elim c₀ c') x (den f) * q (sym f) = eval_nested_mv_polynomial (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), graded_configuration_bound I c → DifferentialGenericPoint 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) (den f)) ∧
      v (sym f) * eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) (den f) = eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) (num f)) →
    (∀ h, Bounded_1 (2 * (reconstruction_degree_sum_bound (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      eval_nested_mv_polynomial (Sum.elim c₀ c') x h = 0 → eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) h = 0) →
    𝒩.EncodingSizeBounds 𝓛 δ D W l' (c ∘ wei_130 ∘ Sum.inl) T v

def polynomial_height_reduction_2 : Prop := multivariate_elimination_condition_3 → mv_polynomial_coefficient_condition_1 → coordinate_data_map_compatibility → polynomial_elimination_condition_50 → polynomial_fiber_condition →
  pointed_polynomial_specialization_condition

def height_reduction_of_bombieri_lang : Prop := bombieri_lang_height_conjecture_1 → polynomial_atlas_condition_6 → polynomial_coefficient_condition_13 → presentation_matrix_polynomial_identity_condition → polynomial_coefficient_bound → coordinate_data_map_compatibility →
  polynomial_degree_condition_155

def arithmetic_height_reduction_2 : Prop := polynomial_degree_hypothesis → pointed_polynomial_specialization_condition → polynomial_image_condition → polynomial_fiber_condition → polynomial_degree_condition_155 → auxiliary_power_growth →
  siegel_generator_step_growth_transfer

end w_arith.RelativeForm_1.ProjectiveImageCriterion

module
public import P.PresentationMatrixData_M90271

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.One w_arith.V.local_taylor_congruence
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

def auxiliary_monomial_count_bound (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (monomial_count_bound_1 N s' W + 1)

def pointed_extension_degree_bound (N g W D l' : ℕ) : ℕ :=
  100 * (local_reconstruction_weight N W D l' + polynomial_degree_bound N g + 3) * (N + 1) ^ 2 * (polynomial_degree_bound N g + g + 2)

def polynomial_degree_parameter_1 (a g : ℕ) : ℕ := (a + g + 2) ^ (5 * a + 50)

def pointed_extension_substitution {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : PointedFieldExtension σ r) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := indexed_data_of_matrices ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = slice_intersection_dimension_bound z k) ∨ y = aeval x (complement_jacobian fun i => subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else eval_nested_mv_polynomial 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : AnalyticLocalSection σ s 𝓛.s r, κ.Regular_1 z W ∧ (y = κ.exists_valuation_adapted_coordinates z ∨ (∃ i, y = κ.subset_coordinate_polynomial z i) ∨
      y = (κ.local_exponent_sum_sub_correction z D W l').1 / (κ.local_exponent_sum_sub_correction z D W l').2.1 ∨ ∃ i, y = (κ.eval2_pderiv_sum_smul_map z i).1 / (κ.eval2_pderiv_sum_smul_map z i).2.1))}

def lifted_relation_family {σ : Type} {r : ℕ} (𝓛 : PointedFieldExtension σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def pointed_polynomial_specialization_condition : Prop := bombieri_lang_height_conjecture_1 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : PointedFieldExtension σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.Pol_100 g → 𝓛.EtaleSolution x V A → r' ≤ card σ →
  (∀ b l, Quo_100 g (Sum.elim c' x) (ν b l)) →
  let P := pointed_extension_substitution 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ auxiliary_monomial_count_bound (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, Quo_100 (pointed_extension_degree_bound (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def polynomial_degree_hypothesis : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PointedFieldExtension σ r) (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.Pol_100 g → 𝓛.EtaleSolution x V A → (∀ i, Bounded_1 g (lifted_relation_family 𝓛 γ' i)) ∧
    polynomial_coordinate_family_condition (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim 𝓛.c c') (lifted_relation_family 𝓛 γ' i)) x

def polynomial_degree_condition_155 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : PointedFieldExtension σ r) (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (𝓜 : ProjectiveImageCriterion γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (wei_130 : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), projective_ideal_condition 𝓜 I → q ∘ co = x →
  PresentationMatrixData 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f) ∧ eval_nested_mv_polynomial (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    eval_nested_mv_polynomial (Sum.elim 𝓛.c c') x (den f) * q (sym f) = eval_nested_mv_polynomial (Sum.elim 𝓛.c c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), graded_configuration_bound I c → DifferentialGenericPoint 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) (den f)) ∧
      v (sym f) * eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) (den f) = eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) (num f)) →
    (∀ h, Bounded_1 (2 * (reconstruction_degree_sum_bound (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      eval_nested_mv_polynomial (Sum.elim 𝓛.c c') x h = 0 → eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) h = 0) →
    𝒩.EncodingSizeBounds 𝓛 δ D W l' (c ∘ wei_130 ∘ Sum.inl) T v

def polynomial_lattice_condition_1 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + auxiliary_monomial_count_bound N s' W ≤ polynomial_degree_parameter_1 a g ∧ pointed_extension_degree_bound N g W D l' ≤ polynomial_degree_parameter_1 a g ∧
    2 * (reconstruction_degree_sum_bound N g W D l' + 1) * (auxiliary_monomial_count_bound N s' W * pointed_extension_degree_bound N g W D l' + 1) ≤ polynomial_degree_parameter_1 a g ∧
    monomial_count_bound_1 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ polynomial_degree_parameter_1 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ polynomial_degree_parameter_1 a g ∧
    polynomial_degree_parameter_1 a g ≤ power_growth_bound a g

def polynomial_height_reduction_2 : Prop := multivariate_elimination_condition_3 → mv_polynomial_coefficient_condition_1 → coordinate_data_map_compatibility → polynomial_elimination_condition_50 → polynomial_fiber_condition →
  pointed_polynomial_specialization_condition
def height_reduction_of_bombieri_lang : Prop := bombieri_lang_height_conjecture_1 → polynomial_atlas_condition_6 → polynomial_coefficient_condition_13 → presentation_matrix_polynomial_identity_condition → polynomial_coefficient_bound → coordinate_data_map_compatibility →
  polynomial_degree_condition_155
def polynomial_coordinate_condition_18 : Prop := polynomial_degree_hypothesis → pointed_polynomial_specialization_condition → polynomial_image_condition → polynomial_fiber_condition → polynomial_degree_condition_155 → polynomial_lattice_condition_1 →
  siegel_generator_step_growth_transfer

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

import P.EffectiveFormBoundMono_M25236
import P.EtaleSolution_M04379

noncomputable section
namespace w_arith.RelativeForm_1.ProjectiveImageCriterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.One w_arith.V.local_taylor_congruence
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

def multivariate_elimination_condition_3 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.Pol_100 g →
      EtaleSolution 𝓛 c₀ x V A →
  ∀ l, (∀ i, Quo_100 (polynomial_degree_bound (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, Quo_100 (polynomial_degree_bound (card σ + r) g) (Sum.elim c₀ x) (A k l)

def polynomial_image_condition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j =>
      Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def polynomial_image_bound : Prop := bombieri_lang_height_conjecture_1 → linear_system_solution_quot_size_bound → multivariate_elimination_condition_3

structure PresentationMatrixData {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.Pol_100 g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : EtaleSolution 𝓛 c₀ x V A
  normal : ∀ b, augmented_coordinate_pair_condition 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = indexed_data_of_matrices 𝒩.ε x V A ν
  named : ∀ k φ, slice_intersection_dimension_bound 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (complement_jacobian fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
      if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else eval_nested_mv_polynomial c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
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
  (s r r' δ g W D l' : ℕ) (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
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
  bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      eval_nested_mv_polynomial c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
      (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, eval_nested_mv_polynomial c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def polynomial_coefficient_bound : Prop := bombieri_lang_height_conjecture_1 → coordinate_data_map_compatibility →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.exists_chart_for_parameter_fiber f).Regular_1 z W ∧ is_etale_polynomial_presentation v (𝒩.exists_chart_for_parameter_fiber f).real (some (𝒩.classes.β f))
      ((𝒩.exists_chart_for_parameter_fiber f).local_exponent_sum_sub_correction z D W l') ∧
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
      y = (κ.local_exponent_sum_sub_correction z D W l').1 / (κ.local_exponent_sum_sub_correction z D W l').2.1 ∨ ∃ i, y =
          (κ.eval2_pderiv_sum_smul_map z i).1 / (κ.eval2_pderiv_sum_smul_map z i).2.1))}

def pointed_polynomial_specialization_condition : Prop := bombieri_lang_height_conjecture_1 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : PointedFieldExtension σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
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
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), projective_ideal_condition 𝓜 I → q ∘ co = x →
  PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f) ∧ eval_nested_mv_polynomial (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    eval_nested_mv_polynomial (Sum.elim c₀ c') x (den f) * q (sym f) = eval_nested_mv_polynomial (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), graded_configuration_bound I c →
      DifferentialGenericPoint 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) (den f)) ∧
      v (sym f) * eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) (den f) = eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) (num f)) →
    (∀ h, Bounded_1 (2 * (reconstruction_degree_sum_bound (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      eval_nested_mv_polynomial (Sum.elim c₀ c') x h = 0 → eval_nested_mv_polynomial (c ∘ wei_130) (v ∘ co) h = 0) →
    𝒩.EncodingSizeBounds 𝓛 δ D W l' (c ∘ wei_130 ∘ Sum.inl) T v

def polynomial_height_reduction_2 : Prop := multivariate_elimination_condition_3 → mv_polynomial_coefficient_condition_1 → coordinate_data_map_compatibility → polynomial_elimination_condition_50 →
    polynomial_fiber_condition →
  pointed_polynomial_specialization_condition

def height_reduction_of_bombieri_lang : Prop := bombieri_lang_height_conjecture_1 → polynomial_atlas_condition_6 → polynomial_coefficient_condition_13 → presentation_matrix_polynomial_identity_condition → polynomial_coefficient_bound →
    coordinate_data_map_compatibility →
  polynomial_degree_condition_155

def arithmetic_height_reduction_2 : Prop := polynomial_degree_hypothesis → pointed_polynomial_specialization_condition → polynomial_image_condition → polynomial_fiber_condition →
    polynomial_degree_condition_155 → auxiliary_power_growth →
  siegel_generator_step_growth_transfer

end w_arith.RelativeForm_1.ProjectiveImageCriterion

end

noncomputable section
namespace w_arith.RelativeForm_1.ProjectiveImageCriterion
open w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
variable {F : Type} [Field F]

namespace polynomial_image_condition

def exists_complementary_rank_minor {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ F) (ν : Matrix (Fin r') σ F) :
    Fin s' ⊕ Fin r' → σ → F :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem span_range_minor_eq_top {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ F)
    (ν : Matrix (Fin r') σ F) (h : ∀ z : σ → F, ∃ y y', z =
        Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span F (Set.range (exists_complementary_rank_minor A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end polynomial_image_condition

open polynomial_image_condition in
theorem polynomial_image_condition_holds : polynomial_image_condition := by
  intro σ _ _ s' r' F _ A ν h
  obtain ⟨κ, a, -, hlo_136, hli⟩ := exists_linearIndependent' F (exists_complementary_rank_minor A ν)
  have htop : ⊤ ≤ Submodule.span F (Set.range (exists_complementary_rank_minor A ν ∘ a)) := by
    rw [hlo_136, span_range_minor_eq_top A ν h]
  let e : σ ≃ κ := (Pi.basisFun F σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent F
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (exists_complementary_rank_minor A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, exists_complementary_rank_minor]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end w_arith.RelativeForm_1.ProjectiveImageCriterion

end

noncomputable section
namespace w_arith.RelativeForm_1.ProjectiveImageCriterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.One
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
variable {F : Type} [Field F]

namespace polynomial_coefficient_bound

private theorem effective_form_bound_mono (hB : bombieri_lang_height_conjecture_1) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem degree_coeff_bound_variable (hB : bombieri_lang_height_conjecture_1) {τ : Type} (i : τ) :
    Bounded_1 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem bounded_of_variable_or_constant (hB : bombieri_lang_height_conjecture_1) {τ : Type} (g : ℕ) :
    Bounded_1 g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem bounded_zero_1 (hB : bombieri_lang_height_conjecture_1) {τ : Type} (g : ℕ) :
    Bounded_1 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem slice_bound_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : IndexedCoordinateData ι s s' r' S)
    (k : polynomial_family_space ι s s' r') : slice_intersection_dimension_bound (z.map f) k = f (slice_intersection_dimension_bound z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem universal_coordinate_data_map_eval {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : IndexedCoordinateData ι s s' r' S) :
    (universal_coordinate_data ι s s' r').map (aeval (R := ℤ) (slice_intersection_dimension_bound z)).toRingHom = z := by
  cases z
  simp [IndexedCoordinateData.map, universal_coordinate_data, slice_intersection_dimension_bound]

private theorem subset_coordinate_evaluation (hN : coordinate_data_map_compatibility) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : AnalyticLocalSection σ s s' r) {R : Type} [CommRing R] (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.subset_coordinate_polynomial z i = aeval (slice_intersection_dimension_bound z) (κ.subset_coordinate_polynomial (universal_coordinate_data (σ ⊕ Fin r) s s' r') i)) ∧
      κ.exists_valuation_adapted_coordinates z = aeval (slice_intersection_dimension_bound z) (κ.exists_valuation_adapted_coordinates (universal_coordinate_data (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.eval2_pderiv_sum_smul_map z i = Prod.map (aeval (slice_intersection_dimension_bound z)) (Prod.map (aeval (slice_intersection_dimension_bound z)) id)
        (κ.eval2_pderiv_sum_smul_map (universal_coordinate_data (σ ⊕ Fin r) s s' r') i)) ∧
      κ.local_exponent_sum_sub_correction z D W l' = Prod.map (aeval (slice_intersection_dimension_bound z)) (Prod.map (aeval (slice_intersection_dimension_bound z)) id)
        (κ.local_exponent_sum_sub_correction (universal_coordinate_data (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (slice_intersection_dimension_bound z)).toRingHom
      (universal_coordinate_data (σ ⊕ Fin r) s s' r')
  rw [universal_coordinate_data_map_eval] at h
  exact h

open scoped Classical in
def rename_polynomial_family {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : IndexedCoordinateData ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : polynomial_family_space ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, slice_intersection_dimension_bound name k = some (nm p) then X (.inr h.choose) else 0

private theorem coordinate_polynomial_bounded_one (hB : bombieri_lang_height_conjecture_1) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : IndexedCoordinateData ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : polynomial_family_space ι s s' r') :
    Bounded_1 1 (rename_polynomial_family (γ := γ) name nm k) := by
  unfold rename_polynomial_family
  split_ifs
  exacts [degree_coeff_bound_variable hB _, bounded_zero_1 hB 1]

private theorem indexed_coordinate_evaluation {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : IndexedCoordinateData ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (h_arg_11621 : ∀ k φ, slice_intersection_dimension_bound name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : polynomial_family_space ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (rename_polynomial_family name nm k) = slice_intersection_dimension_bound (name.map fun o => o.elim 0 u) k := by
  rw [slice_bound_map]
  unfold rename_polynomial_family
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : slice_intersection_dimension_bound name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := h_arg_11621 k φ hk
      exact absurd ⟨p, hk⟩ h

variable {EvenHeightInequalities γ Ξ S : Type} [CommRing S]

private theorem aeval_substitution {R : Type} [CommRing R] (θ : EvenHeightInequalities → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : EvenHeightInequalities → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial EvenHeightInequalities ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : bombieri_lang_height_conjecture_1) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : EvenHeightInequalities → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, Bounded_1 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S} (h_arg_8866 : bounded_relation_transfer G y w)
    {specialize_coefficients : EvenHeightInequalities → F}
    {weighted_idempotent_presentation : EvenHeightInequalities → S} (hy : ∀ k, aeval y (θ k) = specialize_coefficients k) (hw : ∀ k, aeval w (θ k) = weighted_idempotent_presentation k)
    {P Q : MvPolynomial EvenHeightInequalities ℤ}
    (hP : Bounded_1 b P) (hQ : Bounded_1 b Q) (o : Option Ξ)
    (h : aeval specialize_coefficients Q * o.elim 1 (y ∘ .inr) = aeval specialize_coefficients P) :
    aeval weighted_idempotent_presentation Q * o.elim 1 (w ∘ .inr) = aeval weighted_idempotent_presentation P := by
  have hP' := (hB EvenHeightInequalities (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB EvenHeightInequalities (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : Bounded_1 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [bounded_of_variable_or_constant hB 1, degree_coeff_bound_variable hB _]
  have hE : Bounded_1 G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (effective_form_bound_mono hB (Nat.le_succ _) hn)
    exact effective_form_bound_mono hB (by omega) hs
  have exi_115 : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : EvenHeightInequalities → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aeval_substitution θ u e he, aeval_substitution θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := h_arg_8866 _ hE (by rw [exi_115 y specialize_coefficients hy, h, sub_self])
  rwa [exi_115 w weighted_idempotent_presentation hw, sub_eq_zero] at h0

private theorem bombieri_lang_height_bound_of_relation_transfer (hB : bombieri_lang_height_conjecture_1) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : EvenHeightInequalities → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, Bounded_1 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S}
    (h_arg_8866 : bounded_relation_transfer G y w) {specialize_coefficients : EvenHeightInequalities → F} {weighted_idempotent_presentation : EvenHeightInequalities → S} (hy : ∀ k, aeval y (θ k) = specialize_coefficients k)
    (hw : ∀ k, aeval w (θ k) = weighted_idempotent_presentation k) {Φ : Type} {q : Φ → F} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (wed_100 : ∀ p, w (.inr p) = v (nm p)) (chart_coordinate_criterion : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial EvenHeightInequalities ℤ × MvPolynomial EvenHeightInequalities ℤ × ℤ × ℤ) (h₁ : Bounded_1 b Y.1) (h₂ : Bounded_1 b Y.2.1)
    (h : is_etale_polynomial_presentation q chart_coordinate_criterion μ (Prod.map (aeval specialize_coefficients) (Prod.map (aeval specialize_coefficients) id) Y)) :
    is_etale_polynomial_presentation v chart_coordinate_criterion μ (Prod.map (aeval weighted_idempotent_presentation) (Prod.map (aeval weighted_idempotent_presentation) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval specialize_coefficients Y.1 = 0 := h
    have := transfer hB hG hθ h_arg_8866 hy hw h₁ (bounded_zero_1 hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval weighted_idempotent_presentation Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ h_arg_8866 hy hw h₁ h₂ (some p)
      (by show aeval specialize_coefficients Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval weighted_idempotent_presentation Y.2.1 * w (.inr p) = aeval weighted_idempotent_presentation Y.1 at this
    rwa [wed_100, hp] at this

end polynomial_coefficient_bound

open polynomial_coefficient_bound in
theorem polynomial_coefficient_bound_holds_1 : polynomial_coefficient_bound := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h_loc_15316 h_arg_8866 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := h_loc_15316.index_property f
  obtain ⟨h_loc_19121, hbase, h_loc_576, h_loc_4271⟩ := polynomial_elimination_of_large_degree_bounds hB σ s 𝓛.s r r' D W l' (𝒩.exists_chart_for_parameter_fiber f) hs hl
  have hG : 2 * local_reconstruction_weight (card σ + r) W D l' + 2 ≤ reconstruction_degree_sum_bound (card σ + r) g W D l' := by
    unfold reconstruction_degree_sum_bound
    omega
  have hθ := coordinate_polynomial_bounded_one (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := indexed_coordinate_evaluation 𝒩.name nm h_loc_15316.named c₀ q
  rw [h_loc_15316.names] at hy
  have hw := indexed_coordinate_evaluation 𝒩.name nm h_loc_15316.named c v
  obtain ⟨h_arg_9411, h_arg_14435, h_arg_14292, h_arg_8349⟩ := subset_coordinate_evaluation hN (𝒩.exists_chart_for_parameter_fiber f) (indexed_data_of_matrices 𝒩.ε x V A ν) D W l'
  obtain ⟨h_arg_754, h_arg_13748, h_arg_9180, h_arg_5055⟩ := subset_coordinate_evaluation hN (𝒩.exists_chart_for_parameter_fiber f) z D W l'
  have unit : ∀ P, Bounded_1 (local_reconstruction_weight (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (slice_intersection_dimension_bound (indexed_data_of_matrices 𝒩.ε x V A ν)) P → IsUnit (aeval (slice_intersection_dimension_bound z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ h_arg_8866 hy hw hP (bounded_of_variable_or_constant hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (h_loc_15316.factorial_smul_alternating_expansion f).1
    rw [h_arg_13748]
    exact unit _ hbase p (hp.trans h_arg_14435)
  · obtain ⟨p, hp⟩ := (h_loc_15316.factorial_smul_alternating_expansion f).2 i
    rw [h_arg_754]
    exact unit _ (h_loc_19121 i) p (hp.trans (h_arg_9411 i))
  · have h := (h_loc_15316.torsion_subgroup_reduction f).1
    rw [h_arg_8349] at h
    rw [h_arg_5055]
    exact bombieri_lang_height_bound_of_relation_transfer hB hG hθ h_arg_8866 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (h_loc_15316.classes f).1) _ h_loc_4271.1 h_loc_4271.2 h
  · have h := (h_loc_15316.torsion_subgroup_reduction f).2 i
    rw [h_arg_14292] at h
    rw [h_arg_9180]
    exact bombieri_lang_height_bound_of_relation_transfer hB hG hθ h_arg_8866 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((h_loc_15316.classes f).2 i) _ (h_loc_576 i).1 (h_loc_576 i).2 h

end w_arith.RelativeForm_1.ProjectiveImageCriterion

end

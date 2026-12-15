module
public import P.PolynomialSizeBounds_M51912
public import P.SectionDivisibilityRelations_M77135
public import P.EvalWeightedHomogeneousScale_M41776
public import P.InjectiveCommutingContraction_M77983

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.ParametricPolynomialPresentation
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

structure Sized_1 (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, Alg_102 g y (c j)) ∧ (∀ l, Alg_102 g y (w l)) ∧ ∀ i, Alg_102 g y (X.T i)

def subgroup_growth_condition (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop := S.card ≤ g ∧ ∀ x ∈ S, Alg_102 g y x

variable (G : ℕ → ℕ)

def independent_specialization : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), polynomial_coordinate_family_condition T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ Specialises_1 w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def coordinate_condition_of_specialization : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), Specialises_1 w x → (∀ i ∉ T, aeval w (ρ i) = 0) → polynomial_coordinate_family_condition T ρ x → polynomial_coordinate_family_condition T ρ w

def local_absolute_value_condition_2 : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] [CharZero F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : RationalShadowApproximation σ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) → S.Pol_100 g → Tangent_1 ρ x v → S.EtaleSolution c (x ∘ .inl) →
    ∃ (X : FieldWithFinitelyGeneratedSubfield) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      Sized_1 (G g) X (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) c' x' ∧ Specialises_1 (Sum.elim c' x') (Sum.elim c x) ∧
      ∀ i, aeval x' (ρ i) = 0

def uniform_polynomial_condition : Prop := ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
  [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), gen x = ⊤ → (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → AlgebraicIndependent ℚ (x ∘ .inl) →
    ∃ aev_100 : Basis σ K (Derivation ℚ K K), Tangent_1 ρ x fun s l => aev_100 s (x l)

def log_height_bound_of_nonvanishing : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K), E.Inv_100 g w →
  gen w = ⊤ → subgroup_growth_condition g E.y 𝒢 → ∃ h : MvPolynomial ι ℤ, Bounded_1 (G g) h ∧ aeval w h ≠ 0 ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises_1 w w' → aeval w' h ≠ 0 →
      ∃ z : FieldValuedPoint E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def sized_number_field_absolute_value_condition : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
  E.Inv_100 g w → subgroup_growth_condition g E.y S → (∀ f ∈ S, f ∈ gen w) → ∃ 𝒢 : Finset E.K, subgroup_growth_condition (G g) E.y 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def number_field_bound_condition_5 : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K)
  (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K), Sized_1 g X y c w → (∀ j, Alg_102 g y (D (c j))) →
  (∀ i, Alg_102 g y (D (X.T i))) → ∀ x, Alg_102 g y x → Alg_102 (G g) y (D x)

def absolute_value_condition_37 : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized_1 g X y c w →
    ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), Alg_102 (G g) y ϑ ∧ height_polynomial_bound (G g) W ∧ W.Monic ∧
      eval_polynomial_mv_polynomial c X.T ϑ W = 0 ∧ eval_polynomial_mv_polynomial c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧ nested_polynomial_relation c X.T ϑ W ∧
      ∀ g' ≥ g, ∀ x : X.K, Alg_102 g' y x → ∃ q a, Bounded_1 (G g') q ∧ height_polynomial_bound (G g') a ∧ eval_nested_mv_polynomial c X.T q ≠ 0 ∧
        eval_nested_mv_polynomial c X.T q * x = eval_polynomial_mv_polynomial c X.T ϑ a

def jacobian_partial_derivative_identity : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized_1 g X y c w → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    (∀ i, Alg_102 g y (η i) ∧ Alg_102 g y (η' i)) → der_108 X.D η ≠ 0 → der_108 X.D η' ≠ 0 →
    (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Bounded_1 (G g) P ∧
      eval_nested_mv_polynomial c (fun o => o.elim (η' i₀) η) P = 0 ∧
      eval_nested_mv_polynomial c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      eval_nested_mv_polynomial c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      der_108 X.D η' * η' i₀ * eval_nested_mv_polynomial c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(der_108 X.D η * η i₀ * eval_nested_mv_polynomial c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def exists_rooted_jacobian_family : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, der_108 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), card B' ≤ 1 + (X.s + 1) * card B ∧
      (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧ η root = X.T ∧ der_108 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, der_108 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def exists_frame_cover_with_inverse_jacobians : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized_1 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, Alg_102 g y (ξ β i)) → (∀ β, der_108 X.D (ξ β) ≠ 0) →
    ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : ProjectiveImageCriterion γ X.s Φ B') (ϑ : X.K) (v : Φ → X.K),
      projective_coset_condition (G g) 𝓜 ∧ Alg_102 (G g) y ϑ ∧ (∀ f, Alg_102 (G g) y (v f)) ∧
      projective_ideal_condition 𝓜 (witt_constraint_polynomials c) ∧ projective_ideal_condition_1 𝓜 (witt_constraint_polynomials c) ∧
      eval_nested_mv_polynomial c X.T 𝓜.dl ≠ 0 ∧ eval_polynomial_mv_polynomial c X.T ϑ 𝓜.W = 0 ∧
      (∀ f, eval_nested_mv_polynomial c X.T 𝓜.dl * v f = eval_polynomial_mv_polynomial c X.T ϑ (𝓜.el f)) ∧
      (∀ β', v (𝓜.normalized_coordinate_ratio β') * der_108 X.D (v ∘ 𝓜.fr β') = 1) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def iterate_bound_intermediate_field_condition : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized_1 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, Alg_102 g y (ξ β i)) → (∀ β, der_108 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, subgroup_growth_condition (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : FieldValuedPoint X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ adelic_height (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          bounded_field_coordinates (G g₁) (r * J) fun i => z.val (X.T i)

def derivation_jacobian_base_change_factor : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = gen c →
  ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
  (aev_100 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
  ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n) (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
    IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧ (∀ a, FieldExtensionData.derivation_compatible_with_field X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
      ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
    ∀ u : Fin n → K₀, FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (FieldExtensionData.der_117 aev_100 u)

def absolute_height_condition_37 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
  (ρ : E.K), E.Inv_100 g c → E.Inv_100 g y → Alg_102 g E.y ρ → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ →
  ∃ S : Finset E.K, subgroup_growth_condition (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F] (z : FieldValuedPoint E.K F),
    (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ →
    (∀ a ∈ S, w (z.val a) ≤ μ) → (∀ i, w (z.val (y i)) ≤ 1) →
      w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def number_field_condition_22 : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized_1 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (aev_100 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, Alg_102 g y (ι (u a i))) → (∀ a, der_108 aev_100 (u a) ≠ 0 ∧ Alg_102 g y (ι (der_108 aev_100 (u a)))) →
    ∃ (ψ : X.K) (S 𝒢 : Finset X.K), subgroup_growth_condition (G g) y 𝒢 ∧ (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
      ∀ (F : Type) [Field F] (z : FieldValuedPoint X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (der_108 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (der_108 aev_100 (u a)))) ≤ G g * m * w (z.val (der_108 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (der_108 aev_100 (u a)))) ≤ m * w (z.val (der_108 X.D (ι ∘ u a ∘ e))))

def number_field_extension_condition_74 : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized_1 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (aev_100 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, Alg_102 g y (ι (u a i))) → (∀ a, der_108 aev_100 (u a) ≠ 0 ∧ Alg_102 g y (ι (der_108 aev_100 (u a)))) →
    ∃ 𝒢 : Finset X.K, subgroup_growth_condition (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g + finrank ℚ F ≤ g' → 1 ≤ g' * r → ∀ (z : FieldValuedPoint X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          adelic_height (fun β => z.val (ι (der_108 aev_100 (u β)))) (fun β i => z.val (ι (u β i))) a b →
          bounded_field_coordinates (G g) (r * J) fun i => z.val (X.T i)

def absolute_value_lift_criterion : Prop := number_field_arithmetic_condition_7 → independent_specialization → coordinate_condition_of_specialization → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G →
  local_absolute_value_condition_2 G'
def absolute_value_reduction_3 : Prop := number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → uniform_polynomial_condition
def bounded_polynomial_representation_3 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → log_height_bound_of_nonvanishing G'
def lift_radial_finite_bound_1 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → quot_of_size_height_bound G → sized_number_field_absolute_value_condition G'
def lifted_place_bound : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → number_field_bound_condition_5 G'
def absolute_value_condition_of_radial_contraction : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → absolute_value_condition_37 G'
def lifted_abs_estimate : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → jacobian_partial_derivative_identity G'
def coordinate_tree_of_column_exchange : Prop := intermediate_field_polynomial_condition_60 → exists_rooted_jacobian_family
def local_bound_transfer : Prop := intermediate_field_polynomial_condition_57 → field_elimination_condition → intermediate_field_polynomial_condition_48 → exists_rooted_jacobian_family →
  ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → number_field_bound_condition_5 G → absolute_value_condition_37 G → jacobian_partial_derivative_identity G → exists_frame_cover_with_inverse_jacobians G'
def differential_product_condition : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → exists_frame_cover_with_inverse_jacobians G → field_coordinate_bound_for_projective_data G → iterate_bound_intermediate_field_condition G'
def absolute_value_comparison_7 : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → derivation_jacobian_base_change_factor
def lifted_local_condition : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → absolute_height_condition_37 G'
def jacobian_comparison_of_lift : Prop := derivation_jacobian_base_change_factor → FieldExtensionData.valuation_comparison_condition_7 → FieldExtensionData.absolute_valuation_condition_10 → FieldExtensionData.absolute_value_valuation_condition_1 →
  ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → number_field_bound_condition_5 G → absolute_height_condition_37 G → number_field_condition_22 G'
def uniform_point_condition_1 : Prop := has_negligible_height.weighted_eval_absolute_value_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → sized_number_field_absolute_value_condition G →
  number_field_condition_22 G → iterate_bound_intermediate_field_condition G → number_field_extension_condition_74 G'
def coset_growth_of_vojta_and_lift : Prop := uniform_polynomial_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → effective_growth_condition_2 G → local_absolute_value_condition_2 G →
  log_height_bound_of_nonvanishing G → number_field_extension_condition_74 G → coset_growth_condition G'

end w_arith.V.EffectiveForm_1.Field

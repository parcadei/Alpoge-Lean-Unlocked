module
public import P.FiniteIndexData_M81242

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial Matrix Height w_arith.V.weighted_order_bound
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)
open Fintype (card)

def support_cardinality_bound_1 : Prop := absolute_value_integral_condition → polynomial_family_hypothesis_2 → pol_104 → ∀ (𝒢 : Germ ℚ) (a X L : ℕ)
  (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β] (f : ι → 𝒢.K)
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.ArithmeticScaleConditions a X L 2 →
  𝒢.ScaleSeparationBounds a X L f → 𝒢.derivation_family_bound X L v u → (∀ i l, v i (f l) = 0) →
  LinearIndependent ℚ (𝒢.exists_complementary_rank_minor u f).row →
    ∃ (I : β → ι) (P : ι → MvPolynomial (Option β) ℤ), Function.Injective I ∧
      (Matrix.of fun b c => 𝒢.exists_complementary_rank_minor u f b (I c)).det ≠ 0 ∧ AlgebraicIndependent ℚ (f ∘ I) ∧
      ∀ l, projective_point_field_condition X (size (L + submodule_dimension_bound_of_span a 2)) (P l) ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) (P l) = 0 ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
          (pderiv none (P l)) ≠ 0 ∧
        ∀ b, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv none (P l)) * 𝒢.exists_complementary_rank_minor u f b l +
          ∑ c, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv (some c) (P l)) * 𝒢.exists_complementary_rank_minor u f b (I c) = 0

def coordinate_projection_bound : Prop := ∀ K k g κ m T : ℕ, One.bounded_correspondence_of_opposite_map K k g κ m T →
  ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (X : ℕ)
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (V : Matrix σ (σ ⊕ ν) ℚ) (J : ℝ),
  0 < card σ → 0 < card ν → card σ + card ν ≤ K → 2 ≤ X →
  (∀ i, projective_point_field_condition X g (ρ i) ∧ aeval x (ρ i) = 0) → aeval x (w_arith.V.CoprimeSumHypotheses.complement_jacobian ρ) ≠ 0 →
  (∀ l, x l ≠ 0) → (∀ a b, V a (.inl b) = if a = b then 1 else 0) →
  (∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0) → (T : ℝ) * Real.log X ≤ J →
  ∑ l, logHeight₁ (x l) ≤ K * J → One.matrix_coordinate_bound x V (J / k) →
    w_arith.exists_symplectic_action_with_shift.Core.Bou_100 κ m J (x ∘ Sum.inl)

def coefficient_bound_7 : Prop := One.arithmetic_polynomial_condition_107 → rational_matrix_bound_transfer_and_empty_rows → coordinate_projection_bound → ∀ (a X L m : ℕ) (J : ℝ)
  (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β] (x : ι → ℚ) (U : Matrix β ι ℚ) (I : β → ι)
  (P : ι → MvPolynomial (Option β) ℤ), 0 < a → a ≤ 2 ^ L → card ι ≤ a → 2 ≤ X → 0 ≤ J →
  (∀ l, x l ≠ 0) → ∑ l, logHeight₁ (x l) ≤ a * J → Function.Injective I →
  (Matrix.of fun b c => U b (I c)).det ≠ 0 →
  (∀ l, projective_point_field_condition X (size L) (P l) ∧ aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (P l) = 0 ∧
    aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0 ∧
    ∀ b, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) * U b l +
      ∑ c, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv (some c) (P l)) * U b (I c) =
        0) →
  (((m + 2) ^ 2 ^ 2 ^ One.polynomial_degree_bound_3 (2 * a + 1) a L : ℕ) : ℝ) * Real.log X ≤ J →
  rational_matrix_bound_3 x (empty_row_matrix ι) U (J / a) → w_arith.exists_symplectic_action_with_shift.Core.Bou_100 (size (One.polynomial_degree_bound_3 (2 * a + 1) a L)) m J (x ∘ I)

def nonzero_coeff_vanishing_criterion : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (g : 𝒢.K),
  g ∈ 𝒢.z.A → g ≠ 0 → 𝒢.z.val g = 0 → Sized_1 X L 𝒢.T g →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ p.totalDegree ≤ size L ∧
      (∀ e, (p.coeff e).natAbs ≤ X ^ size L) ∧ aeval (𝒢.z.val ∘ 𝒢.T) p = 0

def total_degree_bound : Prop := absolute_value_integral_condition → nonzero_coeff_vanishing_criterion → ∀ (𝒢 : Germ ℚ) (a X L n L' m : ℕ)
  (J : ℝ) (β : Type) [Fintype β] (y : β → 𝒢.K) (H : MvPolynomial β ℤ), 𝒢.s ≤ a → card β ≤ a →
  a ≤ L → L ≤ n → n + submodule_dimension_bound_of_span a 1 ≤ L' → 2 ≤ X → (∀ b, 𝒢.EquivariantDomainMap X L (y b)) →
  AlgebraicIndependent ℚ y → H ≠ 0 → w_arith.has_negligible_height (size n) (2 * (m + 1) * size (n + submodule_dimension_bound_of_span a 1)) J H →
  aeval (𝒢.z.val ∘ y) H = 0 →
  ((m * size (n + submodule_dimension_bound_of_span a 1) : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2 →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ w_arith.has_negligible_height (size L') m J p ∧
      aeval (𝒢.z.val ∘ 𝒢.T) p = 0

def degree_and_log_size_parameter_bounds : Prop := ∀ (a L m X : ℕ) (J : ℝ), 0 < a → a ≤ L → 2 ≤ X →
  (((m + 2) ^ size (submodule_dimension_bound_of_span a 9 * L) : ℕ) : ℝ) * Real.log X ≤ J →
  One.polynomial_degree_bound_3 (2 * a + 1) a (L + submodule_dimension_bound_of_span a 2) + submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 9 * L ∧
  L + submodule_dimension_bound_of_span a 2 ≤ One.polynomial_degree_bound_3 (2 * a + 1) a (L + submodule_dimension_bound_of_span a 2) ∧ a ≤ 2 ^ (L + submodule_dimension_bound_of_span a 2) ∧
  (((2 * (m + 1) * size (One.polynomial_degree_bound_3 (2 * a + 1) a (L + submodule_dimension_bound_of_span a 2) + submodule_dimension_bound_of_span a 1) + 2) ^
    2 ^ 2 ^ One.polynomial_degree_bound_3 (2 * a + 1) a (L + submodule_dimension_bound_of_span a 2) : ℕ) : ℝ) * Real.log X ≤ J ∧
  ((m * size (One.polynomial_degree_bound_3 (2 * a + 1) a (L + submodule_dimension_bound_of_span a 2) + submodule_dimension_bound_of_span a 1) : ℕ) : ℝ) *
    (Real.log X + a * 2 ^ (One.polynomial_degree_bound_3 (2 * a + 1) a (L + submodule_dimension_bound_of_span a 2) + 1)) ≤ J / 2

end w_arith.V.number_field_polynomial_2

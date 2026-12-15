import P.SliceIntersectionDimensionBound_M29210

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Fintype (card)

def mv_polynomial_coefficient_condition_1 : Prop := bombieri_lang_height_conjecture_1 →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, Quo_100 e w (q f)) → Bounded_1 g P →
      Bounded_1 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    Quo_100 (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def polynomial_atlas_condition_6 : Prop := bombieri_lang_height_conjecture_1 →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  bounded_relation_transfer (2 * (g + 1) * (card Ψ * e + 1)) y w → bounded_relation_transfer g (Sum.elim y q) (Sum.elim w q')

def linear_system_solution_quot_size_bound : Prop := bombieri_lang_height_conjecture_1 → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, Bounded_1 g (M i j)) →
  (∀ i, Bounded_1 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      Quo_100 ((card ι + 1) * (g + card ι + 1)) w (y j)

def multivariate_elimination_condition_3 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PointedFieldExtension σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.Pol_100 g →
      𝓛.EtaleSolution x V A →
  ∀ l, (∀ i, Quo_100 (polynomial_degree_bound (card σ + r) g) (Sum.elim 𝓛.c x) (V i l)) ∧
    ∀ k, Quo_100 (polynomial_degree_bound (card σ + r) g) (Sum.elim 𝓛.c x) (A k l)

def coordinate_data_map_compatibility : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : AnalyticLocalSection σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.subset_coordinate_polynomial (z.map f) i = f (κ.subset_coordinate_polynomial z i)) ∧ κ.exists_valuation_adapted_coordinates (z.map f) = f (κ.exists_valuation_adapted_coordinates z) ∧
    (∀ i, κ.eval2_pderiv_sum_smul_map (z.map f) i = Prod.map f (Prod.map f id) (κ.eval2_pderiv_sum_smul_map z i)) ∧
    κ.local_exponent_sum_sub_correction (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.local_exponent_sum_sub_correction z D W l')

def polynomial_elimination_condition_50 : Prop := bombieri_lang_height_conjecture_1 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : AnalyticLocalSection σ s s' r), s' ≤ card σ → κ.valuation_weight_bound W →
  let z := universal_coordinate_data (σ ⊕ Fin r) s s' r'
  let b := local_reconstruction_weight (card σ + r) W D l'
  (∀ i, Bounded_1 b (κ.subset_coordinate_polynomial z i)) ∧ Bounded_1 b (κ.exists_valuation_adapted_coordinates z) ∧
    (∀ i, Bounded_1 b (κ.eval2_pderiv_sum_smul_map z i).1 ∧ Bounded_1 b (κ.eval2_pderiv_sum_smul_map z i).2.1) ∧
    Bounded_1 b (κ.local_exponent_sum_sub_correction z D W l').1 ∧ Bounded_1 b (κ.local_exponent_sum_sub_correction z D W l').2.1

def polynomial_fiber_condition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W}.Finite ∧
    Set.ncard {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W} ≤ monomial_count_bound_1 (card σ + r) s' W

def polynomial_image_condition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ)
    (A : Matrix (Fin s') σ ℚ)
  (ν : Matrix (Fin r') σ ℚ), (∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j =>
      Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def polynomial_image_bound : Prop := bombieri_lang_height_conjecture_1 → linear_system_solution_quot_size_bound → multivariate_elimination_condition_3

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData

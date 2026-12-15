module
public import P.PolynomialSizeBounds_M93015
public import P.ValuationExtensionBound_M61112
public import P.InjectiveCommutingContraction_M77983
public import P.HeightTransfer_M95839

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 w_arith.V.EffectiveForm_1
open w_arith.V.weighted_order_bound (rational_place_norm)
open Fintype (card)

structure MonicPolynomialSystem (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace MonicPolynomialSystem
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def Pol_100 (g : ℕ) : Prop := card γ ≤ g ∧ height_polynomial_bound g 𝒮.W ∧ height_polynomial_bound g 𝒮.B ∧ (∀ l, height_polynomial_bound g (𝒮.A l)) ∧
  ∀ i, Bounded_1 g (ρ i)

def exists_geometric_bound_of_generators (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S := eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) / eval_polynomial_mv_polynomial c t ϑ 𝒮.B

def Regular_1 (t : Fin s → S) (ϑ : S) : Prop := eval_polynomial_mv_polynomial c t ϑ 𝒮.W = 0 ∧ eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧
  ∀ l, 𝒮.exists_geometric_bound_of_generators c t ϑ l ≠ 0

def finsum_over_fiber_eq_base_add_ite (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * eval_polynomial_mv_polynomial c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative f) * d 𝒮.W / eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W)

def extended_substitution (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z (𝒮.A l) / eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) - 𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z 𝒮.B / eval_polynomial_mv_polynomial c t ϑ 𝒮.B

def row_100 (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

def theta_value_entry_nonvanishing (e : Fin s ↪ σ) : Prop := ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
  𝒮.Regular_1 (algebraMap S S' ∘ c) t ϑ → (∀ i, aeval (𝒮.exists_geometric_bound_of_generators (algebraMap S S' ∘ c) t ϑ) (ρ i) = 0) ∧
    ∀ j, 𝒮.exists_geometric_bound_of_generators (algebraMap S S' ∘ c) t ϑ (.inl (e j)) = t j

def integral_parameter_condition (t : Fin s → S) (ϑ : S) (z : γ → S) : Prop := ∀ i, ∑ l, aeval (𝒮.exists_geometric_bound_of_generators c t ϑ) (pderiv l (ρ i)) *
  (𝒮.exists_geometric_bound_of_generators c t ϑ l * 𝒮.extended_substitution c t ϑ (Sum.elim z 0) l) = 0

def IntegralSubsetMonomials (t : Fin s → S) (ϑ : S) (z : Fin r' → γ → S) : Prop := ∀ v : σ → S, ∃ (y : Fin s → S) (y' : Fin r' → S),
  ∀ i, v i = 𝒮.extended_substitution c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i)

def indexed_polynomial_family_parameter_condition (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (h_loc_18741 : S) :
    Prop := (∀ b I l k, (q b I l k).totalDegree ≤ n) ∧ 𝒮.Regular_1 c t₀ h_loc_18741 ∧ 𝒮.IntegralSubsetMonomials c t₀ h_loc_18741 z ∧
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap S S' ∘ c
    𝒮.Regular_1 c' t ϑ → ∀ b, 𝒮.integral_parameter_condition ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.row_100 c' t ϑ I ≠ 0 →
      let v := 𝒮.extended_substitution c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
      (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
        ∑ k, aeval (fun I' => 𝒮.row_100 c' t ϑ I' / 𝒮.row_100 c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end MonicPolynomialSystem

variable (a : ℕ) (G : ℕ → ℕ)

def integral_basis_condition_1 : Prop := ∀ (g s : ℕ) (κ K ι : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] [Finite ι]
  (t : Option (Fin s) → K) (W den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ)
  (f : Option ι → K), s ≤ a → W ≠ 0 → W.totalDegree ≤ g → aeval t W = 0 → den.totalDegree ≤ g → aeval t den ≠ 0 →
  (∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) → AlgebraicIndependent κ (t ∘ some) →
  IsIntegral (Algebra.adjoin κ (Set.range (f ∘ some))) (f none) → ∃ q : Polynomial (MvPolynomial ι κ), q.Monic ∧
    q.natDegree ≤ G g ∧ (∀ k, (q.coeff k).totalDegree ≤ G g) ∧ q.eval₂ (aeval (f ∘ some)).toRingHom (f none) = 0

def number_field_integral_condition_3 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (s r g : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) ρ (e : Fin s ↪ σ) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), card σ + r ≤ a →
  𝒮.Pol_100 ρ g → 𝒮.theta_value_entry_nonvanishing ρ c e → 𝒮.Regular_1 c t ϑ → AlgebraicIndependent ℚ (𝒮.exists_geometric_bound_of_generators c t ϑ ∘ .inl) →
    ∃ (z : Fin (card σ) → γ → Ω), ∃ q t₀ h_loc_18741, 𝒮.indexed_polynomial_family_parameter_condition ρ c (G g) z q t₀ h_loc_18741

def number_field_integral_bound_2 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r n g : ℕ)
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) ρ, s ≤ card σ → (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Pol_100 ρ g →
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ G g ∧ (∀ i, Bounded_1 (G g) (Y i)) ∧
    ∀ (S : Type) [Field S] [CharZero S] (c : γ → S),
      (∀ (z : Fin (card σ) → γ → S) q t₀ h_loc_18741, 𝒮.indexed_polynomial_family_parameter_condition ρ c n z q t₀ h_loc_18741 → IntegralPolynomialCoordinates.mv_polynomial_family_specialization Y c) ∧
      ∀ y : ι → S, (∀ i, aeval (Sum.elim c y) (Y i) = 0) → ∃ (z : Fin (card σ) → γ → S), ∃ q t₀ h_loc_18741,
        𝒮.indexed_polynomial_family_parameter_condition ρ c n z q t₀ h_loc_18741 ∧ (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)

def monic_system_regular_locus_equations : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) ρ
  (e : Fin s ↪ σ), card σ + r ≤ a → 𝒮.Pol_100 ρ g → ∃ (κ : Type) (_ : Fintype κ) (V : κ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ),
    (∀ i, Bounded_1 (G g) (V i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (x : σ → S) (c : γ → S) (ϑ : S),
      (∃ y, ∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (V i) = 0) ↔
        𝒮.theta_value_entry_nonvanishing ρ c e ∧ 𝒮.Regular_1 c (x ∘ e) ϑ ∧ 𝒮.exists_geometric_bound_of_generators c (x ∘ e) ϑ ∘ .inl = x

def integral_basis_condition_2 : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E]
  (s r n N : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ h_loc_18741,
  𝒮.indexed_polynomial_family_parameter_condition ρ (algebraMap ℚ E ∘ c) n z q t₀ h_loc_18741 → Module.finrank ℚ E ≤ N → y.card ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
    ∃ (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ), 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ (N + 2) ^ 6 * h ∧
      (∀ b k, ht (z' b k : ℚ) ≤ (N + 2) ^ 6 * h) ∧ 𝒮.IntegralSubsetMonomials (algebraMap ℚ E ∘ c) t₀ h_loc_18741 (fun b k => (z' b k : E)) ∧
      ∀ (t : Fin s → ℚ) (ϑ : ℚ), 𝒮.Regular_1 c t ϑ → ∀ b, 𝒮.integral_parameter_condition ρ c t ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.row_100 c t ϑ I ≠ 0 → (∀ I', rational_place_norm w (𝒮.row_100 c t ϑ I') ≤ rational_place_norm w (𝒮.row_100 c t ϑ I)) →
        (∀ j, 𝒮.extended_substitution c t ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          rational_place_norm w (m₀ * 𝒮.extended_substitution c t ϑ (Sum.elim (fun k => z' b k) v) l) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def bounded_coordinates_or_integral_monomials_1 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : PointedFieldExtension σ r) (g : ℕ) (x : σ ⊕ Fin r → ℚ) V A
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a → (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.Pol_100 g → 𝓛.EtaleSolution x V A →
  let t := fun i => x (.inl (𝓛.e i))
  bounded_field_coordinates (G g) (G g * 𝓛.height_1) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : MonicPolynomialSystem γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ),
    𝒮.Pol_100 ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * 𝓛.height_1) ∧ 𝒮.theta_value_entry_nonvanishing ρ c 𝓛.e ∧ 𝒮.Regular_1 c t ϑ ∧ 𝒮.exists_geometric_bound_of_generators c t ϑ = x ∧
    Quo_100 (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin 𝓛.s → E) (h_loc_18741 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular_1 (algebraMap ℚ E ∘ c) t₀ h_loc_18741 →
      𝒮.IntegralSubsetMonomials (algebraMap ℚ E ∘ c) t₀ h_loc_18741 (fun b k => (z b k : E)) →
        bounded_field_coordinates (G g) (G g * (𝓛.height_1 + |h|)) t ∨ 𝒮.IntegralSubsetMonomials c t ϑ fun b k => (z b k : ℚ)

def integral_basis_of_siegel_generator_step : Prop := IntegralPolynomialCoordinates.is_algebraic_integer → Pol_100.siegel_family_integral_extension_condition_1 →
  ∀ a G G', SiegelGeneratorStep a G G' → integral_basis_condition_1 a G'
def integral_extension_condition_4 : Prop := FieldExtensionData.contraction_absolute_valuation_condition → FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 →
  ∀ a G G', SiegelGeneratorStep a G G' → integral_basis_condition_1 a G → number_field_integral_condition_3 a G'
def integral_norm_condition_1 : Prop := ∀ a G G', SiegelGeneratorStep a G G' → number_field_integral_bound_2 a G' ∧ monic_system_regular_locus_equations a G'
def exponential_arithmetic_degree_bound_1 : Prop := EffectiveHeightBounds.exponential_integrability_inequality.section_frame_intermediate_field_condition → ∀ a G G', SiegelGeneratorStep a G G' → quot_of_size_height_bound G →
  valuation_extension_polynomial_estimate a G → valuation_extension_bound a G → integral_mv_polynomial_bound G → bounded_coordinates_or_integral_monomials_1 a G'
def number_field_integrality_condition_34 : Prop := IntegralPolynomialCoordinates.HeightTransfer_1 → IntegralPolynomialCoordinates.reduction_polynomial_relation_condition → integral_basis_condition_2 → ∀ a G G', SiegelGeneratorStep a G G' →
  bounded_coordinates_or_integral_monomials_1 a G → number_field_integral_condition_3 a G → number_field_integral_bound_2 a G → monic_system_regular_locus_equations a G →
  is_arithmetic_degree_bound a G' fun g => 2 ^ G' g

end w_arith.V.CoprimeSumHypotheses

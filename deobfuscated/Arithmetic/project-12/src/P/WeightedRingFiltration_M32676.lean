module
public import P.BoundedPolynomialPresentation_M11539
public import P.Bounded_M51105

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Module Finset w_arith.V.EffectiveForm_1

structure WeightedRingFiltration (R M : Type) [CommRing R] [Algebra ℚ R] (L : ℕ) where
  V : (M → ℤ) → ℝ → ℕ → Set R
  mono : ∀ α ρ ρ' l l', ρ ≤ ρ' → l ≤ l' → V α ρ l ⊆ V α ρ' l'
  zero_mem : ∀ α ρ l, 0 ∈ V α ρ l
  one_mem : 1 ∈ V 0 0 0
  neg_mem : ∀ α ρ l a, a ∈ V α ρ l → -a ∈ V α ρ l
  add_mem : ∀ α ρ l a b, a ∈ V α ρ l → b ∈ V α ρ l → a + b ∈ V α ρ (l + 1)
  mul_mem : ∀ α β ρ ρ' l l' a b, a ∈ V α ρ l → b ∈ V β ρ' l' → a * b ∈ V (α + β) (ρ + ρ') (l + l')
  inv_mem : ∀ j : ℕ, j ≤ L → algebraMap ℚ R (j : ℚ)⁻¹ ∈ V 0 0 1

def weighted_filtration_polynomial_system_condition : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (L : ℕ) (S : WeightedRingFiltration R M L),
  (∀ (ι : Type) (s : Finset ι) (f : ι → R) α ρ l k, s.card ≤ 2 ^ k → (∀ i ∈ s, f i ∈ S.V α ρ l) →
    ∑ i ∈ s, f i ∈ S.V α ρ (l + k)) ∧ (∀ (m : ℤ) k, m.natAbs ≤ 2 ^ k → (m : R) ∈ S.V 0 0 k) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι R) (α β : ι → M → ℤ) (ρ σ : ι → ℝ) (l : ℕ),
    (∀ i j, Z i j ∈ S.V (α i + β j) (ρ i + σ j) l) →
      Z.det ∈ S.V (∑ i, (α i + β i)) (∑ i, (ρ i + σ i)) (Fintype.card ι * (l + Fintype.card ι))

def weighted_polynomial_filtration_extension : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (L : ℕ) (S : WeightedRingFiltration R M L)
  (J : Type) (wt : J → M → ℤ) (bounded_weighted_family_estimate : J → ℝ), ∃ S' : WeightedRingFiltration (MvPolynomial J R) M L,
    (∀ α ρ l a, a ∈ S.V α ρ l → MvPolynomial.C a ∈ S'.V α ρ l) ∧
    (∀ j, MvPolynomial.X j ∈ S'.V (-wt j) (-bounded_weighted_family_estimate j) 0) ∧
    (∀ α ρ l n H, (∀ β : J →₀ ℕ, H.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) (ρ + β.sum fun j k => k * bounded_weighted_family_estimate j) l) →
      H.support.card ≤ 2 ^ n → H ∈ S'.V α ρ (l + n)) ∧
    ∀ α ρ l H, H ∈ S'.V α ρ l →
      ∀ β : J →₀ ℕ, H.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) (ρ + β.sum fun j k => k * bounded_weighted_family_estimate j) l

def filtered_series_congruence_spec (G : ℕ → ℕ) : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] [Fintype M] [DecidableEq M] (g n : ℕ)
  (S : WeightedRingFiltration R M (2 * n)) (c : M → R) (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R) (γ χ : M → ℕ → PowerSeries R)
  (s : ℕ), 0 < s → Fintype.card M + n ≤ g → PowerSeriesCongruences c A κ γ χ → (∀ i, c i ∈ S.V (Pi.single i (-1)) 0 0) →
  (∀ (l : M) (k : ℕ) (i : M) (j : ℕ), k < n → j < n → A l k i j ∈ S.V (Pi.single l (k + 1 : ℤ) + Pi.single i (j : ℤ)) 6 g) →
    ∃ (θ : PowerSeries R) (δ : M → ℕ → PowerSeries R), PowerSeries.constantCoeff θ = 1 ∧
      (∀ m : ℕ, m < n → PowerSeries.coeff m θ ∈ S.V 0 (36 * Fintype.card M * s + m / s) (G g)) ∧ ∀ (l : M) (k : ℕ), k < n →
        (∀ m : ℕ, m < n → PowerSeries.coeff m (δ l k) ∈
          S.V (Pi.single l (-(k + 1) : ℤ)) (36 * Fintype.card M * s + m / s) (G g)) ∧
          PowerSeries.X ^ n ∣ θ * γ l k - κ * δ l k

def truncation_filtration_criterion : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (L : ℕ) (S : WeightedRingFiltration R M L) (D l : ℕ) (ρ : ℝ)
  (f P Q : PowerSeries R), PowerSeries.constantCoeff Q = 1 → PowerSeries.X ^ (2 * D) ∣ Q * f - P →
  (∀ m < 2 * D, PowerSeries.coeff m P ∈ S.V 0 ρ l ∧ PowerSeries.coeff m Q ∈ S.V 0 ρ l) →
    sequence_truncation_value (fun m => PowerSeries.coeff m f) D ∈ S.V 0 (2 * D * ρ) (2 * D * (l + 2 * D))

def pade_approximation_of_vanishing_hankel_dets : Prop := ∀ (L : Type) [Field L] (f : PowerSeries L) (D₀ D₁ : ℕ), D₀ ≤ D₁ →
  (∀ D, D₀ ≤ D → D ≤ D₁ → (Matrix.of fun i j : Fin D => PowerSeries.coeff (i + j + 1) f).det = 0) →
    ∃ P Q : Polynomial L, Q.coeff 0 = 1 ∧ P.natDegree ≤ D₀ ∧ Q.natDegree ≤ D₀ ∧
      PowerSeries.X ^ D₁ ∣ (Q : PowerSeries L) * f - (P : PowerSeries L)

def growth_window_condition (G : ℕ → ℕ) : Prop := ∀ (F A : Type) [Field F] [CharZero F] [Fintype A] [DecidableEq A] (n g : ℕ)
  (ℋ : Finset (MvPolynomial A F)) (v : Basis A F (A → F)) (a : A), 0 < n → TranslationInvariantForms ⊥ n ℋ →
  n + ℋ.card + Fintype.card A ≤ g → ∃ (c : F) (m : ℕ) (e : A → ℕ), c ≠ 0 ∧ 0 < m ∧
    (∀ b, e b ≤ 2 ^ Fintype.card A * m) ∧ ∀ (M J : Type) [Fintype J] (L : ℕ) (S : WeightedRingFiltration F M L) (wt : J → M → ℤ)
      (u : J → A → F) (j : A → J) (η : ℝ), 0 ≤ η → Fintype.card J ≤ g → (∀ b, u (j b) = v b) →
        (∀ H ∈ ℋ, ∀ β : J →₀ ℕ, (map_of_equiv_add_smul u H).coeff β ∈ S.V (β.sum fun i k => k • wt i) (η * n) g) →
          ∀ i, c * v.repr (u i) a ^ m ∈ S.V (∑ b, e b • wt (j b) + m • wt i) (2 ^ Fintype.card A * η * m) (G g)

def multivariate_reduction_condition : Prop := weighted_filtration_polynomial_system_condition → weighted_polynomial_filtration_extension
def finite_ring_bound_lifting : Prop := weighted_filtration_polynomial_system_condition → weighted_polynomial_filtration_extension → ∀ G G' : ℕ → ℕ, Lift G G' → filtered_series_congruence_spec G'
def ring_condition_of_matrix : Prop := weighted_filtration_polynomial_system_condition → truncation_filtration_criterion
def theta_polynomial_lifting : Prop := iterate_and_jump_growth_laws → weighted_filtration_polynomial_system_condition → weighted_polynomial_filtration_extension → ∀ G G' : ℕ → ℕ, theta_locus_at 1 G G' → growth_window_condition G'

end Corollaries_1.Curves_1

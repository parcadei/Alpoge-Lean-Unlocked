module
public import P.Bounded_M51105

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

def eval_nested_polynomial {τ R : Type} [CommRing R] (w : τ → R) (x : R) (ν : Polynomial (MvPolynomial τ ℤ)) : R :=
  ν.eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] R).toRingHom x

def weighted_scalar_condition (g : ℕ) {τ R : Type} [CommRing R] (w : τ → R) (x : R) : Prop :=
  ∃ ν : Polynomial (MvPolynomial τ ℤ), height_polynomial_bound g ν ∧ (∃ k, aeval w (ν.coeff k) ≠ 0) ∧ eval_nested_polynomial w x ν = 0

def polynomial_set_condition (g : ℕ) {ι : Type} (S : Set (MvPolynomial ι ℤ)) : Prop := ∀ q ∈ S, Bounded_1 g q

def ideal_point_condition {ι R : Type} [CommRing R] (S : Set (MvPolynomial ι ℤ)) (x : ι → R) : Prop := ∀ q ∈ S, aeval x q = 0

def witt_polynomial_system {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (x : ι → WittVector p K) : Prop := ideal_point_condition S x ∧ (aeval x D).coeff 0 ≠ 0

structure PolynomialEliminationData (ι : Type) where
  T : Finset ι
  ν : {l // l ∉ T} → Polynomial (MvPolynomial T ℤ)
  E : MvPolynomial ι ℤ

namespace PolynomialEliminationData
variable {ι : Type} (𝒟 : PolynomialEliminationData ι)

def rel (l : {l // l ∉ 𝒟.T}) : MvPolynomial ι ℤ := eval_nested_polynomial (fun i : 𝒟.T => X i.1) (X l.1) (𝒟.ν l)

variable [Fintype ι] [DecidableEq ι]

def exists_section_derivative_matrix : MvPolynomial ι ℤ := ∏ l, eval_nested_polynomial (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l))

def lead : MvPolynomial ι ℤ := ∏ l, rename Subtype.val (𝒟.ν l).leadingCoeff

structure Sized_1 (g : ℕ) : Prop where
  card_le : card ι ≤ g
  bounded : ∀ l, height_polynomial_bound g (𝒟.ν l)
  pos : ∀ l, 0 < (𝒟.ν l).natDegree
  bounded_family : Bounded_1 g 𝒟.E
  section_derivative_dvd : 𝒟.exists_section_derivative_matrix ∣ 𝒟.E
  lead_dvd_error : 𝒟.lead ∣ 𝒟.E

omit [Fintype ι] [DecidableEq ι] in
structure FiberDegreeCompatibility {F : Type} [CommRing F] (t : ι → F) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) : Prop where
  zero : ideal_point_condition (Set.range 𝒟.rel) t
  ne_zero : aeval t 𝒟.E ≠ 0
  dvd : D ∣ 𝒟.E
  inside : ∀ (R : Type) [CommRing R] [IsDomain R] (x : ι → R), ideal_point_condition (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 →
    ideal_point_condition S x
end PolynomialEliminationData

def multivariate_polynomial_condition_95 : Prop := ∀ (τ : Type) (g e j : ℕ) (ν : Polynomial (MvPolynomial τ ℤ)), height_polynomial_bound g ν →
  0 < ν.natDegree → j ≤ e → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ e * Polynomial.X ^ j = q * ν + r ∧ r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      (∀ k, Bounded_1 (e * (g + 1)) (q.coeff k) ∧ Bounded_1 (e * (g + 1)) (r.coeff k)) ∧ (j < ν.natDegree → q = 0)

def multivariate_polynomial_condition : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (t : ι → F),
  Exceptional_1 g (fun l : T => t l) → ∃ i ∈ T, weighted_scalar_condition g (fun l : T.erase i => t l) (t i)

def homogenization_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (ν : Polynomial (WittVector p K)) (a : K), ν.leadingCoeff.coeff 0 ≠ 0 → ν.eval₂ WittVector.constantCoeff a = 0 →
    (Polynomial.derivative ν).eval₂ WittVector.constantCoeff a ≠ 0 → ∃ y, ν.eval y = 0 ∧ y.coeff 0 = a

variable (G : ℕ → ℕ)

def bounded_polynomial_pseudo_remainder : Prop := ∀ (τ : Type) (g : ℕ) (ν h : Polynomial (MvPolynomial τ ℤ)), height_polynomial_bound g ν →
  height_polynomial_bound g h → 0 < ν.natDegree → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ g * h = q * ν + r ∧ r.natDegree < ν.natDegree ∧ height_polynomial_bound (G g) r

def polynomial_vanishing_condition : Prop := ∀ (τ β : Type) [Fintype β] (g : ℕ) (ν : β → Polynomial (MvPolynomial τ ℤ))
  (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ)), card β ≤ g → (∀ b, height_polynomial_bound g (ν b) ∧ 0 < (ν b).natDegree) →
  height_polynomial_bound g h → h.Monic → ∃ (χ : Polynomial (MvPolynomial τ ℤ)) (e : ℕ), height_polynomial_bound (G g) χ ∧
    χ.leadingCoeff = (∏ b, (ν b).leadingCoeff) ^ e ∧ ∀ (R : Type) [CommRing R] [IsDomain R] (w : τ → R) (x : β → R)
      (z : R), (∀ b, eval_nested_polynomial w (x b) (ν b) = 0) → eval_nested_polynomial (Sum.elim x w) z h = 0 → eval_nested_polynomial w z χ = 0

def local_section_analytic_derivative_condition_1 : Prop := ∀ (τ F : Type) [Field F] [CharZero F] (g : ℕ) (w : τ → F) (x : F), weighted_scalar_condition g w x →
  ∃ ν : Polynomial (MvPolynomial τ ℤ), height_polynomial_bound (G g) ν ∧ 0 < ν.natDegree ∧ aeval w ν.leadingCoeff ≠ 0 ∧
    eval_nested_polynomial w x ν = 0 ∧ eval_nested_polynomial w x (Polynomial.derivative ν) ≠ 0

def HeightTransfer_1 : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (i : ι)
  (t : ι → F) (x : F), i ∈ T → weighted_scalar_condition g (fun l : T.erase i => t l) (t i) → weighted_scalar_condition g (fun l : T => t l) x →
    weighted_scalar_condition (G g) (fun l : T.erase i => t l) x

def bounded_polynomial_finset_cover : Prop := ∀ (ι : Type) [Fintype ι] (g : ℕ), card ι ≤ g →
  ∃ s : Finset (MvPolynomial ι ℤ), s.card ≤ G g ∧ ∀ q, Bounded_1 g q → q ∈ s

def witt_evaluation_submodule_sup_bound_1 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F) (T : Finset ι), card ι ≤ g → polynomial_set_condition g S →
  Bounded_1 g D → ideal_point_condition S t → aeval t D ≠ 0 → (∀ l ∉ T, weighted_scalar_condition g (fun i : T => t i) (t l)) →
    (∃ 𝒟 : PolynomialEliminationData ι, 𝒟.Sized_1 (G g) ∧ 𝒟.FiberDegreeCompatibility t S D) ∨ Exceptional_1 (G g) fun i : T => t i

def weighted_valuation_extension_condition_1 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F), card ι ≤ g → polynomial_set_condition g S → Bounded_1 g D →
  ideal_point_condition S t → aeval t D ≠ 0 → ∃ 𝒟 : PolynomialEliminationData ι, 𝒟.Sized_1 (G g) ∧ 𝒟.FiberDegreeCompatibility t S D

def finite_index_map_condition {μ ι : Type} [Fintype μ] [Fintype ι] (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F),
    card μ + card ι ≤ g → polynomial_set_condition g S → Bounded_1 g D → ideal_point_condition S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), polynomial_set_condition (G g) S' ∧ Bounded_1 (G g) D' ∧
      ideal_point_condition S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
        [CharP K p] (y : μ → WittVector p K), witt_polynomial_system S' D' y → ∃ x, witt_polynomial_system S D x ∧ x ∘ e = y

def polynomial_transfer_condition : Prop := ∀ (μ : Type) [Fintype μ], finite_index_map_condition G (some : μ → Option μ)

def AuxiliaryPolynomialData : Prop := ∀ (μ ι : Type) [Fintype μ] [Fintype ι] (e : μ → ι), finite_index_map_condition G e

def polynomial_reindexing_condition : Prop := multivariate_polynomial_condition_95 → ∀ G G', Lift G G' → bounded_polynomial_pseudo_remainder G'
def polynomial_vanishing_of_elimination_and_factors_1 : Prop := multivariate_polynomial_condition_95 → ∀ G G', Lift G G' → polynomial_vanishing_condition G'
def specialization_principle_2 : Prop := ∀ G G', Lift G G' → local_section_analytic_derivative_condition_1 G'
def index_block_hypothesis : Prop := ∀ G G', Lift G G' → polynomial_vanishing_condition G → local_section_analytic_derivative_condition_1 G → HeightTransfer_1 G'
def bounded_polynomial_cover_of_lift : Prop := ∀ G G', Lift G G' → bounded_polynomial_finset_cover G'
def fixed_degree_polynomial_transfer : Prop := ∀ G G', Lift G G' → polynomial_vanishing_condition G → local_section_analytic_derivative_condition_1 G → bounded_polynomial_finset_cover G → witt_evaluation_submodule_sup_bound_1 G'
def valuation_extension_of_tangent_integrality : Prop := multivariate_polynomial_condition → ∀ G G', theta_locus_at 1 G G' → HeightTransfer_1 G → witt_evaluation_submodule_sup_bound_1 G → weighted_valuation_extension_condition_1 G'
def polynomial_growth_transfer : Prop := homogenization_condition_1 → ∀ G G', Lift G G' → bounded_polynomial_pseudo_remainder G → polynomial_vanishing_condition G → local_section_analytic_derivative_condition_1 G →
  bounded_polynomial_finset_cover G → polynomial_transfer_condition G'
def auxiliary_polynomial_data_of_theta_transfer : Prop := ∀ G G', theta_locus_at 1 G G' → polynomial_transfer_condition G → AuxiliaryPolynomialData G'

end w_arith.scalar_extension_condition_1.EffectiveForm_1

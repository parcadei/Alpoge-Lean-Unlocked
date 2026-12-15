import P.ArithmeticAction_M26659
import P.ArithmeticAction_M38740
set_option autoImplicit false

namespace ArithmeticPolynomials_5
open MvPolynomial

def exists_ring_maps_with_nilpotent_images : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ exists_ring_maps_with_nilpotent_images k x
def const (n : ℕ) : ℕ := exists_ring_maps_with_nilpotent_images (exists_ring_maps_with_nilpotent_images 99 n) 1
def exists_polynomial_gl_curve_of_nilpotent (N : ℕ) : ℕ := 2 ^ 2 ^ (21 * N + 200)

def erdos_szemeredi_conjecture : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ exists_polynomial_gl_curve_of_nilpotent N ∧
    ∀ x, x ≠ 0 → (const (N + δ) * Module.finrank ℚ K ^ exists_polynomial_gl_curve_of_nilpotent N : ℕ) * f.iff_exists_bounded_block_data x ≤ 1 → eval x G = 0
def erdos_szemeredi_condition_2 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ exists_polynomial_gl_curve_of_nilpotent N ∧ ∀ x, x ≠ 0 → f.FermionicVacuumRelations x → eval x G = 0
def projective_endomorphism_lower_bound : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.FermionicVacuumRelations x → 1 ≤ (δ : ℝ) ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250) * f.iff_exists_bounded_block_data x
def sum_product_growth_condition : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.EquivariantAnalyticProjection P.rep) →
    T.card ≤ const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250
def Uniform_1 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.FermionicVacuumRelations P.rep) →
    T.card ≤ δ ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250)
def erdos_szemeredi_conjecture_1 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.FermionicVacuumRelations P.rep) →
    T.card ≤ exists_ring_maps_with_nilpotent_images (exists_ring_maps_with_nilpotent_images (250 * δ) 1) 1 * Module.finrank ℚ K ^ exists_ring_maps_with_nilpotent_images (250 * δ) 1

end ArithmeticPolynomials_5

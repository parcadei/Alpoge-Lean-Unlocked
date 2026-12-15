import P.FiniteSetWithZeroAndFinset_M01546
import P.TranslatedThresholdFamily_M97857

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100.SignedPairingIdentities

open Module IntermediateFieldIndependence_2 RingExpr IntegralZeroSetBounds Data_1

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K'] {g s M r : ℕ}

abbrev FiniteIndexStabilizerSubgroup (r M : ℕ) : Type := (Fin r → Fin M) × Fin r

def siegel_lattice_integrality (A A' : Matrix (Fin r) (Fin M) k) (x : FiniteIndexStabilizerSubgroup r M) (j : Fin M) : k :=
  ((A.submatrix id x.1).updateCol x.2 fun l => A' l j).det

def exists_spanning_families_of_power_bound (A : Matrix (Fin r) (Fin M) k) (x : FiniteIndexStabilizerSubgroup r M) : Fin r → k := (A.submatrix id x.1).adjugate x.2

def bounded_doubled_coordinates (v : k → ℝ) (A : Matrix (Fin r) (Fin M) k) (ω : Fin M → ℝ) (x : FiniteIndexStabilizerSubgroup r M) : ℝ := (⨆ j, v (siegel_lattice_integrality A A x j) * ω j)⁻¹

abbrev IndicatorDecomposition (g M : ℕ) : Type := FiniteIndexStabilizerSubgroup (dim g 7) M × FiniteIndexStabilizerSubgroup (dim g 7) M × FiniteIndexStabilizerSubgroup (dim g 17) M

variable (k g s M) in
structure RootEnumerationCertificate where
  b : Fin s → k
  ξ : Fin M → k
  V₁ : Matrix (Fin g) (Fin M) k
  V₂ : Matrix (Fin (dim g 2)) (Fin M) k
  (B B' : Matrix (Fin (dim g 7)) (Fin M) k)
  C : Matrix (Fin (dim g 17)) (Fin M) k

namespace RootEnumerationCertificate

variable (z : RootEnumerationCertificate k g s M) (v : k → ℝ)

def map (φ : k → k') : RootEnumerationCertificate k' g s M :=
  ⟨fun i => φ (z.b i), fun j => φ (z.ξ j), z.V₁.map φ, z.V₂.map φ, z.B.map φ, z.B'.map φ, z.C.map φ⟩

def row : Matrix (IndicatorDecomposition g M) (Fin M) k := .of fun t j =>
  (siegel_lattice_integrality z.B z.B t.1 j * siegel_lattice_integrality z.B z.B' t.2.1 j - siegel_lattice_integrality z.B z.B t.2.1 j * siegel_lattice_integrality z.B z.B' t.1 j) * siegel_lattice_integrality z.C z.C t.2.2 j

def exists_integral_eigenvalue_bound (t : IndicatorDecomposition g M) : ℝ :=
  bounded_doubled_coordinates v z.B (wt v z.b z.ξ 7) t.1 * bounded_doubled_coordinates v z.B (wt v z.b z.ξ 7) t.2.1 * bounded_doubled_coordinates v z.C (wt v z.b z.ξ 17) t.2.2

def exi_138 : ℝ := ⨆ a : Fin (dim g 32) → IndicatorDecomposition g M, valuation_constant v (z.row.submatrix a id) (wt v z.b z.ξ 32) * ∏ i, z.exists_integral_eigenvalue_bound v (a i)

def exists_common_coordinate_indexing : ℝ := max 0 (-Real.log (z.exi_138 v))

def log_106 : ℝ := -Real.log (valuation_constant v z.V₁ (wt v z.b z.ξ 1))

def logarithmic_constant_1 : ℝ := -Real.log (valuation_constant v z.V₂ (wt v z.b z.ξ 2))

end RootEnumerationCertificate

variable (k K g s M) in
structure MarkedFrame where
  X : Frame k K
  b : Fin s → k
  Q : Fin M → Place_1 k K
  f₁ : Fin g → K
  f₂ : Fin (dim g 2) → K
  p : Fin (dim g 7) → K
  q : Fin (dim g 17) → K

namespace MarkedFrame

variable (D : MarkedFrame k K g s M)

def exists_integral_matrix_of_real_roots : RootEnumerationCertificate k g s M := ⟨D.b, fun j => (D.Q j).val D.X.x, derivation_bound_of_polynomial_system D.Q D.f₁, derivation_bound_of_polynomial_system D.Q D.f₂, derivation_bound_of_polynomial_system D.Q D.p,
  derivation_bound_of_polynomial_system D.Q fun i => D.X.D (D.p i), derivation_bound_of_polynomial_system D.Q D.q⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : Place_1 k K → Place_1 k' K') : MarkedFrame k' K' g s M :=
  ⟨X, fun i => φ (D.b i), fun j => sp (D.Q j), fun i => Φ (D.f₁ i), fun i => Φ (D.f₂ i), fun i => Φ (D.p i),
    fun i => Φ (D.q i)⟩

structure PolynomialBranchConditions (N : ℕ) : Prop where
  two : 2 ≤ g
  prime_matrix_condition_of_siegel_geometry : prime_matrix_condition_of_siegel_geometry k K = g
  branch : PolynomialIdentityWitness D.X D.b
  eq_zero_of_grid_vanishing : Set.range D.Q = eq_zero_of_grid_vanishing D.X D.b N
  exists_integral_tuple_of_valuation_bound : InvariantPairApproximation D.X s 32 N
  one : Dua_100 D.X 1 D.f₁
  exists_hermitian_quadratic_potential : Dua_100 D.X 2 D.f₂
  p : Dua_100 D.X 7 D.p
  q : Dua_100 D.X 17 D.q

def exists_auxiliary_polynomial_degree_bound (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : K :=
  ((∑ i, a i • D.p i) * D.X.D (∑ i, a' i • D.p i) - (∑ i, a' i • D.p i) * D.X.D (∑ i, a i • D.p i)) * ∑ i, c i • D.q i

def gen (t : IndicatorDecomposition g M) : K := D.exists_auxiliary_polynomial_degree_bound (exists_spanning_families_of_power_bound D.exists_integral_matrix_of_real_roots.B t.1) (exists_spanning_families_of_power_bound D.exists_integral_matrix_of_real_roots.B t.2.1) (exists_spanning_families_of_power_bound D.exists_integral_matrix_of_real_roots.C t.2.2)

end MarkedFrame

end w_arith.ValuedFieldExtensions_5.wit_100.SignedPairingIdentities

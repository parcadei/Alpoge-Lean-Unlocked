import Mathlib

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization
open Matrix Finset
abbrev coefficient_family_condition_1 (r : ℕ) := Fin r → ℤ
abbrev InvolutionPreservingRepresentation (ι : Type) := Matrix ι ι ℂ

section
variable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (coefficient_family_condition_1 r)) (ϖ : coefficient_family_condition_1 r)
def ArithmeticProjectorData (I : Finset (Fin r)) (v : coefficient_family_condition_1 r) : Prop := v ⬝ᵥ A *ᵥ v = 2 ∧ ∀ i ∉ I, v i = 0
def sum_109 (I : Finset (Fin r)) (v : coefficient_family_condition_1 r) : ℤ := ∑ i ∈ Iᶜ, v i
def weighted_complex_coordinate_condition (I : Finset (Fin r)) : Prop := 2 ≤ #I ∧ ∀ S ⊆ I, S.Nonempty → (∀ i ∈ S, ∀ j ∈ I, A i j ≠ 0 → j ∈ S) → S = I
def wt (m : coefficient_family_condition_1 r) : coefficient_family_condition_1 r := ϖ - m ᵥ* A
structure OrthogonalParitySystem (I : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (coefficient_family_condition_1 r)) : Prop where
  sub : ∀ i, I' i ⊆ I ∧ weighted_complex_coordinate_condition A (I' i)
  eventually_exists_algebraic_model : ∀ b ∈ β, ArithmeticProjectorData A I b ∧ (∀ μ ∈ 𝓜, b ⬝ᵥ μ = 0) ∧ (∀ i, Odd (sum_109 (I' i) b)) ∧ ∀ b' ∈ β, b ≠ b' → b ⬝ᵥ A *ᵥ b' = 0
  norm_kronecker_eq_mul : ∀ i v, ∀ μ ∈ 𝓜, ArithmeticProjectorData A I v → v ⬝ᵥ μ ≠ 0 → Even (sum_109 (I' i) v) → ArithmeticProjectorData A (I' i) v
  tr : ∀ v, ∀ μ ∈ 𝓜, ArithmeticProjectorData A I v → v ⬝ᵥ μ ≠ 0 → (∀ b ∈ β, v ⬝ᵥ A *ᵥ b = 0) → ∃ i, Even (sum_109 (I' i) v)
  nd : ∀ i, ∃ μ ∈ 𝓜, (∃ j ∈ I' i, μ j ≠ 0) ∧ ∀ u u', u = 0 ∨ ArithmeticProjectorData A I u → u' = 0 ∨ ArithmeticProjectorData A I u' →
    (∀ j ∈ I' i, (A *ᵥ u) j = (A *ᵥ u') j) → u ⬝ᵥ μ = u' ⬝ᵥ μ
structure PositiveCartanMatrix (s : Finset (coefficient_family_condition_1 r)) (col : Finset (Fin r)) : Prop where
  sym : Aᵀ = A
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∀ v : coefficient_family_condition_1 r, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v
  con : weighted_complex_coordinate_condition A univ
  z : 0 ∈ s ∧ ϖ ≠ 0
  cusp_norm_bounds : ∀ m ∈ s, ∀ i, m + Pi.single i (wt A ϖ m i) ∈ s
  norm_sq_mul_pow_le_sum_of_squares : ∀ m ∈ s, ∀ i, |wt A ϖ m i| ≤ 1
  exi_145 : ∀ m ∈ s, m ≠ 0 → ∃ i, wt A ϖ m i = -1
  col : ∀ i j, i ≠ j → A i j ≠ 0 → (i ∈ col ↔ j ∉ col)
def Std {n : ℕ} (g : Fin n → Fin r) (k : Fin (n + 1)) (m : coefficient_family_condition_1 r) : Prop :=
  ∀ i, wt A ϖ m (g i) = (if i.castSucc = k then 1 else 0) - if i.succ = k then 1 else 0
structure ScaledLaurentMonomialData (s : Finset (coefficient_family_condition_1 r)) (I' : Finset (Fin r)) (π : ℤ) {n : ℕ} (g : Fin n → Fin r) : Prop where
  operator_relations_of_anticommutation : A.submatrix g g = CartanMatrix.A n ∧ 2 ≤ n ∧ ∀ i, g i ∈ I'
  ex : ∃ m ∈ s, Even (sum_109 I' m + π) ∧ Std A ϖ g 0 m
  sep : ∀ m ∈ s, ∀ m' ∈ s, (∀ j ∈ I', wt A ϖ m j = wt A ϖ m' j) → Even (sum_109 I' m + sum_109 I' m')
  iso : ∀ μ ∈ 𝓜, ∀ m ∈ s, ∀ m' ∈ s, Even (sum_109 I' m + π) → Even (sum_109 I' m' + π) → Std A ϖ g 0 m → Std A ϖ g 0 m' →
    m ⬝ᵥ μ = m' ⬝ᵥ μ
structure WeightedColumnData (s : Finset (coefficient_family_condition_1 r)) (col : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (coefficient_family_condition_1 r)) (π : Fin 2 → ℤ) :
    Prop where
  ws : PositiveCartanMatrix A ϖ s col
  matrix_reduction_of_auxiliary_bounds : OrthogonalParitySystem A 𝓜 univ I' β
  mu : ∀ μ ∈ 𝓜, (∀ v, ArithmeticProjectorData A univ v → |v ⬝ᵥ μ| ≤ 1) ∧ ∃ n, ∀ i, ∀ m ∈ s, Even (sum_109 (I' i) m + π i) → m ⬝ᵥ μ = n ∨ m ⬝ᵥ μ = n + 1
  cd : #{m ∈ s | Even (sum_109 (I' 0) m + π 0)} = #{m ∈ s | Even (sum_109 (I' 1) m + π 1)}
  pr : ∃ o N, 0 < N ∧ ∀ i, o ∈ I' i ∧ #{m ∈ s | Even (sum_109 (I' i) m + π i) ∧ wt A ϖ m o = 1} = N
  cr : (I' 0 = I' 1 ∧ π 0 = π 1 ∧ 2 * #{m ∈ s | Even (sum_109 (I' 0) m + π 0)} ≠ #s) ∨ ∀ m ∈ s, ∀ m' ∈ s,
    (∀ b ∈ β, b ⬝ᵥ wt A ϖ m = 0 ∧ b ⬝ᵥ wt A ϖ m' = 0) → (∀ i, Even (sum_109 (I' i) m + sum_109 (I' i) m')) → m = m'
  split_frame_polynomial_bound : ∀ i, ∃ (n : ℕ) (g : Fin n → Fin r) (β' : Finset (coefficient_family_condition_1 r)), OrthogonalParitySystem A 𝓜 (I' i) (fun _ => univ.image g) β' ∧
    ScaledLaurentMonomialData A 𝓜 ϖ s (I' i) (π i) g
def RootEnumerationCertificate : Prop := ∃ ϖ s col I' β π, WeightedColumnData A 𝓜 ϖ s col I' β π

variable (s : Finset (coefficient_family_condition_1 r)) (col : Finset (Fin r))
def exists_combined_theta_data (v m : coefficient_family_condition_1 r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (wt A ϖ m i - 1)
def complex_vector_action (v : coefficient_family_condition_1 r) : InvolutionPreservingRepresentation s := of fun p q => if q.1 = p.1 + v then exists_combined_theta_data A ϖ col v p else 0
def local_number_field_estimate (I : Finset (Fin r)) : Submodule ℂ (InvolutionPreservingRepresentation s) :=
  Submodule.span ℂ (complex_vector_action A ϖ s col '' {v | ArithmeticProjectorData A I v} ∪ (fun i => diagonal fun p : s => (wt A ϖ p i : ℂ)) '' I)
def bounded_lattice_pairs_of_mem (I : Finset (Fin r)) (π : ℤ) : Finset s := {p | Even (sum_109 I p.1 + π)}
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : IntermediateField ℚ ℂ) (h : ι → ℂ) {T : Type} (ν : T → ι → ℤ)
  (𝔪 h_arg_1812 : Submodule ℂ (InvolutionPreservingRepresentation ι))
def complex_matrix_condition_9 {a b : Type} (X : Matrix a b ℂ) : Prop := ∀ p q, X p q ∈ E
def coefficient_bound_of_algebraic_independence (ν : ι → ℤ) : InvolutionPreservingRepresentation ι := diagonal fun p => (ν p : ℂ)
def weighted_derivative_sequence (U : Finset ι) : InvolutionPreservingRepresentation ι := diagonal fun p => if p ∈ U then 1 else 0
def valuation_bound_weighted_family (U : Finset ι) : InvolutionPreservingRepresentation ι := diagonal fun p => if p ∈ U then -1 else 1
def RationalBoxApproximation (X : InvolutionPreservingRepresentation ι) (W : Submodule ℂ (InvolutionPreservingRepresentation ι)) : Prop := ∀ Z ∈ W, X * Z - Z * X ∈ W
def subset_polynomial (ν : ι → ℤ) (X : InvolutionPreservingRepresentation ι) : Prop := ∀ p q, X p q ≠ 0 → (ν q - ν p) ^ 2 = 1
def FilteredCoefficientConditions (C : InvolutionPreservingRepresentation ι) : Prop := ∀ X ∈ 𝔪, C * X = X * C
structure WeightedIrreducibilityBounds : Prop where
  lie : ∀ X ∈ 𝔪, RationalBoxApproximation X 𝔪
  ne : ∃ X ∈ 𝔪, ¬ FilteredCoefficientConditions 𝔪 X
  min : ∀ W ≤ 𝔪, (∀ X ∈ 𝔪, RationalBoxApproximation X W) → W = ⊥ ∨ W = 𝔪
structure WeightedUnitaryPair (K K' : InvolutionPreservingRepresentation ι) : Prop where
  inv : K * K' = 1 ∧ complex_matrix_condition_9 E K ∧ complex_matrix_condition_9 E K' ∧ Kᴴ * diagonal h * K = diagonal h
  adjoint_commutator_estimate : ∀ σ, K * coefficient_bound_of_algebraic_independence (ν σ) = coefficient_bound_of_algebraic_independence (ν σ) * K
  exists_spanning_field_generators : ∀ X ∈ 𝔪, K * X * K' ∈ 𝔪 ∧ K' * X * K ∈ 𝔪
structure Ari_100 (U : Finset ι) : Prop where
  transformed_chart_value : WeightedUnitaryPair E h ν 𝔪 (valuation_bound_weighted_family U) (valuation_bound_weighted_family U)
  cont_diff_at_smul_fderiv_apply : WeightedIrreducibilityBounds h_arg_1812 ∧ h_arg_1812 ≤ 𝔪 ∧ FilteredCoefficientConditions h_arg_1812 (weighted_derivative_sequence U)
  norm_kronecker_eq_mul : ∀ σ, ∀ X ∈ 𝔪, subset_polynomial (ν σ) X → weighted_derivative_sequence U * X = X * weighted_derivative_sequence U → X ∈ h_arg_1812
  nd : ∃ σ, ∀ W ≤ 𝔪, (∀ X ∈ h_arg_1812, subset_polynomial (ν σ) X → RationalBoxApproximation X W) → RationalBoxApproximation (coefficient_bound_of_algebraic_independence (ν σ)) W
  gen : ∃ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℤ) (e : Fin k → InvolutionPreservingRepresentation ι) (c : Fin k → ℂ) (μ : T → Fin k → ℤ), 2 ≤ k ∧ Bᵀ = B ∧
    B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
    (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ complex_matrix_condition_9 E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
      (∀ σ, e i * coefficient_bound_of_algebraic_independence (ν σ) - coefficient_bound_of_algebraic_independence (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
        (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
    IsLeast {W : Submodule ℂ (InvolutionPreservingRepresentation ι) | (∀ X ∈ W, RationalBoxApproximation X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} h_arg_1812
def lift_residue_array (U : Fin 2 → Finset ι) (K K' : InvolutionPreservingRepresentation ι) : Prop := ∀ σ, ∀ X ∈ 𝔪, subset_polynomial (ν σ) X → valuation_bound_weighted_family (U 0) * X = -(X * valuation_bound_weighted_family (U 0)) →
  valuation_bound_weighted_family (U 1) * (K' * X * K) = -(K' * X * K * valuation_bound_weighted_family (U 1)) → X = 0
def ValuationPullbackBounds (U : Fin 2 → Finset ι) (K' : InvolutionPreservingRepresentation ι) : Prop := #(U 0) = #(U 1) ∧ ∀ V : Fin 2 → Finset ι,
  (∀ i, V i = U i ∨ (V i = (U i)ᶜ ∧ #(V i) = #(U i))) → #(U 0) ≤ (weighted_derivative_sequence (V 1) * K' * weighted_derivative_sequence (V 0)).rank + 1
structure PeriodIsogenyData (h_arg_5762 : Submodule ℂ (InvolutionPreservingRepresentation ι)) (U U' : Finset ι) : Prop where
  sub : U' ⊆ U ∧ FilteredCoefficientConditions h_arg_5762 (weighted_derivative_sequence U') ∧ (∀ C, FilteredCoefficientConditions h_arg_1812 C → C * weighted_derivative_sequence U' = weighted_derivative_sequence U' * C) ∧ ∀ X ∈ h_arg_5762, X * weighted_derivative_sequence U' = 0 → X = 0
  iso : ∀ σ C, FilteredCoefficientConditions h_arg_5762 C → weighted_derivative_sequence U' * C * weighted_derivative_sequence U' * coefficient_bound_of_algebraic_independence (ν σ) = coefficient_bound_of_algebraic_independence (ν σ) * (weighted_derivative_sequence U' * C * weighted_derivative_sequence U')
  ext : ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), let G := fun g : InvolutionPreservingRepresentation ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
    G 1 = 1 ∧ ∀ g : InvolutionPreservingRepresentation ι, g * (1 - weighted_derivative_sequence U') = 1 - weighted_derivative_sequence U' → (∀ C, FilteredCoefficientConditions h_arg_5762 C → weighted_derivative_sequence U' * C * weighted_derivative_sequence U' * g = g * (weighted_derivative_sequence U' * C * weighted_derivative_sequence U')) →
      g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * weighted_derivative_sequence U' = g * weighted_derivative_sequence U' ∧
        (∀ C, FilteredCoefficientConditions h_arg_5762 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (InvolutionPreservingRepresentation ι), (∀ X ∈ h_arg_5762, RationalBoxApproximation X W) → ∃ G', G' * G g = 1 ∧
          ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
end

def field_tower_derivation_property (P : ∀ {r : ℕ} (_ : Matrix (Fin r) (Fin r) ℤ) (_ : Set (coefficient_family_condition_1 r)) (_ : coefficient_family_condition_1 r) (s : Finset (coefficient_family_condition_1 r)),
    IntermediateField ℚ ℂ → (s → ℂ) → ((ℂ ≃+* ℂ) → s → ℤ) → (Finset (Fin r) → Submodule ℂ (InvolutionPreservingRepresentation s)) → Prop) : Prop :=
  ∀ r A ϖ s col (E : IntermediateField ℚ ℂ) (η : Fin r → ℝ) (μ : (ℂ ≃+* ℂ) → coefficient_family_condition_1 r), PositiveCartanMatrix A ϖ s col →
    (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ μ (.refl ℂ) i) → (∀ σ v, ArithmeticProjectorData A univ v → |v ⬝ᵥ μ σ| ≤ 1) →
    P A (Set.range μ) ϖ s E (fun p => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ μ σ) (local_number_field_estimate A ϖ s col)
def CanonicalHeights_1 : Prop := field_tower_derivation_property fun A 𝓜 ϖ s E h ν 𝔪 => WeightedIrreducibilityBounds (𝔪 univ) ∧ (∀ C, FilteredCoefficientConditions (𝔪 univ) C → ∃ c : ℂ, C = c • 1) ∧
  (∀ (U : Finset s) C, (∀ X ∈ 𝔪 univ, X * weighted_derivative_sequence U = weighted_derivative_sequence U * X → C * X = X * C) → C * weighted_derivative_sequence U = weighted_derivative_sequence U * C) ∧ ∀ I I' β, OrthogonalParitySystem A 𝓜 I I' β →
    ∀ i π, Ari_100 E h ν (𝔪 I) (𝔪 (I' i)) (bounded_lattice_pairs_of_mem s (I' i) π) ∧ ∀ o ∈ I' i, ∀ X ∈ 𝔪 (I' i),
      (X * X * weighted_derivative_sequence (bounded_lattice_pairs_of_mem s (I' i) π)).trace * #{m ∈ s | wt A ϖ m o = 1} =
        (X * X).trace * #{m ∈ s | Even (sum_109 (I' i) m + π) ∧ wt A ϖ m o = 1}
def period_isogeny_of_orthogonal_parity : Prop := field_tower_derivation_property fun A 𝓜 ϖ s E h ν 𝔪 => ∀ I I' β π, OrthogonalParitySystem A 𝓜 I I' β → ∃ K K', (∀ I₁, I ⊆ I₁ → WeightedUnitaryPair E h ν (𝔪 I₁) K K') ∧
  (∀ C, FilteredCoefficientConditions (𝔪 I) C → C * K = K * C) ∧ lift_residue_array ν (𝔪 I) (fun i => bounded_lattice_pairs_of_mem s (I' i) (π i)) K K' ∧
  ∀ col, WeightedColumnData A 𝓜 ϖ s col I' β π → ValuationPullbackBounds (fun i => bounded_lattice_pairs_of_mem s (I' i) (π i)) K'
def sized_presentation_condition : Prop := field_tower_derivation_property fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ I' π n (g : Fin n → _), ScaledLaurentMonomialData A 𝓜 ϖ s I' π g → weighted_complex_coordinate_condition A (univ.image g) →
  ∃ U', PeriodIsogenyData h ν (𝔪 I') (𝔪 (univ.image g)) (bounded_lattice_pairs_of_mem s I' π) U'

end finite_scale_index.bounded_affine_hypersurface_realization

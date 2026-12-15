import P.MemFinitePlaceSubringIff_M46779
import P.AffineRatioCover_M57796
import P.ComplexUniformization_M01729
import P.ExistsEquivariantPeriodAction_M47078

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField CategoryTheory AlgebraicGeometry MvPolynomial ComplexArithmetic.K is_dependent_over_set Matrix TensorProduct

def frobenius_lift_compatible {K : Equ_100} [NumberField K] (A : Abe_100 K) (w : Pad_200 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRing_1 w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap_1 (localRing_1 w).subtype)).mapGrp.obj G)

def arithmetic_geometric_condition_1 (S : ℕ → Prop) : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (w : Pad_200 K) (E : TaggedMatrixPreservation w),
  S E.p → iterated_derivative_bound A w → frobenius_lift_compatible A w

def projective_polynomial_condition {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure WittLiftSubtractionCompatibility {K : Equ_100} {A : Abe_100 K} {ι F : Type} [Field F] (c : AffineRatioCover A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : WittCoordinateLift A i) x y, c.represents_in_ratio_cover P.derivation_compatibility_of_realizations x → c.represents_in_ratio_cover Q.derivation_compatibility_of_realizations y → projective_polynomial_condition R x 1 →
    projective_polynomial_condition R y 1 → ∃ z, c.represents_in_ratio_cover (P - Q).derivation_compatibility_of_realizations z ∧ projective_polynomial_condition R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : TranslatedThresholdFamily A) y, c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y → aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : WittCoordinateLift A i) x, c.represents_in_ratio_cover P.derivation_compatibility_of_realizations x → projective_polynomial_condition R x 1 → eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def integral_cover_condition {K : Equ_100} {A : Abe_100 K} {ι : Type} (c : AffineRatioCover A.X ι) (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] Alg_100)] (R : Subring F) [IsLocalRing R],
    R.comap (algebraMap K F) = O → WittLiftSubtractionCompatibility c O π (algebraMap K F) R

def arithmetic_geometry_hypothesis : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (w : Pad_200 K) (ι : Type) [Fintype ι]
  (c : AffineRatioCover A.X ι) π, Irreducible π → integral_cover_condition c (localRing_1 w).toSubring π → frobenius_lift_compatible A w

def arithmetic_geometry_bound_1 : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (w : Pad_200 K) (E : TaggedMatrixPreservation w) (e : Alg_100 →+* ℂ)
  (ι : Type) (c : AffineRatioCover A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R], R.comap e = (finite_place_subring E.e).toSubring →
    WittLiftSubtractionCompatibility c (localRing_1 w).toSubring π (e.comp (algebraMap K Alg_100)) R) → integral_cover_condition c (localRing_1 w).toSubring π

def arithmetic_geometry_reduction : Prop := ∀ (K : Equ_100) [NumberField K] (A B : Abe_100 K) (w : Pad_200 K), Isomorphic_1 A B →
  frobenius_lift_compatible B w → frobenius_lift_compatible A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def period_map_compatible (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (T : V (Fin g) →ₗ[ℝ] V (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, eve_101 W (T a) = M *ᵥ eve_101 Ω a) ∧ ∀ a, ∃ b, T (chain_of_injective_reindexing a) = chain_of_injective_reindexing b

structure ComplexTorusAction.CompatibleTorusMaps (X : ComplexTorusAction g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)) (Q : V (Fin h) →ₗ[ℝ] V (Fin g)) (q n : ℕ) : Prop where
  exi_130 : Adj_101 W
  exists_bounded_rational_representation : period_map_compatible X.Ω W N ∧ period_map_compatible X.Ω W Q' ∧ period_map_compatible W X.Ω Q
  retract : ∀ a, Q (N a) = a
  lie_comparison_of_sequence_inclusion : ∀ l ∈ X.lattice, ∃ m, N (chain_of_injective_reindexing l) = exists_kernel_vector_or_bounded_multiplier m
  exists_theta_mem_mul_with_smul_identity : ∀ m, ∃ l ∈ X.lattice, Q (exists_kernel_vector_or_bounded_multiplier m) = chain_of_injective_reindexing l
  ne_zero : q ≠ 0
  pullback : ∀ a b, sym (N a) (N b) = q * sym a b
  adjoint : ∀ a b, sym (Q' a) b = q * sym a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def period_subring_compatibility (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, ex t ∈ R) ∧ ∀ a : auxiliary_index_type (Fin h),
    projective_polynomial_condition R (fun b : FiniteRelationWitnesses (Fin h) r => κ * EvenAutomorphicFunctionConditions W (chain_of_injective_reindexing (a + exists_coordinate_slice_degree_lt_three b))) 1

def ComplexTorusAction.IntegralAt_1 (X : ComplexTorusAction g k Γ) (r : ℕ) (R : Subring ℂ) (F : V (Fin g) → ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (chain_of_injective_reindexing a) ∈ R

structure ComplexTorusAction.IntegralThetaFamily (X : ComplexTorusAction g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type} [Fintype ι]
    (ψ : ι → V (Fin g) → ℂ) : Prop where
  form : ∀ i, period_function_condition_1 X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.IntegralAt_1 r R (ψ i)
  integral_solution_of_inverse_matrices : ∀ F, period_function_condition_1 X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧ (X.IntegralAt_1 r R F → ∀ i, c i ∈ R)

def ComplexTorusAction.torus_place_compatibility (X : ComplexTorusAction g k Γ) (r : ℕ) (e : Alg_100 →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : Alg_100 →+* PadicAlgCl p) : Prop := ∀ (σ : Γ) (s : RingAut Alg_100), (∀ z, σ.1 (e z) = e (s z)) → padic_automorphism_condition ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def ComplexTorusAction.torus_embedding_condition (X : ComplexTorusAction g k Γ) (e : Alg_100 →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 → ∃ S : Finset Alg_100, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def geometric_rank_condition (r : ℕ) : Prop := ∀ g h k Γ (X : ComplexTorusAction g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.CompatibleTorusMaps W N Q' Q q n →
  period_subring_compatibility r W κ R₀ → R₀ ≤ R → X.IntegralThetaFamily r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ, projective_polynomial_condition R (ψ · a) μ →
    (∀ b ν, projective_polynomial_condition R (ψ · b) ν → ∃ ξ, projective_polynomial_condition R (ψ · (a - b)) ξ) ∧ ∀ d F,
      period_function_condition_1 X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.IntegralAt_1 r R₀ F → F a / μ ^ d ∈ R

def geometric_rank_bound (r : ℕ) : Prop := ∀ (K : Equ_100) [NumberField K] (e : Alg_100 →+* ℂ) g k
  (X : ComplexTorusAction g k (bou_100 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p), ¬ p ∣ r →
  X.torus_place_compatibility r e ι → X.torus_embedding_condition e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.CompatibleTorusMaps W N Q' Q q n ∧
    period_subring_compatibility r W κ ((finite_place_subring ι).toSubring.map e)

def arithmetic_geometry_comparison : Prop := ∀ (K : Equ_100) [NumberField K] (e : Alg_100 →+* ℂ) g k (X : ComplexTorusAction g k (bou_100 (e '' K)))
  (w : Pad_200 K) (E : TaggedMatrixPreservation w) (r s : ℕ) (π : (localRing_1 w).toSubring), 2 ≤ r → s ≠ 0 → Even s → Irreducible π →
  X.torus_place_compatibility r e E.e → X.torus_embedding_condition e →
  (∃ κ ≠ 0, ∀ a, κ * EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a) ∈ (finite_place_subring E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.IntegralThetaFamily r (s ^ 2) ((finite_place_subring E.e).toSubring.map e) ψ ∧
    ∀ σ i, galois_period_compatibility σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d → period_function_condition_1 X.Ω X.lattice d F →
      (∀ σ, galois_period_compatibility σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z, F (chain_of_injective_reindexing a) = e z →
        ‖E.e z‖ < 1 → F (chain_of_injective_reindexing a) / e (π : K) ∈ (finite_place_subring E.e).toSubring.map e

def geometric_rank_reduction (r : ℕ) : Prop := ∀ (K : Equ_100) [NumberField K] (e : Alg_100 →+* ℂ) g k
  (X : ComplexTorusAction g k (bou_100 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p), ¬ p ∣ r →
  X.torus_place_compatibility r e ι → X.torus_embedding_condition e → ∃ κ, period_subring_compatibility r X.Ω κ ((finite_place_subring ι).toSubring.map e)

def arithmetic_geometry_condition_8 : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (e : Alg_100 →+* ℂ),
  ∃ (k : ℕ) (X : ComplexTorusAction (dim A) k (bou_100 (e '' K))), X.torus_embedding_condition e ∧
    (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w) (r : ℕ), r.Prime → r ≠ E.p → iterated_derivative_bound A w → X.torus_place_compatibility r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → V (Fin (dim A)) → ℂ), s ≠ 0 → 16 ∣ s → (∀ i, period_function_condition_1 X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, period_function_condition_1 X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, galois_period_compatibility σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : Abe_100 K) (c : AffineRatioCover B.X (Fin m)) (u : V (Fin (dim A)) →+ WittCoordinateLift B (e.comp (algebraMap K Alg_100))),
        Isomorphic_1 A B ∧ Function.Surjective u ∧ ∀ a, c.represents_in_ratio_cover (u a).derivation_compatibility_of_realizations (ψ · a)

end NumberFieldEmbeddings_1

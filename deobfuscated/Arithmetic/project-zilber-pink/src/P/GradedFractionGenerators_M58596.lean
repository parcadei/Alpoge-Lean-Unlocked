import P.DifferentialContinuityCondition_M73631
import P.DifferentialHeightData_M91580
import P.RationalAdjointSpan_M57200
import P.GeneralPosition_M55112
import P.EquivariantCoordinateAlgebra_M96394

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family prime_degree_bounds_map_cast_int_matrix)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)

structure CompatibleLevelSystem (D : IsHypersurfacePresentation) where
  GaloisLevelCompatibility : D.CompatibleLevelCorrespondences
  wf : ∀ σ y y' u, GaloisLevelCompatibility σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ ConjugatePeriodLattice 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      ConjugatePeriodLattice N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  one : ∀ y ∈ D.X, ∀ y' u, GaloisLevelCompatibility (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, y' = arithmeticAction_1 γ y ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u N) γ.1
  inv : ∀ σ y y' u, GaloisLevelCompatibility σ y y' u → ∃ u', GaloisLevelCompatibility σ.symm y' y u' ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', GaloisLevelCompatibility σ y y' u → GaloisLevelCompatibility σ' y' y'' u' → GaloisLevelCompatibility (σ.trans σ') y y'' fun N => u' N * u N
  tot : ∀ M σ y y' u, 0 < M → 3 ∣ M → GaloisLevelCompatibility σ y y' u → ∀ x ∈ D.X, ∃ x' v, GaloisLevelCompatibility σ x x' v ∧ ConjugatePeriodLattice M (v M) (u M)
section
variable {D D' E : IsHypersurfacePresentation} {n n' : ℕ}
def graded_matrix_ring (C : D.LevelIndexedCoordinateFamily) : CompatibleLevelSystem D := ⟨C.GaloisLevelCompatibility, C.wf, C.one, C.inv, C.mul, fun M σ y y' u a b h x hx =>
  ((C.lin M σ y y' u a b h).choose_spec.2 x hx).1⟩
def CompatibleLevelSystem.conjugate_orbit_condition (T : CompatibleLevelSystem D) (σ : ℂ ≃+* ℂ) (u : ℕ → transform_compatible D.n ℤ) (N : ℕ) (x x' : complex_coordinate_condition D.n ℝ) : Prop :=
  ∃ v, T.GaloisLevelCompatibility σ x x' v ∧ ConjugatePeriodLattice N (v N) (u N)
def CompatibleLevelSystem.analytic_set_comparison (T : CompatibleLevelSystem D) (σ : ℂ ≃+* ℂ) (u : ℕ → transform_compatible D.n ℤ) (B S : Set (complex_coordinate_condition D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, T.conjugate_orbit_condition σ u N x x'
def SubspaceDivisorData (D : IsHypersurfacePresentation) (M : ℕ) (W : Set (complex_coordinate_condition D.n ℝ)) : Prop := SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem W ∧ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) W = W
def InvariantPolynomialCorrespondence (T : CompatibleLevelSystem D) : Prop := ∀ M σ y y' u, 0 < M → 3 ∣ M → T.GaloisLevelCompatibility σ y y' u → ∀ W, SubspaceDivisorData D M W → SubspaceDivisorData D M (prime_degree_bounds_map_cast_int_matrix (T.conjugate_orbit_condition σ u M) W)
structure CompatibleLieCongruences (D : IsHypersurfacePresentation) (u u' : ℕ → transform_compatible D.n ℤ) : Prop where
  cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (u N) (u N') ∧ ConjugatePeriodLattice N (u' N) (u' N')
  exists_integral_commutator_expansion : ∀ N, 0 < N → ∀ a, ConjugatePeriodLattice N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
    ConjugatePeriodLattice N (u' N * ad D.L ℤ a) (ad D.L ℤ (u' N *ᵥ a) * u' N)
  inv : ∀ N, 0 < N → ConjugatePeriodLattice N (u' N * u N) 1 ∧ ConjugatePeriodLattice N (u N * u' N) 1
def ProjectiveBoxChart (u : ℕ → transform_compatible n ℤ) (a a' : complex_coordinate_condition n ℚ) : Prop := ∃ (d : ℕ) (A A' : complex_coordinate_condition n ℤ), 0 < d ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A = (d : ℚ) • a ∧
  prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A' = (d : ℚ) • a' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i
def root_coroot_transform_condition (u : ℕ → transform_compatible n ℤ) (u₁ : ℕ → transform_compatible n' ℤ) (U : RootCorootAxioms n) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N : ℕ, 0 < N → ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → ∀ i, (N : ℤ) ∣ ((u₁ N * A - B * u N) *ᵥ a) i
def killing_pairing_ne_zero (D : IsHypersurfacePresentation) {R : Type} [CommRing R] (a b : complex_coordinate_condition D.n R) : R := a ⬝ᵥ scaled_mul_mem_filtration D.L R *ᵥ b
def centralizes_rational_vector (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (a : complex_coordinate_condition D.n ℚ) : Prop := ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a = 0
def rectangular_matrix_condition (D D' : IsHypersurfacePresentation) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
def CanonicalAnticommutationRelations (D D' : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : complex_coordinate_condition D.n ℝ) (y₁ : complex_coordinate_condition D'.n ℝ) : Prop :=
  D.ultrafilter_bounded U y ∧ y₁ ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
    ad D'.L ℝ y₁ *ᵥ cartier_operator_of_perfect_field (α *ᵥ x) = exists_positive_trace_ratio α *ᵥ (ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x)
variable (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
def thi_100 {R : Type} (x : complex_coordinate_condition D.n R) (x' : complex_coordinate_condition D'.n R) : complex_coordinate_condition E.n R := Sum.elim x x' ∘ e.symm
def block_diagonal_adjoint {R : Type} [Zero R] (A : transform_compatible D.n R) (B : transform_compatible D'.n R) : transform_compatible E.n R := reindex e e (fromBlocks A 0 0 B)
def analytic_polynomial_principle : Prop := (∀ (R : Type) [CommRing R] x x', ad E.L R (thi_100 e x x') = block_diagonal_adjoint e (ad D.L R x) (ad D'.L R x')) ∧
  (∀ x x', thi_100 e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ E.y₀ = thi_100 e D.y₀ D'.y₀
def CompatibleThetaPair (T : CompatibleLevelSystem D) (T' : CompatibleLevelSystem D') (P : CompatibleLevelSystem E) : Prop := ∀ σ z z' w, P.GaloisLevelCompatibility σ z z' w ↔ ∃ x y u x' y' u',
  T.GaloisLevelCompatibility σ x y u ∧ T'.GaloisLevelCompatibility σ x' y' u' ∧ z = thi_100 e x x' ∧ z' = thi_100 e y y' ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (w N) (block_diagonal_adjoint e (u N) (u' N))
def exists_generators_with_coordinate_ratios {κ κ' : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (θ' : complex_coordinate_condition D'.n ℝ → κ' → ℂ) (z : complex_coordinate_condition E.n ℝ) (p : κ × κ') : ℂ :=
  θ (fun i => z (e (.inl i))) p.1 * θ' (fun i => z (e (.inr i))) p.2
def GradedFractionGenerators (U : RootCorootAxioms D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (G : RootCorootAxioms E.n) : Prop := ∀ z, z ∈ G ↔ ∃ x ∈ U, z = thi_100 e x (α *ᵥ x)
def Pair (T : CompatibleLevelSystem D) (T' : CompatibleLevelSystem D') : Prop :=
  ∃ (E : IsHypersurfacePresentation) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (P : CompatibleLevelSystem E), analytic_polynomial_principle e ∧ CompatibleThetaPair e T T' P ∧ InvariantPolynomialCorrespondence P
end

def binary_cubic_value_1 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 3 • y) → ∀ x, ρ x = x
def K : Prop := ∀ (D : IsHypersurfacePresentation) u u', CompatibleLieCongruences D u u' → ∀ U U', FinitePrefixPermutation u U U' → Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
  (∀ V V', FinitePrefixPermutation u V V' → FinitePrefixPermutation u (U ⊓ V) (U' ⊓ V') ∧ FinitePrefixPermutation u (U ⊔ V) (U' ⊔ V')) ∧ FinitePrefixPermutation u (D.aev_100 U) (D.aev_100 U') ∧
  FinitePrefixPermutation u' (D.exists_common_valuation_denominator U') (D.exists_common_valuation_denominator U) ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → FinitePrefixPermutation u' U' U ∧
    ∀ N v N', D.HomogeneousMetricData U N v → D.subalgebra_compatibility U' N' → ∃ v', D.HomogeneousMetricData U' N v' ∧ ∀ M, 0 < M → ConjugatePeriodLattice M (u M * v) (v' * u M))
def multivariate_polynomial_analytic_hypothesis : Prop := ∀ (D : IsHypersurfacePresentation) u u', CompatibleLieCongruences D u u' → (∀ a a', ProjectiveBoxChart u a a' → ProjectiveBoxChart u' a' a ∧ (∀ c : ℚ, ProjectiveBoxChart u (c • a) (c • a')) ∧
    (∀ b b', ProjectiveBoxChart u b b' → ProjectiveBoxChart u (a + b) (a' + b') ∧ ProjectiveBoxChart u (ad D.L ℚ a *ᵥ b) (ad D.L ℚ a' *ᵥ b') ∧ killing_pairing_ne_zero D a b = killing_pairing_ne_zero D a' b' ∧
      (a = b → a' = b')) ∧ (∀ U U', FinitePrefixPermutation u U U' → a ∈ U → a' ∈ U') ∧ ScaledFiltrationCompatibility u u (ad D.L ℚ a) (ad D.L ℚ a') ∧
    ∀ A, a = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A → ∃ A', a' = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i) ∧
  (∀ U U' : RootCorootAxioms D.n, (∀ a ∈ U, ∃ a' ∈ U', ProjectiveBoxChart u a a') → FinitePrefixPermutation u U U') ∧
  (∀ a B, ScaledFiltrationCompatibility u u (ad D.L ℚ a) B → ∃ a', ProjectiveBoxChart u a a' ∧ B = ad D.L ℚ a') ∧
  ∀ α β (Q : Polynomial ℚ), ScaledFiltrationCompatibility u u α β → ScaledFiltrationCompatibility u u (Polynomial.aeval α Q) (Polynomial.aeval β Q)
def analytic_compatibility_2 : Prop := ∀ (D D' : IsHypersurfacePresentation) u u' v v' α, CompatibleLieCongruences D u u' → CompatibleLieCongruences D' v v' →
  (∀ β, ScaledFiltrationCompatibility u v α β → β.rank = α.rank ∧ (rectangular_matrix_condition D D' α → rectangular_matrix_condition D D' β)) ∧ ∀ U U' β, root_coroot_transform_condition u v U α β → FinitePrefixPermutation u U U' →
    (FinitePrefixPermutation u' U' U → FinitePrefixPermutation v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧ FinitePrefixPermutation v' (U'.map β.mulVecLin) (U.map α.mulVecLin)) ∧
    ∀ V, IsCompl U V → IsCompl U' V → (∀ a ∈ V, ProjectiveBoxChart u a a ∧ ∃ b, ProjectiveBoxChart v (α *ᵥ a) b) →
      ∃ β₁, ScaledFiltrationCompatibility u v α β₁ ∧ ∀ a ∈ U', β₁ *ᵥ a = β *ᵥ a
def integer_exponent_data : Prop := ∀ (D : IsHypersurfacePresentation) (T : CompatibleLevelSystem D) σ y y' u, T.GaloisLevelCompatibility σ y y' u → (∃ u', CompatibleLieCongruences D u u' ∧ T.GaloisLevelCompatibility σ.symm y' y u' ∧
    ∀ N, 0 < N → ∀ x x', T.conjugate_orbit_condition σ u N x x' ↔ T.conjugate_orbit_condition σ.symm u' N x' x) ∧
  (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y'' u'', T.GaloisLevelCompatibility σ (arithmeticAction_1 γ y) y'' u'' → ∃ β ∈ D.norm_kronecker_eq_mul 3, y'' = arithmeticAction_1 β y' ∧
    ∀ N, 0 < N → ConjugatePeriodLattice N (u'' N * γ.1) (β.1 * u N)) ∧
  (∀ γ ∈ D.norm_kronecker_eq_mul 3, T.GaloisLevelCompatibility σ y (arithmeticAction_1 γ y') (fun N => γ.1 * u N) ∧ T.GaloisLevelCompatibility σ (arithmeticAction_1 γ y) y' fun N => u N * γ⁻¹.1) ∧
  ∀ M x x', 0 < M → 3 ∣ M → T.conjugate_orbit_condition σ u M x x' → (∀ N, N ∣ M → T.conjugate_orbit_condition σ u N x x') ∧
    ∀ z z', T.conjugate_orbit_condition σ u M z z' → (z ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {x} ↔ z' ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {x'})

def analytic_polynomial_condition_92 : Prop := indexed_box_principle fun D M _ _ θ => ∀ (T : CompatibleLevelSystem D) σ y y' u, InvariantPolynomialCorrespondence T → T.GaloisLevelCompatibility σ y y' u → ∀ W, SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) W →
  SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) (prime_degree_bounds_map_cast_int_matrix (T.conjugate_orbit_condition σ u M) W) ∧ (∀ x x', T.conjugate_orbit_condition σ u M x x' → (x ∈ W ↔ x' ∈ prime_degree_bounds_map_cast_int_matrix (T.conjugate_orbit_condition σ u M) W)) ∧
    (SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) W → SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) (prime_degree_bounds_map_cast_int_matrix (T.conjugate_orbit_condition σ u M) W)) ∧
    SiegelGeometry.F.exists_convex_interpolation_data D.X (exists_valuation_comparison_family θ) (prime_degree_bounds_map_cast_int_matrix (T.conjugate_orbit_condition σ u M) W) = SiegelGeometry.F.exists_convex_interpolation_data D.X (exists_valuation_comparison_family θ) W
def exists_dvd_of_box_dimension : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), InvariantPolynomialCorrespondence (graded_matrix_ring C)
def exists_small_kernel_vector_3 : Prop := ∀ (D : IsHypersurfacePresentation) (T : CompatibleLevelSystem D) σ x' x u U y B, InvariantPolynomialCorrespondence T → T.GaloisLevelCompatibility σ x' x u → D.lie_subspace_compatible U y → x' ∈ B → B ⊆ D.X → D.root_algebra_compatibility B →
  (∀ b ∈ B, ∃ z ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y), T.conjugate_orbit_condition σ u 3 b z) →
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, x ∈ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y ∧ T.analytic_set_comparison σ u B (arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y)
def curve_point_bound_3 : Prop := ∀ (D : IsHypersurfacePresentation) (T : CompatibleLevelSystem D) σ x' x u U U' B, T.GaloisLevelCompatibility σ x' x u → D.ultrafilter_bounded U x → D.GeneralPosition_1 (D.analytic_sequence_of_auxiliary_hypotheses U x) x →
  x' ∈ B → T.analytic_set_comparison σ u B (D.analytic_sequence_of_auxiliary_hypotheses U x) → D.ultrafilter_bounded U' x' → D.MonotoneSubadditiveFunctional B U' → FinitePrefixPermutation u U' U
def degree_bound_of_mem_box_1 : Prop := ∀ (D : IsHypersurfacePresentation) (T : CompatibleLevelSystem D) σ y' y u₀ U y₀, InvariantPolynomialCorrespondence T → T.GaloisLevelCompatibility σ y' y u₀ → D.ultrafilter_bounded U y₀ → ∃ U' x' x u,
  D.ultrafilter_bounded U' x' ∧ D.GeneralPosition_1 (D.analytic_sequence_of_auxiliary_hypotheses U y₀) x ∧ T.GaloisLevelCompatibility σ x' x u ∧ FinitePrefixPermutation u U' U ∧
    prime_degree_bounds_map_cast_int_matrix (flip (T.conjugate_orbit_condition σ u₀ 3)) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y₀)) ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U' x')
def differential_continuity_condition_35 : Prop := ∀ (D : IsHypersurfacePresentation) (T : CompatibleLevelSystem D) σ y y' u U, InvariantPolynomialCorrespondence T → T.GaloisLevelCompatibility σ y y' u → D.ultrafilter_bounded U y → ∃ U', D.ultrafilter_bounded U' y' ∧
  FinitePrefixPermutation u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.dyadic_quadratic_valuation_bound U' y' = D.dyadic_quadratic_valuation_bound U y ∧
    ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ∃ x' ∈ D.analytic_sequence_of_auxiliary_hypotheses U' y', ∃ v, T.GaloisLevelCompatibility σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.norm_kronecker_eq_mul 3,
      arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U' y' = D.analytic_sequence_of_auxiliary_hypotheses U' y' ∧ ConjugatePeriodLattice N (v N) (γ.1 * u N)

def matrix_function_bound : Prop := ∀ D D' : IsHypersurfacePresentation, ∃ (E : IsHypersurfacePresentation) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), analytic_polynomial_principle e
def derivation_bound_principle (P : ∀ D D' E : IsHypersurfacePresentation, (Fin D.n ⊕ Fin D'.n ≃ Fin E.n) → Prop) : Prop := ∀ D D' E e, analytic_polynomial_principle e → P D D' E e
def analytic_polynomial_condition_17 : Prop := derivation_bound_principle fun D D' E e => (∀ M γ, 3 ∣ M → (γ ∈ E.norm_kronecker_eq_mul M ↔ ∃ a ∈ D.norm_kronecker_eq_mul M, ∃ b ∈ D'.norm_kronecker_eq_mul M, γ.1 = block_diagonal_adjoint e a.1 b.1)) ∧
  (∀ (a : matrix_transformation_group D.n) (b : matrix_transformation_group D'.n), ∃ γ : matrix_transformation_group E.n, γ.1 = block_diagonal_adjoint e a.1 b.1) ∧ ∀ x ∈ D.X, ∀ x' ∈ D'.X,
    E.co E.y₀ (thi_100 e x x') = thi_100 e (D.co D.y₀ x) (D'.co D'.y₀ x') ∧ ∀ g g', E.automorphy_factor_pow_ne_zero_and_continuous (block_diagonal_adjoint e g g') (thi_100 e x x') = D.automorphy_factor_pow_ne_zero_and_continuous g x * D'.automorphy_factor_pow_ne_zero_and_continuous g' x'
def theta_conjugation_relation : Prop := derivation_bound_principle fun D D' E e => ∀ (T : CompatibleLevelSystem D) (T' : CompatibleLevelSystem D'), ∃ P : CompatibleLevelSystem E, CompatibleThetaPair e T T' P
def analytic_polynomial_bounds : Prop := derivation_bound_principle fun D D' E e => ∀ (M : ℕ) (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) 𝒯
  (θ' : complex_coordinate_condition D'.n ℝ → κ' → ℂ) h_arg_14064, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → D'.Base M θ' h_arg_14064 → ∀ W, SubspaceDivisorData E M W ↔ SiegelGeometry.F.Closed_1 E.X (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios e θ θ')) W
def joint_weight_filtration : Prop := ∀ (D D' : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily), Pair (graded_matrix_ring C) (graded_matrix_ring C')
def adjoint_exp_orbit_criterion : Prop := ∀ (D : IsHypersurfacePresentation) U y, D.lie_subspace_compatible U y → ∀ x, x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y ↔ ∃ Y ∈ derivation_residue_set U, x = NormedSpace.exp (ad D.L ℝ Y) *ᵥ y
def analytic_polynomial_bound_condition_1 : Prop := ∀ (D D' : IsHypersurfacePresentation) U α y y₁, CanonicalAnticommutationRelations D D' U α y y₁ → ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, y₁ + exists_positive_trace_ratio α *ᵥ (x - y) ∈ D'.X
def even_theta_number_field_differential_condition : Prop := derivation_bound_principle fun D D' E e => (∀ U α, ∃ G, GradedFractionGenerators e U α G) ∧
  (∀ G : RootCorootAxioms E.n, (∀ x', thi_100 e 0 x' ∈ G → x' = 0) → ∃ U α, GradedFractionGenerators e U α G) ∧ ∀ U α G, GradedFractionGenerators e U α G →
    Module.finrank ℚ G = Module.finrank ℚ U ∧ (∀ x x', thi_100 e x x' ∈ derivation_residue_set G ↔ x ∈ derivation_residue_set U ∧ x' = exists_positive_trace_ratio α *ᵥ x) ∧
    ∀ y y₁, E.ultrafilter_bounded G (thi_100 e y y₁) ↔ CanonicalAnticommutationRelations D D' U α y y₁
def analytic_polynomial_hypothesis_4 : Prop := ∀ (D D' : IsHypersurfacePresentation) (T : CompatibleLevelSystem D) (T' : CompatibleLevelSystem D') σ U α y y' u y₁ h_loc_5272 v, Pair T T' → CanonicalAnticommutationRelations D D' U α y y₁ →
  T.GaloisLevelCompatibility σ y y' u → T'.GaloisLevelCompatibility σ y₁ h_loc_5272 v → ∃ U' β, CanonicalAnticommutationRelations D D' U' β y' h_loc_5272 ∧ FinitePrefixPermutation u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ root_coroot_transform_condition u v U α β ∧ ∀ N, 0 < N → ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ∃ x' ∈ D.analytic_sequence_of_auxiliary_hypotheses U' y',
      T.conjugate_orbit_condition σ u N x x' ∧ T'.conjugate_orbit_condition σ v N (y₁ + exists_positive_trace_ratio α *ᵥ (x - y)) (h_loc_5272 + exists_positive_trace_ratio β *ᵥ (x' - y'))
def tagged_matrix_inverse_separation_condition : Prop := ∀ D : IsHypersurfacePresentation, (∃ U, IsCompl U (D.exists_common_valuation_denominator U) ∧ (∀ a, a ∈ D.exists_common_valuation_denominator U ↔ ∀ x ∈ D.X, centralizes_rational_vector D x a) ∧
    ∀ y ∈ D.X, D.ultrafilter_bounded U y ∧ y ∈ derivation_residue_set U ∧ ∀ V, D.ultrafilter_bounded V y → V ≤ U) ∧ ∀ y ∈ D.X, (∀ a, a ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) ↔ centralizes_rational_vector D y a) ∧
  (∀ z, ad D.L ℝ y *ᵥ z = 0 → 0 ≤ killing_pairing_ne_zero D z z → z = 0) ∧ ∀ U, D.aev_100 U = U → ∀ a ∈ derivation_residue_set U, ∀ z ∈ derivation_residue_set (D.exists_common_valuation_denominator U), killing_pairing_ne_zero D a z = 0
def graded_fraction_analytic_extension_condition : Prop := ∀ (D D' : IsHypersurfacePresentation) β, D.OrderedFamilyIso D' β → (exists_positive_trace_ratio β).mulVec '' D.X = D'.X ∧ ∀ M, 0 < M → ∃ M', 0 < M' ∧ M ∣ M' ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul M', ∃ γ' ∈ D'.norm_kronecker_eq_mul M, inv_height_bound_iff_mul_mem γ' * β = β * inv_height_bound_iff_mul_mem γ
def siegel_uniformization_1 {D D' : IsHypersurfacePresentation} (T : CompatibleLevelSystem D) (T' : CompatibleLevelSystem D') (σ : ℂ ≃+* ℂ) (u : ℕ → transform_compatible D.n ℤ) (v : ℕ → transform_compatible D'.n ℤ)
    (α β : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  ∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ x x', T.conjugate_orbit_condition σ u M' x x' → T'.conjugate_orbit_condition σ v M (exists_positive_trace_ratio α *ᵥ x) (exists_positive_trace_ratio β *ᵥ x')
def siegel_uniformization_of_galois_compatibility : Prop := ∀ (D D' : IsHypersurfacePresentation) (T : CompatibleLevelSystem D) (T' : CompatibleLevelSystem D') σ α y y' y'' u v, Pair T T' → D.OrderedFamilyIso D' α → T.GaloisLevelCompatibility σ y y' u →
  T'.GaloisLevelCompatibility σ (exists_positive_trace_ratio α *ᵥ y) y'' v → ∃ β, D.OrderedFamilyIso D' β ∧ ScaledFiltrationCompatibility u v α β ∧ y'' = exists_positive_trace_ratio β *ᵥ y' ∧ siegel_uniformization_1 T T' σ u v α β

def analytic_specialization_hypothesis : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ P : Polynomial ℚ, Set.InjOn (Polynomial.aeval · P) (f.rootSet ℂ) ∧
  ∀ a ∈ f.rootSet ℂ, Polynomial.aeval a P ≠ 0 ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
    Polynomial.aeval (a + b) P = Polynomial.aeval a P * Polynomial.aeval b P
def number_field_elimination_condition : Prop := ∀ (D : IsHypersurfacePresentation), ∀ y ∈ D.X, ∀ a, centralizes_rational_vector D y a → ∃ (α : transform_compatible D.n ℚ) (Q : Polynomial ℚ), D.OrderedFamilyIso D α ∧ exists_positive_trace_ratio α *ᵥ y = y ∧
  Q.eval 1 = 0 ∧ ad D.L ℚ a = Polynomial.aeval α Q
def adjoint_span_continuity_condition : Prop := ∀ (D : IsHypersurfacePresentation) (T : CompatibleLevelSystem D) σ y y' u a, Pair T T → T.GaloisLevelCompatibility σ y y' u → centralizes_rational_vector D y a → ∃ a', centralizes_rational_vector D y' a' ∧ ProjectiveBoxChart u a a'
def exists_auxiliary_polynomial_degree_bound {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) (f : Fin (c.N + 1) → complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : ℂ := (Matrix.of fun i => Fin.cons (f i y)
  fun p => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def analytic_mv_polynomial_condition : Prop := indexed_box_principle fun D _ κ _ θ => ∀ c : HomogeneousConePresentation D, ∀ y ∈ D.X, c.N = D.dyadic_quadratic_valuation_bound ⊤ y ∧
  ∃ I : Fin (c.N + 1) → κ, exists_auxiliary_polynomial_degree_bound c (fun i x => θ x (I i)) y ≠ 0
def analytic_condition_on_polynomials : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (c : HomogeneousConePresentation D) σ y y' u (M w : ℕ) (ι : Type) (F F' : ι → complex_coordinate_condition D.n ℝ → ℂ), 0 < M →
  3 ∣ M → C.GaloisLevelCompatibility σ y y' u → (∀ i, D.OrthogonalTripotentDecomposition M w (F i) ∧ D.OrthogonalTripotentDecomposition M w (F' i)) →
  (∀ x x', C.conjugate_orbit_condition σ u M x x' → HomogeneousEliminationData (fun i => σ (F i x)) fun i => F' i x') → ∀ I J : Fin (c.N + 1) → ι,
    σ (exists_auxiliary_polynomial_degree_bound c (F ∘ I) y) * exists_auxiliary_polynomial_degree_bound c (F' ∘ J) y' = σ (exists_auxiliary_polynomial_degree_bound c (F ∘ J) y) * exists_auxiliary_polynomial_degree_bound c (F' ∘ I) y'
def SL : Prop := ∀ (D : IsHypersurfacePresentation) α, D.OrderedFamilyIso D α → (∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ k f, D.OrthogonalTripotentDecomposition M k f →
    D.OrthogonalTripotentDecomposition M' k fun x => f (exists_positive_trace_ratio α *ᵥ x) / D.automorphy_factor_pow_ne_zero_and_continuous (α.map (Rat.cast : ℚ → ℂ)) x ^ k) ∧ ∀ c : HomogeneousConePresentation D, ∀ y ∈ D.X,
  D.automorphy_factor_pow_ne_zero_and_continuous (α.map (Rat.cast : ℚ → ℂ)) y ≠ 0 ∧ AnalyticAt ℂ (fun v => c.cd (exists_positive_trace_ratio α *ᵥ c.pt v)) (c.cd y) ∧ (exists_positive_trace_ratio α *ᵥ y = y →
    ∑ p, fderiv ℂ (fun v => c.cd (exists_positive_trace_ratio α *ᵥ c.pt v)) (c.cd y) (Pi.single p 1) p = (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace)
def dedekind_arithmetic_condition_68 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ α β y y' u, D.OrderedFamilyIso D α → D.OrderedFamilyIso D β → exists_positive_trace_ratio α *ᵥ y = y → exists_positive_trace_ratio β *ᵥ y' = y' →
  C.GaloisLevelCompatibility σ y y' u → siegel_uniformization_1 (graded_matrix_ring C) (graded_matrix_ring C) σ u u α β →
    σ (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace = (β.map (Rat.cast : ℚ → ℂ) * D.pm y').trace
def even_theta_relations_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y y' u a a', C.GaloisLevelCompatibility σ y y' u → centralizes_rational_vector D y a → ProjectiveBoxChart u a a' →
  σ (I * (killing_pairing_ne_zero D y (cartier_operator_of_perfect_field a) : ℝ)) = I * (killing_pairing_ne_zero D y' (cartier_operator_of_perfect_field a') : ℝ)
def analytic_polynomial_extension_1 : Prop := integer_exponent_data → K → multivariate_polynomial_analytic_hypothesis → tagged_matrix_inverse_separation_condition → joint_weight_filtration → adjoint_span_continuity_condition → even_theta_relations_condition_1 → F.polynomial_elimination_condition_11
def unlikely_intersection_height_reduction : Prop := F.lie_trace_nondegeneracy → F.polynomial_continuity_condition_17 → F.lie_normalizer_reduction_2 → F.small_range_lie_subspace_laws → F.polynomial_continuity_condition_4 → F.card_common_zeros_le_of_not_dvd → integer_exponent_data → K → exists_dvd_of_box_dimension → differential_continuity_condition_35 → F.polynomial_elimination_condition_11 → unlikely_intersection_height_bound_3
def intermediate_field_of_joint_weight_filtration : Prop := F.lie_normalizer_reduction_2 → integer_exponent_data → K → multivariate_polynomial_analytic_hypothesis → analytic_compatibility_2 → tagged_matrix_inverse_separation_condition → analytic_polynomial_bound_condition_1 → joint_weight_filtration → analytic_polynomial_hypothesis_4 → adjoint_span_continuity_condition → even_theta_relations_condition_1 → galois_level_hom_compatibility
def analytic_polynomial_estimate_1 : Prop := binary_cubic_value_1 → integer_exponent_data → multivariate_polynomial_analytic_hypothesis → tagged_matrix_inverse_separation_condition → joint_weight_filtration → adjoint_span_continuity_condition → polynomial_family_property_1
def polynomial_analyticity_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y u U, C.GaloisLevelCompatibility σ y y u → D.ultrafilter_bounded U y → FinitePrefixPermutation u U U
def polynomial_approximation_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y y' u, C.GaloisLevelCompatibility σ y y' u → ∀ z : transform_compatible D.n ℤ,
  (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → ∀ N, 0 < N → ConjugatePeriodLattice N (u N * z) (z * u N)
def even_theta_relations_of_bounds : Prop := SiegelGeometry.F.complex_automorphism_orbit_laws → SiegelGeometry.F.prime_level_subgroup_1 → F.CanonicalHeights_1 → F.small_range_lie_subspace_laws → F.continuous_polynomial_condition_36 → F.polynomial_continuity_condition_4 → F.multivariate_polynomial_hypothesis_2 → F.extension_polynomial_atlas_condition → RationalBoxApproximation.analytic_differential_condition_7 → valuation_reduction_principle → alg_of_size_of_invariant_siegel_quot → unlikely_intersection_height_bound_3 → special_locus_height_condition
def matrix_extension_hypothesis : Prop := derivation_bound_principle fun D D' E e => ∀ (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily) M U α G y y₁, 0 < M → 3 ∣ M → CanonicalAnticommutationRelations D D' U α y y₁ →
  GradedFractionGenerators e U α G → SiegelGeometry.F.matrix_domain_condition E.X (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios e (C.θ M) (C'.θ M))) (mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul M) (E.analytic_sequence_of_auxiliary_hypotheses G (thi_100 e y y₁))) ∧ (D.complex_matrix_function_condition y → D'.complex_matrix_function_condition y₁ →
    SiegelGeometry.F.ideal_locus_condition (exists_generators_with_coordinate_ratios e (C.θ M) (C'.θ M)) SiegelGeometry.F.Alg_100 (mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul M) (E.analytic_sequence_of_auxiliary_hypotheses G (thi_100 e y y₁))))

def finite_index_span_condition {n : ℕ} (U : RootCorootAxioms n) (X : ℕ) : Prop := U ≤ Submodule.span ℚ {x ∈ U | ∃ a, x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∧ ∀ i, |a i| ≤ X}
def transcendental_div_of_algebraic_independent (D : IsHypersurfacePresentation) (U V : RootCorootAxioms D.n) : RootCorootAxioms D.n := ⨅ x ∈ U, V.comap (ad D.L ℚ x).mulVecLin
def ComplexVectorPairData (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (y : complex_coordinate_condition D.n ℝ) : Prop := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ U ∧ ∀ a ∈ U, ad D.L ℚ a *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = 0 → centralizes_rational_vector D y a
def graded_fraction_polynomial_condition : Prop := ∀ D : IsHypersurfacePresentation, ∃ t : complex_coordinate_condition D.n ℤ, ∀ x ∈ D.X, ‖x‖ ≤ -killing_pairing_ne_zero D (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) x
def adjoint_mem_and_neg_eigenvalue : Prop := ∀ (D : IsHypersurfacePresentation) t U y N v, (∀ x ∈ D.X, ‖x‖ ≤ -killing_pairing_ne_zero D (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) x) → D.lie_subspace_compatible U y → D.HomogeneousMetricData U N v →
  ∃ y₁ ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ComplexVectorPairData D U (v *ᵥ t) y₁
def stabilizer_lift_compatibility : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ U X, finite_index_span_condition U X → (∀ y, D.lie_subspace_compatible U y → ∃ N ≤ (X + 2) ^ c, D.subalgebra_compatibility U N) ∧
  ∀ V, finite_index_span_condition V X → finite_index_span_condition (U ⊓ V) ((X + 2) ^ c) ∧ finite_index_span_condition (transcendental_div_of_algebraic_independent D U V) ((X + 2) ^ c)
def series_evaluation_algebra : Prop := ∀ (D : IsHypersurfacePresentation) P P' (c : ℝ), 0 < c → ∃ C : ℝ, ∀ x x' (A B : transform_compatible D.n ℤ) (ν : ℝ), D.CompatibleValuationFamily P c x → D.CompatibleValuationFamily P' c x' →
  (SiegelGeometry.real_matrix_of_int A)ᵀ * D.exists_exponential_summability x' = D.exists_exponential_summability x * SiegelGeometry.real_matrix_of_int B → 0 < ν → (B * A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def adjoint_translation_formula : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y u U t y₁, C.GaloisLevelCompatibility σ y y u → D.ultrafilter_bounded U y → y₁ ∈ D.analytic_sequence_of_auxiliary_hypotheses U y → ComplexVectorPairData D U t y₁ →
  ∃ t' x v, x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y ∧ C.GaloisLevelCompatibility σ y₁ x v ∧ ComplexVectorPairData D U t' x ∧ killing_pairing_ne_zero D t' t' = killing_pairing_ne_zero D t t
def AdjointGeneratingTriple : Prop := ∀ (D : IsHypersurfacePresentation) P P' (c : ℝ), 0 < c → ∃ k : ℕ, ∀ y U (X Y : ℕ), D.CompatibleValuationFamily P c y → D.ultrafilter_bounded U y → D.subalgebra_compatibility U X →
  ∃ S : Finset (complex_coordinate_condition D.n ℝ), S.card ≤ (X + Y + 2) ^ k ∧ ∀ t, ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ∀ γ ∈ D.norm_kronecker_eq_mul 3, ComplexVectorPairData D U t x → |killing_pairing_ne_zero D t t| ≤ Y →
    D.CompatibleValuationFamily P' c (arithmeticAction_1 γ x) → arithmeticAction_1 γ x ∈ S
def multivariate_polynomial_condition_29 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) k y, C.GeneratedFunctionAlgebra k y → (∀ γ ∈ D.norm_kronecker_eq_mul 3, C.GeneratedFunctionAlgebra k (arithmeticAction_1 γ y)) ∧
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ u, C.GaloisLevelCompatibility σ y y u) ∧ ∀ x (S : Finset (complex_coordinate_condition D.n ℝ)),
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ x' ∈ S, ∃ v, C.GaloisLevelCompatibility σ x x' v) →
      ∃ k₁, C.GeneratedFunctionAlgebra k₁ x ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * S.card
def finite_prime_condition : Prop := ∀ D : IsHypersurfacePresentation, (∀ U t y x, D.ultrafilter_bounded U y → U ≤ D.subobject_of_weighted_submodule y → U ≠ ⊥ → x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y → ComplexVectorPairData D U t x → D.subobject_of_weighted_submodule x < D.subobject_of_weighted_submodule y) ∧
  ∀ y ∈ D.X, (∃ N, D.BoundedCoefficientFamily y N) ∧ ∀ N, D.BoundedCoefficientFamily y N → (∀ γ ∈ D.norm_kronecker_eq_mul 3, D.BoundedCoefficientFamily (arithmeticAction_1 γ y) N) ∧
    ∃ U, D.SmallRangeSequence U y ∧ D.dyadic_quadratic_valuation_bound U y = D.sd y ∧ D.subalgebra_compatibility U N
def prime_local_pairing_lower_bounds : Prop := ∀ D : IsHypersurfacePresentation, ∃ k : ℕ, ∀ U y x X N₁, D.lie_subspace_compatible U y → U ≤ D.subobject_of_weighted_submodule y → x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y → D.subalgebra_compatibility U X → D.BoundedCoefficientFamily x N₁ →
  ∃ N, D.BoundedCoefficientFamily y N ∧ N ≤ (X + N₁ + 2) ^ k
def analytic_vanishing_condition : Prop := valuation_reduction_principle → unlikely_intersection_height_bound → F.CanonicalHeights_1 → F.continuous_polynomial_condition_36 → integer_exponent_data → graded_fraction_polynomial_condition → adjoint_mem_and_neg_eigenvalue → adjoint_translation_formula → AdjointGeneratingTriple → multivariate_polynomial_condition_29 → finite_prime_condition → prime_local_pairing_lower_bounds → ∀ S, even_theta_relations_condition_4 S
def number_field_extension_of_local_bounds : Prop := SiegelGeometry.finite_place_chordal_distance_properties.valuation_esymm_at_threshold_card → F.extension_polynomial_atlas_condition → finite_prime_condition → theta_field_of_admissible_even_system

def hypersurface_coordinate_condition {g : ℕ} (D : IsHypersurfacePresentation) (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ) (π : SiegelGeometry.WittCoordinateLift g → complex_coordinate_condition D.n ℝ) : Prop := Function.Injective ρ ∧
  (∀ A, SiegelGeometry.PlaceSpecialization A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ↔ ∃ B, ρ a = SiegelGeometry.exists_derivation_over_algebraic_extension B) ∧
  (∀ x x', ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ Set.BijOn π (SiegelGeometry.exi_130 g) D.X ∧
  ∀ τ ∈ SiegelGeometry.exi_130 g, SiegelGeometry.complex_of_rooted_direction_system τ = (2 : ℝ) • ∑ i, π τ i • SiegelGeometry.toR (ρ (Pi.single i 1))
def universal_height_condition (P : ∀ (g : ℕ) (D : IsHypersurfacePresentation), (complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ) → (SiegelGeometry.WittCoordinateLift g → complex_coordinate_condition D.n ℝ) → Prop) : Prop :=
  ∀ g D ρ π, hypersurface_coordinate_condition D ρ π → P g D ρ π
def graded_fraction_analytic_growth_condition : Prop := ∀ g, ∃ (D : IsHypersurfacePresentation) (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ), ∃ π, hypersurface_coordinate_condition D ρ π
def graded_fraction_analytic_polynomial_bound : Prop := universal_height_condition fun g D ρ _ => ∀ γ, real_matrix_condition D.L D.y₀ γ → ∃ β : SiegelGeometry.GermExpressionBound g, ∀ a, ρ (inv_height_bound_iff_mul_mem γ *ᵥ a) * SiegelGeometry.exists_derivation_over_algebraic_extension β.1 = SiegelGeometry.exists_derivation_over_algebraic_extension β.1 * ρ a
def compatible_level_lift_condition {g : ℕ} {D : IsHypersurfacePresentation} (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ) (π : SiegelGeometry.WittCoordinateLift g → complex_coordinate_condition D.n ℝ) (T : CompatibleLevelSystem D) : Prop := ∀ σ x x' u,
  T.GaloisLevelCompatibility σ x x' u ↔ ConjugatePeriodLattice 3 (u 3) 1 ∧ ∃ τ τ' v, ∃ β : SiegelGeometry.GermExpressionBound g, SiegelGeometry.GaloisLevelCompatibility σ τ τ' v ∧ x = π τ ∧ x' = π (SiegelGeometry.arithmeticAction_1 β.1 τ') ∧
    ∀ N, 0 < N → ∀ a A B, SiegelGeometry.exists_derivation_over_algebraic_extension A = ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) → SiegelGeometry.exists_derivation_over_algebraic_extension B = ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (u N *ᵥ a)) → SiegelGeometry.congruent_at_prime N (β.1 * v N * A) (B * (β.1 * v N))
def valuation_extension_condition_9 : Prop := universal_height_condition fun _ D ρ π => ∃ T : CompatibleLevelSystem D, compatible_level_lift_condition ρ π T ∧ ∀ σ τ τ' v, SiegelGeometry.GaloisLevelCompatibility σ τ τ' v → SiegelGeometry.congruent_at_prime 3 (v 3) 1 →
  ∃ u, T.GaloisLevelCompatibility σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, SiegelGeometry.exists_derivation_over_algebraic_extension A = ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) → SiegelGeometry.exists_derivation_over_algebraic_extension B = ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (u N *ᵥ a)) →
    SiegelGeometry.congruent_at_prime N (v N * A) (B * v N)
structure SeparatingCoordinateFamily (D : IsHypersurfacePresentation) (M M' k : ℕ) {κ : Type} [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) : Prop where
  exists_valuation_comparison_family : 0 < k ∧ 0 < M' ∧ 3 ∣ M ∧ M ∣ M' ∧ ∀ i, D.OrthogonalTripotentDecomposition M' k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, HomogeneousEliminationData (θ y) (θ y') → y' ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {y}
  scalar_eq_zero_of_tangent_relation : ∀ y, D.PowerSeriesIntegralModel y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  homogeneous_dehomogenization_bound : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M') K
def tripotent_analytic_subfield_condition : Prop := ∀ (D : IsHypersurfacePresentation) M M' k (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ), SeparatingCoordinateFamily D M M' k θ →
  ∀ W, SubspaceDivisorData D M W → SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) W
def field_valuation_extension_condition : Prop := derivation_bound_principle fun D D' E e => ∀ M M' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ)
  (θ' : complex_coordinate_condition D'.n ℝ → κ' → ℂ), SeparatingCoordinateFamily D M M' k θ → SeparatingCoordinateFamily D' M M' k' θ' → SeparatingCoordinateFamily E M M' (k * k')
    (exists_generators_with_coordinate_ratios e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def automorphic_forms : Prop := universal_height_condition fun _ D ρ π => ∀ T, compatible_level_lift_condition ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (M' k r : ℕ) (θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ),
  SeparatingCoordinateFamily D M M' k θ ∧ ∀ σ y y' u, T.GaloisLevelCompatibility σ y y' u → ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x x', T.conjugate_orbit_condition σ u M' x x' → HomogeneousEliminationData (fun i => σ (θ x i)) (A *ᵥ θ x')
def ClosedProjectiveEmbedding : Prop := universal_height_condition fun _ _ ρ π => ∀ T, compatible_level_lift_condition ρ π T → ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), Pair (graded_matrix_ring C) T
def analytic_polynomial_condition_52 : Prop := integer_exponent_data → K → analytic_compatibility_2 → analytic_polynomial_hypothesis_4 → graded_fraction_analytic_growth_condition → valuation_extension_condition_9 → ClosedProjectiveEmbedding → coefficient_family_field_extension_condition
end finite_scale_index.fib_100

import P.AffineRatioCover_M17344
import P.PlaneInterpolationBound_M84457
import P.TranslatedFrame_M19585

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open NumberField CategoryTheory AlgebraicGeometry MvPolynomial Matrix TensorProduct

def frobenius_lift_compatible {K : faltings_data} [NumberField K] (A : AbelianVariety_2 K) (w : faltings_base_field K) :
    Prop :=
  ∃ G : Grp (Over (Spec (.of (localRing_1 w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (spec_map (localRing_1 w).subtype)).mapGrp.obj G)

def arithmetic_geometric_condition_1 (S : ℕ → Prop) : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K) (w : faltings_base_field K) (E : PadicPlaceEmbedding w),
  S E.p → padic_embedding_condition A w → frobenius_lift_compatible A w

def projective_polynomial_condition {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure WittLiftSubtractionCompatibility {K : faltings_data} {A : AbelianVariety_2 K} {ι F : Type} [Field F]
    (c : AffineRatioCover A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : integral_realization_type A i) x y, c.represents_in_ratio_cover P.point_morphism x →
    c.represents_in_ratio_cover Q.point_morphism y → projective_polynomial_condition R x 1 →
    projective_polynomial_condition R y 1 → ∃ z, c.represents_in_ratio_cover (P - Q).point_morphism z ∧ projective_polynomial_condition R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : faltings_model_data A) y, c.represents_in_ratio_cover P.point_morphism y →
      aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : integral_realization_type A i) x, c.represents_in_ratio_cover P.point_morphism x → projective_polynomial_condition R x 1 →
      eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def integral_cover_condition {K : faltings_data} {A : AbelianVariety_2 K} {ι : Type} (c : AffineRatioCover A.X ι)
    (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] base_field)] (R : Subring F)
    [IsLocalRing R],
    R.comap (algebraMap K F) = O → WittLiftSubtractionCompatibility c O π (algebraMap K F) R

def arithmetic_geometry_hypothesis : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K) (w : faltings_base_field K) (ι : Type)
  [Fintype ι]
  (c : AffineRatioCover A.X ι) π, Irreducible π → integral_cover_condition c (localRing_1 w).toSubring π → frobenius_lift_compatible A w

def arithmetic_geometry_bound_1 : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K) (w : faltings_base_field K) (E : PadicPlaceEmbedding w)
  (e : base_field →+* ℂ)
  (ι : Type) (c : AffineRatioCover A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R],
    R.comap e = (finite_place_subring E.e).toSubring →
    WittLiftSubtractionCompatibility c (localRing_1 w).toSubring π (e.comp (algebraMap K base_field)) R) →
      integral_cover_condition c (localRing_1 w).toSubring π

def arithmetic_geometry_reduction : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A B : AbelianVariety_2 K) (w : faltings_base_field K), Isomorphic_1 A B →
  frobenius_lift_compatible B w → frobenius_lift_compatible A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def period_map_compatible (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ)
    (T : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, period_vector W (T a) = M *ᵥ period_vector Ω a) ∧ ∀ a, ∃ b,
      T (geometric_differential a) = geometric_differential b

structure ComplexTorusAction.CompatibleTorusMaps (X : ComplexTorusAction g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin h)) (Q : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space
      (Fin g)) (q n : ℕ) : Prop where
  exi_130 : is_period_matrix W
  exists_bounded_rational_representation : period_map_compatible X.Ω W N ∧ period_map_compatible X.Ω W Q' ∧ period_map_compatible W X.Ω Q
  retract : ∀ a, Q (N a) = a
  lie_comparison_of_sequence_inclusion : ∀ l ∈ X.lattice, ∃ m, N (geometric_differential l) = period_lattice_vector m
  exists_theta_mem_mul_with_smul_identity : ∀ m, ∃ l ∈ X.lattice, Q (period_lattice_vector m) = geometric_differential l
  ne_zero : q ≠ 0
  pullback : ∀ a b, real_pairing (N a) (N b) = q * real_pairing a b
  adjoint : ∀ a b, real_pairing (Q' a) b = q * real_pairing a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def period_subring_compatibility (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, complex_phase t ∈ R) ∧ ∀ a : matrix_parameter_space (Fin h),
    projective_polynomial_condition R (fun b : paired_residue_indices (Fin h) r =>
      κ * theta_value_1 W (geometric_differential (a + matrix_parameter_of_residues b))) 1

def ComplexTorusAction.IntegralAt_1 (X : ComplexTorusAction g k Γ) (r : ℕ) (R : Subring ℂ) (F : period_coordinate_space (Fin g) →
    ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (geometric_differential a) ∈ R

structure ComplexTorusAction.IntegralThetaFamily (X : ComplexTorusAction g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type}
    [Fintype ι]
    (ψ : ι → period_coordinate_space (Fin g) → ℂ) : Prop where
  form : ∀ i, period_function_condition_1 X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.IntegralAt_1 r R (ψ i)
  integral_solution_of_inverse_matrices : ∀ F, period_function_condition_1 X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧
    (X.IntegralAt_1 r R F → ∀ i, c i ∈ R)

def ComplexTorusAction.torus_place_compatibility (X : ComplexTorusAction g k Γ) (r : ℕ) (e : base_field →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : base_field →+* PadicAlgCl p) : Prop :=
      ∀ (σ : Γ) (s : RingAut base_field), (∀ z, σ.1 (e z) = e (s z)) → padic_galois_compatibility ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def ComplexTorusAction.torus_embedding_condition (X : ComplexTorusAction g k Γ) (e : base_field →+* ℂ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ S : Finset base_field, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def geometric_rank_condition (r : ℕ) : Prop :=
  ∀ g h k Γ (X : ComplexTorusAction g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → period_coordinate_space (Fin g) → ℂ),
    X.CompatibleTorusMaps W N Q' Q q n →
  period_subring_compatibility r W κ R₀ → R₀ ≤ R → X.IntegralThetaFamily r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ,
    projective_polynomial_condition R (ψ · a) μ →
    (∀ b ν, projective_polynomial_condition R (ψ · b) ν → ∃ ξ, projective_polynomial_condition R (ψ · (a - b)) ξ) ∧ ∀ d F,
      period_function_condition_1 X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.IntegralAt_1 r R₀ F → F a / μ ^ d ∈ R

def geometric_rank_bound (r : ℕ) : Prop := ∀ (K : faltings_data) [NumberField K] (e : base_field →+* ℂ) g k
  (X : ComplexTorusAction g k (fixing_subgroup (e '' K))) (p : ℕ) [Fact p.Prime] (ι : base_field →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.torus_place_compatibility r e ι → X.torus_embedding_condition e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.CompatibleTorusMaps W N Q' Q q n ∧
    period_subring_compatibility r W κ ((finite_place_subring ι).toSubring.map e)

def arithmetic_geometry_comparison : Prop :=
  ∀ (K : faltings_data) [NumberField K] (e : base_field →+* ℂ) g k
  (X : ComplexTorusAction g k (fixing_subgroup (e '' K)))
  (w : faltings_base_field K) (E : PadicPlaceEmbedding w) (r s : ℕ) (π : (localRing_1 w).toSubring), 2 ≤ r → s ≠ 0 →
    Even s → Irreducible π →
  X.torus_place_compatibility r e E.e → X.torus_embedding_condition e →
  (∃ κ ≠ 0, ∀ a, κ * theta_value_1 X.Ω (geometric_differential a) ∈ (finite_place_subring E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → period_coordinate_space (Fin g) → ℂ),
    X.IntegralThetaFamily r (s ^ 2) ((finite_place_subring E.e).toSubring.map e) ψ ∧
    ∀ σ i, galois_period_compatibility σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d →
      period_function_condition_1 X.Ω X.lattice d F →
      (∀ σ, galois_period_compatibility σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z,
        F (geometric_differential a) = e z →
        ‖E.e z‖ < 1 → F (geometric_differential a) / e (π : K) ∈ (finite_place_subring E.e).toSubring.map e

def geometric_rank_reduction (r : ℕ) : Prop := ∀ (K : faltings_data) [NumberField K] (e : base_field →+* ℂ) g k
  (X : ComplexTorusAction g k (fixing_subgroup (e '' K))) (p : ℕ) [Fact p.Prime] (ι : base_field →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.torus_place_compatibility r e ι → X.torus_embedding_condition e → ∃ κ, period_subring_compatibility r X.Ω κ ((finite_place_subring ι).toSubring.map e)

def arithmetic_geometry_condition_8 : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K) (e : base_field →+* ℂ),
  ∃ (k : ℕ) (X : ComplexTorusAction (faltings_bound A) k (fixing_subgroup (e '' K))), X.torus_embedding_condition e ∧
    (∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w) (r : ℕ), r.Prime → r ≠ E.p → padic_embedding_condition A w →
      X.torus_place_compatibility r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → period_coordinate_space (Fin (faltings_bound A)) → ℂ), s ≠ 0 → 16 ∣ s →
      (∀ i, period_function_condition_1 X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, period_function_condition_1 X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, galois_period_compatibility σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : AbelianVariety_2 K) (c : AffineRatioCover B.X (Fin m))
        (u : period_coordinate_space (Fin (faltings_bound A)) →+ integral_realization_type B (e.comp (algebraMap K base_field))),
        Isomorphic_1 A B ∧ Function.Surjective u ∧ ∀ a, c.represents_in_ratio_cover (u a).point_morphism (ψ · a)

end NumberFieldEmbeddings_1

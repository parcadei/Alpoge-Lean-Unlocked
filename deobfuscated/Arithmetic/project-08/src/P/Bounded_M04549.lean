import P.ExistsSeqLiftWithAlgebraicExtension_M12134

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 Module IntermediateField Polynomial TensorProduct KaehlerDifferential IsLocalRing

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def AnalyticGroupCoordinatesAtOne (B : Subalgebra R K) (z : K) : Prop :=
  IsFractionRing B K ∧ ∃ h : z ∈ B, (aeval (⟨z, h⟩ : B) : R[X] →ₐ[R] B).toRingHom.Etale

structure SmoothValuationAtlas (𝒜 : Set (Subalgebra R K × K)) : Prop where
  exists_chart_for_parameter_fiber : ∀ c ∈ 𝒜, AnalyticGroupCoordinatesAtOne c.1 c.2
  cover : ∀ W : ValuationSubring K, Over R W → ∃ c ∈ 𝒜, (c.1 : Set K) ⊆ W
  separated : ∀ W : ValuationSubring K, ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, (c.1 : Set K) ⊆ W → (c'.1 : Set K) ⊆ W →
    ∀ b ∈ c'.1, ∃ s ∈ c.1, W.valuation s = 1 ∧ s * b ∈ c.1

def Dominates_1 (W : ValuationSubring K) (A : Set K) : Prop := A ⊆ W ∧ ∀ f ∈ A, W.valuation f = 1 → f⁻¹ ∈ A

def IntegralMonicRelation (ψ : K) (A : Subalgebra R K) (t : K) : Prop :=
  t ∈ A ∧ ∀ a ∈ A, (∃ c : R, c ≠ 0 ∧ c • (a * ψ) ∈ A) ↔ ∃ a' ∈ A, a = t * a'

end

structure ProjectiveImageCriterion : Type 1 where
  O : Type
  F : Type
  K : Type
  [ring : CommRing O]
  [domain : IsDomain O]
  [discrete : IsDiscreteValuationRing O]
  [small : Field F]
  [fil_101 : Field K]
  [algebra₁ : Algebra O F]
  [algebra₂ : Algebra F K]
  [eq_third_coefficient : Algebra O K]
  [tower_1 : IsScalarTower O F K]
  [fraction : IsFractionRing O F]
  [perfect_field_eq : PerfectField F]
  [local_compatibility_eq : PerfectField (ResidueField O)]
  function : IsFunctionField_1 F K
  exists_curve_derivation_bound : Set (Subalgebra O K × K)
  atlas : SmoothValuationAtlas exists_curve_derivation_bound

attribute [instance] ProjectiveImageCriterion.ring ProjectiveImageCriterion.domain ProjectiveImageCriterion.discrete ProjectiveImageCriterion.small ProjectiveImageCriterion.fil_101 ProjectiveImageCriterion.algebra₁ ProjectiveImageCriterion.algebra₂
  ProjectiveImageCriterion.eq_third_coefficient ProjectiveImageCriterion.tower_1 ProjectiveImageCriterion.fraction ProjectiveImageCriterion.perfect_field_eq ProjectiveImageCriterion.local_compatibility_eq

abbrev ProjectiveImageCriterion.extended_coordinate_values (M : ProjectiveImageCriterion) : Type := ResidueField M.O

structure DifferentialMatrixModel (M : ProjectiveImageCriterion) : Type 1 where
  V : ValuationSubring M.K
  L : Type
  [field : Field L]
  [algebra : Algebra M.extended_coordinate_values L]
  ρ : V →+* L
  exists_theta_mem_mul_with_smul_identity : Function.Surjective ρ
  base : Over M.O V
  const : ∀ a, ρ ⟨_, base a⟩ = algebraMap M.extended_coordinate_values L (residue M.O a)
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : ∃ c ∈ M.exists_curve_derivation_bound, (c.1 : Set M.K) ⊆ V ∧ ∃ z : V, z.1 = c.2 ∧ Transcendental M.extended_coordinate_values (ρ z)

attribute [instance] DifferentialMatrixModel.field DifferentialMatrixModel.algebra

structure CompatibleValuedDerivations {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) (Q : ValuationSubring Γ.L) (A : Subalgebra M.O M.K) : Prop where
  base : Over M.extended_coordinate_values Q
  le : (A : Set M.K) ⊆ Γ.V
  image : Γ.ρ '' {f | f.1 ∈ A} = Q
  unit : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) = 1 → f.1⁻¹ ∈ A
  noetherian : IsNoetherianRing A
  exists_forall_of_finite_prefix : ∀ f ∈ Γ.V, ∀ a : M.O, a ≠ 0 → a • f ∈ A → f ∈ A
  normal : ∀ f, (∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → f ∈ P) → ∃ a : M.O, a ≠ 0 ∧ a • f ∈ A
  exists_chart_for_parameter_fiber : ∃ c ∈ M.exists_curve_derivation_bound, c.1 ≤ A ∧ ∀ f ∈ A, ∃ s ∈ c.1, s ≠ 0 ∧ s⁻¹ ∈ A ∧ s * f ∈ c.1

def flag_vanishing_condition {M : ProjectiveImageCriterion} (ψ : M.K) (A : Subalgebra M.O M.K) (x : M.K) : Prop :=
  ∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → ψ ∉ P → ψ * x ∈ P

structure LocalGermData {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) (ψ : M.K) : Type where
  A : ValuationSubring Γ.L → Subalgebra M.O M.K
  t : ValuationSubring Γ.L → Γ.V
  S : Finset (ValuationSubring Γ.L)
  germ : ∀ Q, Over M.extended_coordinate_values Q → CompatibleValuedDerivations Γ Q (A Q) ∧ IntegralMonicRelation ψ (A Q) (t Q).1
  divisor : local_derivation_condition_1 M.extended_coordinate_values (fun Q => Γ.ρ (t Q)) S

def dedekind_ideal_condition_5 : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [Field K]
  [Algebra R K] (B : Subalgebra R K) (z : K), AnalyticGroupCoordinatesAtOne B z →
    IsNoetherianRing B ∧ IsIntegrallyClosed B ∧ Algebra.FiniteType R B ∧ Transcendental R z

def dedekind_specialization_condition_1 : Prop := ∀ (k B L : Type) [Field k] [CommRing B] [Algebra k B] [Field L] [Algebra k L] (z : B)
  (χ : B →ₐ[k] L), (aeval z : k[X] →ₐ[k] B).toRingHom.Etale → Transcendental k (χ z) → IsFractionRing χ.range L →
    AffineDedekindModel χ.range ∧ valuation_tuple_condition k (χ z) ∧ FiniteDimensional k⟮χ z⟯ L ∧
      ∃ e, IsIdempotentElem e ∧ RingHom.ker χ = Ideal.span {e}

def PolynomialFiberCharts : Prop := ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (z : B),
  (aeval z : R[X] →ₐ[R] B).toRingHom.Etale → ∃ δ : Derivation R B B, δ z = 1 ∧ ∀ b, D R B b = δ b • D R B z

def faithfully_flat_complete_dvr_extension : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], ∃ (O' : Type)
  (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O'),
    IsAdicComplete (maximalIdeal O') O' ∧ (maximalIdeal O).map (algebraMap O O') = maximalIdeal O' ∧
      Module.FaithfullyFlat O O' ∧ ∀ (n : ℕ) (y : O'), ∃ x, y - algebraMap O O' x ∈ maximalIdeal O' ^ n

def local_algebra_condition (P : ∀ (O F : Type) [CommRing O] [IsLocalRing O] [Field F] [Algebra O F], Prop) : Prop :=
  ∀ (O F : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F], P O F

def Bounded_1 : Prop := local_algebra_condition fun O F _ _ _ _ => IsAdicComplete (maximalIdeal O) O → ∀ (E : Type) [AddCommGroup E]
  [Module F E] [Module O E] [IsScalarTower O F E] [FiniteDimensional F E] (N : Submodule O E),
  (∀ e : E, (∀ c : F, c • e ∈ N) → e = 0) → N.FG

def ideal_growth_bound : Prop := local_algebra_condition fun O F _ _ _ _ => ∀ (E ι : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] [Finite ι] (C : ι → Subalgebra O E),
  (∀ i (e : E), ∃ a : O, a ≠ 0 ∧ a • e ∈ C i) → (Pairwise fun i j => C i ⊔ C j = ⊤) →
    ∀ e : ι → E, ∃ b, ∀ i, b - e i ∈ C i

def Generate_1 : Prop := local_algebra_condition fun O F _ _ _ _ => ∀ (E : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] (C : Subalgebra O E), (∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C) → C ≠ ⊤ →
    ∃ (Ω : Type) (_ : Field Ω) (χ : E →+* Ω) (w : ValuationSubring Ω), Function.Surjective χ ∧ (∀ e ∈ C, χ e ∈ w) ∧
      ∀ a ∈ maximalIdeal O, w.valuation (χ (algebraMap O E a)) < 1

def boundedness_dedekind_hypothesis : Prop := ∀ (K L : Type) [Field K] [Field L] (V : ValuationSubring K) (ρ : V →+* L)
  (Q : ValuationSubring L), Function.Surjective ρ → (∀ f, ρ f = 0 ↔ V.valuation f.1 < 1) ∧ ∃ W ≤ V,
    ∀ f : V, (f.1 ∈ W ↔ ρ f ∈ Q) ∧ (W.valuation f.1 = 1 ↔ Q.valuation (ρ f) = 1)

def affine_dedekind_model_membership : Prop := ∀ M : ProjectiveImageCriterion, ∀ c ∈ M.exists_curve_derivation_bound, AffineDedekindModel (Algebra.adjoin M.F (c.1 : Set M.K)) ∧
  valuation_tuple_condition M.F c.2 ∧ ∀ f, f ∈ Algebra.adjoin M.F (c.1 : Set M.K) ↔ ∃ a : M.O, a ≠ 0 ∧ a • f ∈ c.1

def ideal_norm_condition_7 : Prop := ∀ M : ProjectiveImageCriterion, Nonempty (DifferentialMatrixModel M)

def DifferentialCoordinateSystem : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M), IsDiscreteValuationRing Γ.V ∧ sharp_mordell_conjecture M.extended_coordinate_values Γ.L ∧
  (∀ f, ∃ a, Γ.V.valuation f = Γ.V.valuation (algebraMap M.F M.K a)) ∧
  (∀ a, algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range) ∧ ∀ c ∈ M.exists_curve_derivation_bound, (c.1 : Set M.K) ⊆ Γ.V →
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ ∀ z : Γ.V, z.1 = c.2 → Transcendental M.extended_coordinate_values (Γ.ρ z)

def affine_dedekind_model_and_unit_lift : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M), ∀ c ∈ M.exists_curve_derivation_bound, (c.1 : Set M.K) ⊆ Γ.V →
  (∃ B : Subalgebra M.extended_coordinate_values Γ.L, (B : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ c.1} ∧ AffineDedekindModel B) ∧ ∃ u : Γ.V, u.1 ∈ c.1 ∧
    Γ.ρ u = 1 ∧ ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f = 0 → ∃ a ∈ maximalIdeal M.O, ∃ b ∈ c.1, u.1 * f.1 = a • b

def exists_compatible_valued_derivations : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) (Q : ValuationSubring Γ.L), Over M.extended_coordinate_values Q → ∃ A, CompatibleValuedDerivations Γ Q A

def dedekind_height_condition_12 : Prop := ∀ (M : ProjectiveImageCriterion) (Γ Γ' : DifferentialMatrixModel M) Q Q' A A', CompatibleValuedDerivations Γ Q A → CompatibleValuedDerivations Γ' Q' A' →
  (∀ W, Dominates_1 W (A : Set M.K) → Dominates_1 W (A' : Set M.K) → A = A') ∧ (A = A' → Γ.V = Γ'.V)

def plane_point_data : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) Q A (ψ : M.K), CompatibleValuedDerivations Γ Q A → Transcendental M.F ψ →
  (∃ t, IntegralMonicRelation ψ A t) ∧ ∀ t, IntegralMonicRelation ψ A t → Γ.V.valuation t = 1 ∧
    (∀ m, ∀ f ∈ Γ.V, f ∈ bounded_degree_values M.F ψ m → t ^ m * f ∈ A) ∧ ∀ W : ValuationSubring M.K, (A : Set M.K) ⊆ W →
      W.valuation t < 1 → (∀ a ∈ maximalIdeal M.O, W.valuation (algebraMap M.O M.K a) < 1) → Dominates_1 W (A : Set M.K)

def differential_model_condition (P : ∀ (M : ProjectiveImageCriterion) (ι : Type) [Fintype ι] (Γ : ι → DifferentialMatrixModel M) (_ : ∀ i, ValuationSubring (Γ i).L)
    (_ : ι → Subalgebra M.O M.K) (_ : M.K), Prop) : Prop := ∀ (M : ProjectiveImageCriterion) (ι : Type) [Fintype ι] (Γ : ι → DifferentialMatrixModel M) Q A ψ,
  (∀ i, CompatibleValuedDerivations (Γ i) (Q i) (A i)) → Function.Injective A → Transcendental M.F ψ → P M ι Γ Q A ψ

def ValuedEmbeddingAgreement : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) Q A (ψ : M.K), CompatibleValuedDerivations Γ Q A → Transcendental M.F ψ →
  (∀ b ∈ exists_seq_lift_with_algebraic_extension M.F ψ⁻¹, ∃ c : M.O, c ≠ 0 ∧ ∃ a ∈ A, flag_vanishing_condition ψ A (c • b - a)) ∧
    ∀ (a : M.K) (c : M.O) (y : M.F), c ≠ 0 → c • a ∈ A → ∃ b ∈ exists_seq_lift_with_algebraic_extension M.F ψ⁻¹, flag_vanishing_condition ψ A (b - a) ∧
      ∀ P : ValuationSubring M.K, Over M.F P → ¬ (A : Set M.K) ⊆ P → ψ ∉ P → ψ * (b - algebraMap M.F M.K y) ∈ P

def arithmetic_chart_valuation_condition : Prop := ∀ (M : ProjectiveImageCriterion) (Γ Γ' : DifferentialMatrixModel M) Q Q' A A' (ψ : M.K) (Ω : Type) [Field Ω] (χ : exists_seq_lift_with_algebraic_extension M.F ψ⁻¹ →+* Ω)
  (w : ValuationSubring Ω), CompatibleValuedDerivations Γ Q A → CompatibleValuedDerivations Γ' Q' A' → Transcendental M.F ψ → Function.Surjective χ →
  (∀ b, b.1 = ψ⁻¹ → χ b = 0) → (∀ b, ∀ a ∈ maximalIdeal M.O, b.1 = algebraMap M.O M.K a → w.valuation (χ b) < 1) →
  (∀ b, ∀ a ∈ A, flag_vanishing_condition ψ A (b.1 - a) → χ b ∈ w) → (∀ b, ∀ a ∈ A', flag_vanishing_condition ψ A' (b.1 - a) → χ b ∈ w) → A = A'

def simultaneous_flag_approximation : Prop := differential_model_condition fun M ι _ _ _ A ψ => ∀ a : ι → M.K, (∀ i, ∃ c : M.O, c ≠ 0 ∧ c • a i ∈ A i) →
  ∃ b ∈ exists_seq_lift_with_algebraic_extension M.F ψ⁻¹, ∀ i, ∃ a' ∈ A i, flag_vanishing_condition ψ (A i) (b - a i - a')

def SubspaceDegree : Prop := differential_model_condition fun M _ _ Γ Q A ψ => ∀ t : ∀ i, (Γ i).V, (∀ i, IntegralMonicRelation ψ (A i) (t i).1) →
  ∑ i, finrank_quotient_eq_index M.extended_coordinate_values (Q i) ((Γ i).ρ (t i)) ≤ finrank M.F⟮ψ⟯ M.K

def submodule_fg_of_finite_dimensional_containment : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) (E : Submodule M.F M.K) (N : Submodule M.O M.K),
  FiniteDimensional M.F E → (∀ f ∈ N, f ∈ E ∧ f ∈ Γ.V) → N.FG

def exists_image_submodule_same_finrank : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) (E : Submodule M.F M.K), FiniteDimensional M.F E →
  ∃ E' : Submodule M.extended_coordinate_values Γ.L, (E' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ E} ∧ finrank M.extended_coordinate_values E' = finrank M.F E

def dedekind_ideal_condition : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) (ψ : M.K), Transcendental M.F ψ → Nonempty (LocalGermData Γ ψ)

def dedekind_prime_condition_1 : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) (ψ : M.K) (Z : LocalGermData Γ ψ), Transcendental M.F ψ →
  ∑ Q ∈ Z.S, finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ (Z.t Q)) = finrank M.F⟮ψ⟯ M.K ∧
    ∀ m, ∀ f : Γ.V, f.1 ∈ bounded_degree_values M.F ψ m → Γ.ρ f ∈ exists_tangent_submodule M.extended_coordinate_values (fun Q => Γ.ρ (Z.t Q)) m

def differential_matrix_model_space_eq : Prop := ∀ (M : ProjectiveImageCriterion) (Γ Γ' : DifferentialMatrixModel M), Γ.V = Γ'.V

def torus_place_compatibility : Prop := local_algebra_condition fun O F _ _ _ _ => ∀ h : O[X], h.Monic → Irreducible (h.map (residue O)) →
  Irreducible (h.map (algebraMap O F)) ∧ ∃ (_ : IsDomain (AdjoinRoot h)) (_ : IsDiscreteValuationRing (AdjoinRoot h)),
    (maximalIdeal O).map (AdjoinRoot.of h) = maximalIdeal (AdjoinRoot h) ∧
      (PerfectField (ResidueField O) → PerfectField (ResidueField (AdjoinRoot h)))

def dedekind_factorization_condition_2 : Prop := ∀ (R K K' : Type) [CommRing R] [Field K] [Algebra R K] [Field K'] (h : R[X])
  [Algebra (AdjoinRoot h) K'] (i : AdjoinRoot (h.map (algebraMap R K)) ≃+* K') (𝒜 : Set (Subalgebra R K × K)), h.Monic →
  (∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a))) →
  algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _) → SmoothValuationAtlas 𝒜 → SmoothValuationAtlas ((fun c : Subalgebra R K × K =>
    (Algebra.adjoin (AdjoinRoot h) ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2))) '' 𝒜)

def has_prime_decomposition_1 : Prop := ∀ (M : ProjectiveImageCriterion) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) → ∃ (M' : ProjectiveImageCriterion)
  (e : AdjoinRoot h ≃+* M'.O) (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K),
    (∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) = i (AdjoinRoot.of _ (algebraMap M.O M.K a))) ∧
    algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _) ∧ ∀ c ∈ M.exists_curve_derivation_bound,
      (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2)) ∈ M'.exists_curve_derivation_bound

def dedekind_norm_condition : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) →
  ∃ (K' : Type) (_ : Field K') (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* K'), ∀ W W' : ValuationSubring K',
    (∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) → (∀ f, i (AdjoinRoot.of _ f) ∈ W' ↔ f ∈ Γ.V) → W = W'

def differential_model_is_function_field : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M), IsFunctionField_1 M.extended_coordinate_values Γ.L

def ideal_bound_condition_2 : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) (z : Γ.V), ∀ c ∈ M.exists_curve_derivation_bound, (c.1 : Set M.K) ⊆ Γ.V → z.1 = c.2 →
  ∃ δ : Derivation M.F M.K M.K, δ z.1 = 1 ∧ (∀ f, D M.F M.K f = δ f • D M.F M.K z.1) ∧
    (∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P) ∧ D M.extended_coordinate_values Γ.L (Γ.ρ z) ≠ 0 ∧
      ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧ D M.extended_coordinate_values Γ.L (Γ.ρ f) = Γ.ρ f' • D M.extended_coordinate_values Γ.L (Γ.ρ z)

def differential_bounds_under_reduction : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) (s z : Γ.V),
  s.1 • D M.F M.K z.1 ∈ joint_arithmetic_bounds M.F M.K → Γ.ρ s • D M.extended_coordinate_values Γ.L (Γ.ρ z) ∈ joint_arithmetic_bounds M.extended_coordinate_values Γ.L

def number_ring_ideal_condition_1 : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) g g', rational_bivariate_degree_condition M.F M.K g → rational_bivariate_degree_condition M.extended_coordinate_values Γ.L g' → g ≤ g'

def weighted_witt_matrix_condition : Prop := ∀ (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) g, rational_bivariate_degree_condition M.F M.K g → rational_bivariate_degree_condition M.extended_coordinate_values Γ.L g ∧
  ∃ φ : Γ.V, Transcendental M.extended_coordinate_values (Γ.ρ φ) ∧ finrank M.extended_coordinate_values⟮Γ.ρ φ⟯ Γ.L = finrank M.F⟮φ.1⟯ M.K

def valuation_subring_mem_iff_finite_place_le_one : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (a : F),
    a ∈ (l.valuation F).valuationSubring ↔ NumberField.FinitePlace.mk l a ≤ 1

def LocalPolynomialReduction : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (w : NumberField.FinitePlace F)
  (O : ValuationSubring F) (𝒜 : Set (Subalgebra O K × K)) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (IsDiscreteValuationRing O ∧ Finite (ResidueField O)) ∧ (SmoothValuationAtlas 𝒜 → rational_bivariate_degree_condition F K g → residue_specialization_preserving_finrank K g w.1)

def dedekind_number_field_condition_11 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (w : NumberField.FinitePlace F) (O : ValuationSubring F) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) → rational_bivariate_degree_condition F K g →
  residue_specialization_preserving_finrank K g w.1 → ∃ φ : K, Transcendental F φ ∧ ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth O (exists_seq_lift_with_algebraic_extension O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

end w_arith.SmoothCurve_1

import P.ExistsRingMapsWithNilpotentImages_M75305

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology Metric
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding IC ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 complex_coordinate_bound difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization eval_valuation_subring_compatibility bounded_weighted_family_estimate rename_option_variables preserves_tagged_data)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily HomogeneousConePresentation conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
variable (D : IsHypersurfacePresentation)
def Eqv (κ : ℝ) (y y' : complex_coordinate_condition D.n ℝ) : Prop := ∀ x, x ⬝ᵥ D.exists_exponential_summability y' *ᵥ x ≤ κ * (x ⬝ᵥ D.exists_exponential_summability y *ᵥ x) ∧ x ⬝ᵥ D.exists_exponential_summability y *ᵥ x ≤ κ * (x ⬝ᵥ D.exists_exponential_summability y' *ᵥ x)
def root_coordinate_condition (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) : Prop := D.SmallRangeSequence U y ∧ ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.subobject_of_weighted_submodule y
def projective_point_field_condition (y : complex_coordinate_condition D.n ℝ) (Y : ℝ) : Prop := ∃ (U : RootCorootAxioms D.n) (X : ℕ), U ≠ ⊥ ∧ D.ultrafilter_bounded U y ∧ U ≤ D.subobject_of_weighted_submodule y ∧ D.subalgebra_compatibility U X ∧ (X : ℝ) ≤ Y
def TwoPointTestFunction (β : ℂ → complex_coordinate_condition D.n ℝ) (b : complex_coordinate_condition D.n ℝ) : Prop := b ∈ D.X ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def plane_map_condition (β : ℂ → complex_coordinate_condition D.n ℝ) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ‖arithmeticAction_1 γ (β (y * I))‖ ≤ B
structure IntegralFieldRealization (g : TranslatedThresholdFamily) where
  pt : Bool → invariant_forms_submodule g → complex_coordinate_condition D.n ℝ
  ρ : Bool → GermExpressionBound g →* D.norm_kronecker_eq_mul 3
  mem : ∀ j, ∀ v ∈ g.X, pt j v ∈ D.X ∧ ∀ γ, pt j (act_on_analytic_coordinates γ v) = arithmeticAction_1 (ρ j γ).1 (pt j v)
  ana_103 : ∀ j, AnalyticOnNhd ℂ (fun v => D.co D.y₀ (pt j v)) g.X
variable {D} {g : TranslatedThresholdFamily}
def bounded_orbit_condition {d e : Type} (X : ℝ) (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)) : Prop :=
  ∀ w, ∃ T : Finset (EquivariantFiltrationFamily g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧ ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, exists_rational_matrix_polynomials γ q ∈ T
def PolynomialIdentityWitness {d e : Type} [Fintype e] (S : Set (conjugate_point_condition g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → EquivariantFiltrationFamily g e) : Prop :=
  AnalyticOnNhd ℂ β matrix_point_compatibility ∧ ∀ u ∈ matrix_point_compatibility, (difference_eq_sum_self_pairings r y u, β u) ∈ S
def conjugate_point_bound {d e : Type} (R : IntegralFieldRealization D g) (c₀ : ℕ) (X : ℝ) (S : Set (conjugate_point_condition g d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, complex_coordinate_bound Z p.1 →
  (∃ N, D.BoundedCoefficientFamily (R.pt false p.2.1) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧ ∃ γ ∈ D.norm_kronecker_eq_mul 3, ‖arithmeticAction_1 γ (R.pt false p.2.1)‖ ≤ Real.exp ((X + Z) ^ c₀)
structure PairedOrbitFiltration {d e : Type} [Fintype e] (R : IntegralFieldRealization D g) (h : MvPolynomial (Option d) ℂ) (S : Set (conjugate_point_condition g (Option d) e))
    (Γ : Subgroup (GermExpressionBound g)) (X r : ℝ) (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → EquivariantFiltrationFamily g e) (eve_101 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ matrix_point_compatibility, eval (difference_eq_sum_self_pairings r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  exists_integral_commutator_expansion : ∀ i, PolynomialIdentityWitness S r y (β i)
  all : ∀ β', PolynomialIdentityWitness S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ matrix_point_compatibility, β' u = exists_rational_matrix_polynomials γ (β i u)
  intertwining_operator_comparison : ∀ u ∈ matrix_point_compatibility, ∀ q, (difference_eq_sum_self_pairings r y u, q) ∈ S → ∃ β', PolynomialIdentityWitness S r y β' ∧ β' u = q
  eve_101 : ∀ i, 0 < eve_101 i ∧ (eve_101 i : ℝ) ≤ X ∧ ∀ u ∈ matrix_point_compatibility, β i (u + eve_101 i) = exists_rational_matrix_polynomials (T i).1 (β i u)
  exists_universal_support_polynomial : ∀ i j, IsNilpotent ((R.ρ j (T i)).1.1 - 1)
  lim : ∀ i j, R.ρ j (T i) = 1 → ∃ b, TwoPointTestFunction D (fun u => R.pt j (β i u).1) b
  polynomial_filtration_condition_holds : ∀ i j, plane_map_condition D (fun u => R.pt j (β i u).1) → R.ρ j (T i) = 1
def lam (R : IntegralFieldRealization D g) (l : ℕ) (v v' : transform_compatible D.n (ZMod l)) (κ : D.norm_kronecker_eq_mul 3) (T γ : GermExpressionBound g) : Bool → Prop
  | true => pow_100 l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1 * v = v' * pow_100 l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1
  | false => Commute (pow_100 l (R.ρ false (γ * T * γ⁻¹)).1.1) v
def intermediate_field_polynomial_condition_15 : Prop := ∀ (D : IsHypersurfacePresentation) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (conjugate_point_condition g (Option d) e)) (Γ : Subgroup (GermExpressionBound g)), 2 ≤ X → Pol_100 X h →
  MvPolynomial.X none ∣ h → InvariantPrincipalOpenData (complexify_polynomial_1 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, ConjugatePeriodLattice 4 (R.ρ j γ).1.1 1) → bounded_orbit_condition X S Γ →
  conjugate_point_bound R c₀ X S → ∃ r y n β eve_101 T, PairedOrbitFiltration R (complexify_polynomial_1 h) S Γ X r y n β eve_101 T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.norm_kronecker_eq_mul 3), root_coordinate_condition D U (R.pt false s.2.1) → D.HomogeneousMetricData U N v → (N : ℝ) ≤ Real.exp X →
      projective_point_field_condition D (R.pt false s.2.1) (X ^ c) ∨ ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∀ i v',
          ((∃ b, TwoPointTestFunction D (fun u => R.pt false (β i u).1) b ∧ TwoPointTestFunction D (fun u => R.pt true (β i u).1) (arithmeticAction_1 (κ i).1 b)) →
            R.pt true s.2.1 ≠ arithmeticAction_1 (κ i).1 (R.pt false s.2.1) → IsFractionFieldImage K c fun γ : Γ => lam R l (pow_100 l v) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → IsFractionFieldImage K c fun γ : Γ => lam R l (pow_100 l v) v' (κ i) (T i) γ false)

variable (C : D.LevelIndexedCoordinateFamily) {m n : ℕ}
structure PairedCoordinateIndices (m : ℕ) where
  (z ζ : Fin m)
  χ : Bool → Fin m
  u : Bool → Fin (C.r 3) → Fin m
  ρ : Fin (C.r 3) → Fin m
  μ : Finset (Fin (C.r 3)) → Fin m
  c₀ : Fin (C.r 3)
  t : Bool
variable {C} (I : PairedCoordinateIndices C m)
def Is {F : Type} [CommRing F] (X : ℕ) (ξ : Fin m → F) : Prop :=
  (∃ T ∈ C.𝒯 3, ∃ A ≤ X, (I.t → A = 0) ∧ ∀ j, ξ (I.χ j) * ∏ c ∈ T, ξ (I.u j c) = ξ I.z ^ A) ∧
  (I.t → (∃ c, ξ I.z = ξ (I.u false c) - ξ (I.u true c)) ∧ ∀ c, ξ (I.u false c) - ξ (I.u true c) = ξ I.z * ξ (I.ρ c)) ∧
  (¬ I.t → ∀ T ∈ C.𝒯 3, ∏ c ∈ T, ξ (I.u false c) = ξ I.z * ξ (I.μ T))
def EtaleSolution (ζ : ℂ) (x : Bool → complex_coordinate_condition D.n ℝ) (ξ : Fin m → ℂ) : Prop := ξ I.ζ = ζ ∧
  ∀ j, x j ∈ D.X ∧ C.θ 3 (x j) I.c₀ ≠ 0 ∧ ∀ c, ξ (I.u j c) = exists_intermediate_field_with_indep_generators (C.θ 3) I.c₀ (x j) c
section
variable {ζ : ℂ} {m₀ l Y : ℕ} (Λ : iterated_ratio_closure C ζ m₀ l Y) (v v' : transform_compatible D.n (ZMod l)) {F : Type} [Field F]
abbrev iterated_ratio_closure.A := Fin m₀ × Fin Λ.k
def Bou_100 (U : Bool → Λ.A → F) (O : ValuationSubring F) (g : Λ.G) : Prop := ∀ a, O.valuation (U false a - Λ.exists_ring_maps_with_nilpotent_images g (U true) a) < 1
def FilteredCoefficientConditions (g : Λ.G) : Prop := ∃ E, ¬ l ∣ E ∧ Commute (Λ.red g ^ E) v
def valuation_coordinate_comparison {A : Type} (ξ : Fin m → F) (U U' : A → F) (O : ValuationSubring F) : Prop := ∀ P Q : MvPolynomial (Fin m ⊕ A) ℤ,
  (aeval (Sum.elim ξ U) P = 0 ↔ aeval (Sum.elim ξ U') P = 0) ∧ (aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q ∈ O →
    O.valuation (aeval (Sum.elim ξ U') P / aeval (Sum.elim ξ U') Q - aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q) < 1)
def int_102 (ξ : Fin m → F) (U : Bool → Λ.A → F) (O : ValuationSubring F) : Bool → Prop
  | true => ∃ g, Bou_100 Λ U O g ∧ Λ.red g * v = v' * Λ.red g
  | false => ∀ g, valuation_coordinate_comparison ξ (U false) (Λ.exists_ring_maps_with_nilpotent_images g (U false)) O → FilteredCoefficientConditions Λ v g
structure PlaneCurveParametrizationData (L : Type) [Field L] where
  U : Bool → Λ.A → L
  j : L →+* ℂ
  x : Bool → complex_coordinate_condition D.n ℝ
variable {Λ} {L : Type} [Field L] [CharZero L]
def PlaneCurveParametrizationData.witt_lift_compatibility_1 (G : PlaneCurveParametrizationData Λ L) (φ : L → ℂ) (x : Bool → complex_coordinate_condition D.n ℝ) : Prop := ∀ j a, φ (G.U j a) = Λ.U I.c₀ (x j) a
def PlaneCurveParametrizationData.AffineRelationSystem (G : PlaneCurveParametrizationData Λ L) (ξ : Fin m → L) : Prop := EtaleSolution I ζ G.x (fun i => G.j (ξ i)) ∧ G.witt_lift_compatibility_1 I G.j G.x
def PlaneCurveParametrizationData.K (G : PlaneCurveParametrizationData Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (matrix_submodule T) L :=
  IntermediateField.adjoin (matrix_submodule T) (Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true))
variable (Λ)
def intertwining_condition (P : ℕ) (x : Bool → complex_coordinate_condition D.n ℝ) (S : Fin m → ℂ) (w : ValuationSubring ℂ) : Bool → Prop
  | true => ∀ g, Bou_100 Λ (fun j => Λ.U I.c₀ (x j)) w g → Λ.red g * v = v' * Λ.red g
  | false => ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (ξ : Fin m → L) (G : PlaneCurveParametrizationData Λ L) (ev : IC (Set.range ξ) →+* ℂ),
      G.AffineRelationSystem I ξ → G.witt_lift_compatibility_1 I (val ev) x → (∀ i, val ev (ξ i) = S i) →
      (∀ f : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) → ∃ s : Finset (IC (Set.range ξ)),
        ∀ (τ : L ≃+* L) g, (∀ i, τ (ξ i) = ξ i) → (∀ a ∈ s, w.valuation (val ev (τ a - a)) < 1) →
          (∀ a, τ (G.U false a) = Λ.exists_ring_maps_with_nilpotent_images g (G.U false) a) → FilteredCoefficientConditions Λ v g
structure ModularDivisibilityData (ζ : ℂ) (x : Bool → complex_coordinate_condition D.n ℝ) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : divisor_section_space_1 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ProjectiveImageCriterion S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding Q X (2 ^ X) ∧ T 0 = ξ I.z * aeval ξ Q
  loc : EtaleSolution I ζ x S
  ty : Is I X ξ
end
def graded_analytic_condition (C : D.LevelIndexedCoordinateFamily) : Prop := ∃ c : ℕ, ∀ y k η, C.GeneratedFunctionAlgebra k y → C.arithmetic_point_condition k y η →
  ∃ N, D.BoundedCoefficientFamily y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def CanonicalHeights_1 : Prop := universal_derivation_condition fun D C ζ => ∀ m n, graded_analytic_condition C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : PairedCoordinateIndices C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), ModularDivisibilityData I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  root_coordinate_condition D U (x false) → D.HomogeneousMetricData U N₀ v → N₀ ≤ 2 ^ X →
  projective_point_field_condition D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (ScaleDominates : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < ScaleDominates ∧ ScaleDominates ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : iterated_ratio_closure C ζ m₀ l Y), l.Prime → ¬ l ∣ ScaleDominates → 2 ≤ Y →
    ∃ (G : PlaneCurveParametrizationData Λ L) (eval_sum_eq_zero_map : divisor_section_space_1 T →+* ℂ) (O : ValuationSubring L), ModularDivisibilityData I ζ x S X Z T ξ eval_sum_eq_zero_map N ∧ G.AffineRelationSystem I ξ ∧ G.witt_lift_compatibility_1 I (val eval_sum_eq_zero_map) x ∧
      FilteredValuationUnit T (G.K T ξ) (T 0 * aeval T J) ∧ SiegelGeometry.scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[matrix_submodule T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, Bou_100 Λ G.U (SiegelGeometry.weighted_degree_sequence_condition.exi_101 O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[matrix_submodule T] L), B.card * K ≤ c * Module.finrank (matrix_submodule T) (G.K T ξ) ∧ IsSaturated_1 O B ∧
        ∀ σ : L ≃ₐ[matrix_submodule T] L, O.valuation (σ (ξ I.z)) < 1 → int_102 Λ (pow_100 l v) v' ξ G.U (SiegelGeometry.weighted_degree_sequence_condition.exi_101 O σ) I.t → exists_residue_specialization (G.K T ξ) σ ∈ B
def padic_coordinate_condition (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → complex_coordinate_condition D.n ℝ) {k : Equ_100} (y : Fin m → k) (v : transform_compatible D.n ℤ) (𝒬 : Finset ℕ)
    (w : ℕ → ValuationSubring k) : Prop :=
  (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧ (w p).valuation (y I.z) < 1) ∧
  ∀ l Y (Λ : iterated_ratio_closure C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ (N₁ : ℕ) (v' : _), 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ p ∈ 𝒬, ¬ p ∣ N₁ →
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w p → intertwining_condition I Λ (pow_100 l v) v' P x (fun i => y i) O I.t
def polynomial_method_condition : Prop := universal_derivation_condition fun D C ζ => ∀ m₀ m c₁, graded_analytic_condition C → root_of_unity_condition C ζ m₀ → ∃ c : ℕ, ∀ (I : PairedCoordinateIndices C m) x (k : Equ_100) [NumberField k]
  (y : Fin m → k) U (N P : ℕ) v 𝒬 w, EtaleSolution I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → root_coordinate_condition D U (x false) → D.HomogeneousMetricData U N v →
  2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P → padic_coordinate_condition I ζ m₀ c₁ P x y v 𝒬 w →
  projective_point_field_condition D (x false) (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
end finite_scale_index.H

import P.GradedWittAction_M80413
import P.RationalAdjointSpan_M57200
import P.EventualLinearChangeHeightCriterion_M46262
import P.LieRepresentationOfAdjointGeneration_M57436

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology Metric
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding IC polynomial_valuation_bound_3)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.N (EvenAutomorphicFunctionConditions GeneratedFunctionAlgebra)
open scoped IntermediateField

abbrev pow_100 {n : ℕ} (l : ℕ) (A : transform_compatible n ℤ) : transform_compatible n (ZMod l) := A.map Int.cast
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily)
def complex_valuation_condition (ζ : ℂ) : Prop := IsIntegral ℤ ζ ∧ C.ζ 3 ∈ ℚ⟮ζ⟯
structure iterated_ratio_closure (ζ : ℂ) (m l Y : ℕ) where
  k : ℕ
  j : ℕ
  G : Subgroup (Equiv.Perm (Fin k))
  red : G →* transform_compatible D.n (ZMod l)
  ι : D.norm_kronecker_eq_mul 3 →* G
  b : complex_coordinate_condition D.n ℝ → Fin m × Fin k → ℂ
  card : k ≤ Y ∧ Nat.card G ≤ Y
  integral_of_derivation_valuation_bounds : ∀ a, (fun x => b x a) ∈ D.affine_pullback_mem
  norm_kronecker_eq_mul : ∀ γ, red (ι γ) = pow_100 l γ.1.1
  eventually_analytic_orbit_relation : ∀ γ, ∀ x ∈ D.X, ∀ a ω i,
    b (arithmeticAction_1 γ.1 x) (a, (ι γ).1 ω) * C.θ 3 x i ^ j = b x (a, ω) * C.θ 3 (arithmeticAction_1 γ.1 x) i ^ j
  exists_independent_descent : ∀ σ x x' u, σ ζ = ζ → C.GaloisLevelCompatibility σ x x' u → ∃ g : G, red g = pow_100 l (u l) ∧ ∀ i a ω,
    σ (b x (a, ω) / C.θ 3 x i ^ j) = b x' (a, g.1 ω) / C.θ 3 x' i ^ j
  small : ∀ i, ∃ p, polynomial_valuation_bound_3 p Y ∧ ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (eval_int_mv_polynomial (exists_intermediate_field_with_indep_generators (C.θ 3) i x)) (b x a / C.θ 3 x i ^ j) = 0
  sep : ∀ x ∈ D.X, ∀ ω ω', (∀ a, b x (a, ω) = b x (a, ω')) → ω = ω'
variable {C}
def iterated_ratio_closure.U {ζ m l Y} (Λ : iterated_ratio_closure C ζ m l Y) (c₀ : Fin (C.r 3)) (x : complex_coordinate_condition D.n ℝ) (a : Fin m × Fin Λ.k) : ℂ := Λ.b x a / C.θ 3 x c₀ ^ Λ.j
def iterated_ratio_closure.exists_ring_maps_with_nilpotent_images {ζ m l Y} (Λ : iterated_ratio_closure C ζ m l Y) {F : Type} (g : Λ.G) (U : Fin m × Fin Λ.k → F) (a : Fin m × Fin Λ.k) : F := U (a.1, g.1 a.2)
variable (C)
def root_of_unity_condition (ζ : ℂ) (m : ℕ) : Prop := ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ l : ℕ, l.Prime ∧ Z < l ∧ l ≤ Z ^ c ∧ ¬ l ∣ N ∧ Nonempty (iterated_ratio_closure C ζ m l (Z ^ c))
def even_theta_root_of_unity_witnesses (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ ζ m, complex_valuation_condition (S.C D) ζ ∧ root_of_unity_condition (S.C D) ζ m

def number_field_valuation_hypothesis_19 : Prop := ∀ (P ι κ : Type) [Fintype ι] [Fintype κ] (e : ι → P → ℂ) (f : κ → P → ℂ) (r : ι → ℂ) (s : κ → ℂ),
  (∀ p, (∀ i, IsAlgebraic ℚ (e i p)) ∧ (∀ i, IsAlgebraic ℚ (f i p)) ∧ (∑ i, r i * e i p) * (∑ i, s i * f i p) ≠ 0 ∧
    IsAlgebraic ℚ ((∑ i, r i * e i p) * ∑ i, s i * f i p)) →
  (∀ (a : ι → ℂ) (b : κ → ℂ), (∀ i, IsAlgebraic ℚ (a i)) → (∀ i, IsAlgebraic ℚ (b i)) →
    (∀ p, (∑ i, a i * e i p) * ∑ i, b i * f i p = 0) → a = 0 ∨ b = 0) → ∀ i j, IsAlgebraic ℚ (r i * s j)
def even_theta_compatibility : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (φ : κ → MvPowerSeries (Fin n) ℂ),
  (∀ i, IsAlgebraic (MvPolynomial (Fin n) ℂ) (φ i)) → ∃ c : ℕ, ∀ P : MvPolynomial κ ℂ,
    ((c * P.totalDegree : ℕ) : ℕ∞) < (aeval φ P).order → aeval φ P = 0
def exists_bounded_conjugate_cocharacter (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (a : ℂ) : transform_compatible D.n ℂ := a • D.exi_101 y + a⁻¹ • D.pm y + (1 - D.exi_101 y - D.pm y)
def rational_box_arithmetic_condition : Prop := ∀ (D : IsHypersurfacePresentation) y, D.complex_matrix_function_condition y → ∃ (K : Equ_100) (s : List (ℂ ≃+* ℂ)), FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
  (∀ i j, D.exi_101 y i j ∈ K ∧ D.pm y i j ∈ K) ∧ (∀ τ : K ≃ₐ[ℚ] K, ∃! i : Fin s.length, ∀ a : K, s.get i a = τ a) ∧
  (∀ (σ : ℂ ≃+* ℂ) a b, Commute ((exists_bounded_conjugate_cocharacter D y a).map σ) (exists_bounded_conjugate_cocharacter D y b)) ∧
  ∀ a ∈ K, a ≠ 0 → ∃ g, D.OrderedFamilyIso D g ∧ aeval_preserves_congruence D g y = y ∧ g.map Rat.cast = (s.map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ).prod
def bounded_hypersurface_condition_2 : Prop := ∀ (D : IsHypersurfacePresentation), ∀ y ∈ D.X, (∀ i j, IsAlgebraic ℚ (D.exi_101 y i j)) → ∃ (N₀ : ℕ) (Δ : Finset (D.norm_kronecker_eq_mul 3)), 0 < N₀ ∧
  ∀ (O : ValuationSubring ℂ) (w : transform_compatible D.n ℤ), O.valuation (N₀ : ℂ) = 1 → O.valuation (w.det : ℂ) = 1 →
    (∀ a i j, O.valuation ((w * ad D.L ℤ a - ad D.L ℤ (w *ᵥ a) * w) i j : ℂ) < 1) →
    (∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0) → ∀ i, O.valuation ((w *ᵥ a - a) i : ℂ) < 1) →
    (∀ δ ∈ Δ, ∀ (σ : ℂ ≃+* ℂ) i j, O.valuation (((1 - (D.exi_101 (arithmeticAction_1 δ.1 y)).map σ) * w.map (Int.cast : ℤ → ℂ) *
      (D.exi_101 (arithmeticAction_1 δ.1 y)).map σ : transform_compatible D.n ℂ) i j) < 1) → ∀ i j, O.valuation ((w - 1) i j : ℂ) < 1
def arithmetic_polynomial_hypothesis_2 : Prop := Lie.bounded_convex_lie_chart_laws → Lie.matrix_extension_property → N.analytic_matrix_condition_17 → N.zilber_pink_height_bound_13 → polynomial_vanishing_transfer_1 → bounded_hypersurface_condition_2
def matrix_descent_of_integrality : Prop := holds_after_finite_extension.differential_continuity_condition_36 → holds_after_finite_extension.uniform_valuative_condition → holds_after_finite_extension.analytic_regularity_3 → F.exists_dvd_of_box_dimension → galois_level_hom_compatibility → special_locus_height_condition → number_field_valuation_hypothesis_19 → matrix_descent_1
def valuation_condition_2 : Prop := F.CanonicalHeights_1 → F.polynomial_continuity_condition_4 → F.exists_dvd_of_box_dimension → holds_after_finite_extension.differential_continuity_condition_36 → holds_after_finite_extension.uniform_valuative_condition → holds_after_finite_extension.analytic_regularity_3 → analytic_on_complex_ball.analytic_matrix_hypothesis → analytic_on_complex_ball.smooth_continuity_condition_2 → unlikely_intersection_height_bound_3 → galois_level_hom_compatibility → matrix_descent_1 → large_prime_divisor_of_bounded_eval → rational_box_arithmetic_condition → bounded_hypersurface_condition_2 → even_theta_compatibility →
  N.intermediate_field_elimination_condition_1 → N.analytic_matrix_criterion_2 → ∀ S, even_theta_root_of_unity_witnesses S

def eval_zero_set_volume_zero : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, finite_place_sum T (x i) Y (2 ^ Y)) →
  Module.finrank (matrix_submodule T) (IntermediateField.adjoin (matrix_submodule T) (Set.range x)) ≤ Y → (∀ φ : divisor_section_space_1 T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ 𝔪 : Ideal (mem_valuation_subring_of_over T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : mem_valuation_subring_of_over T) ∈ 𝔪
def local_number_field_condition_1 : Prop := ∀ (σ L F : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] [Field F] (T : σ → L)
  (E : IntermediateField (matrix_submodule T) L) (φ ψ : mem_valuation_subring_of_over T →+* F), IsTranscendenceBasis ℚ T → (∀ a : mem_valuation_subring_of_over T, (a : L) ∈ E → φ a = ψ a) →
    ∃ ρ : L ≃ₐ[matrix_submodule T] L, (∀ a ∈ E, ρ a = a) ∧ ∀ a ∈ mem_valuation_subring_of_over T, val φ (ρ a) = val ψ a
def mem_and_fixed_by_compatible_automorphisms {σ L : Type} [Field L] [CharZero L] (T : σ → L) (V : ValuationSubring L) (a : L) : Prop :=
  ∀ O, EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O → a ∈ O ∧ ∀ g : L ≃ₐ[matrix_submodule T] L, GeneratedFunctionAlgebra (eval_int_mv_polynomial T) O g → g a = a
def arithmetic_valuation_condition_7 : Prop := finite_scale_index.N.box_parametrization_principle fun σ L _ _ _ T => ∀ (V : ValuationSubring L) (g : L ≃ₐ[matrix_submodule T] L) η (Q : Polynomial (MvPolynomial σ ℤ))
  (ν : σ →₀ ℕ), (∀ i, T i ∈ V) → GeneratedFunctionAlgebra (eval_int_mv_polynomial T) V g → mem_and_fixed_by_compatible_automorphisms T V η → Q.eval₂ (eval_int_mv_polynomial T) (g η - η) = 0 → ν.degree = (Q.coeff 0).totalDegree →
    V.valuation (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : L) < 1
def field_valuation_comparison : Prop := finite_scale_index.N.box_parametrization_principle fun _ L _ _ _ T => ∀ i₀ (V : ValuationSubring L) (φ : L) (A : ℕ), (∀ i, T i ∈ V) → φ ≠ 0 →
  V.valuation (A.factorial : L) = 1 → mem_and_fixed_by_compatible_automorphisms T V φ → (∀ O, EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O → T i₀ ^ A / φ ∈ O) →
    ∃ a ≤ A, ∀ O, EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O → O.valuation φ = O.valuation (T i₀) ^ a
def weighted_tuple_condition {n : ℕ} {K : Type} [Field K] [CharZero K] (Ψ : Finset K) (N e : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ Ψ) ∧ (∀ ψ ∈ Ψ, N * ψ ∈ mem_valuation_subring_of_over t) ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (j : K →+* L),
    (∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → (∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ) ∧ ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∨
      ∃ ψ ∈ Ψ, ∃ ψ' ∈ Ψ, ∃ b ∈ mem_valuation_subring_of_over t, (ι (j ψ) - j ψ) * j b = N * j ψ')) ∧
    ∀ (σ : Type) [Fintype σ] (T : σ → L) (i₀ : σ) (f : Fin n ↪ σ) (W : ValuationSubring ℂ) (q : mem_valuation_subring_of_over T →+* ℂ)
      (V : ValuationSubring L) (A E : ℕ), IsTranscendenceBasis ℚ T → 0 < E →
      (∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i)) → 
      (∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) →
      val q (T i₀) ≠ 0 → W.valuation (val q (T i₀)) < 1 → W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1 →
      (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) →
      ∀ O, EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O → ∀ ψ ∈ Ψ, O.valuation (j ψ) = O.valuation (T i₀) ^ (e * E * a ψ)
def finite_enlargement_for_weighted_tuples : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K),
  AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ mem_valuation_subring_of_over x) → ∃ (Ψ : Finset K) (N e : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
    (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ mem_valuation_subring_of_over x) ∧ ∀ a, ∃ t : Fin n → K, weighted_tuple_condition Ψ N e a t
def number_field_valuation_hypothesis_13 : Prop := N.valuation_extension_condition_16 → field_valuation_comparison → SiegelGeometry.scalar_extension_condition_1.binary_polynomial_valuation_compatibility → finite_enlargement_for_weighted_tuples
def valuative_polynomial_condition : Prop := ∀ (k : Equ_100) [NumberField k] (O : ValuationSubring ℂ) (z π t : ℂ) (l E j : ℕ), l.Prime → 0 < E → z ∈ k → π ∈ k →
  π ≠ 0 → O.valuation π < 1 → (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ j →
  ¬ l ∣ j → O.valuation (E : ℂ) = 1 → t ^ E = z → ∃ σ, SiegelGeometry.weighted_degree_sequence_condition.preserves_tagged_data O σ ∧ (∀ x ∈ k, σ x = x) ∧
    ∀ (ε : ℂ) (i : ℕ), ε ^ E = 1 → ε ^ l ^ i = 1 → ∃ r : ℕ, ε = (σ t / t) ^ r
def subst_hom_valuation_extension : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (h : Ideal R → R), (∀ P : Ideal R, P.IsPrime → h P ∉ P) →
  ∃ s : Finset (Ideal R), (∀ P ∈ s, P.IsPrime) ∧ ∀ Q : Ideal R, Q.IsPrime → ∃ P ∈ s, P ≤ Q ∧ h P ∉ Q
def universal_derivation_condition (P : ∀ (D : IsHypersurfacePresentation) (_ : D.LevelIndexedCoordinateFamily), ℂ → Prop) : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) ζ, complex_valuation_condition C ζ → P D C ζ
def uniform_polynomial_criterion {F : Type} [CommRing F] (u : Fin (C.r 3) → F) : Prop := ∃ T ∈ C.𝒯 3, ∏ c ∈ T, u c ≠ 0
def finite_equations_for_tangent_minor_image : Prop := universal_derivation_condition fun D C ζ => ∀ c₀, ∃ 𝓔 : Finset (MvPolynomial (Option (Fin (C.r 3))) ℤ), ∀ u, uniform_polynomial_criterion C u →
  ((∀ f ∈ 𝓔, aeval (fun o : Option _ => o.elim ζ u) f = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x = u)
def valuation_approximation_condition_2 : Prop := universal_derivation_condition fun D C ζ => ∀ m l Y (Λ : iterated_ratio_closure C ζ m l Y) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, ∀ U', C.θ 3 x c₀ ≠ 0 → C.θ 3 x' c₀ ≠ 0 →
  (∀ f : MvPolynomial (Option (Fin (C.r 3)) ⊕ Fin m × Fin Λ.k) ℤ,
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x)) (Λ.U c₀ x)) f = 0 →
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x')) U') f = 0) → ∃ g, U' = Λ.exists_ring_maps_with_nilpotent_images g (Λ.U c₀ x')
def continuous_measure_condition : Prop := universal_derivation_condition fun D C ζ => ∀ m, ∃ c : ℕ, ∀ l Y (Λ : iterated_ratio_closure C ζ m l Y), 2 ≤ Y → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ x ∈ D.X, ∀ c₀ (O : ValuationSubring ℂ), C.θ 3 x c₀ ≠ 0 → O.valuation (N : ℂ) = 1 → (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def continuous_measure_of_matrix_descent : Prop := finite_equations_for_tangent_minor_image → valuation_approximation_condition_2 → eval_zero_set_volume_zero → continuous_measure_condition
end finite_scale_index.H

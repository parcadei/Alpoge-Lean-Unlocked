import P.ExistsLocalAnalyticTest_M73067

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row
open Matrix Complex Filter Topology Classical
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Eqv Ari_100 SiegelGeneratorStep)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition)
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds com_124)
open E (Equ_100 compatible_group_actions PeriodIsogenyData rational_matrix_point_condition complex_linear_map_of_rational embedded_point_condition matrix_sequence_congruence)
open finite_scale_index.Lie (ProductFieldAutomorphism exists_integral_commutator_expansion)
open finite_scale_index.Top (is_admissible_form hypersurface_root_condition)
variable (S : DerivationEmbeddingInvariance)

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K]
abbrev polynomial_base (n : ℕ) (K : Type) [Field K] := Submodule K (complex_coordinate_condition n K)
def wt (h : complex_coordinate_condition n K) (i : ℤ) : polynomial_base n K := Module.End.eigenspace (ad L K h).mulVecLin i
def projection_sum_smul_eq_self (h : complex_coordinate_condition n K) : polynomial_base n K := ⨆ i, wt L h i
def exists_spanning_field_generators (V : polynomial_base n K) : polynomial_base n K := ⨅ b ∈ V, V.comap (ad L K b).mulVecLin
def is_lie_invariant (I : polynomial_base n K) : Prop := Minimal (fun V => V ≠ ⊥ ∧ exists_spanning_field_generators L V = ⊤) I
def exists_maximal_ideal_of_valuation (I : polynomial_base n K) (a : complex_coordinate_condition n K) : Set (complex_coordinate_condition n K) := {s ∈ I | ad L K s ∈ Algebra.adjoin K {ad L K a}}
structure LieWeightReduction (I h_arg_3013 : polynomial_base n K) (a h : complex_coordinate_condition n K) (h_arg_9587 : polynomial_base n K) : Prop where
  transfer_invariant_valuation_predicate : h ∈ I ∧ projection_sum_smul_eq_self L h = ⊤ ∧ h_arg_9587 ≤ I ⊓ wt L h 0 ∧ h_arg_9587 ≠ I ∧ Lie.Sub L h_arg_9587
  le : h_arg_3013 ≤ h_arg_9587 ⊔ ⨆ i > 0, wt L h i ∧ h_arg_9587 ≤ h_arg_3013 ⊔ Submodule.span K (exists_maximal_ideal_of_valuation L I a) ⊔ ⨆ i > 0, wt L h i
  red : ∀ b ∈ h_arg_9587, (∀ b' ∈ h_arg_9587, b ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ b' = 0) → b = 0
  tor : (minpoly K (ad L K a)).Separable ∧ (∀ b, b ∈ exists_maximal_ideal_of_valuation L I a ↔ b ∈ h_arg_9587 ∧ exists_integral_commutator_expansion L K a b = 0) ∧
    exists_maximal_ideal_of_valuation L I a ⊆ Submodule.span K {s ∈ exists_maximal_ideal_of_valuation L I a | projection_sum_smul_eq_self L s = ⊤}
def Pair (I : polynomial_base n K) (a : complex_coordinate_condition n K) (h_arg_9587 : polynomial_base n K) : Prop := ∃ x ∈ exists_maximal_ideal_of_valuation L I a, ¬ I ≤ projection_sum_smul_eq_self L x ∧ ∃ 𝔰 ≤ I ⊓ projection_sum_smul_eq_self L x, h_arg_9587 ≤ exists_spanning_field_generators L 𝔰 ∧
  ∃ Z ∈ 𝔰, Z ≠ 0 ∧ IsNilpotent (ad L K Z)
end
def lie_valuation_induction (P : ∀ {n : ℕ} (_ : IntegralLieBracket n) (K : Type) [Field K], polynomial_base n K → Prop) : Prop := ∀ n (L : IntegralLieBracket n) (K : Type) [Field K]
  [CharZero K] [IsAlgClosed K] I, (homogeneous_system_of_integral_extension L).Nonempty → is_lie_invariant L I → P L K I
def minimal_polynomial_prime_condition_1 : Prop := lie_valuation_induction fun L K _ I => ∀ h_arg_3013 < I, ∀ a ∈ h_arg_3013, Lie.Sub L h_arg_3013 → h_arg_3013 ≠ ⊥ → (minpoly K (ad L K a)).Separable →
  (∀ b ∈ h_arg_3013, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard) → ∃ h h_arg_9587, LieWeightReduction L I h_arg_3013 a h h_arg_9587
def minpoly_prime_condition_1 : Prop := lie_valuation_induction fun {n} L K _ I => ∀ h_arg_3013 a h h_arg_9587, LieWeightReduction L I h_arg_3013 a h h_arg_9587 → ∀ b ∈ h_arg_3013, ∃ x ∈ exists_maximal_ideal_of_valuation L I a, ∀ (m : ℕ)
  (ρ : complex_coordinate_condition n K →ₗ[K] transform_compatible m K), (∀ u v, ρ (exists_integral_commutator_expansion L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def hypersurface_polynomial_compatibility (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) {K : Type} [Field K] (ε : transform_compatible D.n K) (h_arg_3013 : polynomial_base D.n K) : Prop := ∀ σ : ℂ ≃+* K,
  ∃ (s : ℕ) (Z : Fin s → complex_coordinate_condition D.n ℂ), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
    ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • block_mem_lie_algebra_iff y))) ∈ h_arg_3013
def satisfies_hypersurface_equations (D : IsHypersurfacePresentation) {K : Type} [Field K] (ε : transform_compatible D.n K) : Prop := ε * ε = ε ∧ (∀ a, ε * ad D.L K a = ad D.L K a * ε) ∧
  is_lie_invariant D.L (LinearMap.range ε.mulVecLin)
abbrev weighted_integrality_condition (l : ℕ) [Fact l.Prime] := PadicAlgCl l
def prime_minpoly_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] (ε : transform_compatible D.n (weighted_integrality_condition l)) h_arg_3013 a h h_arg_9587, ∀ y ∈ D.X, valuative_differential_condition D →
  (¬ ∃ g m, Nonempty (Sym_100.SeparatingFormFamily D.L D.y₀ g m)) → satisfies_hypersurface_equations D ε → LieWeightReduction D.L (LinearMap.range ε.mulVecLin) h_arg_3013 a h h_arg_9587 → hypersurface_polynomial_compatibility D y ε h_arg_3013 →
  Pair D.L (LinearMap.range ε.mulVecLin) a h_arg_9587

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def coordinate_lift_mul_vec (x : complex_coordinate_condition n ℚ) : complex_coordinate_condition n ℚ_[l] := fun i => x i
def map_mod_principal {m : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℚ_[l] := α.map Rat.cast
def derivation_bound_of_galois (ε : transform_compatible n (weighted_integrality_condition l)) (V : Set (complex_coordinate_condition n ℚ_[l])) : polynomial_base n (weighted_integrality_condition l) :=
  Submodule.span (weighted_integrality_condition l) {b | ∃ a ∈ V, b = ε *ᵥ (algebraMap ℚ_[l] (weighted_integrality_condition l) ∘ a)}
def local_bracket_compatibility (L : IntegralLieBracket n) (g : transform_compatible n ℚ_[l]) : Prop := ProductFieldAutomorphism L g ∧ recursive_degree_bound_1 1 g ∧ recursive_degree_bound_1 1 g⁻¹
def lie_coordinate_transform (𝔥 : polynomial_base n ℚ_[l]) (m : ℕ) (g : transform_compatible n ℚ_[l]) : Prop := ∀ a ∈ 𝔥, ‖a‖ ≤ 1 → ∃ b ∈ 𝔥, ‖g *ᵥ a - b‖ ≤ (l : ℝ) ^ (-m : ℤ)
variable (D : IsHypersurfacePresentation) (M : ℕ) (ε : transform_compatible D.n ℚ_[l])
def rational_matrix_locus : Set (transform_compatible D.n ℚ) := {α ∈ PeriodIsogenyData D l M | recursive_degree_bound_1 1 (ε + (1 - ε) * complex_linear_map_of_rational α) ∧ recursive_degree_bound_1 1 (ε + (1 - ε) * complex_linear_map_of_rational α⁻¹)}
def DifferentialComparisonFamily (A : Set (transform_compatible n ℚ)) : Prop := ∃ j, ∀ α ∈ A, polynomial_ideal_point_set_condition (l ^ j) α
def GeneralPosition_1 (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ DifferentialComparisonFamily (l := l) {α ∈ rational_matrix_locus D M ε | aeval_eq_zero_iff_of_prime_relation α y = y} ∧
  ∀ U, D.ultrafilter_bounded U y → U ≠ ⊥ → U ≠ ⊤ → DifferentialComparisonFamily (l := l) {α ∈ rational_matrix_locus D M ε | U.map α.mulVecLin = U}
def ParameterIdentities (g : transform_compatible D.n ℚ_[l]) : Prop := ∀ ω ∈ W.matrix_sequence_congruence D, g * complex_linear_map_of_rational ω = complex_linear_map_of_rational ω * g
def PadicComplexValuation : Prop := satisfies_hypersurface_equations D ε ∧ recursive_degree_bound_1 1 ε
def differential_locus_condition : Prop := ∃ c : ℝ, ∀ 𝒞 : Subgroup (GL (Fin D.n) ℚ_[l]), (∃ R, ∀ g ∈ 𝒞, recursive_degree_bound_1 R g.1) →
  (∀ g ∈ 𝒞, ProductFieldAutomorphism D.L g.1 ∧ ParameterIdentities D g.1 ∧ recursive_degree_bound_1 1 ((1 - ε) * g.1)) → ∃ β ∈ rational_matrix_locus D M ε, ∀ g ∈ 𝒞, recursive_degree_bound_1 c (complex_linear_map_of_rational β * g.1 * complex_linear_map_of_rational β⁻¹)
def WeightFiltrationSplitting : Prop := ∃ h, ε *ᵥ h = h ∧ projection_sum_smul_eq_self D.L h = ⊤ ∧ ∀ b, ε *ᵥ b = b → exists_integral_commutator_expansion D.L ℚ_[l] h b = 0 → b ∈ Submodule.span ℚ_[l]
  {v | ∃ ω ∈ W.matrix_sequence_congruence D, ∃ s, projection_sum_smul_eq_self D.L s = ⊤ ∧ exists_integral_commutator_expansion D.L ℚ_[l] h s = 0 ∧ (∀ b', exists_integral_commutator_expansion D.L ℚ_[l] h b' = 0 → exists_integral_commutator_expansion D.L ℚ_[l] s b' = 0) ∧ v = complex_linear_map_of_rational ω *ᵥ s}
end
def valuation_tuple_equivalent (D : IsHypersurfacePresentation) (M : ℕ) (W : Set (complex_coordinate_condition D.n ℝ)) : Prop := SiegelGeometry.F.matrix_domain_condition D.X {f | ∃ k, D.OrthogonalTripotentDecomposition M k f} W
def tagged_matrix_family_condition (P : ∀ (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime], ℕ → transform_compatible D.n ℚ_[l] → Prop) : Prop := ∀ (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] M ε,
  valuative_differential_condition D → 3 ≤ M → M.Coprime l → 3 ∣ M * l → PadicComplexValuation D ε → P D l M ε
def polynomial_relation_condition_18 : Prop := ∀ n (L : IntegralLieBracket n) (l : ℕ) [Fact l.Prime] (g : transform_compatible n ℚ_[l]), (homogeneous_system_of_integral_extension L).Nonempty → local_bracket_compatibility L g → (∃ a, RationalMatrixFamilyBounds L g a) ∧
  ∀ a, RationalMatrixFamilyBounds L g a → ad L ℚ_[l] a ∈ Algebra.adjoin ℚ_[l] {g} ∧ (∀ a', RationalMatrixFamilyBounds L g a' → ∃ q : ℚ, 0 < q ∧ a' = (q : ℚ_[l]) • a) ∧
    (rational_matrix_point_condition (l : ℝ)⁻¹ g 1 → g ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a})
def intermediate_field_valuation_extension_property : Prop := ∀ n (L : IntegralLieBracket n) (l : ℕ) [Fact l.Prime] (𝔥 : polynomial_base n ℚ_[l]) (T : transform_compatible n ℚ_[l]), (homogeneous_system_of_integral_extension L).Nonempty → ProductFieldAutomorphism L T →
  IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ exists_spanning_field_generators L 𝔥) → ∀ r > 0, ∃ d c : ℕ, ∀ m,
    (∃ s : Finset (transform_compatible n ℚ_[l]), l ^ (m * (d + 1)) ≤ c * s.card ∧ ∀ g ∈ s, local_bracket_compatibility L g ∧ rational_matrix_point_condition r g 1 ∧ ∀ g' ∈ s, lie_coordinate_transform 𝔥 m (g⁻¹ * g') → g = g') ∧
    ∃ s : Finset (transform_compatible n ℚ_[l]), s.card ≤ c * l ^ (m * d) ∧ ∀ g, local_bracket_compatibility L g → g * T = T * g → ∃ g' ∈ s, local_bracket_compatibility L g' ∧ lie_coordinate_transform 𝔥 m (g'⁻¹ * g)
def minpoly_prime_condition : Prop := growth_subalgebra.box_parametrization_principle fun H _ _ => ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K], ∃ c : ℝ, ∀ g, ProductFieldAutomorphism H.L g →
  ∃ a b, ∃ t ∈ growth_subalgebra.T H (⊤ : Subring K), ProductFieldAutomorphism H.L a ∧ ProductFieldAutomorphism H.L b ∧ g = a * t * b ∧ recursive_degree_bound_1 c a ∧ recursive_degree_bound_1 c b
def prime_minpoly_condition : Prop := tagged_matrix_family_condition fun D _ _ M ε => is_admissible_form D ∨ (∃ D₀ ι X, is_admissible_form D₀ ∧ bounded_presentation_embedding D₀ D ι 1 X) → WeightFiltrationSplitting D ε → differential_locus_condition D M ε
def minimal_prime_count_and_generator_bounds : Prop := ∀ (D : IsHypersurfacePresentation) M 𝒲 τ, valuative_differential_condition D → 0 < M → 3 ∣ M → fib_100.SubspaceDivisorData D M 𝒲 → 𝒲.Nonempty → D.OrderedFamilyIso D τ → (∃ x ∈ D.X, aeval_eq_zero_iff_of_prime_relation τ x = x) →
  ¬ IsOfFinOrder τ → aeval_eq_zero_iff_of_prime_relation τ '' 𝒲 ⊆ 𝒲 → 𝒲 = D.X
def prime_minpoly_condition_2 : Prop := tagged_matrix_family_condition fun D l _ M ε => ∀ j 𝒲, fib_100.SubspaceDivisorData D (M * l ^ (j + 1)) 𝒲 → 𝒲.Nonempty → 𝒲 ≠ D.X →
  DifferentialComparisonFamily (l := l) {α ∈ rational_matrix_locus D M ε | aeval_eq_zero_iff_of_prime_relation α '' 𝒲 ⊆ 𝒲}
def bounded_integer_quantification_condition : Prop := tagged_matrix_family_condition fun D l _ M ε => ∀ y j W, GeneralPosition_1 D M ε y → valuation_tuple_equivalent D (M * l ^ (j + 1)) W → y ∈ W → W ≠ D.X →
  DifferentialComparisonFamily (l := l) {α ∈ rational_matrix_locus D M ε | ∃ j' W', valuation_tuple_equivalent D (M * l ^ (j + 1 + j')) W' ∧ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ (j + 1))) W' = W ∧ aeval_eq_zero_iff_of_prime_relation α '' W' ⊆ W}
def paired_indices_of_signed_level_realization : Prop := tagged_matrix_family_condition fun D l _ M ε => differential_locus_condition D M ε → ∃ c : ℕ, ∀ y j j' W W' (A : Finset (transform_compatible D.n ℚ)), GeneralPosition_1 D M ε y →
  valuation_tuple_equivalent D (M * l ^ (j + 1)) W → valuation_tuple_equivalent D (M * l ^ (j + 1 + j')) W' → mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ (j + 1))) W' = W → y ∈ W → W ≠ D.X →
  (∀ α ∈ A, α ∈ rational_matrix_locus D M ε ∧ aeval_eq_zero_iff_of_prime_relation α '' W' ⊆ W ∧ ∀ β ∈ A, polynomial_ideal_point_set_condition 1 (α * β⁻¹) → α = β) → ∃ k₀ > 0, ∃ C, ∀ k C',
    ∃ m, A.card * k ^ SiegelGeometry.F.dim D.X {f | ∃ k, D.OrthogonalTripotentDecomposition (M * l ^ (j + 1)) k f} W ≤ c * m ∧
      (k₀ ∣ k + C' → C ≤ C' → has_independent_restrictions (exists_local_analytic_test D (D.norm_kronecker_eq_mul (M * l ^ (j + 1))) (k + C')) W m)
def complex_solution_set : Prop := tagged_matrix_family_condition fun D l _ M ε => ∀ (Z : complex_coordinate_condition D.n ℚ_[l]) w₀ r (z : _ → Fin r → ℂ) Δ, W.TaggedMatrixPreservation D 3 w₀ z Δ → differential_locus_condition D M ε → ε *ᵥ Z = Z →
  Z ≠ 0 → IsNilpotent (ad D.L ℚ_[l] Z) → ∃ c : ℕ, ∀ y w f (B : ℕ), GeneralPosition_1 D M ε y → D.OrthogonalTripotentDecomposition 3 w f → (∃ b ∈ D.X, f b ≠ 0) →
    (∀ (s : ℚ_[l]), ∀ α ∈ PeriodIsogenyData D l M, ‖s‖ ≤ l ^ B → rational_matrix_point_condition 1 (complex_linear_map_of_rational α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 → f (aeval_eq_zero_iff_of_prime_relation α y) = 0) →
    l ^ B ≤ (w + 2) ^ c

structure LocalMatrixApproximation {D₀ : IsHypersurfacePresentation} (U₀ : RootCorootAxioms D₀.n) (y : complex_coordinate_condition D₀.n ℝ) (k : Equ_100) {l : ℕ} [Fact l.Prime] {p : ℕ} (v : Pad_200 p) (E : ℕ) (x : complex_coordinate_condition D₀.n ℝ)
    (w : ℕ → matrix_transformation_group D₀.n) (𝔱 : RootCorootAxioms D₀.n) (W : transform_compatible D₀.n ℚ_[l]) : Prop where
  exists_limit_polynomial_system : hypersurface_root_condition D₀ U₀ ∧ has_valuation_pullback_bounds D₀ ∧ D₀.subobject_of_weighted_submodule y = U₀ ∧ Minimal (fun V => D₀.ultrafilter_bounded V y ∧ V ≠ ⊥) U₀ ∧ p.Coprime (15 * l)
  pt : (S.C D₀).GeneratedFunctionAlgebra k y ∧ (S.C D₀).GeneratedFunctionAlgebra k x ∧ D₀.SmallRangeSequence 𝔱 x ∧ D₀.exists_common_valuation_denominator 𝔱 = 𝔱
  transcendence_basis_specialization_step : ∀ j, w j ∈ D₀.norm_kronecker_eq_mul 3 ∧ ConjugatePeriodLattice (l ^ j) (w j).1 (w (j + 1)).1 ∧ SiegelGeneratorStep (S.C D₀) v E ((15 * l ^ j) ^ 3) (arithmeticAction_1 (w (3 * j)) x) y
  lim : Tendsto (fun j => complex_linear_map_of_rational (pairing_condition_of_abs_det_le (w j).1)) atTop (𝓝 W)
def cocharacter_continuity_condition_1 : Prop := ∀ (D₀ : IsHypersurfacePresentation) U₀ y k (l : ℕ) [Fact l.Prime] (ε : transform_compatible D₀.n (weighted_integrality_condition l)), hypersurface_root_condition D₀ U₀ → has_valuation_pullback_bounds D₀ → D₀.subobject_of_weighted_submodule y = U₀ →
  Minimal (fun V => D₀.ultrafilter_bounded V y ∧ V ≠ ⊥) U₀ → (S.C D₀).GeneratedFunctionAlgebra k y → satisfies_hypersurface_equations D₀ ε → let h_loc_5204 := derivation_bound_of_galois ε (exists_simple_lie_retract l (S.C D₀) k y)
  ∃ k' p, ∃ v : Pad_200 p, ∃ E x w, ∃ (𝔱 : RootCorootAxioms D₀.n) (W : transform_compatible D₀.n ℚ_[l]) (h_arg_3013 : _), ∃ a ∈ h_loc_5204 ⊓ derivation_bound_of_galois ε (W.mulVec '' (coordinate_lift_mul_vec '' (𝔱 : Set _))), LocalMatrixApproximation S U₀ y k' v E x w 𝔱 W ∧
    exists_simple_lie_retract l (S.C D₀) k' y = exists_simple_lie_retract l (S.C D₀) k y ∧ h_loc_5204 ≠ ⊥ ∧ h_loc_5204 ≤ h_arg_3013 ∧ h_arg_3013 ≤ LinearMap.range ε.mulVecLin ⊓ exists_spanning_field_generators D₀.L h_loc_5204 ∧
    Lie.Sub D₀.L h_arg_3013 ∧ hypersurface_polynomial_compatibility D₀ y ε h_arg_3013 ∧ ∀ b ∈ h_arg_3013, (spectrum (weighted_integrality_condition l) (ad D₀.L _ b)).ncard ≤ (spectrum (weighted_integrality_condition l) (ad D₀.L _ a)).ncard
structure PadicLieComparison {D₀ D : IsHypersurfacePresentation} (ι : ThetaOrbitSeparation D₀ D) {l : ℕ} [Fact l.Prime] (𝔩 : polynomial_base D₀.n ℚ_[l]) (𝔱 : RootCorootAxioms D₀.n) (W : transform_compatible D₀.n ℚ_[l])
    (ε : transform_compatible D.n ℚ_[l]) (t : transform_compatible D.n ℚ) (W' : transform_compatible D.n ℚ_[l]) (𝔥 𝔰 : polynomial_base D.n ℚ_[l]) (h Z : complex_coordinate_condition D.n ℚ_[l]) : Prop where
  eval_eq_zero_of_aeval_eq_zero_of_indep : valuative_differential_condition D ∧ (∃ X, bounded_presentation_embedding D₀ D ι 1 X) ∧ PadicComplexValuation D ε ∧ ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ Submodule.span ℤ {v | ∃ z x, matrix_sequence_congruence D ⊤ z ∧ v = pairing_condition_of_abs_det_le z *ᵥ ι *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x}
  tor : D.Hom D t ∧ IsOfFinOrder t ∧ ParameterIdentities (l := l) D (complex_linear_map_of_rational t) ∧ (∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) ∧ local_bracket_compatibility D.L W' ∧ ParameterIdentities D W' ∧ W' * map_mod_principal ι = map_mod_principal ι * W
  local_orbit_comparison : (∃ ε', PadicComplexValuation D ε' ∧ ε * ε' = 0 ∧ 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ finite_scale_index.W.matrix_sequence_congruence D, ∃ a ∈ 𝔩, b = ε' *ᵥ complex_linear_map_of_rational ω *ᵥ map_mod_principal ι *ᵥ a}) ∧
    𝔥.map (W' * complex_linear_map_of_rational t * W'⁻¹).mulVecLin = 𝔥 ∧ ∃ a, (W' * complex_linear_map_of_rational t * W'⁻¹) *ᵥ a - a ∉ exists_spanning_field_generators D.L 𝔥
  transfer_of_closed_preimages : projection_sum_smul_eq_self D.L h = ⊤ ∧ (∀ a ∈ insert h (𝔰 : Set _), ε *ᵥ a = a ∧ (W' * complex_linear_map_of_rational t * W'⁻¹) *ᵥ a = a) ∧ Z ∈ 𝔰 ∧ Z ≠ 0 ∧
    IsNilpotent (ad D.L ℚ_[l] Z) ∧ ∀ a ∈ 𝔩, ε *ᵥ map_mod_principal ι *ᵥ a ∈ wt D.L h 0 ⊓ exists_spanning_field_generators D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i
def minpoly_prime_hypothesis : Prop := ∀ (D : IsHypersurfacePresentation) U₀ U y, valuative_differential_condition D → Top.CommonFormallyEtaleHypersurfaceChart D U₀ → Minimal (fun V => D.ultrafilter_bounded V y ∧ V ≠ ⊥) U₀ → D.subobject_of_weighted_submodule y = U₀ →
  D.ultrafilter_bounded U y → U ≠ ⊥ → ∃ F₄ : Subalgebra ℚ (transform_compatible D.n ℚ), ↑F₄ ⊆ W.matrix_sequence_congruence D ∧
    U = Submodule.span ℚ {b | ∃ ω ∈ F₄, ∃ a ∈ U₀, b = ω *ᵥ a} ∧ ∃ (m : ℕ) (e : Fin m → complex_coordinate_condition D.n ℚ), (∀ i, e i ∈ U₀) ∧
      (∀ a ∈ U, ∃ ω : Fin m → _, (∀ i, ω i ∈ F₄) ∧ a = ∑ i, ω i *ᵥ e i) ∧
        ∀ ω : Fin m → _, (∀ i, ω i ∈ W.matrix_sequence_congruence D) → ∑ i, ω i *ᵥ e i = 0 → ω = 0
def universal_height_condition (P : ∀ {D₀ : IsHypersurfacePresentation}, complex_coordinate_condition D₀.n ℝ → Equ_100 → ∀ (l : ℕ) [Fact l.Prime], ℕ → complex_coordinate_condition D₀.n ℝ → (ℕ → matrix_transformation_group D₀.n) → RootCorootAxioms D₀.n → transform_compatible D₀.n ℚ_[l] → Prop) :
    Prop := ∀ (D₀ : IsHypersurfacePresentation) U₀ y k (l : ℕ) [Fact l.Prime] p (v : Pad_200 p) E x w 𝔱 W, LocalMatrixApproximation S (D₀ := D₀) U₀ y k v E x w 𝔱 W → P y k l p x w 𝔱 W
def signed_level_compact_cover_criterion : Prop := universal_height_condition S fun {D₀} y k l _ _ _ _ 𝔱 W => ∀ (ε₀ : transform_compatible D₀.n (weighted_integrality_condition l)) h_arg_3013 a h₀ h_arg_9587, satisfies_hypersurface_equations D₀ ε₀ → let h_loc_5204 := derivation_bound_of_galois ε₀ (exists_simple_lie_retract l (S.C D₀) k y)
  let I := LinearMap.range ε₀.mulVecLin
  a ∈ h_loc_5204 ⊓ derivation_bound_of_galois ε₀ (W.mulVec '' (coordinate_lift_mul_vec '' (𝔱 : Set _))) → h_loc_5204 ≠ ⊥ → h_loc_5204 ≠ I → h_loc_5204 ≤ h_arg_3013 → h_loc_5204 ≤ exists_spanning_field_generators D₀.L h_loc_5204 → LieWeightReduction D₀.L I h_arg_3013 a h₀ h_arg_9587 → Pair D₀.L I a h_arg_9587 →
  ∃ D ι ε t W' 𝔥 𝔰 h Z, PadicLieComparison (D := D) ι (exists_simple_lie_retract l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z ∧ WeightFiltrationSplitting D ε ∧
    ∀ M, 3 ≤ M → M.Coprime l → ∀ α ∈ rational_matrix_locus D M ε, GeneralPosition_1 D M ε (aeval_eq_zero_iff_of_prime_relation (α * ι) y)
section
variable {D₀ D : IsHypersurfacePresentation} (ι : ThetaOrbitSeparation D₀ D) (k : Equ_100) (y x : complex_coordinate_condition D₀.n ℝ) (Γ : Subgroup (matrix_transformation_group D.n)) (N M : ℕ) (A : Finset (ThetaOrbitSeparation D₀ D))
def DeterminantSemiInvariant : Prop := ∀ u, compatible_group_actions (S.C D) k (aeval_eq_zero_iff_of_prime_relation ι y) u → ∀ γ ∈ Γ, ∃ γ' ∈ Γ, ConjugatePeriodLattice N (u N * γ.1) (γ'.1 * u N)
def BoundedCoefficientFamily : Set (complex_coordinate_condition D.n ℝ) := {b | ∃ α ∈ A, ∃ γ₀ ∈ D₀.norm_kronecker_eq_mul 3, ∃ u u₀, compatible_group_actions (S.C D₀) k y u ∧ compatible_group_actions (S.C D₀) k x u₀ ∧
  ConjugatePeriodLattice (M ^ 3) (u (M ^ 3) * γ₀.1) (u₀ (M ^ 3)) ∧ b = aeval_eq_zero_iff_of_prime_relation α (arithmeticAction_1 γ₀ x)}
end
def minimal_polynomial_prime_condition_2 : Prop := ∀ D₀ D (ι : ThetaOrbitSeparation D₀ D), is_admissible_form D₀ → has_valuation_pullback_bounds D₀ → ∃ c : ℕ, ∀ (X : ℝ) Γ N M A k x y p (v : Pad_200 p) (E d : ℕ),
  valuation_size_condition Γ M (insert ι A) D.n X → Sig_100 D Γ N → N ∣ M → (∀ b ∈ ({x, y} : Set _), (S.C D₀).GeneratedFunctionAlgebra k b ∧ (S.C D₀).arithmetic_point_condition k b X) →
  (S.C D).GeneratedFunctionAlgebra k (aeval_eq_zero_iff_of_prime_relation ι y) → (Module.finrank ℚ k + E + p : ℝ) ≤ X → M.Coprime p → SiegelGeneratorStep (S.C D₀) v E (M ^ 3) x y →
  DeterminantSemiInvariant S ι k y Γ N → coordinate_set_bound D Γ (BoundedCoefficientFamily S k y x M A) d → d * X ^ c < Γ.relIndex (D.norm_kronecker_eq_mul 3) →
  ∃ (w : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ), (w : ℝ) ≤ (N + X) ^ c ∧ D.OrthogonalTripotentDecomposition 3 w f ∧ (∃ b ∈ D.X, f b ≠ 0) ∧ ∀ α ∈ A, f (aeval_eq_zero_iff_of_prime_relation α y) = 0
def prime_minimal_polynomial_condition : Prop := universal_height_condition S fun {D₀} y k l _ _ x w 𝔱 W => ∀ D ι ε t W' 𝔥 𝔰 h Z M₀,
  PadicLieComparison (D := D) ι (exists_simple_lie_retract l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z → M₀ ∣ 15 → 3 ≤ M₀ → M₀.Coprime l → 3 ∣ M₀ * l →
  ∃ k', k ≤ k' ∧ (S.C D).GeneratedFunctionAlgebra k' (aeval_eq_zero_iff_of_prime_relation ι y) ∧ ∀ (c : ℕ) (X₀ : ℝ), ∃ X ≥ X₀, ∃ Γ N j A B d, ∃ α₀ ∈ rational_matrix_locus D M₀ ε,
    valuation_size_condition Γ (15 * l ^ j) (insert ι A) D.n X ∧ Sig_100 D Γ N ∧ N ∣ 15 * l ^ j ∧ DeterminantSemiInvariant S ι k' y Γ N ∧
    coordinate_set_bound D Γ (BoundedCoefficientFamily S k' y (arithmeticAction_1 (w (3 * j)) x) (15 * l ^ j) A) d ∧ d * X ^ c < Γ.relIndex (D.norm_kronecker_eq_mul 3) ∧ (N + X + 2) ^ c < (l : ℝ) ^ (B : ℕ) ∧
    ∀ s : ℚ_[l], ∀ α ∈ PeriodIsogenyData D l M₀, ‖s‖ ≤ l ^ B → rational_matrix_point_condition 1 (complex_linear_map_of_rational α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 →
      ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ β ∈ A, α * α₀ * ι = pairing_condition_of_abs_det_le γ.1 * β
def minimal_polynomial_prime_condition : Prop := ∀ (D₀ : IsHypersurfacePresentation) U₀ y k (l : ℕ) [Fact l.Prime] (ε : transform_compatible D₀.n (weighted_integrality_condition l)), hypersurface_root_condition D₀ U₀ → has_valuation_pullback_bounds D₀ → D₀.subobject_of_weighted_submodule y = U₀ →
  Minimal (fun V => D₀.ultrafilter_bounded V y ∧ V ≠ ⊥) U₀ → (S.C D₀).GeneratedFunctionAlgebra k y → satisfies_hypersurface_equations D₀ ε → let h_loc_5204 := derivation_bound_of_galois ε (exists_simple_lie_retract l (S.C D₀) k y)
  let I := LinearMap.range ε.mulVecLin
  h_loc_5204 = I ∨ ∃ h_arg_3013 a h h_arg_9587, h_loc_5204 ≤ h_arg_3013 ∧ h_arg_3013 ≤ exists_spanning_field_generators D₀.L h_loc_5204 ∧ a ∈ h_loc_5204 ∧ hypersurface_polynomial_compatibility D₀ y ε h_arg_3013 ∧ LieWeightReduction D₀.L I h_arg_3013 a h h_arg_9587 ∧ ¬ Pair D₀.L I a h_arg_9587
def prime_minpoly_reduction_condition : Prop := polynomial_differentiation_condition_1.even_theta_size_condition S → cocharacter_continuity_condition_1 S → minimal_polynomial_prime_condition_1 → signed_level_compact_cover_criterion S → prime_minpoly_condition → prime_minimal_polynomial_condition S → minimal_polynomial_prime_condition_2 S → complex_solution_set → minimal_polynomial_prime_condition S
def minpoly_prime_criterion : Prop := Ext S → linearized_chart_valuation_condition → polynomial_relation_condition_18 → prime_minpoly_condition_1 → minimal_polynomial_prime_condition S → number_field_valuation_condition_65 S
end finite_scale_index.indexed_polynomial_row

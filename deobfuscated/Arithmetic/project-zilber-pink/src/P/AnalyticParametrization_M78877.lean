import P.NormalizedWeightCoordinates_M71329
import P.PowerSeriesEvaluationCondition_M24435
import P.ParameterIdentities_M61594
import P.BoundedCentralizerWitness_M88254

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra Matrix MvPolynomial
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Gal_100 pairing_condition_of_abs_det_le trdeg_of_independent_coordinate_polynomials filtered_action_condition admissible_real_coordinates mem_and_fixed_by_compatible_automorphisms SublatticeShiftAndTailConditions graded_family_bound_2 AdjointReductionConditions)

def exists_germ_in_orbit (b : ℕ) : BoundedLieFiltration := .adjoin ℚ {z | is_dependent_over_set b z}
def subgroup_coefficient_ring (b : ℕ) (P : ∀ p, PadicComplexValuation p → Prop) : Prop := Ab b fun p V => ∀ h, P p ⟨V, h⟩
def AnalyticParametrization (b : ℕ) (P : ∀ p, PadicComplexValuation p → Prop) : Prop := subgroup_coefficient_ring b fun p v => WeightFiltrationSplitting (exists_germ_in_orbit b) v.V p → P p v
section
variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (R : ℕ)
def smul_mixed_monomial_inl (x : T.X) : m.κ → ℂ := fun i => T.ev x (m.z i)
def GermExpressionBound (f : T.R) : Prop := ∃ P : MvPolynomial m.κ Alg_100, ZeroFreePolydisc R P ∧ f = aeval m.z P
def lowering_eq_inv_smul_raising (f : T.R) : Prop := ∃ Q : Polynomial T.R, Q.Monic ∧ Q.natDegree ≤ R ∧ (∀ i, GermExpressionBound m R (Q.coeff i)) ∧ Q.eval f = 0
def integer_exponent_data : Prop := ContainsSpecialLinear_1 R ∧ Fintype.card m.κ ≤ R ∧ m.e ≤ R ∧ T.n ≤ R ∧ T.k ≤ R ∧ bounded_automorphy_condition R (· ∈ Set.range (smul_mixed_monomial_inl m))
def entrywise_finite_place_sum : Prop := integer_exponent_data m R ∧ ∀ I, GermExpressionBound m R (m.J I)
def sequence_index_bound (x : T.X) : Prop := dependent_automorphy_entries ℂ R (smul_mixed_monomial_inl m x)
def IndependentResidueFamily (m' : T.PadicComplexRealization) (g : T.G) : Prop := ∀ j, lowering_eq_inv_smul_raising m R (T.ρ g⁻¹ (m'.z j))
def GeneralPosition_1 (ξ : T.X) : Prop := Function.Injective (T.ev ξ)
def iterated_ratio_closure {T₀ : CompatibleLevelOperators} (m₀ : T₀.PadicComplexRealization) (L : SeparatingLevelCoordinates T₀ T) : Prop := L.N ≤ R ∧ ∀ a i, lowering_eq_inv_smul_raising m R (L.lam a (m₀.z i))
end
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def differential_certificate_induction (P : ∀ T : CompatibleLevelOperators, T.PadicComplexRealization → ℕ → Prop) : Prop := ∀ T m R, integer_exponent_data m R → P T m R
def bounded_family_principle (P : ∀ T : CompatibleLevelOperators, T.PadicComplexRealization → ℕ → Prop) : Prop := ∀ T m R, entrywise_finite_place_sum m R → P T m R

def parametrization_local_valuation_hypothesis : Prop := K.power_series_evaluation_condition ℂ fun α β _ _ R => ∀ (a : α) (b : β) (c : ℂ), ArithmeticProjectorData ℂ R a b → ArithmeticProjectorData ℂ R (a, b) c → ArithmeticProjectorData ℂ (F R) a c
def intermediate_field_valuation_bound : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (A : Matrix μ ν (MvPolynomial σ Alg_100)), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R →
  Fintype.card ν ≤ R → (∀ i j, ZeroFreePolydisc R (A i j)) → Ab (F R) fun _ V => ∀ L, exists_germ_in_orbit R ≤ L → ∀ x, (∀ i a, ((A *ᵥ x) i).coeff a ∈ V.comap (algebraMap Alg_100 ℂ) ∧
    (((A *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, A *ᵥ y = A *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L
def subst_hom_valuation_extension : Prop := differential_certificate_induction fun T m R => (RingHom.ker (aeval m.z : MvPolynomial m.κ Alg_100 →ₐ[Alg_100] T.R) = .span {P | ZeroFreePolydisc (F R) P ∧ aeval m.z P = 0}) ∧
  (∃ ξ : T.X, GeneralPosition_1 ξ) ∧ (∃ x, sequence_index_bound m (F R) x) ∧ ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ), (∀ i, |s i| ≤ F R ∧ ∀ b, |π b i| ≤ F R) ∧
    let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    AlgebraicIndependent Alg_100 x ∧ ∀ i, IsIntegral (Algebra.adjoin Alg_100 (Set.range x)) (m.z i) ∧ ∃ D ∈ Algebra.adjoin Alg_100 (Set.range x), D ≠ 0 ∧
      D * m.z i ∈ Algebra.adjoin Alg_100 (insert (∑ i, s i • m.z i) (Set.range x))
def local_field_valuation_condition_2 : Prop := differential_certificate_induction fun T m R => ∀ f, (∀ ξ, GeneralPosition_1 ξ → ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (T.ev ξ f) → lowering_eq_inv_smul_raising m (F R) f) ∧ (lowering_eq_inv_smul_raising m R f →
  (∀ x, ArithmeticProjectorData ℂ (F R) (smul_mixed_monomial_inl m x) (T.ev x f)) ∧ (Ab R fun _ V => f ∈ m.B V ⊥) ∧ (∀ j ≤ R, T.ideal_tuple_condition j f → f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ → GermExpressionBound m (F R) f) ∧
    ∃ A, ValuationLinearAlgebra.Ari_100 m A ∧ f ∈ T.exists_base_coordinates_of_galois_stable_line A ∧ A.relIndex m.Γ ∣ R.factorial)
def graded_vanishing_filtration_bound_1 : Prop := differential_certificate_induction fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R), Fintype.card ι ≤ R → (∀ i, lowering_eq_inv_smul_raising m R (u i)) →
  bounded_automorphy_condition (F R) (· ∈ Set.range fun x => (smul_mixed_monomial_inl m x, fun i => T.ev x (u i)))
def LevelFieldConditions {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) {ι : Type} (a : ι → T.R) (f : T.R) : Prop :=
  ∃ q ∈ Algebra.adjoin Alg_100 (Set.range m.z ∪ Set.range a), q ≠ 0 ∧ q * f ∈ Algebra.adjoin Alg_100 (Set.range m.z ∪ Set.range a)
def uniform_hypersurface_condition (P : ∀ (T : CompatibleLevelOperators) (_ : T.PadicComplexRealization) (_ : ℕ) (ι : Type) [Fintype ι], (ι → T.R) → Prop) : Prop := differential_certificate_induction fun T m R =>
  ∀ (ι : Type) [Fintype ι] (a : ι → T.R), Fintype.card ι ≤ R → (∀ i, lowering_eq_inv_smul_raising m R (a i) ∧ ∃ j ≤ R, T.ideal_tuple_condition j (a i)) → P T m R ι a
def norm_power_le_sum_of_linear_products : Prop := uniform_hypersurface_condition fun T m R _ _ a => ∃ s : Finset T.R, s.card ≤ F R ∧ (∀ u ∈ s, LevelFieldConditions m a u ∧ lowering_eq_inv_smul_raising m (F R) u ∧ ∃ j ≤ F R, T.ideal_tuple_condition j u) ∧
  ∀ f, LevelFieldConditions m a f → f ∈ Submodule.span (m.A ⊤ ⊤) (s : Set T.R)
def nonvanishing_analytic_monomial_comparison : Prop := uniform_hypersurface_condition fun T m R ι _ a => ∀ (u : ι → T.R), ∀ j ≤ R, a ≠ 0 → (∀ i, T.ideal_tuple_condition j (u i) ∧ LevelFieldConditions m a (u i) ∧ ∀ l, u i * a l = u l * a i) →
  (∀ x, ∃ i, T.ev x (u i) ≠ 0) → ∃ c : Alg_100, c ≠ 0 ∧ ∀ i, lowering_eq_inv_smul_raising m (F R) (c • u i)
def coordinate_ratio_analyticity_and_matrix_ode : Prop := differential_certificate_induction fun T m R => ∀ ξ (e : T.Ω →+* ℂ) (t t' : Fin T.n → T.F), GeneralPosition_1 ξ → (∀ f, e (T.ι f) = T.ev ξ f) →
  ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (fun b => (e (T.φ (t b)), e (T.φ (t' b)))) → ArithmeticProjectorData ℂ (F R) (smul_mixed_monomial_inl m ξ) (e (T.compact_chart_density_gluing t' / T.compact_chart_density_gluing t))

def intermediate_field_valuation_condition_14 : Prop := bounded_family_principle fun T m R => ∃ π s d D, d ≤ F R ∧ T.ideal_tuple_condition d D ∧ ∀ b, F R ≤ b → m.matrix_abs_value (exists_germ_in_orbit b) ∧ Ab (F b) fun p V => m.Num_100 V (exists_germ_in_orbit b) π s p ∧
  ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), IntegralValuations.ReductionCompatible r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, bidegree_component_1 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.ideal_tuple_condition (d + j) a.1 ∧ r D' * b = r a
def local_coordinate_bound_of_large_subset : Prop := differential_certificate_induction fun T m R => (∀ m' g, integer_exponent_data m' R → IndependentResidueFamily m R m' g → IndependentResidueFamily m' (F R) m g⁻¹ ∧ (∀ f, lowering_eq_inv_smul_raising m' R f → lowering_eq_inv_smul_raising m (F R) (T.ρ g⁻¹ f)) ∧
  (∀ x, sequence_index_bound m R x → sequence_index_bound m' (F R) (g • x)) ∧ Ab (F R) fun _ V => m.OrderedFamilyIso V m' g) ∧ (∀ x, sequence_index_bound m R x → Ab R fun _ V => m.WittCoordinateLift V x) ∧
    (m.theta_family_condition ⊤ → Ab (F R) fun _ V => m.theta_family_condition V)
def theta_stabilizer_action_norm_bound : Prop := differential_certificate_induction fun T m R => ∀ (ι : Type) [Fintype ι] (f : T.R) (u : ι → T.R), Fintype.card ι ≤ R → lowering_eq_inv_smul_raising m R f → (∀ i, lowering_eq_inv_smul_raising m R (u i)) →
  ∀ P : ℕ → ValuationSubring ℂ → Prop, (P = fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))) → eventual_valuation_property P → Ab (F R) P
def field_valuation_bound : Prop := differential_certificate_induction fun T m R => ∀ d ≤ R, ∀ X : Set T.X, (∀ x ∈ X, sequence_index_bound m R x) →
  (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ideal_tuple_condition d f → (∀ x ∈ X, T.ev x f = 0) → f = 0) → Ab (F R) fun _ V => mem_of_eval_valuation_lt_one m V d X
def fixed_space_and_image_decomposition : Prop := differential_certificate_induction fun T m R => Ab (F R) fun _ V => ∀ x (k : BoundedLieFiltration) (σ : ℂ ≃+* ℂ), m.WittCoordinateLift V x → m.cartier_image_condition k x →
  (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ a ∈ exists_germ_in_orbit (F R), σ a = a) → σ ∘ smul_mixed_monomial_inl m x = smul_mixed_monomial_inl m x →
    ∀ f, lowering_eq_inv_smul_raising m R f → σ (T.ev x f) = T.ev x f
def tagged_matrix_inverse_separation_condition : Prop := differential_certificate_induction fun T₁ m₁ R => ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) (L : SeparatingLevelCoordinates T T₁), integer_exponent_data m R → iterated_ratio_closure m₁ R m L → Ab (F R) fun _ V =>
  (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧ ∀ y, m₁.WittCoordinateLift V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.WittCoordinateLift V (t • L.l y)
def coordinate_and_size_conditions_comp : Prop := differential_certificate_induction fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ w : List T.G, (∀ g ∈ w, g ∈ E) → IndependentResidueFamily m (F (R + w.length)) m w.prod) →
  (∀ j, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ideal_tuple_condition j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ideal_tuple_condition j f →
    (∀ w : List T.G, w.length ≤ derivation_finset_prod (mem_succ_of_bounded_iteration F) R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0

structure GeneratedFunctionAlgebra (R : ℕ) {T : CompatibleLevelOperators} {D D' : IsHypersurfacePresentation} (o : ProjectiveRealization T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.LevelIndexedCoordinateFamily) (M : ℕ) (m : T.PadicComplexRealization) : Prop where
  sz : HeightGrowthBounds D R ∧ HeightGrowthBounds D' R ∧ Ari_100 M R ∧ entrywise_finite_place_sum m R ∧ ∃ d, WeightedPullbackData D D' d α
  is : Is o α C M m
  compatible_correspondences_of_level : ∀ σ y y' u, (∀ a ∈ exists_germ_in_orbit R, σ a = a) → C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) 1 → ∃ Φ, T.compatible_automorphisms σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.norm_kronecker_eq_mul N, α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α → g ∈ A) → ∀ x x' v,
      C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α (o.pr x)) (trdeg_of_independent_coordinate_polynomials α (o.pr x')) v → ConjugatePeriodLattice (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.orbit_approximation σ Φ A x (s • x')
def simultaneous_projective_realization : Prop := ∀ (D : IsHypersurfacePresentation) R (l : ℕ) (D' : Fin l → IsHypersurfacePresentation) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ), 0 < l → l ≤ R → HeightGrowthBounds D R →
  (∀ i, (∃ d, WeightedPullbackData D (D' i) d (α i)) ∧ HeightGrowthBounds (D' i) R ∧ Ari_100 (M i) R) →
    ∃ (T : CompatibleLevelOperators) (o : ProjectiveRealization T D), ∀ i, ∃ m, GeneratedFunctionAlgebra (F R) o (α i) (S.C (D' i)) (M i) m
def differential_integrality_condition_3 : Prop := ∀ R T D D' (o : ProjectiveRealization T D) α M m, GeneratedFunctionAlgebra R o α (S.C D') M m → (∀ D'' β M' m' g (η : Matrix (Fin (IsHypersurfacePresentation.n D'')) (Fin (IsHypersurfacePresentation.n D')) ℚ), GeneratedFunctionAlgebra R o β (S.C D'') M' m' → IteratedIdealBounds R η →
  η * α = β * o.mat g → IndependentResidueFamily m (F R) m' g) ∧ ∀ y, D'.complex_matrix_function_condition y → dependent_automorphy_entries ℝ R y → ∃ x, trdeg_of_independent_coordinate_polynomials α (o.pr x) = y ∧ sequence_index_bound m (F R) x
def field_tower_derivation_property (P : ∀ (D : IsHypersurfacePresentation) (_ : ℕ) (T : CompatibleLevelOperators), ProjectiveRealization T D → T.PadicComplexRealization → ℕ → Prop) : Prop := ∀ D M T o m R, GeneratedFunctionAlgebra R o 1 (S.C D) M m → P D M T o m R
def RationalSymplecticTransport {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} (ρ : IntegralValuations.ArithmeticProjectorData D 𝔱) (R : ℕ) : Prop := One D 𝔱 ∧ fib_100.finite_index_span_condition 𝔱 R ∧ (∀ i, dependent_automorphy_entries ℂ R (ρ.e i)) ∧ IteratedIdealBounds R (pairing_condition_of_abs_det_le ρ.ω)
def TorsionUniformization_1 (D : IsHypersurfacePresentation) (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) (R : ℕ) : Prop := HeightGrowthBounds D R ∧ integral_matrix_polynomial_bound.ContainsSpecialLinear_1 D c 𝔱 ∧ dependent_automorphy_entries ℝ R c ∧ fib_100.finite_index_span_condition 𝔱 R
def parametrization_local_valuation_condition : Prop := field_tower_derivation_property S fun D _ T o m R => ∀ D₁ M₁ T₁ (o₁ : ProjectiveRealization T₁ D₁) m₁ α (z : complex_coordinate_condition D.n ℝ), GeneratedFunctionAlgebra R o₁ 1 (S.C D₁) M₁ m₁ → IteratedIdealBounds R α → dependent_automorphy_entries ℝ R z →
  Top.AffineLieMorphism D₁ D α z → ThetaOrbitSeparation D₁ D α z → ∃ (T' : CompatibleLevelOperators) (m' : T'.PadicComplexRealization) (e : Ext m₁ m') (L : SeparatingLevelCoordinates T T'), T'.measure_compatibility ∧ entrywise_finite_place_sum m' R ∧ iterated_ratio_closure m' (F R) m L ∧
    (∀ y, o.pr (L.l y) = exists_positive_trace_ratio α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.ideal_tuple_condition j f → D₁.DifferentiablePointGerm fun y => T'.ev (e.x.symm (o₁.sec y)) f
def number_field_valuation_bounds : Prop := ∀ D 𝔱 (ρ : IntegralValuations.ArithmeticProjectorData D 𝔱) M r (w : PadicComplexValuation r) (δ : Fin ρ.r → transform_compatible D.n ℚ) f, One D 𝔱 → 0 < M → 3 ∣ M → r.Prime →
  (∀ σ, Gal_100 w 𝔱 M (ρ.e (σ, 1)) (δ σ)) → D.DifferentiablePointGerm f →
  (∀ t ∈ Submonoid.closure (Set.range δ), ∀ γ ∈ D.norm_kronecker_eq_mul M, f (trdeg_of_independent_coordinate_polynomials t (arithmeticAction_1 γ D.y₀)) = 0) → ∀ y ∈ D.X, f y = 0
def scale_intermediate_field_valuation_condition : Prop := field_tower_derivation_property S fun D _ T o m R => ∀ 𝔱 (ρ : IntegralValuations.ArithmeticProjectorData D 𝔱), RationalSymplecticTransport ρ R → ∃ x, o.pr x = D.y₀ ∧ sequence_index_bound m (F R) x ∧ ∀ d ≤ R, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ,
  T.ideal_tuple_condition d f → (∀ g, IteratedIdealBounds (F R) (o.mat g) → Commute (o.mat g) (pairing_condition_of_abs_det_le ρ.ω) → T.ev (g • x) f = 0) → f = 0
def analytic_polynomial_system_condition : Prop := ∀ D c 𝔱 R, TorsionUniformization_1 D c 𝔱 R → ∃ s : Finset (transform_compatible D.n ℚ), s.card ≤ F R ∧ (∀ a ∈ s, IteratedIdealBounds (F R) a ∧ ∃ d, WeightedPullbackData D D d a) ∧
  subgroup_coefficient_ring (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → WeightedPullbackData D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses g⁻¹ * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses a * D.pm c +
    (1 - D.pm c) * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses g⁻¹ * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses a * (1 - D.pm c)).det = 1
def number_field_valuation_compatibility_1 : Prop := ∀ D c 𝔱 R r (w : PadicComplexValuation r) m h δ, TorsionUniformization_1 D c 𝔱 R → r.Prime → r ≤ R → WeightedPullbackData D D r δ → Gal_100 w 𝔱 m h δ → IteratedIdealBounds (F R) δ
def scale_valuation_extension_condition : Prop := ∀ (D : IsHypersurfacePresentation) M R, HeightGrowthBounds D R → Ari_100 M R → D.ultrafilter_bounded ⊤ D.y₀ → ∀ i, ∃ (s : Finset (matrix_transformation_group D.n)) (c : matrix_transformation_group D.n → ℚ),
  (∀ γ ∈ s, γ ∈ D.norm_kronecker_eq_mul M ∧ is_dependent_over_set (F R) (c γ)) ∧ ad D.L ℚ (Pi.single i 1) = ∑ γ ∈ s, c γ • inv_height_bound_iff_mul_mem γ
open NumberField in
def power_series_local_valuation_condition : Prop := ∀ R (L : BoundedLieFiltration) [NumberField L] [IsTotallyComplex L] (m : ℕ), ContainsSpecialLinear_1 R → L ≤ exists_germ_in_orbit R → 0 < m → m ≤ R → AnalyticParametrization (F R) fun p _ =>
  ∀ w : Ideal (𝓞 L), w.IsMaximal → (p : 𝓞 L) ∈ w → ∃ a, Ideal.span {a} = w ∧ (m : 𝓞 L) ∣ a - 1
def rational_box_arithmetic_condition : Prop := ∀ D c 𝔱 m R, TorsionUniformization_1 D c 𝔱 R → 0 < m → m ≤ R → AnalyticParametrization (F R) fun _ v => ∀ h, has_scaled_derivative_denominators 𝔱 h → ∃ δ, Gal_100 v 𝔱 m h δ
def parametrization_local_height_condition : Prop := ∀ R, ContainsSpecialLinear_1 R → (subgroup_coefficient_ring (F R) fun p v => (∀ a ∈ exists_germ_in_orbit R, v.V.valuation a < 1 → a / p ∈ v.V) ∧
  ∀ σ, section_coordinate_condition v.V 1 σ ∨ (WeightFiltrationSplitting (exists_germ_in_orbit R) v.V p ∧ section_coordinate_condition v.V p σ) → ∀ a ∈ exists_germ_in_orbit R, σ a = a) ∧ ∃ (r : ℕ) (w : PadicComplexValuation r), r.Prime ∧ R < r ∧ r ≤ F R ∧ WeightFiltrationSplitting (exists_germ_in_orbit R) w.V r
def parametrization_local_field_condition : Prop := ∀ (D : IsHypersurfacePresentation) c M R, HeightGrowthBounds D R → Ari_100 M R → D.complex_matrix_function_condition c → dependent_automorphy_entries ℝ R c → ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ exists_germ_in_orbit (F R), σ a = a) →
  σ ((S.C D).ζ 3) = (S.C D).ζ 3 ∧ (∃ u, (S.C D).GaloisLevelCompatibility σ c c u) ∧ ∀ u, (S.C D).GaloisLevelCompatibility σ c c u → ConjugatePeriodLattice M (u M) 1
def valuation_hypothesis : Prop := ∀ (D : IsHypersurfacePresentation) q R β, HeightGrowthBounds D R → q ≤ R → WeightedPullbackData D D q β → ∃ γ ∈ D.norm_kronecker_eq_mul 3, IteratedIdealBounds (F R) (pairing_condition_of_abs_det_le γ.1 * β)

def even_theta_integrality : Prop := ∀ D D' R, HeightGrowthBounds D R → HeightGrowthBounds D' R → subgroup_coefficient_ring (F R) fun p v =>
  (∀ M ∈ filtered_action_condition D.n p, SublatticeShiftAndTailConditions v (S.C D) (3 * M) 0 ∧ ∀ d ∈ filtered_action_condition D.n p, graded_family_bound_2 v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, WeightedPullbackData D D' d α → admissible_real_coordinates v (S.C D) y → admissible_real_coordinates v (S.C D') (trdeg_of_independent_coordinate_polynomials α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → admissible_real_coordinates v (S.C D) y
def algebraic_ratio_approximation : Prop := ∀ D c 𝔱 m R, TorsionUniformization_1 D c 𝔱 R → 0 < m → m ≤ R → (subgroup_coefficient_ring (F R) fun p v => ∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧
  AnalyticParametrization (F R) fun r _ => AnalyticParametrization (F (R + r)) fun _ v => ∃ δ, AdjointReductionConditions v (S.C D) r (3 * m) c 𝔱 δ
open integral_matrix_polynomial_bound in
def uniform_valuative_condition (Z : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K N}, ℕ → Set (IntegerRingDomain C s K N) → Prop) : Prop := ∀ D c 𝔱 m R, TorsionUniformization_1 D c 𝔱 R → 0 < m → m ≤ R →
  ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : finite_scale_index.multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ) (r N₀ : ℕ) (K : BoundedLieFiltration) (𝒢 : Set (IntegerRingDomain (S.C D) s K N₀)), scaled_measure_family.weighted_lie_basis_condition s H μ ∧ projective_point_field_condition s.L (F R) ∧
    r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ N₀ ≤ F R ∧ K ≤ exists_germ_in_orbit (F R) ∧ Z (F R) 𝒢 ∧ IsFiniteOrbitCover (S.C D) s 𝒢 ∧
    ∀ (p : ℕ) [Fact p.Prime], F R < p → ∀ v : PadicComplexValuation p, (∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧ (WeightFiltrationSplitting K v.V p →
      ∃ δ, AdjointReductionConditions v (S.C D) r (3 * m) c 𝔱 δ ∧ (CartierOperator v → ∃ 𝒜 Φ, QuadraticCoverEstimates v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end PolynomialMethods.M

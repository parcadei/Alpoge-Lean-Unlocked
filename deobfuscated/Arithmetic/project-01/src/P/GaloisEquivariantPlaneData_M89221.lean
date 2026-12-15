import P.ValuationReductionLaws_M50898
import P.WeightedPolynomialBound_M62731

noncomputable section

open Polynomial IntermediateField

namespace SmoothHypersurfaces_1

def preserves_valuation_subring {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ : Ω → Ω) : Prop := ∀ x ∈ O, O.valuation (σ x - x) < 1

def mem_and_fixed_by_compatible_automorphisms {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : Set K) (y : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → ∀ σ : Ω ≃ₐ[K] Ω, preserves_valuation_subring O σ → σ y = y

def ArithmeticChartSizeBound (K : Type) [Field K] : Prop := ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K) (r : ℕ),
  T.Finite → ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧
    ∀ y : Ω, (minpoly K y).natDegree ≤ r → mem_and_fixed_by_compatible_automorphisms T y → y ∈ M

def rational_function_intermediate_field (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] : IntermediateField (RatFunc k) Ω :=
  adjoin (RatFunc k) {c : Ω | IsAlgebraic k c}

def height_condition_2 : Prop := ∀ (K E Ω : Type) [Field K] [Field E] [CharZero E] [Field Ω] [Algebra K E] [Algebra K Ω]
  [Algebra E Ω] [IsScalarTower K E Ω] [IsAlgClosure E Ω] (h_loc_21430 : ValuationSubring E) (σ₀ : E ≃ₐ[K] E), preserves_valuation_subring h_loc_21430 σ₀ →
    ∃ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω), O.comap (algebraMap E Ω) = h_loc_21430 ∧ preserves_valuation_subring O σ ∧
      ∀ x, σ (algebraMap E Ω x) = algebraMap E Ω (σ₀ x)

def LieWeightReduction : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K)
  (s : Finset Ω), (∀ y ∈ s, mem_and_fixed_by_compatible_automorphisms T y) → ∃ M : IntermediateField K Ω, M = adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) ∧
    FiniteDimensional K M ∧ IsGalois K M ∧ Module.finrank K M ≤ ∏ y ∈ s, (minpoly K y).natDegree.factorial ∧
    (∀ y ∈ M, mem_and_fixed_by_compatible_automorphisms T y) ∧
      ∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap K M t ∈ O) → ∀ σ : M ≃ₐ[K] M, preserves_valuation_subring O σ → σ = 1

def rational_arithmetic_chart_size_bound : Prop := ArithmeticChartSizeBound ℚ

def degree_filtration_condition : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [Algebra K₀ K] [FiniteDimensional K₀ K],
  ArithmeticChartSizeBound K₀ → ArithmeticChartSizeBound K

def GaloisEquivariantPlaneData : Prop := ∀ S : Set ℂ, S.Finite →
  (∃ (s : ℕ) (U : Fin s → Set ℂ), (∀ a, IsOpen (U a) ∧ Convex ℝ (U a)) ∧ ⋃ a, U a = Sᶜ) ∧
  ∀ (f : ℂ → ℂ) (P : ℂ[X][X]), DifferentiableOn ℂ f Sᶜ → P.Monic → (∀ t ∉ S, P.eval₂ (evalRingHom t) (f t) = 0) →
    ∃ p : ℂ[X], ∀ t ∉ S, f t = p.eval t

structure Isc_100 (k : Type) {B G : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G]
    (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ) : Prop where
  transcendental_1 : Transcendental k x
  fixed : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}
  free : ∀ (φ : B →ₐ[k] ℂ) (g : G), φ x ∈ V → (∀ b, φ (ρ g b) = φ b) → g = 1

def is_analytic_evaluation {k B : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] (x : B) (U : Set ℂ)
    (Φ : ℂ → B →ₐ[k] ℂ) : Prop := (∀ t ∈ U, Φ t x = t) ∧ ∀ b, DifferentiableOn ℂ (fun t => Φ t b) U

def analytic_charts_and_fiber_transitivity : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ), Isc_100 k ρ x V →
  (∀ t ∈ V, ∃ (U : Set ℂ) (Φ : ℂ → B →ₐ[k] ℂ), IsOpen U ∧ t ∈ U ∧ is_analytic_evaluation x U Φ) ∧
    ∀ φ ψ : B →ₐ[k] ℂ, φ x ∈ V → ψ x = φ x → ∃ g, ∀ b, ψ b = φ (ρ g b)

def valuative_extension_condition : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V U : Set ℂ), Isc_100 k ρ x V → IsOpen U → Convex ℝ U → U ⊆ V →
  (U.Nonempty → ∃ Φ : ℂ → B →ₐ[k] ℂ, is_analytic_evaluation x U Φ) ∧
    ∀ Φ Ψ : ℂ → B →ₐ[k] ℂ, is_analytic_evaluation x U Φ → is_analytic_evaluation x U Ψ → ∃ g, ∀ t ∈ U, ∀ b, Ψ t b = Φ t (ρ g b)

def intermediate_valuation_hypothesis_1 : Prop := ∀ S : Set ℂ, S.Finite → ∃ s : ℕ, ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B]
  [Algebra k B] [Group G] [Finite G] (ρ : G →* B ≃ₐ[k] B) (x : B), Isc_100 k ρ x Sᶜ → ∃ g : Fin s → G, ∀ b,
    (∀ i, ρ (g i) b = b) → ∃ p : ℂ[X], ∀ t ∉ S, ∃ φ : B →ₐ[k] ℂ, φ x = t ∧ φ b = p.eval t

def exists_automorphisms_detecting_rationality : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ s : ℕ,
    ∀ (M : IntermediateField (RatFunc k) Ω) [FiniteDimensional (RatFunc k) M] [IsGalois (RatFunc k) M],
      (∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap (RatFunc k) M t ∈ O) →
        ∀ σ : M ≃ₐ[RatFunc k] M, preserves_valuation_subring O σ → σ = 1) →
      ∃ g : Fin s → M ≃ₐ[RatFunc k] M, ∀ y : M, (∀ i, g i y = y) → (y : Ω) ∈ rational_function_intermediate_field k Ω

def generated_subgroup_card_bound : Prop := ∀ s r : ℕ, ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G] (g : Fin s → G),
  (∀ a : G, a ≠ 1 → ∃ (X : Type) (_ : Finite X) (f : G →* Equiv.Perm X), Nat.card X ≤ r ∧ f a ≠ 1) →
    Nat.card (Subgroup.closure (Set.range g)) ≤ b

def GeometricReductionHypotheses : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)) (r : ℕ), T.Finite →
    ∃ s : Finset Ω, (∀ y ∈ s, mem_and_fixed_by_compatible_automorphisms T y) ∧ ∀ y : Ω, (minpoly (RatFunc k) y).natDegree ≤ r → mem_and_fixed_by_compatible_automorphisms T y →
      y ∈ adjoin (RatFunc k) (s : Set Ω) ⊔ rational_function_intermediate_field k Ω

def absolute_value_valuation_compatibility_1 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ T' : Set k,
    T'.Finite ∧ ∀ c : algebraicClosure k Ω, (mem_and_fixed_by_compatible_automorphisms T (c : Ω) → mem_and_fixed_by_compatible_automorphisms T' c) ∧
      (minpoly k c).natDegree = (minpoly (RatFunc k) (c : Ω)).natDegree

def mem_sup_adjoin_algebraic_intersection : Prop := ∀ (k K Ω : Type) [Field k] [CharZero k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower k K Ω] [IsAlgClosed Ω] (M₁ M₂ : IntermediateField K Ω) (y : Ω), M₁ ≤ M₂ → y ∈ M₂ →
    y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c} → y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c ∧ c ∈ M₂}

def equivariant_valuation_extension_condition : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ], ArithmeticChartSizeBound k → ArithmeticChartSizeBound (RatFunc k)

def period_valuation_condition : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → ArithmeticChartSizeBound K

def weighted_order_bound : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → iterated_derivative_bound O F → iterated_derivative_bound O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

def intermediate_valuation_hypothesis : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (F : MvPolynomial (Fin n) L), 3 ≤ d → F.IsHomogeneous d →
  IsSmoothForm_1 F → {g : GL (Fin n) L | subst g.val F = F}.Finite

def valuation_extension_hypothesis_3 : Prop := ∀ (n d : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Set K) (𝓕 : Set (MvPolynomial (Fin n) K)), 3 ≤ d → ArithmeticChartSizeBound K → T.Finite →
  (∀ F ∈ 𝓕, F.IsHomogeneous d ∧ ∀ O : ValuationSubring K, T ⊆ O → iterated_derivative_bound O F) →
  (∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, ∃ g : GL (Fin n) Ω,
    MvPolynomial.map (algebraMap K Ω) F' = subst g.val (MvPolynomial.map (algebraMap K Ω) F)) →
      ∃ s ⊆ 𝓕, s.Finite ∧ ∀ F ∈ 𝓕, ∃ F₀ ∈ s, ∃ γ : GL (Fin n) K, F = subst γ.val F₀

structure ValuationHullHypotheses : Prop where
  structural_compatibility : height_condition_2
  hull : height_condition_2 → LieWeightReduction
  rational_ring_identity : dedekind_extension_property → LieWeightReduction → rational_arithmetic_chart_size_bound
  algebra_compatibility_3 : degree_filtration_condition
  energy_gap_le_perturbed_norm_sq : GaloisEquivariantPlaneData
  finite_type_identity_1 : analytic_charts_and_fiber_transitivity
  differential_continuity_2 : analytic_charts_and_fiber_transitivity → valuative_extension_condition
  monodromy : GaloisEquivariantPlaneData → valuative_extension_condition → intermediate_valuation_hypothesis_1
  generation : intermediate_valuation_hypothesis_1 → exists_automorphisms_detecting_rationality
  natural_group_identity : generated_subgroup_card_bound
  pointwise_stabilizer_1 : LieWeightReduction → exists_automorphisms_detecting_rationality → generated_subgroup_card_bound → GeometricReductionHypotheses
  constants : height_condition_2 → absolute_value_valuation_compatibility_1
  irrational : mem_sup_adjoin_algebraic_intersection
  rational_algebra_identity : LieWeightReduction → GeometricReductionHypotheses → absolute_value_valuation_compatibility_1 → mem_sup_adjoin_algebraic_intersection → equivariant_valuation_extension_condition
  smooth_hypersurface_condition : rational_arithmetic_chart_size_bound → degree_filtration_condition → equivariant_valuation_extension_condition → period_valuation_condition
  height_bound_of_log_estimate : substitution_and_coefficient_derivation_laws → weighted_order_bound
  polynomial_result : substitution_and_coefficient_derivation_laws → weighted_order_bound → intermediate_valuation_hypothesis
  valuation_eq : substitution_and_coefficient_derivation_laws → weighted_order_bound → intermediate_valuation_hypothesis → valuation_extension_hypothesis_3
  generated : substitution_and_coefficient_derivation_laws → shafarevich_finiteness_1 → period_valuation_condition → weighted_order_bound → valuation_extension_hypothesis_3 → Quantitative_1.WeightedPolynomialBound

theorem weighted_bound_and_field_condition (l : ValuationHullHypotheses) (s : substitution_and_coefficient_derivation_laws) (t : dedekind_extension_property) (p : shafarevich_finiteness_1) : period_valuation_condition ∧ Quantitative_1.WeightedPolynomialBound :=
  have h := l.hull l.structural_compatibility
  have a := l.smooth_hypersurface_condition (l.rational_ring_identity t h) l.algebra_compatibility_3 (l.rational_algebra_identity h (l.pointwise_stabilizer_1 h
    (l.generation (l.monodromy l.energy_gap_le_perturbed_norm_sq (l.differential_continuity_2 l.finite_type_identity_1))) l.natural_group_identity) (l.constants l.structural_compatibility) l.irrational)
  ⟨a, l.generated s p a (l.height_bound_of_log_estimate s) (l.valuation_eq s (l.height_bound_of_log_estimate s) (l.polynomial_result s (l.height_bound_of_log_estimate s)))⟩

end SmoothHypersurfaces_1

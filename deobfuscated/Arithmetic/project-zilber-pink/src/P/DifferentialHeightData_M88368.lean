import P.InvariantSiegelFamily_M82902

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
open scoped Classical

variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (V : ValuationSubring ℂ)
abbrev InvariantTensorStabilizer (T : CompatibleLevelOperators) := T.R ≃ₐ[Alg_100] T.R
abbrev determinant_product_equations (T : CompatibleLevelOperators) := T.R →ₐ[Alg_100] ZeroFreePolydisc T ℂ
def Ari_100 (A : Subgroup T.G) : Prop := A ∈ T.Op ∧ A ≤ m.Γ ∧ (A.subgroupOf m.Γ).Normal
abbrev exists_alg_equiv_of_fixed_values (g : T.G) (A : Subgroup T.G) : Subgroup T.G := A.comap (MulAut.conj g).toMonoidHom
structure monodromy_comparison_condition (q : ℕ) (s : ℂˣ) (g : T.G) (Φ : InvariantTensorStabilizer T) (x : T.X) (I : FiniteRelationWitnesses m) (τ : determinant_product_equations T) : Prop where
  exists_maximal_ideal_of_valuation : valuation_relation_condition m V x I τ ∧ m.cartier_image_condition Alg_100 x
  pb : Int_100 s g Φ ∧ s • g • x = x
  fr : ∀ i, CompatibleRingLift V (τ (Φ (m.z i))) ∧ ∀ j, WeightedIrreducibilityBounds V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def section_coordinate_condition (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a ^ q) < 1
def induced_specialization (σ : ℂ ≃+* ℂ) (Ψ : T.R ≃+* T.R) (A : Subgroup T.G) (x : T.X) : Prop :=
  T.compatible_automorphisms σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧ (∀ f, Ψ f ∈ T.exists_base_coordinates_of_galois_stable_line A ↔ f ∈ T.exists_base_coordinates_of_galois_stable_line A) ∧ T.orbit_approximation σ Ψ A x x
def DifferentialHeightData (τ : determinant_product_equations T) (w : ValuationSubring T.Ω) : Prop :=
  m.ValuationIntegralityCriterion V w ∧ ∀ f, CompatibleRingLift V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ WeightedIrreducibilityBounds V (τ f))
def power_series_evaluation_condition (w : ValuationSubring T.Ω) (A : Subgroup T.G) (y : T.X) : Prop :=
  m.WittCoordinateLift V y ∧ ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → V.valuation (T.ev y f) < 1
def BoundedProductRing (Φ : InvariantTensorStabilizer T) (A : Subgroup T.G) (y : T.X) : Prop := ∃ e ∈ m.B V A, V.valuation (T.ev y e) = 1 ∧ ∀ i, e * Φ (m.z i) ∈ m.B V A

namespace admissible_weight
def valuative_polynomial_condition : Prop := bounded_product_principle fun _ m V p => ∀ A, Ari_100 m A → ¬ p ∣ A.relIndex m.Γ → m.SplitInvariantFrame V A
def valuation_condition_1 : Prop := ∀ (T : CompatibleLevelOperators) (m m' : T.PadicComplexRealization) V p (g : T.G) A A', T.measure_compatibility → PairedRepresentationBounds m V p → PairedRepresentationBounds m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.SplitInvariantFrame V A →
  m'.SplitInvariantFrame V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.WittCoordinateLift V (s • x)) ↔ ∃ s : ℂˣ, m'.WittCoordinateLift V (s • g • x)) → m.OrderedFamilyIso V m' g
def local_coordinate_bound_of_large_subset : Prop := ∀ (T : CompatibleLevelOperators) (m m' : T.PadicComplexRealization), (∀ g, eventual_valuation_property fun _ V => m.OrderedFamilyIso V m' g) ∧ ∀ x, m.cartier_image_condition Alg_100 x → eventual_valuation_property fun _ V => m.WittCoordinateLift V x
def polynomial_valuation_condition_12 : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization), T.measure_compatibility → eventual_valuation_property fun p V => PairedRepresentationBounds m V p
end admissible_weight

def analytic_polynomial_bound_condition_1 : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) A, A ∈ T.Op → (∀ (L : Type) [CommRing L] [IsDomain L] (a b : T.R →+* L) B, B ≤ m.Γ →
    (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line B, a f = b f) → ∃ γ ∈ B, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, a f = b (T.ρ γ f)) ∧
  ∀ a : T.R →ₐ[Alg_100] ℂ, (∃ c ∈ m.χ, a (m.compare_compatible_matrix_images c) ≠ 0) → ∃ y, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, a f = T.ev y f
def valuation_subextension_condition_1 : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) A, Ari_100 m A → ∀ c ∈ m.χ, ∃ (N l : ℕ) (d : Fin l → ℕ) (a b : Fin l → T.R),
  (∀ i, a i ∈ T.exists_base_coordinates_of_galois_stable_line A ∧ b i ∈ T.exists_base_coordinates_of_galois_stable_line A ∧ T.ideal_tuple_condition (d i) (a i)) ∧ ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (b i) = if γ ∈ A then m.compare_compatible_matrix_images c ^ N else 0
def number_field_minpoly_condition_3 : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) (E : Set T.R) f, E.Finite → (∀ γ ∈ m.Γ, (∀ e ∈ E, T.ρ γ e = e) → T.ρ γ f = f) →
  T.ι f ∈ AffineLieMorphism T ⊤ (.range m.z ∪ E)
def intermediate_field_continuity_condition_3 : Prop := bounded_product_principle fun T m V _ => ∀ A x I τ, A ∈ T.Op → A ≤ m.Γ → valuation_relation_condition m V x I τ → ∀ τ' : determinant_product_equations T,
  (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, constantCoeff (τ' f) = T.ev x f) → (∀ b, τ' (m.z (I b)) = τ (m.z (I b))) → ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, τ' f = τ f
def valued_extension_condition_9 : Prop := bounded_product_principle fun T m V _ => ∀ x I τ, valuation_relation_condition m V x I τ → (m.cartier_image_condition Alg_100 x → ∀ f a, coeff a (τ f) ∈ Alg_100) ∧
  ∀ σ Ψ, ∀ A ∈ T.Op, A ≤ m.Γ → T.compatible_automorphisms σ Ψ → (∀ i, Ψ (m.z i) = m.z i) → T.orbit_approximation σ Ψ A x x → ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A,
    τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f)
def compatible_ring_lift_of_mul_pow : Prop := ∀ (V : ValuationSubring ℂ) (r : ℕ) (F d : MvPowerSeries (Fin r) ℂ), d ≠ 0 → (∀ a, coeff a F ∈ Alg_100 ∧ coeff a d ∈ Alg_100) →
  (∀ n, CompatibleRingLift V (d * F ^ n)) → CompatibleRingLift V F
def differential_height_valuation_condition : Prop := bounded_product_principle fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.SplitInvariantFrame V A → (∀ x I τ, valuation_relation_condition m V x I τ → ∀ f ∈ m.B V A, CompatibleRingLift V (τ f)) ∧
  ∀ (L : Type) [CommRing L] [IsDomain L] (𝔪 : Ideal L) (a b : m.B V A →+* L), 𝔪 ≠ ⊤ → (∀ f, f.1 ∈ m.A V ⊤ → a f = b f) →
    (∃ c ∈ m.χ, ∀ f, f.1 = m.compare_compatible_matrix_images c → IsUnit (a f)) → (∀ f, a f - b f ∈ 𝔪) → a = b
def intermediate_field_valuation_condition_2 : Prop := bounded_product_principle fun T m V _ => m.B V m.Γ = m.A V ⊤ ∧ ∀ A f, (f ∈ m.B V A ↔ f ∈ T.exists_base_coordinates_of_galois_stable_line A ∧ IsIntegral (m.A V ⊤) f) ∧
  (f ∈ m.B V A → ∃ (N : ℕ) (u : ℕ → T.R), (∀ j, T.ideal_tuple_condition j (u j) ∧ u j ∈ m.B V A) ∧ f = ∑ j ∈ Finset.range N, u j)
def intermediate_field_valuation_condition_10 : Prop := bounded_product_principle fun _ m V _ => ∀ x I τ, valuation_relation_condition m V x I τ → ∃ w, DifferentialHeightData m V τ w
def intermediate_field_valuation_bounds : Prop := bounded_product_principle fun T m V _ => ∀ w, m.ValuationIntegralityCriterion V w → ∀ A ∈ T.Op, ∀ y, m.WittCoordinateLift V y → ∃ γ ∈ m.Γ, power_series_evaluation_condition m V w A (γ • y)

def split_invariant_frame_condition : Prop := bounded_product_principle fun T m V _ => ∀ x I τ, valuation_relation_condition m V x I τ → m.cartier_image_condition Alg_100 x → ∀ E : Finset T.R,
  (∀ f ∈ E, ∀ γ ∈ m.Γ, CompatibleRingLift V (τ (T.ρ γ f))) → ∃ A, Ari_100 m A ∧ m.SplitInvariantFrame V A ∧ ∀ f ∈ E, f ∈ T.exists_base_coordinates_of_galois_stable_line A
def bounded_tower_monodromy_comparison : Prop := holds_in_bounded_towers fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ, Inv_100 p r x s δ Φ φ →
  (∀ j l, (List.ofFn φ).prod (r (projective_filtration_family m V j) / r (projective_filtration_family m V l)) = (r (projective_filtration_family m V j) / r (projective_filtration_family m V l)) ^ p) → ∀ (t : ℂˣ) I τ,
    valuation_relation_condition m V (t • x) I τ → m.cartier_image_condition Alg_100 (t • x) → ∃ s' Φ', monodromy_comparison_condition m V p s' (List.ofFn δ).prod Φ' (t • x) I τ

def differential_height_family_condition : Prop := bounded_product_principle fun T m V p => ∀ s g Φ x I τ A, monodromy_comparison_condition m V p s g Φ x I τ → Ari_100 m A →
  (∀ γ ∈ m.Γ, (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) → m.SplitInvariantFrame V A
def derivation_tower_condition (P : ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) (_ : ValuationSubring ℂ) (_ : ℕ) (_ : ℂˣ) (_ : T.G) (_ : InvariantTensorStabilizer T) (_ : determinant_product_equations T)
    (_ : ℂ ≃+* ℂ) (_ : T.R ≃+* T.R), Subgroup T.G → Prop) : Prop := bounded_product_principle fun T m V p => ∀ (e : ℕ) s g Φ x I τ σ Ψ A,
  monodromy_comparison_condition m V (p ^ e) s g Φ x I τ → section_coordinate_condition V (p ^ e) σ → induced_specialization m σ Ψ A x → Ari_100 m A → m.SplitInvariantFrame V A → P T m V (p ^ e) s g Φ τ σ Ψ A
def ring_lift_and_power_comparison_condition : Prop := derivation_tower_condition fun T m V q _ _ Φ τ _ Ψ A => (∀ f, Ψ f ∈ m.B V A ↔ f ∈ m.B V A) ∧ ∀ j, ∀ f ∈ m.B V A, T.ideal_tuple_condition j f →
  CompatibleRingLift V (τ (Φ (Ψ f))) ∧ ∀ i, WeightedIrreducibilityBounds V (τ (m.z i ^ (q * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ q))
def even_theta_relations_condition : Prop := derivation_tower_condition fun T m V _ _ g _ _ _ Ψ A => m.theta_family_condition V → ∀ γ ∈ m.Γ, ∃ d ∈ m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ,
  d⁻¹ * γ ^ (reindex_sigma_of_admissible m m g).factorial ∈ A ∧ ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, Ψ (T.ρ d f) = T.ρ (g * d * g⁻¹) (Ψ f)
def even_theta_relations_condition_2 : Prop := derivation_tower_condition fun T m V q s g Φ τ σ Ψ A => ∀ w A' y y', DifferentialHeightData m V τ w → A' ≤ A ⊓ exists_alg_equiv_of_fixed_values g A → power_series_evaluation_condition m V w A' y → m.WittCoordinateLift V (s • g • y) →
  BoundedProductRing m V Φ A' y → T.orbit_approximation σ Ψ A y y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev y f) - T.ev y f ^ q) < 1) →
    ∃ t : ℂˣ, m.ConjugatePeriodLattice V A (t • g • y) y'

variable {m} in
def mollify_support_and_fderiv (x : T.X) (I : FiniteRelationWitnesses m) (τ : determinant_product_equations T) (F : InvariantTensorStabilizer T) : Matrix (Fin T.n) (Fin T.n) ℂ := of fun b c =>
  coeff (.single c.succ 1) (τ (F (m.z (I b.succ)))) - T.ev x (m.z (I b.succ)) * coeff (.single c.succ 1) (τ (F (m.z (I 0))))
def ThetaOrbitSeparation (p : ℕ) (Φ : InvariantTensorStabilizer T) (τ : determinant_product_equations T) : Prop := ∀ i j a, coeff a (τ (Φ (m.z i) * m.z j ^ p - Φ (m.z j) * m.z i ^ p)) / p ∈ V
def prime_ideal_condition_9 : Prop := bounded_product_principle fun T m V _ => ∀ x I τ v, valuation_relation_condition m V x I τ → T.ev x (m.z (I 0)) = 1 → FiniteComparisonData m x v → ∃ P : Matrix _ _ ℂ, P.det ≠ 0 ∧
  ∀ s g F (l : Fin T.n → ℂ), Int_100 s g F → s • g • x = x → (∀ i f, v i (F f) = l i * v i f) → mollify_support_and_fderiv x I τ F * P = P * diagonal l
def div_prime_mem_of_fixed : Prop := ∀ (V : ValuationSubring ℂ) (p : ℕ) (a : ℂ), p.Prime → V.valuation p < 1 → a ∈ Alg_100 → V.valuation a < 1 →
  (∀ σ, section_coordinate_condition V 1 σ → σ a = a) → a / p ∈ V
def arithmetic_valuation_condition_2 : Prop := ∀ (V : ValuationSubring ℂ) (p r : ℕ) (π : ℂ) (ψ : Fin r → MvPowerSeries (Fin r) ℂ) (S₀ : Fin r → ℂ)
  (𝒪 : Subring (MvPowerSeries (Fin r) ℂ)), p.Prime → V.valuation p < 1 → π ^ (p - 1) = -p →
  (∀ F, F ∈ 𝒪 ↔ CompatibleRingLift V F ∧ ∀ a, coeff a F ∈ Alg_100) → (∀ b, ψ b ∈ 𝒪 ∧ constantCoeff (ψ b) = 0 ∧ S₀ b ∈ V ∧ S₀ b ∈ Alg_100 ∧
    V.valuation (S₀ b ^ p - ∑ c, coeff (.single c 1) (ψ b) * S₀ c) < 1) →
  V.valuation (of fun b c => coeff (.single c 1) (ψ b)).det = 1 → ∃ ε : 𝒪 →+* ℂ, (∀ F a, F.1 = C a → ε F = a) ∧
    (∀ F G : 𝒪, F.1 = subst (fun b => MvPowerSeries.X b ^ p + p • ψ b) G.1 → ε F = constantCoeff G.1) ∧ ∀ F, ε F ∈ Alg_100 →
      V.valuation ((ε F - constantCoeff F.1) / π - ∑ c, coeff (.single c 1) F.1 * S₀ c) < 1
def differential_height_field_valuation_condition : Prop := bounded_product_principle fun T m V p => ∀ s g Φ x I τ A (π : ℂ) (S₀ : Fin T.n → ℂ), monodromy_comparison_condition m V p s g Φ x I τ → ThetaOrbitSeparation m V p Φ τ →
  T.ev x (m.z (I 0)) = 1 → V.valuation ((p : ℂ)⁻¹ • mollify_support_and_fderiv x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ → (∀ f ∈ m.B V A, CompatibleRingLift V (τ f)) →
  π ^ (p - 1) = -p → (∀ b, S₀ b ∈ V ∧ S₀ b ∈ Alg_100 ∧ V.valuation (S₀ b ^ p - (((p : ℂ)⁻¹ • mollify_support_and_fderiv x I τ Φ) *ᵥ S₀) b) < 1) →
  ∃ y, (∃ a ∈ A, ∃ t : ℂˣ, t • g • y = a • x) ∧ m.cartier_image_condition Alg_100 y ∧ ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, CompatibleRingLift V (τ f) →
    V.valuation ((T.ev y f - T.ev x f) / π - ∑ c : Fin T.n, coeff (.single c.succ 1) (τ f) * S₀ c) < 1
def valuation_restriction_principle : Prop := bounded_product_principle fun T m V p => ∀ s g Φ x I τ A (π : ℂ) s' θ Θ σ, monodromy_comparison_condition m V p s g Φ x I τ → ThetaOrbitSeparation m V p Φ τ → T.ev x (m.z (I 0)) = 1 →
  V.valuation ((p : ℂ)⁻¹ • mollify_support_and_fderiv x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ ⊓ exists_alg_equiv_of_fixed_values θ m.Γ → (∀ f ∈ m.B V A, CompatibleRingLift V (τ f)) → π ^ (p - 1) = -p →
  Int_100 s' θ Θ → s' • θ • x = x → (∀ i, CompatibleRingLift V (τ (Θ (m.z i)))) → section_coordinate_condition V 1 σ → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
  (∀ a ∈ A, ∃ t : ℂ, ∀ i, σ (T.ev (g⁻¹ • a • x) (m.z i)) = t * T.ev (θ • g⁻¹ • a • x) (m.z i)) →
    ∀ b c, V.valuation (mollify_support_and_fderiv x I τ Θ b c - if b = c then σ π / π else 0) < 1

def padic_matrix_polynomial_condition (Δ : Subgroup T.G) (x : T.X) (f : T.R) : Prop := ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → V.valuation (T.ev (t • η • x) f) < 1
def polynomial_ideal_point_set_condition (Δ : Subgroup T.G) (x : T.X) : Prop := ∀ a : m.A V ⊤, padic_matrix_polynomial_condition V Δ x a.1 → a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤
def lie_index_condition (f : T.R) : Prop := ∀ w, m.ValuationIntegralityCriterion V w → w.valuation (T.ι f) < 1
def preserves_product_and_polynomial (Δ : Subgroup T.G) : Prop := ∀ η ∈ Δ, m.OrderedFamilyIso V m η ∧ ∀ y I τ, valuation_relation_condition m V y I τ → ∀ i, CompatibleRingLift V (τ (T.ρ η (m.z i)))
def ideal_point_of_small_linear_coeffs : Prop := bounded_product_principle fun T m V _ => ∀ Δ x I τ, preserves_product_and_polynomial m V Δ → valuation_relation_condition m V x I τ → (∀ j, ∀ f ∈ m.B V ⊥, T.ideal_tuple_condition j f →
  (∀ y I τ, valuation_relation_condition m V y I τ → CompatibleRingLift V (τ f)) → padic_matrix_polynomial_condition V Δ x f → ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → polynomial_ideal_point_set_condition m V Δ x
def differential_height_valuation_extension : Prop := bounded_product_principle fun T m V _ => (∀ f ∈ m.B V ⊥, lie_index_condition m V f → ∀ y, m.WittCoordinateLift V y → V.valuation (T.ev y f) < 1) ∧
  ∀ Δ x, preserves_product_and_polynomial m V Δ → m.Γ ≤ Δ → m.WittCoordinateLift V x → polynomial_ideal_point_set_condition m V Δ x → (∀ f ∈ m.B V ⊥, padic_matrix_polynomial_condition V Δ x f → lie_index_condition m V f) ∧
    (m.theta_family_condition V → m.cartier_image_condition Alg_100 x → ∀ Δ' : Subgroup T.G, Δ'.relIndex Δ ≠ 0 → ∀ f ∈ m.B V ⊥, ∀ f' ∈ m.B V ⊥,
      (∀ y I τ, valuation_relation_condition m V y I τ → m.cartier_image_condition Alg_100 y → CompatibleRingLift V (τ f) ∧ CompatibleRingLift V (τ f')) → padic_matrix_polynomial_condition V Δ' x (f * f') → lie_index_condition m V f ∨ lie_index_condition m V f')
structure SeparatingLevelCoordinates (T T₁ : CompatibleLevelOperators) where
  l : T₁.X → T.X
  N : ℕ
  lam : Fin N → T.R →ₐ[Alg_100] T₁.R
  s : Fin N → T₁.X → ℂ
  b : ℕ
  ev : 0 < b ∧ ∀ a j f, T.ideal_tuple_condition j f → T₁.ideal_tuple_condition (b * j) (lam a f) ∧ ∀ y, T₁.ev y (lam a f) = s a y ^ j * T.ev (l y) f
  local_orbit_comparison : ∀ y, ∃ a, s a y ≠ 0
def tagged_matrix_inverse_separation_condition : Prop := ∀ (T T₁ : CompatibleLevelOperators) (m : T.PadicComplexRealization) (m₁ : T₁.PadicComplexRealization) (L : SeparatingLevelCoordinates T T₁), (eventual_valuation_property fun _ V => (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧
    ∀ y, m₁.WittCoordinateLift V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.WittCoordinateLift V (t • L.l y)) ∧
  ∀ V p x I τ a y (t : ℂˣ) (τ₁ : determinant_product_equations T₁), PairedRepresentationBounds m V p → valuation_relation_condition m V x I τ → t.1 = L.s a y → x = t • L.l y →
    (∀ f, constantCoeff (τ₁ f) = T₁.ev y f) → ∀ f c, coeff (.single c 1) (τ₁ (L.lam a f)) =
      ∑ b, coeff (.single b 1) (τ f) * coeff (.single c 1) (τ₁ (L.lam a (m.z (I b))))

def fixed_space_and_image_decomposition : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) (E : Finset T.R), eventual_valuation_property fun _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.WittCoordinateLift V x →
  m.cartier_image_condition k x → (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    ∀ f ∈ E, σ (T.ev x f) = T.ev x f
structure Ext {T' : CompatibleLevelOperators} (m' : T'.PadicComplexRealization) where
  x : T'.X ≃ T.X
  g : T'.G ≃* T.G
  r : T.R →ₐ[Alg_100] T'.R
  κ : m'.κ ≃ m.κ
  n : T'.n = T.n
  act : ∀ y, (∀ t : ℂˣ, x (t • y) = t • x y) ∧ (∀ a, x (a • y) = g a • x y) ∧ ∀ f, T'.ev y (r f) = T.ev (x y) f
  dyadic_quadratic_valuation_bound : (∀ i, m'.z i = r (m.z (κ i))) ∧ (∀ a, a ∈ m'.Γ ↔ g a ∈ m.Γ) ∧ (∀ c, c ∈ m'.χ ↔ c.mapDomain κ ∈ m.χ) ∧
    ∀ I, m'.J I = r (m.J fun b => κ (I (b.cast (congrArg (· + 1) n.symm))))
def valuation_parametrization_condition : Prop := ∀ (T T' : CompatibleLevelOperators) (m : T.PadicComplexRealization) (m' : T'.PadicComplexRealization) (e : Ext m m') V p, PairedRepresentationBounds m V p → PairedRepresentationBounds m' V p →
  (∀ y, m'.WittCoordinateLift V y ↔ m.WittCoordinateLift V (e.x y)) ∧ (m.theta_family_condition V → m'.theta_family_condition V) ∧ ∀ Δ, (preserves_product_and_polynomial m V Δ → preserves_product_and_polynomial m' V (Δ.comap e.g.toMonoidHom)) ∧
    ∀ y, polynomial_ideal_point_set_condition m V Δ (e.x y) → polynomial_ideal_point_set_condition m' V (Δ.comap e.g.toMonoidHom) y

end finite_scale_index.ValuationLinearAlgebra

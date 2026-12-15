import P.ExistsUniformValuationBoundOfIsAlgebra_M55917
import P.ExistsIntegralCommutatorExpansion_M21339

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis polynomial_ideal_point_set_condition Eqv exists_positive_trace_ratio)
open Lie (ProductFieldAutomorphism exists_integral_commutator_expansion)
variable {n l : ℕ} (H : WeightedLieBasis n l) {R : Type} [CommRing R]

structure Std : Prop where
  scaled_mul_mem_filtration : (scaled_mul_mem_filtration H.L ℚ).det ≠ 0
  mem_of_coordinate_extension : ∀ i, H.wt i ≠ 0 → ad H.L ℤ (Pi.single i 1) ^ 3 = 0
  base : (∀ k, ∃ i, H.wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ H.wt i ∨ H.wt i ≤ 0
  rank : (Finset.univ.filter fun i => H.wt i = 0).card = l
def x (i : Fin n) (a : R) : transform_compatible n R :=
  1 + a • ad H.L R (Pi.single i 1) + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2
abbrev IntegralLieBracketBasis (l : ℕ) := AddSubgroup (Fin l → ℤ)
variable (Λ : IntegralLieBracketBasis l) (A : Subring R)
def T : Submonoid (transform_compatible n R) := .closure {g | ∃ (ν : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧ g = H.exists_uniform_valuation_bound_of_is_algebraic ν u}
def U (Ψ : Set (Fin l → ℤ)) : Submonoid (transform_compatible n R) := .closure {g | ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, g = x H i a}
def G : Submonoid (transform_compatible n R) := T H A ⊔ U H A Λ
def bounded_lattice_pairs_of_mem (ν : Fin l → ℤ) : Submonoid (transform_compatible n R) := U H A {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}
def N : Set (transform_compatible n R) := {g | g ∈ G H Λ A ∧ ∀ j, H.wt j ≠ 0 → ∃ i, ∀ i', i' ≠ i → g i' j = 0}
def homogeneous_pullback_vanishing (ν : Fin l → ℤ) : IntegralLieBracketBasis l := Λ ⊓ (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν).ker
def lead (ν : Fin l → ℤ) (g : transform_compatible n R) : R := (g.submatrix (fun i : {i // 0 ≤ H.wt i ⬝ᵥ ν} => i.1) fun i => i.1).det
def LocalProjectiveCoordinates (v : complex_coordinate_condition n R) : Prop := ∀ i, H.wt i ≠ 0 → v i = 0
def AffineRelationSystem (c : ℕ) (A : Subring R) : Prop := ∃ b ∈ A, b * c.factorial = 1
def is_valuation_uniformizer {F : Type} [Field F] (O : ValuationSubring F) (ϖ : Fˣ) : Prop :=
  IsNoetherianRing O ∧ ∃ h : ϖ.1 ∈ O, maximalIdeal O = Ideal.span {⟨ϖ.1, h⟩}
def coordinate_integrality_condition_1 (I : Ideal R) (g h : transform_compatible n R) : Prop := ∀ i j, (g - h) i j ∈ I
def box_parametrization_principle (P : ∀ {n l : ℕ}, WeightedLieBasis n l → ℕ → IntegralLieBracketBasis l → Prop) : Prop := ∀ n l (H : WeightedLieBasis n l), Std H → ∃ c, 0 < c ∧ ∀ Λ, P H c Λ

def standard_weighted_lie_basis_of_spectral_condition : Prop := ∀ n (L : IntegralLieBracket n), Lie.MatrixSplittingConditions L → (scaled_mul_mem_filtration L ℚ).det ≠ 0 →
  (∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) → ∃ (l : ℕ) (H : WeightedLieBasis n l), H.L = L ∧ Std H
def siegel_family_number_field_valuation_condition : Prop := box_parametrization_principle fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), AffineRelationSystem c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, ProductFieldAutomorphism H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.exists_uniform_valuation_bound_of_is_algebraic ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.exists_uniform_valuation_bound_of_is_algebraic ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.exists_uniform_valuation_bound_of_is_algebraic ν u * x H i (a * u⁻¹.1))
def parabolic_automorphism_condition_1 : Prop := box_parametrization_principle fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), AffineRelationSystem c A → ∀ ν (s : List _), s.Nodup →
  (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) → ∀ g ∈ bounded_lattice_pairs_of_mem H Λ A ν, ∃! a : _ → R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧
    g = (s.map fun i => x H i (a i)).prod
def eventual_linear_change_height_criterion : Prop := box_parametrization_principle fun H c Λ => ∀ (R : Type) [CommRing R], AffineRelationSystem c (⊤ : Subring R) → ∀ ν (g : transform_compatible _ R), ProductFieldAutomorphism H.L g →
  (IsUnit (lead H ν g) ↔ ∃ u ∈ bounded_lattice_pairs_of_mem H ⊤ (⊤ : Subring R) (-ν), ∃ u' ∈ bounded_lattice_pairs_of_mem H ⊤ (⊤ : Subring R) ν, ∃ m, ProductFieldAutomorphism H.L m ∧ g = u * m * u' ∧
    ∀ i j, (H.wt i ⬝ᵥ ν).sign ≠ (H.wt j ⬝ᵥ ν).sign → m i j = 0) ∧
  (IsLocalRing R → g ∈ G H Λ (⊤ : Subring R) → IsUnit (lead H ν g) →
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (homogeneous_pullback_vanishing Λ ν) (⊤ : Subring R), g = u * m * u')
def valuative_polynomial_hypothesis : Prop := box_parametrization_principle fun H c Λ => ∀ (k : Type) [Field k], AffineRelationSystem c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ u ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring k) 1, ∃ w ∈ N H Λ (⊤ : Subring k), ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring k) 1, g = u * w * u') ∧
  (∀ w ∈ N H Λ (⊤ : Subring k), ∀ w' ∈ N H Λ (⊤ : Subring k), ∀ u ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring k) 1, ∀ u' ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring k) 1, u * w = w' * u' → w = w') ∧
  ∃ 𝒩 : Finset (transform_compatible _ k), 𝒩.card ≤ c ∧ ↑𝒩 ⊆ N H Λ (⊤ : Subring k) ∧ ∀ w ∈ N H Λ (⊤ : Subring k), ∃ w₀ ∈ 𝒩, ∃ t ∈ T H (⊤ : Subring k), w = w₀ * t
def zilber_pink_height_bound_13 : Prop := box_parametrization_principle fun H c _ => ∃ 𝒟 : Finset (transform_compatible _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], AffineRelationSystem c (⊤ : Subring R) → ∀ g : transform_compatible _ R,
    ProductFieldAutomorphism H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def valuation_ring_membership_and_factorization : Prop := box_parametrization_principle fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), AffineRelationSystem c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def galois_level_intertwining_congruence : Prop := box_parametrization_principle fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, is_valuation_uniformizer O ϖ → AffineRelationSystem c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * k'
def bounded_root_factorization_over_valuation_ring : Prop := box_parametrization_principle fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O → AffineRelationSystem c O.toSubring →
  ∀ ν, ∀ k ∈ G H Λ O.toSubring, H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ * k * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ ∈ G H Λ O.toSubring → ∃ s : List (_ × F), s.length ≤ c ∧
    (∀ p ∈ s, H.wt p.1 ≠ 0 ∧ H.wt p.1 ∈ Λ ∧ p.2 ∈ O ∧ (ϖ ^ (-(H.wt p.1 ⬝ᵥ ν)) : Fˣ) * p.2 ∈ O) ∧
      ∃ t ∈ T H O.toSubring, k = (s.map fun p => x H p.1 p.2).prod * t
def scalar_extension_condition_1 : Prop := box_parametrization_principle fun H c _ => ∀ (R : Type) [CommRing R] (A : Subring R), AffineRelationSystem c A →
  (∀ g ∈ H.K A, ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ∧ ∀ t ∈ T H A, t ^ c ∈ U H A Set.univ
def intermediate_field_valuation_extension_property : Prop := box_parametrization_principle fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), is_valuation_uniformizer O ϖ → AffineRelationSystem c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (transform_compatible _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ m ≤ c * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
def valued_field_specialization_condition : Prop := box_parametrization_principle fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), AffineRelationSystem c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O

def independent_multiples_small_span_bound : Prop := box_parametrization_principle fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  AffineRelationSystem c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), coordinate_integrality_condition_1 I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), coordinate_integrality_condition_1 I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : complex_coordinate_condition _ O, LocalProjectiveCoordinates H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), coordinate_integrality_condition_1 I k 1 ∧ LocalProjectiveCoordinates H (k *ᵥ y)
def rel_101 : Prop := box_parametrization_principle fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], AffineRelationSystem c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : complex_coordinate_condition _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), LocalProjectiveCoordinates H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def witt_coordinate_lift_condition : Prop := ∀ n (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K], (scaled_mul_mem_filtration L ℚ).det ≠ 0 → ∀ g : transform_compatible n K, ProductFieldAutomorphism L g →
  ∃ (s : transform_compatible n K) (e h f : complex_coordinate_condition n K), ProductFieldAutomorphism L s ∧ Module.End.IsSemisimple (toLin' s) ∧ s ∈ Algebra.adjoin K {g} ∧
    IsNilpotent (ad L K e) ∧ g = s * IsNilpotent.exp (ad L K e) ∧ s *ᵥ e = e ∧ s *ᵥ f = f ∧ exists_integral_commutator_expansion L K e f = h ∧
    exists_integral_commutator_expansion L K h e = (2 : K) • e ∧ exists_integral_commutator_expansion L K h f = -((2 : K) • f)
def valuation_growth_condition_2 : Prop := box_parametrization_principle fun H _ _ => ∀ (K : Type) [Field K] [CharZero K] (h : complex_coordinate_condition _ K),
  ⨆ j : ℤ, Module.End.eigenspace (toLin' (ad H.L K h)) j = ⊤ →
    ∃ k ∈ H.K (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K)
def polynomial_valuation_condition_9 : Prop := box_parametrization_principle fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : transform_compatible _ O), 2 ≤ q →
  AffineRelationSystem c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → ProductFieldAutomorphism H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def valuative_polynomial_condition : Prop := box_parametrization_principle fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), AffineRelationSystem c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.exists_uniform_valuation_bound_of_is_algebraic ν ζ * k.map τ
def absolute_value_valuation_compatibility_4 : Prop := box_parametrization_principle fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [ExpChar k p], c < p →
  ∀ S ≤ G H Λ (⊥ : Subring k), (∀ w ∈ N H Λ (⊥ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), (∃ t ∈ T H (⊤ : Subring k), h.map (frobenius k p) = h * w * t) ∧
    ∀ g ∈ G H Λ (⊥ : Subring k), (∃ t ∈ T H (⊤ : Subring k), g * h = h * t) → g ∈ S) → S = G H Λ (⊥ : Subring k)
def weighted_irreducibility_automorphism_condition : Prop := box_parametrization_principle fun H c Λ => ∀ (p : ℕ) [Fact p.Prime], c < p → ∀ S ≤ G H Λ (⊤ : Subring ℤ_[p]), T H (⊤ : Subring ℤ_[p]) ≤ S →
  (∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∃ s ∈ S, coordinate_integrality_condition_1 (Ideal.span {(p : ℤ_[p])}) g s) →
    ∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∀ j : ℕ, ∃ s ∈ S, coordinate_integrality_condition_1 (Ideal.span {(p : ℤ_[p]) ^ j}) g s
def integral_form_condition : Prop := box_parametrization_principle fun H c _ => ∃ 𝒬 : Finset (MvPolynomial _ ℤ), ∀ (k : Type) [Field k], AffineRelationSystem c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : complex_coordinate_condition _ k,
    LocalProjectiveCoordinates H y → LocalProjectiveCoordinates H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y
def polynomial_valuation_condition_57 : Prop := ∀ n, ∃ c : ℕ, ∀ S : Subgroup (GL (Fin n) ℂ), Finite S → ∃ B : Subgroup S, B.Normal ∧ B.index ≤ c ∧
  ∀ a ∈ B, ∀ b ∈ B, a * b = b * a

def padic_presentation_condition (D : IsHypersurfacePresentation) {r : ℕ} [Fact r.Prime] (P : Matrix (Fin D.n) (Fin n) ℚ_[r]) : Prop := P.rank = n ∧
  (∀ y, P * ad H.L ℚ_[r] y = ad D.L ℚ_[r] (P *ᵥ y) * P) ∧ ∀ a y, ∃ y', ad D.L ℚ_[r] a *ᵥ P *ᵥ y = P *ᵥ y'
def PeriodIsogenyData (D : IsHypersurfacePresentation) (r M : ℕ) : Set (transform_compatible D.n ℚ) := {α | D.Hom D α ∧ (∃ j, polynomial_ideal_point_set_condition (r ^ j) α) ∧ Eqv r M α 1}
def valued_polynomial_condition_4 : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ) (K : Type) [Field K] [CharZero K], 0 < M →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a = 0) → a = 0) → ∀ W : Submodule K (complex_coordinate_condition D.n K),
    (∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ a ∈ W, γ.1.map (Int.cast : ℤ → K) *ᵥ a ∈ W) → ∀ b, ∀ a ∈ W, ad D.L K b *ᵥ a ∈ W
def complex_transform_relation : Prop := box_parametrization_principle fun H c _ => ∀ (D : IsHypersurfacePresentation) (r : ℕ) [Fact r.Prime] P, c < r → padic_presentation_condition H D (r := r) P →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a = 0) → a = 0) → ∀ M, 0 < M → M.Coprime r → ∀ i, H.wt i ≠ 0 → ∀ (a : ℚ_[r]) (ε : ℝ),
    0 < ε → ∃ α ∈ PeriodIsogenyData D r M, ∀ j j', ‖(α j j' : ℚ_[r]) - (1 + a • ad D.L ℚ_[r] (Pᵀ i) +
      (a ^ 2 / 2) • ad D.L ℚ_[r] (Pᵀ i) ^ 2 : transform_compatible D.n ℚ_[r]) j j'‖ < ε
def valuation_polynomial_reduction_1 : Prop := box_parametrization_principle fun {n _} H c _ => ∀ (D : IsHypersurfacePresentation) (r : ℕ) [Fact r.Prime] P, c < r → padic_presentation_condition H D (r := r) P → n = D.n →
  ∀ M, 0 < M → M.Coprime r → ∃ s : Finset (transform_compatible D.n ℚ), ↑s ⊆ PeriodIsogenyData D r M ∧ ∀ Y ∈ D.pp D.y₀, ∀ (F : Finset (complex_coordinate_condition D.n ℝ)) (ε : ℝ),
    ↑F ⊆ D.X → 0 < ε → ∃ α ∈ Submonoid.closure (↑s ∪ {α | ∃ γ ∈ D.norm_kronecker_eq_mul M, α = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1} : Set (transform_compatible D.n ℚ)),
      ∀ y ∈ F, ‖exists_positive_trace_ratio α *ᵥ y - NormedSpace.exp (ad D.L ℝ Y) *ᵥ y‖ < ε
def polynomial_valuation_hypothesis_5 : Prop := ∀ (Δ 𝒢 : Type) [Group Δ] [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [ConnectedSpace 𝒢]
  (ι : Δ →* 𝒢), DenseRange ι → ∀ (K : Type) [Field K] m (f : Δ →* transform_compatible m K) (V : Set 𝒢), IsOpen V → V.Nonempty →
    ∀ Q : MvPolynomial (Fin m × Fin m) K, (∀ δ, ι δ ∈ V → MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0) →
      ∀ δ, MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0
def polynomial_valuation_criterion_1 : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ E r A (P : Lie.ComplexVectorPairData L J E (r := r) A ⊤), Lie.complex_matrix_function_condition E → P.Full_1 →
  ∃ J' ∈ prime_quotient_substitution_relations L J, ∃ P' : Lie.ComplexVectorPairData L J' E A ⊤, P'.Full_1 ∧ P'.μ = P.μ ∧ ∀ (v : Fin r → ℤ) (e : complex_coordinate_condition n ℂ), Lie.LocalPeriodChart A v →
    (∃ j, Odd ((v ᵥ* A) j)) → (∀ i, e i ∈ E) → (∀ j, exists_integral_commutator_expansion L ℂ (exists_integral_commutator_expansion L ℂ (P'.e j) (P'.f j)) e = (v ᵥ* A) j • e) →
    ∀ a : complex_coordinate_condition n ℚ, (fun i => (a i : ℂ)) ∈ Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, z = σ ∘ e ∨ z = σ ∘ exists_integral_commutator_expansion L ℂ e (star e)} →
      IsNilpotent (ad L ℚ a) → a = 0
def polynomial_valuation_bound_7 : Prop := valued_polynomial_condition_4 → siegel_family_number_field_valuation_condition → independent_multiples_small_span_bound → complex_transform_relation
def polynomial_valuation_property_1 : Prop := valued_polynomial_condition_4 → independent_multiples_small_span_bound → Lie.bounded_convex_lie_chart_laws → valuation_polynomial_reduction_1

end finite_scale_index.growth_subalgebra

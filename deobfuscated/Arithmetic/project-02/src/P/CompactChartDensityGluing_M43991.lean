import P.EquivariantRadialContraction_M76444
import P.EquivariantRadialContraction_M86133
import P.ConePolynomialSystem_M63603

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds MvPolynomial
open scoped Classical

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']

def derivation_bound_of_polynomial_system {r M : ℕ} (Q : Fin M → Place_1 k K) (f : Fin r → K) : Matrix (Fin r) (Fin M) k := .of fun i j => (Q j).val (f i)

def wt (v : k → ℝ) {s M : ℕ} (b : Fin s → k) (ξ : Fin M → k) (w : ℕ) (j : Fin M) : ℝ := (⨅ l, v (ξ j - b l)) ^ w

def InvariantPairApproximation (X : Frame k K) (s w L : ℕ) : Prop := s * w * finrank_adjoin_le_card_of_galois_labels X + s + finrank_adjoin_le_card_of_galois_labels X ≤ L

def polynomial_direction_condition {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k) (u : Fin r → Fin s → k) : Prop :=
  n' + r = s ∧ LinearIndependent k u ∧ LinearIndependent k (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

theorem polynomial_direction_iff {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → DynamicalSetting_1.base_field)
    (u : Fin r → Fin s → DynamicalSetting_1.base_field) : polynomial_direction_condition_1 p b u ↔ polynomial_direction_condition p b u := Iff.rfl

structure ValuativeRankOneBounds where
  (g n₀ n₁ A m s r M M' M₁ L L' L₁ : ℕ)
  σ : Fin (dim g (2 * n₀ + n₁ + 1)) → Fin M
  σ' : Fin (dim g m) → Fin M'
  σ₁ : Fin g → Fin M₁

variable (S : ValuativeRankOneBounds)

variable (k) in
structure OppositeUnipotentFactorization where
  q : k
  A : Matrix (Fin (dim S.g 2)) (Fin S.M) k
  (B B' : Matrix (Fin (dim S.g S.n₀)) (Fin S.M) k)
  C : Matrix (Fin (dim S.g S.n₁)) (Fin S.M) k
  D : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) (Fin S.M) k
  E : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (Fin S.M) k
  p : Matrix (Fin S.r) (Fin (dim S.g 2)) k

abbrev CompatiblePairingCone : Type := (Fin (dim S.g S.n₀) × Fin (dim S.g S.n₀) × Fin (dim S.g S.n₁)) ⊕
  (Fin (dim S.g 2) × Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) ⊕ Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))

abbrev pairing_cone_parameter_indices : Type := Fin (dim S.g 2) ⊕ (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1)) ×
  (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → CompatiblePairingCone S) × Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)))

variable (k) in
structure FiniteScaleParameters where
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  ξ : Fin S.M → k
  coordinate_values : Fin S.M' → k
  ξ₁ : Fin S.M₁ → k
  V : Matrix (Fin (dim S.g S.m)) (Fin S.M') k
  V₁ : Matrix (Fin S.g) (Fin S.M₁) k
  c : Fin S.g → OppositeUnipotentFactorization k S

variable (k K) in
structure ApproximateRootTranslations where
  X : Frame k K
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  q : Fin S.g → k
  G : Fin S.g → ∀ w, Fin (dim S.g w) → K
  f : Fin (dim S.g S.m) → K
  f₁ : Fin S.g → K
  Q : Fin S.M → Place_1 k K
  Q' : Fin S.M' → Place_1 k K
  Q₁ : Fin S.M₁ → Place_1 k K

variable {S}

namespace OppositeUnipotentFactorization

variable (z : OppositeUnipotentFactorization k S) (v : k → ℝ) (ν : ℕ)

def map (φ : k → k') : OppositeUnipotentFactorization k' S :=
  ⟨φ z.q, z.A.map φ, z.B.map φ, z.B'.map φ, z.C.map φ, z.D.map φ, z.E.map φ, z.p.map φ⟩

def point_lies_in_open (T : Set k) : Prop := z.q ∈ T ∧ (∀ i j, z.A i j ∈ T) ∧ (∀ i j, z.B i j ∈ T ∧ z.B' i j ∈ T) ∧
  (∀ i j, z.C i j ∈ T) ∧ (∀ i j, z.D i j ∈ T) ∧ (∀ i j, z.E i j ∈ T) ∧ ∀ i j, z.p i j ∈ T

def exists_finite_bihomogeneous_relations : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (CompatiblePairingCone S) k := .of fun j => Sum.elim
  (fun t => (z.B t.1 (S.σ j) * z.B' t.2.1 (S.σ j) - z.B t.2.1 (S.σ j) * z.B' t.1 (S.σ j)) * z.C t.2.2 (S.σ j))
  (Sum.elim (fun t => if ν ≤ t.1 then z.A t.1 (S.σ j) * z.D t.2 (S.σ j) else 0) fun t => z.q * z.E t (S.σ j))

def enumerate_value_tests : Matrix (Fin (dim S.g 2)) (pairing_cone_parameter_indices S) k := .of fun a => Sum.elim (fun j => if a = j then 1 else 0)
  fun t => (((z.exists_finite_bihomogeneous_relations ν).submatrix id t.2.1).updateCol t.2.2 fun j => z.A a (S.σ j) * z.D t.1 (S.σ j)).det

def polynomial_parameter_weight : pairing_cone_parameter_indices S → ℝ := Sum.elim (fun _ => 1) fun _ => (valuation_constant v (z.exists_finite_bihomogeneous_relations ν) 1)⁻¹

def exists_aeval_compatible_specialization : ℝ := Real.log (max 1 (⨆ a, exists_finite_valuation_neighborhood v (z.enumerate_value_tests ν) (z.polynomial_parameter_weight v ν) (z.p a)))

def delta (ω : ℕ → Fin S.M → ℝ) : ℝ := Real.log (valuation_scale v z.A (ω 2) * valuation_scale v z.B (ω S.n₀) * valuation_scale v z.C (ω S.n₁) *
  valuation_scale v z.D (ω (2 * S.n₀ + S.n₁ - 1)) * valuation_scale v z.E (ω (2 * S.n₀ + S.n₁ + 1)))

end OppositeUnipotentFactorization

namespace FiniteScaleParameters

variable (z : FiniteScaleParameters k S) (v : k → ℝ)

def map (φ : k → k') : FiniteScaleParameters k' S := ⟨fun i => φ (z.b i), fun a i => φ (z.u a i), fun j => φ (z.ξ j), fun j => φ (z.coordinate_values j),
  fun j => φ (z.ξ₁ j), z.V.map φ, z.V₁.map φ, fun ν => (z.c ν).map φ⟩

def point_lies_in_open (T : Set k) : Prop := (∀ i, z.b i ∈ T) ∧ (∀ a i, z.u a i ∈ T) ∧ (∀ j, z.ξ j ∈ T) ∧ (∀ j, z.coordinate_values j ∈ T) ∧
  (∀ j, z.ξ₁ j ∈ T) ∧ (∀ i j, z.V i j ∈ T) ∧ (∀ i j, z.V₁ i j ∈ T) ∧ ∀ ν, (z.c ν).point_lies_in_open T

def prime_ideal_extension_step (ν : Fin S.g) : ℝ := (2 * S.g - 2) * ((z.c ν).exists_aeval_compatible_specialization v ν + coordinate_pow_mem_of_homogeneous_system v z.b z.u S.r - coordinate_pow_mem_of_homogeneous_system v z.b z.u 1) +
  3 * ν * local_component_lifting v (z.c ν).q + S.A * (z.c ν).delta v (wt v z.b z.ξ)

def submodule_dimension_bound_of_span : ℝ := min ((2 * S.g - 2) * coordinate_pow_mem_of_homogeneous_system v z.b z.u S.r) (⨅ ν, z.prime_ideal_extension_step v ν)

def compact_chart_density_gluing : ℝ := Real.log (valuation_constant v z.V (wt v z.b z.coordinate_values S.m))

def coefficient_bound_1 : ℝ := Real.log (valuation_constant v z.V₁ (wt v z.b z.ξ₁ 1))

def local_exponent_sum_sub_correction : ℝ := S.m * (S.m - 1) / 2 * z.submodule_dimension_bound_of_span v + z.compact_chart_density_gluing v - z.coefficient_bound_1 v

end FiniteScaleParameters

namespace ApproximateRootTranslations

variable (D : ApproximateRootTranslations k K S)

def one_le_valuation_of_integral_ratios (ν : Fin S.g) : OppositeUnipotentFactorization k S := ⟨D.q ν, derivation_bound_of_polynomial_system D.Q (D.G ν _), derivation_bound_of_polynomial_system D.Q (D.G ν _),
  derivation_bound_of_polynomial_system D.Q fun i => D.X.D (D.G ν _ i), derivation_bound_of_polynomial_system D.Q (D.G ν _), derivation_bound_of_polynomial_system D.Q (D.G ν _), derivation_bound_of_polynomial_system D.Q (D.G ν _),
  .of fun a i => exi_114 D.X D.b (D.u a) (D.G ν 2 i)⟩

def exists_exponential_counting_parameters : FiniteScaleParameters k S := ⟨D.b, D.u, fun j => (D.Q j).val D.X.x, fun j => (D.Q' j).val D.X.x,
  fun j => (D.Q₁ j).val D.X.x, derivation_bound_of_polynomial_system D.Q' D.f, derivation_bound_of_polynomial_system D.Q₁ D.f₁, D.one_le_valuation_of_integral_ratios⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : Place_1 k K → Place_1 k' K') : ApproximateRootTranslations k' K' S :=
  ⟨X, fun i => φ (D.b i), fun a i => φ (D.u a i), fun ν => φ (D.q ν), fun ν w i => Φ (D.G ν w i), fun i => Φ (D.f i),
    fun i => Φ (D.f₁ i), fun j => sp (D.Q j), fun j => sp (D.Q' j), fun j => sp (D.Q₁ j)⟩

structure PolynomialBranchConditions : Prop where
  low : 2 ≤ S.g ∧ 2 ≤ S.n₀ ∧ 2 ≤ S.n₁ ∧ 2 ≤ S.m
  prime_matrix_condition_of_siegel_geometry : prime_matrix_condition_of_siegel_geometry k K = S.g
  branch : PolynomialIdentityWitness D.X D.b
  eq_zero_of_grid_vanishing : Set.range D.Q = eq_zero_of_grid_vanishing D.X D.b S.L ∧ Set.range D.Q' = eq_zero_of_grid_vanishing D.X D.b S.L' ∧
    Set.range D.Q₁ = eq_zero_of_grid_vanishing D.X D.b S.L₁
  exists_integral_tuple_of_valuation_bound : InvariantPairApproximation D.X S.s (2 * S.n₀ + S.n₁ + 1) S.L ∧ InvariantPairApproximation D.X S.s S.m S.L' ∧ InvariantPairApproximation D.X S.s 1 S.L₁
  cell : ∀ ν, D.q ν ≠ 0 ∧ ((D.one_le_valuation_of_integral_ratios ν).E.submatrix id S.σ).det ≠ 0 ∧ ∀ w ∈ homogeneous_elimination_estimate S.n₀ S.n₁, Dua_100 D.X w (D.G ν w)
  basis : Dua_100 D.X S.m D.f ∧ Dua_100 D.X 1 D.f₁
  unit : D.exists_exponential_counting_parameters.V.submatrix id S.σ' = 1 ∧ D.exists_exponential_counting_parameters.V₁.submatrix id S.σ₁ = 1

end ApproximateRootTranslations

structure FunctionFieldFrameBounds (g n₀ n₁ N L : ℕ) (z : Fin 2 → K) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (e : ∀ w, Fin (dim g w) → K) : Prop where
  low : 2 ≤ g ∧ 2 ≤ n₀ ∧ 2 ≤ n₁
  prime_matrix_condition_of_siegel_geometry : prime_matrix_condition_of_siegel_geometry k K = g
  x : ∃ (j : Fin 2) (l l' : ℕ), l ≤ N ∧ l' ≤ N ∧ X.x = l' + (z j - l)⁻¹
  branch : PolynomialIdentityWitness X b
  ne : ∀ i, b i ≠ 0
  exists_integral_tuple_of_valuation_bound : InvariantPairApproximation X s (2 * n₀ + n₁ + 1) L ∧ L ≤ N
  basis : ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, Dua_100 X w (e w) ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
    (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧ ∀ i j, exists_eq_of_mixed_moments X z (J j) (e w i) = if i = j then 1 else 0

def polynomial_degree_bound_6 (g n₀ n₁ A : ℕ) : Prop := valued_frame_principle fun L Ω F _ _ _ _ _ X β s b => prime_matrix_condition_of_siegel_geometry Ω F = g →
  ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ),
    0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = exi_114 X b (u a) η) → ValuationOperatorBounds (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      linear_form_valuation_bound L X β ξ ((2 * g - 2) * (θ + coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u r - coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u 1) +
        3 * ν * local_component_lifting (fun a => β a) q + A * δ)

end w_arith.ValuedFieldExtensions_5.Data_1

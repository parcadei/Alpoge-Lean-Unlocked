import P.WittCoordinateLift_M97204

set_option autoImplicit false
noncomputable section
namespace Ana_100
open MeasureTheory Filter Topology Metric Set

abbrev E (k : ℕ) := Fin k → ℂ
def B (N : ℕ) : Set (E N) := ball 0 1
def DifferentiablePointGerm {k N : ℕ} (O : Set (E k)) (ψ : E k → E N) : Prop := IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ MapsTo ψ O (B N)
def TaggedMatrixPreservation {k n : ℕ} (O : Set (E k)) (ψ : E k → E n) : Prop :=
  IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ InjOn ψ O ∧ ∀ t ∈ O, Function.Injective (fderiv ℂ ψ t)

structure PeriodUniformization (N : ℕ) where
  T : ∀ {k : ℕ}, Set (E k) → (E k → E N) → Measure (E k)
  loc : ∀ {k} (O O' : Set (E k)) ψ ψ', DifferentiablePointGerm O ψ → IsOpen O' → O' ⊆ O → EqOn ψ ψ' O' → T O' ψ' = (T O ψ).restrict O'
  pull : ∀ {k} (O O' : Set (E k)) ψ γ, DifferentiablePointGerm O ψ → TaggedMatrixPreservation O' γ → MapsTo γ O' O →
    ∀ A ⊆ O', MeasurableSet A → T O' (ψ ∘ γ) A = T O ψ (γ '' A)
  up : ∀ {k} (O K : Set (E k)), IsCompact K → K ⊆ O → ∃ C : NNReal, ∀ ψ, DifferentiablePointGerm O ψ → T O ψ K ≤ C
  cont : ∀ {k} (O : Set (E k)) (ψ : ℕ → E k → E N) ψ', (∀ l, DifferentiablePointGerm O (ψ l)) → DifferentiablePointGerm O ψ' → TendstoLocallyUniformlyOn ψ ψ' atTop O →
    ∀ χ : E k → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ O → Tendsto (fun l => ∫ t, χ t ∂T O (ψ l)) atTop (𝓝 (∫ t, χ t ∂T O ψ'))
  null : ∀ {k} (O : Set (E k)) ψ (h : E k → ℂ), DifferentiablePointGerm O ψ → IsPreconnected O → AnalyticOnNhd ℂ h O → (∃ t ∈ O, h t ≠ 0) → T O ψ {t | h t = 0} = 0

structure Box (N s κ : ℕ) where
  I : Type
  [pre_100 : Countable I]
  β : I → E N → E N
  n : I → ℕ
  d : NNReal
  C : ℝ
  V : Set (E N)
  X : PeriodUniformization N
  M : PeriodUniformization N
  q : E N → E s
  l : E s → E κ
  open_subset_ball : IsOpen V ∧ V ⊆ ball 0 (1 / 8)
  emb : ∀ i, TaggedMatrixPreservation (B N) (β i) ∧ MapsTo (β i) (B N) (ball 0 (1 / 4)) ∧ MapsTo (β i) V V ∧ LipschitzOnWith (1 / 2) (β i) (B N)
  anti : ∀ i, ∀ x ∈ B N, ∀ v, ‖v‖ ≤ Real.exp (C * n i) * ‖fderiv ℂ (β i) x v‖
  disjoint_span_image_1 : Pairwise fun i j => Disjoint (β i '' V) (β j '' V)
  hd : 1 < d ∧ ∀ i, 0 < n i
  sum : HasSum (fun i => ((d : ℝ) ^ (N * n i))⁻¹) 1 ∧ Summable fun i => n i * ((d : ℝ) ^ (N * n i))⁻¹
  scale : ∀ i k (O : Set (E k)) ψ, DifferentiablePointGerm O ψ →
    X.T O ψ = (d ^ (k * n i)) • X.T O (β i ∘ ψ) ∧ M.T O ψ = (d ^ (k * n i)) • M.T O (β i ∘ ψ)
  pos : X.T V id V ≠ 0
  sub : AnalyticOnNhd ℂ q (B N) ∧ AnalyticOnNhd ℂ l (q '' B N) ∧
    ∀ x ∈ B N, Function.Surjective (fderiv ℂ q x) ∧ Function.Surjective (fderiv ℂ (l ∘ q) x)
  exists_analytic_descent : ∀ i, ∃ γ : E s → E s, AnalyticOnNhd ℂ γ (q '' B N) ∧ EqOn (q ∘ β i) (γ ∘ q) (B N)
  Mq : ∀ k (O : Set (E k)) ψ ψ', DifferentiablePointGerm O ψ → DifferentiablePointGerm O ψ' → EqOn (q ∘ ψ) (q ∘ ψ') O → M.T O ψ = M.T O ψ'
  vanishing_of_homogeneous_saturation : ∃ e : Fin κ → ℂ, (∀ j, 1 < ‖e j‖) ∧ ∀ i, ∃ (c : E κ) (a : Fin κ → Fin κ → ℂ), (∀ j k, a j k ≠ 0 → ‖e k‖ < ‖e j‖) ∧
    ∀ x ∈ B N, ∀ j, l (q x) j = e j ^ n i * l (q (β i x)) j + ∑ k, a j k * l (q (β i x)) k + c j

variable {N s κ : ℕ}
def Box.μ (X : Box N s κ) : Measure (E N) := (X.X.T X.V id X.V)⁻¹ • X.X.T X.V id
def padic_matrix_polynomial_condition {k : ℕ} (b : ℕ) (h : E k → ℂ) (t : E k) : Prop := h =O[𝓝 t] fun u => ‖u - t‖ ^ (b + 1)
abbrev determinant_product_equations (N b : ℕ) := Fin N → Fin (b + 1)
def cont_diff_and_polynomial_of_linear_generators {b : ℕ} (c : determinant_product_equations N b → ℂ) (z : E N) : ℂ := ∑ m, c m * ∏ i, z i ^ (m i : ℕ)
def EvenHeightInequalities (X : Box N s κ) (r' j : ℕ) (O : Set (E (r' + j))) (ψ : E (r' + j) → E N) : Prop :=
  (∀ᵐ t ∂X.X.T O ψ, j ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (X.q ∘ ψ) t).toLinearMap)) ∧
  (∃ L : Submodule ℂ (E κ), Module.finrank ℂ L + s ≤ κ + j ∧ ∀ t ∈ O, ∀ t' ∈ O, X.l (X.q (ψ t)) - X.l (X.q (ψ t')) ∈ L) ∧
  ∀ (O₁ : Set (E r')) (O₂ : Set (E j)) (γ : E (r' + j) → E (r' + j)) (a₀ : E r'), IsOpen O₁ → IsOpen O₂ → a₀ ∈ O₁ →
    TaggedMatrixPreservation (image2 Fin.append O₁ O₂) γ → MapsTo γ (image2 Fin.append O₁ O₂) O →
    (∀ a ∈ O₁, ∀ t ∈ O₂, X.q (ψ (γ (Fin.append a t))) = X.q (ψ (γ (Fin.append a₀ t)))) →
    ∀ S, MeasurableSet S → (X.X.T (image2 Fin.append O₁ O₂) (ψ ∘ γ) S = 0 ↔
      ∀ᵐ t ∂X.M.T O₂ (fun t => ψ (γ (Fin.append a₀ t))), X.X.T O₁ (fun a => ψ (γ (Fin.append a t))) {a | Fin.append a t ∈ S} = 0)

structure BoxMeasureSpace (X : Box N s κ) (r : ℕ) (HomogeneousMonomialCircuit : (E r → E N) → Prop) where
  Y : Type
  [measure_normalization_constant : MeasurableSpace Y]
  [sY : StandardBorelSpace Y]
  P : Measure Y
  [coordinate_components_invariant_1 : IsProbabilityMeasure P]
  T : Y ≃ᵐ Y
  inv : MeasurePreserving T P P
  a : Y → X.I
  x : Y → E N
  J : ∀ b, Y → Submodule ℂ (determinant_product_equations N b → ℂ)
  mea_102 : (∀ i, MeasurableSet {y | a y = i}) ∧ Measurable x ∧ ∀ b c, Measurable fun y => infDist c (J b y : Set (determinant_product_equations N b → ℂ))
  law : P.map x = X.μ
  step : ∀ᵐ y ∂P, x y = X.β (a y) (x (T y)) ∧ ∀ b c c', padic_matrix_polynomial_condition b (cont_diff_and_polynomial_of_linear_generators c ∘ X.β (a y) - cont_diff_and_polynomial_of_linear_generators c') (x (T y)) → (c ∈ J b y ↔ c' ∈ J b (T y))
  entropy_le_mean_neg_log : ∀ η > (0 : ENNReal), ∃ (ν : Measure ℝ) (ψ : ℝ → E r → E N) (π : ℝ × E r → Y) (K : ProbabilityTheory.Kernel ℝ (E r)),
    IsFiniteMeasure ν ∧ ProbabilityTheory.IsFiniteKernel K ∧ Measurable (Function.uncurry ψ) ∧ Measurable π ∧
    (ν.compProd K).map π ≤ P ∧ 1 ≤ ν.compProd K univ + η ∧
    ∀ g, HomogeneousMonomialCircuit (ψ g) ∧ TaggedMatrixPreservation (B r) (ψ g) ∧ MapsTo (ψ g) (B r) (B N) ∧
      (∃ O ⊆ B r, IsOpen O ∧ MapsTo (ψ g) O X.V ∧ K g = X.X.T O (ψ g)) ∧ ∀ᵐ t ∂K g,
      x (π (g, t)) = ψ g t ∧ (∀ b c, c ∈ J b (π (g, t)) ↔ padic_matrix_polynomial_condition b (cont_diff_and_polynomial_of_linear_generators c ∘ ψ g) t) ∧
      ∀ᵐ t' ∂K g, ∀ k, a (T.symm^[k + 1] (π (g, t))) = a (T.symm^[k + 1] (π (g, t')))

end Ana_100


namespace Ana_100
open MeasureTheory ProbabilityTheory Filter Topology Metric Set G
open scoped Matrix.Norms.Elementwise
attribute [instance] Box.pre_100 BoxMeasureSpace.measure_normalization_constant BoxMeasureSpace.sY BoxMeasureSpace.coordinate_components_invariant_1

structure DifferentialHeightData (N : ℕ) where
  lam : Fin N → ℝ
  b : ℕ
  top : ℝ
  pos : ∀ i, 0 < lam i ∧ lam i ≤ top ∧ top < (b + 1) * lam i
variable {N R s κ : ℕ} (Λ : DifferentialHeightData N)
def DifferentialHeightData.wt (m : determinant_product_equations N (Λ.b + 1)) : ℝ := ∑ i, (m i : ℕ) * Λ.lam i
def DifferentialHeightData.ι : Type := {i : determinant_product_equations N (Λ.b + 1) × Bool // Λ.wt i.1 ≤ Λ.top ∧ (i.1 = 0 → i.2 = true)}
instance : Fintype Λ.ι := by classical exact inferInstanceAs (Fintype (Subtype _))
instance : DecidableEq Λ.ι := Classical.decEq _
def DifferentialHeightData.coordinate_weight (i : Λ.ι) : ℝ := Λ.wt i.1.1
def DifferentialHeightData.exists_veronese_factorization (z : E N) (i : Λ.ι) : ℝ := (if i.1.2 then Complex.re else Complex.im) (∏ j, z j ^ (i.1.1 j : ℕ))
def DifferentialHeightData.arithmeticAction_1 (g : upper_half_plane_relation Λ.ι) (z : E N) (j : Fin N) : ℂ :=
  ∑ i : Λ.ι, if i.1.1 = Pi.single j 1 then (if i.1.2 then 1 else Complex.I) * (g.mulVec (Λ.exists_veronese_factorization z) i : ℝ) else 0
def DifferentialHeightData.configuration_permutation_subgroup (g : upper_half_plane_relation Λ.ι) : Prop := IsUnit g ∧ (∀ i j, g i j ≠ 0 → Λ.coordinate_weight j ≤ Λ.coordinate_weight i) ∧ Differentiable ℂ (Λ.arithmeticAction_1 g) ∧ ∀ z, g.mulVec (Λ.exists_veronese_factorization z) = Λ.exists_veronese_factorization (Λ.arithmeticAction_1 g z)
def DifferentialHeightData.reduction_parameter_condition (φ : E N → E N) : Prop := AnalyticAt ℂ φ 0 ∧ ∀ z, Tendsto (fun t => Λ.arithmeticAction_1 (finitary_rank_one_update Λ.coordinate_weight t) (φ (Λ.arithmeticAction_1 (finitary_rank_one_update Λ.coordinate_weight (-t)) z))) atTop (𝓝 z)
def DifferentialHeightData.exi_113 (Λ : DifferentialHeightData (R + s)) : DifferentialHeightData R := ⟨fun i => Λ.lam (Fin.castAdd s i), Λ.b, Λ.top, fun _ => Λ.pos _⟩
instance (X : Box N s κ) : MeasurableSpace X.I := ⊤
def Box.p (X : Box N s κ) : Measure X.I := Measure.sum fun i => ((X.d ^ (N * X.n i))⁻¹ : NNReal) • Measure.dirac i
def Box.τ (X : Box N s κ) : Measure (ℕ → X.I) := Measure.infinitePi fun _ => X.p

structure SubexponentialWeightedAction (X : Box (R + s) s κ) where
  Λ : DifferentialHeightData (R + s)
  z : (ℕ → X.I) × E (R + s) → E (R + s) → E (R + s)
  A : E (R + s) → upper_half_plane_relation Λ.ι
  F : E (R + s) → E (R + s)
  a : E (R + s) → X.I
  mea_102 : Measurable (Function.uncurry z) ∧ Measurable F ∧ Measurable a ∧ Measurable A ∧ ∀ i, ∀ x ∈ X.V, F (X.β i x) = x ∧ a (X.β i x) = i
  negligible_height_of_weight_bound : has_negligible_height (X.τ.prod X.μ) (fun y => (bound_of_adjoint_spectral_condition (a y.2) y.1, F y.2)) Λ.coordinate_weight fun y => A y.2
  emb : ∀ᵐ y ∂X.τ.prod X.μ, TaggedMatrixPreservation (B _) (z y) ∧ z y y.2 = 0 ∧
    (∃ ζ : E s → E s, AnalyticOnNhd ℂ ζ (X.q '' B _) ∧ ∀ u ∈ B _, ∀ j, z y u (Fin.natAdd R j) = ζ (X.q u) j) ∧
    (∀ i, Λ.configuration_permutation_subgroup (A (X.β i y.2)) ∧ EqOn (z (bound_of_adjoint_spectral_condition i y.1, y.2)) (Λ.arithmeticAction_1 (A (X.β i y.2)) ∘ z (y.1, X.β i y.2) ∘ X.β i) (B _)) ∧
    (∀ᵐ x ∂X.μ, ∃ g, Λ.configuration_permutation_subgroup g ∧ EqOn (z (y.1, x)) (Λ.arithmeticAction_1 g ∘ z y) (B _)) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.reduction_parameter_condition γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z (α, y.2)
  two : ∃ G : Set ((ℕ → X.I) × E (R + s)), (∀ᵐ y ∂X.τ.prod X.μ, y ∈ G) ∧ ∀ y ∈ G, ∀ y' ∈ G,
    (y.1 = y'.1 → ∃ g, Λ.configuration_permutation_subgroup g ∧ EqOn (z y') (Λ.arithmeticAction_1 g ∘ z y) (B _)) ∧ (y.2 = y'.2 → ∃ γ, Λ.reduction_parameter_condition γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z y')
def translated_modular_norm : Prop := ∀ (R s κ : ℕ) (X : Box (R + s) s κ), Nonempty (SubexponentialWeightedAction X)

def IndependentTriple {X : Box N s κ} {r : ℕ} {HomogeneousMonomialCircuit} (S : BoxMeasureSpace X r HomogeneousMonomialCircuit) : Prop :=
  (∀ i (c : ℕ → (b : ℕ) × (determinant_product_equations N b → ℂ)) (D : Set (E N × (ℕ → ℝ))), MeasurableSet D →
    S.P {y | S.a (S.T.symm y) = i ∧ (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D} =
      X.p {i} * S.P {y | (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D}) ∧
  ∃ (z : E N → E N) (D k : ℕ), r + k = N ∧ TaggedMatrixPreservation (B N) z ∧ ∀ᵐ y ∂S.P, ∃ (c : Fin k → determinant_product_equations N D → ℂ) (ψ : E r → E N),
    Function.Surjective (fderiv ℂ (fun u i => cont_diff_and_polynomial_of_linear_generators (c i) (z u)) (S.x y)) ∧ AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ Function.Injective (fderiv ℂ ψ 0) ∧
    (∀ᶠ t in 𝓝 0, ∀ i, cont_diff_and_polynomial_of_linear_generators (c i) (z (ψ t)) = 0) ∧ ∀ b c', c' ∈ S.J b y ↔ padic_matrix_polynomial_condition b (cont_diff_and_polynomial_of_linear_generators c' ∘ ψ) 0
def weighted_action_condition {X : Box (R + s) s κ} (Z : SubexponentialWeightedAction X) : Prop := ∀ᵐ y ∂X.τ.prod X.μ, let Λ := Z.Λ.exi_113
  ∃ (k g : Submodule ℝ (upper_half_plane_relation Λ.ι)) (G₁ : Submonoid (upper_half_plane_relation Λ.ι)), NaturalScalarFamilyCondition Λ.coordinate_weight k ∧ (∀ u ∈ rel_index_bound_and_finite_cover k, Λ.configuration_permutation_subgroup u) ∧ (∃ v ∈ k, Λ.arithmeticAction_1 v 0 ≠ 0) ∧
    (∀ a ∈ G₁, Λ.configuration_permutation_subgroup a ∧ ideal_tuple_condition Λ.coordinate_weight a ∧ a⁻¹ ∈ G₁ ∧ exists_alg_equiv_of_fixed_values a k = k ∧ exists_alg_equiv_of_fixed_values a g = g) ∧ Matrix.diagonal Λ.coordinate_weight ∉ g ∧
    (∀ v ∈ g, (∀ t : ℝ, NormedSpace.exp (t • v) ∈ G₁) ∧ ∀ v' ∈ g, v * v' - v' * v ∈ g) ∧
    (∀ (c : ℝ → upper_half_plane_relation Λ.ι) v, HasDerivAt c v 0 → c 0 = 1 → (∀ᶠ t in 𝓝 0, c t ∈ G₁) → v ∈ g) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.reduction_parameter_condition γ ∧
      (∀ᶠ u in 𝓝 y.2, X.q u = X.q y.2 → γ (fun i => Z.z (α, y.2) u (Fin.castAdd s i)) = fun i => Z.z y u (Fin.castAdd s i)) ∧
      ∀ᶠ u in 𝓝[rel_index_bound_and_finite_cover k] 1, ∃ u' ∈ rel_index_bound_and_finite_cover k, ∃ a ∈ G₁, Λ.reduction_parameter_condition (Λ.arithmeticAction_1 (u' * a)⁻¹ ∘ γ ∘ Λ.arithmeticAction_1 u)
def exists_coordinate_slice_degree_lt_three (z : E (R + s)) : E s := fun j => z (Fin.natAdd R j)
structure ScaledFiltrationCompatibility {X : Box (R + s) s κ} {r : ℕ} {HomogeneousMonomialCircuit} (S : BoxMeasureSpace X r HomogeneousMonomialCircuit) (Z : SubexponentialWeightedAction X) where
  L : IntegralMatrixWitness Z.Λ.coordinate_weight
  ok : L.PolynomialBranchConditions
  e : L.I ≃ X.I
  al : L.Ξ → ℕ → X.I
  cod : (ℕ → L.I) → E (R + s)
  c : (ℕ → X.I) → E (R + s) → E (R + s)
  b : L.WittCoordinateLift → upper_half_plane_relation Z.Λ.ι
  a : L.Ξ → upper_half_plane_relation Z.Λ.ι
  f : L.Ξ → (Fin r ↪ Fin (R + s))
  transfer_invariant_valuation_predicate : L.Ξ → E r → E (R + s)
  pr : S.Y → L.WittCoordinateLift
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : (ℕ → X.I) × (ℕ → L.I) × ℝ → L.WittCoordinateLift
  mp : L.p.map e = X.p ∧ MeasurePreserving al L.τ X.τ ∧ MeasurePreserving cod L.μ X.μ ∧ MeasurePreserving pr S.P L.P ∧
    IsProbabilityMeasure ρ ∧ MeasurePreserving Θ (X.τ.prod ρ) L.P
  mea_102 : Measurable (Function.uncurry c) ∧ Measurable b ∧ Measurable a ∧ ∀ φ, MeasurableSet {ξ | f ξ = φ}
  code : (∀ x, cod x ∈ closure X.V ∧ cod x = X.β (e (x 0)) (cod fun k => x (k + 1))) ∧ (∀ z, al (L.S z) = bound_of_adjoint_spectral_condition (e z.2) (al z.1)) ∧
    (∀ ξ t, transfer_invariant_valuation_predicate ξ t = Z.Λ.arithmeticAction_1 (a ξ) (Function.extend (f ξ) t 0)) ∧ (∀ y, ideal_tuple_condition Z.Λ.coordinate_weight (b y)) ∧ (∀ z, al (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧
    ∀ ξ coordinate_values x, al ξ = al coordinate_values → L.s (ξ, x) = L.s (coordinate_values, x) ∧ b (ξ, x) = b (coordinate_values, x)
  fr : ∀ᵐ y ∂L.P, Z.Λ.configuration_permutation_subgroup (L.s y) ∧ Z.Λ.configuration_permutation_subgroup (b y) ∧ Z.Λ.configuration_permutation_subgroup (L.u (y.1, y.2 0)) ∧ Z.Λ.configuration_permutation_subgroup (a y.1) ∧ ideal_tuple_condition Z.Λ.coordinate_weight (a y.1) ∧
    EqOn (c (al y.1)) (Z.Λ.arithmeticAction_1 (L.s y * b y) ∘ Z.z (al y.1, cod y.2)) (B _) ∧ (∀ g ∈ [L.s y, b y, L.a y], ∀ z z', exists_coordinate_slice_degree_lt_three z = exists_coordinate_slice_degree_lt_three z' ↔ exists_coordinate_slice_degree_lt_three (Z.Λ.arithmeticAction_1 g z) = exists_coordinate_slice_degree_lt_three (Z.Λ.arithmeticAction_1 g z')) ∧
    (b (L.T y))⁻¹ * L.a y * b y = Z.A (cod y.2) ∧ range (transfer_invariant_valuation_predicate (L.T y).1) = Z.Λ.arithmeticAction_1 (L.a y) '' range (transfer_invariant_valuation_predicate y.1)
  inj : ∃ G, (∀ᵐ ξ ∂L.τ, ξ ∈ G) ∧ InjOn (fun ξ => (al ξ, range (transfer_invariant_valuation_predicate ξ))) G
  exists_glued_residue_data : ∀ᵐ y ∂S.P, pr (S.T y) = L.T (pr y) ∧ cod (pr y).2 = S.x y ∧ (∀ k, al (pr y).1 k = S.a (S.T.symm^[k + 1] y)) ∧
    ∃ ψ : E r → E (R + s), AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ c (al (pr y).1) ∘ ψ =ᶠ[𝓝 0] Z.Λ.arithmeticAction_1 (L.s (pr y)) ∘ transfer_invariant_valuation_predicate (pr y).1 ∧
      ∀ k c', c' ∈ S.J k y ↔ padic_matrix_polynomial_condition k (cont_diff_and_polynomial_of_linear_generators c' ∘ ψ) 0
  fn : ∀ v, L.ControlledDifferential v → ∃ v' : L.Ξ → Submodule ℝ (upper_half_plane_relation Z.Λ.ι), submodule_family_condition v' ∧ ∀ᵐ y ∂L.P, v y = v' y.1
  all : ∀ v, L.ControlledDifferential v → ∀ᵐ z ∂(X.τ.prod X.τ).prod ρ, exists_alg_equiv_of_fixed_values (b (Θ (z.1.1, z.2)))⁻¹ (v (Θ (z.1.1, z.2))) = exists_alg_equiv_of_fixed_values (b (Θ (z.1.2, z.2)))⁻¹ (v (Θ (z.1.2, z.2))) ∧
    Z.Λ.arithmeticAction_1 (b (Θ (z.1.1, z.2)))⁻¹ '' range (transfer_invariant_valuation_predicate (Θ (z.1.1, z.2)).1) = Z.Λ.arithmeticAction_1 (b (Θ (z.1.2, z.2)))⁻¹ '' range (transfer_invariant_valuation_predicate (Θ (z.1.2, z.2)).1)
  shift : ∃ F : (ℕ → L.I) × ℝ → (ℕ → L.I) × ℝ, MeasurePreserving (fun z => (bound_of_adjoint_spectral_condition (e (z.2.1 0)) z.1, F z.2)) (X.τ.prod ρ) (X.τ.prod ρ) ∧
    ∀ᵐ z ∂X.τ.prod ρ, L.T (Θ z) = Θ (bound_of_adjoint_spectral_condition (e (z.2.1 0)) z.1, F z.2)
section
variable {r' j : ℕ} {X : Box (R + s) s κ} {HomogeneousMonomialCircuit : (E (r' + j) → E (R + s)) → Prop} {S : BoxMeasureSpace X (r' + j) HomogeneousMonomialCircuit} {Z : SubexponentialWeightedAction X} (Y : ScaledFiltrationCompatibility S Z)
def ScaledFiltrationCompatibility.prime_quotient_substitution_relations (ξ : Y.L.Ξ) (g : upper_half_plane_relation Z.Λ.ι) : Set (E (r' + j)) := (Z.Λ.arithmeticAction_1 g ∘ Y.transfer_invariant_valuation_predicate ξ) ⁻¹' (Y.c (Y.al ξ) '' B _)
def ScaledFiltrationCompatibility.exi_103 (ξ : Y.L.Ξ) (g : upper_half_plane_relation Z.Λ.ι) : E (r' + j) → E (R + s) := Function.invFunOn (Y.c (Y.al ξ)) (B _) ∘ Z.Λ.arithmeticAction_1 g ∘ Y.transfer_invariant_valuation_predicate ξ
def ScaledFiltrationCompatibility.TranslatedThresholdFamily (P : FermionicVacuumRelations Y.L) : Prop := (∀ i, P.e i = X.d ^ ((r' + j) * X.n (Y.e i))) ∧ (∀ ξ coordinate_values, Y.al ξ = Y.al coordinate_values → P.m ξ = P.m coordinate_values) ∧ ∀ᵐ ξ ∂Y.L.τ,
  (∀ g ∈ rel_index_bound_and_finite_cover (P.m ξ), Z.Λ.configuration_permutation_subgroup g ∧ (∀ z z', exists_coordinate_slice_degree_lt_three z = exists_coordinate_slice_degree_lt_three z' → exists_coordinate_slice_degree_lt_three (Z.Λ.arithmeticAction_1 g z) = exists_coordinate_slice_degree_lt_three (Z.Λ.arithmeticAction_1 g z')) ∧
    (g ∈ rel_index_bound_and_finite_cover (P.n ξ) ↔ range (exists_coordinate_slice_degree_lt_three ∘ Z.Λ.arithmeticAction_1 g ∘ Y.transfer_invariant_valuation_predicate ξ) = range (exists_coordinate_slice_degree_lt_three ∘ Y.transfer_invariant_valuation_predicate ξ))) ∧
  (∀ g ∈ rel_index_bound_and_finite_cover (P.l ξ), range (Z.Λ.arithmeticAction_1 g ∘ Y.transfer_invariant_valuation_predicate ξ) = range (Y.transfer_invariant_valuation_predicate ξ)) ∧ ∀ g, (ξ, g) ∈ P.SelfAdjointLieProjection → Z.Λ.configuration_permutation_subgroup g ∧ EvenHeightInequalities X r' j (Y.prime_quotient_substitution_relations ξ g ∩ Y.exi_103 ξ g ⁻¹' X.V) (Y.exi_103 ξ g) ∧
    (P.t (ξ, g)).map Y.cod = ((X.X.T (Y.prime_quotient_substitution_relations ξ g) (Y.exi_103 ξ g)).map (Y.exi_103 ξ g)).restrict X.V ∧
    ∀ᵐ x ∂P.t (ξ, g), (∀ k, Y.cod (fun n => x (n + k)) ∈ X.V) ∧ Z.Λ.arithmeticAction_1 (Y.L.s (ξ, x)) 0 = Y.c (Y.al ξ) (Y.cod x)
def ScaledFiltrationCompatibility.LieFactorIsomorphism {H : ScaleStepHypotheses Y.L} (W : IsRationalIsomorphismWithDenominators H) : Prop := W.b = Y.b ∧ (∀ ξ coordinate_values, W.pa ξ = W.pa coordinate_values ↔ Y.al ξ = Y.al coordinate_values) ∧
  W.Q = ((X.τ.prod X.τ).prod Y.ρ).map (fun z => (Y.Θ (z.1.1, z.2), Y.Θ (z.1.2, z.2))) ∧ ∀ᵐ z ∂W.Q, ∃ (γ : E (R + s) → E (R + s)) (d : upper_half_plane_relation Z.Λ.ι → upper_half_plane_relation Z.Λ.ι),
    Z.Λ.reduction_parameter_condition γ ∧ Z.z (Y.al z.1.1, Y.cod z.1.2) =ᶠ[𝓝 (Y.cod z.1.2)] γ ∘ Z.z (Y.al z.2.1, Y.cod z.1.2) ∧ AnalyticAt ℝ d 1 ∧
    ∀ᶠ g in 𝓝[rel_index_bound_and_finite_cover (exists_alg_equiv_of_fixed_values (Y.b z.1)⁻¹ (H.m z.1.1))] 1, Z.Λ.configuration_permutation_subgroup (d g) ∧ ideal_tuple_condition Z.Λ.coordinate_weight (d g) ∧ Z.Λ.reduction_parameter_condition (Z.Λ.arithmeticAction_1 (W.Γ z g * d g)⁻¹ ∘ γ ∘ Z.Λ.arithmeticAction_1 g)
def ScaledFiltrationCompatibility.EquivariantFiltrationFamily (H K : ScaleStepHypotheses Y.L) : Prop := ∀ᵐ ξ ∂Y.L.τ, ∃ k : Submodule ℝ (upper_half_plane_relation Z.Λ.ι), NaturalScalarFamilyCondition Z.Λ.coordinate_weight k ∧
  (∀ v, v ∈ k ↔ v ∈ K.l ξ ∧ exists_coordinate_slice_degree_lt_three (Z.Λ.arithmeticAction_1 v 0) = 0) ∧ k ⊔ H.l ξ = K.l ξ ∧ (∀ v ∈ k, (∀ z, exists_coordinate_slice_degree_lt_three z = 0 → Z.Λ.arithmeticAction_1 v z = 0) → v ∈ H.l ξ) ∧
  (K.l ξ ≠ H.l ξ → ∃ v ∈ k, Z.Λ.arithmeticAction_1 v 0 ≠ 0)
def ScaledFiltrationCompatibility.StableLiftFamily (P : FermionicVacuumRelations Y.L) (H : ScaleStepHypotheses Y.L) : Prop := H.l = P.l ∧ H.n = P.n ∧ H.m = P.m ∧ (∀ z, H.e z = P.e z.2) ∧
  ∀ᵐ y ∂Y.L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ P.SelfAdjointLieProjection) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (Y.L.s y) (P.r y)) = ((P.t (y.1, g)).map fun x => Y.L.s (y.1, x)).restrict (ball (Y.L.s y) (P.r y))
end
def box_parametrization_principle (p : ∀ {R s κ r' j : ℕ} {X : Box (R + s) s κ} {HomogeneousMonomialCircuit : (E (r' + j) → E (R + s)) → Prop} {S : BoxMeasureSpace X (r' + j) HomogeneousMonomialCircuit} {Z : SubexponentialWeightedAction X}, ScaledFiltrationCompatibility S Z → Prop) : Prop :=
  ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (HomogeneousMonomialCircuit : (E (r' + j) → E (R + s)) → Prop) (S : BoxMeasureSpace X (r' + j) HomogeneousMonomialCircuit) (Z : SubexponentialWeightedAction X) (Y : ScaledFiltrationCompatibility S Z),
    (∀ ψ, HomogeneousMonomialCircuit ψ → EvenHeightInequalities X r' j (B _) ψ) → p Y
def theta_presentation_condition_1 : Prop := ∀ (R s κ r : ℕ) (X : Box (R + s) s κ) (HomogeneousMonomialCircuit : (E r → E (R + s)) → Prop) (S : BoxMeasureSpace X r HomogeneousMonomialCircuit) (Z : SubexponentialWeightedAction X), Nonempty (ScaledFiltrationCompatibility S Z)
def lattice_exponential_torsion_criterion : Prop := box_parametrization_principle fun Y => ∃ P, Y.TranslatedThresholdFamily P
def analytic_index_type : Prop := box_parametrization_principle fun Y => ∀ P H, Y.TranslatedThresholdFamily P → Y.StableLiftFamily P H → ∃ W : IsRationalIsomorphismWithDenominators H, Y.LieFactorIsomorphism W
def analytic_continuation_hypothesis_1 : Prop := box_parametrization_principle fun Y => ∀ P H K, Y.TranslatedThresholdFamily P → Y.StableLiftFamily P H → K.Over H → Y.EquivariantFiltrationFamily H K
def continuous_measure_condition : Prop := box_parametrization_principle fun {_ _ _ _ _ _ _ S _} Y => ∀ P (H K : ScaleStepHypotheses Y.L) (W : IsRationalIsomorphismWithDenominators H), Y.TranslatedThresholdFamily P → Y.StableLiftFamily P H → K.Over H → K.scale_step_condition → Y.LieFactorIsomorphism W →
  (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → IndependentTriple S
def analytic_differentiability_condition_38 : Prop := box_parametrization_principle fun {_ _ _ _ _ _ _ _ Z} Y => ∀ P H K (W : IsRationalIsomorphismWithDenominators H), Y.TranslatedThresholdFamily P → Y.StableLiftFamily P H → K.Over H → K.scale_step_condition → Y.LieFactorIsomorphism W → Y.EquivariantFiltrationFamily H K →
  ¬ (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → weighted_action_condition Z
def analytic_differential_condition_56 : Prop := ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (HomogeneousMonomialCircuit : (E (r' + j) → E (R + s)) → Prop) (S : BoxMeasureSpace X (r' + j) HomogeneousMonomialCircuit) (Z : SubexponentialWeightedAction X),
  (∀ ψ, HomogeneousMonomialCircuit ψ → EvenHeightInequalities X r' j (B _) ψ) → IndependentTriple S ∨ weighted_action_condition Z
theorem closed_subgroup_of_adjoint_generators (h1 : theta_presentation_condition_1) (h2 : lattice_exponential_torsion_criterion) (h3 : scale_step_realization) (h4 : polynomial_filtration_condition_2) (h5 : analytic_index_type) (abv_100 : analytic_continuation_hypothesis_1) (h7 : continuous_measure_condition) (h_loc_9582 : analytic_differentiability_condition_38) : analytic_differential_condition_56 := by
  intro R s κ r' j X HomogeneousMonomialCircuit S Z h
  obtain ⟨Y⟩ := h1 R s κ _ X HomogeneousMonomialCircuit S Z
  obtain ⟨P, hP⟩ := h2 R s κ r' j X HomogeneousMonomialCircuit S Z Y h
  obtain ⟨H, hH⟩ := h3 _ _ Y.L P Y.ok
  obtain ⟨K, hK, hM⟩ := h4 _ _ Y.L H Y.ok
  obtain ⟨W, hW⟩ := h5 R s κ r' j X HomogeneousMonomialCircuit S Z Y h P H hP hH
  by_cases hc : ∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ
  · exact .inl (h7 R s κ r' j X HomogeneousMonomialCircuit S Z Y h P H K W hP hH hK hM hW hc)
  · exact .inr (h_loc_9582 R s κ r' j X HomogeneousMonomialCircuit S Z Y h P H K W hP hH hK hM hW (abv_100 R s κ r' j X HomogeneousMonomialCircuit S Z Y h P H K hP hH hK) hc)

end Ana_100

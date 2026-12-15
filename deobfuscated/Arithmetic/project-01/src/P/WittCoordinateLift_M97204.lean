import P.EtaleSolutionProductRatio_M81006

set_option autoImplicit false
noncomputable section
def Ana_100.bound_of_adjoint_spectral_condition {I : Type} (i : I) (α : ℕ → I) : ℕ → I := fun n => Nat.casesOn n i α
namespace Ana_100.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
def analytic_extension_hypothesis_4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y Z I : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Countable I] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (x : Y → Z) (a : Z → I) (S : Z → Z) (p : I → ℝ)
  (A : Z → upper_half_plane_relation ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → Measurable x → Measurable S → (∀ i, MeasurableSet {z | a z = i}) →
    Function.Injective (fun z => (a z, S z)) → (∀ᵐ y ∂P, x (T y) = S (x y)) →
    (∀ i D, MeasurableSet D → P.real {y | a (x y) = i ∧ x (T y) ∈ D} = p i * P.real (x ⁻¹' D)) → Summable (fun i => p i * Real.log (p i)) →
    Measurable A → has_negligible_height P T 0 (A ∘ x) → valuation_derivation_compatible P (A ∘ x) → submodule_family_condition v → (∀ᵐ y ∂P, (v y).map (A (x y)).mulVecLin = v (T y)) →
    ∀ i (c : ℕ → ι → ℝ) (D : Set (Z × (ℕ → ℝ))), MeasurableSet D →
      P.real {y | a (x y) = i ∧ (x (T y), fun k => infDist (c k) (v (T y) : Set (ι → ℝ))) ∈ D} =
        p i * P.real {y | (x y, fun k => infDist (c k) (v y : Set (ι → ℝ))) ∈ D}

structure IntegralMatrixWitness (w : ι → ℝ) where
  Ξ : Type
  I : Type
  [h_arg_1468 : MeasurableSpace Ξ] [h_arg_9027 : StandardBorelSpace Ξ] [mem_prime_ideal_iff_dvd : MeasurableSpace I] [pre_100 : Countable I] [generated_algebra_coordinate_derivation : DiscreteMeasurableSpace I]
  τ : Measure Ξ
  p : Measure I
  [h_loc_6495 : IsProbabilityMeasure τ] [pp : IsProbabilityMeasure p]
  S : Ξ × I ≃ᵐ Ξ
  inv : MeasurePreserving S (τ.prod p) τ
  A : Ξ × I → upper_half_plane_relation ι
  u : Ξ × I → upper_half_plane_relation ι
  s : Ξ × (ℕ → I) → upper_half_plane_relation ι
  mea_102 : Measurable A ∧ Measurable u ∧ Measurable s
  lo : (∀ z, ideal_tuple_condition w (A z) ∧ Moc_103 w (u z - 1)) ∧ ∀ y, Moc_103 w (s y - 1)
attribute [instance] IntegralMatrixWitness.h_arg_1468 IntegralMatrixWitness.h_arg_9027 IntegralMatrixWitness.mem_prime_ideal_iff_dvd IntegralMatrixWitness.pre_100 IntegralMatrixWitness.generated_algebra_coordinate_derivation IntegralMatrixWitness.h_loc_6495 IntegralMatrixWitness.pp
variable {w : ι → ℝ} (L : IntegralMatrixWitness w)
abbrev IntegralMatrixWitness.WittCoordinateLift := L.Ξ × (ℕ → L.I)
def IntegralMatrixWitness.μ : Measure (ℕ → L.I) := Measure.infinitePi fun _ => L.p
def IntegralMatrixWitness.P : Measure L.WittCoordinateLift := L.τ.prod L.μ
def IntegralMatrixWitness.T (y : L.WittCoordinateLift) : L.WittCoordinateLift := (L.S (y.1, y.2 0), fun n => y.2 (n + 1))
def IntegralMatrixWitness.a (y : L.WittCoordinateLift) : upper_half_plane_relation ι := L.A (y.1, y.2 0)
def IntegralMatrixWitness.Φ (z : L.Ξ × L.I) (g : upper_half_plane_relation ι) : upper_half_plane_relation ι := L.u z * L.A z * g * (L.A z)⁻¹
def IntegralMatrixWitness.PolynomialBranchConditions : Prop := has_negligible_height L.P L.T w L.a ∧ (∀ᵐ y ∂L.P, L.s (L.T y) = L.Φ (y.1, y.2 0) (L.s y)) ∧
  ∃ G, (∀ᵐ y ∂L.P, y ∈ G) ∧ InjOn (fun y : L.WittCoordinateLift => (y.1, L.s y)) G
def IntegralMatrixWitness.ControlledDifferential (v : L.WittCoordinateLift → Submodule ℝ (upper_half_plane_relation ι)) : Prop := submodule_family_condition v ∧ ∀ᵐ y ∂L.P, NaturalScalarFamilyCondition w (v y) ∧ v (L.T y) = exists_alg_equiv_of_fixed_values (L.a y) (v y)

def analytic_parameter_condition_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntegralMatrixWitness w) (π : L.WittCoordinateLift → ℝ) (c : Kernel (L.Ξ × ℝ) (ℕ → L.I))
  [IsMarkovKernel c] (G : Set L.WittCoordinateLift), L.PolynomialBranchConditions → Measurable π → (L.P.map fun y => (y.1, π y)).compProd c = L.P.map (fun y => ((y.1, π y), y.2)) →
    (∀ᵐ y ∂L.P, y ∈ G) → (∀ y ∈ G, ∀ y' ∈ G, y.1 = y'.1 → y.2 0 = y'.2 0 → (π y = π y' ↔ π (L.T y) = π (L.T y'))) →
    ∃ v : L.Ξ × ℝ → Submodule ℝ (upper_half_plane_relation ι), submodule_family_condition v ∧ L.ControlledDifferential (fun y => v (y.1, π y)) ∧
      ∀ᵐ y ∂L.P, LieGeneratingWeights (v (y.1, π y)) ((c (y.1, π y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))

structure ScaleStepHypotheses where
  l : L.Ξ → Submodule ℝ (upper_half_plane_relation ι)
  n : L.Ξ → Submodule ℝ (upper_half_plane_relation ι)
  m : L.Ξ → Submodule ℝ (upper_half_plane_relation ι)
  σ : Kernel L.Ξ (upper_half_plane_relation ι)
  lam : Kernel L.Ξ (upper_half_plane_relation ι)
  κ : Kernel (L.Ξ × upper_half_plane_relation ι) (upper_half_plane_relation ι)
  e : L.Ξ × L.I → NNReal
  sf : IsSFiniteKernel σ ∧ IsSFiniteKernel lam ∧ IsSFiniteKernel κ ∧ Measurable e
  scaled_pair_sum : L.ControlledDifferential (l ·.1) ∧ L.ControlledDifferential (n ·.1) ∧ L.ControlledDifferential (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, L.p {z.2} • σ (L.S z) = (σ z.1).map (L.Φ z) ∧ 0 < e z ∧
    ∀ g, κ (L.S z, L.Φ z g) = e z • (κ (z.1, g)).map (L.Φ z)
  pt : ∀ᵐ y ∂L.P, L.μ.map (fun x => L.s (y.1, x)) ≤ σ y.1 ∧ (∃ O ∈ 𝓝 (L.s y), σ y.1 O = L.μ.map (fun x => L.s (y.1, x)) O) ∧
    LieGeneratingWeights (m y.1) ((σ y.1).map ((L.s y)⁻¹ * ·)) ∧ LieGeneratingWeights (l y.1) ((κ (y.1, L.s y)).map ((L.s y)⁻¹ * ·))
  geometric_reduction_of_scalar_tower : ∀ᵐ ξ ∂L.τ, IsLocallyFiniteMeasure (lam ξ) ∧ (∀ X ∈ l ξ, (lam ξ).map (· * ex X) = lam ξ ∧ ∀ g, κ (ξ, g * ex X) = κ (ξ, g)) ∧
    (∀ g, ∀ᵐ g' ∂κ (ξ, g), Moc_103 w (g - 1) ∧ ∃ X ∈ l ξ, g' = g * ex X) ∧ (∀ᵐ g ∂lam ξ, κ (ξ, g) ≠ 0) ∧ (∀ R, ∃ C : NNReal, ∀ g, κ (ξ, g) (ball 0 R) ≤ C) ∧
    ∀ F φ, Measurable F → Measurable φ → ∫⁻ g, F g * measure_estimate_of_continuous_graph (l ξ) φ g ∂σ ξ = ∫⁻ g, φ g * ∫⁻ g', F g' ∂κ (ξ, g) ∂lam ξ
variable {L}
def ScaleStepHypotheses.scale_step_condition (H : ScaleStepHypotheses L) : Prop := ∀ᵐ ξ ∂L.τ, ∀ X ∈ H.n ξ, (∀ t : ℝ, (H.lam ξ).map (· * ex (t • X)) = H.lam ξ) → X ∈ H.l ξ
def ScaleStepHypotheses.Over (K H : ScaleStepHypotheses L) : Prop := K.n = H.n ∧ K.m = H.m ∧ K.σ = H.σ ∧ K.lam = H.lam ∧
  ∀ᵐ ξ ∂L.τ, H.l ξ ≤ K.l ξ ∧ ∀ g, K.κ (ξ, g) = (le_pow_of_le_exponent (option_equiv_left_rename_some (K.l ξ) (H.l ξ))).bind fun v => H.κ (ξ, g * ex v)
def polynomial_filtration_condition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntegralMatrixWitness w) (H : ScaleStepHypotheses L), L.PolynomialBranchConditions → ∃ K : ScaleStepHypotheses L, K.Over H ∧ K.scale_step_condition
def polynomial_reduction_condition_30 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntegralMatrixWitness w) (K : ScaleStepHypotheses L), L.PolynomialBranchConditions → ∀ η > (0 : ENNReal),
  ∃ G, MeasurableSet G ∧ L.P Gᶜ ≤ η ∧ ∀ (ψ : upper_half_plane_relation ι → ℝ) (R : ℝ), Continuous ψ → HasCompactSupport ψ → ∀ ε > (0 : ENNReal), ∃ c₀, ∀ c ≥ c₀,
    ∀ y ∈ G, L.T^[c] y ∈ G → ∫⁻ g in ball 0 R, ‖∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y * (automorphy_factor_action L.T L.a c y)⁻¹ * g * automorphy_factor_action L.T L.a c y) -
      ∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y)‖ₑ ∂(K.lam (L.T^[c] y).1).map ((L.s (L.T^[c] y))⁻¹ * ·) ≤ ε

structure Pair (K : ScaleStepHypotheses L) where
  Q : Measure (L.WittCoordinateLift × L.WittCoordinateLift)
  b : L.WittCoordinateLift → upper_half_plane_relation ι
  D : L.WittCoordinateLift → NNReal
  Γ : L.WittCoordinateLift × L.WittCoordinateLift → upper_half_plane_relation ι → upper_half_plane_relation ι
  inv : Measure.QuasiMeasurePreserving (Prod.map L.T L.T) Q Q ∧ Q.map Prod.fst = L.P ∧ Q.map Prod.swap = Q
  mea_102 : Measurable b ∧ Measurable D ∧ ∀ y, ideal_tuple_condition w (b y) ∧ 0 < D y
  iterate_diff_tendsto_in_measure : ∀ F : L.WittCoordinateLift → ℝ, Measurable F → TendstoInMeasure Q (fun n z => F (L.T^[n] z.1) - F (L.T^[n] z.2)) atTop 0
  sta_101 : ∀ᵐ z ∂Q, z.1.2 = z.2.2 ∧ (b (L.T z.1))⁻¹ * L.a z.1 * b z.1 = (b (L.T z.2))⁻¹ * L.a z.2 * b z.2 ∧
    (∀ v ∈ [K.l, K.n, K.m], exists_alg_equiv_of_fixed_values (b z.1)⁻¹ (v z.1.1) = exists_alg_equiv_of_fixed_values (b z.2)⁻¹ (v z.2.1)) ∧
    K.e (z.1.1, z.1.2 0) * D (L.T z.1) / D z.1 = K.e (z.2.1, z.2.2 0) * D (L.T z.2) / D z.2
  recursive_weight_bound : ∀ᵐ z ∂Q, let M := rel_index_bound_and_finite_cover (exists_alg_equiv_of_fixed_values (b z.1)⁻¹ (K.m z.1.1))
    AnalyticAt ℝ (Γ z) 1 ∧ (∀ g ∈ M, Tendsto (fun t => finitary_rank_one_update w t * Γ z (finitary_rank_one_update w (-t) * g * finitary_rank_one_update w t) * finitary_rank_one_update w (-t)) atTop (𝓝 g)) ∧
    (∀ᶠ g in 𝓝[M] 1, g⁻¹ * Γ z g ∈ rel_index_bound_and_finite_cover (exists_alg_equiv_of_fixed_values (b z.1)⁻¹ (K.n z.1.1)) ∧ Γ z.swap (Γ z g) = g) ∧
    ∃ O ∈ 𝓝 (1 : upper_half_plane_relation ι), ∀ᵐ x ∂L.μ, (b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2 ∈ O →
      Γ z ((b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2) = (b z.1)⁻¹ * (L.s z.1)⁻¹ * L.s (z.1.1, x) * b z.1
def Pair.IndependentTriple {K : ScaleStepHypotheses L} (Z : Pair K) : Prop :=
  ∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[rel_index_bound_and_finite_cover (exists_alg_equiv_of_fixed_values (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ rel_index_bound_and_finite_cover (exists_alg_equiv_of_fixed_values (Z.b z.1)⁻¹ (K.l z.1.1))
def analytic_extension_condition_11 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntegralMatrixWitness w) (K : ScaleStepHypotheses L) (Z : Pair K), L.PolynomialBranchConditions → K.scale_step_condition → Z.IndependentTriple

def continuity_hypothesis : Prop := ∀ (J : Type) [Fintype J] (ρ j : J → ℝ) (i₀ : J), (∀ i, 0 < ρ i ∧ ρ i < j i) → ∃ c > (0 : ℝ), ∃ k : ℕ, ∀ ε ∈ Ioo 0 c,
  ∀ (N : J → ℕ → ℕ → ℝ) (C : ℕ → ℝ), (∀ n, 1 ≤ C n) → (∀ i a b, 0 ≤ N i a b) → 0 < N i₀ 0 0 →
    (∀ i (a b a' b' : ℕ), N i a' b' ≤ C a * C b * C a' * C b' *
      Real.exp (ρ i * (b' - b) - j i * (a' - a) + ε * (|(a' : ℝ) - a| + |(b' : ℝ) - b|)) * N i a b) →
    ∃ b : ℕ → ℕ, ∀ᶠ a : ℕ in atTop, (1 + c) * a ≤ b a ∧ ρ i₀ * b a ≤ 2 * j i₀ * a ∧ b a ≤ b (a + 1) ∧ b a < b (a + k) ∧
      (∀ i, c * N i a (b a) ≤ C a * C (b a)) ∧ ∃ i, 1 ≤ C a * C (b a) * N i a (b a)
def polynomial_descent_of_iterate : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntegralMatrixWitness w) (K : ScaleStepHypotheses L), L.PolynomialBranchConditions → K.scale_step_condition → ∀ᵐ y ∂L.P,
  ∀ ξ : upper_half_plane_relation ι → upper_half_plane_relation ι, (∀ i j, CompatibleThetaPair (ξ · i j)) → (∀ g ∈ rel_index_bound_and_finite_cover (K.m y.1), ξ g ∈ K.n y.1 ∧
      Tendsto (fun t => finitary_rank_one_update w (-t) * ξ (finitary_rank_one_update w t * g * finitary_rank_one_update w (-t)) * finitary_rank_one_update w t) atTop (𝓝 0)) →
    (∀ φ : upper_half_plane_relation ι → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ g, fderiv ℝ φ g (g * ξ g) ∂(K.lam y.1).map ((L.s y)⁻¹ * ·) = 0) →
    ∀ g ∈ rel_index_bound_and_finite_cover (K.m y.1), ξ g ∈ K.l y.1
structure FermionicVacuumRelations (L : IntegralMatrixWitness w) where
  l : L.Ξ → Submodule ℝ (upper_half_plane_relation ι)
  n : L.Ξ → Submodule ℝ (upper_half_plane_relation ι)
  m : L.Ξ → Submodule ℝ (upper_half_plane_relation ι)
  t : Kernel (L.Ξ × upper_half_plane_relation ι) (ℕ → L.I)
  e : L.I → NNReal
  SelfAdjointLieProjection : Set (L.Ξ × upper_half_plane_relation ι)
  O : L.Ξ → Set (upper_half_plane_relation ι)
  r : L.WittCoordinateLift → NNReal
  sf : IsSFiniteKernel t ∧ MeasurableSet SelfAdjointLieProjection ∧ Measurable r ∧ ∀ i, 0 < e i
  scaled_pair_sum : L.ControlledDifferential (l ·.1) ∧ L.ControlledDifferential (n ·.1) ∧ L.ControlledDifferential (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, O (L.S z) ⊆ L.Φ z '' O z.1 ∧ (∀ᵐ x ∂L.μ, x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z)) ∧ ∀ g,
    ((L.S z, L.Φ z g) ∈ SelfAdjointLieProjection ↔ (z.1, g) ∈ SelfAdjointLieProjection) ∧ t (L.S z, L.Φ z g) = e z.2 • ((t (z.1, g)).restrict {x | x 0 = z.2}).map (fun x k => x (k + 1)) ∧
      ∀ᵐ x ∂t (z.1, g), (x 0 = z.2 → L.s (L.T (z.1, x)) = L.Φ z (L.s (z.1, x))) ∧ (x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z))
  cos : ∀ᵐ ξ ∂L.τ, ∀ g, t (ξ, g) univ < ⊤ ∧ (∀ X ∈ l ξ, t (ξ, g * ex X) = t (ξ, g) ∧ ((ξ, g) ∈ SelfAdjointLieProjection → (ξ, g * ex X) ∈ SelfAdjointLieProjection)) ∧
    ∀ᵐ x ∂t (ξ, g), (ξ, g) ∈ SelfAdjointLieProjection ∧ ∃ X ∈ l ξ, L.s (ξ, x) = g * ex X
  sym : ∀ F : L.WittCoordinateLift × (ℕ → L.I) → ENNReal, Measurable F →
    ∫⁻ y, ∫⁻ x, F (y, x) ∂t (y.1, L.s y) ∂L.P = ∫⁻ y, ∫⁻ x, F ((y.1, x), y.2) ∂t (y.1, L.s y) ∂L.P
  pt : ∀ᵐ y ∂L.P, 0 < r y ∧ (y.1, L.s y) ∈ SelfAdjointLieProjection ∧ ball (L.s y) (r y) ⊆ O y.1 ∧
    (∀ g ∈ ball (L.s y) (r y), (y.1, g) ∈ SelfAdjointLieProjection → r y ≤ t (y.1, g) univ ∧ r y * t (y.1, g) {x | L.s (y.1, x) ∈ ball (L.s y) (r y)} ≤ 1) ∧
    LieGeneratingWeights (m y.1) (L.μ.map fun x => (L.s y)⁻¹ * L.s (y.1, x)) ∧ LieGeneratingWeights (l y.1) ((t (y.1, L.s y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))
def scale_step_realization : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntegralMatrixWitness w) (Z : FermionicVacuumRelations L), L.PolynomialBranchConditions → ∃ H : ScaleStepHypotheses L,
  H.l = Z.l ∧ H.n = Z.n ∧ H.m = Z.m ∧ (∀ z, H.e z = Z.e z.2) ∧ ∀ᵐ y ∂L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ Z.SelfAdjointLieProjection) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (L.s y) (Z.r y)) = ((Z.t (y.1, g)).map fun x => L.s (y.1, x)).restrict (ball (L.s y) (Z.r y))
def ScaleStepHypotheses.TwoPointTestFunction (K : ScaleStepHypotheses L) (y₁ y₂ : L.WittCoordinateLift) : Prop := ∃ (c : Submodule ℝ (upper_half_plane_relation ι)) (X Φ : upper_half_plane_relation ι → upper_half_plane_relation ι → upper_half_plane_relation ι),
  c ⊓ K.l y₂.1 = ⊥ ∧ c ⊔ K.l y₂.1 = K.m y₂.1 ∧ (∀ v ∈ c, ∀ t, finitary_rank_one_update w t * v * finitary_rank_one_update w (-t) ∈ c) ∧
  (∀ i j, ∃ p : MvPolynomial (ι × ι ⊕ ι × ι) ℝ, ∀ h v, X h v i j = MvPolynomial.eval (Sum.elim (fun a => h a.1 a.2) fun a => v a.1 a.2) p) ∧
  (∀ v ∈ c, X 1 v = 0) ∧ (∃ h ∈ rel_index_bound_and_finite_cover (K.l y₁.1), ∃ v ∈ c, X h v ≠ 0) ∧
  (∀ h ∈ rel_index_bound_and_finite_cover (K.l y₁.1), Measurable (Φ h) ∧ ∀ v ∈ c, X h v ∈ c ∧ ex (-v) * ex (v + X h v) ∈ rel_index_bound_and_finite_cover (K.n y₂.1) ∧
    Tendsto (fun t => finitary_rank_one_update w (-t) * X h (finitary_rank_one_update w t * v * finitary_rank_one_update w (-t)) * finitary_rank_one_update w t) atTop (𝓝 0) ∧ ∀ k ∈ rel_index_bound_and_finite_cover (K.l y₂.1), Φ h (ex v * k) = ex (v + X h v) * k) ∧
  ∀ᵐ h ∂(K.κ (y₁.1, L.s y₁)).map ((L.s y₁)⁻¹ * ·),
    ((K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)).map (Φ h) = (K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)
def paired_orbit_test_and_nontriviality : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntegralMatrixWitness w) (K : ScaleStepHypotheses L) (Z : Pair K) (G : Set L.WittCoordinateLift), L.PolynomialBranchConditions → ¬ Z.IndependentTriple →
  (∀ᵐ y ∂L.P, y ∈ G) → ∃ y₁ ∈ G, ∃ y₂ ∈ G, K.TwoPointTestFunction y₁ y₂
def continuous_extension_condition_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntegralMatrixWitness w) (K : ScaleStepHypotheses L), L.PolynomialBranchConditions → K.scale_step_condition →
  ∃ G : Set L.WittCoordinateLift, (∀ᵐ y ∂L.P, y ∈ G) ∧ ∀ y₁ ∈ G, ∀ y₂ ∈ G, ¬ K.TwoPointTestFunction y₁ y₂
theorem arithmetic_and_polynomial_implications (a : paired_orbit_test_and_nontriviality) (b : continuous_extension_condition_1) : analytic_extension_condition_11 := fun ι _ _ w L K Z hL hK => by
  by_contra hn
  obtain ⟨G, hG, h⟩ := b ι w L K hL hK
  obtain ⟨y₁, h₁, y₂, h₂, hl⟩ := a ι w L K Z G hL hn hG
  exact h y₁ h₁ y₂ h₂ hl

structure IsRationalIsomorphismWithDenominators (H : ScaleStepHypotheses L) extends Pair H where
  tau_pow_mem : Measure ℝ
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : ℝ × (ℕ → L.I) × ℝ → L.WittCoordinateLift
  pa : L.Ξ → ℝ
  pr : IsProbabilityMeasure tau_pow_mem ∧ IsProbabilityMeasure ρ ∧ Measurable pa ∧ MeasurePreserving Θ (tau_pow_mem.prod ρ) L.P ∧
    Q = ((tau_pow_mem.prod tau_pow_mem).prod ρ).map fun z => (Θ (z.1.1, z.2), Θ (z.1.2, z.2))
  dep : (∀ᵐ z ∂tau_pow_mem.prod ρ, pa (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧ (∀ y, D y = 1) ∧
    ∀ ξ coordinate_values x, pa ξ = pa coordinate_values → L.s (ξ, x) = L.s (coordinate_values, x) ∧ b (ξ, x) = b (coordinate_values, x) ∧ H.m ξ = H.m coordinate_values
  all : ∀ v, L.ControlledDifferential v → ∀ᵐ z ∂Q, exists_alg_equiv_of_fixed_values (b z.1)⁻¹ (v z.1) = exists_alg_equiv_of_fixed_values (b z.2)⁻¹ (v z.2)
def sum_100 {e : ℕ} (h : Submodule ℝ (upper_half_plane_relation ι)) (X : Fin e × Bool → upper_half_plane_relation ι) : ℝ := Matrix.det (Matrix.of fun i j =>
  inner ℝ ((h.comap bounded_correspondence_of_common_source)ᗮ.starProjection (WithLp.toLp 2 fun a => X (i, true) a.1 a.2)) (WithLp.toLp 2 fun a => X (j, false) a.1 a.2))
def smooth_transition_chain_rule (l : Submodule ℝ (upper_half_plane_relation ι)) (a : ι × ι) : upper_half_plane_relation ι := proj_comp_smul_add l (Matrix.single a.1 a.2 1)
def minor_analytic_derivative_condition_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntegralMatrixWitness w) (H K : ScaleStepHypotheses L) (Z : IsRationalIsomorphismWithDenominators H), L.PolynomialBranchConditions → K.Over H → K.scale_step_condition →
  (∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[rel_index_bound_and_finite_cover (exists_alg_equiv_of_fixed_values (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ rel_index_bound_and_finite_cover (exists_alg_equiv_of_fixed_values (Z.b z.1)⁻¹ (K.l z.1.1))) ∧
  ∃ (c : Kernel L.Ξ L.Ξ) (t : Kernel L.WittCoordinateLift (ℕ → L.I)) (m : L.WittCoordinateLift → ℝ), IsMarkovKernel c ∧ IsMarkovKernel t ∧ Measurable m ∧ (∀ y, 0 < m y) ∧
    (L.τ.compProd c).map Prod.swap = L.τ.compProd c ∧ (∀ᵐ ξ ∂L.τ, ∀ᵐ coordinate_values ∂c ξ, Z.pa coordinate_values = Z.pa ξ ∧ K.l coordinate_values = K.l ξ ∧ c coordinate_values = c ξ) ∧
    (L.P.compProd t).map (fun z => (z.1.1, z.2)) = L.P ∧ (∀ᵐ y ∂L.P, LieGeneratingWeights (K.l y.1) ((t y).map fun x => (L.s y)⁻¹ * L.s (y.1, x))) ∧
    ∀ᵐ z ∂Z.Q, ∃ O ∈ 𝓝 (L.s z.2), ∀ᵐ x ∂t z.2, L.s (z.2.1, x) ∈ O →
      let B := Z.b (z.1.1, x) * (Z.b (z.2.1, x))⁻¹ * Z.b z.2 * (Z.b z.1)⁻¹
      exists_alg_equiv_of_fixed_values B (K.l z.1.1) = K.l z.1.1 ∧ ∀ e, let ν := (c z.1.1).restrict {ξ | Module.finrank ℝ (K.l ξ) = Module.finrank ℝ (H.l ξ) + e}
        ν.map (fun ξ (a : Fin e × Bool → ι × ι) => sum_100 (H.l ξ) (fun i => symplectic_similitude_restriction B (smooth_transition_chain_rule (K.l z.1.1) (a i))) / m (ξ, z.1.2) ^ 2) =
          ν.map fun ξ (a : Fin e × Bool → ι × ι) => sum_100 (H.l ξ) (fun i => smooth_transition_chain_rule (K.l z.1.1) (a i)) / m (ξ, z.1.2) ^ 2

end Ana_100.G

module
public import P.ExistsAlgClosedValuationExtension_M90671
public import P.AffineChartOfDegreeGrowth_M98793

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module

def cone_log_height_growth (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N : ℕ), 𝒞.jacobian_level_condition N → ∀ (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L'),
    (∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates t y) G = 0) →
    logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L' ≤
      𝒞.k₁ * logHeight t / finrank ℚ L + F N

def uniform_ideal_growth (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d : ℕ), 𝒞.jacobian_level_condition N → d ≤ N → ∀ (L L' : Type) [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'], finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates t y) G = 0) →
      Real.log |(discr L' : ℝ)| ≤
        finrank L L' * Real.log |(discr L : ℝ)| + F N * (logHeight t + finrank ℚ L)

def arithmetic_growth_hypothesis (F : ℕ → ℕ) : Prop :=
  ∀ (N d : ℕ) (ι : Type) [Fintype ι], d ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ t : ι → L, t ≠ 0 → ∀ H : ℝ,
      F N * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H →
      ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
        ∀ φ : L →+* ℂ, ∃ a, H - F N ≤ Real.log ‖φ (s * t a)‖ ∧
          ∀ a', Real.log ‖φ (s * t a')‖ ≤ H + F N

def nat_endofunction_condition (F : ℕ → ℕ) : Prop :=
  ∀ (N d : ℕ) (ι : Type) [Fintype ι], d ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ t : ι → L, t ≠ 0 →
    ∀ S : Finset Nat.Primes,
      ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
        (∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
          ∃ a, w.valuation L (s * t a) = 1) ∧
        logHeight ![(1 : L), s] ≤ F N * (∑ a, logHeight ![(1 : L), t a] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def uniform_arithmetic_growth_1 (F : ℕ → ℕ) : Prop :=
  ∀ (N d g : ℕ) (ι : Type) [Fintype ι], d ≤ N → g ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ (ω : ι → L) (S : Finset Nat.Primes), ω ≠ 0 → (∀ f, IsIntegral ℤ (ω f)) →
      (∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∃ f, w.valuation L (ω f) = 1) →
      ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
        (∀ f, ∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
          ((q : ℕ) : 𝓞 L) ∈ w.asIdeal → w.valuation L (A f) ≤ 1) ∧
        ∀ f, logHeight ![(1 : L), A f] ≤ F N * (∑ f', logHeight ![(1 : L), ω f'] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def relative_arithmetic_growth (c₀ F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → 0 < c₀ N ∧ ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ S : Finset Nat.Primes, ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≠ 0 ∧
      (∀ q ∈ S, padicValNat (q : ℕ) (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
        padicValNat (q : ℕ) (c₀ N)) ∧
      logHeight ![(1 : L), (θ : L)] ≤ F N * (Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def degree_growth_condition_3 (F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ H : ℝ, F N * (Real.log |(discr L : ℝ)| + 1) ≤ H →
      ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
        (∀ φ : L →+* ℂ, Real.log ‖φ θ‖ ≤ H + F N) ∧
        (∀ φ ψ : L →+* ℂ, φ ≠ ψ → H - F N ≤ Real.log ‖φ θ - ψ θ‖) ∧
        logHeight ![(1 : L), (θ : L)] ≤ finrank ℚ L * (H + F N)

def height_growth_condition_1 (F : ℕ → ℕ) : Prop :=
  ∀ (N d g : ℕ) (ι : Type) [Fintype ι], d ≤ N → g ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ (ω : ι → L) (B : ℝ),
      (∀ φ : L →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (F N * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L), A f] ≤ F N * (∑ f', logHeight ![(1 : L), ω f'] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (B + 1))

def nat_endofunction_growth_condition (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N : ℕ), 𝒞.jacobian_level_condition N → ∀ (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L'),
    (∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates t y) G = 0) →
    (∀ s : L, (∀ a, IsIntegral ℤ (s * t a)) →
      ∀ j, IsIntegral ℤ (algebraMap L L' s ^ 𝒞.wt j * y j)) ∧
    ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp (F N) * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j

def power_basis_coeff_valuation_lower_bound (F : ℕ → ℕ) : Prop :=
  ∀ (N d C₁ : ℕ), d ≤ N → C₁ ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    (∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ → (∀ φ : L →+* ℂ, ‖φ θ‖ ≤ Real.exp C₁) →
      (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-(C₁ : ℝ)) ≤ ‖φ θ - ψ θ‖) →
      ∀ (α : L) (B : ℝ), (∀ φ : L →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
        ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
          ∀ k, |(c k : ℝ)| ≤ Real.exp (B + F N)) ∧
    ∀ (θ : 𝓞 L), IntermediateField.adjoin ℚ {(θ : L)} = ⊤ → ∀ (q : Nat.Primes) (α : L),
      (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        w.valuation L α ≤ 1) →
      ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * (θ : L) ^ (k : ℕ) ∧
        ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
          (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤ padicValRat (q : ℕ) (c k)

def uniform_norm_growth (F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
      (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ F N * (logHeight ![(1 : L), θ] + 1)) ∧
      ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
        ∀ k, logHeight ![(1 : ℚ), c k] ≤
          F N * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1)

def exists_extended_coordinates_with_divergence (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g M N : ℕ), 𝒞.LatticeThetaFunction g M → 𝒞.jacobian_level_condition N →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → (∃ f, derivation_divergence M τ f ≠ 0) →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
        (index_equiv_3 : 𝒞.θ ≃ Der_100 g M) (frame_equiv : 𝒞.Φ ≃ Frame g M) (y' : 𝒞.η → L') (κ : ℂ),
        i'.comp (algebraMap L L') = i ∧ finrank L L' ≤ F N ∧ κ ≠ 0 ∧ y ≠ 0 ∧
        (∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates (y ∘ index_equiv_3) y') G = 0) ∧
        (∃ α, aeval (𝒞.extend_coordinates (y ∘ index_equiv_3) y') (𝒞.Δ α) ≠ 0) ∧
        ∀ f, i' (aeval (𝒞.extend_coordinates (y ∘ index_equiv_3) y') (𝒞.W f)) = κ * derivation_divergence M τ (frame_equiv f)

def computable_cone_log_height_bound : Prop := ∃ F : ℕ → ℕ, Computable F ∧ cone_log_height_growth F

def computable_cone_discriminant_bound : Prop := ∃ F : ℕ → ℕ, Computable F ∧ uniform_ideal_growth F

def computable_balanced_integral_scaling : Prop := ∃ F : ℕ → ℕ, Computable F ∧ arithmetic_growth_hypothesis F

def computable_primitive_scaling_at_primes : Prop := ∃ F : ℕ → ℕ, Computable F ∧ nat_endofunction_condition F

def computable_local_bezout_height_bound : Prop := ∃ F : ℕ → ℕ, Computable F ∧ uniform_arithmetic_growth_1 F

def computable_separated_generator_bounds : Prop := ∃ F : ℕ → ℕ, Computable F ∧ degree_growth_condition_3 F

def computable_archimedean_bezout_bounds : Prop := ∃ F : ℕ → ℕ, Computable F ∧ height_growth_condition_1 F

def computable_cone_coordinate_bounds : Prop := ∃ F : ℕ → ℕ, Computable F ∧ nat_endofunction_growth_condition F

def computable_power_basis_valuation_bound : Prop := ∃ F : ℕ → ℕ, Computable F ∧ power_basis_coeff_valuation_lower_bound F

def computable_uniform_norm_growth : Prop := ∃ F : ℕ → ℕ, Computable F ∧ uniform_norm_growth F

def computable_theta_lift_degree_bound : Prop := ∃ F : ℕ → ℕ, Computable F ∧ exists_extended_coordinates_with_divergence F

def computable_generator_index_height_bounds : Prop :=
  ∃ c₀ F : ℕ → ℕ, Computable c₀ ∧ Computable F ∧ relative_arithmetic_growth c₀ F

end w_arith.AbelianHeights_1

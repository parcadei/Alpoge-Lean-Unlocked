module
public import P.AuxiliarySizeBound_M39483
public import P.LogRootDiscriminantOfGalois_M99537

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

open NumberField IsDedekindDomain Module AlgebraicGeometry Height

def ideal_degree_constant (D : ℕ) : ℝ :=
  2 * Real.log D.factorial

def normalized_log_discr_bound_by_prime_set_height (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → height_one_prime_extension_condition_1 w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ prime_set_height K S + C D d

def dedekind_degree_bound_condition (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety_1 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.poi_100 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.local_reduction_condition_2 w) →
        AbelianVariety_1.AbelianExponentialMap t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : Der_100 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ Siegel_1 τ ∧ embedded_coordinate_condition i (theta_value_at_level M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          matrix_factorization_condition_1 u τ N R ∧
          ∀ w ∉ S, (((D g M d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → height_one_prime_extension_condition_1 w L

def uniform_height_bound_condition (M₀ : ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ 8 ∣ M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety_1 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.poi_100 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.local_reduction_condition_2 w) →
        AbelianVariety_1.AbelianExponentialMap t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : Der_100 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        Siegel_1 τ ∧ embedded_coordinate_condition i (theta_value_at_level M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          matrix_factorization_condition_1 u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + 1 / (n + 1 : ℝ)) * prime_set_height K S + C g n M d

def valuation_pullback_constant (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (ValuationPullbackBounds : ℕ → ℕ → ℝ)
    (g n M d : ℕ) : ℝ :=
  (8 * g + 1 / (n + 1 : ℝ)) * ValuationPullbackBounds (D g M d) d +
    ∑ k ∈ Finset.range (D g M d + 1), (C₁ (8 * g) n M k : ℝ)

def uniform_ideal_degree_constant_bound : Prop :=
  normalized_log_discr_bound_by_prime_set_height fun D _ => ideal_degree_constant D

def uniform_height_bound_of_pullback_bounds : Prop :=
  ∀ (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (ValuationPullbackBounds : ℕ → ℕ → ℝ),
    uniform_polynomial_bounds_1 M₁ C₁ → dedekind_degree_bound_condition D → normalized_log_discr_bound_by_prime_set_height ValuationPullbackBounds →
      uniform_height_bound_condition (fun g n => 8 * M₁ (8 * g) n) D (valuation_pullback_constant C₁ D ValuationPullbackBounds)

theorem dedekind_arithmetic_of_prime_bound {M₀ : ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : uniform_height_bound_condition M₀ D C) : theta_height_bound_by_prime_set_height := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, h_loc_9582, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, h_loc_9582, fun M hM hdvd d => ⟨D g M d, C g n M d, ?_⟩⟩
  intro K _ X S σ U t u hK hX hlo_168 parabolic_lie_automorphism_exp_of_nilpotent_ad
  obtain ⟨L, _, _, i, τ, y, N, R, hτ, hy, h_le_986, hfac, hb⟩ :=
    h' M hM hdvd d K X S σ U t u hK hX hlo_168 parabolic_lie_automorphism_exp_of_nilpotent_ad
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, h_le_986, hfac, hb.trans ?_⟩
  have hw : 0 ≤ prime_set_height K S := by
    unfold prime_set_height
    refine div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) ?_)
      (Nat.cast_nonneg _)
    exact log_abs_number_field_discr_nonneg_1 K
  have : (8 * g + 1 / (n + 1 : ℝ)) ≤ 8 * g + ε := by linarith
  nlinarith

theorem log_root_discriminant_bound_of_prime_bound {C : ℕ → ℕ → ℝ} (h : normalized_log_discr_bound_by_prime_set_height C) :
    log_root_discriminant_bound :=
  fun D d => ⟨C D d, fun K L _ _ hKL hK hL S hS => h D d K L hKL hK hL S hS⟩

theorem dedekind_field_of_prime_bound {D : ℕ → ℕ → ℕ → ℕ} (h : dedekind_degree_bound_condition D) :
    normalized_place_dedekind_condition :=
  fun g M hM h_loc_9582 d => ⟨D g M d, fun K _ X S σ U t u hK hX hlo_168 parabolic_lie_automorphism_exp_of_nilpotent_ad =>
    h g M hM h_loc_9582 d K X S σ U t u hK hX hlo_168 parabolic_lie_automorphism_exp_of_nilpotent_ad⟩

theorem height_one_bound_scaled (hS : uniform_height_bound_of_pullback_bounds)
    (hR : uniform_ideal_degree_constant_bound) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : uniform_polynomial_bounds_1 M₁ C₁) (hA : dedekind_degree_bound_condition D) :
    uniform_height_bound_condition (fun g n => 8 * M₁ (8 * g) n) D
      (valuation_pullback_constant C₁ D fun D _ => ideal_degree_constant D) :=
  hS M₁ C₁ D _ hθ hA hR

end w_arith.AbelianHeights_1.RealPolynomialCoordinates

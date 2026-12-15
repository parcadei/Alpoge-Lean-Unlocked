import P.IsSmoothForm_M22210
import P.PairedIntegralsEqDiagonal_M14733

noncomputable section

open NumberField MvPolynomial Matrix MeasureTheory
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
open Genus_1

variable {R : Type} [CommRing R]

abbrev CommonFormallyEtaleHypersurfaceChart (R : Type) [CommRing R] : Type := MvPolynomial (Fin 3) R

def prime_matrix_condition_of_siegel_geometry (δ : ℕ) : ℕ := (δ - 1).choose 2

def value_1 (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : CommonFormallyEtaleHypersurfaceChart R) : R := aeval (fun m => G.coeff m) Δ

def prime_factors_at_chart {A : Type} [CommRing A] [Algebra R A] (G : CommonFormallyEtaleHypersurfaceChart R) (x : Fin 3 → A) (i : Fin 3) : A := aeval x (pderiv i G)

def ternary_form_condition (δ : ℕ) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) : Prop := Δ.IsHomogeneous (3 * (δ - 1) ^ 2) ∧
  ∑ m ∈ Δ.support, (Δ.coeff m).natAbs ≤ 2 ^ (3 * δ) ^ 5 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] (G : CommonFormallyEtaleHypersurfaceChart L),
    G.IsHomogeneous δ → (value_1 Δ G = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), prime_factors_at_chart G x = 0)

def mordell_derivation_hypothesis (G : CommonFormallyEtaleHypersurfaceChart R) : Prop := ∀ (L : Type) [Field L] [Algebra R L] (x y : Fin 3 → L) (i : Fin 3), x i ≠ 0 → y i = 0 →
  aeval x G = 0 → prime_factors_at_chart G x = 0 → (∀ j ≠ i, ∑ k, aeval x (pderiv k (pderiv j G)) * y k = 0) → y = 0

def etale_chart_series_condition (G : CommonFormallyEtaleHypersurfaceChart R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩) (ρ : R⸨X⸩) : Prop := aeval X G = 0 ∧
  (∀ i, (X i).coeff 0 = x i ∧ ∀ n < 0, (X i).coeff n = 0) ∧ (∀ n < 0, ρ.coeff n = 0) ∧ IsUnit (ρ.coeff 0) ∧
    X ⨯₃ (fun i => LaurentSeries.derivative R (X i)) = ρ • prime_factors_at_chart G X

def plane_parametrization_condition (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : Prop := ∀ l : Fin 3 → R, ∑ i, l i * (X i).coeff 0 = 0 →
  ∃ (n : ℕ) (H : CommonFormallyEtaleHypersurfaceChart R), H.IsHomogeneous n ∧ y * (∑ i, l i • X i) ^ n = aeval X H

def exists_lift_of_reduction (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ := Algebra.adjoin R {y | plane_parametrization_condition X y}

def chart_series_condition (δ : ℕ) (G : CommonFormallyEtaleHypersurfaceChart R) (X : Fin 3 → R⸨X⸩) : Prop := G.IsHomogeneous δ ∧ IsSmoothForm_1 G ∧
  G.coeff (Finsupp.single 2 δ) = 1 ∧ X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ ∃ ρ, etale_chart_series_condition G ![0, 1, 0] X ρ

def number_field_absolute_value_condition_33 : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L],
  (∀ (a b : ℕ) (G H : CommonFormallyEtaleHypersurfaceChart L), 0 < a → 0 < b → G.IsHomogeneous a → H.IsHomogeneous b →
    ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0) ∧
  ∀ (m : ℕ) (F q : Fin 3 → CommonFormallyEtaleHypersurfaceChart L), (∀ i, (F i).IsHomogeneous m) → (∀ x, (∀ i, eval x (F i) = 0) → x = 0) →
    (∀ i, (q i).totalDegree < m) → ∑ i, q i * F i = 0 → q = 0

def determinant_mod_image_ideal_condition : Prop := ∀ (L : Type) [Field L] (A : Matrix (Fin 3) (Fin 3) (CommonFormallyEtaleHypersurfaceChart L)),
  (∀ A', A' *ᵥ X = A *ᵥ X → A'.det - A.det ∈ Ideal.span (Set.range (A *ᵥ X))) ∧
    ∀ e : ℕ, (∀ i, X i ^ e ∈ Ideal.span (Set.range (A *ᵥ X))) → A.det ∉ Ideal.span (Set.range (A *ᵥ X))

def number_ring_ideal_factorization_condition : Prop := ∀ δ, 2 ≤ δ → ∃ Δ, ternary_form_condition δ Δ

def intermediate_field_valuation_extension_condition : Prop := ∀ δ Δ, 3 ≤ δ → ternary_form_condition δ Δ → ∀ (R : Type) [CommRing R] (G : CommonFormallyEtaleHypersurfaceChart R) (x : Fin 3 → R) (i : Fin 3)
  (I : Ideal R), G.IsHomogeneous δ → x i = 1 → (∀ j, prime_factors_at_chart G x j ∈ I) → (eval x G = 0 → value_1 Δ G ∈ I ^ 2) ∧
    ∀ (y : Fin 3 → R) (k : Fin 3), eval x G ∈ I → y i = 0 → y k = 1 →
      (∀ j ≠ i, ∑ k, eval x (pderiv k (pderiv j G)) * y k ∈ I) → value_1 Δ G ∈ I ^ 2

def homogeneous_relation_or_gradient_height_bound : Prop := ∀ δ Δ, 3 ≤ δ → ternary_form_condition δ Δ → ∀ (G : CommonFormallyEtaleHypersurfaceChart ℂ) (x : Fin 3 → ℂ), G.IsHomogeneous δ →
  (∀ m, ‖G.coeff m‖ ≤ 1) → ‖value_1 Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 ∧
    (‖x‖ = 1 → eval x G = 0 → ‖value_1 Δ G‖ ≤ 2 ^ (3 * δ) ^ 7 * ‖prime_factors_at_chart G x‖ ^ 2)

def TranscendentalPlaceData : Prop := ∀ δ Δ, 3 ≤ δ → ternary_form_condition δ Δ → ∀ (O : Type) [CommRing O] [IsLocalRing O]
  [Finite (IsLocalRing.ResidueField O)] (G : CommonFormallyEtaleHypersurfaceChart O), G.IsHomogeneous δ →
    value_1 Δ G ∉ IsLocalRing.maximalIdeal O ^ 2 → mordell_derivation_hypothesis (map (IsLocalRing.residue O) G)

def absolute_value_comparison_4 : Prop := ∀ δ Δ, 3 ≤ δ → ternary_form_condition δ Δ → ∀ (O E : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field E] [Algebra O E] [IsFractionRing O E] (G : CommonFormallyEtaleHypersurfaceChart O) (x : Fin 3 → E)
  (X : Fin 3 → E⸨X⸩) (ρ c : E⸨X⸩) (i : Fin 3), G.IsHomogeneous δ → value_1 Δ G ≠ 0 → x ≠ 0 →
  etale_chart_series_condition (map (algebraMap O E) G) x X ρ → c ≠ 0 → (∀ j, BoundedFiltration (algebraMap O E).range (c * X j)) →
    (x i ^ (δ - 3) * ρ.coeff 0) ^ 2 * algebraMap O E (value_1 Δ G) ∈ (algebraMap O E).range ∧
      (mordell_derivation_hypothesis (map (IsLocalRing.residue O) G) → x i ^ (δ - 3) * ρ.coeff 0 ∈ (algebraMap O E).range)

def rank_one_valuation_condition : Prop := ∀ (δ : ℕ) (G : CommonFormallyEtaleHypersurfaceChart ℂ) (U : Set ℂ) (X : ℂ → Fin 3 → ℂ), 2 ≤ δ → G.IsHomogeneous δ → IsSmoothForm_1 G →
  IsOpen U → DifferentiableOn ℂ X U → (∀ s ∈ U, eval (X s) G = 0 ∧ X s ≠ 0 ∧ ∀ s' ∈ U, X s ⨯₃ X s' = 0 → s = s') →
    ∫⁻ s in U, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤ 100 * δ

def archimedean_height_hypothesis : Prop := ∀ (δ a n : ℕ) (G H H' : CommonFormallyEtaleHypersurfaceChart ℂ) (x : Fin 3 → ℂ) (X : Fin 3 → ℂ⸨X⸩) (ρ c y z : ℂ⸨X⸩) (m : ℝ),
  3 ≤ δ → G.IsHomogeneous δ → IsSmoothForm_1 G → x ≠ 0 → etale_chart_series_condition G x X ρ → laurent_series_condition a y → laurent_series_condition (a + 1) z →
  BoundedFiltration {w | ‖w‖ ≤ 1} y → BoundedFiltration {w | ‖w‖ ≤ 1} z → c ≠ 0 → (∀ j, c * X j ∈ Algebra.adjoin ℂ {y, z}) →
  H.IsHomogeneous n → H'.IsHomogeneous n → aeval X H' ≠ 0 → y * aeval X H' = z * aeval X H →
  (∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖prime_factors_at_chart G w‖) → ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ * m ≤ 10 ^ 4 * δ

def number_field_absolute_value_comparison_2 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : CommonFormallyEtaleHypersurfaceChart R), G.IsHomogeneous δ →
  (eval ![0, 1, 0] G = 0 → IsUnit (prime_factors_at_chart G (![0, 1, 0] : Fin 3 → R) 2) →
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ etale_chart_series_condition G ![0, 1, 0] X ρ) ∧ ∀ x X ρ, etale_chart_series_condition G x X ρ →
  (∀ y, y ∈ exists_lift_of_reduction X ↔ plane_parametrization_condition X y) ∧
  (∀ (R' : Type) [CommRing R'] (φ : R →+* R'), etale_chart_series_condition (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ)) ∧
  (∀ μ Φ, has_unit_multiplier μ Φ → (exists_lift_of_reduction X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = exists_lift_of_reduction (Φ ∘ X) ∧
    ∃ ρ', etale_chart_series_condition G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0) ∧
  (∀ (M : GL (Fin 3) R) (c : Rˣ) (G' : CommonFormallyEtaleHypersurfaceChart R), G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G' →
    exists_lift_of_reduction (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = exists_lift_of_reduction X ∧
      ∃ ρ', etale_chart_series_condition G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ') ∧
  (IsField R → x ≠ 0 → prime_factors_at_chart G x ≠ 0 → ∀ X' ρ', etale_chart_series_condition G x X' ρ' →
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), has_unit_multiplier μ Φ ∧ (exists_lift_of_reduction X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = exists_lift_of_reduction X')

def valued_extension_bound : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsLocalRing O] (G : CommonFormallyEtaleHypersurfaceChart O) (x : Fin 3 → O),
  G.IsHomogeneous δ → IsSmoothForm_1 G → eval x G = 0 → (∃ i, IsUnit (x i)) → IsUnit ((δ + 2).factorial : O) →
    ∃ (M : GL (Fin 3) O) (c : Oˣ) (X : Fin 3 → O⸨X⸩), M.1 *ᵥ ![0, 1, 0] = x ∧
      chart_series_condition δ (C (c : O) * aeval (M.1.map C *ᵥ MvPolynomial.X) G) X

def integral_field_extension_condition_2 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] [IsDomain R] (G : CommonFormallyEtaleHypersurfaceChart R) X, chart_series_condition δ G X →
  ∀ n (H : CommonFormallyEtaleHypersurfaceChart R), H.IsHomogeneous n → aeval X H = 0 → G ∣ H

def curve_open_pair_data : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : CommonFormallyEtaleHypersurfaceChart R) X, chart_series_condition δ G X → ∃ θ : ℕ → Fin (prime_matrix_condition_of_siegel_geometry δ) → R,
  ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : R →+* R'),
    (∀ c : ℕ →₀ R', (c.sum fun n a => a • (φ ∘ θ n)) = 0 ↔
      ∃ y ∈ exists_lift_of_reduction fun i => (X i).map φ, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) ∧
    (∀ y ∈ exists_lift_of_reduction fun i => (X i).map φ, (∀ n ≤ 0, y.coeff n = 0) → y = 0) ∧
    (IsField R' → Submodule.span R' (Set.range fun n => φ ∘ θ n) = ⊤)

def PlaneModel_1 : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (G : CommonFormallyEtaleHypersurfaceChart O) X, chart_series_condition δ G X →
  ∃ D : FixedPairDecomposition O (prime_matrix_condition_of_siegel_geometry δ), D.theta_value_entry_nonvanishing ∧ ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'),
    (D.map φ).ring = exists_lift_of_reduction fun i => (X i).map φ

def absolute_value_product_condition_1 : Prop := ∀ (δ : ℕ) (L : Type) [Field L] (G : CommonFormallyEtaleHypersurfaceChart L) X, chart_series_condition δ G X →
  (IsAlgClosed L → IsIntegrallyClosed (exists_lift_of_reduction X)) ∧ ∃ c ≠ (0 : L⸨X⸩), ∀ i, c * X i ∈ exists_lift_of_reduction X

def global_abs_value_bound : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (g : ℕ) (D : FixedPairDecomposition R g), 0 < g →
  IsUnit (small g : R) → D.theta_value_entry_nonvanishing → D.pair_decomposition_condition (fun _ : Unit => 1) → Algebra.Smooth R D.ring

def finite_place_subring_valuation_extension : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (w : FinitePlace F)
  (O : Subring F) (D : FixedPairDecomposition O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), 0 < g → (∀ a, a ∈ O ↔ w a ≤ 1) → w (small g) = 1 → D.theta_value_entry_nonvanishing →
  D.pair_decomposition_condition (fun _ : Unit => 1) → has_unit_multiplier μ Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring → GoodReduction_1 g A w.1

def CyclicInvariantDivisor : Prop := ∀ δ Δ, 3 ≤ δ → ternary_form_condition δ Δ → ∀ (F : Type) [Field F] [NumberField F] (G : CommonFormallyEtaleHypersurfaceChart F)
  (x : Fin 3 → F), G.IsHomogeneous δ → IsSmoothForm_1 G → eval x G = 0 → x ≠ 0 → ∃ X ρ, etale_chart_series_condition G x X ρ ∧
    laurent_genus_condition (prime_matrix_condition_of_siegel_geometry δ) (exists_lift_of_reduction X) ∧ (∀ (w : FinitePlace F) (a : F), w (small (prime_matrix_condition_of_siegel_geometry δ)) = 1 →
      (∀ m, w (a * G.coeff m) ≤ 1) → w (value_1 Δ (C a * G)) = 1 → GoodReduction_1 (prime_matrix_condition_of_siegel_geometry δ) (exists_lift_of_reduction X) w.1) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (v : AbsoluteValue E ℝ) (ι : exists_lift_of_reduction X →ₐ[F] E⸨X⸩) μ, local_series_growth (prime_matrix_condition_of_siegel_geometry δ) v ι μ →
      ∃ (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩) (n : ℕ) (H H' : CommonFormallyEtaleHypersurfaceChart E),
        etale_chart_series_condition (map (algebraMap F E) G) (algebraMap F E ∘ x) X' ρ' ∧ ρ'.coeff 0 = μ * algebraMap F E (ρ.coeff 0) ∧
        laurent_series_condition (2 * prime_matrix_condition_of_siegel_geometry δ) y ∧ laurent_series_condition (2 * prime_matrix_condition_of_siegel_geometry δ + 1) z ∧ BoundedFiltration {w | v w ≤ 1} y ∧ BoundedFiltration {w | v w ≤ 1} z ∧ c ≠ 0 ∧
        (∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) ∧ H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X' H' ≠ 0 ∧
        y * aeval X' H' = z * aeval X' H

def absolute_value_growth_condition_2 : Prop := ∀ (δ r : ℕ) (ε B : ℝ), 3 ≤ δ → 0 ≤ ε → ε ≤ 1 → sharp_mordell_bound_3 (prime_matrix_condition_of_siegel_geometry δ) r ε B →
  smooth_plane_curve_height_bound δ r (3 * (δ - 1) ^ 2 * ε) (max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (prime_matrix_condition_of_siegel_geometry δ)))

def GeometricAuxiliaryHypotheses : Prop := sharp_mordell_bound_with_ack → smooth_form_coordinate_polynomial_condition ∧ number_field_polynomial_condition_25

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

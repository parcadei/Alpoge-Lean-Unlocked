import P.PairedIntegralsEqDiagonal_M73269
import P.BaseHypothesis_M47023

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

section
variable {k K K' κ L M : Type} [Field k] [Field K] [Field K'] [Field κ] [Field L] [Algebra k K] [Algebra K K']
  [Algebra κ L] [AddCommGroup M] [Module K M]

def local_expansion_condition (n : ℕ) (f : K) (w : K') : Prop := w ^ n = algebraMap K K' f ∧ K⟮w⟯ = ⊤ ∧ finrank K K' = n

def power_nonresonance (n : ℕ) (f : K) : Prop := ∀ (d : ℕ) (h : K), 0 < d → d < n → h ^ (2 * n) ≠ f ^ (2 * d)

variable (κ) in
def compatible_specialization (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (ρ : V →+* L) (φ : V) : Prop :=
  (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ ρ φ ∉ (algebraMap κ L).range ∧
      finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def laurent_embedding_agreement (i j : K →ₐ[k] k⸨X⸩) (h : K) : Prop := ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
  (∃ y ∈ P, (i y).order < 0) → (∃ y ∈ P, (j y).order < 0) → h ∈ P

def embedding_comparison_condition (i j : K →ₐ[k] k⸨X⸩) (e : ℕ) (f : K) : Prop := (∃ t, (i t).order = 1) ∧ (∃ t, (j t).order = 1) ∧
  0 < e ∧ (i f).order = e ∧ (j f).order = -e ∧ laurent_embedding_agreement i j f ∧ laurent_embedding_agreement i j f⁻¹

def polynomial_direction_condition_1 (O : ValuationSubring K) (D : K → M) (s : Set K) (η : M) : Prop :=
  η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O, u ∈ Subfield.closure s ∧ m = a • D u}

def exists_ring_model_of_galois_rat_func (t x y : K) : K := ((5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
  (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 - ((2 * t - 2) * x - 2 * t) * y) /
    ((t - 3) ^ 2 * x ^ 4)

def homogeneous_pullback_comparison (n : ℕ) : ℤ[X] := (X - 3) ^ n + 1
end

def product_ring_map_principle (P : ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K'], Prop) :
    Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'], P k K K'

def laurent_uniformizer_condition : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K)
  (j : K →ₐ[k] k⸨X⸩), FiniteDimensional k⟮φ⟯ K → (∃ t, (j t).order = 1) → ∃ g, rational_bivariate_degree_condition k K g

def global_absolute_condition : Prop := ∀ (K : Type) [Field K] (n : ℕ) (f : K), 0 < n → power_nonresonance n f →
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (w : K'), local_expansion_condition n f w

def number_field_place_bound_condition : Prop := product_ring_map_principle fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f : K) (w : K') (j : K →ₐ[k] k⸨X⸩) (c : k),
  (n : k) ≠ 0 → local_expansion_condition n f w → c ≠ 0 → (j f).order = 0 → (j f).coeff 0 = c ^ n → ∃ j' : K' →ₐ[k] k⸨X⸩,
    (∀ y, j' (algebraMap K K' y) = j y) ∧ (j' w).order = 0 ∧ (j' w).coeff 0 = c

def ParameterFamilyControl : Prop := product_ring_map_principle fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f φ : K) (w : K') (a : Fin n → K), (n : k) ≠ 0 →
  local_expansion_condition n f w → (IsIntegral (Algebra.adjoin k {algebraMap K K' φ}) (∑ i, a i • w ^ i.1) ↔
    ∀ i, IsIntegral (Algebra.adjoin k {φ}) (a i ^ n * f ^ i.1))

def local_absolute_value_condition_13 : Prop := valuation_derivation_criterion_1 fun {k K} _ _ _ g j => ∀ i e f, embedding_comparison_condition i j e f → ∀ α : ℤ, ∀ᶠ β : ℤ in atTop,
  ∀ W : Submodule k K, (∀ h, h ∈ W ↔ h = 0 ∨ laurent_embedding_agreement i j h ∧ -α ≤ (i h).order ∧ -β ≤ (j h).order) →
    FiniteDimensional k W ∧ (finrank k W : ℤ) + g = α + β + 1

def absolute_value_normalization_2 : Prop := product_ring_map_principle fun k K K' _ _ _ _ _ _ => ∀ (g g' n e : ℕ) (f : K) (w : K') (i j : K →ₐ[k] k⸨X⸩),
  PerfectField k → (n : k) ≠ 0 → rational_bivariate_degree_condition k K g → embedding_comparison_condition i j e f → local_expansion_condition n f w → rational_bivariate_degree_condition k K' g' →
    g' + n.gcd e = n * g + 1

def global_height_condition_6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), (∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
    (G.map (Int.castRingHom κ)).Separable ∧ 0 < (G.map (Int.castRingHom κ)).natDegree) → w N = 1 →
  HyperellipticLaurentPair (G.map (Int.castRingHom F)) x y → ∃ (V : ValuationSubring K) (κ L : Type) (_ : Field κ) (_ : Field L)
    (_ : Algebra κ L) (ρ : V →+* L) (hx : x ∈ V) (hy : y ∈ V), Finite κ ∧ (N : κ) ≠ 0 ∧ compatible_specialization κ w.1 ρ ⟨x, hx⟩ ∧
      HyperellipticLaurentPair (G.map (Int.castRingHom κ)) (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩)

def abs_growth_of_compatible_specialization : Prop := product_ring_map_principle fun k K K' _ _ _ _ _ _ => product_ring_map_principle fun κ L L' _ _ _ _ _ _ =>
  ∀ (v : AbsoluteValue k ℝ) (V : ValuationSubring K) (ρ : V →+* L) (φ f : V) (g n : ℕ) (w : K') (w' : L'), 0 < n →
    compatible_specialization κ v ρ φ → local_expansion_condition n f.1 w → local_expansion_condition n (ρ f) w' → rational_bivariate_degree_condition κ L' g → residue_specialization_preserving_finrank K' g v

def comparison_map_specialization_condition : Prop := valuation_derivation_criterion_1 fun {k K} _ _ _ _ j => ∀ η : k⸨X⸩, (∀ O : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ O) → η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O,
    m = j a * LaurentSeries.derivative k (j u)}) → laurent_approximation 1 (regular_away_from_pole_algebra j) η

def log_derivative_valuation_lower_bound : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (s : Set L) (η : L),
  polynomial_direction_condition_1 O D s η → ∃ u ∈ Subfield.closure s, O.valuation η ≤ O.valuation (D u / u)

def global_absolute_value_condition_10 : Prop := ∀ (Φ Ψ : ℂ[X][X]) (h : ℂ → ℝ≥0∞), (∀ i, Ψ.coeff i = derivative (Φ.coeff i)) → Measurable h →
  ∫⁻ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧ Ψ.evalEval z T ≠ 0},
    h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤ Φ.natDegree * ∫⁻ z, h z

def laurent_embedding_of_integral_bound : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩) (σ : k →+* ℂ), rational_bivariate_degree_condition k K g → point_coordinate_condition j x y a b → y ^ 2 = aeval x G →
    finrank k⟮x⟯ K ^ 2 * paired_integrals_eq_diagonal (p.map σ) (G.map σ) ≤ 1 → laurent_embedding_condition_1 1 (regular_away_from_pole_algebra j) (j (aeval x p / y)) σ

def meromorphic_differential_condition_1 : Prop := (∀ (c : ℂ) (p G : ℂ[X]), c ≠ 0 → paired_integrals_eq_diagonal (C c * p) G = ‖c‖ₑ ^ 2 * paired_integrals_eq_diagonal p G) ∧
  ∀ G : ℂ[X], G.Separable → 3 ≤ G.natDegree → paired_integrals_eq_diagonal 1 G < ⊤

def archimedean_log_sum_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (η : InfinitePlace F → F⸨X⸩)
  (θ θ' : F⸨X⸩) (b c : F) (R : ℕ) (h : ℝ), b ≠ 0 → R ≠ 0 →
  (∀ v, laurent_approximation 1 A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → laurent_embedding_condition_1 1 A (η v) σ) →
  laurent_approximation 1 A θ → laurent_approximation 1 A θ' → θ.coeff 0 = R / b → θ'.coeff 0 = R * c / b →
  (∀ v : FinitePlace F, (v c < 1 → series_approximation_condition 1 A θ v.1) ∧ series_approximation_condition 1 A θ' v.1) → laurent_subalgebra_height_bound 1 (exists_countable_compatible_extension A F) h →
    logHeight₁ c - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) ≤ h

def bombieri_lang_conjecture_10 : Prop := uniform_field_map_condition fun {k K} _ _ _ _ x y => ∀ j a b, point_coordinate_condition j x y a b → ∀ P : ValuationSubring K,
  (∀ c, algebraMap k K c ∈ P) → P.valuation (x - algebraMap k K a) < 1 → P.valuation (y - algebraMap k K b) < 1 →
    ∀ z ∈ P, 0 ≤ (j z).order

def nonarchimedean_condition_1 : Prop := ∀ (κ K : Type) [Field κ] [Field K] [Algebra κ K] (t : κ) (x y : K),
  6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → HyperellipticLaurentPair (theta_coordinate_products t) x y →
    (∃ i j : K →ₐ[κ] κ⸨X⸩, embedding_comparison_condition i j 4 (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y) ∧
      ∀ h, regular_at_laurent_place j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧ ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧
        (q (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y)).order = 0 ∧ (q (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y)).coeff 0 = 1

def bivariate_degree_of_expansion : Prop := product_ring_map_principle fun κ K K' _ _ _ _ _ _ => ∀ (n : ℕ) (t : κ) (x y : K), PerfectField κ →
  (n : κ) ≠ 0 → 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → HyperellipticLaurentPair (theta_coordinate_products t) x y →
    power_nonresonance n (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y) ∧
      ∀ w : K', local_expansion_condition n (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y) w → rational_bivariate_degree_condition κ K' (2 * n + 1 - n.gcd 4)

def controlled_bad_places : Prop := ∀ (n t : ℕ) (a : ℚ), 0 < n → 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (x y : K) (j : K →ₐ[ℚ] ℚ⸨X⸩) (b : ℚ), y ^ 2 = aeval x (theta_coordinate_products (t : ℤ)) ∧
    point_coordinate_condition j x y a b ∧ finrank ℚ⟮x⟯ K = 2 * n ∧ rational_bivariate_degree_condition ℚ K (2 * n + 1 - n.gcd 4) ∧ ∀ w : FinitePlace ℚ,
      w (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1 → residue_specialization_preserving_finrank K (2 * n + 1 - n.gcd 4) w.1

def local_height_condition_5 : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
  (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * homogeneous_pullback_comparison n).map (Int.castRingHom κ)).Separable

def hyperelliptic_nonresonance_and_genus : Prop := product_ring_map_principle fun κ K K' _ _ _ _ _ _ => ∀ (G H : κ[X]) (x y : K), PerfectField κ → (2 : κ) ≠ 0 →
  (G * H).Separable → G.natDegree = 3 → 0 < H.natDegree → HyperellipticLaurentPair G x y → power_nonresonance 2 (aeval x H) ∧
    ∀ (w : K') g, local_expansion_condition 2 (aeval x H) w → rational_bivariate_degree_condition κ K' g → g = H.natDegree + 1

def absolute_value_growth_condition_10 : Prop := ∀ n : ℕ, 0 < n → ∃ R : ℕ, R ≠ 0 ∧ ∀ (L M : Type) [Field L] [AddCommGroup M] [Module L M]
  (D : Derivation ℤ L M) (O : ValuationSubring L) (x y w : L), y * w ≠ 0 → y ^ 2 = x ^ 3 - 2 →
    w ^ 2 = aeval x (homogeneous_pullback_comparison n) → polynomial_direction_condition_1 O D {x, y, w} ((R / y) • D x) ∧ polynomial_direction_condition_1 O D {x, y, w} ((R / (y * w)) • D x)

def exists_quartic_model_with_laurent_embedding : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (a b c : F), b ≠ 0 →
  c ≠ 0 → b ^ 2 = a ^ 3 - 2 → c ^ 2 = aeval a (homogeneous_pullback_comparison n) → ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x y w : K)
    (j : K →ₐ[F] F⸨X⸩), y ^ 2 = x ^ 3 - 2 ∧ w ^ 2 = aeval x (homogeneous_pullback_comparison n) ∧ point_coordinate_condition j x y a b ∧ point_coordinate_condition j x w a c ∧
      finrank F⟮x⟯ K = 4 ∧ rational_bivariate_degree_condition F K (n + 1) ∧ ∀ v : FinitePlace F, v N = 1 → residue_specialization_preserving_finrank K (n + 1) v.1

def absolute_value_bound : Prop := ∀ (n r : ℕ) (α β B : ℝ), 0 < n → genus_rank_bound (n + 1) r α β B → ∃ s : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F), finrank ℚ F ≤ r → b ≠ 0 → c ≠ 0 → b ^ 2 = a ^ 3 - 2 →
    c ^ 2 = aeval a (homogeneous_pullback_comparison n) → logHeight₁ c ≤ β * Real.log |(NumberField.discr F : ℝ)| + s

structure SlopeComparisonHypotheses : Prop extends ArithmeticProductHypotheses where
  slope : IntegralFieldExtensions_1.ApproximateInvariantBounds
  submodule_eq_1 : IntegralFieldExtensions_1.intermediate_field_arithmetic_condition_2
  intermediate_field_eq : finite_place_condition_4
  normal : RelatedMatrixImages
  radical_field_eq : number_field_place_condition_7
  reverse : number_field_valuation_condition
  radical_valuation_bound : has_discrete_valuation
  leibniz : ring_map_ideal_condition
  radical : analytic_polynomial_condition
  radical_valuation_data : local_two_term_differential_expansion
  exists_injective_partition_area_formula : rank_one_valuation_condition
  real_log_estimate_2 : local_height_balance
  tuple_prime_support : number_field_valuation_condition_14
  radical_extension_eq : theta_product_derivative_nonvanishing
  extension_valuation_estimate : uniform_theta_derivation_multiplier
  extended_norm_bound : local_valuation_condition_8
  radical_extension : local_valuation_hypothesis_3
  radical_subfield : number_field_place_condition
  subfield_of_power_mem : paired_integrals_finite_place_condition
  defining_polynomial : number_field_local_bound_6

def laurent_uniformizer_of_slope_comparison : Prop := SlopeComparisonHypotheses → laurent_uniformizer_condition
def number_field_absolute_value_condition_71 : Prop := SlopeComparisonHypotheses → local_absolute_value_condition_13
def absolute_bound_at_places : Prop := SlopeComparisonHypotheses → ParameterFamilyControl → local_absolute_value_condition_13 → absolute_value_normalization_2
def global_height_of_slope_comparison : Prop := SlopeComparisonHypotheses → global_height_condition_6
def specialization_of_order_transfer_and_extension : Prop := SlopeComparisonHypotheses → comparison_map_specialization_condition
def absolute_value_normalization_1 : Prop := SlopeComparisonHypotheses → global_absolute_value_condition_10
def absolute_height_condition_25 : Prop := SlopeComparisonHypotheses → global_absolute_value_condition_10 → laurent_embedding_of_integral_bound
def archimedean_log_sum_of_slope_comparison : Prop := SlopeComparisonHypotheses → archimedean_log_sum_bound
def place_height_condition_1 : Prop := SlopeComparisonHypotheses → bombieri_lang_conjecture_10 → nonarchimedean_condition_1
def number_field_absolute_value_reduction : Prop := SlopeComparisonHypotheses → bombieri_lang_conjecture_10
def uniform_place_bound : Prop := SlopeComparisonHypotheses → laurent_uniformizer_condition → number_field_place_bound_condition → absolute_value_normalization_2 → nonarchimedean_condition_1 → bivariate_degree_of_expansion
def absolute_height_condition_6 : Prop :=
  SlopeComparisonHypotheses → global_absolute_condition → number_field_place_bound_condition → global_height_condition_6 → abs_growth_of_compatible_specialization → bivariate_degree_of_expansion → controlled_bad_places
def absolute_height_condition_27 : Prop := SlopeComparisonHypotheses → comparison_map_specialization_condition → laurent_embedding_of_integral_bound → meromorphic_differential_condition_1 → archimedean_log_sum_bound → controlled_bad_places → base_hypothesis_1
def absolute_value_comparison_10 : Prop := SlopeComparisonHypotheses → ParameterFamilyControl → hyperelliptic_nonresonance_and_genus
def number_field_height_condition_2 : Prop := SlopeComparisonHypotheses → local_height_condition_5 → absolute_value_growth_condition_10
def quartic_model_of_slope_and_height_bounds : Prop :=
  SlopeComparisonHypotheses → laurent_uniformizer_condition → global_absolute_condition → number_field_place_bound_condition → global_height_condition_6 → abs_growth_of_compatible_specialization → local_height_condition_5 → hyperelliptic_nonresonance_and_genus → exists_quartic_model_with_laurent_embedding
def absolute_value_bound_condition_21 : Prop :=
  SlopeComparisonHypotheses → comparison_map_specialization_condition → log_derivative_valuation_lower_bound → laurent_embedding_of_integral_bound → meromorphic_differential_condition_1 → archimedean_log_sum_bound → local_height_condition_5 → absolute_value_growth_condition_10 → exists_quartic_model_with_laurent_embedding → absolute_value_bound
def place_bound_hypothesis : Prop := SlopeComparisonHypotheses → absolute_value_bound → not_genus_rank_bound_of_lt_one_1

theorem slope_comparison_of_auxiliary_bounds (b : SlopeComparisonHypotheses) (gen : laurent_uniformizer_of_slope_comparison) (h_arg_470 : global_absolute_condition) (exists_etale_chart_auxiliary : number_field_place_bound_condition) (par : ParameterFamilyControl)
    (two : number_field_absolute_value_condition_71) (phase_congruence_action : absolute_bound_at_places) (hyp : global_height_of_slope_comparison) (red : abs_growth_of_compatible_specialization) (loc : specialization_of_order_transfer_and_extension)
    (log : log_derivative_valuation_lower_bound) (h_arg_4240 : absolute_value_normalization_1) (valuation_of_polynomial_conditions : absolute_height_condition_25) (law : meromorphic_differential_condition_1) (exists_homogeneous_of_bounded_polynomial : archimedean_log_sum_of_slope_comparison) (div : place_height_condition_1)
    (h_arg_3091 : uniform_place_bound) (cof : absolute_height_condition_6) (one : absolute_height_condition_27) (field_bound_of_polynomial_condition : local_height_condition_5) (h_arg_1731 : absolute_value_comparison_10)
    (h_arg_8389 : number_field_height_condition_2) (h_arg_10295 : quartic_model_of_slope_and_height_bounds) (h_arg_14227 : absolute_value_bound_condition_21) (fin : place_bound_hypothesis)
    (canonical_theta_relation : number_field_absolute_value_reduction) : base_hypothesis_1 ∧ not_genus_rank_bound_of_lt_one_1 :=
  ⟨one b (loc b) (valuation_of_polynomial_conditions b (h_arg_4240 b)) law (exists_homogeneous_of_bounded_polynomial b)
      (cof b h_arg_470 exists_etale_chart_auxiliary (hyp b) red (h_arg_3091 b (gen b) exists_etale_chart_auxiliary (phase_congruence_action b par (two b)) (div b (canonical_theta_relation b)))),
    fin b (h_arg_14227 b (loc b) log (valuation_of_polynomial_conditions b (h_arg_4240 b)) law (exists_homogeneous_of_bounded_polynomial b) field_bound_of_polynomial_condition (h_arg_8389 b field_bound_of_polynomial_condition)
      (h_arg_10295 b (gen b) h_arg_470 exists_etale_chart_auxiliary (hyp b) red field_bound_of_polynomial_condition (h_arg_1731 b par)))⟩

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

import P.ModelLiftingPrinciples_M75986
import P.FiniteBoundIffShifted_M28006

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

section
variable {k K Λ : Type} [Field k] [Field K] [Algebra k K] [CommRing Λ]

def PointTransferHypotheses (g : ℕ) (G : k[X]) : Prop := (2 : k) ≠ 0 ∧ G.Separable ∧ G.natDegree = 2 * g + 2 ∧ IsSquare G.leadingCoeff

def ThetaValueCompatibility (g : ℕ) (G : ℤ[X]) (N : ℤ) : Prop :=
  ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → PointTransferHypotheses g (G.map (Int.castRingHom κ))

def HyperellipticLaurentPair (G : k[X]) (x y : K) : Prop := Transcendental k x ∧ y ^ 2 = aeval x G ∧ adjoin k {x, y} = ⊤

def point_coordinate_condition (j : K →ₐ[k] k⸨X⸩) (x y : K) (a b : k) : Prop :=
  j x = algebraMap k _ a + HahnSeries.single 1 1 ∧ (j y).order = 0 ∧ (j y).coeff 0 = b ∧ b ≠ 0

def indexed_coordinate_family_condition (R : Λ) (G : Λ[X]) : Prop := C R ∈ Ideal.span {G, derivative G}

def valuation_subring_derivation_condition (O : ValuationSubring K) (D : Derivation ℤ K K) (x y η : K) : Prop :=
  ∃ u ∈ Subfield.closure {x, y}, O.valuation η ≤ O.valuation (D u / u)

def paired_integrals_eq_diagonal (p G : ℂ[X]) : ℝ≥0∞ := ∫⁻ z : ℂ, ‖p.eval z‖ₑ ^ 2 / ‖G.eval z‖ₑ

def theta_coordinate_products (t : Λ) : Λ[X] :=
  (4 * X ^ 2 - 4 * X + 3) * (C t * (X - 1) ^ 2 + X * (X + 2)) * (C t * ((X - 1) * (X - 3)) + X ^ 2)

def theta_quartic_addition_formula : ℤ[X] := 25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62
end

def uniform_field_map_condition (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], k[X] → K → K → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X]) (x y : K), (2 : k) ≠ 0 → G.Separable →
    0 < G.natDegree → HyperellipticLaurentPair G x y → P G x y

def laurent_relation_condition (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], (K →ₐ[k] k⸨X⸩) → k[X] → k[X] → k⸨X⸩ → k → Prop) :
    Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩), PointTransferHypotheses g G → HyperellipticLaurentPair G x y → rational_bivariate_degree_condition k K g → point_coordinate_condition j x y a b → p.natDegree + 1 ≤ g →
    P j G p (j (aeval x p / y)) (p.eval a / b)

def finite_place_condition_4 : Prop := ∀ (k : Type) [Field k] (G : k[X]),
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (x y : K), HyperellipticLaurentPair G x y

def RelatedMatrixImages : Prop := uniform_field_map_condition fun {k K} _ _ _ _ x y => finrank k⟮x⟯ K = 2 ∧
  (∀ p q : k[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0) ∧ ∀ f : K,
    (∃ p q s : k[X], s ≠ 0 ∧ f * aeval x s = aeval x p + aeval x q * y) ∧
    (IsIntegral (Algebra.adjoin k {x}) f ↔ ∃ p q : k[X], f = aeval x p + aeval x q * y)

def number_field_place_condition_7 : Prop := uniform_field_map_condition fun G x y => ∀ a b, b ≠ 0 → b ^ 2 = G.eval a → ∃ j, point_coordinate_condition j x y a b

def number_field_valuation_condition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G : k[X]), PointTransferHypotheses g G →
  (reflect (2 * g + 2) G).Separable ∧ 0 < (reflect (2 * g + 2) G).natDegree ∧
    ∀ x y : K, HyperellipticLaurentPair G x y → HyperellipticLaurentPair (reflect (2 * g + 2) G) x⁻¹ (y / x ^ (g + 1))

def has_discrete_valuation : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (G : k[X])
  (x y : K), PointTransferHypotheses g G → HyperellipticLaurentPair G x y → rational_bivariate_degree_condition k K g

def LocalPolynomialReduction : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), ThetaValueCompatibility g G N → w N = 1 → HyperellipticLaurentPair (G.map (Int.castRingHom F)) x y → residue_specialization_preserving_finrank K g w.1

def ring_map_ideal_condition : Prop := ∀ (k : Type) [Field k], ∃ D : Derivation k k⸨X⸩ k⸨X⸩, ∀ f, D f = LaurentSeries.derivative k f

def analytic_polynomial_condition : Prop := ∀ (Λ : Type) [CommRing Λ] (G : Λ[X]) (N : Λ),
  (∀ (κ : Type) [Field κ] (ρ : Λ →+* κ), ρ N ≠ 0 → (G.map ρ).Separable) → ∃ e : ℕ, indexed_coordinate_family_condition (N ^ e) G

def local_two_term_differential_expansion : Prop := ∀ (Λ L M : Type) [CommRing Λ] [Field L] [Algebra Λ L] [AddCommGroup M] [Module L M]
  [Module Λ M] [IsScalarTower Λ L M] (D : Derivation Λ L M) (O : ValuationSubring L) (g : ℕ) (G p : Λ[X]) (R : Λ)
  (x y : L), (∀ c, algebraMap Λ L c ∈ O) → G.natDegree ≤ 2 * g + 2 → p.natDegree + 1 ≤ g → indexed_coordinate_family_condition R G →
  indexed_coordinate_family_condition R (reflect (2 * g + 2) G) → y ≠ 0 → y ^ 2 = aeval x G → ∃ a ∈ O, ∃ b ∈ O, ∃ u ∈ O, ∃ v ∈ O,
    u ∈ Subfield.closure {x, y} ∧ v ∈ Subfield.closure {x, y} ∧
      (algebraMap Λ L R * aeval x p / y) • D x = a • D u + b • D v

def number_field_valuation_condition_19 : Prop := laurent_relation_condition fun j _ _ η c => laurent_approximation 1 (regular_away_from_pole_algebra j) η ∧ η.coeff 0 = c

def rank_one_valuation_condition : Prop := ∀ (U : Set ℂ) (Φ : ℂ → ℂ) (h : ℂ → ℝ≥0∞), IsOpen U → DifferentiableOn ℂ Φ U → Measurable h →
  ∫⁻ T, ∑' z : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0}, h z ≤ ∫⁻ z in U, h z * ‖deriv Φ z‖ₑ ^ 2

def valuation_sum_bound_1 : Prop := laurent_relation_condition fun j G p η _ => ∀ σ, 4 * paired_integrals_eq_diagonal (p.map σ) (G.map σ) ≤ 1 → laurent_embedding_condition_1 1 (regular_away_from_pole_algebra j) η σ

def abs_valuation_compatibility_1 : Prop := ∀ (g : ℕ) (G p : ℂ[X]), PointTransferHypotheses g G → p.natDegree + 1 ≤ g →
  ∀ᶠ c : ℕ in Filter.atTop, 4 * paired_integrals_eq_diagonal (C (c : ℂ)⁻¹ * p) G ≤ 1

def local_height_balance : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : F) (e R : ℕ) (c : FinitePlace F → F), b ≠ 0 →
  R ≠ 0 → (∀ v, c v = R * (if v a < 1 then 1 else a ^ e) / b) → {v : FinitePlace F | v (c v) ≠ 1}.Finite ∧
    ∑ᶠ v : FinitePlace F, Real.log (v (c v)) = e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v b) - e * log⁺ (v a))

def number_field_valuation_condition_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 → ∃ S : Finset (FinitePlace F),
  (∀ w ∉ S, w n = 1) ∧ 0 ≤ finite_place_set_weight (S : Set (FinitePlace F)) ∧
    finite_place_set_weight (S : Set (FinitePlace F)) ≤ finrank ℚ F * Real.log |(n : ℝ)|

def lang_silverman_height_bound_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (e R : ℕ) (G : ℤ[X]) (N : ℤ) (a b : F)
  (p : InfinitePlace F → F[X]), N ≠ 0 → R ≠ 0 → ThetaValueCompatibility (e + 1) G N → b ≠ 0 → b ^ 2 = aeval a G →
  (∀ v, (p v).natDegree ≤ e ∧ (p v).eval a ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
    4 * paired_integrals_eq_diagonal ((p v).map σ) (G.map (Int.castRingHom ℂ)) ≤ 1) →
  (∀ (L : Type) [Field L] [Algebra F L] (D : Derivation ℤ L L) (O : ValuationSubring L) (x y : L), y ≠ 0 →
    y ^ 2 = aeval x G → valuation_subring_derivation_condition O D x y (R * x ^ e / y * D x) ∧
      (O.valuation (algebraMap F L a) < 1 → valuation_subring_derivation_condition O D x y (R / y * D x))) →
  ∃ A : Subalgebra F F⸨X⸩, laurent_genus_condition (e + 1) A ∧
    (∀ w : FinitePlace F, w N = 1 → w (small (e + 1)) = 1 → GoodReduction_1 (e + 1) A w.1) ∧
    ∀ h, laurent_subalgebra_height_bound 1 (exists_countable_compatible_extension A F) h → e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) ≤ h

def marked_geometric_fiber : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (G : ℤ[X]) (x y : L),
  x ∈ O → y ≠ 0 → y ^ 2 = aeval x G → O.valuation 2 = 1 → (∃ i ≤ 2, O.valuation (aeval x (derivative^[i] G)) = 1) →
    valuation_subring_derivation_condition O D x y (1 / y * D x)

def theta_product_derivative_nonvanishing : Prop := ∀ (κ : Type) [Field κ] (t : κ), (6 : κ) ≠ 0 →
  (t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 → PointTransferHypotheses 2 (theta_coordinate_products t)) ∧
  (∀ x, (∀ i ≤ 2, (derivative^[i] (theta_coordinate_products t)).eval x = 0) → t = 0 ∧ x = 0) ∧
    ∃ i ≤ 2, (derivative^[i] (reflect 6 (theta_coordinate_products t))).eval 0 ≠ 0

def CompactDomainData : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L), y ≠ 0 →
  y ^ 2 = aeval x (theta_coordinate_products t) → O.valuation 6 = 1 → O.valuation t < 1 → O.valuation x < 1 → valuation_subring_derivation_condition O D x y (x / y * D x)

def uniform_theta_derivation_multiplier : Prop := ∃ R : ℕ, R ≠ 0 ∧ ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
  (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (theta_coordinate_products t) →
    valuation_subring_derivation_condition O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → valuation_subring_derivation_condition O D x y (R / y * D x))

def local_valuation_condition_8 : Prop := ∃ c t₀ : ℕ, c ≠ 0 ∧ ∀ t : ℕ, t₀ ≤ t → 4 * paired_integrals_eq_diagonal (C (t / c : ℂ) * (X - 1)) (theta_coordinate_products (t : ℂ)) ≤ 1

def local_valuation_hypothesis_3 : Prop := ∀ (t : ℕ) (a : ℚ), 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  (∃ b : ℚ, b ≠ 0 ∧ b ^ 2 = aeval a (theta_coordinate_products (t : ℤ))) ∧ |a| ≤ 1 ∧ 1 / 8 ≤ |a - 1| ∧ 2 * Real.log t - 5 ≤ logHeight₁ a

def number_field_valuation_condition_6 : Prop := ∀ (e r : ℕ) (G : ℤ[X]) (N : ℤ) (α β B : ℝ), N ≠ 0 → ThetaValueCompatibility (e + 1) G N →
  genus_rank_bound (e + 1) r α β B → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b : F), finrank ℚ F ≤ r →
    b ≠ 0 → b ^ 2 = aeval a G → e * logHeight₁ a ≤ β * Real.log |(NumberField.discr F : ℝ)| + c

def field_coordinate_relations : Prop := ThetaValueCompatibility 2 (X ^ 6 - 2) 6 ∧ ∀ r : ℕ, 0 < r → ThetaValueCompatibility (2 * r - 1) (theta_quartic_addition_formula.comp (X ^ r)) (930 * r)

def number_field_place_condition : Prop := ∀ M : ℝ, (∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = u ^ 3 - 2 ∧ IsSquare u.den ∧ M ≤ logHeight₁ u) ∧
  ∃ z v : ℚ, v ≠ 0 ∧ v ^ 2 = aeval z theta_quartic_addition_formula ∧ M ≤ logHeight₁ z

def paired_integrals_finite_place_condition : Prop := ∀ (z : ℚ) (r : ℕ), 0 < r → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (θ : F),
  θ ^ r = z ∧ ℚ⟮θ⟯ = ⊤ ∧ finrank ℚ F ≤ r ∧ r * logHeight₁ θ = finrank ℚ F * logHeight₁ z

def shafarevich_finiteness_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F), ℚ⟮θ⟯ = ⊤ →
  Real.log |(NumberField.discr F : ℝ)| ≤ (2 * finrank ℚ F - 2) * logHeight₁ θ + finrank ℚ F ^ 2

def number_field_local_bound_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F) (u : ℚ), ℚ⟮θ⟯ = ⊤ → θ ^ 2 = u →
  IsSquare u.den → finrank ℚ F = 2 → Real.log |(NumberField.discr F : ℝ)| ≤ logHeight₁ u + 2

structure ArithmeticProductHypotheses : Prop where
  closure : field_extension_type
  absolute_value_extension_laws : AbsoluteValueExtensionLaws
  dedekind_condition_6 : dedekind_extension_condition_5
  card_mul_error_le : regular_away_from_pole_integral_closure
  exists_filtered_section_of_degree_zero : SchemeSetting_1
  local_section_differential : IntegralFieldExtensions_1.is_compatible_complex_structure

def number_field_valuation_condition_208 : Prop := RelatedMatrixImages → number_field_place_condition_7
def valuation_exception_condition : Prop := ArithmeticProductHypotheses → RelatedMatrixImages → number_field_place_condition_7 → number_field_valuation_condition → has_discrete_valuation
def field_structure_condition_2 : Prop := finite_place_condition_4 → RelatedMatrixImages → has_discrete_valuation → LocalPolynomialReduction
def arithmetic_valuation_condition_15 : Prop := ArithmeticProductHypotheses → ring_map_ideal_condition → number_field_valuation_condition → local_two_term_differential_expansion → number_field_valuation_condition_19
def foundational_condition : Prop := ArithmeticProductHypotheses → ring_map_ideal_condition → RelatedMatrixImages → rank_one_valuation_condition → valuation_sum_bound_1
def number_field_valuation_bounds_2 : Prop :=
  ArithmeticProductHypotheses → finite_place_condition_4 → number_field_place_condition_7 → has_discrete_valuation → LocalPolynomialReduction → ring_map_ideal_condition → number_field_valuation_condition_19 → valuation_sum_bound_1 → local_height_balance → lang_silverman_height_bound_1
def number_field_valuation_condition_137 : Prop := number_field_valuation_condition → analytic_polynomial_condition → local_two_term_differential_expansion → marked_geometric_fiber → theta_product_derivative_nonvanishing → CompactDomainData → uniform_theta_derivation_multiplier
def number_field_valuation_hypothesis_6 : Prop := number_field_valuation_condition_14 → lang_silverman_height_bound_1 → theta_product_derivative_nonvanishing → uniform_theta_derivation_multiplier → local_valuation_condition_8 → local_valuation_hypothesis_3 → exceptional_place_bound
def number_field_valuation_condition_135 : Prop := number_field_valuation_condition → analytic_polynomial_condition → local_two_term_differential_expansion → abs_valuation_compatibility_1 → number_field_valuation_condition_14 → lang_silverman_height_bound_1 → number_field_valuation_condition_6
def number_field_place_condition_3 : Prop :=
  number_field_valuation_condition_6 → field_coordinate_relations → number_field_place_condition → paired_integrals_finite_place_condition → shafarevich_finiteness_2 → number_field_local_bound_6 → not_genus_rank_bound_of_lt_one

theorem sharp_abc_reduction (e : ArithmeticProductHypotheses) (exists_bounded_conjugate_fields : finite_place_condition_4) (exists_spanning_field_generators : RelatedMatrixImages) (exp : number_field_valuation_condition_208) (rev : number_field_valuation_condition)
    (gen : valuation_exception_condition) (red : field_structure_condition_2) (generalized_eigenvector_mul : ring_map_ideal_condition) (inv_product_pos_and_le_inv_mul_pow : analytic_polynomial_condition) (res : local_two_term_differential_expansion) (analytic_germ_comparison_1 : arithmetic_valuation_condition_15)
    (h_arg_4240 : rank_one_valuation_condition) (valuation_of_polynomial_conditions : foundational_condition) (fin : abs_valuation_compatibility_1) (sum : local_height_balance) (exists_algebraic_theta_stabilizer : number_field_valuation_condition_14) (low : number_field_valuation_bounds_2)
    (indexed_polynomial_row_prime_matrix_condition : marked_geometric_fiber) (h_arg_470 : theta_product_derivative_nonvanishing) (exists_nilpotent_stabilizer : CompactDomainData) (log : number_field_valuation_condition_137) (pro_100 : local_valuation_condition_8) (witt_pair_kernel : local_valuation_hypothesis_3)
    (one : number_field_valuation_hypothesis_6) (fix : number_field_valuation_condition_135) (local_orbit_comparison : field_coordinate_relations) (h_arg_5690 : number_field_place_condition) (eventually_exists_algebraic_model : paired_integrals_finite_place_condition)
    (geometric_reduction_of_scalar_tower : shafarevich_finiteness_2) (exists_quartic_pairing_form : number_field_local_bound_6) (two : number_field_place_condition_3) : exceptional_place_bound ∧ not_genus_rank_bound_of_lt_one :=
  have g := gen e exists_spanning_field_generators (exp exists_spanning_field_generators) rev
  have h := low e exists_bounded_conjugate_fields (exp exists_spanning_field_generators) g (red exists_bounded_conjugate_fields exists_spanning_field_generators g) generalized_eigenvector_mul (analytic_germ_comparison_1 e generalized_eigenvector_mul rev res) (valuation_of_polynomial_conditions e generalized_eigenvector_mul exists_spanning_field_generators h_arg_4240) sum
  ⟨one exists_algebraic_theta_stabilizer h h_arg_470 (log rev inv_product_pos_and_le_inv_mul_pow res indexed_polynomial_row_prime_matrix_condition h_arg_470 exists_nilpotent_stabilizer) pro_100 witt_pair_kernel, two (fix rev inv_product_pos_and_le_inv_mul_pow res fin exists_algebraic_theta_stabilizer h) local_orbit_comparison h_arg_5690 eventually_exists_algebraic_model geometric_reduction_of_scalar_tower exists_quartic_pairing_form⟩

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

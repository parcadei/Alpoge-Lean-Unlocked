import P.HomogeneousSystemOfIntegralExtension_M57581

noncomputable section

namespace w_arith.ValuativeSubspaces.dyadic_derivation_condition

open IntermediateFieldIndependence_2 uniform_ideal_estimate Height indexed_field_extension_principle IntermediateField Module
open scoped Classical

set_option linter.unusedVariables false

def intermediate_field_independence_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (r : ℕ) (e : Fin r → F),
  (∀ f g : F, exists_auxiliary_polynomial_degree_bound (f • D) (fun l => g * e l) = f ^ r.choose 2 * g ^ r * exists_auxiliary_polynomial_degree_bound D e) ∧
  (∀ a : Matrix (Fin r) (Fin r) k, exists_auxiliary_polynomial_degree_bound D (fun l => ∑ m, a l m • e m) = a.det • exists_auxiliary_polynomial_degree_bound D e) ∧
  ∀ (k' F' : Type) [Field k'] [Field F'] [Algebra k' F'] (D' : Derivation k' F' F') (j : F →+* F'),
    (∀ f, D' (j f) = j (D f)) → exists_auxiliary_polynomial_degree_bound D' (j ∘ e) = j (exists_auxiliary_polynomial_degree_bound D e)

def independent_extension_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (W : Submodule k F)
  (r r' : ℕ) (e : Fin r → F) (e' : Fin r' → F), independent_mod_submodule k e W → independent_mod_submodule k e' W →
    r = r' ∧ ∃ c : k, c ≠ 0 ∧ exists_auxiliary_polynomial_degree_bound D e' = c • exists_auxiliary_polynomial_degree_bound D e

def intermediate_field_condition_52 : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (y : Place_1 k F) (z : F), y.valuation_pow_degree_le_of_total_degree_le z = 1 →
  ∀ (r : ℕ) (e : Fin r → F), (∀ l, e l ≠ 0) → (Function.Injective fun l => y.valuation_pow_degree_le_of_total_degree_le (e l)) →
    exists_auxiliary_polynomial_degree_bound ((z / X.D z) • X.D) e ≠ 0 ∧ y.valuation_pow_degree_le_of_total_degree_le (exists_auxiliary_polynomial_degree_bound ((z / X.D z) • X.D) e) = ∑ l, y.valuation_pow_degree_le_of_total_degree_le (e l)

def independent_generation_condition : Prop := tower_pairing_criterion fun k F _ _ _ _ X => 2 ≤ prime_matrix_condition_of_siegel_geometry k F → ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  independent_mod_submodule k e (X.R n 0) → r = (2 * n - 1) * (prime_matrix_condition_of_siegel_geometry k F - 1) ∧ exists_auxiliary_polynomial_degree_bound X.D e ≠ 0 ∧ exists_auxiliary_polynomial_degree_bound X.D e ∈ X.R (wt n r) 0 ∧
    ∀ y : Place_1 k F, y.valuation_pow_degree_le_of_total_degree_le (exists_auxiliary_polynomial_degree_bound X.D e) + wt n r * X.K y ≤ r * prime_matrix_condition_of_siegel_geometry k F

def residue_polynomial_condition : Prop := tower_pairing_criterion fun k F _ _ _ _ X => 2 ≤ prime_matrix_condition_of_siegel_geometry k F → ∀ m : ℕ, ∃ n : ℕ, 2 ≤ n ∧
  (exi_118 X n).Finite ∧ m ≤ (exi_118 X n).ncard

def field_linear_independence_condition : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsCurveFunctionField k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F'),
  GeneratingFieldBaseChange i j → ∃ π u, ScaledFiltrationCompatibility X X' i j π u

def intermediate_span_condition : Prop := frame_place_transfer fun k F _ _ _ _ _ _ _ _ X X' _ π => 2 ≤ prime_matrix_condition_of_siegel_geometry k F → ∀ n : ℕ, 2 ≤ n →
  exi_118 X' n = π '' exi_118 X n

def extension_independence_condition_1 : Prop := frame_place_transfer fun _ _ _ _ _ _ _ _ _ _ X X' i π => ∀ S, product_expansion_of_local_factors X' (π '' S) = i '' product_expansion_of_local_factors X S

def linear_independence_condition_16 : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ S : Set (Place_1 k F), S.Finite → (product_expansion_of_local_factors X S).Finite

def span_condition : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  (∀ l, e l ∈ C.X.R n 0) → ∀ b, C.ν (wt n r) b (exists_auxiliary_polynomial_degree_bound C.X.D e) ≤ compact_chart_density_gluing Ω (C.ν n b) e

def basis_condition_1 : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∀ y h, place_weight_condition_1 C y h → padic_matrix_polynomial_condition C.X c y s → (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) * bivariate_polynomial_size (C.ν c) s + h ≤ c * C.mem_level_three_of_related

def extension_condition_1 : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ y ∈ exi_118 C.X n,
  ∀ h, place_weight_condition_1 C y h → h ≤ wt n ((2 * n - 1) * (prime_matrix_condition_of_siegel_geometry Ω F - 1)) * C.mem_level_three_of_related

def scalar_independence_condition : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (T : Finset (Place_1 Ω F)),
  (∀ y ∈ T, ∀ h, place_weight_condition_1 C y h → h ≤ η) → -(3 * T.card * η) ≤ coefficient_bound_of_algebraic_independence C 3 (homogeneous_system_of_integral_extension T)

def local_factor_product_height_bound : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (S : Set (Place_1 Ω F)), S.Finite →
  (∀ y ∈ S, ∀ h, place_weight_condition_1 C y h → h ≤ η) → ∀ c ∈ product_expansion_of_local_factors C.X S, ht L t id {c} ≤ 6 * (S.ncard + 1) * η

def generator_condition_1 : Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (i : K → Ω) (A : Finset K), ht L t i A ≤ ∑ a ∈ A, ht L t id {i a}

def linear_relation_condition : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ S : Set (Place_1 k F), 6 * prime_matrix_condition_of_siegel_geometry k F < S.ncard →
  Submodule.span k (eq_of_coefficient_map_eq X S) = X.R 3 0

def CompatiblePairingCone : Prop := tower_pairing_criterion fun k F _ _ _ _ X => 2 ≤ prime_matrix_condition_of_siegel_geometry k F → ∀ S : Set (Place_1 k F),
  200 * prime_matrix_condition_of_siegel_geometry k F ^ 2 ≤ S.ncard → ∃ (U : Finset F) (E : CartierDivisor k F) (Y : Finset (Place_1 k F)),
    adjoin k (U : Set F) = ⊤ ∧ 0 ≤ E ∧ E.finrank_adjoin_le_card_of_galois_labels ≤ (6 * prime_matrix_condition_of_siegel_geometry k F : ℕ) ∧ 4 * (6 * prime_matrix_condition_of_siegel_geometry k F) ^ 2 < Y.card ∧
      (∀ y ∈ Y, E y = 0) ∧ ∀ u ∈ U, u ∈ galois_double_theta_translate k E ∧ ∀ y ∈ Y, y.val u ∈ product_expansion_of_local_factors X S

def exists_nonzero_placewise_combination : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [IsCurveFunctionField k F] (E : CartierDivisor k F) (e : ℕ) (Y : Finset (Place_1 k F)) (u v : F), 0 < e → 0 ≤ E →
  E.finrank_adjoin_le_card_of_galois_labels ≤ e → 4 * e ^ 2 < Y.card → u ∈ galois_double_theta_translate k E → v ∈ galois_double_theta_translate k E →
  (∀ y ∈ Y, E y = 0 ∧ y.val u ∈ Set.range (algebraMap k₀ k) ∧ y.val v ∈ Set.range (algebraMap k₀ k)) →
    ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2

def Sub : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [IsCurveFunctionField k F] [IsAlgClosed k₀] (U : Finset F), adjoin k (U : Set F) = ⊤ →
  (∀ u ∈ U, ∀ v ∈ U, ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2) → SubmoduleDescent k₀ k F

def integral_field_extension_condition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (d : Derivation ℤ k k),
  ∃ k₀ : Subfield k, IsAlgClosed k₀ ∧ (∀ a, d a = 0 → a ∈ k₀) ∧ (SubmoduleDescent k₀ k F → indexed_field_extension_principle.Flat F d)

def FunctionFieldFrameBounds : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] (χ : Set Ω), χ.Finite →
  (∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[k] Ω')
    (j j' : F →+* F'), GeneratingFieldBaseChange i.toRingHom j → GeneratingFieldBaseChange e.toRingHom j' → i '' χ = e '' χ) →
  ∀ c ∈ χ, IsAlgebraic (tower_intermediate_field k Ω F) c

def ProjectiveImageCriterion : Prop := tower_pairing_criterion fun k F _ _ _ _ X => 2 ≤ prime_matrix_condition_of_siegel_geometry k F → ∃ n : ℕ, 2 ≤ n ∧ (exi_118 X n).Finite ∧
  (product_expansion_of_local_factors X (exi_118 X n)).Finite ∧ ∀ (k₀ : Type) [Field k₀] [Algebra k₀ k] [IsAlgClosed k₀],
    product_expansion_of_local_factors X (exi_118 X n) ⊆ Set.range (algebraMap k₀ k) → SubmoduleDescent k₀ k F

def intermediate_field_independence_4 : Prop := intermediate_field_independence_3
def independent_family_condition_1 : Prop := intermediate_field_independence_3 → independent_extension_condition
def independent_span_condition : Prop := ValuativeInterpolationHypotheses → intermediate_field_condition_52
def independence_rank_condition : Prop := ValuativeInterpolationHypotheses → intermediate_field_independence_3 → independent_extension_condition → intermediate_field_condition_52 → independent_generation_condition
def residue_field_bound : Prop := ValuativeInterpolationHypotheses → independent_extension_condition → independent_generation_condition → residue_polynomial_condition
def independence_degree_condition : Prop := ValuativeInterpolationHypotheses → field_linear_independence_condition
def independence_extension_condition : Prop := ValuativeInterpolationHypotheses → intermediate_field_independence_3 → independent_extension_condition → independent_generation_condition → intermediate_span_condition
def independence_restriction_condition : Prop := ValuativeInterpolationHypotheses → extension_independence_condition_1
def independence_basis_condition : Prop := ValuativeInterpolationHypotheses → linear_independence_condition_16
def independence_tower_condition : Prop := ValuativeInterpolationHypotheses → intermediate_field_independence_3 → span_condition
def independence_dimension_condition : Prop := ValuativeInterpolationHypotheses → basis_condition_1
def independence_bound_3 : Prop := ValuativeInterpolationHypotheses → independent_generation_condition → span_condition → basis_condition_1 → extension_condition_1
def uniform_independence_condition : Prop := ValuativeInterpolationHypotheses → scalar_independence_condition
def relative_independence_condition : Prop := ValuativeInterpolationHypotheses → scalar_independence_condition → local_factor_product_height_bound
def intermediate_field_independence_condition : Prop := ValuativeInterpolationHypotheses → generator_condition_1
def intermediate_field_rank_condition : Prop := ValuativeInterpolationHypotheses → linear_relation_condition
def pairing_cone_and_finite_valuation_criterion : Prop := ValuativeInterpolationHypotheses → linear_relation_condition → CompatiblePairingCone
def valuation_transfer_of_height_interpolation : Prop := ValuativeInterpolationHypotheses → exists_nonzero_placewise_combination
def residue_matrix_relation : Prop := Sub
def integral_growth_transfer : Prop := ValuativeInterpolationHypotheses → integral_field_extension_condition_2
def frame_bounds_of_action_and_independence : Prop := FunctionFieldFrameBounds
def dedekind_place_condition_1 : Prop := residue_polynomial_condition → linear_independence_condition_16 → CompatiblePairingCone → exists_nonzero_placewise_combination → Sub → ProjectiveImageCriterion
def differential_integral_compatibility_1 : Prop := ValuativeInterpolationHypotheses → ProjectiveImageCriterion → integral_field_extension_condition_2 → field_linear_independence_condition → intermediate_span_condition → extension_independence_condition_1 → extension_condition_1 → local_factor_product_height_bound →
  generator_condition_1 → ContainsSpecialLinear_1
def number_field_height_bound_condition : Prop := ValuativeInterpolationHypotheses → ProjectiveImageCriterion → FunctionFieldFrameBounds → field_linear_independence_condition → intermediate_span_condition → extension_independence_condition_1 → polynomial_relation_condition_1

end w_arith.ValuativeSubspaces.dyadic_derivation_condition

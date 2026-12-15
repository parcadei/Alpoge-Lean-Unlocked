import P.ExistsUniformTraceBound_M66492

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

open Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped NNReal Classical

abbrev hom_100 {k : Type} [Field k] (β : Valuation k ℝ≥0) : k → ℝ := fun a => β a

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def PowerSeriesFrobeniusLift (β : Valuation k ℝ≥0) (x : K) (c : k) (ρ : ℝ) (w : Valuation K ℝ≥0) : Prop :=
  ∀ p, (w (aeval x p) : ℝ) = pow_dvd_of_mem_sup_span (hom_100 β) p c ρ

def frame_function_condition (X : Frame k K) (φ : K) : Prop := aeval (AdjoinSimple.gen k X.x) (trdeg_of_independent_coordinate_polynomials X φ) = Algebra.trace k⟮X.x⟯ K φ

def derivation_residue_set (X : Frame k K) (c : k) (η : K) : k := ∑ᶠ (y : Place_1 k K) (_ : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)), X.exists_residue_specialization y η

def exists_valuation_extension_adjoin {s : ℕ} (b r : Fin s → k) : k[X] := ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))

structure TaylorValuationEstimates (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) : Prop where
  coeff : ∀ p j, β ((taylor c p).coeff j) * ρ ^ j ≤ pow_dvd_of_mem_sup_span (hom_100 β) p c ρ
  exists_strip_exp_power : ∀ p, ∃ j, pow_dvd_of_mem_sup_span (hom_100 β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j
  zero : ∀ p, pow_dvd_of_mem_sup_span (hom_100 β) p c ρ = 0 ↔ p = 0
  add : ∀ p q, pow_dvd_of_mem_sup_span (hom_100 β) (p + q) c ρ ≤ max (pow_dvd_of_mem_sup_span (hom_100 β) p c ρ) (pow_dvd_of_mem_sup_span (hom_100 β) q c ρ)
  mul : ∀ p q, pow_dvd_of_mem_sup_span (hom_100 β) (p * q) c ρ = pow_dvd_of_mem_sup_span (hom_100 β) p c ρ * pow_dvd_of_mem_sup_span (hom_100 β) q c ρ
  const : ∀ a, pow_dvd_of_mem_sup_span (hom_100 β) (C a) c ρ = β a
  lin : ∀ a, pow_dvd_of_mem_sup_span (hom_100 β) (Polynomial.X - C a) c ρ = max ρ (β (c - a))
  aev_100 : ∀ p, pow_dvd_of_mem_sup_span (hom_100 β) (derivative p) c ρ * ρ ≤ pow_dvd_of_mem_sup_span (hom_100 β) p c ρ

def frame_uniformity (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ), (Fin s → k) → Prop) :
    Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K) (s : ℕ) (b : Fin s → k),
  PolynomialIdentityWitness X b → p k K X s b

def exists_valuation_of_abs_nat_le_one : Prop := ∀ (k : Type) [Field k] (v : AbsoluteValue k ℝ), (∀ n : ℕ, v n ≤ 1) →
  ∃ β : Valuation k ℝ≥0, ⇑v = hom_100 β

def valuation_extension_compatibility_4 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ), 0 < ρ → TaylorValuationEstimates β c ρ

def absolute_value_compatibility_7 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (x : K) (c : k),
  (∀ ρ > 0, Transcendental k x → Algebra.IsAlgebraic k⟮x⟯ K → ∃ w, PowerSeriesFrobeniusLift β x c ρ w) ∧
  (IsAlgClosed k → ∀ e ≠ 0, ∀ w, PowerSeriesFrobeniusLift β x c (β e) w ↔ IntegralValuationPresentation β w ((x - algebraMap k K c) / algebraMap k K e))

def absolute_value_valuation_compatibility_7 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  (w₀ : Valuation K ℝ≥0) (φ : K), ∃ w : Valuation K ℝ≥0, (∀ a, w (algebraMap k K a) = w₀ (algebraMap k K a)) ∧
    ∀ i : ℕ, w₀ (algebraMap k K (Algebra.trace k K (φ ^ i))) ≤ w φ ^ i

def absolute_value_compatibility : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k] (φ : K),
  ∃ e : ℕ → k, e 0 = 1 ∧ (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * Algebra.trace k K (φ ^ (j - i))) ∧
    ∑ j ∈ Finset.range (finrank k K + 1), e j • φ ^ (finrank k K - j) = 0

def absolute_value_valuation_compatibility_6 : Prop := ∀ (k K Γ : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (φ : K) (γ : Γ) (N : ℕ), finrank k K ≤ N → w (N.factorial : K) = 1 →
    (∀ i < finrank k K, w (algebraMap k K (Algebra.trace k K (φ ^ (i + 1)))) ≤ γ ^ (i + 1)) → w φ ≤ γ

def comap_polynomial_nat_degree_bound : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K) (φ : K),
  (∀ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x → y.finrank_le_sum_local_contributions 0 φ) → frame_function_condition X φ ∧
    ∀ m : ℕ, (∀ y : Place_1 k K, ¬y.finrank_le_sum_local_contributions 0 X.x → y.finrank_le_sum_local_contributions (m * y.valuation_pow_degree_le_of_total_degree_le X.x) φ) → (trdeg_of_independent_coordinate_polynomials X φ).natDegree ≤ m

def comap_polynomial_eval_place_sum : Prop := frame_uniformity fun k K _ _ _ X _ b => ∀ φ, (∀ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x → y.finrank_le_sum_local_contributions 0 φ) →
  ∀ c ∉ Set.range b, (trdeg_of_independent_coordinate_polynomials X φ).eval c = ∑ᶠ (y : Place_1 k K) (_ : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)), y.val φ

def ideal_growth_bound : Prop := frame_uniformity fun k K _ _ _ X _ b => Transcendental k X.x ∧ FiniteDimensional k⟮X.x⟯ K ∧ 0 < finrank_adjoin_le_card_of_galois_labels X ∧
  (∀ c, {y : Place_1 k K | y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)}.Finite) ∧ ∀ y : Place_1 k K,
    (¬y.finrank_le_sum_local_contributions 0 X.x → X.K y = -2 ∧ ∀ c, y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K c) = -1) ∧
    ∀ c, y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c) → y.finrank_le_sum_local_contributions 0 X.x ∧ y.val X.x = c ∧ X.K y = y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K c) - 1 ∧
      (c ∉ Set.range b → X.K y = 0) ∧ ∀ c' ≠ c, y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K c') = 0

def comap_power_degree_bound : Prop := frame_uniformity fun _ _ _ _ _ X s b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ i : ℕ,
  frame_function_condition X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i) ∧ (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)).natDegree ≤ (s - 2) * w * i

def place_sum_eq_residue_sum : Prop := frame_uniformity fun k K _ _ _ X _ b => ∀ η ∈ X.R 2 0, ∑ i, derivation_residue_set X (b i) η = 0 ∧ ∀ c ∉ Set.range b,
  ∑ᶠ (y : Place_1 k K) (_ : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)), y.val η = ∑ i, derivation_residue_set X (b i) η / (c - b i)

def InnerProductRingAction : Prop := frame_uniformity fun _ _ _ _ _ X _ b => ∀ η ∈ X.R 2 0, frame_function_condition X (η * exists_real_invertible_intertwiner X b) ∧
  trdeg_of_independent_coordinate_polynomials X (η * exists_real_invertible_intertwiner X b) = exists_valuation_extension_adjoin b (fun i => derivation_residue_set X (b i) η) ∧
  trdeg_of_independent_coordinate_polynomials X (η * exists_real_invertible_intertwiner X b ^ 2) = exists_valuation_extension_adjoin b (fun i => derivation_residue_set X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
  ∀ u, exi_114 X b u η = ∑ i, u i * derivation_residue_set X (b i) η

def translated_derivation_eq_neg_residue_sum : Prop := frame_uniformity fun k K _ _ _ X _ b => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ K K), CompatibleReductionLift d a →
  a X.x = 0 → ∀ η ∈ X.R 2 0, translated_coordinate_estimate X a η = -∑ i, d (b i) * derivation_residue_set X (b i) η

def finsupp_integer_weight_compatibility : Prop := frame_uniformity fun k _ _ _ _ X _ b => ∀ v : k → ℝ, (∀ a, 0 ≤ v a) → v 0 = 0 →
  (∀ a a', v (a * a') = v a * v a') → ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ a : k,
    (∀ c ρ, 0 ≤ ρ → 0 ≤ integral_and_residue_independent v X b w φ c ρ ∧ integral_and_residue_independent v X b w (a • φ) c ρ = v a * integral_and_residue_independent v X b w φ c ρ) ∧
      0 ≤ first_factor_relation_of_product v X b w φ ∧ first_factor_relation_of_product v X b w (a • φ) = v a * first_factor_relation_of_product v X b w φ

def exists_frobenius_lift_with_residue_bound : Prop := frame_uniformity fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (w : ℕ), ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0,
  ∃ ν, PowerSeriesFrobeniusLift β X.x c ρ ν ∧ integral_and_residue_independent (hom_100 β) X b w φ c ρ ≤ ν φ * ρ ^ w

def rooted_direction_relation : Prop := frame_uniformity fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), finrank_adjoin_le_card_of_galois_labels X ≤ N → β (N.factorial : k) = 1 →
  ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0, ∀ ν, PowerSeriesFrobeniusLift β X.x c ρ ν → ν φ * ρ ^ w ≤ integral_and_residue_independent (hom_100 β) X b w φ c ρ

def aeval_div_prod_pow_mem_valuation_subring : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (V : ValuationSubring K)
  (x : K) (s m : ℕ) (b : Fin s → k) (i : Fin s) (p : k[X]), (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) →
  Function.Injective b → 2 ≤ s → (∀ c, x ≠ algebraMap k K c) → p.natDegree ≤ (s - 1) * m →
  (∀ j, V.valuation (x - algebraMap k K (b i)) ≤ V.valuation (x - algebraMap k K (b j))) →
  (∀ j ≠ i, pow_dvd_of_mem_sup_span (hom_100 β) p (b i) (β (b i - b j)) ≤
    (∏ l ∈ Finset.univ.erase i, max (β (b i - b j)) (β (b i - b l)) : ℝ≥0) ^ m) →
      aeval x p / (∏ l ∈ Finset.univ.erase i, (x - algebraMap k K (b l))) ^ m ∈ V

def exists_frame_pow_mul_mem_valuation_ring : Prop := frame_uniformity fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ) (V : ValuationSubring K),
  finrank_adjoin_le_card_of_galois_labels X ≤ N → β (N.factorial : k) = 1 → (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) → ∀ φ ∈ X.R w 0, first_factor_relation_of_product (hom_100 β) X b w φ ≤ 1 →
    ∃ i, φ * (X.x - algebraMap k K (b i)) ^ w ∈ V

def absolute_value_compatibility_1 : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (f : E[X]) (N : ℕ)
  (α α' : E), f ≠ 0 → f.natDegree ≤ N → f.IsRoot α → f.IsRoot α' → α ≠ α' →
    ∃ a, (derivative f).IsRoot a ∧ w (N.factorial : E) * w (α - a) ≤ w (α - α')

def ideal_sheaf_locus_condition : Prop := ∀ (E : Type) [Field E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (α : E) (R : Multiset E)
  (κ γ : ℝ≥0), (∀ a ∈ R, κ * max (w α) (w a) ≤ w (α - a)) → α ≠ 0 →
  (∀ j, γ * w (D (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) ≤
    w (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) → γ * κ ^ R.card * w (D α) ≤ w α

def factorial_weighted_derivation_bound : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E)
  (k : Subfield E) (γ : ℝ≥0) (N : ℕ), (∀ a ∈ k, γ * w (D a) ≤ w a) → ∀ α : E, IsIntegral k α →
    (minpoly k α).natDegree ≤ N → γ * w (N.factorial : E) ^ N ^ 2 * w (D α) ≤ w α

def SublatticeShiftAndTailConditions : Prop := frame_uniformity fun k _ _ _ _ X _ _ => ∀ (β : Valuation k ℝ≥0) (N : ℕ), finrank_adjoin_le_card_of_galois_labels X ≤ N → ∀ c, ∀ ρ > 0, ∀ ν,
  PowerSeriesFrobeniusLift β X.x c ρ ν → ∀ u, (β (N.factorial : k) : ℝ) ^ N ^ 2 * ν (X.D u) * ρ ≤ ν u

def ball_sum_valuation_mul_prod_le : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r : Fin s → k) (c : k), ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, r i) * ∏ j, max ρ (β (c - b j)) ≤ ρ * pow_dvd_of_mem_sup_span (hom_100 β) (exists_valuation_extension_adjoin b r) c ρ

def absolute_value_valuation_bound : Prop := frame_uniformity fun k _ _ _ _ X _ b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ c, ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, derivation_residue_set X (b i) η) * ρ ≤ integral_and_residue_independent (hom_100 β) X b 2 η c ρ ∧
    β (∑ i with β (b i - c) < ρ, derivation_residue_set X (b i) η * (b i - c)) ≤ integral_and_residue_independent (hom_100 β) X b 2 η c ρ

def exists_ultrametric_parent_decomposition : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b : Fin s → k), Function.Injective b →
  ∃ p : Fin s → Fin s, (∀ u r : Fin s → k, ∑ i, r i = 0 →
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l) ∧
  ∀ i, p i ≠ i → ∀ l, β (b l - b (p i)) = β (b i - b (p i)) →
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j

def WittPolynomialWitness : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r u : Fin s → k), Function.Injective b →
  ∑ i, r i = 0 → (∀ i j, β (∑ l with β (b l - b i) < β (b i - b j), r l) * β (b i - b j) ≤ 1) →
  (∀ i (ρ : ℝ), β (∑ l with β (b l - b i) < ρ, r l * (b l - b i)) < 1) → (∀ π, β (arithmetic_function_family_of_intertwining b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (arithmetic_function_family_of_intertwining b u (i, j) - arithmetic_function_family_of_intertwining b u (i, l)) < 1) → β (∑ i, u i * r i) < 1

def local_valuation_property_1 : Prop := frame_uniformity fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0,
  ∃ Λ : Fin s × Fin s → k, (∀ π, β (Λ π) ≤ first_factor_relation_of_product (hom_100 β) X b 2 η) ∧ ∀ u, exi_114 X b u η = ∑ π, arithmetic_function_family_of_intertwining b u π * Λ π

def trace_valuation_lt_one_of_transport_bounds : Prop := frame_uniformity fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ u : Fin s → k,
  (∀ i, {ρ | 0 < ρ ∧ 1 ≤ integral_and_residue_independent (hom_100 β) X b 2 η (b i) ρ}.Finite) → (∀ π, β (arithmetic_function_family_of_intertwining b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (arithmetic_function_family_of_intertwining b u (i, j) - arithmetic_function_family_of_intertwining b u (i, l)) < 1) → β (exi_114 X b u η) < 1

def absolute_value_valuation_hypothesis : Prop := ∀ (k : Type) [Field k] (v : k → ℝ) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k) (n : ℕ),
  (∀ a, 0 ≤ v a) → v 1 = 1 → 0 ≤ coordinate_pow_mem_of_homogeneous_system v b u n ∧ ∀ y : ℝ, coordinate_pow_mem_of_homogeneous_system v b u n ≤ y ↔ ∀ q ≤ n,
    ∀ (σ : Fin q → Fin r) (τ : Fin q → Fin s × Fin s), v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ i)) (τ j)).det ≤ Real.exp y

def coordinate_bound_le_first_of_transport_approx : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (c : Fin s × Fin s → k) (ρ : Fin r → k), (∀ a π, β (arithmetic_function_family_of_intertwining b (u a) π - c π * ρ a) ≤ 1) →
    ∀ n, coordinate_pow_mem_of_homogeneous_system (hom_100 β) b u n ≤ coordinate_pow_mem_of_homogeneous_system (hom_100 β) b u 1

def vanishing_bound_abs_value_valuation_condition : Prop := exists_valuation_of_abs_nat_le_one
def valuation_absolute_value_compatibility : Prop := valuation_extension_compatibility_4
def vanishing_bound_abs_value_condition : Prop := TranscendentalPlaceData.bounded_valuation_restriction_condition → valuation_extension_compatibility_4 → absolute_value_compatibility_7
def vanishing_bound_valuation_condition : Prop := TranscendentalPlaceData.bounded_valuation_restriction_condition → absolute_value_valuation_compatibility_7
def absolute_value_valuation_property : Prop := absolute_value_compatibility
def vanishing_bound_abs_value_compatibility : Prop := absolute_value_compatibility → absolute_value_valuation_compatibility_6
def vanishing_bound_valuation_compatibility : Prop := Bou_101 → comap_polynomial_nat_degree_bound
def residue_ring_linear_independence_condition : Prop := Bou_101 → TranscendentalPlaceData.valuation_extension_compatibility_1 → ideal_growth_bound
def vanishing_bound_abs_value_bound : Prop := Bou_101 → ideal_growth_bound → comap_polynomial_nat_degree_bound → comap_polynomial_eval_place_sum
def vanishing_bound_valuation_bound : Prop := Bou_101 → ideal_growth_bound → comap_polynomial_nat_degree_bound → comap_power_degree_bound
def vanishing_bound_abs_value_comparison : Prop := Bou_101 → ideal_growth_bound → place_sum_eq_residue_sum
def inner_product_ring_action_of_polynomial_charts : Prop := Bou_101 → ideal_growth_bound → comap_polynomial_nat_degree_bound → comap_polynomial_eval_place_sum → place_sum_eq_residue_sum → InnerProductRingAction
def vanishing_bound_valuation_comparison : Prop := Bou_101 → ideal_growth_bound → translated_derivation_eq_neg_residue_sum
def vanishing_bound_abs_value_extension_condition : Prop := Bou_101 → binary_polynomial_value_condition → ideal_growth_bound → InnerProductRingAction → translated_derivation_eq_neg_residue_sum → translated_coordinate_eq_neg_trace_term
def finite_log_condition_1 : Prop := ideal_growth_bound → comap_power_degree_bound → finsupp_integer_weight_compatibility
def vanishing_bound_valuation_extension_condition : Prop := valuation_extension_compatibility_4 → absolute_value_compatibility_7 → absolute_value_valuation_compatibility_7 → ideal_growth_bound → comap_power_degree_bound → exists_frobenius_lift_with_residue_bound
def absolute_value_restriction_3 : Prop := valuation_extension_compatibility_4 → absolute_value_valuation_compatibility_6 → ideal_growth_bound → comap_power_degree_bound → rooted_direction_relation
def vanishing_bound_abs_value_valuation_compatibility : Prop := valuation_extension_compatibility_4 → aeval_div_prod_pow_mem_valuation_subring
def vanishing_bound_valuation_abs_value_compatibility : Prop := valuation_extension_compatibility_4 → absolute_value_valuation_compatibility_6 → ideal_growth_bound → comap_power_degree_bound → aeval_div_prod_pow_mem_valuation_subring → exists_frame_pow_mul_mem_valuation_ring
def vanishing_bound_comparison_of_abs_values : Prop := valuation_extension_compatibility_4 → absolute_value_compatibility_1
def ideal_sheaf_locus_of_coefficient_condition : Prop := valuation_extension_compatibility_4 → ideal_sheaf_locus_condition
def valuation_absolute_value_comparison : Prop := absolute_value_compatibility_1 → ideal_sheaf_locus_condition → factorial_weighted_derivation_bound
def dedekind_extension_condition : Prop := Bou_101 → TranscendentalPlaceData.bounded_valuation_restriction_condition → valuation_extension_compatibility_4 → ideal_growth_bound → factorial_weighted_derivation_bound → SublatticeShiftAndTailConditions
def valuation_restriction : Prop := valuation_extension_compatibility_4 → ball_sum_valuation_mul_prod_le
def vanishing_bound_abs_value_normalization_condition : Prop := valuation_extension_compatibility_4 → ideal_growth_bound → place_sum_eq_residue_sum → InnerProductRingAction → ball_sum_valuation_mul_prod_le → absolute_value_valuation_bound
def absolute_value_valuation_criterion_alias : Prop := exists_ultrametric_parent_decomposition
def vanishing_bound_valuation_normalization_condition : Prop := exists_ultrametric_parent_decomposition → WittPolynomialWitness
def vanishing_bound_abs_value_estimate : Prop := place_sum_eq_residue_sum → InnerProductRingAction → finsupp_integer_weight_compatibility → absolute_value_valuation_bound → exists_ultrametric_parent_decomposition → local_valuation_property_1
def valuation_estimate : Prop := place_sum_eq_residue_sum → InnerProductRingAction → absolute_value_valuation_bound → WittPolynomialWitness → trace_valuation_lt_one_of_transport_bounds
def vanishing_bound_abs_value_hypothesis : Prop := absolute_value_valuation_hypothesis
def valuation_hypothesis_2 : Prop := absolute_value_valuation_hypothesis → coordinate_bound_le_first_of_transport_approx

structure EquivariantRadialContraction : Prop where
  valuation_compatibility_16 : exists_valuation_of_abs_nat_le_one
  poly : valuation_extension_compatibility_4
  scaled_ball_mean_le_integral : absolute_value_compatibility_7
  exists_lift_of_jacobian_ne_zero : absolute_value_compatibility
  field_valuation_condition_19 : absolute_value_valuation_compatibility_7
  valuation_group_condition : absolute_value_valuation_compatibility_6
  elimination_polynomial : comap_polynomial_nat_degree_bound
  absolute_value_compatibility_18 : comap_polynomial_eval_place_sum
  relation_of_nonmembership : ideal_growth_bound
  extend_atlas_at_index : comap_power_degree_bound
  abs_value_valuation_condition : place_sum_eq_residue_sum
  traceForm : InnerProductRingAction
  field_algebra_condition_14 : translated_coordinate_eq_neg_trace_term
  exists_homogeneous_substitution : finsupp_integer_weight_compatibility
  valuation_condition_5 : exists_frobenius_lift_with_residue_bound
  below : rooted_direction_relation
  valuation_condition_18 : exists_frame_pow_mul_mem_valuation_ring
  inertia_action_of_finite_order : SublatticeShiftAndTailConditions
  valuation_index_condition_1 : local_valuation_property_1
  finite_valuation_condition_7 : trace_valuation_lt_one_of_transport_bounds
  pole : absolute_value_valuation_hypothesis
  valued_field_condition_13 : coordinate_bound_le_first_of_transport_approx

end w_arith.ValuedFieldExtensions_5.Val

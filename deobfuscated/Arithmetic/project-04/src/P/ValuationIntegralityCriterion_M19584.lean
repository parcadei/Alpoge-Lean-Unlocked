import P.Place_M81620

noncomputable section

open Polynomial Finset Function Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace w_arith.AbsoluteValueData

def box_parametrization_principle (P : ∀ (L : Type) [Field L] (e n : ℕ) [NeZero n], SeparatedCriticalValues L e n → AbsoluteValue L ℝ → Prop) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e n : ℕ) [NeZero n] (Z : SeparatedCriticalValues L e n) (v : AbsoluteValue L ℝ),
    SublatticeShiftAndTailConditions v → (∃ t : L, 1 < v t) → P L e n Z v

def rank_one_valuation_condition : Prop := ∀ (g : ℂ[X]) (h : ℂ → ℝ≥0∞) (W : Set ℂ), 1 ≤ g.natDegree → Measurable h → MeasurableSet W →
  ∫⁻ w in W, ((g - C w).roots.map fun z => h z / ‖(derivative g).eval z‖ₑ ^ 2).sum ≤
    ∫⁻ z in (fun z => g.eval z) ⁻¹' W, h z

def field_condition_6 (k : Type) [Field k] : Prop := ∀ (g : k[X]) (T reduction_of_canonical_height_hypotheses : Finset k) (s r R : k → k), 2 ≤ g.natDegree →
  (∀ b ∈ T, g.eval b = b) → (∀ b ∈ T, r b ≠ 0 → (derivative g).eval b = 1) →
  (∀ z, R z = ∑ b ∈ T, (s b / (z - b) + r b / (z - b) ^ 2)) →
  (∀ w ∉ reduction_of_canonical_height_hypotheses, ((g - C w).roots.map fun z => R z / (derivative g).eval z ^ 2).sum = R w) → ∀ b ∈ T, s b = 0 ∧ r b = 0
def absolute_value_measure_condition_3 : Prop := field_condition_6 ℂ
def rational_exponent_condition : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], field_condition_6 k

def ValuationIntegralityCriterion : Prop := box_parametrization_principle fun L _ _ _ _ Z v => ∀ (z : L) (s : ℝ), 0 < s →
  (∀ y y', v (y - z) ≤ s → v (y' - z) ≤ s → v (Z.f.eval y - Z.f.eval y') ≤ v (y - y') * Z.expansion_of_width_one v z s) ∧
  (∀ w, v (w - Z.f.eval z) ≤ Z.rational_functions_take_values_comp_spec v z s →
    ((Z.f - C w).roots.filter fun y => v (y - z) ≤ s).card = Z.absolute_value_cutoff v z s + 1) ∧
  (∀ k, v ((taylor z Z.f).coeff (k + 1)) * s ^ k ≤ Z.expansion_of_width_one v z s) ∧
  v ((taylor z Z.f).coeff (Z.absolute_value_cutoff v z s + 1)) * s ^ Z.absolute_value_cutoff v z s = Z.expansion_of_width_one v z s ∧
  v ((derivative Z.f).eval z) = Z.expansion_of_width_one v z 0

def ArithmeticHypotheses : Prop := box_parametrization_principle fun _ _ _ _ _ Z v => (∀ i, 1 ≤ Z.expansion_of_width_one v (Z.x i) (v (Z.x i - Z.x (i + 1)))) ∧
  (∀ i, Z.expansion_of_width_one v (Z.x i) (v (Z.x i - Z.x (i + 1))) = 1 → ∀ a, v (Z.x a - Z.x i) ≤ v (Z.x i - Z.x (i + 1))) ∧
  1 ≤ ∏ t, Z.expansion_of_width_one v (Z.x t) (Z.o153732 v t) ∧
  ∀ a, v (Z.x a - Z.x 0) ≤ v (Z.x 0 - Z.x 1) * ∏ i, Z.expansion_of_width_one v (Z.x i) (v (Z.x i - Z.x (i + 1)))

def finite_frobenius_lift_radii : Prop := box_parametrization_principle fun _ _ _ n _ Z v => (1 < v Z.encard_ge_of_short_vector ∨ ∃ inv_product_pos_and_le_inv_mul_pow, Z.ProjectiveKobayashiChain v inv_product_pos_and_le_inv_mul_pow) ∧
  ∀ (b : ℕ → ZMod n) (s : ℕ → ℝ), (∀ k, 0 < s k ∧ Z.rational_functions_take_values_comp_spec v (Z.x (b (k + 1))) (s (k + 1)) = s k ∧
    v (Z.x (b (k + 1) + 1) - Z.x (b k)) ≤ s k) → (1 < v Z.encard_ge_of_short_vector → ∃ k, s k < Z.o153732 v (b k)) ∧
    ∀ inv_product_pos_and_le_inv_mul_pow, Z.ProjectiveKobayashiChain v inv_product_pos_and_le_inv_mul_pow → inv_product_pos_and_le_inv_mul_pow (b 0) ≤ s 0 → ∀ ε > 0, ∃ k, |s k - inv_product_pos_and_le_inv_mul_pow (b k)| < ε

def LaurentExponentData : Prop := box_parametrization_principle fun _ _ _ n _ Z v => ∀ inv_product_pos_and_le_inv_mul_pow, Z.ProjectiveKobayashiChain v inv_product_pos_and_le_inv_mul_pow →
  (∀ a b, v (Z.x a - Z.x b) ≤ inv_product_pos_and_le_inv_mul_pow a → inv_product_pos_and_le_inv_mul_pow b = inv_product_pos_and_le_inv_mul_pow a ∧ v (Z.x (a - 1) - Z.x (b - 1)) ≤ inv_product_pos_and_le_inv_mul_pow (a - 1)) ∧
  ∀ a₀ b₀, a₀ ≠ b₀ → v (Z.x a₀ - Z.x b₀) < inv_product_pos_and_le_inv_mul_pow a₀ → (∀ a j, inv_product_pos_and_le_inv_mul_pow a ≤ v (Z.x a - Z.c j)) ∧ ∃ m : ℕ, m ∣ n ∧ m < n ∧
    (∀ a b, v (Z.x a - Z.x b) < inv_product_pos_and_le_inv_mul_pow a ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧
    (∀ a b, a ≠ b → v (Z.x a - Z.x b) < inv_product_pos_and_le_inv_mul_pow a → v (Z.x a - Z.x b) = Z.o153732 v a) ∧
    ∀ a, v (Z.encard_ge_of_short_vector - 1) ≤ (Z.o153732 v a / inv_product_pos_and_le_inv_mul_pow a) ^ (n / m)

def Dual : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [Fintype ι] [Nonempty ι] (v : AbsoluteValue L ℝ)
  (B r : ι → L) (κ : ℝ), SublatticeShiftAndTailConditions v → Injective B → ∑ p, r p = 0 → 0 ≤ κ →
    (projective_point_field_condition v B r κ ↔ ∀ β, field_family_condition v B β → v (∑ p, r p * β p) ≤ κ)

def measure_growth_condition_1 : Prop := box_parametrization_principle fun L _ _ n _ Z v => ∀ r : ZMod n → L, ∑ a, r a = 0 → r ≠ 0 →
  ∃ M, 0 < M ∧ projective_point_field_condition v Z.x r M ∧ ∃ a s, Z.Top v r M a s

def WittPolynomialWitness : Prop := box_parametrization_principle fun L _ _ n _ Z v => ∀ (r : ZMod n → L) (M : ℝ) (a : ZMod n), 0 < M → projective_point_field_condition v Z.x r M →
  (∀ s < Z.o153732 v a, ¬ Z.Top v r M a s) ∧
  (∀ t : L, t ≠ 0 → ¬ Z.Top v r M a (v t) → ∀ᶠ s in 𝓝 (v t), ¬ Z.Top v r M a s) ∧
  ∀ s (T : Finset L), Z.Top v r M a s → ∃ z, v (z - Z.x a) = s ∧ localization_relation_of_weighted_sum_eq_zero v Z.x z = s ∧
    v (coordinate_pow_mem_of_homogeneous_system Z.x r z) * s ^ 2 = M ∧ ∀ y ∈ T, s ≤ v (z - y)

def uniform_ideal_estimate : Prop := box_parametrization_principle fun L _ e n _ Z _ => ∀ r : ZMod n → L, ∑ p, Z.push r p = 0 ∧
  (∀ w, (∀ p, w ≠ Z.B p) → coordinate_pow_mem_of_homogeneous_system Z.B (Z.push r) w =
    ((Z.f - C w).roots.map fun z => coordinate_pow_mem_of_homogeneous_system Z.x r z / (derivative Z.f).eval z ^ 2).sum) ∧
  ∀ g β, Z.Tangent_1 g β → g.degree < e → ∑ p, Z.extend_residue_family r p * Z.ext g β p = 0

def Lift : Prop := box_parametrization_principle fun _ _ _ _ _ Z v => ∀ z, (∀ p, Z.f.eval z ≠ Z.B p) →
  localization_relation_of_weighted_sum_eq_zero v Z.B (Z.f.eval z) ≤ v ((derivative Z.f).eval z) * localization_relation_of_weighted_sum_eq_zero v Z.x z ∧
  (localization_relation_of_weighted_sum_eq_zero v Z.B (Z.f.eval z) = v ((derivative Z.f).eval z) * localization_relation_of_weighted_sum_eq_zero v Z.x z →
    Z.rational_functions_take_values_comp_spec v z (localization_relation_of_weighted_sum_eq_zero v Z.x z) = localization_relation_of_weighted_sum_eq_zero v Z.B (Z.f.eval z))

def exists_function_field_with_good_reduction_bound : Prop := box_parametrization_principle fun _ _ _ _ _ Z v => ∀ r M a s', Z.SquareCornerBounds v r M → Z.Top v r M a s' →
  ∃ b s, Z.Top v r M b s ∧ Z.rational_functions_take_values_comp_spec v (Z.x b) s = s' ∧ v (Z.x (b + 1) - Z.x a) ≤ s'
def absolute_value_bound_condition_20 : Prop := box_parametrization_principle fun _ _ _ _ _ Z v => ∀ r M inv_product_pos_and_le_inv_mul_pow, Z.SquareCornerBounds v r M → Z.ProjectiveKobayashiChain v inv_product_pos_and_le_inv_mul_pow → ∀ a, ¬ Z.Top v r M a (inv_product_pos_and_le_inv_mul_pow a)
def rooted_direction_relation : Prop := box_parametrization_principle fun _ _ _ _ _ Z v => ∀ r M inv_product_pos_and_le_inv_mul_pow, Z.SquareCornerBounds v r M → Z.ProjectiveKobayashiChain v inv_product_pos_and_le_inv_mul_pow →
  (∀ a, ¬ Z.Top v r M a (inv_product_pos_and_le_inv_mul_pow a)) → ∀ a s, s < inv_product_pos_and_le_inv_mul_pow a → ¬ Z.Top v r M a s
def measure_comparison_condition : Prop := box_parametrization_principle fun _ _ _ _ _ Z v => ∀ r κ, ∑ a, r a = 0 → 0 ≤ κ → projective_point_field_condition v Z.B (Z.extend_residue_family r) κ →
  projective_point_field_condition v Z.x r κ

def absolute_value_measure_condition_1 : Prop := ∀ (L μ ν : Type) [Field L] [Fintype μ] [Fintype ν] (v : AbsoluteValue L ℝ)
  (A : Matrix μ μ L) (A' : Matrix μ ν L) (Y : Matrix μ ν L) (Y' : Matrix ν ν L), IsNonarchimedean v →
  (∀ (y : μ → L) (κ : ℝ), 0 ≤ κ → (∀ j, v (Matrix.vecMul y A j) ≤ κ) → (∀ j, v (Matrix.vecMul y A' j) ≤ κ) →
    ∀ i, v (y i) ≤ κ) → A * Y + A' * Y' = 0 → (∀ i j, v (Y i j) ≤ 1) → (∀ i j, v (Y' i j) ≤ 1) →
  ∀ (P : Matrix ν μ L) (P' : Matrix ν ν L), v (P * Y + P' * Y').det ≤ v (Matrix.fromBlocks A A' P P').det

def local_measure_condition : Prop := box_parametrization_principle fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.Tangent_1 (g i) (β i) ∧ (g i).degree < e ∧ field_family_condition v Z.B (Z.ext (g i) (β i))) →
  v (Matrix.of fun i j => (g i).eval (Z.c j)).det * v Z.encard_ge_of_short_vector ≤ v (Z.encard_ge_of_short_vector - 1) * ∏ j, Z.mab_100 v j

def global_measure_condition : Prop := box_parametrization_principle fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.Tangent_1 (g i) (β i) ∧ v ((g i).coeff (e + 1)) ≤ v Z.f.leadingCoeff ∧ field_family_condition v Z.B (Z.ext (g i) (β i))) →
  v (polynomial_family_scalar Z.f g) ≤ v (Z.encard_ge_of_short_vector - 1) * Z.bound v

def Smooth_1 : Prop := ∀ (L : Type) [Field L] [CharZero L] (e n : ℕ) [NeZero n] (Z : FiniteCoordinateOrbit L e n) (v : AbsoluteValue L ℝ)
  (g : Fin e → L[X]) (β : Fin e → ZMod n → L), SublatticeShiftAndTailConditions v → Z.quadruple_pair_condition v →
  (∀ i, Z.Tangent_1 (g i) (β i) ∧ (∀ k, v ((g i).coeff k) ≤ 1) ∧ ∀ a, v (β i a) ≤ 1) → v (polynomial_family_scalar Z.f g) ≤ v (Z.encard_ge_of_short_vector - 1)

def Count_1 : Prop := ∀ u w : Multiset ℝ, u.card = w.card → (∀ y ∈ u, 0 < y) → (∀ y ∈ w, 0 < y) →
  (∀ τ, (w.filter (· ≤ τ)).card ≤ (u.filter (· ≤ τ)).card) → u.prod ≤ w.prod ∧ (u.prod = w.prod → u = w)

def absolute_value_measure_condition_2 : Prop := box_parametrization_principle fun _ _ e n _ Z v => ∀ p ∈ residue_subset_pairs e n,
  Z.bound v * v (Z.valuation_coeff_le_of_vandermonde p.2) * Z.local_exponent_sum_sub_correction v p ≤ 1 ∧ (Z.bound v * v (Z.valuation_coeff_le_of_vandermonde p.2) * Z.local_exponent_sum_sub_correction v p = 1 → Z.ultrafilter_bounded v p.2)

def absolute_value_measure_condition : Prop := box_parametrization_principle fun _ _ e n _ Z v => ∀ q W, Z.Place_1 v q W → ∀ p ∈ residue_subset_pairs e n,
  Z.size v W p ≤ q ∨ ∃ m : ℕ, Z.measure_parameter_condition v q m ∧ ∀ a ∈ p.2, a + m ∉ p.2

def reindexed_weighted_element : Prop := box_parametrization_principle fun _ _ e n _ Z v => ∀ q W S, Z.Place_1 v q W → zmod_finset_condition e n S →
  W ^ n * v (Z.exists_aeval_compatible_specialization S) ≤ q ^ n ∧ (∀ m, Z.measure_parameter_condition v q m → W ^ n * v (Z.exists_aeval_compatible_specialization S) ≤ q ^ (n + 1)) ∧
  ∀ k, W ^ n * v (Z.exists_aeval_compatible_specialization S) * v (Z.x k) ≤ 1

def Variants_1 : Prop := box_parametrization_principle fun _ _ e n _ Z v => ∀ q W k, Z.Place_1 v q W → 1 < v (Z.x k) →
  ∃ p ∈ residue_subset_pairs e n, Z.size v W p ≤ q ^ 2

def Regular_1 : Prop := box_parametrization_principle fun _ _ e n _ Z v => ∀ q W S k, Z.Place_1 v q W → zmod_finset_condition e n S →
  (W ^ weighted_norm_mul_le e n * v (Z.exists_scaled_comparison_maps S)) ^ (weighted_norm_mul_le e n + 1) * max 1 (v (Z.x k)) ≤ q ^ (weighted_norm_mul_le e n * (weighted_norm_mul_le e n + 1))

def measure_estimate_condition_2 : Prop := ∀ (e n : ℕ) [NeZero n], 2 ≤ e → e + 3 ≤ n → ∃ S, zmod_finset_condition e n S

end w_arith.AbsoluteValueData

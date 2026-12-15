module
public import P.AnalyticLocalSection_M17281

@[expose] public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open Polynomial NumberField

def prime_mul_compare_local_sections : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R] (a b : R),
    (p : R) * compare_local_sections p a b = a ^ p + b ^ p - (a + b) ^ p

def polynomial_atlas_index_condition : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R],
    (∀ (S : Type) [CommRing S] (f : R →+* S) (a b : R), f (compare_local_sections p a b) = compare_local_sections p (f a) (f b)) ∧
    (∀ a b : R, compare_local_sections p a b = compare_local_sections p b a) ∧
    (∀ c a b : R, compare_local_sections p (c * a) (c * b) = c ^ p * compare_local_sections p a b) ∧
    (∀ r b s : R, compare_local_sections p r b + compare_local_sections p s (r + b) = compare_local_sections p s r + compare_local_sections p (s + r) b) ∧
    ∀ b d : R, (compare_local_sections p (X - C b) (C d)).natDegree ≤ p

def absolute_value_extension_condition_1 : Prop := prime_mul_compare_local_sections → polynomial_atlas_index_condition

def witt_add_mul_linear_coeff_formulas : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (x y : WittVector p R),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + compare_local_sections p (x.coeff 0) (y.coeff 0) ∧
      (x * y).coeff 1 =
        x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * x.coeff 1 * y.coeff 1

def number_field_absolute_value_condition_54 : Prop := prime_mul_compare_local_sections → witt_add_mul_linear_coeff_formulas

def witt_coordinate_polynomial_comp_formula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (b ρ : WittVector p k), ρ.coeff 0 ≠ 0 →
    witt_vector_polynomial p (b + ρ) - witt_vector_polynomial p b = C (ρ.coeff 0 ^ p) *
      (C (witt_coordinate p ρ) + (compare_local_sections p (X - 1 : k[X]) 1).comp (C (ρ.coeff 0)⁻¹ * (X - C (b.coeff 0))))

def local_absolute_value_condition : Prop := polynomial_atlas_index_condition → witt_add_mul_linear_coeff_formulas → witt_coordinate_polynomial_comp_formula

def witt_coordinate_of_power_relation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (u y y' ρ : WittVector p k)
    (m n : ℕ), u.coeff 0 ≠ 0 → ρ * u ^ m = u ^ n * y → y * y' = u →
      u.coeff 0 ^ p * witt_coordinate p ρ = ((n : k) - m) * u.coeff 1 + y'.coeff 0 ^ p * y.coeff 1

def global_absolute_value_condition_8 : Prop := witt_add_mul_linear_coeff_formulas → witt_coordinate_of_power_relation

def arithmetic_abs_condition_1 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A),
    (∀ (n : ℕ) (z : ℤ), (z : A) ∈ F.level n) ∧
    (∀ (m j : ℕ) (a : A), a ∈ F.level m → a ^ j ∈ F.level (j * m)) ∧
    ∀ (α : Type) (s : Finset α) (f : α → A) (e : α → ℕ), (∀ i ∈ s, f i ∈ F.level (e i)) →
      ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i)

def uniform_absolute_value_bound_2 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A),
    Monotone (filtered_polynomial_submodule F) ∧ (1 : A[X]) ∈ filtered_polynomial_submodule F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ filtered_polynomial_submodule F m → H ∈ filtered_polynomial_submodule F n →
        G * H ∈ filtered_polynomial_submodule F (m + n)

def filtered_polynomial_operations : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A),
    (X : A[X]) ∈ filtered_polynomial_submodule F 1 ∧
    (∀ (n : ℕ) (a : A), a ∈ F.level n → C a ∈ filtered_polynomial_submodule F n) ∧
    (∀ (n : ℕ) (G : ℤ[X]), G.natDegree ≤ n → G.map (Int.castRingHom A) ∈ filtered_polynomial_submodule F n) ∧
    (∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ filtered_polynomial_submodule F n → G.eval b ∈ F.level n) ∧
    ∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ filtered_polynomial_submodule F n →
      G /ₘ (X - C b) ∈ filtered_polynomial_submodule F n

def absolute_value_bound_28 : Prop := arithmetic_abs_condition_1 → filtered_polynomial_operations

def exists_filtered_inverse_mod_prod : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A) (α : Type)
    (s : Finset α) (b ν : α → A) (Q : A[X]) (r e e' : ℕ), s.card ≤ r → Q ∈ filtered_polynomial_submodule F e →
    (∀ i ∈ s, ν i ∈ F.level e') → (∀ i ∈ s, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ filtered_polynomial_submodule F (r * (e + e')), (∏ i ∈ s, (X - C (b i))) ∣ 1 - V * Q

def local_height_condition_4 : Prop := uniform_absolute_value_bound_2 → filtered_polynomial_operations → exists_filtered_inverse_mod_prod

def filtered_inverse_mod_power_lift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [CharP k p] [CommRing A] [Algebra k A]
    (F : AlgebraFiltration k A) (P Q V : A[X]) (c e : ℕ), V ∈ filtered_polynomial_submodule F c →
    Q ∈ filtered_polynomial_submodule F e → P ∣ 1 - V * Q →
      ∃ V' ∈ filtered_polynomial_submodule F (4 * p * (c + e)), P ^ (p + 1) ∣ 1 - V' * Q ^ (p + 1)

def global_height_condition_18 : Prop := arithmetic_abs_condition_1 → uniform_absolute_value_bound_2 → filtered_polynomial_operations → filtered_inverse_mod_power_lift

def filtration_level_bound_of_recurrence : Prop :=
  ∀ (k B : Type) [CommRing k] [CommRing B] [Algebra k B] (G : AlgebraFiltration k B) (σ : Type)
    [Fintype σ] [DecidableEq σ] (n : σ → ℕ) (χ : σ → ℕ → B) (τ : (σ → ℕ) → B) (c₀ c₁ : ℕ),
    (∀ c i, i < n c → χ c i ∈ G.level c₀) →
    (∀ (β : σ → ℕ) (c : σ), τ (β + Pi.single c (n c)) =
      -∑ i ∈ Finset.range (n c), χ c i * τ (β + Pi.single c i)) →
    (∀ β : σ → ℕ, (∀ c, β c < n c) → τ β ∈ G.level c₁) →
      ∀ β : σ → ℕ, τ β ∈ G.level (c₁ + c₀ * ∑ c, β c)

def divided_difference_filtration_and_map : Prop :=
  (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A) (L : List A)
    (G : A[X]) (n : ℕ), (∀ b ∈ L, b ∈ F.level 1) → G ∈ filtered_polynomial_submodule F n →
      divided_difference L G ∈ F.level n) ∧
  ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (L : List A) (G : A[X]),
    f (divided_difference L G) = divided_difference (L.map f) (G.map f)

def place_comparison_condition_4 : Prop := filtered_polynomial_operations → divided_difference_filtration_and_map

def residue_inv_prod_linear_factors : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    RationalResidueFunctional k R x B → ∀ L : List k, L ≠ [] → (∀ b ∈ L, b ∈ B) →
      R (L.map fun b => x - algebraMap k K b).prod⁻¹ = if L.length = 1 then 1 else 0

def residue_div_eq_divided_difference : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    RationalResidueFunctional k R x B → ∀ (L : List k) (G : k[X]), (∀ b ∈ L, b ∈ B) →
      R (aeval x G / aeval x (polynomial_of_list L)) = divided_difference L G

def absolute_value_extension_condition_27 : Prop := residue_inv_prod_linear_factors → residue_div_eq_divided_difference

def residue_div_mul_eq_divided_difference : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    RationalResidueFunctional k R x B → ∀ (L : List k) (G V Q : k[X]), (∀ b ∈ L, b ∈ B) →
      (∀ b ∈ B, Q.eval b ≠ 0) → polynomial_of_list L ∣ 1 - V * Q →
        R (aeval x G / (aeval x (polynomial_of_list L) * aeval x Q)) = divided_difference L (G * V)

def normalized_absolute_value_condition : Prop := residue_div_eq_divided_difference → residue_div_mul_eq_divided_difference

def rational_residue_affine_change : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ι : Type) (res : k → K →ₗ[k] k) (t : K),
    (∀ c, RationalResidueFunctional k (res c) t {c}) → ∀ (a : ι → k) (s : Finset ι) (b ρ : k),
      Set.InjOn a s → ρ ≠ 0 →
        RationalResidueFunctional k (ρ⁻¹ • ∑ i ∈ s, res (a i)) ((t - algebraMap k K b) / algebraMap k K ρ)
          ((fun i => (a i - b) / ρ) '' s)

def abs_polynomial_condition_card_and_one : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      finite_subset_separation_condition v a (Fintype.card ι) ∧ (IsNonarchimedean v → finite_subset_separation_condition v a 1)

def bounded_sum_of_abs_add_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L) (infinite_place_bounds_1 κ : ℝ), Function.Injective a → infinite_place_bounds_1 ≤ κ → finite_subset_separation_condition v a infinite_place_bounds_1 →
    (∀ x y : L, v y ≤ infinite_place_bounds_1 * v x → v (x + y) ≤ κ * v x) →
      ∀ i, SublatticeShiftAndTailConditions (absolute_value_quadruples v a κ) Finset.univ i

def bounded_sum_of_nonarchimedean : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a → IsNonarchimedean v →
      ∀ i, SublatticeShiftAndTailConditions (absolute_value_quadruples v a 1) Finset.univ i

def infinite_place_bound_condition : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      ∀ i, SublatticeShiftAndTailConditions (absolute_value_quadruples v a (Fintype.card ι + 1)) Finset.univ i

def indexed_coefficient_poly_map_and_level : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r : ι × ι × ι × ι → R)
      (T : Finset ι) (i j l : ι), (indexed_coefficient_poly r T i j l).map f = indexed_coefficient_poly (f ∘ r) T i j l) ∧
    (∀ (k : Type) [Field k] (a : ι → k) (T : Finset ι) (i j l l' : ι), Function.Injective a →
      i ≠ j → i ∈ T → l ≠ l' →
        (indexed_coefficient_poly (cross_ratio a) T i j l').eval (cross_ratio a (l, i, j, i)) *
          (if l' ∈ T then cross_ratio a (j, i, l, l') else cross_ratio a (l', i, l', l)) = 1) ∧
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (a : ι → k) (T : Finset ι) (i j l : ι)
      (t : K), Function.Injective a → i ≠ j → i ∈ T →
        aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
            (indexed_coefficient_poly (cross_ratio a) T i j l) =
          if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
          else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i)) ∧
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A)
      (r : ι × ι × ι × ι → A) (T : Finset ι) (i j l : ι),
      (l ∈ T → r (l, i, j, i) ∈ F.level 1) → (l ∉ T → r (j, i, l, i) ∈ F.level 1) →
        indexed_coefficient_poly r T i j l ∈ filtered_polynomial_submodule F 2

def witt_coordinate_difference_level_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (ι : Type) [Fintype ι]
    [DecidableEq ι] (Ω : Type) (F : AlgebraFiltration k (Ω → k)) (a : ι → Ω → WittVector p k)
    (K : Ω → Type) [∀ ω, Field (K ω)] [∀ ω, Algebra k (K ω)] (t H : ∀ ω, K ω)
    (res : ∀ ω, k → K ω →ₗ[k] k) (ub : Ω → k) (Q : Set (ι × ι × ι × ι)) (n : ℕ),
    (∀ ω, Function.Injective fun l => (a l ω).coeff 0) →
    (∀ ω c, RationalResidueFunctional k (res ω c) (t ω) {c}) →
    (∀ q ∈ Q, (fun ω => cross_ratio (fun l => (a l ω).coeff 0) q) ∈ F.level 1) →
    ub ∈ F.level p →
    (∀ i j, i ≠ j → (fun ω => ub ω * witt_coordinate p (a j ω - a i ω)) ∈ F.level (2 * p)) →
    (∀ T i j, AnalyticLocalSection Q T i j → ∃ G ∈ filtered_polynomial_submodule F n, ∀ ω,
      H ω * algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0) ^ (p + 1) *
          aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
              algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
            (witt_auxiliary_polynomial_1 (cross_ratio fun l => (a l ω).coeff 0) T i j) ^ (p + 1) =
        aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
            algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
          (G.map (Pi.evalRingHom (fun _ => k) ω))) →
    ∀ T i, SublatticeShiftAndTailConditions Q T i →
      (fun ω => ub ω * ∑ l ∈ T, res ω ((a l ω).coeff 0)
          (H ω * aeval (t ω) (witt_vector_polynomial p (a l ω) - witt_vector_polynomial p (a i ω)))) ∈
        F.level (n + (20 * Fintype.card ι ^ 2 + 3) * p)

def number_field_place_condition_6 : Prop :=
  polynomial_atlas_index_condition → witt_add_mul_linear_coeff_formulas → witt_coordinate_polynomial_comp_formula → arithmetic_abs_condition_1 → uniform_absolute_value_bound_2 →
    filtered_polynomial_operations → exists_filtered_inverse_mod_prod → filtered_inverse_mod_power_lift → divided_difference_filtration_and_map → residue_div_mul_eq_divided_difference →
      rational_residue_affine_change → indexed_coefficient_poly_map_and_level → witt_coordinate_difference_level_bound

def place_log_sum_nat_ratio : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (U q : ℕ), 0 < U → 0 < q →
    -(∑ v : InfinitePlace F, v.mult * Real.log (v ((U : F) / q)) +
        ∑ᶠ w : FinitePlace F, Real.log (w (1 / (U : F)))) =
      Module.finrank ℚ F * (Real.log q - 2 * Real.log U)

def place_family_condition : Prop :=
  ∀ (s x : ℝ) (R : ℕ), 0 < s → s < 1 → 0 < x → |Real.log x| ≤ R * |Real.log s| →
    ∃ e : ℤ, |e| ≤ R ∧ s ≤ x * s ^ (-e) ∧ x * s ^ (-e) ≤ 1

def exists_multiplier_with_log_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (μ : Type) [Fintype μ] (x : μ → F)
    (S : Finset (FinitePlace F)) (C₁ J : ℝ) (R n : ℕ), 0 < R → 0 < n → (∀ m, x m ≠ 0) →
    (∀ m, Height.logHeight₁ (x m) ≤ C₁ * J) →
    ∃ U : ℕ, 0 < U ∧ n ∣ U ∧
      (∀ w ∈ S, w (U : F) < 1 ∧ ∀ m, |Real.log (w (x m))| ≤ R * |Real.log (w (U : F))|) ∧
      (∀ v : InfinitePlace F, 1 < v (U : F) ∧
        ∀ m, |Real.log (v (x m))| ≤ R * Real.log (v (U : F))) ∧
      Real.log U ≤ 2 * Fintype.card μ * C₁ * J / R +
        ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + Real.log n + Real.log 3

def exists_nat_pow_approx_and_exp_bound : Prop :=
  ∀ (k : ℕ) (lam δ J : ℝ), 0 < k → 0 < δ → 0 ≤ J → Real.exp (δ * J) ≤ lam →
    ∃ q : ℕ, 1 ≤ q ∧ lam ≤ (q : ℝ) ^ (2 * k) ∧ (q : ℝ) ^ (2 * k) ≤ 4 ^ k * lam ∧
      δ * J / (2 * k) ≤ Real.log q ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → Real.exp (C₀ * J) ≤ (q : ℝ) ^ ⌈2 * k * C₀ / δ⌉₊

def exists_nat_pow_sandwich_exp : Prop :=
  ∀ (k : ℕ) (δ J : ℝ), 0 < k → 4 * k * Real.log 2 ≤ δ * J →
    ∃ q : ℕ, 2 ≤ q ∧ Real.exp (δ * J / (4 * k)) ≤ q ∧ (q : ℝ) ^ (2 * k) ≤ Real.exp (δ * J) ∧
      Real.exp (δ * J) ≤ (q : ℝ) ^ (4 * k)

def exists_nat_between_exponential_bounds : Prop := exists_nat_pow_approx_and_exp_bound ∧ exists_nat_pow_sandwich_exp

end w_arith.scalar_extension_condition_1.FramePoleData

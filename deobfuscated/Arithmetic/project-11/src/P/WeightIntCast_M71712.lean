import P.MemCoordinateFiberIff_M28350
import P.TotalDegreePderivLeOfLeSucc_M02608
import P.PowMemComplexity_M08066

noncomputable section

namespace ExplicitBounds_1.multivariate_polynomial_hypothesis_3

open MvPolynomial MultivariatePolynomial_2

def pair_cost_le_of_minimal {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → IntegralPolynomialModel.polynomial_coordinate_ring R s
    m) (M' : R)
    (N : ℕ) (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m) : IntegralPolynomialModel.polynomial_coordinate_ring R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem exists_matrix_of_nearby_degrees {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s H) {M M' : R} {g : ℕ} (h_loc_10984 : M * M' = 1) (hM : M ∈ Φ.space
        g)
    (hM' : M' ∈ Φ.space g) (N d B : ℕ) (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) :
    ∃ U ∈ Φ.space (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨M' ^ k, Φ.mono (by gcongr; omega) (pow_mem_growth_filtration Φ hM' k), by rw [pow_add, mul_comm]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨M ^ k, Φ.mono (by gcongr; omega) (pow_mem_growth_filtration Φ hM k), ?_⟩
    rw [pow_add, mul_left_comm, ← mul_pow, h_loc_10984, one_pow, mul_one]

private theorem constant_pow_weight_eq_finsupp_prod {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, smul_eq_mul, ← map_pow,
    ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

private theorem weight_int_cast {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem relation_coeff_eq_prime_power_mul (p : ℕ) {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (IntegralPolynomialModel.relation_coefficient p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [IntegralPolynomialModel.relation_coefficient, mul_ite]

private theorem weighted_degree_difference_formula (p : ℕ) {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) *
        ((α * ((v.2 : ℕ) + 1) - relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b : ℤ) -
        ∑ i, (relative_degree_index g i₀ i : ℤ) * (Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b : ℤ) := by
  simp only [weight_int_cast, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∑ i, (relative_degree_index g i₀ i : ℤ) * ((b v : ℤ) * (IntegralPolynomialModel.relation_coefficient p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (relative_degree_index g i₀ i : ℤ) * (IntegralPolynomialModel.relation_coefficient p i v : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, relation_coeff_eq_prime_power_mul p (fun i => (relative_degree_index g i₀ i : ℤ)) v]
  simp only [IntegralPolynomialModel.prime_local_pole_data]
  push_cast
  ring

private theorem graded_vanishing_matrix_bound {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        IntegralPolynomialModel.polynomial_coordinate_ring R s m) (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m)
    (h_loc_10984 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, filtered_coordinate_coefficients p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h_loc_20222 : ∀ b ∈ Q.support, admissible_bidegree p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) (α : ℕ)
    (hα : α ≥ 8 * g) :
    filtered_coordinate_coefficients p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (relative_degree_index g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m))
      (pair_cost_le_of_minimal i₀ η M' (l * p ^ m) Q) := by
  set Ψ := coordinate_ring_filtration p K Φ m g α i₀
  let φ : Fin s × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring R s m := fun v => if v.1 = i₀ then η v.2 else X v
  let submodule_dimension_bound_of_span : Fin s × Fin m → ℤ := fun v =>
    (α * ((v.2 : ℕ) + 1) - relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
  have h_loc_8305 : ∀ v, C (M' ^ IntegralPolynomialModel.relation_coefficient p i₀ v) * φ v ∈ Ψ.F (submodule_dimension_bound_of_span v) := by
    intro v
    by_cases wed_100 : v.1 = i₀
    · have h := (mem_coordinate_fiber_iff Φ m g α i₀ _ _).mpr (hη α hα v.2)
      simp only [φ, submodule_dimension_bound_of_span, IntegralPolynomialModel.relation_coefficient, relative_degree_index, wed_100]
      exact_mod_cast h
    · simpa [φ, submodule_dimension_bound_of_span, IntegralPolynomialModel.relation_coefficient, wed_100] using relative_generator_mem_filtration Φ m g α i₀ v
  rw [← mem_coordinate_fiber_iff Φ m, pair_cost_le_of_minimal, Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨h_loc_17574, hwt, -⟩ := h_loc_20222 b hb
  obtain ⟨U, hU, h_loc_9715⟩ := exists_matrix_of_nearby_degrees Φ h_loc_10984 hM hM' (l * p ^ m)
    (Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i₀) b) (c * p ^ m)
        (by zify; linarith [(abs_le.mp (h_loc_17574 i₀)).1])
    (by zify; linarith [(abs_le.mp (h_loc_17574 i₀)).2])
  have heq : C (M' ^ (l * p ^ m)) * aeval φ (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U * b.prod
          fun v e => (C (M' ^ IntegralPolynomialModel.relation_coefficient p i₀ v) * φ v) ^ e := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul,
      ← constant_pow_weight_eq_finsupp_prod (τ := Fin s × Fin m) (IntegralPolynomialModel.relation_coefficient p i₀) M' b, h_loc_9715, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) * submodule_dimension_bound_of_span v ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (relative_degree_index g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [weighted_degree_difference_formula p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b : ℤ) ≤ α * w₀ := by gcongr
    have h2 : ∑ i, (relative_degree_index g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (relative_degree_index g i₀ i : ℤ) * (Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h_loc_17574 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact relative_degree_filtration_monotone Φ m g α i₀ hle <| Ψ.mul (Ψ.mul
    (coordinate_mem_filtration Φ m g α i₀ D _ (hD b)) (coordinate_mem_filtration Φ m g α i₀ _ U hU))
    (prod_pow_mem_filtration Ψ b.support _ _ fun v _ => pow_mem_complexity Ψ (h_loc_8305 v) (b v))

theorem coordinate_ring_inverse_bound {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        IntegralPolynomialModel.polynomial_coordinate_ring R s m) (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m)
    (h_loc_10984 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, filtered_coordinate_coefficients p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h_loc_20222 : ∀ b ∈ Q.support, admissible_bidegree p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    weighted_polynomial_relation_1 (IntegralPolynomialModel.prime_local_pole_data p) w₀ (pair_cost_le_of_minimal i₀ η M' (l * p ^ m) Q) ∧
      ∀ y ≥ c, ∀ b, admissible_bidegree p l y w₀ b →
        (pair_cost_le_of_minimal i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.space (D + 25 * g * s * y * p ^ m) := by
  have key := graded_vanishing_matrix_bound Φ i₀ η Q h_loc_10984 hM hM' hη h_loc_20222 hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    set Z : ℤ := (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (relative_degree_index g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (relative_degree_index g i₀ i : ℤ) * (Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b : ℤ)
    refine (MvPolynomial.mem_support_iff.mp hb) ((key (8 * g + Z.toNat + 1) (by omega) b).1 ?_)
    have int_109 : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b : ℤ) := by omega
    have height_bound_prod : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b : ℤ) :=
            by gcongr
    simp only [multiindex_coefficient_1]
    push_cast at height_bound_prod ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨h_loc_17574, -, exists_norm_reduction⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have h_mem_2362 : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (relative_degree_index g i₀ i : ℤ) * (Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b : ℤ) ≤
        ∑ i, (relative_degree_index g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) =
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr : (relative_degree_index g i₀ i : ℤ) ≤ 8 * g := by
        unfold relative_degree_index; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (h_loc_17574 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b : ℤ)
          -
        ((l : ℤ) - c) * (p : ℤ) ^ m ≤ (y + c) * (p : ℤ) ^ m by linarith)
        (show (0 : ℤ) ≤ relative_degree_index g i₀ i by positivity)
      have h2 := mul_le_mul_of_nonneg_right hr
        (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b + y * (p : ℤ) ^ m :=
        by exact_mod_cast exists_norm_reduction
    have e1 := mul_le_mul_of_nonneg_left
      (show (w₀ : ℤ) - Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) := by gcongr
    have spe_100 : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤
        s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by gcongr
    have finite_prime_condition_of_max_valuation_diff : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [multiindex_coefficient_1]
    push_cast at hsum ⊢
    linarith

end ExplicitBounds_1.multivariate_polynomial_hypothesis_3

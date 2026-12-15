module
public import P.AuxiliaryCondition_M10469
public import P.ValuationNatCastEqPow_M74685
public import P.ValuationAddNotLeOfNotLe_M26556
public import P.MapCoeffProdLinearFactors_M03736

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core

section Val
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem le_of_mul_le_mul_right_2 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := by
  have := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at this

theorem zpow_antitone_of_le_one {u : Γ} (hu0 : u ≠ 0) (hu1 : u ≤ 1) {m n : ℤ} (h : m ≤ n) :
    u ^ n ≤ u ^ m := by
  have hk : n = m + ((n - m).toNat : ℤ) := by omega
  rw [hk, zpow_add₀ hu0, zpow_natCast]
  calc u ^ m * u ^ (n - m).toNat ≤ u ^ m * 1 := mul_le_mul' le_rfl (pow_le_one' hu1 _)
    _ = u ^ m := mul_one _

theorem zpow_lt_of_lt_one {u : Γ} (hu0 : u ≠ 0) (hu1 : u < 1) {m n : ℤ} (h : m < n) :
    u ^ n < u ^ m := by
  have hk : n = (m + 1) + ((n - m - 1).toNat : ℤ) := by omega
  have h1 : u ^ n ≤ u ^ (m + 1) := zpow_antitone_of_le_one hu0 hu1.le (by omega)
  refine lt_of_le_of_lt h1 ?_
  rw [zpow_add₀ hu0, zpow_one]
  by_contra hc
  push_neg at hc
  have : (1 : Γ) * u ^ m ≤ u * u ^ m := by rw [mul_comm u]; simpa using hc
  exact absurd (le_of_mul_le_mul_right_2 (zpow_ne_zero m hu0) this) (not_le.2 hu1)

theorem valuation_add_eq_left_of_lt {R : Type*} [Ring R] (v : Valuation R Γ) {x y : R} (h : v y < v x) :
    v (x + y) = v x := by
  apply le_antisymm (v.map_add_le le_rfl h.le)
  by_contra hc
  push_neg at hc
  have : v x ≤ max (v (x + y)) (v y) := by
    have e : x = x + y - y := by abel
    calc v x = v (x + y - y) := by rw [← e]
      _ ≤ max (v (x + y)) (v y) := v.map_sub _ _
  rcases le_max_iff.1 this with h' | h'
  · exact absurd h' (not_le.2 hc)
  · exact absurd h' (not_le.2 h)
end Val

variable {L : Type} [Field L] [NumberField L]

theorem valuation_over_ne_zero {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)

theorem valuation_norm_prime_lt_one {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) < 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) q]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 hq.2

theorem domain_condition_iff_valuation_le {w : IntegralFieldRealization L} {q : ℕ} {N : ℤ} {y : L} : domain_vector_condition w q N y ↔ w.valuation L y ≤ w.valuation L (q : L) ^ N := by
  unfold domain_vector_condition
  rw [map_zpow₀]

theorem domain_vector_condition.mul {w : IntegralFieldRealization L} {q : ℕ} {N M : ℤ} {x y : L} (hq : Over w q) (hx : domain_vector_condition w q N x) (hy : domain_vector_condition w q M y) :
    domain_vector_condition w q (N + M) (x * y) := by
  rw [domain_condition_iff_valuation_le] at *
  rw [map_mul, zpow_add₀ (valuation_over_ne_zero hq)]
  exact mul_le_mul' hx hy

theorem domain_vector_condition.add {w : IntegralFieldRealization L} {q : ℕ} {N : ℤ} {x y : L} (hx : domain_vector_condition w q N x) (hy : domain_vector_condition w q N y) :
    domain_vector_condition w q N (x + y) := by
  rw [domain_condition_iff_valuation_le] at *
  exact (w.valuation L).map_add_le hx hy

theorem domain_vector_condition.exi_106 {w : IntegralFieldRealization L} {q : ℕ} {N : ℤ} {x : L} (hx : domain_vector_condition w q N x) : domain_vector_condition w q N (-x) := by
  rw [domain_condition_iff_valuation_le] at *
  rwa [Valuation.map_neg]

theorem domain_vector_condition.fg_adjoin_and_is_transcendence_basis {w : IntegralFieldRealization L} {q : ℕ} {N : ℤ} {x y : L} (hx : domain_vector_condition w q N x) (hy : domain_vector_condition w q N y) :
    domain_vector_condition w q N (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.exi_106

theorem domain_vector_condition.mono {w : IntegralFieldRealization L} {q : ℕ} {N M : ℤ} {x : L} (hq : Over w q) (h : M ≤ N) (hx : domain_vector_condition w q N x) :
    domain_vector_condition w q M x := by
  rw [domain_condition_iff_valuation_le] at *
  exact hx.trans (zpow_antitone_of_le_one (valuation_over_ne_zero hq) (valuation_norm_prime_lt_one hq).le h)

theorem domain_vector_condition.pol_100 {w : IntegralFieldRealization L} {q : ℕ} {N : ℤ} {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, domain_vector_condition w q N (f i)) :
    domain_vector_condition w q N (∑ i ∈ s, f i) := by
  rw [domain_condition_iff_valuation_le]
  exact (w.valuation L).map_sum_le fun i hi => domain_condition_iff_valuation_le.1 (h i hi)

theorem domain_vector_zero {w : IntegralFieldRealization L} {q : ℕ} (N : ℤ) : domain_vector_condition w q N 0 := by
  rw [domain_condition_iff_valuation_le, Valuation.map_zero]
  exact zero_le'

theorem domain_zero_iff_valuation_le_one {w : IntegralFieldRealization L} {q : ℕ} {y : L} : domain_vector_condition w q 0 y ↔ w.valuation L y ≤ 1 := by
  rw [domain_condition_iff_valuation_le, zpow_zero]

theorem domain_vector_condition.map {w : IntegralFieldRealization L} {q : ℕ} {N : ℤ} {γ : L ≃ₐ[ℚ] L} (hγ : weighted_witt_matrix_condition w γ) {y : L} :
    domain_vector_condition w q N (γ y) ↔ domain_vector_condition w q N y := by
  rw [domain_condition_iff_valuation_le, domain_condition_iff_valuation_le, hγ]

theorem valuation_add_eq_of_domain_vector {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {M N : ℤ} (hMN : M < N) {x y : L}
    (hx : w.valuation L (q : L) ^ M ≤ w.valuation L x) (hy : domain_vector_condition w q N y) :
    w.valuation L (x + y) = w.valuation L x :=
  valuation_add_eq_left_of_lt _ ((domain_condition_iff_valuation_le.1 hy).trans_lt
    ((zpow_lt_of_lt_one (valuation_over_ne_zero hq) (valuation_norm_prime_lt_one hq) hMN).trans_le hx))

theorem valuation_le_pow_floor_order {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    w.valuation L y ≤ w.valuation L (q : L) ^ ⌊exists_invariant_of_bounded_degree w q y⌋ := by
  set u := w.valuation L (q : L)
  have hu0 : u ≠ 0 := valuation_over_ne_zero hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have exh_100 : WithZero.log u < 0 := by
    have := valuation_norm_prime_lt_one hq
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 this
  have h_loc_12810 : (0 : ℝ) < (valuation_pow_degree_le_of_total_degree_le w (q : L) : ℝ) := by
    unfold valuation_pow_degree_le_of_total_degree_le
    exact_mod_cast neg_pos.2 exh_100
  have hfl : (⌊exists_invariant_of_bounded_degree w q y⌋ : ℝ) * (valuation_pow_degree_le_of_total_degree_le w (q : L) : ℝ) ≤ (valuation_pow_degree_le_of_total_degree_le w y : ℝ) := by
    have := Int.floor_le (exists_invariant_of_bounded_degree w q y)
    unfold exists_invariant_of_bounded_degree at this
    exact (le_div_iff₀ h_loc_12810).1 this
  have hint : ⌊exists_invariant_of_bounded_degree w q y⌋ * valuation_pow_degree_le_of_total_degree_le w (q : L) ≤ valuation_pow_degree_le_of_total_degree_le w y := by exact_mod_cast hfl
  unfold valuation_pow_degree_le_of_total_degree_le at hint
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul]
  have h2 : ⌊exists_invariant_of_bounded_degree w q y⌋ * -(WithZero.log u) ≤ -(WithZero.log (w.valuation L y)) := hint
  linarith

theorem aeval_rat_alg_equiv (γ : L ≃ₐ[ℚ] L) (x : L) (P : ℚ[X]) : aeval (γ x) P = γ (aeval x P) := by
  simpa using Polynomial.aeval_algHom_apply (γ : L →ₐ[ℚ] L) x P

theorem automorphism_div_rat (γ : L ≃ₐ[ℚ] L) (x : L) (D : ℚ) : γ (x / (D : L)) = γ x / (D : L) := by
  rw [map_div₀, map_ratCast]

theorem exists_automorphism_root_index {ι : Type} [Fintype ι] (P : ℚ[X]) (ρ : ι → L)
    (hP : P.map (algebraMap ℚ L) = ∏ i, (X - C (ρ i))) (γ : L ≃ₐ[ℚ] L) (i : ι) : ∃ j, γ (ρ i) = ρ j := by
  have h0 : ∀ x : L, aeval x P = ∏ j, (x - ρ j) := by
    intro x
    rw [aeval_def, ← eval_map, hP, eval_prod]
    simp
  have hz : aeval (γ (ρ i)) P = 0 := by
    rw [aeval_rat_alg_equiv, h0 (ρ i), Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), map_zero]
  rw [h0] at hz
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hz
  exact ⟨j, sub_eq_zero.1 hj⟩

section WeightFiltrationSplitting
variable {η ζ A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] {𝒞 : PolynomialListBounds ℚ η ζ}
  (S : 𝒞.WeightFiltrationSplitting (algebraMap ℚ L) A E)

def PolynomialListBounds.WeightFiltrationSplitting.filtration_of_element (a₀ : A) : EquivariantFiltrationFamily L A :=
  ⟨S.Θ, S.inj.1, fun γ a => exists_automorphism_root_index _ _ S.weighted_monomial_mem.1 γ a, a₀⟩

def PolynomialListBounds.WeightFiltrationSplitting.equivariant_filtration_at (i : ζ) (σ₀ : E i) : EquivariantFiltrationFamily L (E i) :=
  ⟨S.ρ i, S.inj.2 i, fun γ σ => exists_automorphism_root_index _ _ (S.weighted_monomial_mem.2 i) γ σ, σ₀⟩

theorem PolynomialListBounds.WeightFiltrationSplitting.specialization_eq_aeval (i : ζ) (a : A) : S.ρ i (S.s i a) = aeval (S.Θ a) (𝒞.exists_rational_intertwiner_of_weight_vanishing i) := by
  rw [← S.exists_rational_intertwiner_of_weight_vanishing i a, aeval_def]

theorem PolynomialListBounds.WeightFiltrationSplitting.equivariant_section_coordinate {γ : L ≃ₐ[ℚ] L} {a₀ a : A} (h : γ (S.Θ a₀) = S.Θ a) (i : ζ) :
    S.ρ i (S.s i a) = γ (S.ρ i (S.s i a₀)) := by
  rw [S.specialization_eq_aeval, S.specialization_eq_aeval, ← h, aeval_rat_alg_equiv]

theorem PolynomialListBounds.WeightFiltrationSplitting.square_corner_bounds_restrict {w : IntegralFieldRealization L} {a₀ a : A} (h : (S.filtration_of_element a₀).SquareCornerBounds w a) (i : ζ) :
    (S.equivariant_filtration_at i (S.s i a₀)).SquareCornerBounds w (S.s i a) := by
  obtain ⟨γ, hγ, hΘ⟩ := h
  exact ⟨γ, hγ, (S.equivariant_section_coordinate hΘ i).symm⟩
end WeightFiltrationSplitting

theorem valuation_mul_le_one_of_relation (w : IntegralFieldRealization L) {E X c d : L} (hc : c ≠ 0) (h : X * c = d)
    (hle : w.valuation L E * w.valuation L d ≤ w.valuation L c) : w.valuation L (E * X) ≤ 1 := by
  have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  apply le_of_mul_le_mul_right_2 hc0
  rw [one_mul, ← map_mul, mul_assoc, h, map_mul]
  exact hle

theorem valuation_sum_le_of_le (w : IntegralFieldRealization L) {κ : Type*} (s : Finset κ) (f : κ → L) (u : WithZero (Multiplicative ℤ))
    (K : ℤ) (h : ∀ i ∈ s, u ^ K ≤ w.valuation L (f i)) : u ^ (K * s.card) ≤ w.valuation L (∏ i ∈ s, f i) := by
  rw [map_prod, zpow_mul, zpow_natCast, ← Finset.prod_const]
  exact Finset.prod_le_prod' h

theorem domain_vector_condition.series_bound_pow_sub_one {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {N : ℤ} {x : L} (hx : domain_vector_condition w q 0 x) (h : domain_vector_condition w q N (x - 1))
    (k : ℕ) : domain_vector_condition w q N (x ^ k - 1) := by
  rw [← geom_sum_mul, mul_comm]
  have hs : domain_vector_condition w q 0 (∑ i ∈ Finset.range k, x ^ i) := by
    apply domain_vector_condition.pol_100
    intro i _
    rw [domain_zero_iff_valuation_le_one] at *
    rw [map_pow]
    exact pow_le_one' hx i
  simpa using h.mul hq hs

theorem le_floor_order_of_domain_vector {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {N : ℤ} {y : L} (hy : y ≠ 0) (h : domain_vector_condition w q N y) :
    N ≤ ⌊exists_invariant_of_bounded_degree w q y⌋ := by
  rw [domain_condition_iff_valuation_le] at h
  have hu0 : w.valuation L (q : L) ≠ 0 := valuation_over_ne_zero hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have exh_100 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 (valuation_norm_prime_lt_one hq)
  have h_loc_12810 : (0 : ℝ) < (valuation_pow_degree_le_of_total_degree_le w (q : L) : ℝ) := by
    unfold valuation_pow_degree_le_of_total_degree_le
    exact_mod_cast neg_pos.2 exh_100
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul] at h
  have hint : N * valuation_pow_degree_le_of_total_degree_le w (q : L) ≤ valuation_pow_degree_le_of_total_degree_le w y := by
    unfold valuation_pow_degree_le_of_total_degree_le
    linarith
  apply Int.le_floor.2
  unfold exists_invariant_of_bounded_degree
  rw [le_div_iff₀ h_loc_12810]
  exact_mod_cast hint

theorem RootEnumerationCertificate.integral_weight_estimate {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : RootEnumerationCertificate L η ζ A E) (w : IntegralFieldRealization L)
    (h_loc_3150 : ∀ i σ, w.valuation L (T.exists_rational_intertwiner_of_weight_vanishing i σ) ≤ 1) (h_le_3187 : ∀ i σ, w.valuation L (T.ep' i σ) ≤ 1)
    (hz : ∀ i σ, w.valuation L (T.ep' i σ * T.z i σ) ≤ 1) (h_loc_7969 : ∀ j a, w.valuation L (T.analytic_jet_coordinates j a) ≤ 1)
    (h_loc_21909 : w.valuation L T.integral_field_realization_norm_of_coords ≤ 1) : ∀ t ∈ T.filtered_piece_le_homogeneous_image, w.valuation L t ≤ 1 := by
  have h_loc_4064 : ∀ (i : ζ) (c : E i → L), (∀ σ, w.valuation L (c σ) ≤ 1) →
      ∀ k, w.valuation L ((T.polynomial_growth_and_local_extension i c).coeff k) ≤ 1 := by
    intro i c hc k
    unfold RootEnumerationCertificate.polynomial_growth_and_local_extension
    rw [finset_sum_coeff]
    apply (w.valuation L).map_sum_le
    intro σ _
    rw [coeff_C_mul, map_mul]
    exact mul_le_one' (hc σ) (valuation_prod_linear_coeff_le_one (w.valuation L) _ _ (fun σ' => h_loc_3150 i σ') k)
  rintro t (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, -, rfl⟩)
  · exact h_loc_21909
  · exact valuation_prod_linear_coeff_le_one (w.valuation L) _ _ (h_loc_3150 i) k
  · exact h_loc_4064 i _ (h_le_3187 i) k
  · exact h_loc_4064 i _ (fun σ => by simpa using hz i σ) k
  · exact valuation_prod_linear_coeff_le_one (w.valuation L) _ _ (h_loc_7969 j) k
  · apply (w.valuation L).map_sum_le
    intro a _
    rw [map_prod]
    exact Finset.prod_le_one' (fun j _ => by rw [map_pow]; exact pow_le_one' (h_loc_7969 j a) _)

theorem log_height_rat_int (z : ℤ) : Height.logHeight₁ (z : ℚ) = derivation_finset_prod z := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max, derivation_finset_prod]
  simp [max_comm]

theorem logHeight₁_natCast {M : ℕ} (hM : 0 < M) : Height.logHeight₁ (M : ℚ) = Real.log M := by
  have := log_height_rat_int (M : ℤ)
  rw [Int.cast_natCast] at this
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [this, derivation_finset_prod, Int.cast_natCast, Nat.abs_cast, max_eq_right h1]

theorem log_height_coeff_le {a : ℚ[X]} {h : ℝ} (ha : HeightAxioms a h) (k : ℕ) :
    Height.logHeight₁ (a.coeff k) ≤ 2 * h := by
  obtain ⟨M, hM, h_le_2254, hz⟩ := ha
  obtain ⟨z, integral_linear_independence, mul_map_div_of_fixed⟩ := hz k
  rw [integral_linear_independence, div_eq_mul_inv]
  calc Height.logHeight₁ ((z : ℚ) * (M : ℚ)⁻¹)
      ≤ Height.logHeight₁ (z : ℚ) + Height.logHeight₁ ((M : ℚ)⁻¹) := Height.logHeight₁_mul_le _ _
    _ = derivation_finset_prod z + Real.log M := by rw [Height.logHeight₁_inv, log_height_rat_int, logHeight₁_natCast hM]
    _ ≤ 2 * h := by linarith

def ideal_component_at_place (s : Finset ℕ) (n : ℕ → ℤ) : ℚ := ∏ q ∈ s, (q : ℚ) ^ n q

theorem prime_power_product_ne_zero {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) : ideal_component_at_place s n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q hq => zpow_ne_zero _ (Nat.cast_ne_zero.2 (hs q hq))

theorem padic_val_prime_product {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (n : ℕ → ℤ) {p : ℕ} (hp : p ∈ s) :
    padicValRat p (ideal_component_at_place s n) = n p := by
  haveI : Fact p.Prime := ⟨hs p hp⟩
  have key : ∀ t ⊆ s, padicValRat p (∏ q ∈ t, (q : ℚ) ^ n q) = ∑ q ∈ t, if q = p then n q else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have polynomial_criterion_of_level_bounds : t ⊆ s := (Finset.subset_insert _ _).trans ht
      have is_unit_of_invertible_change : a ∈ s := ht (Finset.mem_insert_self _ _)
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hs a is_unit_of_invertible_change).ne_zero
      have hz : padicValRat p ((a : ℚ) ^ n a) = n a * padicValRat p a := by
        obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
        · rw [hm, zpow_natCast, padicValRat.pow _]
        · rw [hm, zpow_neg, zpow_natCast, padicValRat.inv, padicValRat.pow _]
          ring
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValRat.mul (zpow_ne_zero _ ha0)
          (show (∏ q ∈ t, (q : ℚ) ^ n q) ≠ 0 from prime_power_product_ne_zero (fun q hq => (hs q (polynomial_criterion_of_level_bounds hq)).ne_zero) n),
        hz, ih polynomial_criterion_of_level_bounds]
      congr 1
      by_cases hap : a = p
      · rw [if_pos hap, hap, padicValRat.self (hs p hp).one_lt, mul_one]
      · haveI : Fact a.Prime := ⟨hs a is_unit_of_invertible_change⟩
        rw [if_neg hap, padicValRat.of_nat, padicValNat_primes (Ne.symm hap)]
        simp
  rw [ideal_component_at_place, key s le_rfl, Finset.sum_ite_eq' s p n, if_pos hp]

theorem log_height_prime_sum_le {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) :
    Height.logHeight₁ (ideal_component_at_place s n) ≤ ∑ q ∈ s, (|n q| : ℝ) * Real.log q := by
  unfold ideal_component_at_place
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ten_101 : Height.logHeight₁ ((a : ℚ) ^ n a) = (|n a| : ℝ) * Real.log a := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (hs a (Finset.mem_insert_self _ _))
      obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
      · rw [hm, zpow_natCast, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
      · rw [hm, zpow_neg, zpow_natCast, Height.logHeight₁_inv, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
    calc Height.logHeight₁ ((a : ℚ) ^ n a * ∏ q ∈ t, (q : ℚ) ^ n q)
        ≤ Height.logHeight₁ ((a : ℚ) ^ n a) + Height.logHeight₁ (∏ q ∈ t, (q : ℚ) ^ n q) :=
          Height.logHeight₁_mul_le _ _
      _ ≤ _ := by
          rw [ten_101]
          exact add_le_add le_rfl (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))

def quartic_degree_height_bound (δ B : ℕ) : ℕ := (δ + 1) ^ 4 + 1 + δ ^ 2 * (2 * B + 1)

def residue_degree_bound_2 (δ B : ℕ) : ℕ := δ * quartic_degree_height_bound δ B + 2 * B + δ + 2

def degree_iteration_bound (δ k₁ : ℕ) : ℕ := 32 * (δ + 1) ^ 5 * (k₁ + 2)

theorem dedekind_parameter_bound_1 (δ B : ℕ) : residue_degree_bound_2 δ B + 4 * δ * B ≤ 8 * (δ + 1) ^ 5 * (B + 1) := by
  unfold residue_degree_bound_2 quartic_degree_height_bound
  have h1 : δ * (δ + 1) ^ 4 ≤ (δ + 1) ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_succ δ) |>.trans_eq' (Nat.mul_comm _ _)
  have h2 : δ ^ 3 ≤ (δ + 1) ^ 5 :=
    (Nat.pow_le_pow_left (Nat.le_succ δ) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos δ) (by norm_num))
  have h3 : δ ≤ (δ + 1) ^ 5 :=
    (Nat.le_succ δ).trans (by simpa using Nat.pow_le_pow_right (Nat.succ_pos δ) (show 1 ≤ 5 by norm_num))
  have h4 : 1 ≤ (δ + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos δ)
  have h5 : δ ^ 3 * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h2
  have abv_100 : δ * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h3
  have h7 : B ≤ (δ + 1) ^ 5 * B := by nlinarith
  nlinarith

section multivariate_polynomial_bound_condition
variable [IsGalois ℚ L]

def filtered_polynomial_subgroup_2 {ι : Type} [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (w : IntegralFieldRealization L) (q : ℕ) : AddSubgroup ℚ[X] where
  carrier := {a | a.degree < Fintype.card ι ∧ ∀ i, domain_vector_condition w q 0 (aeval (Φ.ρ i) a)}
  zero_mem' := by
    refine ⟨by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun i => ?_⟩
    rw [map_zero]
    exact domain_vector_zero 0
  add_mem' := by
    intro a b ha hb
    exact ⟨(degree_add_le _ _).trans_lt (max_lt ha.1 hb.1), fun i => by rw [map_add]; exact (ha.2 i).add (hb.2 i)⟩
  neg_mem' := by
    intro a ha
    exact ⟨by rw [degree_neg]; exact ha.1, fun i => by rw [map_neg]; exact (ha.2 i).exi_106⟩

def filtration_coordinate_hom {ι : Type} [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (w : IntegralFieldRealization L) (q : ℕ) (σ σ' : ι) : filtered_polynomial_subgroup_2 Φ w q →+ L where
  toFun g := aeval (Φ.ρ σ) (g : ℚ[X]) - aeval (Φ.ρ σ') (g : ℚ[X])
  map_zero' := by simp
  map_add' x y := by simp only [AddSubgroup.coe_add, map_add]; ring

theorem domain_vector_prime_pow {w : IntegralFieldRealization L} {q : ℕ} (B : ℕ) : domain_vector_condition w q (B : ℤ) ((q : L) ^ B) := by
  rw [domain_condition_iff_valuation_le, map_pow, zpow_natCast]

theorem galois_filtration_bound (h_loc_3615 : dedekind_norm_bound) (h_lt_879 : admissible_sequence_family) {ι : Type} [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (w : IntegralFieldRealization L)
    (q B C : ℕ) (hq : Over w q) (hB : Φ.has_normalized_inverse_data w q B)
    (hC : C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, preserves_valuation_subring w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, domain_vector_condition w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i j, i ≠ j → ¬ domain_vector_condition w q ((C + 1 + Fintype.card ι ^ 2 * (2 * B + 1) : ℕ) : ℤ)
        (aeval (Φ.ρ i) a - aeval (Φ.ρ j) a)) ∧
      ∀ i, i ≠ Φ.i₀ →
        w.valuation L (q : L) ^ (C : ℤ) ≤ w.valuation L (aeval (Φ.ρ Φ.i₀) a - aeval (Φ.ρ i) a) := by
  classical
  obtain ⟨a₀, h_arg_6967, h_arg_11121, h_arg_12219⟩ := h_loc_3615 L ι Φ w q C hq hC
  have hu0 : w.valuation L (q : L) ≠ 0 := valuation_over_ne_zero hq
  have hu1 : w.valuation L (q : L) < 1 := valuation_norm_prime_lt_one hq
  let P := {p : ι × ι // p.1 ≠ p.2}
  let e := Fintype.equivFin P
  let f : Fin (Fintype.card P) → filtered_polynomial_subgroup_2 Φ w q →+ L := fun j => filtration_coordinate_hom Φ w q (e.symm j).1.1 (e.symm j).1.2
  have hf : ∀ (j : Fin (Fintype.card P)) (g : filtered_polynomial_subgroup_2 Φ w q),
      f j g = aeval (Φ.ρ (e.symm j).1.1) (g : ℚ[X]) - aeval (Φ.ρ (e.symm j).1.2) (g : ℚ[X]) := fun _ _ => rfl
  have eq_zero_of_rat_mul_integral : ∀ j g, domain_vector_condition w q 0 (f j g) := fun j g => by rw [hf]; exact (g.2.2 _).fg_adjoin_and_is_transcendence_basis (g.2.2 _)
  have hfC : ∀ j, ∃ g, ¬ domain_vector_condition w q ((2 * B + 1 : ℕ) : ℤ) (f j g) := by
    intro j
    have eva_108 : (e.symm j).1.1 ≠ (e.symm j).1.2 := (e.symm j).2
    have hcard : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨_, _, eva_108⟩
    have com_102 : ∀ i, aeval (Φ.ρ i) (Polynomial.C ((q : ℚ) ^ B) * X) = (q : L) ^ B * Φ.ρ i := fun i => by simp
    have hmem : Polynomial.C ((q : ℚ) ^ B) * X ∈ filtered_polynomial_subgroup_2 Φ w q := by
      refine ⟨(degree_C_mul_X_le _).trans_lt (by exact_mod_cast hcard), fun i => ?_⟩
      rw [com_102]
      have := (domain_vector_prime_pow (w := w) (q := q) B).mul hq (hB.1 i)
      simpa using this
    refine ⟨⟨_, hmem⟩, ?_⟩
    show ¬ domain_vector_condition w q _ (aeval (Φ.ρ (e.symm j).1.1) (Polynomial.C ((q : ℚ) ^ B) * X) -
      aeval (Φ.ρ (e.symm j).1.2) (Polynomial.C ((q : ℚ) ^ B) * X))
    rw [com_102, com_102, ← mul_sub]
    intro has_independent_restrictions
    rw [domain_condition_iff_valuation_le, map_mul] at has_independent_restrictions
    have hd : w.valuation L (q : L) ^ B ≤ w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      have := hB.2 _ _ eva_108
      rwa [map_pow] at this
    have h1 : w.valuation L (q : L) ^ ((2 * B : ℕ) : ℤ) ≤
        w.valuation L ((q : L) ^ B) * w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      rw [map_pow, zpow_natCast, two_mul, pow_add]
      exact mul_le_mul' le_rfl hd
    have h2 := zpow_lt_of_lt_one hu0 hu1 (show ((2 * B : ℕ) : ℤ) < ((2 * B + 1 : ℕ) : ℤ) by omega)
    exact absurd (has_independent_restrictions.trans_lt h2) (not_lt.2 h1)
  obtain ⟨g, hg⟩ := h_lt_879 L (filtered_polynomial_subgroup_2 Φ w q) w q (2 * B + 1) (Fintype.card P) f ⟨a₀, h_arg_6967, h_arg_11121⟩ (C + 1)
    hq eq_zero_of_rat_mul_integral hfC
  let x : filtered_polynomial_subgroup_2 Φ w q := ⟨a₀, h_arg_6967, h_arg_11121⟩ + (q ^ (C + 1)) • g
  have hxv : ∀ y : L, aeval y (x : ℚ[X]) = aeval y a₀ + (q : L) ^ (C + 1) * aeval y (g : ℚ[X]) := by
    intro y
    simp [x, nsmul_eq_mul]
  have hP : Fintype.card P ≤ Fintype.card ι ^ 2 := by
    rw [sq, ← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  refine ⟨(x : ℚ[X]), x.2.1, x.2.2, fun i j hij has_independent_restrictions => ?_, fun i hi => ?_⟩
  · have h := hg (e ⟨(i, j), hij⟩)
    rw [hf] at h
    simp only [Equiv.symm_apply_apply] at h
    apply h
    refine has_independent_restrictions.mono hq ?_
    have := Nat.mul_le_mul_right (2 * B + 1) hP
    push_cast
    push_cast at this
    linarith
  · have hs := h_arg_12219 i hi
    rw [map_pow, Valuation.map_sub_swap] at hs
    have heq : aeval (Φ.ρ Φ.i₀) (x : ℚ[X]) - aeval (Φ.ρ i) (x : ℚ[X]) =
        (aeval (Φ.ρ Φ.i₀) a₀ - aeval (Φ.ρ i) a₀) +
          (q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X])) := by
      rw [hxv, hxv]
      ring
    have h_loc_18716 : domain_vector_condition w q ((C + 1 : ℕ) : ℤ)
        ((q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X]))) := by
      simpa using (domain_vector_prime_pow (w := w) (q := q) (C + 1)).mul hq ((g.2.2 _).fg_adjoin_and_is_transcendence_basis (g.2.2 _))
    rw [heq, valuation_add_eq_of_domain_vector hq (M := (C : ℤ)) (by push_cast; omega) _ h_loc_18716]
    · rwa [zpow_natCast]
    · rwa [zpow_natCast]

theorem filtration_domain_conditions (h_arg_12106 : dedekind_ideal_condition_15) {ι : Type} [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (w : IntegralFieldRealization L) (q B : ℕ)
    (hq : Over w q) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, domain_vector_condition w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i, Φ.SquareCornerBounds w i → domain_vector_condition w q 1 (aeval (Φ.ρ i) a - 1)) ∧
      ∀ i, ¬ Φ.SquareCornerBounds w i → domain_vector_condition w q ((B + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) a - (q : L) ^ (B + 1)) := by
  obtain ⟨a₀, exists_weighted_homogeneous_monic_relation, ha₀⟩ := h_arg_12106 L ι Φ w q (B + 2) hq
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨Φ.i₀⟩
  have com_102 : ∀ i, aeval (Φ.ρ i) (a₀ + C ((q : ℚ) ^ (B + 1))) = aeval (Φ.ρ i) a₀ + (q : L) ^ (B + 1) :=
    fun i => by simp
  have tangent_size_one_of_height_axioms : domain_vector_condition w q 1 ((q : L) ^ (B + 1)) := (domain_vector_prime_pow (B + 1)).mono hq (by omega)
  have tan_101 : domain_vector_condition w q 0 ((q : L) ^ (B + 1)) := (domain_vector_prime_pow (B + 1)).mono hq (by omega)
  have bounded_field_representation_one : domain_vector_condition w q 0 (1 : L) := domain_zero_iff_valuation_le_one.2 (by rw [map_one])
  refine ⟨a₀ + C ((q : ℚ) ^ (B + 1)), ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact (degree_add_le _ _).trans_lt (max_lt exists_weighted_homogeneous_monic_relation (degree_C_le.trans_lt (by exact_mod_cast hcard)))
  · rw [com_102]
    by_cases hi : Φ.SquareCornerBounds w i
    · have h1 := ((ha₀ i).1 hi).mono hq (show (0 : ℤ) ≤ ((B + 2 : ℕ) : ℤ) by omega)
      have : aeval (Φ.ρ i) a₀ = (aeval (Φ.ρ i) a₀ - 1) + 1 := by ring
      rw [this]
      exact (h1.add bounded_field_representation_one).add tan_101
    · exact (((ha₀ i).2 hi).mono hq (by omega)).add tan_101
  · rw [com_102, add_sub_right_comm]
    exact (((ha₀ i).1 hi).mono hq (by omega)).add tangent_size_one_of_height_axioms
  · rw [com_102, add_sub_cancel_right]
    exact (ha₀ i).2 hi
end multivariate_polynomial_bound_condition

section Approx
variable [IsGalois ℚ L]

theorem normalized_inverse_family_bounds (h_loc_3615 : dedekind_norm_bound) (h_lt_879 : admissible_sequence_family) (h_arg_9487 : dedekind_prime_condition_2) {ι : Type} [Fintype ι] (Φ : EquivariantFiltrationFamily L ι)
    (Ps : Finset ℕ) (w : ℕ → IntegralFieldRealization L) (B C : ℕ → ℕ)
    (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.has_normalized_inverse_data (w q) q (B q) ∧ (C q = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C q = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, preserves_valuation_subring (w q) h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      HeightAxioms b (∑ q ∈ Ps, (((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℝ) + 4 * Fintype.card ι * B q) *
        Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧ Function.Injective (fun i => aeval (Φ.ρ i) b) ∧
      ∀ q ∈ Ps, (∀ i, domain_vector_condition (w q) q 0 (aeval (Φ.ρ i) b)) ∧
        (∀ i j, i ≠ j → ¬ domain_vector_condition (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
          (aeval (Φ.ρ i) b - aeval (Φ.ρ j) b)) ∧
        ∀ i, i ≠ Φ.i₀ →
          (w q).valuation L (q : L) ^ (C q : ℤ) ≤ (w q).valuation L (aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b) := by
  classical
  have hex := fun q (hq : q ∈ Ps) =>
    galois_filtration_bound h_loc_3615 h_lt_879 Φ (w q) q (B q) (C q) (h q hq).1 (h q hq).2.1 (h q hq).2.2
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, exists_weighted_homogeneous_monic_relation, h_loc_19150, happ, eva_108, hinj⟩ := h_arg_9487 L ι Φ Ps w B
    (fun q => C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1)) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2.1, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, exists_weighted_homogeneous_monic_relation, h_loc_19150, eva_108, hinj, fun q hq => ?_⟩
  have hq' := (h q hq).1
  have h_loc_18060 : ∀ i, domain_vector_condition (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
      (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := fun i => by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, hint, h_loc_7251, hbase⟩ := ha q hq
  refine ⟨fun i => ?_, fun i j hij has_independent_restrictions => ?_, fun i hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
    rw [e]
    exact ((h_loc_18060 i).mono hq' (by positivity)).add (hint i)
  · have e : aeval (Φ.ρ i) b - aeval (Φ.ρ j) b =
        ((aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) - (aeval (Φ.ρ j) b - aeval (Φ.ρ j) (a q hq))) +
          (aeval (Φ.ρ i) (a q hq) - aeval (Φ.ρ j) (a q hq)) := by ring
    rw [e, domain_condition_iff_valuation_le] at has_independent_restrictions
    exact x_loc_7.valuation_add_not_le_of_not_le _ (domain_condition_iff_valuation_le.1 ((h_loc_18060 i).fg_adjoin_and_is_transcendence_basis (h_loc_18060 j)))
      (fun h' => h_loc_7251 i j hij (domain_condition_iff_valuation_le.2 h')) has_independent_restrictions
  · have e : aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b =
        (aeval (Φ.ρ Φ.i₀) (a q hq) - aeval (Φ.ρ i) (a q hq)) +
          ((aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ Φ.i₀) (a q hq)) - (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, valuation_add_eq_of_domain_vector hq' (M := (C q : ℤ)) (by omega) (hbase i hi)
      ((h_loc_18060 Φ.i₀).fg_adjoin_and_is_transcendence_basis (h_loc_18060 i))]
    exact hbase i hi

theorem exists_rat_poly_of_normalized_inverse (h_arg_12106 : dedekind_ideal_condition_15) (h_arg_9487 : dedekind_prime_condition_2) {ι : Type} [Fintype ι] (Φ : EquivariantFiltrationFamily L ι)
    (Ps : Finset ℕ) (w : ℕ → IntegralFieldRealization L) (B : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.has_normalized_inverse_data (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      HeightAxioms b (∑ q ∈ Ps, (((B q + 2 : ℕ) : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      ∀ q ∈ Ps, ∀ i, (Φ.SquareCornerBounds (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = 1) ∧
        (¬ Φ.SquareCornerBounds (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = (w q).valuation L (q : L) ^ (B q + 1)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => filtration_domain_conditions h_arg_12106 Φ (w q) q (B q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, exists_weighted_homogeneous_monic_relation, h_loc_19150, happ, eva_108, -⟩ := h_arg_9487 L ι Φ Ps w B (fun q => B q + 2) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, exists_weighted_homogeneous_monic_relation, h_loc_19150, eva_108, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have h_loc_18060 : domain_vector_condition (w q) q ((B q + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, -, h_loc_19040, h_le_8549⟩ := ha q hq
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = 1 + ((aeval (Φ.ρ i) (a q hq) - 1) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, valuation_add_eq_of_domain_vector hq' (M := 0) (N := 1) (by norm_num) (by rw [map_one, zpow_zero])
      ((h_loc_19040 i hi).add (h_loc_18060.mono hq' (by omega))), map_one]
  · have e : aeval (Φ.ρ i) b = (q : L) ^ (B q + 1) +
        ((aeval (Φ.ρ i) (a q hq) - (q : L) ^ (B q + 1)) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by ring
    rw [e, valuation_add_eq_of_domain_vector hq' (M := ((B q + 1 : ℕ) : ℤ)) (N := ((B q + 2 : ℕ) : ℤ)) (by omega)
      (by rw [map_pow, zpow_natCast]) ((h_le_8549 i hi).add h_loc_18060), map_pow]

theorem exists_rat_poly_with_precision (h_arg_12106 : dedekind_ideal_condition_15) (h_arg_9487 : dedekind_prime_condition_2) {ι : Type} [Fintype ι] (Φ : EquivariantFiltrationFamily L ι)
    (Ps : Finset ℕ) (w : ℕ → IntegralFieldRealization L) (B N : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.has_normalized_inverse_data (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      HeightAxioms b (∑ q ∈ Ps, ((N q : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      ∀ q ∈ Ps, ∀ i, domain_vector_condition (w q) q 0 (aeval (Φ.ρ i) b) ∧
        (Φ.SquareCornerBounds (w q) i → domain_vector_condition (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - 1)) ∧
        (¬ Φ.SquareCornerBounds (w q) i → domain_vector_condition (w q) q (N q : ℤ) (aeval (Φ.ρ i) b)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => h_arg_12106 L ι Φ (w q) q (N q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  have bounded_field_representation_one : ∀ q, domain_vector_condition (w q) q 0 (1 : L) := fun q => domain_zero_iff_valuation_le_one.2 (by rw [map_one])
  have hint : ∀ q (hq : q ∈ Ps) i, domain_vector_condition (w q) q 0 (aeval (Φ.ρ i) (a q hq)) := by
    intro q hq i
    by_cases hi : Φ.SquareCornerBounds (w q) i
    · have e : aeval (Φ.ρ i) (a q hq) = (aeval (Φ.ρ i) (a q hq) - 1) + 1 := by ring
      rw [e]
      exact ((((ha q hq).2 i).1 hi).mono (h q hq).1 (by positivity)).add (bounded_field_representation_one q)
    · exact (((ha q hq).2 i).2 hi).mono (h q hq).1 (by positivity)
  obtain ⟨b, exists_weighted_homogeneous_monic_relation, h_loc_19150, happ, -, -⟩ := h_arg_9487 L ι Φ Ps w B N a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact hint q hq⟩)
  refine ⟨b, exists_weighted_homogeneous_monic_relation, h_loc_19150, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have h_loc_18060 : domain_vector_condition (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
  refine ⟨?_, fun hi => ?_, fun hi => ?_⟩
  · rw [e]
    exact (h_loc_18060.mono hq' (by positivity)).add (hint q hq i)
  · rw [e, add_sub_assoc]
    exact h_loc_18060.add (((ha q hq).2 i).1 hi)
  · rw [e]
    exact h_loc_18060.add (((ha q hq).2 i).2 hi)
end Approx

end w_arith.exists_symplectic_action_with_shift.Loc

import P.ValuationNeighborhoodCondition_M17130
import P.PowerBasisDifferentBound_M94213

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.MatrixSpecialization
open Matrix Complex SiegelGeometry.scaled_corrections_mem_valuation_subring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition

theorem quadratic_exp_invariant_int_shift (n : ℤ) : ex n = 1 := by
  rw [ex, mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem ex_pow_succ_ne_zero (z : ℂ) : ex z ≠ 0 := exp_ne_zero _
theorem ex_pow_eq_imaginary_unit (z : ℂ) (n : ℕ) : ex z ^ n = ex (n * z) := by
  rw [ex, ex, ← exp_nat_mul]; congr 1; ring
theorem ex_one_div_is_primitive_root {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h.ne'
  rwa [ex, mul_one_div]
theorem exists_pow_ex_eq_ex {M : ℕ} (h : 0 < M) (s : ℤ) : ∃ k : ℕ, ex (1 / (8 * M ^ 2)) ^ k = ex (s / M) := by
  have p : 0 < 8 * M ^ 2 := by positivity
  have : NeZero (8 * M ^ 2) := ⟨p.ne'⟩
  have FreeGradedGenerators : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  obtain ⟨k, -, hk⟩ := (ex_one_div_is_primitive_root p).eq_pow_of_pow_eq_one (ξ := ex (s / M)) (by
    rw [ex_pow_eq_imaginary_unit, ← quadratic_exp_invariant_int_shift (8 * M * s)]; congr 1; push_cast; field_simp)
  exact ⟨k, by rw [← hk]; push_cast; rfl⟩

theorem rational_shift_phase (t0 : mv_polynomial_growth_condition_1) {N : ℕ} (hN : 0 < N) (r : ℤ) {a b : power_series_order_ideal g → ℤ} (h : ∀ i, 2 * N * r ∣ a i - b i) :
    ∃ s : ℤ, ∀ τ : WittCoordinateLift g, (exists_rational_intertwiner_of_weight_vanishing τ fun i => (a i : ℚ) / N) = ex ((r * s : ℤ) / N) * exists_rational_intertwiner_of_weight_vanishing τ fun i => (b i : ℚ) / N := by
  choose m hm using h
  have is_compatible_lie_extension : (N : ℚ) ≠ 0 := by positivity
  have exists_symplectic_action_with_shift : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨∑ j, (b (.inl j) * m (.inr j) - b (.inr j) * m (.inl j) + 2 * N * r * m (.inl j) * m (.inr j)),
    fun τ => ?_⟩
  have e : (fun i => (a i : ℚ) / N) = fun i => (b i : ℚ) / N + ((2 * r * m i : ℤ) : ℚ) := by
    funext i
    have : (a i : ℚ) = b i + 2 * N * r * m i := by
      exact_mod_cast (by linarith [hm i] : a i = b i + 2 * N * r * m i)
    rw [this]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (b i : ℚ) / N) fun i => 2 * r * m i]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by field_simp
theorem rational_characteristic_eq (t0 : mv_polynomial_growth_condition_1) {N : ℕ} (hN : 0 < N) {a b : power_series_order_ideal g → ℤ} (h : ∀ i, (2 * N * N : ℤ) ∣ a i - b i) (τ : WittCoordinateLift g) :
    (exists_rational_intertwiner_of_weight_vanishing τ fun i => (a i : ℚ) / N) = exists_rational_intertwiner_of_weight_vanishing τ fun i => (b i : ℚ) / N := by
  obtain ⟨s, hs⟩ := rational_shift_phase t0 hN N h
  have exists_symplectic_action_with_shift : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hs, show (((N * s : ℤ) : ℂ)) / N = s by push_cast; field_simp, quadratic_exp_invariant_int_shift, one_mul]
theorem dvd_mul_vec_sub {K : ℕ} {A B : upper_half_plane_relation g ℤ} (h : congruent_at_prime K A B) (a : power_series_order_ideal g → ℤ) (i : power_series_order_ideal g) :
    (K : ℤ) ∣ (A *ᵥ a) i - (B *ᵥ a) i := by
  rw [← Pi.sub_apply, ← sub_mulVec]
  exact Finset.dvd_sum (s := Finset.univ) fun j _ => (h i j).mul_right (a j)
theorem dvd_sub_mul_vec {K : ℕ} {A : upper_half_plane_relation g ℤ} (h : congruent_at_prime K A 1) (a : power_series_order_ideal g → ℤ) (i : power_series_order_ideal g) :
    (K : ℤ) ∣ a i - (A *ᵥ a) i := by
  have := dvd_mul_vec_sub (congruent_at_prime_symm h) a i
  rwa [one_mulVec] at this
theorem theta_value_eq_scaled_eval (M : ℕ) (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) : number_field_evaluation_estimate M τ c = exists_rational_intertwiner_of_weight_vanishing τ fun i => (((c i : ℕ) : ℤ) : ℚ) / M := by
  simp [number_field_evaluation_estimate]
theorem scaled_matrix_action (l : ℕ) (τ : WittCoordinateLift g) (a : IntegralLieBracketBasis g) : theta_coefficient_1 (2 * l) τ a = exists_rational_intertwiner_of_weight_vanishing τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  unfold theta_coefficient_1; congr 1; funext i; push_cast; ring

theorem theta_nonvanishing_transfer (t0 : mv_polynomial_growth_condition_1) {M : ℕ} (M0 : 0 < M) (c₀ : FiniteRelationWitnesses g M) {u : ℕ → upper_half_plane_relation g ℤ}
    (hu : congruent_at_prime (2 * M) (u (2 * M ^ 2)) 1) : ∃ k : ℕ, ∀ σ τ τ', GaloisLevelCompatibility σ τ τ' u → number_field_evaluation_estimate M τ c₀ ≠ 0 →
      number_field_evaluation_estimate M τ' c₀ ≠ 0 ∧ (congruent_at_prime (2 * M ^ 2) (u (2 * M ^ 2)) 1 → ex (1 / (8 * M ^ 2)) ^ k = 1) ∧
      ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
        σ (bounded_doubled_coordinates l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * bounded_doubled_coordinates l c₀ τ' (u N *ᵥ a) := by
  obtain ⟨s, hs⟩ := rational_shift_phase t0 M0 1 (a := fun i => (c₀ i : ℕ)) (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ))
    fun i => by simpa using dvd_sub_mul_vec hu (fun i => (c₀ i : ℕ)) i
  obtain ⟨k, hk⟩ := exists_pow_ex_eq_ex M0 (1 * s)
  refine ⟨k, fun σ τ τ' m n0 => ?_⟩
  obtain ⟨κ, h_ne_zero_319, hκ⟩ := m.val
  have e1 := hκ M (2 * M ^ 2) (by positivity) dvd_rfl fun i => (c₀ i : ℕ)
  have e2 := hs τ'
  rw [← theta_value_eq_scaled_eval] at e1 e2
  rw [← hk] at e2
  have z0 : ex (1 / (8 * M ^ 2)) ^ k ≠ 0 := pow_ne_zero _ (ex_pow_succ_ne_zero _)
  have n1 := right_ne_zero_of_mul (e1 ▸ (map_ne_zero σ).2 n0)
  refine ⟨e2 ▸ mul_ne_zero z0 n1, fun h => ?_, fun l N is_compatible_lie_extension d a => ?_⟩
  · rw [theta_value_eq_scaled_eval, rational_characteristic_eq t0 M0 (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ)) fun i => by
      have := dvd_sub_mul_vec h (fun i => (c₀ i : ℕ)) i
      push_cast at this
      rwa [mul_assoc, ← sq]] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [bounded_doubled_coordinates, bounded_doubled_coordinates, map_div₀, scaled_matrix_action, scaled_matrix_action, hκ (4 * l) N is_compatible_lie_extension (by convert d using 1; ring), e1, e2]
    field_simp

theorem congruent_one_of_congruent_sign {K : ℕ} {A : upper_half_plane_relation g ℤ} (d : 4 ∣ K) (h : congruent_at_prime 4 A 1) (h' : congruent_at_prime K A 1 ∨ congruent_at_prime K A (-1)) :
    congruent_at_prime K A 1 := by
  refine h'.elim id fun h' i j => ?_
  have a := h i i
  have b := congruent_of_dvd d h' i i
  simp only [Matrix.sub_apply, Matrix.neg_apply, one_apply_eq] at a b
  omega

theorem upper_half_plane_action_of_period_eq (a2 : binary_lie_comparison_property) (h4 : height_condition) (t0 : mv_polynomial_growth_condition_1) : complex_tuple_arithmetic_condition := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, -⟩ c₀ γ hγ integer_ring_criterion_of_saturation
  have c2 := congruent_one_of_congruent_sign (lv.2.1.mul_left 2) integer_ring_criterion_of_saturation (congruent_one_or_neg_one lv hγ)
  obtain ⟨k, hk⟩ := theta_nonvanishing_transfer t0 lv.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨c2, k, fun τ hτ n0 => ?_⟩
  obtain ⟨n1, z, h⟩ := hk _ _ _ ((h4 g).2 γ τ hτ (.inl integer_ring_criterion_of_saturation)) n0
  obtain ⟨s, s0, hs⟩ := ((a2 g M 𝒯 lv).1 γ).1 hγ τ hτ
  refine ⟨n1, ?_, fun l analytic_at_of_local_condition => ?_⟩
  · funext c
    rw [tangent_minor_cross_identity, tangent_minor_cross_identity, hs]
    exact mul_div_mul_left _ _ s0
  · have h1 : ∀ a, bounded_doubled_coordinates l c₀ τ a = _ := h l _ (by positivity) dvd_rfl
    refine ⟨h1, fun c => funext fun a => ?_⟩
    rw [h1, z (congruent_of_dvd ⟨16 * l ^ 2, by ring⟩ c), one_mul, bounded_doubled_coordinates, bounded_doubled_coordinates, scaled_matrix_action, scaled_matrix_action,
      rational_characteristic_eq t0 (by omega) fun i => Dvd.dvd.trans ⟨M ^ 2, by push_cast; ring⟩ (dvd_sub_mul_vec c a i)]

end SiegelGeometry.MatrixSpecialization

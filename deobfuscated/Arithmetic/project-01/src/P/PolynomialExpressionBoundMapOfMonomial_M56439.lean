import P.MulMemOfGapInduction_M68012

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.MatrixSpecialization
open Matrix Complex SiegelGeometry.scaled_corrections_mem_valuation_subring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition SiegelGeometry.ArithmeticMatrixTheory

theorem exists_coprime_matrix_exponent {κ : Type} [Fintype κ] [DecidableEq κ] {l : ℕ} (lp : l.Prime) (hc : Fintype.card κ ≤ l)
    {H : Matrix κ κ (ZMod l)} (hH : IsUnit H) : ∃ m : ℕ, ¬ l ∣ m ∧ H ^ (m * l) = 1 := by
  have := Fact.mk lp
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨1, lp.not_dvd_one, Subsingleton.elim _ _⟩
  obtain ⟨H, rfl⟩ := hH
  obtain ⟨r, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos H).ne' l lp.ne_one
  have e1 : ((H : Matrix κ κ (ZMod l)) ^ m - 1) ^ l ^ r = 0 := by
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, ← pow_mul, mul_comm, ← e,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self]
  have e2 := Matrix.aeval_self_charpoly ((H : Matrix κ κ (ZMod l)) ^ m - 1)
  rw [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨_, e1⟩).eq_zero, map_pow,
    Polynomial.aeval_X] at e2
  have spe_100 := pow_eq_zero_of_le hc e2
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← pow_mul, sub_eq_zero] at spe_100
  exact ⟨m, hm, spe_100⟩

def OrthogonalMatrixSplitting (K : ℕ) (h : upper_half_plane_relation g ℤ) : Prop := congruent_at_prime K (hᵀ * J (Fin g) ℤ * h) (J (Fin g) ℤ)
def FilteredCoefficientConditions (K : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) (h : upper_half_plane_relation g ℤ) : Prop :=
  ∀ A B, congruent_at_prime K (h * A) (B * h) → congruent_at_prime K (h * cont_diff_at_complex_linear_apply v A) (cont_diff_at_complex_linear_apply v B * h)

theorem different_bounds_mul_eq_one {K : ℕ} {h : upper_half_plane_relation g ℤ} (s : OrthogonalMatrixSplitting K h) : ∃ h', pow_100 K h' * pow_100 K h = 1 ∧ pow_100 K h * pow_100 K h' = 1 := by
  have : pow_100 K (-(J (Fin g) ℤ * hᵀ * J (Fin g) ℤ)) * pow_100 K h = 1 := by
    rw [← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul, ← mul_assoc hᵀ, scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.1 s, ← map_mul,
      J_squared, map_neg, neg_neg, map_one]
  exact ⟨_, this, mul_eq_one_comm.1 this⟩
theorem orthogonal_splitting_pow {K : ℕ} {h : upper_half_plane_relation g ℤ} (s : OrthogonalMatrixSplitting K h) (n : ℕ) : OrthogonalMatrixSplitting K (h ^ n) := by
  induction n with
  | zero => simpa [OrthogonalMatrixSplitting] using congruent_at_prime_refl K _
  | succ n ih =>
    have := congruent_at_prime_trans (congruent_intertwiner_mul (congruent_intertwiner_mul (congruent_at_prime_refl K hᵀ) ih) (congruent_at_prime_refl K h)) s
    rw [OrthogonalMatrixSplitting, pow_succ, transpose_mul]
    simpa only [mul_assoc] using this
theorem filtered_coefficients_of_congruent {K : ℕ} {v : HomogeneousDerivationPolynomial g ℤ} {h h' : upper_half_plane_relation g ℤ} (c : congruent_at_prime K h h') (m : FilteredCoefficientConditions K v h) : FilteredCoefficientConditions K v h' := by
  simp only [FilteredCoefficientConditions, scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul, map_mul] at *
  rwa [← c]
theorem filtered_coefficients_pow {K : ℕ} {v : HomogeneousDerivationPolynomial g ℤ} {h : upper_half_plane_relation g ℤ} (s : OrthogonalMatrixSplitting K h) (m : FilteredCoefficientConditions K v h) (n : ℕ) : FilteredCoefficientConditions K v (h ^ n) := by
  obtain ⟨h', ist_101, ite_101⟩ := different_bounds_mul_eq_one s
  induction n with
  | zero => intro A B c; simp only [pow_zero, one_mul, mul_one] at *; exact linear_application_comparison v c
  | succ n ih =>
    intro A B c
    have a := m A (h * A * h')
    have b := ih (h * A * h') B
    simp only [scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul, map_mul, pow_succ] at a b c ⊢
    rw [mul_assoc, a (by rw [mul_assoc _ (pow_100 K h'), ist_101, mul_one]), ← mul_assoc, b, mul_assoc]
    rw [← mul_assoc, ← mul_assoc, c, mul_assoc, mul_assoc, ite_101, mul_one]
theorem iterated_transform_add (v : HomogeneousDerivationPolynomial g ℤ) (A B : upper_half_plane_relation g ℤ) (e : ℤ) : cont_diff_at_complex_linear_apply v (A + e • B) = cont_diff_at_complex_linear_apply v A + e • cont_diff_at_complex_linear_apply v B := by
  ext i j
  simp only [cont_diff_at_complex_linear_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem ad_apply_eq_commutator (x A : upper_half_plane_relation g ℤ) : cont_diff_at_complex_linear_apply (is_term_add x) A = x * A - A * x := by
  have k : ∀ a b : upper_half_plane_relation g ℤ, cont_diff_at_complex_linear_apply (kroneckerMap (· * ·) a bᵀ) A = a * A * b := fun a b => by
    ext i j
    simp only [cont_diff_at_complex_linear_apply, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have shifted_commutator_sandwich_eq_zero := k x 1
  have mul_106 := k 1 x
  rw [transpose_one, mul_one] at shifted_commutator_sandwich_eq_zero
  rw [one_mul] at mul_106
  rw [← shifted_commutator_sandwich_eq_zero, ← mul_106]
  ext i j
  simp only [cont_diff_at_complex_linear_apply, is_term_add, of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem polynomial_expression_bound_map_of_monomials {l : ℕ} (analytic_at_of_local_condition : 0 < l) {P Q X Y : upper_half_plane_relation g ℤ} (c : congruent_at_prime (2 * l * l) P Q)
    (e : P - Q = (2 * l : ℤ) • X + (2 * l : ℤ) • (2 * l : ℤ) • Y) : Isr_100 l X := fun i j => by
  have := c i j
  rw [e, ← smul_add, Matrix.smul_apply, smul_eq_mul] at this
  push_cast at this
  have := Int.dvd_of_mul_dvd_mul_left (by positivity) this
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact (dvd_add_left ⟨2 * Y i j, by ring⟩).1 this
theorem growth_ideal_of_filtered_coefficients {l : ℕ} (analytic_at_of_local_condition : 0 < l) {v : HomogeneousDerivationPolynomial g ℤ} {N : upper_half_plane_relation g ℤ} (s : OrthogonalMatrixSplitting (2 * l * l) (1 + (2 * l : ℤ) • N))
    (m : FilteredCoefficientConditions (2 * l * l) v (1 + (2 * l : ℤ) • N)) : growth_ideal l v N := by
  refine ⟨polynomial_expression_bound_map_of_monomials analytic_at_of_local_condition s (Y := Nᵀ * J (Fin g) ℤ * N) ?_, relative_derivation_of_equal_evaluations fun A => ?_⟩
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add]
    module
  · have := m A (A + (2 * l : ℤ) • (N * A - A * N)) fun i j => by
      rw [show (1 + (2 * l : ℤ) • N) * A - (A + (2 * l : ℤ) • (N * A - A * N)) * (1 + (2 * l : ℤ) • N) =
        (2 * l : ℤ) • (2 * l : ℤ) • -((N * A - A * N) * N) by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg]
          module]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact ⟨2 * (-((N * A - A * N) * N)) i j, by push_cast; ring⟩
    rw [mul_mem_of_gap_induction, mul_mem_of_gap_induction, ad_apply_eq_commutator, ad_apply_eq_commutator]
    refine polynomial_expression_bound_map_of_monomials analytic_at_of_local_condition this (Y := -(cont_diff_at_complex_linear_apply v (N * A - A * N) * N)) ?_
    rw [iterated_transform_add]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg,
      smul_sub]
    module

theorem iterate_algebraic_and_congruent {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : preserves_tagged_data O σ) {b : ℂ} (a : IsAlgebraic ℚ b) (m : b ∈ O)
    (n : ℕ) : IsAlgebraic ℚ (σ^[n] b) ∧ O.valuation (σ^[n] b - b) < 1 := by
  induction n with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.algHom σ.toRingHom.toRatAlgHom, ?_⟩
    have := O.valuation.map_add_lt (h _ ih.1 (by
      simpa using add_mem ((O.valuation_le_one_iff _).1 ih.2.le) m)) ih.2
    rwa [sub_add_sub_cancel] at this
theorem iterate_eigenvector {σ : ℂ ≃+* ℂ} {μ r : ℂ} (h : σ μ = μ) (e : σ r = μ * r) (n : ℕ) : σ^[n] r = μ ^ n * r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, h, e]; ring

theorem inertia_action_of_finite_order {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : preserves_tagged_data O σ) {l : ℕ} (lp : l.Prime)
    (eigenvalue_valuation_eq_of_integral_left_mul : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D c : ℕ} {q : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (MatrixDifferentiation_3 : IsAlgebraic ℚ U) (hω : ω ^ l = 1) (hi : ω ^ i ≠ 1) (ht : σ t = ω ^ i * t) (hU : σ^[n] U = ω ^ q * U)
    (padic_field_derivation : 0 < D) (wed_100 : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd padic_field_derivation.ne' l lp.ne_one
  have valuation_bound_polynomial_eval : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t valuation_bound_polynomial_eval
  have tendsto_inv_pow_at_top_zero : r ≠ 0 := by rintro rfl; exact t0 (zero_pow valuation_bound_polynomial_eval.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ r = μ * r := ⟨σ r / r, (div_mul_cancel₀ _ tendsto_inv_pow_at_top_zero).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have dot_product_singleton_words : μ ^ l ^ (e + 1) = 1 := by rw [pow_succ, pow_mul, m1, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have mu_ne_zero : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at dot_product_singleton_words
  have definable_eq : O.valuation ((l ^ (e + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, eigenvalue_valuation_eq_of_integral_left_mul, one_pow]
  have v1 : O.valuation (U ^ s / r ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq (by simp [tendsto_inv_pow_at_top_zero]), ← pow_left_inj₀ zero_le' zero_le' valuation_bound_polynomial_eval.ne', map_pow, map_pow,
      ← pow_mul, mul_comm, wed_100, map_pow, ← pow_mul, ← pow_mul, mul_comm]
  have ist_101 := (iterate_algebraic_and_congruent h ((MatrixDifferentiation_3.pow s).mul ((ta.of_pow valuation_bound_polynomial_eval).pow c).inv)
    ((O.valuation_le_one_iff _).1 (div_eq_mul_inv (U ^ s) _ ▸ v1.le)) n).2
  have hm : σ^[n] (U ^ s * (r ^ c)⁻¹) = σ^[n] U ^ s * (σ^[n] r ^ c)⁻¹ := by
    clear hU ist_101
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul, map_inv₀, map_pow]
  rw [hm, hU, iterate_eigenvector (fixes_root_of_unity_of_unit_order h definable_eq dot_product_singleton_words) hμ, show (ω ^ q * U) ^ s * ((μ ^ n * r) ^ c)⁻¹ - U ^ s * (r ^ c)⁻¹ =
    ((ω ^ q) ^ s / (μ ^ n) ^ c - 1) * (U ^ s / r ^ c) by rw [mul_pow, mul_pow]; field_simp, map_mul, v1,
    mul_one] at ist_101
  have ite_101 := root_of_unity_eq_one O.valuation definable_eq (by
    rw [div_pow, pow_right_comm (μ ^ n), pow_right_comm μ, dot_product_singleton_words, pow_right_comm (ω ^ q), ← zpow_natCast (ω ^ q),
      ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, pow_succ' l, pow_mul, hω]
    simp) ist_101
  rw [div_eq_one_iff_eq (by simp [mu_ne_zero])] at ite_101
  have pr : IsPrimitiveRoot μ (l ^ (e + 1)) := orderOf_eq_prime_pow (m1 ▸ hi) dot_product_singleton_words ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ mu_ne_zero, div_eq_one_iff_eq (zpow_ne_zero _ mu_ne_zero), Nat.cast_mul, mul_assoc ((l ^ e : ℕ) : ℤ),
      _root_.zpow_mul _ ((l ^ e : ℕ) : ℤ), zpow_natCast, m1, mul_assoc, mul_comm, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast,
      zpow_natCast, zpow_natCast, ← ite_101]
    simp only [← zpow_natCast, ← _root_.zpow_mul]
    congr 1; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

end SiegelGeometry.MatrixSpecialization

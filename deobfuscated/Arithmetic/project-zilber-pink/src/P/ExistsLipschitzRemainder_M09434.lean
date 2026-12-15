import P.SharpPairingEstimates_M04220

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

namespace ideal_index_of_arithmetic_hypotheses

theorem congruent_mod_nat_pow {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : congruent_mod_nat ℓ a b) (n : ℕ) :
    congruent_mod_nat ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem sub_mem_span_linear_pair {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem exists_lipschitz_remainder {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i, f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem local_matrix_mass_ne_top {A : MaskedCoefficientBounds} (h_arg_12820 : local_model_degree_condition A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.Pol_101) (S : A.M.Sub ι) (hS : A.B.GeneratedSublattice S) (ℓ : Nat.Primes) : A.B.local_matrix_mass ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := exists_lipschitz_remainder fun p i => lie_hom_of_commutator (t p i)
  exact (h_arg_12820 t S c ∅ hS hc hle).1 ℓ

theorem local_origin_le_matrix_bound (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (a : A.Pol_101) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.exi_101 ℓ).T.o ≤ masked_prime_submodule A ℓ a Z r :=
  le_sup_right

theorem fixed_pair_decomposition_prime_estimate (h_arg_7634 : masked_prime_rel_lower_bound) (h_arg_12781 : sum_rel_le_rel_of_pairwise_congruent) (uniform_number_field_tuple_estimate : ideal_residue_condition) {A : MaskedCoefficientBounds} {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z) (ℓ : Nat.Primes) (s : A.Pol_101) (Q e : ℕ)
    (a : Fin k → A.Pol_101) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ power_congruence ℓ (a v) (s - N v * Q))
    (co_mul_vec_eq_map_of_real_mul_vec : Pairwise fun v w => congruent_mod_nat ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (Fin_101.eta_100 U - Fin_101.eta_100 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (A.B.op ℓ (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) e) (A.B.disjoint_average_norm_dist_bounds ℓ (C.E.map_111 e))) := by
  refine (Finset.sum_le_sum fun v _ => h_arg_7634 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact h_arg_12781 A ℓ k (fun v => a v ^ (2 * R)) (fun v => masked_prime_submodule A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => congruent_mod_nat_pow ℓ.2 (co_mul_vec_eq_map_of_real_mul_vec hvw) (2 * R))
    fun v => ⟨local_origin_le_matrix_bound _ _ _ _ _, uniform_number_field_tuple_estimate A C ℓ s (a v) Q e v (ha v).2⟩

end ideal_index_of_arithmetic_hypotheses

open ideal_index_of_arithmetic_hypotheses in
theorem prime_ideal_bound : ideal_index_of_arithmetic_hypotheses := by
  intro h_arg_7634 h_arg_12781 uniform_number_field_tuple_estimate h_arg_823 h_arg_11885 polynomial_support_condition_holds_4 A k R H N z C s Q h_arg_8568 eva_108 hQ h_le_313
  obtain ⟨-, h_arg_12820⟩ := h_arg_8568
  set u : Fin k → A.Pol_101 := fun v => s - (N v : A.Pol_101) * (Q : A.Pol_101)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (eva_108 v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.Pol_101) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, sub_mem_span_linear_pair h_le_313 _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, height_ratio_le, ha, co_mul_vec_eq_map_of_real_mul_vec, hx⟩ := h_arg_823 A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    height_ratio_le, hx, ?_⟩
  obtain ⟨-, hint, -, h_loc_371, -⟩ := polynomial_support_condition_holds_4 A C s Q eva_108 hQ
  set y := projective_interpolant C s Q with hy
  have hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R := fun v => by
    have := C.E.int v
    rwa [C.scaled_pair_sum v, C.range v] at this
  have exh_100 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, h_loc_371, -⟩ := polynomial_support_condition_holds_4 A C s Q eva_108 hQ
  have hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R := fun v => by
    have := C.E.int v
    rwa [C.scaled_pair_sum v, C.range v] at this
  have exh_100 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (Fin_101.eta_100 ((projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ))) - Fin_101.eta_100 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.local_matrix_mass ℓ (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)) (C.E.map_111 (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := local_matrix_mass_ne_top h_arg_12820 (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)) (C.E.map_111 (j + 1))
      (C.E.generated_polynomial_filtrations (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := fixed_pair_decomposition_prime_estimate h_arg_7634 h_arg_12781 uniform_number_field_tuple_estimate C ℓ s Q (j + 1) (a ℓ) ((projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (co_mul_vec_eq_map_of_real_mul_vec ℓ)
    rw [← (h_loc_371 j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (h_loc_371 j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (projective_interpolant C s Q).mul_volume_ball_le_lintegral_of_circle_average) * (R - (z v).mul_volume_ball_le_lintegral_of_circle_average) - isi_100 (projective_interpolant C s Q).exists_maximal_ideal_of_valuation * isi_100 (z v).exists_maximal_ideal_of_valuation ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (Fin_101.eta_100 ((projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ))) - Fin_101.eta_100 ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := h_arg_11885 A (projective_interpolant C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (exh_100 ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (Fin_101.eta_100 ((projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ))) - Fin_101.eta_100 ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.local_matrix_mass ℓ (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)) (C.E.map_111 (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (exh_100 ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ => mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [MaskedCoefficientBounds.dim]
  ring

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

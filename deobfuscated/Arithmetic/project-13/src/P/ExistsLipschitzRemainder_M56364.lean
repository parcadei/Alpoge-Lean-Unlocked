import P.SharpPairingEstimates_M18619

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

namespace ideal_index_of_arithmetic_hypotheses

theorem congruent_mod_nat_pow {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : congruent_mod_nat ℓ a b)
    (n : ℕ) :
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

theorem exists_lipschitz_remainder {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i,
    f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem local_matrix_mass_ne_top {A : MaskedCoefficientBounds} (h_arg_12820 : local_model_degree_condition A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.Pol_101) (S : A.M.Sub ι) (hS : A.B.GeneratedSublattice S) (ℓ : Nat.Primes) :
        A.B.local_matrix_mass ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := exists_lipschitz_remainder fun p i => lie_hom_of_commutator (t p i)
  exact (h_arg_12820 t S c ∅ hS hc hle).1 ℓ

theorem local_origin_le_matrix_bound (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (a : A.Pol_101) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.exi_101 ℓ).T.o ≤ masked_prime_submodule A ℓ a Z r :=
  le_sup_right

theorem fixed_pair_decomposition_prime_estimate (h_arg_7634 : masked_prime_rel_lower_bound) (h_arg_12781 : sum_rel_le_rel_of_pairwise_congruent) (uniform_number_field_tuple_estimate : ideal_residue_condition) {A : MaskedCoefficientBounds}
    {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z) (ℓ : Nat.Primes) (s : A.Pol_101) (Q e : ℕ)
    (a : Fin k → A.Pol_101) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ power_congruence ℓ (a v) (s - N v * Q))
    (co_mul_vec_eq_map_of_real_mul_vec : Pairwise fun v w => congruent_mod_nat ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (Fin_101.eta_100 U - Fin_101.eta_100 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (A.B.op ℓ (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) e)
          (A.B.disjoint_average_norm_dist_bounds ℓ (C.E.map_111 e))) := by
  refine (Finset.sum_le_sum fun v _ => h_arg_7634 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i))
      (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact h_arg_12781 A ℓ k (fun v => a v ^ (2 * R))
      (fun v => masked_prime_submodule A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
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
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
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
        max (Fin_101.eta_100 ((projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ))) - Fin_101.eta_100
            ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.local_matrix_mass ℓ (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)) (C.E.map_111 (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := local_matrix_mass_ne_top h_arg_12820 (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)) (C.E.map_111 (j + 1))
      (C.E.generated_polynomial_filtrations (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := fixed_pair_decomposition_prime_estimate h_arg_7634 h_arg_12781 uniform_number_field_tuple_estimate C ℓ s Q (j + 1) (a ℓ)
        ((projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (co_mul_vec_eq_map_of_real_mul_vec ℓ)
    rw [← (h_loc_371 j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (h_loc_371 j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (projective_interpolant C s Q).mul_volume_ball_le_lintegral_of_circle_average) * (R - (z v).mul_volume_ball_le_lintegral_of_circle_average) - isi_100
      (projective_interpolant C s Q).exists_maximal_ideal_of_valuation * isi_100 (z v).exists_maximal_ideal_of_valuation ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (Fin_101.eta_100 ((projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ))) - Fin_101.eta_100
            ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := h_arg_11885 A (projective_interpolant C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (exh_100 ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (Fin_101.eta_100 ((projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ))) - Fin_101.eta_100
            ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.local_matrix_mass ℓ (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)) (C.E.map_111 (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ =>
        mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (exh_100 ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ =>
      mul_le_mul_of_nonneg_left (comon v) (hx0 v))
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

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 NumberField

variable {A : MaskedCoefficientBounds} {ℓ : Nat.Primes}

private def atlas_prime_submodule (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (a : A.Pol_101) (i : ℕ) : (A.exi_101 ℓ).T.toint_102.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.exi_101 ℓ).T.o

private theorem prime_operator_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.Pol_101)
    {S S' : (A.exi_101 ℓ).T.toint_102.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem average_distance_le_annihilator_bound (S : A.M.Sub Unit) : A.B.disjoint_average_norm_dist_bounds ℓ S ≤ (A.exi_101 ℓ).T.o := by
  rw [A.B.pointwise_eq, ← (A.exi_101 ℓ).image_top_eq_power]
  exact (A.exi_101 ℓ).disjoint_average_norm_dist_bounds.mono le_top

private theorem singleton_matrix_mul_2 (b c : A.Pol_101) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit =>
        b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem unit_matrix_eq_smul_one (c : A.Pol_101) :
    integer_matrix_to_field (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [integer_matrix_to_field]

private theorem masked_prime_bound (c : A.Pol_101) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.disjoint_average_norm_dist_bounds ℓ S) ≤ A.B.disjoint_average_norm_dist_bounds ℓ S := by
  refine (A.B.matrix_bound ℓ _ S).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono ?_)
  rw [unit_matrix_eq_smul_one]
  exact (int_102.Sub.map_smul_le _ _ S).trans_eq (int_102.Sub.map_one_1 S)

private theorem map_pow_le_pow_2 (c : A.Pol_101) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.exi_101 ℓ).T.o ≤
    (A.exi_101 ℓ).T.o := by
  have h := masked_prime_bound (ℓ := ℓ) c ⊤
  rwa [A.B.pointwise_eq, (A.exi_101 ℓ).image_top_eq_power] at h

private theorem atlas_prime_submodule_antitone (a : A.Pol_101) {i j : ℕ} (h : i ≤ j) : atlas_prime_submodule A ℓ a j ≤
    atlas_prime_submodule A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [atlas_prime_submodule, atlas_prime_submodule, pow_add, ← singleton_matrix_mul_2, A.B.op_mul]
  exact prime_operator_mono _ (map_pow_le_pow_2 _)

private theorem prime_submodule_le_sup (a : A.Pol_101) {Z : ℕ → A.M.Sub Unit} (int_109 : Monotone Z) {i r : ℕ} (hi : i < r) :
    masked_prime_submodule A ℓ a Z r ≤ A.B.disjoint_average_norm_dist_bounds ℓ (Z i) ⊔ atlas_prime_submodule A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (atlas_prime_submodule_antitone a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((masked_prime_bound _ _).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono (int_109 hj)))
  · exact le_sup_of_le_right ((prime_operator_mono _ (average_distance_le_annihilator_bound _)).trans (atlas_prime_submodule_antitone a hj))

private theorem padic_val_norm_pow (a : A.Pol_101) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem measure_bound_of_norm_valuation (a : A.Pol_101) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ atlas_prime_submodule A ℓ a i) (atlas_prime_submodule A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * Fin_101.eta_100 S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * Fin_101.eta_100 S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
      (Fin_101.subspace_measure_nonneg_1 S)
  have scalar : ∀ n : ℕ, (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ S) (atlas_prime_submodule A ℓ a n) =
      ENNReal.ofReal (n * c) := by
    intro n
    rw [atlas_prime_submodule, A.B.scalar_test_bound ℓ (a ^ n) S (pow_ne_zero n ha), padic_val_norm_pow a n]
    simp only [c, MaskedCoefficientBounds.dim]
    ring_nf
  have hle : atlas_prime_submodule A ℓ a (i + 1) ≤ atlas_prime_submodule A ℓ a i :=
      atlas_prime_submodule_antitone a (Nat.le_succ i)
  have key := (A.exi_101 ℓ).T.rel_add (A := A.B.disjoint_average_norm_dist_bounds ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ atlas_prime_submodule A ℓ a i ⊓ atlas_prime_submodule A ℓ a (i + 1) =
      A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ atlas_prime_submodule A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.exi_101 ℓ).T.rel_inf_right, (A.exi_101 ℓ).T.rel_inf_right, ← e, (A.exi_101 ℓ).T.rel_inf_right, scalar, scalar,
      Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem local_multiplier_relation_bound (a : A.Pol_101) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (Fin_101.eta_100 U - Fin_101.eta_100 (Z i)) 0) ≤
      (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ atlas_prime_submodule A ℓ a i)
        (A.B.disjoint_average_norm_dist_bounds ℓ (Z i) ⊔ atlas_prime_submodule A ℓ a (i + 1)) := by
  set P := A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ atlas_prime_submodule A ℓ a i
  set Y := A.B.disjoint_average_norm_dist_bounds ℓ (Z i)
  set C := atlas_prime_submodule A ℓ a (i + 1)
  have wed_100 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
      div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  have hC : C ≤ atlas_prime_submodule A ℓ a i := atlas_prime_submodule_antitone a (Nat.le_succ i)
  have exi_200 := (A.exi_101 ℓ).T.rel_triangle_1 P (Y ⊓ atlas_prime_submodule A ℓ a i ⊔ C) C
  rw [(A.exi_101 ℓ).T.rel_sup_right_1, measure_bound_of_norm_valuation a ha U i, measure_bound_of_norm_valuation a ha (Z i) i] at exi_200
  have orbit_height : Y ⊓ atlas_prime_submodule A ℓ a i ⊔ C = (Y ⊔ C) ⊓ atlas_prime_submodule A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.exi_101 ℓ).T.rel P (Y ⊓ atlas_prime_submodule A ℓ a i ⊔ C) = (A.exi_101 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.exi_101 ℓ).T.rel_eq_of_inf_eq ?_
    rw [orbit_height, inf_comm (Y ⊔ C), ← inf_assoc,
        inf_eq_left.2 (inf_le_right : P ≤ atlas_prime_submodule A ℓ a i)]
  rw [hP] at exi_200
  refine le_trans ?_ (tsub_le_iff_right.2 exi_200)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg wed_100 (Fin_101.subspace_measure_nonneg_1 _))]
  rcases le_total (Fin_101.eta_100 U - Fin_101.eta_100 (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem ideal_divisibility_condition_holds : masked_prime_rel_lower_bound := by
  intro A ℓ a Z r U ha int_109
  set X := masked_prime_submodule A ℓ a Z r
  set V := A.B.disjoint_average_norm_dist_bounds ℓ U
  set W : ℕ → (A.exi_101 ℓ).T.toint_102.Sub Unit := fun i => V ⊓ (X ⊔ atlas_prime_submodule A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i :=
      fun h => inf_le_inf_left _ (sup_le_sup_left (atlas_prime_submodule_antitone a h) _)
  have chain : ∀ n, (A.exi_101 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n,
      (A.exi_101 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.exi_101 ℓ).T.ree_100 le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih,
                     (A.exi_101 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max
      (Fin_101.eta_100 U - Fin_101.eta_100 (Z i)) 0) ≤
      (A.exi_101 ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ atlas_prime_submodule A ℓ a (i + 1) ≤ X ⊔ atlas_prime_submodule A ℓ a i :=
      sup_le_sup_left (atlas_prime_submodule_antitone a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ atlas_prime_submodule A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.exi_101 ℓ).T.rel_inf_right]
    refine (local_multiplier_relation_bound a ha Z i U).trans ((A.exi_101 ℓ).T.integral_criterion_of_unit_scaling (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (prime_submodule_le_sup a int_109 hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : atlas_prime_submodule A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.exi_101 ℓ).T.rel (W 0) (W r) = (A.exi_101 ℓ).T.rel (W 0) X := by
    refine (A.exi_101 ℓ).T.rel_eq_of_inf_eq ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have wed_100 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg wed_100 (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.exi_101 ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.exi_101 ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.exi_101 ℓ).T.rel_monotone_left inf_le_left X

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace prime_family_of_matrix_bound
variable {A : MaskedCoefficientBounds}

theorem binary_monomial_entry_bound {s : A.Pol_101} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ)
    (i : Fin (j + 1)) :
    lie_hom_of_commutator (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1) () i) ≤ j * Real.log Q := by
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have linear_forms_height_1 : house ((Q : A.Pol_101) : A.F) = Q := by
    rw [show ((Q : A.Pol_101) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1) () i : A.Pol_101) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [weighted_atlas_transform.binary_monomial_row, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.Pol_101) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.Pol_101) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [linear_forms_height_1, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [lie_hom_of_commutator, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_loc_3705) key)

theorem integer_matrix_to_field_mul {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.Pol_101) (b : Matrix κ ι A.Pol_101) :
    integer_matrix_to_field (a * b) = integer_matrix_to_field a * integer_matrix_to_field b :=
  Matrix.map_mul

theorem integer_matrix_to_field_cast_int_matrix {ι κ : Type} (t : Matrix κ ι ℤ) : integer_matrix_to_field (cast_int_matrix A.Pol_101 t) = cast_int_matrix A.F t := by
  ext k i
  simp [cast_int_matrix, integer_matrix_to_field]

theorem binary_monomial_zero_one (e : ℕ) : weighted_atlas_transform.binary_monomial_row ((0 : A.Pol_101), (1 : A.Pol_101)) e =
    cast_int_matrix A.Pol_101 (weighted_atlas_transform.binary_monomial_row ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [weighted_atlas_transform.binary_monomial_row, cast_int_matrix]

theorem binary_monomial_pairing_bound (homogeneous_component_mem_move : coprime_linear_form_matrix_transform) (h_loc_19495 : SharpPairingEstimates A) {q : Nat.Primes} {n : A.X q}
    (h_loc_9197 : A.B.ValuationPatchCover q n) {s : A.Pol_101} {Q j : ℕ} (hc : IsCoprime s (Q : A.Pol_101))
    (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.local_matrix_mass q (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)) S ≠ ∞) :
    A.B.local_subspace_mass q S n ≤ A.B.local_subspace_mass q (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)))
        (⊥ : A.M.Sub Unit)) n +
      A.B.local_subspace_mass q (S.map (integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.local_matrix_mass q (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := homogeneous_component_mem_move A.Pol_101 s Q hc
  obtain ⟨hinv, exi_115, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := weighted_atlas_transform.binary_monomial_row ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (integer_matrix_to_field (m (j + 1)))
  have ht' : t = cast_int_matrix A.Pol_101 e₀ * m (j + 1) := by rw [exi_115, binary_monomial_zero_one]
  have h_loc_7392 : integer_matrix_to_field t = cast_int_matrix A.F e₀ * integer_matrix_to_field (m (j + 1)) := by
    rw [ht', integer_matrix_to_field_mul, integer_matrix_to_field_cast_int_matrix]
  have himage : (S.map (integer_matrix_to_field t) : A.M.Sub Unit) = S₁.map (cast_int_matrix A.F e₀) := by
    rw [h_loc_7392, int_102.Sub.ring_map_comp_compatible]
  have h_loc_22339 : (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field t) (⊥ : A.M.Sub Unit)).map (integer_matrix_to_field (m (j + 1))) =
      S₁ ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [h_loc_7392, ← int_102.Sub.matrix_pullback_comp, int_102.Sub.map_inf_comap]
  have hS := h_loc_19495.1.matrix_sum_identity q (m (j + 1)) (m' (j + 1)) S n hinv h_loc_9197
  have hK := h_loc_19495.1.matrix_sum_identity q (m (j + 1)) (m' (j + 1))
      (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field t) (⊥ : A.M.Sub Unit)) n
    hinv h_loc_9197
  rw [h_loc_22339] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.disjoint_average_norm_dist_bounds q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.pointwise_eq, (A.exi_101 q).local_image_bot]
  have h_loc_13703 : A.B.disjoint_average_norm_dist_bounds q (S₁ ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.disjoint_average_norm_dist_bounds q S₁ ⊓ int_102.Sub.exi_108 e₀ ⊥ := by
    rw [A.B.local_lattice_map_eq_inf, hbot]
  have hle : (A.B.disjoint_average_norm_dist_bounds q S₁).map e₀ ≤ A.B.disjoint_average_norm_dist_bounds q (S₁.map (cast_int_matrix A.F e₀)) := by
    have h := A.B.matrix_bound q (cast_int_matrix A.Pol_101 e₀) S₁
    rwa [A.B.matrix_identity_at_prime, integer_matrix_to_field_cast_int_matrix] at h
  have pri_108 : A.B.op q t (A.B.disjoint_average_norm_dist_bounds q S) ≤ (A.B.disjoint_average_norm_dist_bounds q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.matrix_identity_at_prime]
    exact int_102.Sub.map_monomial_1 _ (A.B.matrix_bound q _ S)
  have hrel : (A.exi_101 q).T.rel (A.B.disjoint_average_norm_dist_bounds q (S₁.map (cast_int_matrix A.F e₀))) ((A.B.disjoint_average_norm_dist_bounds q S₁).map e₀) ≤
      A.B.local_matrix_mass q t S := by
    rw [PrimeLocalModels.local_matrix_mass, himage]
    exact MatrixSubspaces_1.rel_antitone_right_1 _ _ pri_108
  have h_loc_3471 := Closed_1.relative_subobject_weight_le e₀ (A.B.prime_congruence_1 q S₁).1 (h_loc_13703 ▸ (A.B.prime_congruence_1 q _).1)
    (A.B.prime_congruence_1 q (S₁.map (cast_int_matrix A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [PrimeLocalModels.local_subspace_mass]
  rw [h_loc_13703]
  linarith [ENNReal.toReal_mono hfin hrel]

end prime_family_of_matrix_bound

open prime_family_of_matrix_bound in
theorem prime_family_of_matrix_estimate : prime_family_of_matrix_bound := by
  intro homogeneous_component_mem_move A q n s Q j S 𝔓 h_loc_19495 h_loc_9197 hQ hc hs h_loc_15247 hq t
  obtain ⟨eva_108, hvol⟩ := h_loc_19495.2 t S (j * Real.log Q) (insert q 𝔓) h_loc_15247
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => binary_monomial_entry_bound hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := binary_monomial_pairing_bound homogeneous_component_mem_move h_loc_19495 h_loc_9197 hc S (eva_108 q)
  have hlg : Fin_101.eta_100 (S.map (integer_matrix_to_field t) : A.M.Sub Unit) ≤ 1 := by
    have h := Fin_101.subspace_measure_strict_mono.monotone (le_top : (S.map (integer_matrix_to_field t) : A.M.Sub Unit) ≤ ⊤)
    rwa [Fin_101.rank_top_eq_card, Fintype.card_unit, Nat.cast_one, one_mul, A.paired_integrals_eq_diagonal] at h
  have h_le_3117 : 0 ≤ number_field_height_constant A.F := by unfold number_field_height_constant; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left h_le_3117 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [masked_submodule_weight, indexed_number_field_real_constant]
  push_cast at hvol ⊢
  nlinarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

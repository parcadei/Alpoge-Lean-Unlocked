import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

open HahnSeries (single)

variable {R : Type} [CommRing R]

private def laurent_order_condition (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem laurent_order_condition.mono {N N' : ℕ} {y : R⸨X⸩} (h : laurent_order_condition N y) (hN : N ≤ N') :
    laurent_order_condition N' y := fun k hk => h k (hN.trans hk)

private theorem laurent_order_condition.local_approximation_of_place_bounds {N : ℕ} {y : R⸨X⸩} (h : laurent_order_condition N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem exists_laurent_bound (y : R⸨X⸩) : ∃ N, laurent_order_condition N y := by
  refine ⟨(-y.order).toNat + 1, fun k hk => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  omega

private theorem series_condition_map {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : laurent_order_condition N y) : laurent_order_condition N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.local_approximation_of_place_bounds m (by omega)).1 _ (by omega)

private theorem order_bound_of_unit_multiplier {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : laurent_order_condition N (Φ y)) : laurent_order_condition N y := by
  intro k hk
  by_contra eva_108
  have hy0 : y ≠ 0 := fun h => eva_108 (by simp [h])
  have hle := HahnSeries.order_le_of_coeff_ne_zero eva_108
  have h1 := (hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
  have h2 := hy.local_approximation_of_place_bounds y.order (by omega)
  rw [h2, eq_comm, Units.mul_right_eq_zero, HahnSeries.coeff_order_eq_zero] at h1
  exact hy0 h1

private theorem count_nongaps {g : ℕ} {G : Finset ℕ} (hG : bounded_triple g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem infinite_complement (G : Finset ℕ) : (Set.ofPred (· ∉ G)).Infinite :=
  G.finite_toSet.infinite_compl

private theorem nth_complement_not_mem (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite (infinite_complement G) n

private theorem nth_complement_lt_twice_genus_1 {g : ℕ} {G : Finset ℕ} (hG : bounded_triple g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [count_nongaps hG]; exact a.2)

private theorem nth_compl_eq_iff {g : ℕ} (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective (infinite_complement G)).eq_iff.trans Fin.val_inj

private theorem exists_nth_nongap {g : ℕ} {G : Finset ℕ} (hG : bounded_triple g G) {k : ℕ} (hk : k ∉ G)
    (valuation_condition_of_analytic_hypotheses : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, count_nongaps hG ▸ Nat.count_strict_mono hk valuation_condition_of_analytic_hypotheses⟩, Nat.nth_count hk⟩

variable {g : ℕ}

private theorem bounded_triple_of_normalized_basis {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) : bounded_triple g C.card_mul_error_le :=
  ⟨hC.card, hC.range⟩

private theorem family_mem_ring (C : FixedPairDecomposition R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

private theorem gap_basis_coeff_self {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {j : ℕ} (hj : j ∉ C.card_mul_error_le) :
    (C.f j).coeff (-(j : ℤ)) = 1 := by
  simp [hC.exists_optimal_coeff_minor j hj j hj]

private theorem basis_truncation_of_not_mem {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {j N : ℕ} (hj : j ∉ C.card_mul_error_le)
    (h_le_4657 : j < N) (hN : 2 * g ≤ N) : laurent_order_condition N (C.f j) := by
  intro k hk
  have hk' : k ∉ C.card_mul_error_le := fun h => by have := (hC.range k h).2; omega
  have hjk : k ≠ j := by omega
  simp [hC.exists_optimal_coeff_minor j hj k hk', hjk]

private theorem eq_zero_of_laurent_coeff_vanishing {C : FixedPairDecomposition R g} (hB : absolute_polynomial_bound) (hC : C.theta_value_entry_nonvanishing) {y : R⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ k ∉ C.card_mul_error_le, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  rw [((hB R g C hC).1 y).1 hy]
  have : (fun l : ℕ => y.coeff (-(l : ℤ)) • C.f l) = fun _ => 0 := by
    funext l
    by_cases hl : l ∈ C.card_mul_error_le
    · rw [hC.zero l hl, smul_zero]
    · rw [h l hl, zero_smul]
  rw [this, finsum_zero]

private theorem gap_basis_expansion {C : FixedPairDecomposition R g} (hB : absolute_polynomial_bound) (hC : C.theta_value_entry_nonvanishing) {x : R⸨X⸩}
    (hx : x ∈ C.ring) (hxl : laurent_order_condition (2 * g) x) :
    x = ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.card_mul_error_le) a : ℤ)) • C.f (Nat.nth (· ∉ C.card_mul_error_le) a) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_laurent_coeff_vanishing hB hC (sub_mem hx (sum_mem fun a _ =>
    Genus_1.smul_mem_subalgebra _ _ (family_mem_ring C _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases valuation_condition_of_analytic_hypotheses : k < 2 * g
  · obtain ⟨b, rfl⟩ := exists_nth_nongap (bounded_triple_of_normalized_basis hC) hk valuation_condition_of_analytic_hypotheses
    rw [Finset.sum_eq_single b, gap_basis_coeff_self hC (nth_complement_not_mem _ _), mul_one, sub_self]
    · intro a _ hab
      rw [hC.exists_optimal_coeff_minor _ (nth_complement_not_mem _ _) _ (nth_complement_not_mem _ _), ite_eq_right, mul_zero]
      exact fun h => hab ((nth_compl_eq_iff _).1 h).symm
    · exact fun h => absurd (Finset.mem_univ b) h
  · rw [not_lt] at valuation_condition_of_analytic_hypotheses
    rw [hxl k valuation_condition_of_analytic_hypotheses, Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [basis_truncation_of_not_mem hC (nth_complement_not_mem _ _) (nth_complement_lt_twice_genus_1 (bounded_triple_of_normalized_basis hC) a) le_rfl k valuation_condition_of_analytic_hypotheses, mul_zero]

section PhasedCongruenceEquiv

variable {C : FixedPairDecomposition R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {S : Finset ℕ}

private def series_equivalence_matrix (C : FixedPairDecomposition R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.card_mul_error_le) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem laurent_functional_eq_det : C.laurent_finite_functional Φ S = (series_equivalence_matrix C Φ S).det := rfl

private theorem coeff_map_gap_matrix (hB : absolute_polynomial_bound) (hC : C.theta_value_entry_nonvanishing) {x : R⸨X⸩} (hx : x ∈ C.ring)
    (hxl : laurent_order_condition (2 * g) x) (b : Fin g) :
    (Φ x).coeff (-(Nat.nth (· ∉ S) b : ℤ)) =
      ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.card_mul_error_le) a : ℤ)) * series_equivalence_matrix C Φ S a b := by
  conv_lhs => rw [gap_basis_expansion hB hC hx hxl]
  rw [map_sum, HahnSeries.coeff_sum]
  simp only [Genus_1.series_equiv_map_smul, HahnSeries.coeff_smul, smul_eq_mul, series_equivalence_matrix, Matrix.of_apply]

private theorem mem_map_iff_linear_tests {y : R⸨X⸩} :
    y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) ↔ ∃ x ∈ C.ring, Φ x = y := by
  simp [Subalgebra.mem_map]

private theorem eq_zero_of_coeff_zero_off_gaps (hB : absolute_polynomial_bound) (hC : C.theta_value_entry_nonvanishing) (hΦ : has_unit_multiplier μ Φ)
    (hS : bounded_triple g S) (dif_105 : IsUnit (series_equivalence_matrix C Φ S).det) {y : R⸨X⸩}
    (hy : y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) (h : ∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  obtain ⟨x, hx, rfl⟩ := mem_map_iff_linear_tests.1 hy
  have uniform_points_of_field_descent : laurent_order_condition (2 * g) (Φ x) := fun k hk =>
    h k fun h_mem_802 => by have := (hS.2 k h_mem_802).2; omega
  have hxl := order_bound_of_unit_multiplier hΦ uniform_points_of_field_descent
  set c : Fin g → R := fun a => x.coeff (-(Nat.nth (· ∉ C.card_mul_error_le) a : ℤ)) with hc
  have hcM : Matrix.vecMul c (series_equivalence_matrix C Φ S) = 0 := by
    funext b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, hc]
    rw [← coeff_map_gap_matrix hB hC hx hxl b]
    exact h _ (nth_complement_not_mem _ _)
  have hc0 : c = 0 := by
    have := congrArg (fun v => Matrix.vecMul v (series_equivalence_matrix C Φ S)⁻¹) hcM
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ dif_105] using this
  have hca : ∀ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.card_mul_error_le) a : ℤ)) = 0 := fun a => congrFun hc0 a
  rw [gap_basis_expansion hB hC hx hxl]
  simp [hca]

private theorem exists_matching_coeffs_off_gaps (hC : C.theta_value_entry_nonvanishing) (hΦ : has_unit_multiplier μ Φ)
    (hS : bounded_triple g S) (dif_105 : IsUnit (series_equivalence_matrix C Φ S).det) (z : R⸨X⸩) :
    ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) := by
  suffices key : ∀ d : ℕ, ∀ z : R⸨X⸩, laurent_order_condition (2 * g + d) z →
      ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) by
    obtain ⟨N, hN⟩ := exists_laurent_bound z
    exact key N z (hN.mono (by omega))
  intro d
  induction d with
  | zero =>
    intro z hz
    set M := series_equivalence_matrix C Φ S
    set c : Fin g → R := Matrix.vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ with hc
    refine ⟨∑ a, c a • Φ (C.f (Nat.nth (· ∉ C.card_mul_error_le) a)), sum_mem fun a _ =>
      Genus_1.smul_mem_subalgebra _ _ (mem_map_iff_linear_tests.2 ⟨_, family_mem_ring C _, rfl⟩), fun k hk => ?_⟩
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases valuation_condition_of_analytic_hypotheses : k < 2 * g
    · obtain ⟨b, rfl⟩ := exists_nth_nongap hS hk valuation_condition_of_analytic_hypotheses
      have := congrFun (Matrix.vecMul_vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ M) b
      rw [Matrix.nonsing_inv_mul _ dif_105, Matrix.vecMul_one] at this
      rw [← this, ← hc]
      rfl
    · rw [not_lt] at valuation_condition_of_analytic_hypotheses
      rw [hz k (by omega), Finset.sum_eq_zero]
      intro a _
      rw [series_condition_map hΦ (basis_truncation_of_not_mem hC (nth_complement_not_mem _ _) (nth_complement_lt_twice_genus_1 (bounded_triple_of_normalized_basis hC) a) le_rfl) k valuation_condition_of_analytic_hypotheses,
        mul_zero]
  | succ d ih =>
    intro z hz
    set j := 2 * g + d with h_loc_22285
    have hj : j ∉ C.card_mul_error_le := fun h => by have := (hC.range j h).2; omega
    have h_loc_7991 := basis_truncation_of_not_mem hC hj (Nat.lt_succ_self j) (by omega)
    have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = ((μ ^ (-(j : ℤ)) : Rˣ) : R) := by
      rw [(hΦ (-(j : ℤ)) (C.f j) fun m hm => h_loc_7991.local_approximation_of_place_bounds m (by push_cast; omega)).2,
        gap_basis_coeff_self hC hj, mul_one]
    set u := (z.coeff (-(j : ℤ)) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f j) with hu
    have hw : laurent_order_condition (2 * g + d) (z - u) := by
      intro k hk
      rw [HahnSeries.coeff_sub, hu, HahnSeries.coeff_smul, smul_eq_mul]
      rcases hk.eq_or_lt with h | h
      · rw [← h, hlead, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, mul_one, sub_self]
      · rw [hz k (by omega), series_condition_map hΦ h_loc_7991 k (by omega), mul_zero, sub_zero]
    obtain ⟨y, hy, hyz⟩ := ih (z - u) hw
    refine ⟨y + u, add_mem hy (Genus_1.smul_mem_subalgebra _ _
      (mem_map_iff_linear_tests.2 ⟨_, family_mem_ring C _, rfl⟩)), fun k hk => ?_⟩
    rw [HahnSeries.coeff_add, hyz k hk, HahnSeries.coeff_sub, sub_add_cancel]

private theorem exists_ordered_gap_basis_iso (hB : absolute_polynomial_bound) (hC : C.theta_value_entry_nonvanishing) (hΦ : has_unit_multiplier μ Φ)
    (hS : bounded_triple g S) (dif_105 : IsUnit (series_equivalence_matrix C Φ S).det) :
    ∃ C' : FixedPairDecomposition R g, C'.theta_value_entry_nonvanishing ∧ C'.card_mul_error_le = S ∧ C.OrderedFamilyIso C' μ Φ := by
  set B := C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) with h_arg_4920
  have hex := exists_matching_coeffs_off_gaps hC hΦ hS dif_105
  have house_zero_2 : ∀ y ∈ B, (∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) → y = 0 :=
    fun y hy h => eq_zero_of_coeff_zero_off_gaps hB hC hΦ hS dif_105 hy h
  set f' : ℕ → R⸨X⸩ := fun l => if l ∈ S then 0 else Classical.choose (hex (single (-(l : ℤ)) 1))
    with hf'
  have hmem : ∀ l, f' l ∈ B := by
    intro l
    simp only [hf']
    split_ifs
    · exact zero_mem _
    · exact (Classical.choose_spec (hex (single (-(l : ℤ)) 1))).1
  have hS0 : ∀ l ∈ S, f' l = 0 := fun l hl => by simp [hf', hl]
  have hcoeff : ∀ l ∉ S, ∀ k ∉ S, (f' l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
    intro l hl k hk
    simp only [hf', ite_eq_right hl]
    rw [(Classical.choose_spec (hex (single (-(l : ℤ)) 1))).2 k hk, HahnSeries.coeff_single]
    by_cases exists_compatible_local_transform : k = l
    · subst exists_compatible_local_transform; simp
    · rw [ite_eq_right exists_compatible_local_transform, ite_eq_right (by omega)]
  have h_loc_19942 : ∀ y ∈ B, ∀ N, laurent_order_condition N y →
      y = ∑ k ∈ Finset.range N, y.coeff (-(k : ℤ)) • f' k := by
    intro y hy N hN
    rw [← sub_eq_zero]
    refine house_zero_2 _ (sub_mem hy (sum_mem fun k _ => Genus_1.smul_mem_subalgebra _ _ (hmem k)))
      fun k hk => ?_
    have h_loc_5629 : ∀ l : ℕ, y.coeff (-(l : ℤ)) * (f' l).coeff (-(k : ℤ)) =
        if k = l then y.coeff (-(k : ℤ)) else 0 := by
      intro l
      by_cases hl : l ∈ S
      · rw [hS0 l hl, HahnSeries.coeff_zero, mul_zero, ite_eq_right]
        rintro rfl
        exact hk hl
      · rw [hcoeff l hl k hk]
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul, h_loc_5629, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · exact sub_self _
    · rw [hN k (by omega), sub_zero]
  have h_loc_16034 : B = Algebra.adjoin R (Set.range f') := by
    refine le_antisymm (fun y hy => ?_) (Algebra.adjoin_le (Set.range_subset_iff.2 hmem))
    obtain ⟨N, hN⟩ := exists_laurent_bound y
    rw [h_loc_19942 y hy N hN]
    exact sum_mem fun k _ => Genus_1.smul_mem_subalgebra _ _ (Algebra.subset_adjoin (Set.mem_range_self k))
  have h0 : (0 : ℕ) ∉ S := fun h => by have := (hS.2 0 h).1; omega
  refine ⟨⟨S, f'⟩, ⟨hS.1, hS.2, ?_, hS0, hcoeff, fun i j => ?_⟩, rfl, hΦ, h_loc_16034⟩
  · rw [← sub_eq_zero]
    refine house_zero_2 _ (sub_mem (hmem 0) (one_mem _)) fun k hk => ?_
    rw [HahnSeries.coeff_sub, hcoeff 0 h0 k hk, HahnSeries.coeff_one]
    by_cases matrix_comparison_of_local_data : k = 0
    · subst matrix_comparison_of_local_data; simp
    · rw [ite_eq_right matrix_comparison_of_local_data, ite_eq_right (by omega), sub_zero]
  · obtain ⟨N, hN⟩ := exists_laurent_bound (f' i * f' j)
    rw [h_loc_19942 _ (mul_mem (hmem i) (hmem j)) N hN]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self k))

private theorem is_unit_det_of_ordered_iso (hB : absolute_polynomial_bound) (hC : C.theta_value_entry_nonvanishing) (hΦ : has_unit_multiplier μ Φ)
    (hS : bounded_triple g S) {C' : FixedPairDecomposition R g} (hC' : C'.theta_value_entry_nonvanishing) (h_loc_11985 : C'.card_mul_error_le = S)
    (hiso : C.OrderedFamilyIso C' μ Φ) : IsUnit (series_equivalence_matrix C Φ S).det := by
  have hex : ∀ b : Fin g, ∃ x ∈ C.ring, Φ x = C'.f (Nat.nth (· ∉ S) b) := fun b =>
    mem_map_iff_linear_tests.1 (hiso.2 ▸ family_mem_ring C' _)
  choose x hx h_mem_1660 using hex
  have hnot : ∀ b : Fin g, Nat.nth (· ∉ S) b ∉ C'.card_mul_error_le := fun b => h_loc_11985 ▸ nth_complement_not_mem S b
  have hxl : ∀ b, laurent_order_condition (2 * g) (x b) := fun b => order_bound_of_unit_multiplier hΦ
    (h_mem_1660 b ▸ basis_truncation_of_not_mem hC' (hnot b) (nth_complement_lt_twice_genus_1 hS b) le_rfl)
  refine Matrix.isUnit_det_of_left_inverse
    (B := Matrix.of fun b a => (x b).coeff (-(Nat.nth (· ∉ C.card_mul_error_le) a : ℤ))) ?_
  ext b b'
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← coeff_map_gap_matrix hB hC (hx b) (hxl b) b', h_mem_1660 b, hC'.exists_optimal_coeff_minor _ (hnot b) _ (hnot b'),
    Matrix.one_apply]
  by_cases h_ne_zero_1195 : b = b'
  · subst h_ne_zero_1195
    simp
  · have eva_108 : Nat.nth (· ∉ S) b' ≠ Nat.nth (· ∉ S) b := fun h => h_ne_zero_1195 ((nth_compl_eq_iff S).1 h).symm
    simp [h_ne_zero_1195, eva_108]

end PhasedCongruenceEquiv

theorem finite_matrix_submodule_condition : phased_congruence_of_interpolation := by
  intro _ hB R _ g C μ Φ S hC hΦ hS
  rw [laurent_functional_eq_det]
  exact ⟨exists_ordered_gap_basis_iso hB hC hΦ hS, fun ⟨C', hC', h_loc_11985, hiso⟩ =>
    is_unit_det_of_ordered_iso hB hC hΦ hS hC' h_loc_11985 hiso⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

import P.ModelLiftingPrinciples_M15797

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition

open OppositeUnipotentFactorization
open HahnSeries (single)

section Exponential

private theorem succ_succ_sq_le_ex (y : ℕ) : (y + 2) ^ 2 ≤ ex y :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem eight_mul_le_ex (y : ℕ) : 8 * y ≤ ex y := by
  have := succ_succ_sq_le_ex y
  zify at this ⊢
  nlinarith [sq_nonneg ((y : ℤ) - 2)]

private theorem genus_bound_monotone : Monotone ex := fun x y h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem iterate_ex_mono (s : ℕ) {m n : ℕ} (h : m ≤ n) : ex^[m] s ≤ ex^[n] s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    have := eight_mul_le_ex (ex^[n] s)
    omega

end Exponential

variable {R : Type} [CommRing R] {g : ℕ}

section derivation_place_condition

private def laurent_order_condition (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem laurent_order_condition.local_approximation_of_place_bounds {N : ℕ} {y : R⸨X⸩} (h : laurent_order_condition N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem series_condition_map {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : laurent_order_condition N y) : laurent_order_condition N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.local_approximation_of_place_bounds m (by omega)).1 _ (by omega)

private theorem count_nongaps {G : Finset ℕ} (hG : bounded_triple g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem nth_complement_not_mem (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite G.finite_toSet.infinite_compl n

private theorem nth_complement_lt_twice_genus_1 {G : Finset ℕ} (hG : bounded_triple g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [count_nongaps hG]; exact a.2)

private theorem nth_compl_eq_iff (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective G.finite_toSet.infinite_compl).eq_iff.trans Fin.val_inj

private theorem exists_nth_nongap {G : Finset ℕ} (hG : bounded_triple g G) {k : ℕ} (hk : k ∉ G)
    (valuation_condition_of_analytic_hypotheses : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, count_nongaps hG ▸ Nat.count_strict_mono hk valuation_condition_of_analytic_hypotheses⟩, Nat.nth_count hk⟩

private theorem bounded_triple_of_normalized_basis {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) : bounded_triple g C.card_mul_error_le :=
  ⟨hC.card, hC.range⟩

private theorem family_mem_ring (C : FixedPairDecomposition R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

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

private theorem principal_part_coeff {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (l : ℕ) {k : ℕ} (hk : k ∉ C.card_mul_error_le) :
    (C.f l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
  by_cases hl : l ∈ C.card_mul_error_le
  · rw [hC.zero l hl, HahnSeries.coeff_zero]
    split_ifs with h
    · subst h
      exact absurd hl hk
    · rfl
  · exact hC.exists_optimal_coeff_minor l hl k hk

end derivation_place_condition

section ideal_growth_bound

private theorem mul_coeff_zero_of_outside_bound {x y : R⸨X⸩} {a b : ℤ} (hx : ∀ n < a, x.coeff n = 0)
    (hy : ∀ n < b, y.coeff n = 0) : ∀ n < a + b, (x * y).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : weighted_polynomial_degree.1 < a
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

private theorem derivative_coeff_eq_zero_of_le {y : R⸨X⸩} {a : ℤ} (hy : ∀ n < a, y.coeff n = 0) :
    ∀ n < a - 1, (LaurentSeries.derivative R y).coeff n = 0 := by
  intro n hn
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by push_cast; omega), smul_zero]

end ideal_growth_bound

section Identities

variable {C C' : FixedPairDecomposition R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private def series_equivalence_matrix (C : FixedPairDecomposition R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.card_mul_error_le) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem map_basis_mem_ring {μ : Rˣ} (hiso : C.OrderedFamilyIso C' μ Φ) (l : ℕ) : Φ (C.f l) ∈ C'.ring := by
  rw [← hiso.2]
  exact Subalgebra.mem_map.2 ⟨_, family_mem_ring C l, rfl⟩

private theorem adjugate_mul_vec_apply (hB : absolute_polynomial_bound) (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing) (hiso : C.OrderedFamilyIso C' 1 Φ)
    {t : R} (ht : C.laurent_finite_functional Φ C'.card_mul_error_le * t = 1) (b : Fin g) :
    C'.f (Nat.nth (· ∉ C'.card_mul_error_le) b) = ∑ a : Fin g,
      (t * (series_equivalence_matrix C Φ C'.card_mul_error_le).adjugate b a) • Φ (C.f (Nat.nth (· ∉ C.card_mul_error_le) a)) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_laurent_coeff_vanishing hB hC' (sub_mem (family_mem_ring C' _) (sum_mem fun a _ =>
    Genus_1.smul_mem_subalgebra _ _ (map_basis_mem_ring hiso _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases valuation_condition_of_analytic_hypotheses : k < 2 * g
  · obtain ⟨b', rfl⟩ := exists_nth_nongap (bounded_triple_of_normalized_basis hC') hk valuation_condition_of_analytic_hypotheses
    have hM : ∑ a : Fin g, t * (series_equivalence_matrix C Φ C'.card_mul_error_le).adjugate b a *
        (Φ (C.f (Nat.nth (· ∉ C.card_mul_error_le) a))).coeff (-(Nat.nth (· ∉ C'.card_mul_error_le) b' : ℤ)) =
        t * ((series_equivalence_matrix C Φ C'.card_mul_error_le).adjugate * series_equivalence_matrix C Φ C'.card_mul_error_le) b b' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [series_equivalence_matrix, Matrix.of_apply, mul_assoc]
    rw [hM, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← mul_assoc,
      mul_comm t, show (series_equivalence_matrix C Φ C'.card_mul_error_le).det = C.laurent_finite_functional Φ C'.card_mul_error_le from rfl, ht, one_mul,
      principal_part_coeff hC' _ (nth_complement_not_mem _ _), sub_eq_zero]
    exact if_congr ((nth_compl_eq_iff _).trans eq_comm) rfl rfl
  · rw [not_lt] at valuation_condition_of_analytic_hypotheses
    rw [basis_truncation_of_not_mem hC' (nth_complement_not_mem _ _) (nth_complement_lt_twice_genus_1 (bounded_triple_of_normalized_basis hC') b) le_rfl k valuation_condition_of_analytic_hypotheses,
      Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [series_condition_map hiso.1 (basis_truncation_of_not_mem hC (nth_complement_not_mem _ _)
      (nth_complement_lt_twice_genus_1 (bounded_triple_of_normalized_basis hC) a) le_rfl) k valuation_condition_of_analytic_hypotheses, mul_zero]

private theorem normalized_section_eq_sub_sum (hB : absolute_polynomial_bound) (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing) (hiso : C.OrderedFamilyIso C' 1 Φ)
    {j : ℕ} (hj : 2 * g ≤ j) :
    C'.f j = Φ (C.f j) - ∑ l ∈ Finset.range j, (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l := by
  have h_loc_8782 : j ∉ C.card_mul_error_le := fun h => by have := (hC.range j h).2; omega
  have h_lt_1063 : j ∉ C'.card_mul_error_le := fun h => by have := (hC'.range j h).2; omega
  have h_loc_7991 := basis_truncation_of_not_mem hC h_loc_8782 (Nat.lt_succ_self j) (by omega)
  have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = 1 := by
    rw [(hiso.1 (-(j : ℤ)) (C.f j) fun m hm => h_loc_7991.local_approximation_of_place_bounds m (by push_cast; omega)).2,
      principal_part_coeff hC j h_loc_8782]
    simp
  rw [← sub_eq_zero]
  refine eq_zero_of_laurent_coeff_vanishing hB hC' (sub_mem (family_mem_ring C' _) (sub_mem (map_basis_mem_ring hiso _)
    (sum_mem fun l _ => Genus_1.smul_mem_subalgebra _ _ (family_mem_ring C' _)))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, principal_part_coeff hC' _ hk, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  rcases lt_trichotomy k j with h | rfl | h
  · simp [h, h.ne]
  · simp [hlead]
  · simp [h.ne', show ¬k < j by omega, series_condition_map hiso.1 h_loc_7991 k h]

end Identities

section Bounds

variable {ν : RingSeminorm R} {C C' : FixedPairDecomposition R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {s : ℕ} {t : R}

private theorem normalized_inverse_zero (ν : RingSeminorm R) (s : ℕ) : has_normalized_inverse_data ν s 0 :=
  ⟨fun _ _ => HahnSeries.coeff_zero, fun w => by rw [HahnSeries.coeff_zero, map_zero]; positivity⟩

private theorem le_two_pow_of_le {n m : ℕ} (h : n ≤ m) : n ≤ 2 ^ m :=
  h.trans (Nat.lt_two_pow_self).le

private theorem section_bound_of_det_inverse (hB : absolute_polynomial_bound) (hL : dedekind_domain_arithmetic_condition_2) (h_loc_14326 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing) (hiso : C.OrderedFamilyIso C' 1 Φ) (ht : C.laurent_finite_functional Φ C'.card_mul_error_le * t = 1)
    (h_le_616 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν s (Φ (C.f j))) (b : Fin g) :
    has_normalized_inverse_data ν (ex^[3] s) (C'.f (Nat.nth (· ∉ C'.card_mul_error_le) b)) := by
  obtain ⟨-, hy, hsum, -, dif_105⟩ := hL R ν h_loc_14326
  set σ := 2 * ex (ex s) with hσ
  have hs1 : s ≤ ex s := by have := eight_mul_le_ex s; omega
  have det_eq_weight_two_minor : ex s ≤ ex (ex s) := by have := eight_mul_le_ex (ex s); omega
  have h_le_98 : ∀ a : Fin g, has_normalized_inverse_data ν s (Φ (C.f (Nat.nth (· ∉ C.card_mul_error_le) a))) := fun a =>
    hΦ _ (by have := nth_complement_lt_twice_genus_1 (bounded_triple_of_normalized_basis hC) a; omega)
  have hM : ∀ a b', ν (series_equivalence_matrix C Φ C'.card_mul_error_le a b') ≤ 2 ^ ex s := fun a b' =>
    (hy s _ (h_le_98 a)).2.2.2.2.2 _ (by omega)
  have hadj := (dif_105 (Fin g) (series_equivalence_matrix C Φ C'.card_mul_error_le) (ex s) (by simp; omega) hM).2
  have h_loc_16179 : ∀ a, ν (t * (series_equivalence_matrix C Φ C'.card_mul_error_le).adjugate b a) ≤ 2 ^ σ := fun a => by
    calc ν (t * _) ≤ ν t * ν _ := map_mul_le_mul ν _ _
      _ ≤ 2 ^ s * 2 ^ ex (ex s) := mul_le_mul h_le_616 (hadj b a) (apply_nonneg ν _) (by positivity)
      _ = 2 ^ (s + ex (ex s)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ σ := pow_le_pow_right₀ one_le_two (by omega)
  rw [adjugate_mul_vec_apply hB hC hC' hiso ht b]
  have h4 := hsum (Fin g) Finset.univ _ (2 * σ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact le_two_pow_of_le (by omega)) fun a _ =>
    (hy σ _ ((hy s _ (h_le_98 a)).1 σ (by omega))).2.2.2.1 _ (h_loc_16179 a)
  refine (hy _ _ h4).1 _ ?_
  show 2 * (2 * σ) ≤ ex (ex (ex s))
  have := eight_mul_le_ex (ex (ex s))
  omega

private theorem normalized_section_valuation_bound (hB : absolute_polynomial_bound) (hL : dedekind_domain_arithmetic_condition_2) (h_loc_14326 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing) (hiso : C.OrderedFamilyIso C' 1 Φ) (ht : C.laurent_finite_functional Φ C'.card_mul_error_le * t = 1)
    (h_le_616 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν s (Φ (C.f j))) :
    ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν (ex^[j + 3] s) (C'.f j) := by
  obtain ⟨-, hy, hsum, -, -⟩ := hL R ν h_loc_14326
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases h_mem_2158 : j ∈ C'.card_mul_error_le
  · rw [hC'.zero j h_mem_2158]
    exact normalized_inverse_zero ν _
  by_cases hj2 : j < 2 * g
  · obtain ⟨b, rfl⟩ := exists_nth_nongap (bounded_triple_of_normalized_basis hC') h_mem_2158 hj2
    exact (hy _ _ (section_bound_of_det_inverse hB hL h_loc_14326 hs hC hC' hiso ht h_le_616 hΦ b)).1 _
      (iterate_ex_mono s (by omega))
  rw [not_lt] at hj2
  set σ := ex^[j + 2] s with hσ
  have h_le_5022 : s ≤ σ := iterate_ex_mono s (m := 0) (by omega)
  have h_le_5077 : ex s ≤ σ := iterate_ex_mono s (m := 1) (by omega)
  have hei_109 : ∀ l ∈ Finset.range j, has_normalized_inverse_data ν (2 * σ) ((Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    exact (hy σ _ ((hy _ _ (ih l hl (by omega))).1 σ (iterate_ex_mono s (by omega)))).2.2.2.1 _
      (((hy s _ (hΦ j hj)).2.2.2.2.2 _ (by omega)).trans (pow_le_pow_right₀ one_le_two h_le_5077))
  have h_loc_20391 := hsum ℕ (Finset.range j) _ (2 * σ)
    (by rw [Finset.card_range]; exact le_two_pow_of_le (by omega)) hei_109
  have h_loc_15793 : has_normalized_inverse_data ν (2 * (2 * σ)) (Φ (C.f j)) := (hy s _ (hΦ j hj)).1 _ (by omega)
  have htwo := hsum (Fin 2) Finset.univ ![Φ (C.f j), -∑ l ∈ Finset.range j,
    (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l] (2 * (2 * σ))
    (by rw [Finset.card_univ, Fintype.card_fin]; exact le_two_pow_of_le (by omega)) fun i _ => by
      fin_cases i
      · simpa using h_loc_15793
      · simpa using (hy _ _ h_loc_20391).2.1
  rw [Fin.sum_univ_two] at htwo
  rw [normalized_section_eq_sub_sum hB hC hC' hiso hj2, sub_eq_add_neg]
  refine (hy _ _ (by simpa using htwo)).1 _ ?_
  rw [show j + 3 = (j + 2) + 1 from rfl, Function.iterate_succ_apply', ← hσ]
  have := eight_mul_le_ex σ
  omega

private theorem section_derivative_matrix_bound (hL : dedekind_domain_arithmetic_condition_2) (h_loc_14326 : ν 1 ≤ 1) (hC' : C'.theta_value_entry_nonvanishing) {L : ℕ} (h_loc_21703 : 4 * g + 2 ≤ L)
    (hf : ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν L (C'.f j)) : ν C'.exists_section_derivative_matrix ≤ 2 ^ ex (3 * ex (4 * L + 3)) := by
  obtain ⟨h_loc_6107, hy, -, -, dif_105⟩ := hL R ν h_loc_14326
  set E := ex (4 * L + 3) with hE
  have h_le_2234 : L ≤ ex L := by have := eight_mul_le_ex L; omega
  have hLE : ex L ≤ E := genus_bound_monotone (by omega)
  unfold FixedPairDecomposition.exists_section_derivative_matrix
  refine (dif_105 _ _ (3 * E) ((Fintype.card_subtype_le _).trans (by simp; omega)) ?_).1
  intro h h'
  rw [Matrix.of_apply]
  have hg : 2 * g ≠ 0 := fun h0 => by have := h.1.2; omega
  have htop : C'.top < 2 * g :=
    (Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)).2 fun i hi => (hC'.range i hi).2
  have h_le_1907 : C'.top + 2 * g - (h.1 : ℕ) < 4 * g := by omega
  set m := C'.top + 2 * g - (h.1 : ℕ) with hm
  set y := single (2 * g + 1 : ℤ) (1 : R) * C'.f (h'.1 : ℕ) * LaurentSeries.derivative R (C'.f m) with h_arg_2900
  have h_mem_824 : has_normalized_inverse_data ν (4 * L + 3) y := by
    have h1 := h_loc_6107 L (2 * g + 1) 1 (by omega) (h_loc_14326.trans (one_le_pow₀ one_le_two))
    have h2 := (hy _ _ h1).2.2.2.2.1 _ (hf (h'.1 : ℕ) (by omega))
    have h3 := (hy _ _ h2).2.2.2.2.1 _ ((hy _ _ (hf m (by omega))).2.2.1)
    exact (hy _ _ h3).1 _ (by omega)
  have h_mem_816 : ∀ l : ℕ, 4 * g ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    have hA : ∀ n < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff n = 0 := fun n hn => by
      rw [HahnSeries.coeff_single_of_ne (by omega)]
    have hB : ∀ n < (1 - 2 * g : ℤ), (C'.f (h'.1 : ℕ)).coeff n = 0 := fun n hn =>
      (basis_truncation_of_not_mem hC' h'.2 h'.1.2 le_rfl).local_approximation_of_place_bounds n (by omega)
    have hD : ∀ n < (1 - 4 * g : ℤ), (C'.f m).coeff n = 0 := by
      by_cases h_loc_8925 : m ∈ C'.card_mul_error_le
      · intro n _
        rw [hC'.zero m h_loc_8925, HahnSeries.coeff_zero]
      · exact fun n hn => (basis_truncation_of_not_mem hC' h_loc_8925 h_le_1907 (by omega)).local_approximation_of_place_bounds n (by push_cast; omega)
    exact mul_coeff_zero_of_outside_bound (mul_coeff_zero_of_outside_bound hA hB) (derivative_coeff_eq_zero_of_le hD) _ (by omega)
  have h_loc_7251 : C'.conjugate_dual_list_criterion C'.top y = y.coeff (-(C'.top : ℤ)) -
      ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)) := by
    unfold FixedPairDecomposition.conjugate_dual_list_criterion
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (4 * g)) ?_]
    intro l hl
    rw [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hl'
    exact hl (by rw [h_mem_816 l (by omega), zero_mul])
  rw [h_loc_7251]
  have h_mem_2362 : ∀ n ≤ ((4 * L + 3 : ℕ) : ℤ), ν (y.coeff n) ≤ 2 ^ E := (hy _ _ h_mem_824).2.2.2.2.2
  have hcf : ∀ l ∈ Finset.range (4 * g), ν ((C'.f l).coeff (-(C'.top : ℤ))) ≤ 2 ^ E := fun l hl =>
    ((hy _ _ (hf l (by rw [Finset.mem_range] at hl; omega))).2.2.2.2.2 _ (by omega)).trans
      (pow_le_pow_right₀ one_le_two hLE)
  have hB1 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  have h_loc_2252 : ((4 * g + 1 : ℕ) : ℝ) ≤ 2 ^ E := by exact_mod_cast le_two_pow_of_le (by omega)
  push_cast at h_loc_2252
  calc ν (y.coeff (-(C'.top : ℤ)) - ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)))
      ≤ ν (y.coeff (-(C'.top : ℤ))) + ν (∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ))) :=
        map_sub_le_add ν _ _
    _ ≤ 2 ^ E + ∑ l ∈ Finset.range (4 * g), 2 ^ E * 2 ^ E :=
        add_le_add (h_mem_2362 _ (by omega)) ((Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans (Finset.sum_le_sum fun l hl =>
          (map_mul_le_mul ν _ _).trans (mul_le_mul (h_mem_2362 _ (by omega)) (hcf l hl) (apply_nonneg ν _) (by positivity))))
    _ = 2 ^ E + (4 * g : ℕ) * (2 ^ E * 2 ^ E) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 ^ (3 * E) := by
        rw [pow_mul', show (2 : ℝ) ^ E * 2 ^ E = (2 ^ E) ^ 2 by ring]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right h_loc_2252 (sq_nonneg ((2 : ℝ) ^ E)), hB1]

end Bounds

theorem matrix_finset_condition : model_lifting_compatibility_hypothesis := by
  intro hS hL R _ ν g s t C C' Φ h_loc_14326 hs hC hC' hiso ht h_le_616 hΦ
  have hf := normalized_section_valuation_bound hS.core_identity_2 hL h_loc_14326 hs hC hC' hiso ht h_le_616 hΦ
  have hmono := (hL R ν h_loc_14326).2.1
  have h_le_4646 : ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν (ex^[4 * g + 4] s) (C'.f j) := fun j hj =>
    (hmono _ _ (hf j hj)).1 _ (iterate_ex_mono s (by omega))
  refine ⟨fun j hj => (hmono _ _ (h_le_4646 j hj)).1 _ (iterate_ex_mono s (by omega)), ?_⟩
  refine (section_derivative_matrix_bound hL h_loc_14326 hC' ((iterate_ex_mono s (m := 0) (by omega)).trans' hs) h_le_4646).trans
    (pow_le_pow_right₀ one_le_two ?_)
  set L := ex^[4 * g + 4] s with h_loc_21268
  have h1 : 4 * L + 3 ≤ ex L := by
    have := succ_succ_sq_le_ex L
    nlinarith
  have h3 : 3 * ex (ex L) ≤ ex (ex (ex L)) := by
    have := eight_mul_le_ex (ex (ex L))
    omega
  have h4 : ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) :=
    genus_bound_monotone ((Nat.mul_le_mul_left 3 (genus_bound_monotone h1)).trans h3)
  calc ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) := h4
    _ = ex^[4 + (4 * g + 4)] s := by rw [Function.iterate_add_apply, h_loc_21268]; rfl
    _ ≤ ex^[9 * (g + 2)] s := iterate_ex_mono s (by omega)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition

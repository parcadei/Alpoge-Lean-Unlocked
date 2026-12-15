import P.EncardBoundedPolynomialPairsLe_M60493
import P.ChartSeriesOrderBound_M64094
import P.ExistsHomogeneousRepresentatives_M17095

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.PolynomialSubstitution_24

open w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1 w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.EtaleChartCoefficients

variable {R : Type} [CommRing R]

private lemma algebra_map_eq_single_zero_3 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma mul_le_order_top_pow {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma order_top_aeval_nonneg {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebra_map_eq_single_zero_3]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)


def exists_nonzero_integer_specialization : CommonFormallyEtaleHypersurfaceChart R →ₐ[R] CommonFormallyEtaleHypersurfaceChart R := aeval ![MvPolynomial.X 0, 1, MvPolynomial.X 2]

lemma restrict_ternary_monomial (m : Fin 3 →₀ ℕ) (c : R) :
    exists_nonzero_integer_specialization (monomial m c) = monomial (Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2)) c := by
  rw [exists_nonzero_integer_specialization, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, algebraMap_eq]
  rw [monomial_eq, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  simp [Finsupp.prod_single_index, mul_comm, mul_left_comm, mul_assoc]

lemma coeff_eq_specialization_coeff (F : CommonFormallyEtaleHypersurfaceChart R) (i k : ℕ) :
    chart_coefficient F i k = (exists_nonzero_integer_specialization F).coeff (Finsupp.single 0 i + Finsupp.single 2 k) := by
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, restrict_ternary_monomial, coeff_sum, coeff_monomial, chart_coefficient]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h2⟩
    rw [h0, h2]
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h2 := DFunLike.congr_fun h 2
    simp at h0 h2
    exact ⟨h0, h2⟩

lemma chart_coefficient_add (F F' : CommonFormallyEtaleHypersurfaceChart R) (i k : ℕ) : chart_coefficient (F + F') i k = chart_coefficient F i k + chart_coefficient F' i k := by
  simp [coeff_eq_specialization_coeff]

lemma chart_coefficient_sub (F F' : CommonFormallyEtaleHypersurfaceChart R) (i k : ℕ) : chart_coefficient (F - F') i k = chart_coefficient F i k - chart_coefficient F' i k := by
  simp [coeff_eq_specialization_coeff]

lemma chart_coeff_const_mul (a : R) (F : CommonFormallyEtaleHypersurfaceChart R) (i k : ℕ) : chart_coefficient (C a * F) i k = a * chart_coefficient F i k := by
  simp [coeff_eq_specialization_coeff]

lemma chart_coefficient_sum {ι : Type} (s : Finset ι) (F : ι → CommonFormallyEtaleHypersurfaceChart R) (i k : ℕ) :
    chart_coefficient (∑ x ∈ s, F x) i k = ∑ x ∈ s, chart_coefficient (F x) i k := by
  simp [coeff_eq_specialization_coeff, coeff_sum]

lemma chart_coefficient_mul_x_pow (p : ℕ) (F : CommonFormallyEtaleHypersurfaceChart R) (i k : ℕ) :
    chart_coefficient (MvPolynomial.X 0 ^ p * F) i k = if p ≤ i then chart_coefficient F (i - p) k else 0 := by
  rw [coeff_eq_specialization_coeff, map_mul, map_pow, exists_nonzero_integer_specialization, aeval_X]
  simp only [Matrix.cons_val_zero]
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  by_cases h : p ≤ i
  · rw [if_pos, if_pos h, one_mul, coeff_eq_specialization_coeff]
    · congr 1
      ext a
      fin_cases a <;> simp [Finsupp.single_apply]
    · intro a
      fin_cases a <;> simp [Finsupp.single_apply, h]
  · rw [if_neg, if_neg h]
    intro hle
    have := hle 0
    simp at this
    exact h this

lemma chart_coeff_eq_zero_of_degree_lt {H : CommonFormallyEtaleHypersurfaceChart R} {n : ℕ} (hH : H.IsHomogeneous n) {i k : ℕ}
    (h : n < i + k) : chart_coefficient H i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, h0, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := hH (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma degree_lt_mul_first_pow {F : CommonFormallyEtaleHypersurfaceChart R} {δ : ℕ} (h : degreeOf 2 F < δ) (p : ℕ) :
    degreeOf 2 (MvPolynomial.X 0 ^ p * F) < δ := by
  refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_X_pow_of_ne p (by decide : (2 : Fin 3) ≠ 0), zero_add]
  exact h

lemma aeval_chart_eq_zero {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) :
    aeval X G = 0 := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  exact hρ.1

lemma degree_pos_of_chart_series [Nontrivial R] {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) :
    0 < δ := by
  by_contra h
  have hδ : δ = 0 := by omega
  have hG := hP.1
  rw [hδ, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hG
  have h1 := hP.2.2.1
  rw [hδ, Finsupp.single_zero] at h1
  have h0 := aeval_chart_eq_zero hP
  rw [hG, h1, map_one, map_one] at h0
  exact one_ne_zero h0

lemma integral_scaling_avoid_primes {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) (hδ : 0 < δ)
    (A : CommonFormallyEtaleHypersurfaceChart R) : ∃ exists_preimage_of_mem_degree_zero : CommonFormallyEtaleHypersurfaceChart R, degreeOf 2 exists_preimage_of_mem_degree_zero < δ ∧ aeval X exists_preimage_of_mem_degree_zero = aeval X A := by
  obtain ⟨Q, exists_preimage_of_mem_degree_zero, -, exists_weighted_homogeneous_monic_relation, hA⟩ := DifferentialIntegration.curve_open_pair_data.EtaleChartComparison.exists_homogeneous_division_remainder hδ hP.1 hP.2.2.1
    (homogenize_is_homogeneous (F := A) le_rfl)
  refine ⟨exists_preimage_of_mem_degree_zero, exists_weighted_homogeneous_monic_relation, ?_⟩
  rw [← aeval_weighted_homogenization_1 hP.2.2.2.2.1 A.totalDegree A, hA, map_add, map_mul,
    aeval_chart_eq_zero hP, zero_mul, zero_add]

lemma exists_homogeneous_reduced_eval {δ n : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X)
    (hδ : 0 < δ) {H : CommonFormallyEtaleHypersurfaceChart R} (hH : H.IsHomogeneous n) :
    ∃ H0 : CommonFormallyEtaleHypersurfaceChart R, H0.IsHomogeneous n ∧ degreeOf 2 H0 < δ ∧ aeval X H0 = aeval X H := by
  obtain ⟨Q, H0, h_ne_zero_173, exists_weighted_homogeneous_monic_relation, hA⟩ := DifferentialIntegration.curve_open_pair_data.EtaleChartComparison.exists_homogeneous_division_remainder hδ hP.1 hP.2.2.1 hH
  refine ⟨H0, h_ne_zero_173, exists_weighted_homogeneous_monic_relation, ?_⟩
  rw [hA, map_add, map_mul, aeval_chart_eq_zero hP, zero_mul, zero_add]

lemma chart_coefficient_eq_zero {D : Type} [CommRing D] [IsDomain D] (hK : integral_field_extension_condition_2) {δ : ℕ}
    {G : CommonFormallyEtaleHypersurfaceChart D} {X : Fin 3 → D⸨X⸩} (hP : chart_series_condition δ G X) {F : CommonFormallyEtaleHypersurfaceChart D} (hF : degreeOf 2 F < δ)
    {M n : ℕ} {a b : D⸨X⸩} (ha : a ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range) {H : CommonFormallyEtaleHypersurfaceChart D}
    (hH : H.IsHomogeneous n) (hb : b * X 0 ^ n = aeval X H) (h : (a + b) * X 0 ^ M = aeval X F)
    {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_loc_12511 : j ≤ M) : chart_coefficient F (M - j) k = 0 := by
  have hδ := degree_pos_of_chart_series hP
  obtain ⟨A, hA⟩ := ha
  have hA' : aeval X A = a := hA
  subst hA'
  obtain ⟨exists_preimage_of_mem_degree_zero, h_arg_12970, h_ne_zero_861⟩ := integral_scaling_avoid_primes hP hδ A
  obtain ⟨H0, h_ne_zero_173, h_arg_11951, h_arg_13544⟩ := exists_homogeneous_reduced_eval hP hδ hH
  set Φ := MvPolynomial.X 0 ^ n * F - MvPolynomial.X 0 ^ (M + n) * exists_preimage_of_mem_degree_zero - MvPolynomial.X 0 ^ M * H0 with h_arg_2180
  have hΦ : aeval X Φ = 0 := by
    simp only [h_arg_2180, map_sub, map_mul, map_pow, aeval_X, h_ne_zero_861, h_arg_13544, ← h, ← hb]
    ring
  have exists_weighted_homogeneous_monic_relation : degreeOf 2 Φ < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (lt_of_le_of_lt (degreeOf_sub_le _ _ _)
      (max_lt (degree_lt_mul_first_pow hF _) (degree_lt_mul_first_pow h_arg_12970 _))) (degree_lt_mul_first_pow h_arg_11951 _))
  have := chart_coeff_eq_zero_of_eval_eq_zero hK hP exists_weighted_homogeneous_monic_relation hΦ (M - j + n) k
  rw [h_arg_2180, chart_coefficient_sub, chart_coefficient_sub, chart_coefficient_mul_x_pow, chart_coefficient_mul_x_pow, chart_coefficient_mul_x_pow,
    if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel] at this
  split_ifs at this with hM
  · rw [chart_coeff_eq_zero_of_degree_lt h_ne_zero_173 (by omega : n < M - j + n - M + k)] at this
    simpa using this
  · simpa using this


private lemma coordinate_order_nonneg_1 {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma one_le_order_top_chart {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma coeff_eq_one_coeff_below_order {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have h_loc_11950 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := mul_le_order_top_pow (one_le_order_top_chart hP) (n + 1)
    have h2 := order_top_aeval_nonneg (coordinate_order_nonneg_1 hP) U
    have := add_le_add h1 h2
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) h_loc_11950)
  rw [← he] at hz
  have : e = 1 - (1 - e) := by ring
  rw [this, HahnSeries.coeff_sub, hz, sub_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single]
  by_cases h0 : i = 0 <;> simp [h0]

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private def etale_chart_series (X : Fin 3 → D⸨X⸩) (E : ℕ → CommonFormallyEtaleHypersurfaceChart D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma chart_fraction_mul_pow {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → CommonFormallyEtaleHypersurfaceChart D)
    (n : ℕ) : etale_chart_series X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [etale_chart_series, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma chart_fraction_coeff_neg {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart D} {X : Fin 3 → D⸨X⸩} (hP : chart_series_condition δ G X)
    {E : ℕ → CommonFormallyEtaleHypersurfaceChart D} (hE : laurent_chart_condition δ X E) (n m : ℕ) :
    (etale_chart_series X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [etale_chart_series, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [coeff_eq_one_coeff_below_order hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma chart_fraction_mul_mem_range {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → CommonFormallyEtaleHypersurfaceChart D} (hE : laurent_chart_condition δ X E) (n : ℕ) :
    etale_chart_series X E n * X 2 ^ (n + 1) ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : etale_chart_series X E n * X 2 ^ (n + 1) = w := by
    rw [etale_chart_series, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw

theorem lift_of_negative_coeff_vanishing (hB : number_field_absolute_value_comparison_2) (hK : integral_field_extension_condition_2) {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart D} {X : Fin 3 → D⸨X⸩}
    (hP : chart_series_condition δ G X) {E : ℕ → CommonFormallyEtaleHypersurfaceChart D} (hE : laurent_chart_condition δ X E) (c : ℕ →₀ D) {y : D⸨X⸩}
    (hy : y ∈ exists_lift_of_reduction X) (hc : ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    (c.sum fun n a => a • chart_sequence_coordinates δ E n) = 0 := by
  have hδ := degree_pos_of_chart_series hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  have hreg : plane_parametrization_condition X y := (((hB δ D G hP.1).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, h_le_2894⟩, ⟨N', H', h_le_7456, h_arg_2745⟩⟩ :=
    (DifferentialIntegration.curve_open_pair_data.PolynomialExpansion_2.exists_homogeneous_representatives (by rw [hs]; simp) (by rw [h1]; simp)
      (hz 0 le_rfl) y).mp hreg
  set L := c.support.sup id + δ + N + N' + 1 with hL
  have h_le_4045 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * etale_chart_series X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have h_le_1248 : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← chart_fraction_mul_pow hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := h_le_4045 n hn; omega, pow_add]
    ring
  have h_cont_42 : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, algebra_map_eq_single_zero_3, HahnSeries.coeff_single_mul, sub_zero,
      chart_fraction_coeff_neg hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  set v := y - W with wed_100
  have height_cons_one_le_sum : ∀ i < 0, v.coeff i = 0 := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -((m + 1 : ℕ) : ℤ) := ⟨(-i - 1).toNat, by omega⟩
    rw [wed_100, HahnSeries.coeff_sub, hc, h_cont_42, sub_self]
  have h_mem_223 : ∀ i, X i ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hvs : v * X 0 ^ L ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range := by
    rw [wed_100, sub_mul, h_le_1248]
    refine Subalgebra.sub_mem _ ?_ ⟨F, rfl⟩
    rw [show L = N + (L - N) by omega, pow_add, ← mul_assoc, h_le_2894]
    exact Subalgebra.mul_mem _ ⟨H, rfl⟩ (Subalgebra.pow_mem _ (h_mem_223 0) _)
  have h_loc_12225 : v * X 2 ^ L ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range := by
    rw [wed_100, sub_mul]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [show L = N' + (L - N') by omega, pow_add, ← mul_assoc, h_arg_2745]
      exact Subalgebra.mul_mem _ ⟨H', rfl⟩ (Subalgebra.pow_mem _ (h_mem_223 2) _)
    · rw [hW, Finset.sum_mul]
      refine Subalgebra.sum_mem _ fun n hn => ?_
      rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := h_le_4045 n hn; omega, pow_add,
        ← mul_assoc (etale_chart_series X E n)]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
        (chart_fraction_mul_mem_range hs hE n) (Subalgebra.pow_mem _ (h_mem_223 2) _))
  obtain ⟨h_le_2137, ⟨u, hu, h_mem_399⟩, ⟨w, hw, h_loc_21868⟩, ⟨t, ht, het⟩⟩ := hE (L - 1)
  rw [show L - 1 + 1 = L by omega] at h_mem_399 h_loc_21868
  have h_mem_1658 := DifferentialIntegration.curve_open_pair_data.PolynomialRestriction.chart_series_order_bound hs h1 hz le_rfl ⟨E (L - 1), rfl⟩
    ⟨u, hu, h_mem_399⟩ ⟨w, hw, h_loc_21868⟩ ⟨t, ht, het⟩ height_cons_one_le_sum hvs h_loc_12225
  have h_le_5286 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : CommonFormallyEtaleHypersurfaceChart D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (degree_lt_mul_first_pow (hE n).1 _)
  have hsum : (-v + y) * X 0 ^ L = aeval X F := by rw [← h_le_1248, wed_100]; ring
  have h_mem_816 := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_loc_132 : j ≤ L) =>
    chart_coefficient_eq_zero hK hP h_le_5286 (Subalgebra.neg_mem _ h_mem_1658) hH h_le_2894 hsum hj hjk h_loc_132
  funext ι
  obtain ⟨⟨k, j⟩, hkj⟩ := encard_bounded_polynomial_pairs_le δ ι
  have hmem := (encard_bounded_polynomial_pairs_le δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply]
  have key : chart_coefficient F (L - (encard_bounded_polynomial_pairs_le δ ι).1.2) (encard_bounded_polynomial_pairs_le δ ι).1.1 =
      ∑ n ∈ c.support, (c n • chart_sequence_coordinates δ E n) ι := by
    rw [hF, chart_coefficient_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := h_le_4045 n hn
    rw [chart_coeff_const_mul, chart_coefficient_mul_x_pow, Pi.smul_apply, smul_eq_mul, chart_sequence_coordinates]
    congr 1
    by_cases hjn : (encard_bounded_polynomial_pairs_le δ ι).1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key]
  exact h_mem_816 hmem.2.1 hmem.2.2 (by omega)

end Domain

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.PolynomialSubstitution_24

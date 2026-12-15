import P.ExistsNonzeroIntegerSpecialization_M72766

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.PolynomialCoefficients_2

open w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1 w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.EtaleChartCoefficients
  w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.PolynomialSubstitution_24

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


lemma homogeneous_extension_is_homogeneous {P : CommonFormallyEtaleHypersurfaceChart R} {M : ℕ}
    (h : ∀ i k, M < i + k → chart_coefficient P i k = 0) : (exists_homogeneous_extension M P).IsHomogeneous M := by
  intro d hd
  have hd' := mem_support_iff.mpr hd
  obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd')
  have h_loc_3780 := Finset.mem_singleton.mp (support_monomial_subset hdm)
  rw [h_loc_3780] at hd
  rw [coeff_homogeneous_extension] at hd
  have hle : m 0 + m 2 ≤ M := by
    by_contra hlt
    exact hd (h _ _ (by omega))
  rw [h_loc_3780]
  have := degree_flatten_polynomial (D := M) hle
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact this

lemma chart_coefficient_monomial (t : Fin 3 →₀ ℕ) (a : R) (i k : ℕ) :
    chart_coefficient (monomial t a) i k = if t 0 = i ∧ t 2 = k then a else 0 := by
  rw [coeff_eq_specialization_coeff, restrict_ternary_monomial, coeff_monomial]
  by_cases h : t 0 = i ∧ t 2 = k
  · rw [if_pos, if_pos h]
    rw [h.1, h.2]
  · rw [if_neg, if_neg h]
    intro he
    apply h
    have h0 := DFunLike.congr_fun he 0
    have h2 := DFunLike.congr_fun he 2
    simp at h0 h2
    exact ⟨h0, h2⟩

def witt_component (L : ℕ) (F : CommonFormallyEtaleHypersurfaceChart R) : CommonFormallyEtaleHypersurfaceChart R :=
  ∑ m ∈ F.support.filter (fun m => L ≤ m 0), monomial (m - Finsupp.single 0 L) (F.coeff m)

lemma chart_coeff_witt_component (L : ℕ) (F : CommonFormallyEtaleHypersurfaceChart R) (i k : ℕ) :
    chart_coefficient (witt_component L F) i k = chart_coefficient F (i + L) k := by
  rw [witt_component, chart_coefficient_sum]
  simp only [chart_coefficient_monomial, Finsupp.tsub_apply, Finsupp.single_apply]
  rw [Finset.sum_filter, chart_coefficient, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, tsub_zero]
  by_cases h1 : L ≤ m 0 <;> by_cases h2 : m 2 = k <;> by_cases h3 : m 0 = i + L <;> simp [h1, h2, h3] <;> omega

def restrict_series_degree (L : ℕ) (F : CommonFormallyEtaleHypersurfaceChart R) : CommonFormallyEtaleHypersurfaceChart R := F - MvPolynomial.X 0 ^ L * witt_component L F

lemma chart_coeff_restrict_degree (L : ℕ) (F : CommonFormallyEtaleHypersurfaceChart R) (i k : ℕ) :
    chart_coefficient (restrict_series_degree L F) i k = if i < L then chart_coefficient F i k else 0 := by
  rw [restrict_series_degree, chart_coefficient_sub, chart_coefficient_mul_x_pow, chart_coeff_witt_component]
  by_cases h : i < L
  · rw [if_neg (by omega), if_pos h, sub_zero]
  · rw [if_pos (by omega), if_neg h, Nat.sub_add_cancel (by omega), sub_self]

lemma chart_coeff_eq_zero_of_degree {F : CommonFormallyEtaleHypersurfaceChart R} {δ : ℕ} (hF : degreeOf 2 F < δ) {i k : ℕ} (hk : δ ≤ k) :
    chart_coefficient F i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, -, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := monomial_le_degreeOf 2 hm
  omega

theorem exists_lift_with_prescribed_coeffs (hB : number_field_absolute_value_comparison_2) (hK : integral_field_extension_condition_2) {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart D}
    {X : Fin 3 → D⸨X⸩} (hP : chart_series_condition δ G X) {E : ℕ → CommonFormallyEtaleHypersurfaceChart D} (hE : laurent_chart_condition δ X E) (c : ℕ →₀ D)
    (h0 : (c.sum fun n a => a • chart_sequence_coordinates δ E n) = 0) :
    ∃ y ∈ exists_lift_of_reduction X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n := by
  have hδ := degree_pos_of_chart_series hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  set L := c.support.sup id + δ + 1 with hL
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
  have h_mem_223 : ∀ i, X i ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have h_loc_23649 : W * X 2 ^ L ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range := by
    rw [hW, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun n hn => ?_
    rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := h_le_4045 n hn; omega, pow_add,
      ← mul_assoc (etale_chart_series X E n)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
      (chart_fraction_mul_mem_range hs hE n) (Subalgebra.pow_mem _ (h_mem_223 2) _))
  have h_le_5286 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : CommonFormallyEtaleHypersurfaceChart D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (degree_lt_mul_first_pow (hE n).1 _)
  have h_lt_776 : ∀ i k, i < L → L < i + k → chart_coefficient F i k = 0 := by
    intro i k hi hik
    by_cases hk : δ ≤ k
    · exact chart_coeff_eq_zero_of_degree h_le_5286 hk
    have hmem : (⟨k, L - i⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (encard_bounded_polynomial_pairs_le δ).symm ⟨_, hmem⟩
    have hι : encard_bounded_polynomial_pairs_le δ ι = ⟨_, hmem⟩ := by simp [ι]
    have com_102 := congrFun h0 ι
    rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply] at com_102
    have h_loc_132 : (encard_bounded_polynomial_pairs_le δ ι).1.2 ≤ L := by rw [hι]; dsimp only; omega
    have key : chart_coefficient F (L - (encard_bounded_polynomial_pairs_le δ ι).1.2) (encard_bounded_polynomial_pairs_le δ ι).1.1 =
        ∑ n ∈ c.support, (c n • chart_sequence_coordinates δ E n) ι := by
      rw [hF, chart_coefficient_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have := h_le_4045 n hn
      rw [chart_coeff_const_mul, chart_coefficient_mul_x_pow, Pi.smul_apply, smul_eq_mul, chart_sequence_coordinates]
      congr 1
      by_cases hjn : (encard_bounded_polynomial_pairs_le δ ι).1.2 ≤ n + 1
      · rw [if_pos (by omega), if_pos hjn]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hjn]
    rw [com_102, hι] at key
    simpa [show L - (L - i) = i by omega] using key
  set a := aeval X (witt_component L F) with ha
  have haS : a ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range := ⟨witt_component L F, rfl⟩
  set B := exists_homogeneous_extension L (restrict_series_degree L F) with h_arg_4920
  have h_loc_16931 : B.IsHomogeneous L := by
    apply homogeneous_extension_is_homogeneous
    intro i k hik
    rw [chart_coeff_restrict_degree]
    split_ifs with hi
    · exact h_lt_776 i k hi hik
    · rfl
  refine ⟨W - a, ?_, ?_⟩
  · have hyL : (W - a) * X 0 ^ L = aeval X B := by
      rw [h_arg_4920, aeval_weighted_homogenization_1 h1, restrict_series_degree, sub_mul, h_le_1248, ha, map_sub, map_mul, map_pow, aeval_X]
      ring
    have hyz : (W - a) * X 2 ^ L ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range := by
      rw [sub_mul]
      exact Subalgebra.sub_mem _ h_loc_23649 (Subalgebra.mul_mem _ haS (Subalgebra.pow_mem _ (h_mem_223 2) _))
    obtain ⟨P, hP0⟩ := hyz
    have h_le_3726 : aeval X P = (W - a) * X 2 ^ L := hP0
    obtain ⟨P0, h_arg_12499, h_arg_9406⟩ := integral_scaling_avoid_primes hP hδ P
    obtain ⟨entry_condition, h_ne_zero_368, h_mem_447, h_arg_6644⟩ := exists_homogeneous_reduced_eval hP hδ
      (h_loc_16931.mul (isHomogeneous_X_pow (2 : Fin 3) L))
    have hdiff : aeval X (MvPolynomial.X 0 ^ L * P0 - entry_condition) = 0 := by
      rw [map_sub, map_mul, map_pow, aeval_X, h_arg_9406, h_le_3726, h_arg_6644, map_mul, map_pow, aeval_X, ← hyL]
      ring
    have exists_weighted_homogeneous_monic_relation : degreeOf 2 (MvPolynomial.X 0 ^ L * P0 - entry_condition) < δ :=
      lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (degree_lt_mul_first_pow h_arg_12499 _) h_mem_447)
    have h_loc_23806 : (exists_homogeneous_extension L P0).IsHomogeneous L := by
      apply homogeneous_extension_is_homogeneous
      intro i k hik
      have := chart_coeff_eq_zero_of_eval_eq_zero hK hP exists_weighted_homogeneous_monic_relation hdiff (i + L) k
      rw [chart_coefficient_sub, chart_coefficient_mul_x_pow, if_pos (by omega), Nat.add_sub_cancel,
        chart_coeff_eq_zero_of_degree_lt h_ne_zero_368 (by omega), sub_zero] at this
      exact this
    have hreg : plane_parametrization_condition X (W - a) :=
      (DifferentialIntegration.curve_open_pair_data.PolynomialExpansion_2.exists_homogeneous_representatives (by rw [hs]; simp) (by rw [h1]; simp)
        (hz 0 le_rfl) _).mpr ⟨⟨L, B, h_loc_16931, hyL⟩, ⟨L, exists_homogeneous_extension L P0, h_loc_23806,
          by rw [aeval_weighted_homogenization_1 h1, h_arg_9406, h_le_3726]⟩⟩
    exact (((hB δ D G hP.1).2 _ X ρ hρ).1 _).mpr hreg
  · intro n
    rw [HahnSeries.coeff_sub, h_cont_42]
    have hneg : HahnSeries.coeff a (-((n + 1 : ℕ) : ℤ)) = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le ?_ (order_top_aeval_nonneg (coordinate_order_nonneg_1 hP) _)
      exact_mod_cast (by omega : (-((n + 1 : ℕ) : ℤ)) < 0)
    rw [hneg, sub_zero]

theorem sum_smul_eq_zero_iff_exists_lift (hB : number_field_absolute_value_comparison_2) (hK : integral_field_extension_condition_2) {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart D}
    {X : Fin 3 → D⸨X⸩} (hP : chart_series_condition δ G X) {E : ℕ → CommonFormallyEtaleHypersurfaceChart D} (hE : laurent_chart_condition δ X E) (c : ℕ →₀ D) :
    (c.sum fun n a => a • chart_sequence_coordinates δ E n) = 0 ↔
      ∃ y ∈ exists_lift_of_reduction X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n :=
  ⟨exists_lift_with_prescribed_coeffs hB hK hP hE c,
    fun ⟨_, hy, hc⟩ => lift_of_negative_coeff_vanishing hB hK hP hE c hy hc⟩

end Domain

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.PolynomialCoefficients_2

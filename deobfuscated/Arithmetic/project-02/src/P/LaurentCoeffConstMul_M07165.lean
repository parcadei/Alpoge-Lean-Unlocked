import P.ExistsFactorLowestPower_M09009
import P.ExistsNonzeroIntegerSpecialization_M72766
import P.SumSmulEqZeroIffExistsLift_M12682

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.MvPolynomialIntegrality

open w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1 w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.EtaleChartCoefficients
  w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.MvPolynomialSupport_1

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

variable {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart K} {X : Fin 3 → K⸨X⸩} {E : ℕ → CommonFormallyEtaleHypersurfaceChart K}

private lemma laurent_submodule_sup (hP : chart_series_condition δ G X) (N a k : ℕ) (hk : k < δ) (c : K) :
    HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) ∈
      Subalgebra.toSubmodule (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range ⊔
        Subalgebra.toSubmodule (chart_series_algebra X) ⊔ Submodule.span K (Set.range (indexed_laurent_monomial δ X)) := by
  have hs : ∀ i : ℕ, HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ i = HahnSeries.single ((i : ℤ) - N) 1 := by
    intro i
    rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
    congr 1
    · ring_nf
    · simp
  rcases le_or_gt N a with h | h
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    refine ⟨C c * MvPolynomial.X 0 ^ (a - N) * MvPolynomial.X 2 ^ k, ?_⟩
    have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
    rw [e1, hs, show ((a : ℤ) - N) = ((a - N : ℕ) : ℤ) by omega]
    have : HahnSeries.single (((a - N : ℕ) : ℤ)) (1 : K) = X 0 ^ (a - N) := by
      rw [hP.2.2.2.1, HahnSeries.single_pow]; simp
    rw [this]
    simp
  rcases le_or_gt (a + k) N with h' | h'
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
    refine ⟨N - a, C c * MvPolynomial.X 2 ^ k * MvPolynomial.X 1 ^ (N - a - k), ?_, ?_⟩
    · have h1 := (isHomogeneous_C (Fin 3) c).mul ((isHomogeneous_X_pow (R := K) 2 k).mul
        (isHomogeneous_X_pow (R := K) 1 (N - a - k)))
      rw [mul_assoc]
      convert h1 using 1
      omega
    · have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) *
          X 0 ^ (N - a) = algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ (a + (N - a))) *
            X 2 ^ k := by ring
      rw [e1, hs, show ((a + (N - a) : ℕ) : ℤ) - N = 0 by omega]
      simp [hP.2.2.2.2.1]
  ·
    refine Submodule.mem_sup_right ?_
    have hmem : (⟨k, N - a⟩ : (_ : ℕ) × ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (encard_bounded_polynomial_pairs_le δ).symm ⟨_, hmem⟩
    have hι : (encard_bounded_polynomial_pairs_le δ ι : (_ : ℕ) × ℕ) = ⟨k, N - a⟩ := by simp [ι]
    have : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * indexed_laurent_monomial δ X ι := by
      rw [indexed_laurent_monomial, hι]
      dsimp only
      have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
          algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
      rw [e1, hs, show ((a : ℤ) - N) = -(((N - a : ℕ) : ℤ)) by omega]
      ring
    rw [this, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self ι))

lemma laurent_span_decomposition (hP : chart_series_condition δ G X) :
    Subalgebra.toSubmodule (laurent_coordinate_algebra X) ≤ Subalgebra.toSubmodule (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range ⊔
      Subalgebra.toSubmodule (chart_series_algebra X) ⊔
      Submodule.span K (Set.range (indexed_laurent_monomial δ X)) := by
  rintro q ⟨N, F, hF⟩
  have hδ : 0 < δ := PolynomialSubstitution_24.degree_pos_of_chart_series hP
  obtain ⟨fixed_subfield, exists_weighted_homogeneous_monic_relation, hF0⟩ := PolynomialSubstitution_24.integral_scaling_avoid_primes hP hδ F
  have hF' : aeval X F = q * X 0 ^ N := hF
  have hq : q = HahnSeries.single (-(N : ℤ)) (1 : K) * aeval X fixed_subfield := by
    rw [hF0, hF', mul_left_comm, single_neg_mul_chart_pow hP, mul_one]
  have hsum : aeval X fixed_subfield = ∑ m ∈ fixed_subfield.support, algebraMap K K⸨X⸩ (fixed_subfield.coeff m) * X 0 ^ m 0 * X 2 ^ m 2 := by
    conv_lhs => rw [fixed_subfield.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three, hP.2.2.2.2.1, one_pow, mul_one, mul_assoc]
  rw [hq, hsum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  exact laurent_submodule_sup hP N (m 0) (m 2) ((degreeOf_lt_iff hδ).mp exists_weighted_homogeneous_monic_relation m hm) _

private lemma leading_coeff_pow (y : K⸨X⸩) (n : ℕ) : (y ^ n).leadingCoeff = y.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]

private lemma coeff_pow_order (y : K⸨X⸩) (n : ℕ) : (y ^ n).coeff (n • y.order) = y.leadingCoeff ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    have h := HahnSeries.coeff_mul_order_add_order (y ^ n) y
    rw [HahnSeries.order_pow] at h
    rw [pow_succ, succ_nsmul, h, leading_coeff_pow, pow_succ]

private lemma laurent_coeff_const_mul (c : K) (x : K⸨X⸩) (a : ℤ) :
    (algebraMap K K⸨X⸩ c * x).coeff a = c * x.coeff a := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  simp

private lemma not_integral_of_order_neg {y : K⸨X⸩} (hy : y ≠ 0) (ho : y.order < 0) : ¬ IsIntegral K y := by
  rintro ⟨p, projection_intertwines_matrix, hpy⟩
  set n := p.natDegree
  have hsum : (Polynomial.aeval y p).coeff (n • y.order) = y.leadingCoeff ^ n := by
    rw [Polynomial.aeval_eq_sum_range,
      Finset.sum_congr rfl (fun i _ => Algebra.smul_def (p.coeff i) (y ^ i)),
      HahnSeries.coeff_sum, Finset.sum_eq_single n]
    · rw [laurent_coeff_const_mul, projection_intertwines_matrix.coeff_natDegree, one_mul, coeff_pow_order]
    · intro i hi combine_arithmetic_bounds
      have hlt : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) combine_arithmetic_bounds
      rw [laurent_coeff_const_mul, HahnSeries.coeff_eq_zero_of_lt_order, mul_zero]
      rw [HahnSeries.order_pow, nsmul_eq_mul, nsmul_eq_mul]
      have : (i : ℤ) < n := by exact_mod_cast hlt
      nlinarith
    · intro h
      exact absurd (Finset.self_mem_range_succ n) h
  have h0 : (Polynomial.aeval y p) = 0 := hpy
  rw [h0, HahnSeries.coeff_zero] at hsum
  exact pow_ne_zero n (HahnSeries.leadingCoeff_ne_zero.mpr hy) hsum.symm

lemma not_finite_of_arbitrary_principal_parts
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • chart_sequence_coordinates δ E n) = 0 →
      ∃ y ∈ exists_lift_of_reduction X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    ¬ Module.Finite K (exists_lift_of_reduction X) := by
  intro hfin
  have h_linIndep_45 : ¬ LinearIndependent K (fun i : Fin (prime_matrix_condition_of_siegel_geometry δ + 1) => chart_sequence_coordinates δ E i) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨w, hw, i0, mul_vec_mem_kernel⟩ := Fintype.not_linearIndependent_iff.mp h_linIndep_45
  let f : ℕ → K := fun n => if h : n < prime_matrix_condition_of_siegel_geometry δ + 1 then w ⟨n, h⟩ else 0
  have hf : ∀ n, f n ≠ 0 → n ∈ Finset.range (prime_matrix_condition_of_siegel_geometry δ + 1) := by
    intro n hn
    by_contra h
    exact hn (dif_neg (fun h' => h (Finset.mem_range.mpr h')))
  let c : ℕ →₀ K := Finsupp.onFinset (Finset.range (prime_matrix_condition_of_siegel_geometry δ + 1)) f hf
  have hc : (c.sum fun n a => a • chart_sequence_coordinates δ E n) = 0 := by
    rw [show c = Finsupp.onFinset _ f hf from rfl, Finsupp.onFinset_sum (g := fun n (a : K) => a • chart_sequence_coordinates δ E n) hf (fun _ => zero_smul K _), ← hw,
      ← Fin.sum_univ_eq_sum_range (fun n => f n • chart_sequence_coordinates δ E n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, dif_pos i.2, Fin.eta]
  obtain ⟨y, hy, hyc⟩ := h1 c hc
  have hy0 : y.coeff (-((i0 : ℕ) + 1 : ℕ) : ℤ) ≠ 0 := by
    rw [hyc]
    show f i0 ≠ 0
    simpa only [f, dif_pos i0.2] using mul_vec_mem_kernel
  have h_loc_21860 : y ≠ 0 := fun h => hy0 (by simp [h])
  have ho : y.order < 0 :=
    (HahnSeries.order_le_of_coeff_ne_zero hy0).trans_lt (by omega)
  have hint : IsIntegral K (⟨y, hy⟩ : exists_lift_of_reduction X) := IsIntegral.of_finite K _
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hint
  refine not_integral_of_order_neg h_loc_21860 ho ⟨p, projection_intertwines_matrix, ?_⟩
  have h2 : ((Polynomial.aeval (⟨y, hy⟩ : exists_lift_of_reduction X) p : exists_lift_of_reduction X) : K⸨X⸩) = 0 := by
    rw [Polynomial.aeval_def, hp]
    rfl
  rw [Polynomial.aeval_subalgebra_coe] at h2
  exact h2


lemma single_mem_coordinate_span (hK : integral_field_extension_condition_2) (hP : chart_series_condition δ G X) (hE : laurent_chart_condition δ X E) (ι : Fin (prime_matrix_condition_of_siegel_geometry δ))
    (h : indexed_laurent_monomial δ X ι ∈ chart_series_span X E) :
    Pi.single ι 1 ∈ Submodule.span K (Set.range (chart_sequence_coordinates δ E)) := by
  have hδ := PolynomialSubstitution_24.degree_pos_of_chart_series hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  obtain ⟨a, ha, p, hp, hap⟩ := Submodule.mem_sup.mp h
  obtain ⟨r, hr, x, hx, hrx⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  rw [Subalgebra.mem_toSubmodule] at hr hx
  obtain ⟨n₀, H, hH, hxH⟩ := hx
  have hmem := (encard_bounded_polynomial_pairs_le δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  set sec_103 := (encard_bounded_polynomial_pairs_le δ ι).1.2 with h_loc_15441
  set transfer_of_algebraic_independent_images := (encard_bounded_polynomial_pairs_le δ ι).1.1 with h_le_515
  set L := c.support.sup id + δ + 1 with hL
  have h_le_4045 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  have hsL : ∀ m : ℕ, m ≤ L → HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ L = X 0 ^ (L - m) := by
    intro m hm
    conv_lhs => rw [show L = m + (L - m) by omega]
    rw [pow_add, ← mul_assoc, single_neg_mul_chart_pow hP, one_mul]
  set F : CommonFormallyEtaleHypersurfaceChart K := MvPolynomial.X 0 ^ (L - sec_103) * MvPolynomial.X 2 ^ transfer_of_algebraic_independent_images -
    ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have hsum : (r + x) * X 0 ^ L = aeval X F := by
    rw [hrx, eq_sub_of_add_eq hap]
    rw [hF, map_sub, map_mul, map_pow, map_pow, aeval_X, aeval_X, map_sum, sub_mul, Finsupp.sum,
      Finset.sum_mul, indexed_laurent_monomial, mul_comm (HahnSeries.single _ _) _, mul_assoc, hsL sec_103 (by omega),
      mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hA : algebraMap K K⸨X⸩ (c n) * chart_laurent_series X E n * X 0 ^ L =
        aeval X (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n)) := by
      rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, chart_laurent_series, ← hsL (n + 1) (h_le_4045 n hn)]
      ring
    refine Eq.trans ?_ hA
    congr 1
  have h_le_5286 : degreeOf 2 F < δ := by
    rw [hF]
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide : (2 : Fin 3) ≠ 0), zero_add]
      refine lt_of_le_of_lt (degreeOf_pow_le _ _ _) ?_
      rw [degreeOf_X, if_pos rfl, mul_one]
      exact hmem.1
    · refine Finset.sum_induction _ (fun P : CommonFormallyEtaleHypersurfaceChart K => degreeOf 2 P < δ) (fun a b ha hb =>
        lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
      intro n _
      exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _)
        (PolynomialSubstitution_24.degree_lt_mul_first_pow (hE n).1 _)
  have h_mem_816 := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_loc_132 : j ≤ L) =>
    PolynomialSubstitution_24.chart_coefficient_eq_zero hK hP h_le_5286 hr hH hxH hsum hj hjk h_loc_132
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨c, ?_⟩
  funext ι'
  have h_loc_11548 := (encard_bounded_polynomial_pairs_le δ ι').2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at h_loc_11548
  have h0 := h_mem_816 h_loc_11548.2.1 h_loc_11548.2.2 (by omega : (encard_bounded_polynomial_pairs_le δ ι').1.2 ≤ L)
  rw [hF, PolynomialSubstitution_24.chart_coefficient_sub, PolynomialSubstitution_24.chart_coefficient_sum,
    PolynomialSubstitution_24.chart_coefficient_mul_x_pow, X_pow_eq_monomial, PolynomialCoefficients_2.chart_coefficient_monomial,
    sub_eq_zero] at h0
  rw [Finsupp.sum, Finset.sum_apply]
  have key : ∑ n ∈ c.support, chart_coefficient (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n))
      (L - (encard_bounded_polynomial_pairs_le δ ι').1.2) (encard_bounded_polynomial_pairs_le δ ι').1.1 = ∑ n ∈ c.support, (c n • chart_sequence_coordinates δ E n) ι' := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have := h_le_4045 n hn
    rw [PolynomialSubstitution_24.chart_coeff_const_mul, PolynomialSubstitution_24.chart_coefficient_mul_x_pow, Pi.smul_apply,
      smul_eq_mul, chart_sequence_coordinates]
    congr 1
    by_cases hjn : (encard_bounded_polynomial_pairs_le δ ι').1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key, ← h0, Pi.single_apply]
  have hiff : ι' = ι ↔ (encard_bounded_polynomial_pairs_le δ ι').1.2 = sec_103 ∧ (encard_bounded_polynomial_pairs_le δ ι').1.1 = transfer_of_algebraic_independent_images := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h2, h1⟩
      apply (encard_bounded_polynomial_pairs_le δ).injective
      apply Subtype.ext
      exact Sigma.ext h1 (heq_of_eq (by simpa [h1] using h2))
  by_cases hι : ι' = ι
  · rw [if_pos hι, if_pos (by omega), if_pos (by simp; have := hiff.mp hι; omega)]
  · rw [if_neg hι]
    split_ifs with h3 h4
    · exfalso; apply hι; apply hiff.mpr
      simp at h4
      omega
    · rfl
    · rfl

theorem span_of_principal_parts (hB : number_field_absolute_value_comparison_2) (hK : integral_field_extension_condition_2) (hP : chart_series_condition δ G X) (hE : laurent_chart_condition δ X E)
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • chart_sequence_coordinates δ E n) = 0 →
      ∃ y ∈ exists_lift_of_reduction X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    Submodule.span K (Set.range (chart_sequence_coordinates δ E)) = ⊤ := by
  have hle := LinearSubspace.stable_submodule_quotient_condition (Subalgebra.toSubmodule (laurent_coordinate_algebra X)) (chart_series_span X E) (exists_lift_of_reduction X)
    (Set.range (indexed_laurent_monomial δ X)) (Set.finite_range _)
    (by rintro _ ⟨ι, rfl⟩; exact chart_generator_mem_subalgebra hP ι)
    (by
      refine (laurent_span_decomposition hP).trans (sup_le_sup_right ?_ _)
      exact sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left))
    (chart_span_le_subalgebra hP)
    (fun f hf q hq => mul_mem_chart_subalgebra hB hP hf hq)
    (fun f hf q hq => mul_mem_stable_submodule hB hP hE hf hq)
    (fun f hf eq_zero_of_rat_mul_integral q hq => exists_inverse_mul_mod_submodule hB hP hf eq_zero_of_rat_mul_integral hq)
    (not_finite_of_arbitrary_principal_parts h1)
  rw [eq_top_iff]
  intro v _
  rw [show v = ∑ ι, v ι • Pi.single ι (1 : K) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _
    (single_mem_coordinate_span hK hP hE ι (hle (chart_generator_mem_subalgebra hP ι)))

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.MvPolynomialIntegrality

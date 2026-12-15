import P.EncardBoundedPolynomialPairsLe_M60493
import P.StableSubmoduleQuotientCondition_M59163
import P.AevalEqSumOfSupportSubset_M97288
import P.ChartSeriesOrderBound_M64094
import P.ExistsHomogeneousRepresentatives_M17095

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.MvPolynomialSupport_1

open w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1 w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.EtaleChartCoefficients

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

def chart_series_algebra (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {y | ∃ (n : ℕ) (H : CommonFormallyEtaleHypersurfaceChart K), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H}
  mul_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', h_le_7456, hb⟩
    refine ⟨n + m, H * H', hH.mul h_le_7456, ?_⟩
    rw [map_mul, ← ha, ← hb]; ring
  one_mem' := ⟨0, 1, isHomogeneous_one _ _, by simp⟩
  add_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', h_le_7456, hb⟩
    refine ⟨n + m, H * MvPolynomial.X 0 ^ m + H' * MvPolynomial.X 0 ^ n, ?_, ?_⟩
    · exact (hH.mul (isHomogeneous_X_pow _ _)).add (by
        simpa [add_comm] using h_le_7456.mul (isHomogeneous_X_pow 0 n))
    · simp only [map_add, map_mul, map_pow, aeval_X, ← ha, ← hb]; ring
  zero_mem' := ⟨0, 0, isHomogeneous_zero _ _ _, by simp⟩
  algebraMap_mem' c := ⟨0, C c, isHomogeneous_C _ c, by simp⟩

def laurent_coordinate_algebra (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {q | ∃ N : ℕ, q * X 0 ^ N ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range}
  mul_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, show a * b * (X 0 ^ n * X 0 ^ m) = (a * X 0 ^ n) * (b * X 0 ^ m) by ring]
    exact Subalgebra.mul_mem _ ha hb
  one_mem' := ⟨0, by simpa using Subalgebra.one_mem _⟩
  add_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    have hX : X 0 ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range := ⟨MvPolynomial.X 0, aeval_X _ _⟩
    refine ⟨n + m, ?_⟩
    rw [show (a + b) * X 0 ^ (n + m) = (a * X 0 ^ n) * X 0 ^ m + (b * X 0 ^ m) * X 0 ^ n by ring]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha (Subalgebra.pow_mem _ hX _))
      (Subalgebra.mul_mem _ hb (Subalgebra.pow_mem _ hX _))
  zero_mem' := ⟨0, by simpa using Subalgebra.zero_mem _⟩
  algebraMap_mem' c := ⟨0, by simpa using Subalgebra.algebraMap_mem _ c⟩

def chart_laurent_series (X : Fin 3 → K⸨X⸩) (E : ℕ → CommonFormallyEtaleHypersurfaceChart K) (n : ℕ) : K⸨X⸩ :=
  HahnSeries.single (-(n + 1 : ℕ) : ℤ) 1 * aeval X (E n)

def indexed_laurent_monomial (δ : ℕ) (X : Fin 3 → K⸨X⸩) (ι : Fin (prime_matrix_condition_of_siegel_geometry δ)) : K⸨X⸩ :=
  HahnSeries.single (-((encard_bounded_polynomial_pairs_le δ ι).1.2 : ℤ)) 1 * X 2 ^ (encard_bounded_polynomial_pairs_le δ ι).1.1

def chart_series_span (X : Fin 3 → K⸨X⸩) (E : ℕ → CommonFormallyEtaleHypersurfaceChart K) : Submodule K K⸨X⸩ :=
  Subalgebra.toSubmodule (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range ⊔ Subalgebra.toSubmodule (chart_series_algebra X) ⊔
    Submodule.span K (Set.range (chart_laurent_series X E))

variable {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart K} {X : Fin 3 → K⸨X⸩} {E : ℕ → CommonFormallyEtaleHypersurfaceChart K}

lemma single_neg_mul_chart_pow (hP : chart_series_condition δ G X) (j : ℕ) :
    HahnSeries.single (-(j : ℤ)) (1 : K) * X 0 ^ j = 1 := by
  rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp

lemma exists_homogeneous_chart_fraction (hB : number_field_absolute_value_comparison_2) (hP : chart_series_condition δ G X) {f : K⸨X⸩} (hf : f ∈ exists_lift_of_reduction X) :
    (∃ (n : ℕ) (H : CommonFormallyEtaleHypersurfaceChart K), H.IsHomogeneous n ∧ f * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : CommonFormallyEtaleHypersurfaceChart K), H.IsHomogeneous n ∧ f * X 2 ^ n = aeval X H := by
  obtain ⟨hG, -, -, h_loc_24386, hX1, ρ, hρ⟩ := hP
  rw [((hB δ K G hG).2 _ _ _ hρ).1 f] at hf
  refine (PolynomialExpansion_2.exists_homogeneous_representatives (by simp [h_loc_24386]) (by simp [hX1]) ?_ f).mp hf
  simpa using (hρ.2.1 2).1

lemma chart_series_lift (hB : number_field_absolute_value_comparison_2) (hP : chart_series_condition δ G X) : exists_lift_of_reduction X ≤ chart_series_algebra X :=
  fun _ hf => (exists_homogeneous_chart_fraction hB hP hf).1

lemma aeval_range_le_chart : (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range ≤ laurent_coordinate_algebra X :=
  fun q hq => ⟨0, by simpa using hq⟩

lemma chart_parameter_le : chart_series_algebra X ≤ laurent_coordinate_algebra X := by
  rintro q ⟨n, H, -, h⟩
  exact ⟨n, H, h.symm⟩

private lemma algebra_map_eq_single_zero_3 (c : K) : algebraMap K K⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma mul_le_order_top_pow {x : K⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : K))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma le_order_top_of_coeff_eq_zero_1 {x : K⸨X⸩} {a : ℤ} (h : ∀ i < a, x.coeff i = 0) :
    (a : WithTop ℤ) ≤ x.orderTop := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  exact HahnSeries.coeff_orderTop_ne hg.symm (h g (by rw [← hg] at hlt; exact_mod_cast hlt))

private lemma chart_series_order_nonnegative (hP : chart_series_condition δ G X) : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨-, -, -, h_loc_24386, hX1, ρ, hρ⟩ := hP
  intro i
  apply le_order_top_of_coeff_eq_zero_1
  intro m hm
  fin_cases i
  · simp [h_loc_24386, HahnSeries.coeff_single, show m ≠ 1 by omega]
  · simp [hX1, HahnSeries.coeff_one, show m ≠ 0 by omega]
  · exact (hρ.2.1 2).2 m hm

private lemma order_top_aeval_nonneg (hP : chart_series_condition δ G X) (F : CommonFormallyEtaleHypersurfaceChart K) :
    ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebra_map_eq_single_zero_3]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (chart_series_order_nonnegative hP i)

lemma chart_aeval_negative_coeff_zero (hP : chart_series_condition δ G X) (F : CommonFormallyEtaleHypersurfaceChart K) {m : ℤ} (hm : m < 0) : (aeval X F).coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hm) (order_top_aeval_nonneg hP F))

lemma coeff_eq_one_coeff_below_order (hP : chart_series_condition δ G X) (hE : laurent_chart_condition δ X E) (n : ℕ) {i : ℤ} (hi : i ≤ n) :
    (aeval X (E n)).coeff i = if i = 0 then 1 else 0 := by
  obtain ⟨-, ⟨u, ⟨U, rfl⟩, hu⟩, -, -⟩ := hE n
  have h2 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * aeval X U).orderTop := by
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 : ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
      obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
      apply le_order_top_of_coeff_eq_zero_1
      intro m hm
      rcases lt_or_eq_of_le (show m ≤ 0 by omega) with h | h
      · exact (hρ.2.1 2).2 m h
      · subst h; simpa using (hρ.2.1 2).1
    have := add_le_add (mul_le_order_top_pow h1 (n + 1)) (order_top_aeval_nonneg hP U)
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz : (X 2 ^ (n + 1) * aeval X U).coeff i = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by push_cast; exact_mod_cast (by omega : i < n + 1)) h2)
  have := congrArg (fun x : K⸨X⸩ => x.coeff i) hu
  simp only [HahnSeries.coeff_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [hz, sub_eq_zero] at this
  rw [← this, HahnSeries.coeff_one]
  split_ifs <;> rfl

lemma chart_generator_mem_subalgebra (hP : chart_series_condition δ G X) (ι : Fin (prime_matrix_condition_of_siegel_geometry δ)) : indexed_laurent_monomial δ X ι ∈ laurent_coordinate_algebra X := by
  refine ⟨(encard_bounded_polynomial_pairs_le δ ι).1.2, MvPolynomial.X 2 ^ (encard_bounded_polynomial_pairs_le δ ι).1.1, ?_⟩
  rw [indexed_laurent_monomial, mul_comm (HahnSeries.single _ _), mul_assoc, single_neg_mul_chart_pow hP, mul_one]
  simp

lemma chart_series_mul_pow (hP : chart_series_condition δ G X) (n : ℕ) :
    chart_laurent_series X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [chart_laurent_series, mul_comm (HahnSeries.single _ _), mul_assoc, single_neg_mul_chart_pow hP, mul_one]

lemma chart_span_le_subalgebra (hP : chart_series_condition δ G X) : chart_series_span X E ≤ Subalgebra.toSubmodule (laurent_coordinate_algebra X) := by
  refine sup_le (sup_le ?_ ?_) ?_
  · exact fun q hq => aeval_range_le_chart hq
  · exact fun q hq => chart_parameter_le hq
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, E n, (chart_series_mul_pow hP n).symm⟩

lemma chart_series_submodule_decomposition (hP : chart_series_condition δ G X) (hE : laurent_chart_condition δ X E) {q : K⸨X⸩} (hq : q ∈ laurent_coordinate_algebra X)
    {N : ℕ} (hz : q * X 2 ^ N ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range) :
    q ∈ Subalgebra.toSubmodule (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range ⊔
      Submodule.span K (Set.range (chart_laurent_series X E)) := by
  obtain ⟨is_compatible_lie_extension, tan_101⟩ := hq
  set S := (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have h_loc_15093 : ∀ k : ℕ, X 0 ^ k = HahnSeries.single (k : ℤ) 1 := fun k => by
    rw [hP.2.2.2.1, HahnSeries.single_pow, one_pow]; simp
  set L := max is_compatible_lie_extension N
  set v := q - ∑ n ∈ Finset.range is_compatible_lie_extension, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * chart_laurent_series X E n with h_arg_12360
  have hz2 : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · subst h; simpa using (hρ.2.1 2).1
  have hqc : ∀ m : ℤ, m < -(is_compatible_lie_extension : ℤ) → q.coeff m = 0 := by
    intro m hm
    obtain ⟨F, hF⟩ := tan_101
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hF
    have h := chart_aeval_negative_coeff_zero hP F (m := m + is_compatible_lie_extension) (by omega)
    rw [hF, h_loc_15093, HahnSeries.coeff_mul_single_add, mul_one] at h
    exact h
  have hpc : ∀ (n : ℕ) (m : ℤ), m < 0 → (chart_laurent_series X E n).coeff m = if m = -(n + 1 : ℕ) then 1 else 0 := by
    intro n m hm
    rw [chart_laurent_series, HahnSeries.coeff_single_mul, one_mul, coeff_eq_one_coeff_below_order hP hE n (by push_cast; omega)]
    push_cast
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  have wed_100 : v ∈ S := by
    obtain ⟨-, hu, hw, ht⟩ := hE L
    refine PolynomialRestriction.chart_series_order_bound hP.2.2.2.1 hP.2.2.2.2.1 hz2 (N := is_compatible_lie_extension) (M := L + 1)
      (by omega) (AlgHom.mem_range_self _ _) hu hw ht ?_ ?_ ?_
    · intro m hm
      rw [h_arg_12360, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      simp only [algebra_map_eq_single_zero_3, HahnSeries.coeff_single_mul, sub_zero, hpc _ m hm, mul_ite, mul_one,
        mul_zero]
      by_cases hmN : -(is_compatible_lie_extension : ℤ) ≤ m
      · rw [Finset.sum_eq_single_of_mem (-m - 1).toNat (by simp; omega)]
        · rw [if_pos (by omega), show (-(((-m - 1).toNat + 1 : ℕ) : ℤ)) = m by omega, sub_self]
        · intro b _ hb
          rw [if_neg (by omega)]
      · rw [hqc m (by omega), Finset.sum_eq_zero (fun b hb => by
          rw [if_neg (by simp at hb; omega)]), sub_zero]
    · rw [h_arg_12360, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ tan_101 (Subalgebra.sum_mem _ fun n hn => ?_)
      have hn' : n + 1 ≤ is_compatible_lie_extension := by simp at hn; omega
      rw [mul_assoc, show X 0 ^ is_compatible_lie_extension = X 0 ^ (n + 1) * X 0 ^ (is_compatible_lie_extension - (n + 1)) by
        rw [← pow_add]; congr 1; omega, ← mul_assoc (chart_laurent_series X E n), chart_series_mul_pow hP]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) (Subalgebra.pow_mem _ (hX 0) _))
    · rw [h_arg_12360, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ ?_ (Subalgebra.sum_mem _ fun n hn => ?_)
      · rw [show X 2 ^ (L + 1) = X 2 ^ N * X 2 ^ (L + 1 - N) by
          rw [← pow_add]; congr 1; omega, ← mul_assoc]
        exact Subalgebra.mul_mem _ hz (Subalgebra.pow_mem _ (hX 2) _)
      · have four_mul_sq_le_size : n ≤ L := by simp at hn; omega
        obtain ⟨-, -, ⟨w, h_loc_23872, hw⟩, -⟩ := hE n
        have hlo_148 : chart_laurent_series X    E n * X 2 ^ (n + 1) = w := by
          rw [chart_laurent_series, mul_assoc,   mul_comm (aeval X (E n)), hw, ← mul_assoc,
            single_neg_mul_chart_pow hP,             one_mul]
        rw [mul_assoc, show X 2     ^ (L + 1) = X 2 ^ (n + 1) * X 2 ^ (L - n) by
          rw [← pow_add]; congr     1; omega, ← mul_assoc (chart_laurent_series X E n), hlo_148]
        exact Subalgebra.mul_mem    _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.mul_mem _     h_loc_23872 (Subalgebra.pow_mem _ (hX 2) _))
  have hqv : q = v + ∑ n ∈ Finset.range is_compatible_lie_extension, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * chart_laurent_series X E n := by
    rw [h_arg_12360]; ring
  rw [hqv]
  refine Submodule.add_mem _ (Submodule.mem_sup_left wed_100) (Submodule.mem_sup_right ?_)
  exact Submodule.sum_mem _ fun n _ => by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))

lemma mul_mem_chart_subalgebra (hB : number_field_absolute_value_comparison_2) (hP : chart_series_condition δ G X) {f : K⸨X⸩} (hf : f ∈ exists_lift_of_reduction X)
    {q : K⸨X⸩} (hq : q ∈ laurent_coordinate_algebra X) : f * q ∈ laurent_coordinate_algebra X :=
  Subalgebra.mul_mem _ (chart_parameter_le (chart_series_lift hB hP hf)) hq

lemma chart_scaled_remainder_mem_range (hP : chart_series_condition δ G X) (hE : laurent_chart_condition δ X E) (n : ℕ) :
    chart_laurent_series X E n * X 2 ^ (n + 1) ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range := by
  obtain ⟨-, -, ⟨w, h_loc_23872, hw⟩, -⟩ := hE n
  rw [chart_laurent_series, mul_assoc, mul_comm (aeval X (E n)), hw, ← mul_assoc, single_neg_mul_chart_pow hP, one_mul]
  exact h_loc_23872

lemma mul_mem_stable_submodule (hB : number_field_absolute_value_comparison_2) (hP : chart_series_condition δ G X) (hE : laurent_chart_condition δ X E)
    {f : K⸨X⸩} (hf : f ∈ exists_lift_of_reduction X) {q : K⸨X⸩} (hq : q ∈ chart_series_span X E) : f * q ∈ chart_series_span X E := by
  obtain ⟨-, polynomial_family_relation, BoundedAlgebraicInteger, -, hfz⟩ := exists_homogeneous_chart_fraction hB hP hf
  have key : ∀ x ∈ laurent_coordinate_algebra X, ∀ M : ℕ, x * X 2 ^ M ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range →
      f * x ∈ chart_series_span X E := by
    intro x hx M h_loc_19113
    have h := chart_series_submodule_decomposition hP hE (mul_mem_chart_subalgebra hB hP hf hx) (N := polynomial_family_relation + M) (by
      rw [pow_add, show f * x * (X 2 ^ polynomial_family_relation * X 2 ^ M) = (f * X 2 ^ polynomial_family_relation) * (x * X 2 ^ M) by ring, hfz]
      exact Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) h_loc_19113)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
    rw [← hab]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ha)) (Submodule.mem_sup_right hb)
  suffices h : chart_series_span X E ≤ (chart_series_span X E).comap (LinearMap.mulLeft K f) from h hq
  refine sup_le (sup_le ?_ ?_) ?_
  · intro a ha
    exact key a (aeval_range_le_chart ha) 0 (by simpa using ha)
  · intro b hb
    exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Subalgebra.mul_mem _ (chart_series_lift hB hP hf) hb))
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact key _ (chart_span_le_subalgebra hP (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self n))))
      (n + 1)
      (chart_scaled_remainder_mem_range hP hE n)

private lemma exists_factor_lowest_power (N : Polynomial K) (hN : N ≠ 0) :
    ∃ (m : ℕ) (c : K) (h : Polynomial K), c ≠ 0 ∧ N = Polynomial.X ^ m * (Polynomial.C c + Polynomial.X * h) := by
  induction hd : N.natDegree using Nat.strong_induction_on generalizing N with
  | _ d ih =>
    by_cases h0 : N.coeff 0 = 0
    · have hN' : N = Polynomial.X * N.divX := by
        have := Polynomial.X_mul_divX_add N
        rw [h0, map_zero, add_zero] at this
        exact this.symm
      have height_ratio_le : N.divX ≠ 0 := fun h => hN (by rw [hN', h, mul_zero])
      have hlt : N.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have : N.natDegree ≠ 0 := by
          intro hz
          rw [Polynomial.natDegree_eq_zero] at hz
          obtain ⟨a, ha⟩ := hz
          rw [← ha, Polynomial.coeff_C_zero] at h0
          exact hN (by rw [← ha, h0, map_zero])
        omega
      obtain ⟨m, c, h, hc, he⟩ := ih _ hlt N.divX height_ratio_le rfl
      exact ⟨m + 1, c, h, hc, by rw [hN', he, pow_succ]; ring⟩
    · exact ⟨0, N.coeff 0, N.divX, h0, by rw [pow_zero, one_mul, add_comm, Polynomial.X_mul_divX_add]⟩

lemma exists_inverse_mul_mod_submodule (hB : number_field_absolute_value_comparison_2) (hP : chart_series_condition δ G X) {f : K⸨X⸩} (hf : f ∈ exists_lift_of_reduction X)
    (eq_zero_of_rat_mul_integral : f ≠ 0) {q : K⸨X⸩} (hq : q ∈ laurent_coordinate_algebra X) :
    ∃ q' ∈ laurent_coordinate_algebra X, f * q' - q ∈ chart_series_span X E := by
  obtain ⟨⟨n, F, -, h_inj_66⟩, -⟩ := exists_homogeneous_chart_fraction hB hP hf
  obtain ⟨L, h_loc_433⟩ := hq
  have h_loc_24386 : X 0 ≠ 0 := by
    rw [hP.2.2.2.1]; exact HahnSeries.single_ne_zero one_ne_zero
  have hF0 : aeval X F ≠ 0 := by rw [← h_inj_66]; exact mul_ne_zero eq_zero_of_rat_mul_integral (pow_ne_zero _ h_loc_24386)
  obtain ⟨f', h_arg_14259, N, hN, h_loc_20310⟩ := MvPolynomialIntegral.exists_polynomial_quotient_of_mem_adjoin_1 hP (AlgHom.mem_range_self _ F) hF0
  obtain ⟨m, c, h, hc, rfl⟩ := exists_factor_lowest_power N hN
  set S := (aeval X : CommonFormallyEtaleHypersurfaceChart K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have h_mem_2369 : Polynomial.aeval (X 0) h ∈ S := by
    have : Algebra.adjoin K {X 0} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hX 0))
    exact this (Polynomial.aeval_mem_adjoin_singleton K (X 0))
  set t : K⸨X⸩ := -(X 0 * Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹ with h_arg_10601
  have htS : t ∈ S := Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (hX 0) h_mem_2369))
    (Subalgebra.algebraMap_mem _ _)
  have hct : algebraMap K K⸨X⸩ c * (1 - t) = algebraMap K K⸨X⸩ c + X 0 * Polynomial.aeval (X 0) h := by
    have hcc : algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    rw [h_arg_10601]
    linear_combination (X 0 * Polynomial.aeval (X 0) h) * hcc
  have h_loc_23684 : HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m = 1 := single_neg_mul_chart_pow hP m
  set P : K⸨X⸩ := ∑ i ∈ Finset.range L, t ^ i
  have h_loc_14536 : P ∈ S := Subalgebra.sum_mem _ fun i _ => Subalgebra.pow_mem _ htS _
  refine ⟨f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1, ?_, ?_⟩
  · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ⟨L, h_loc_433⟩) ⟨m, by rw [h_loc_23684]; exact Subalgebra.one_mem _⟩
    exact aeval_range_le_chart (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h_arg_14259
      (Subalgebra.pow_mem _ (hX 0) _)) (Subalgebra.algebraMap_mem _ _)) h_loc_14536)
  · have h_loc_3471 : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) - q =
        -(t ^ L * q) := by
      have h1 : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) =
          (aeval X F * f') * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1 := by
        rw [← h_inj_66]; ring
      rw [h1, h_loc_20310]
      simp only [map_mul, map_pow, Polynomial.aeval_X, map_add, Polynomial.aeval_C]
      rw [← hct]
      have h_loc_24468 : (1 - t) * P = 1 - t ^ L := by
        rw [show (1 - t) * P = -((∑ i ∈ Finset.range L, t ^ i) * (t - 1)) by simp only [P]; ring, geom_sum_mul]
        ring
      calc X 0 ^ m * (algebraMap K K⸨X⸩ c * (1 - t)) * algebraMap K K⸨X⸩ c⁻¹ * P * q *
            HahnSeries.single (-(m : ℤ)) 1 - q
          = (HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m) *
              (algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹) * ((1 - t) * P) * q - q := by ring
        _ = -(t ^ L * q) := by
          rw [h_loc_23684, ← map_mul, mul_inv_cancel₀ hc, map_one, h_loc_24468]; ring
    rw [h_loc_3471]
    refine Submodule.neg_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
    obtain ⟨F', hF'⟩ := h_loc_433
    have h_le_2284 : t ^ L = X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L := by
      rw [← mul_pow]; congr 1; rw [h_arg_10601]; ring
    show t ^ L * q ∈ S
    rw [h_le_2284, show X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L * q =
      (q * X 0 ^ L) * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L by ring]
    exact Subalgebra.mul_mem _ ⟨F', hF'⟩ (Subalgebra.pow_mem _ (Subalgebra.mul_mem _
      (Subalgebra.neg_mem _ h_mem_2369) (Subalgebra.algebraMap_mem _ _)) _)

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.MvPolynomialSupport_1

module

public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial Filter Topology

namespace multivariate_elimination_condition

theorem nested_aeval_eq_map_eval {A : Type} [CommRing A] [Algebra ℚ A] (x y : A) (p : BinaryPolynomial_1) :
    aevalAeval x y p = (p.map (aeval x).toRingHom).eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n a => simp [eval_map, aeval_def]

theorem map_103 {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (p : BinaryPolynomial_1) : φ (aevalAeval x y p) = aevalAeval (φ x) (φ y) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n a => simp [aeval_algHom_apply]

theorem iterated_aeval_eq_sum (R : BinaryPolynomial_1) (s y : ℂ) :
    aevalAeval s y R = ∑ k ∈ Finset.range (R.natDegree + 1), aeval s (R.coeff k) * y ^ k := by
  rw [nested_aeval_eq_map_eval, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp [coeff_map]

theorem continuous_binary_eval (R : BinaryPolynomial_1) : Continuous fun t : ℂ × ℂ => aevalAeval t.1 t.2 R :=
  (continuous_finsetSum _ fun k _ =>
    ((Polynomial.continuous_aeval _).comp continuous_fst).mul (continuous_snd.pow k)).congr
    fun t => (iterated_aeval_eq_sum R t.1 t.2).symm

def finsum_over_fiber_eq_base_add_ite (R : BinaryPolynomial_1) (s y y' : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (R.natDegree + 1),
    aeval s (R.coeff k) * ∑ j ∈ Finset.range k, y' ^ j * y ^ (k - 1 - j)

theorem binary_eval_sub_factor (R : BinaryPolynomial_1) (s y y' : ℂ) :
    aevalAeval s y' R - aevalAeval s y R = finsum_over_fiber_eq_base_add_ite R s y y' * (y' - y) := by
  rw [iterated_aeval_eq_sum, iterated_aeval_eq_sum, finsum_over_fiber_eq_base_add_ite, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, geom_sum₂_mul, mul_sub]

theorem continuous_divided_difference (R : BinaryPolynomial_1) : Continuous fun t : ℂ × ℂ × ℂ => finsum_over_fiber_eq_base_add_ite R t.1 t.2.1 t.2.2 :=
  continuous_finsetSum _ fun _ _ => ((Polynomial.continuous_aeval _).comp continuous_fst).mul
    (continuous_finsetSum _ fun j _ => (continuous_snd.snd.pow j).mul (continuous_snd.fst.pow _))

def exists_nearby_value_with_bounded_finset (R : BinaryPolynomial_1) : ℂ[X] := R.map (aeval (0 : ℂ)).toRingHom

theorem eval_specialization_at_zero (R : BinaryPolynomial_1) (y : ℂ) : (exists_nearby_value_with_bounded_finset R).eval y = aevalAeval 0 y R :=
  (nested_aeval_eq_map_eval 0 y R).symm

theorem frame_integrality_bound (R : BinaryPolynomial_1) : exists_nearby_value_with_bounded_finset R = (R.map (evalRingHom 0)).map (algebraMap ℚ ℂ) := by
  rw [exists_nearby_value_with_bounded_finset, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem monic_sub_const_nat_degree {R : BinaryPolynomial_1} (hR : R.Monic) : (exists_nearby_value_with_bounded_finset R).Monic := hR.map _

theorem nat_degree_preserved_of_monic {R : BinaryPolynomial_1} (hR : R.Monic) : (exists_nearby_value_with_bounded_finset R).natDegree = R.natDegree :=
  hR.natDegree_map _

theorem diagonal_divided_difference_eq_derivative (R : BinaryPolynomial_1) (a : ℂ) : finsum_over_fiber_eq_base_add_ite R 0 a a = (exists_nearby_value_with_bounded_finset R).derivative.eval a := by
  rw [derivative_eval, sum_over_range' (exists_nearby_value_with_bounded_finset R) (fun n => by simp) (R.natDegree + 1)
    (Nat.lt_succ_of_le (natDegree_map_le : (exists_nearby_value_with_bounded_finset R).natDegree ≤ R.natDegree)), finsum_over_fiber_eq_base_add_ite]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∑ j ∈ Finset.range k, a ^ j * a ^ (k - 1 - j) = k * a ^ (k - 1) := by
    rw [Finset.sum_congr rfl fun j hj => (by
      rw [← pow_add, show j + (k - 1 - j) = k - 1 by have := Finset.mem_range.mp hj; omega] :
        a ^ j * a ^ (k - 1 - j) = a ^ (k - 1))]
    simp
  rw [h, exists_nearby_value_with_bounded_finset, coeff_map]
  simp [mul_assoc]

theorem derivative_eval_ne_zero {R : BinaryPolynomial_1} (hsep : (exists_nearby_value_with_bounded_finset R).Separable) {a : ℂ}
    (ha : (exists_nearby_value_with_bounded_finset R).IsRoot a) : (exists_nearby_value_with_bounded_finset R).derivative.eval a ≠ 0 := by
  simpa using hsep.aeval_derivative_ne_zero (x := a) (by simpa using ha)

theorem exists_common_number_field {R : BinaryPolynomial_1} (hR : R.Monic) {a : ℂ} (h0 : (exists_nearby_value_with_bounded_finset R).eval a = 0)
    (h1 : (exists_nearby_value_with_bounded_finset R).derivative.eval a ≠ 0) :
    ∃ η : PowerSeries ℂ, aevalAeval PowerSeries.X η R = 0 ∧ PowerSeries.constantCoeff η = a := by
  set f := R.map (aeval (PowerSeries.X : PowerSeries ℂ)).toRingHom
  have hc : (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ).comp
      (aeval (R := ℚ) (PowerSeries.X : PowerSeries ℂ)).toRingHom =
        (aeval (R := ℚ) (0 : ℂ)).toRingHom := by
    ext <;> simp
  have hf : f.map PowerSeries.constantCoeff = exists_nearby_value_with_bounded_finset R := by
    rw [Polynomial.map_map, hc]
    rfl
  have key : ∀ p : (PowerSeries ℂ)[X], PowerSeries.constantCoeff (p.eval (PowerSeries.C a)) =
      (p.map PowerSeries.constantCoeff).eval a := fun p => by
    simpa using (eval_map_apply (p := p) PowerSeries.constantCoeff (PowerSeries.C a)).symm
  obtain ⟨η, scaled_root_bound, hmem⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) f
    (hR.map _) (PowerSeries.C a)
    (by rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, key, hf, h0])
    ((PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [key, ← derivative_map, hf]
      exact h1.isUnit)).map _)
  refine ⟨η, by rw [nested_aeval_eq_map_eval]; exact scaled_root_bound, ?_⟩
  rwa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
    sub_eq_zero] at hmem

theorem truncation_residual_eq_pow_mul {R : BinaryPolynomial_1} {η : PowerSeries ℂ} (hη : aevalAeval PowerSeries.X η R = 0)
    (M : ℕ) : ∃ H : ℂ[X], ∀ s : ℂ,
      aevalAeval s ((PowerSeries.trunc M η).eval s) R = s ^ M * H.eval s := by
  have hG : X ^ M ∣ (aevalAeval (X : ℂ[X]) (PowerSeries.trunc M η) R : ℂ[X]) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [← Polynomial.coeff_coe]
    have e := map_103 ((Polynomial.coeToPowerSeries.algHom ℂ).restrictScalars ℚ)
        X (PowerSeries.trunc M η) R
    simp only [AlgHom.coe_restrictScalars', Polynomial.coeToPowerSeries.algHom_apply,
      Algebra.algebraMap_self, PowerSeries.map_id, Polynomial.coe_X, id] at e
    have hdvd : (PowerSeries.X : PowerSeries ℂ) ^ M ∣
        ((aevalAeval (X : ℂ[X]) (PowerSeries.trunc M η) R : ℂ[X]) : PowerSeries ℂ) := by
      rw [e, ← sub_zero (aevalAeval _ _ R), ← hη, nested_aeval_eq_map_eval, nested_aeval_eq_map_eval]
      refine dvd_trans ?_ (sub_dvd_eval_sub _ _ _)
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      simp [PowerSeries.coeff_trunc, hm]
    exact PowerSeries.X_pow_dvd_iff.mp hdvd k hk
  obtain ⟨H, hH⟩ := hG
  refine ⟨H, fun s => ?_⟩
  have h := map_103 ((Polynomial.aeval s).restrictScalars ℚ) X (PowerSeries.trunc M η) R
  simp only [AlgHom.coe_restrictScalars', aeval_X, coe_aeval_eq_eval] at h
  rw [← h, hH, eval_mul, eval_pow, eval_X]

theorem plane_root_polynomial_growth {R : BinaryPolynomial_1} (hR : R.Monic) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s θ : ℂ, ‖s‖ ≤ 1 → aevalAeval s θ R = 0 → ‖θ‖ ≤ K := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖)
    (continuous_finsetSum _ fun _ _ => (Polynomial.continuous_aeval _).norm).continuousOn
  refine ⟨max 1 L, zero_le_one.trans (le_max_left _ _), fun s θ hs hθ => ?_⟩
  rw [iterated_aeval_eq_sum, Finset.sum_range_succ, hR.coeff_natDegree, map_one, one_mul] at hθ
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖θ‖ := (le_max_left _ _).trans_lt hlt
  have hL' : ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖ ≤ L := by
    have := hL s (mem_closedBall_zero_iff.mpr hs)
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at this
  rcases Nat.eq_zero_or_pos R.natDegree with hd | hd
  · simp [hd] at hθ
  have ten_101 : ‖θ‖ ^ R.natDegree ≤ L * ‖θ‖ ^ (R.natDegree - 1) := calc
    ‖θ‖ ^ R.natDegree = ‖∑ k ∈ Finset.range R.natDegree, aeval s (R.coeff k) * θ ^ k‖ := by
      rw [← norm_pow, eq_neg_of_add_eq_zero_right hθ, norm_neg]
    _ ≤ ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖ * ‖θ‖ ^ k :=
      (norm_sum_le _ _).trans (le_of_eq (by simp [norm_pow]))
    _ ≤ ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖ * ‖θ‖ ^ (R.natDegree - 1) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1.le (by have := Finset.mem_range.mp hk; omega)) (norm_nonneg _)
    _ ≤ L * ‖θ‖ ^ (R.natDegree - 1) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hL' (by positivity)
  rw [← Nat.sub_add_cancel hd, pow_succ', Nat.add_sub_cancel] at ten_101
  exact (not_lt.mpr (le_of_mul_le_mul_right ten_101 (by positivity))) ((le_max_right _ _).trans_lt hlt)

theorem exists_nearby_root_1 {R : BinaryPolynomial_1} (hR : R.Monic) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, ∀ s θ : ℂ, ‖s‖ < σ → aevalAeval s θ R = 0 → ∃ a ∈ (exists_nearby_value_with_bounded_finset R).roots, ‖θ - a‖ < ε := by
  obtain ⟨K, -, hK⟩ := plane_root_polynomial_growth hR
  have hU := ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) K)
    ).uniformContinuousOn_of_continuous (continuous_binary_eval R).continuousOn
  obtain ⟨σ₀, h_ne_zero_819, hσ⟩ := Metric.uniformContinuousOn_iff.mp hU (ε ^ R.natDegree) (by positivity)
  refine ⟨min 1 σ₀, lt_min one_pos h_ne_zero_819, fun s θ hs hθ => ?_⟩
  have hs1 : ‖s‖ ≤ 1 := (hs.trans_le (min_le_left _ _)).le
  have h_loc_3681 := hK s θ hs1 hθ
  have h_loc_18716 : ‖(exists_nearby_value_with_bounded_finset R).eval θ‖ < ε ^ R.natDegree := by
    have := hσ (s, θ) ⟨by simpa using hs1, by simpa using h_loc_3681⟩ (0, θ) ⟨by simp, by simpa using h_loc_3681⟩
      (by simpa [Prod.dist_eq] using hs.trans_le (min_le_right _ _))
    rw [eval_specialization_at_zero]
    simpa [hθ, dist_eq_norm] using this
  by_contra hno
  push Not at hno
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_sub_const_nat_degree hR)
    IsAlgClosed.card_roots_eq_natDegree
  have exi_115 : ‖(exists_nearby_value_with_bounded_finset R).eval θ‖ = ((exists_nearby_value_with_bounded_finset R).roots.map fun a => ‖θ - a‖).prod := by
    conv_lhs => rw [← hfac]
    rw [eval_multiset_prod, ← normHom_apply, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp
  have hle := Multiset.prod_map_le_prod_map₀ (s := (exists_nearby_value_with_bounded_finset R).roots) (fun _ => ε)
    (fun a => ‖θ - a‖) (fun _ _ => hε.le) hno
  rw [← exi_115, Multiset.map_const', Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree,
    nat_degree_preserved_of_monic hR] at hle
  exact (not_lt.mpr hle) h_loc_18716

theorem divided_difference_norm_lower_bound {R : BinaryPolynomial_1} (hR : R.Monic) (hsep : (exists_nearby_value_with_bounded_finset R).Separable) :
    ∃ ρ > 0, ∀ a ∈ (exists_nearby_value_with_bounded_finset R).roots, ∀ s y y' : ℂ, ‖s‖ < ρ → ‖y - a‖ < ρ → ‖y' - a‖ < ρ →
      ‖(exists_nearby_value_with_bounded_finset R).derivative.eval a‖ / 2 < ‖finsum_over_fiber_eq_base_add_ite R s y y'‖ := by
  have hS : ∀ᶠ t in 𝓝 (0 : ℂ × ℂ × ℂ), ∀ a ∈ (exists_nearby_value_with_bounded_finset R).roots.toFinset,
      ‖(exists_nearby_value_with_bounded_finset R).derivative.eval a‖ / 2 < ‖finsum_over_fiber_eq_base_add_ite R t.1 (a + t.2.1) (a + t.2.2)‖ := by
    rw [eventually_all_finset]
    intro a ha
    have hc : Continuous fun t : ℂ × ℂ × ℂ => ‖finsum_over_fiber_eq_base_add_ite R t.1 (a + t.2.1) (a + t.2.2)‖ :=
      ((continuous_divided_difference R).comp (continuous_fst.prodMk ((continuous_const.add
        continuous_snd.fst).prodMk (continuous_const.add continuous_snd.snd)))).norm
    refine (hc.tendsto 0).eventually_const_lt ?_
    have eva_108 := derivative_eval_ne_zero hsep ((mem_roots (monic_sub_const_nat_degree hR).ne_zero).mp
      (Multiset.mem_toFinset.mp ha))
    simpa [diagonal_divided_difference_eq_derivative] using half_lt_self (norm_pos_iff.mpr eva_108)
  obtain ⟨ρ, hρ, h_mem_1920⟩ := Metric.eventually_nhds_iff.mp hS
  refine ⟨ρ, hρ, fun a ha s y y' hs hy hy' => ?_⟩
  have := h_mem_1920 (y := (s, y - a, y' - a)) (by simp [dist_eq_norm, hs, hy, hy'])
    a (Multiset.mem_toFinset.mpr ha)
  simpa using this

theorem truncation_near_constant_coeff (η : ℂ → PowerSeries ℂ) (T : Finset ℂ) (M : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ a ∈ T, 0 < M →
      ‖(PowerSeries.trunc M (η a)).eval s - PowerSeries.constantCoeff (η a)‖ < ρ := by
  rw [eventually_all_finset]
  intro a _
  rcases Nat.eq_zero_or_pos M with hM | hM
  · exact Eventually.of_forall fun _ h => absurd h (by omega)
  have h0 : (PowerSeries.trunc M (η a)).eval 0 = PowerSeries.constantCoeff (η a) := by
    simp [← coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc, hM]
  have ht := (PowerSeries.trunc M (η a)).continuous.tendsto 0
  rw [h0] at ht
  exact (ht.eventually (Metric.ball_mem_nhds _ hρ)).mono fun s hs _ => by
    simpa [dist_eq_norm] using hs

theorem exists_uniform_norm_imaginary_bounds {R : BinaryPolynomial_1} (hR : R.Monic) (hsep : (exists_nearby_value_with_bounded_finset R).Separable)
    (η : ℂ → PowerSeries ℂ) (hη : ∀ a ∈ (exists_nearby_value_with_bounded_finset R).roots,
      aevalAeval PowerSeries.X (η a) R = 0 ∧ PowerSeries.constantCoeff (η a) = a) (M : ℕ) :
    ∃ B δ : ℝ, 0 < δ ∧ ∀ s θ : ℂ, ‖s‖ ≤ δ → aevalAeval s θ R = 0 → ∃ a ∈ (exists_nearby_value_with_bounded_finset R).roots,
      ‖θ - (PowerSeries.trunc M (η a)).eval s‖ ≤ B * ‖s‖ ^ M ∧
      ∀ θ' : ℂ, aevalAeval s θ' R = 0 → ‖θ' - θ‖ ≤ δ → θ' = θ := by
  set T := (exists_nearby_value_with_bounded_finset R).roots.toFinset
  set v : ℂ → ℝ := fun a => ‖(exists_nearby_value_with_bounded_finset R).derivative.eval a‖
  obtain ⟨ρ, hρ, h_le_7000⟩ := divided_difference_norm_lower_bound hR hsep
  obtain ⟨σ₁, h_loc_6297, h_loc_19040⟩ := exists_nearby_root_1 hR (half_pos hρ)
  have hC : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ (a ∈ (exists_nearby_value_with_bounded_finset R).roots → ∀ s : ℂ, ‖s‖ ≤ 1 →
      ‖aevalAeval s ((PowerSeries.trunc M (η a)).eval s) R‖ ≤ C * ‖s‖ ^ M) := by
    intro a
    by_cases ha : a ∈ (exists_nearby_value_with_bounded_finset R).roots
    · obtain ⟨H, hH⟩ := truncation_residual_eq_pow_mul (hη a ha).1 M
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        (f := fun s => H.eval s) H.continuous.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun _ s hs => ?_⟩
      rw [hH, norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC s (mem_closedBall_zero_iff.mpr hs)).trans
        (le_max_left _ _)) (by positivity)
    · exact ⟨0, le_rfl, fun h => absurd h ha⟩
  choose C analytic_geometry hC using hC
  obtain ⟨K, hK0, hK⟩ := plane_root_polynomial_growth hR
  have h_loc_5629 : ∀ a, 0 ≤ 2 * C a / v a := fun a => by have := analytic_geometry a; positivity
  obtain ⟨σ₂, h_lt_1193, h_arg_9412⟩ := Metric.eventually_nhds_iff.mp (truncation_near_constant_coeff η T M hρ)
  have hm : 0 < min (min σ₁ σ₂) (min 1 ρ) := lt_min (lt_min h_loc_6297 h_lt_1193) (lt_min one_pos hρ)
  refine ⟨K + ∑ a ∈ T, 2 * C a / v a, min (min σ₁ σ₂) (min 1 ρ) / 2, half_pos hm,
    fun s θ hs hθ => ?_⟩
  have eval2_smul_of_is_homogeneous : ‖s‖ < min (min σ₁ σ₂) (min 1 ρ) := hs.trans_lt (half_lt_self hm)
  simp only [lt_min_iff] at eval2_smul_of_is_homogeneous
  obtain ⟨⟨hs₁, hs₂⟩, hs1, h_lt_60⟩ := eval2_smul_of_is_homogeneous
  have h_le_380 : min (min σ₁ σ₂) (min 1 ρ) / 2 ≤ ρ / 2 :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) two_pos.le
  obtain ⟨a, ha, h_loc_1157⟩ := h_loc_19040 s θ hs₁ hθ
  have h_loc_10277 : a ∈ T := Multiset.mem_toFinset.mpr ha
  have wed_100 : 0 < v a := norm_pos_iff.mpr (derivative_eval_ne_zero hsep
    ((mem_roots (monic_sub_const_nat_degree hR).ne_zero).mp ha))
  refine ⟨a, ha, ?_, fun θ' h_loc_10794 hd => ?_⟩
  · rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      simpa using (hK s θ hs1.le hθ).trans (le_add_of_nonneg_right (Finset.sum_nonneg
        fun b _ => h_loc_5629 b))
    set y := (PowerSeries.trunc M (η a)).eval s
    have hy : ‖y - a‖ < ρ := by
      simpa [(hη a ha).2] using h_arg_9412 (y := s) (by simpa using hs₂) a h_loc_10277 hM
    have exists_bounded_automorphy_factor_1 := h_le_7000 a ha s y θ h_lt_60 hy (by linarith)
    have heq := binary_eval_sub_factor R s y θ
    rw [hθ, zero_sub] at heq
    have hnorm : ‖finsum_over_fiber_eq_base_add_ite R s y θ‖ * ‖θ - y‖ ≤ C a * ‖s‖ ^ M := by
      rw [← norm_mul, ← heq, norm_neg]
      exact hC a ha s hs1.le
    have h1 : v a / 2 * ‖θ - y‖ ≤ C a * ‖s‖ ^ M :=
      (mul_le_mul_of_nonneg_right exists_bounded_automorphy_factor_1.le (norm_nonneg _)).trans hnorm
    have h2 : ‖θ - y‖ ≤ 2 * C a / v a * ‖s‖ ^ M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ wed_100]
      nlinarith
    have h3 : 2 * C a / v a ≤ K + ∑ a ∈ T, 2 * C a / v a :=
      (Finset.single_le_sum (f := fun b => 2 * C b / v b) (fun b _ => h_loc_5629 b) h_loc_10277).trans
        (le_add_of_nonneg_left hK0)
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  · have h_lt_551 : ‖θ' - a‖ < ρ := calc
      ‖θ' - a‖ = ‖(θ' - θ) + (θ - a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖θ' - θ‖ + ‖θ - a‖ := norm_add_le _ _
      _ < ρ := by linarith
    have exists_bounded_automorphy_factor_1 := h_le_7000 a ha s θ θ' h_lt_60 (by linarith) h_lt_551
    have heq := binary_eval_sub_factor R s θ θ'
    rw [hθ, h_loc_10794, sub_zero] at heq
    have eva_108 : finsum_over_fiber_eq_base_add_ite R s θ θ' ≠ 0 := norm_pos_iff.mp ((by positivity : 0 ≤ v a / 2).trans_lt exists_bounded_automorphy_factor_1)
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left eva_108)

end multivariate_elimination_condition

open multivariate_elimination_condition in
theorem polynomial_property_of_mv_polynomial : multivariate_elimination_condition := by
  intro R hR h_lt_1065
  have hsep : (exists_nearby_value_with_bounded_finset R).Separable := by
    rw [frame_integrality_bound]
    exact h_lt_1065.map
  have hlift : ∀ a : ℂ, ∃ η : PowerSeries ℂ, a ∈ (exists_nearby_value_with_bounded_finset R).roots →
      aevalAeval PowerSeries.X η R = 0 ∧ PowerSeries.constantCoeff η = a := by
    intro a
    by_cases ha : a ∈ (exists_nearby_value_with_bounded_finset R).roots
    · have hr := (mem_roots (monic_sub_const_nat_degree hR).ne_zero).mp ha
      obtain ⟨η, h⟩ := exists_common_number_field hR hr (derivative_eval_ne_zero hsep hr)
      exact ⟨η, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose η hη using hlift
  have hcard : (exists_nearby_value_with_bounded_finset R).roots.toFinset.card = R.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      nat_degree_preserved_of_monic hR]
  set e := Finset.equivFinOfCardEq hcard
  refine ⟨fun i => η (e.symm i), fun i => (hη _ (Multiset.mem_toFinset.mp (e.symm i).2)).1,
    fun M => ?_⟩
  obtain ⟨B, δ, hδ, h⟩ := exists_uniform_norm_imaginary_bounds hR hsep η hη M
  refine ⟨B, δ, hδ, fun s θ hs hθ => ?_⟩
  obtain ⟨a, ha, h1, h2⟩ := h s θ hs hθ
  exact ⟨e ⟨a, Multiset.mem_toFinset.mpr ha⟩, by simpa using h1, h2⟩

end w_arith.Deduction_1.RationalValues_1

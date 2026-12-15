module
public import P.PrimeIdealExtensionStep_M75466

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (UniformBoxBounds IsRat eventually_ninth_pow_le_bound eventually_exists_rat_combination eventually_tuple_exception_bound dist_map_to_residue_field_le)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.hol_101
export _root_.Ari_102.PrimeLocalAnalysis.hol_101 (outside_exception_forall exists_coeff_not_dvd)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.hol_101
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
export _root_.Ari_102.PrimeLocalAnalysis.Sc (inu_100)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.polynomial_point_condition
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}

theorem prime_measure_bound_le {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l)
    (hR : (R : ℝ) ≤ l) : prime_measure_bound C k R k ≤ 4 * C * l ^ 6 := by
  have N₁ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have N₂ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have L₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by linarith)
  have L₂ : Real.log (2 * k * R) ≤ 2 * l ^ 2 :=
    (Real.log_le_self (by positivity)).trans
      (by nlinarith [mul_le_mul hk hR (by positivity) (by linarith)])
  have T₁ : C * k ^ 3 * R ^ 2 * Real.log (2 * k) ≤ C * l ^ 3 * l ^ 2 * (2 * l) := by gcongr
  have T₂ : C * (k * R) ^ 2 * Real.log (2 * k * R) ≤ C * (l * l) ^ 2 * (2 * l ^ 2) := by gcongr
  unfold prime_measure_bound
  linarith

theorem uniform_criterion_of_avoiding_integers {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (Q, 1)) := by
  have h := uniform_criterion_of_nonvanishing E.toData_1 (fun v => (E.cast v).trans (congrArg _ (hg v))) (Q := Q)
    fun v => by exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)
  simpa [eventually_bounded_family_relation_of_mem_adjoin] using h

theorem box_height_log_bound (hA : UniformBoxBounds d C) {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {R Q : ℕ} (hQ : 1 ≤ Q)
    (hR : ∀ v, E.R v = R) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation *
        (∑ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation - isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation)) + (k + 1) * prime_measure_bound C k R E.H := by
  have h_loc_19600 : ht ((Q : ℤ), 1) = Real.log Q := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, max_eq_left hQ]
  have hmax : ∀ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v ((Q : ℤ), 1) : ℝ)|) 0 = 0 := fun v => by
    refine max_eq_right ?_
    rw [h_loc_19600, sub_nonpos]
    exact Real.log_le_log (Nat.cast_pos.2 hQ) (le_abs.2 (Or.inl (by simp [DenseRationalPlaceSystem.IntegralUnimodularTuple.u, hg])))
  obtain ⟨h₁, h₂, -⟩ := hA.log_measure_condition E R ((Q : ℤ), 1) (DenseRationalPlaceSystem.LocalDivisorSpaces.triv A) hR isCoprime_one_right
    (uniform_criterion_of_avoiding_integers E hg hQ) (by simp [DenseRationalPlaceSystem.LocalDivisorSpaces.triv])
  simp only [hmax, Finset.sum_const_zero, mul_zero, sub_zero, d.log_triv_eq_degree] at h₁
  rw [h_loc_19600] at h₁ h₂
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₂ v
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  simp at hs
  nlinarith [hs, h₁]

theorem uniform_measure_of_box_bounds (hA : UniformBoxBounds d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (R Q : ℕ), 1 ≤ Q → (∀ v, E.R v = R) →
    (∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation *
        (∑ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation - isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation)) + s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [eventually_le_scale_parameter (max 1 (8 * C))] with s hs k E R Q hQ hR hg hH hk h_loc_10868
  have hC := hA.nonneg
  have hlc : 1 ≤ s.lam ^ c := one_le_pow₀ ((le_max_left _ _).trans hs)
  have e := box_height_log_bound hA E hQ hR hg
  rw [hH] at e
  have b := mul_le_mul_of_nonneg_left (prime_measure_bound_le hC hlc hk h_loc_10868) (by positivity : (0 : ℝ) ≤ k + 1)
  have c₁ : ((k : ℝ) + 1) * (4 * C * (s.lam ^ c) ^ 6) ≤ 8 * C * (s.lam ^ c) ^ 7 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ 2 * s.lam ^ c)
      (by positivity : (0 : ℝ) ≤ 4 * (s.lam ^ c) ^ 6)
    nlinarith
  have c₂ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hs)
    (pow_nonneg (by linarith) 7 : 0 ≤ (s.lam ^ c) ^ 7)
  linarith [show s.lam ^ (7 * c + 1) = s.lam * (s.lam ^ c) ^ 7 by ring]

def integral_tuple_of_filtration {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.type_a_weight_parity_condition (z v))
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R) : DenseRationalPlaceSystem.IntegralUnimodularTuple A k where
  toData_1 := tra_117 (fun v w h => by simpa [prime_ideal_extension_step, Fin.ext_iff] using h) z R hz
  exists_factorial_unit_threshold_of_std v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include h₀

theorem eventually_avoid_small_divisors (C₁ : ℝ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
    Real.log Q ≤ C₁ * s.J →
    hol_101 (s.inu_100 1) fun p : TupleClosureAxioms C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [eventually_ninth_pow_le_bound h₀, eventually_scale_bounds, eventually_le_scale (2 * (|C₁| + 1))]
    with s hn ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ blo_104 k Q hQ hk exh_100
  have hl : 0 < s.lam := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : 2 * (|C₁| * s.J + s.lam) * s.lam ^ 2 ≤ prime_measure_cutoff C₀ s.J := by
    have h_loc_16021 : 0 ≤ s.J := by linarith
    have h3 : (2 * (|C₁| + 1)) * s.J ^ 3 ≤ s.J * s.J ^ 8 :=
      mul_le_mul blo_104 (pow_le_pow_right₀ (by linarith [abs_nonneg C₁]) (by norm_num))
        (by positivity) h_loc_16021
    have a := mul_le_mul (by linarith : |C₁| * s.J + s.lam ≤ |C₁| * s.J + s.J)
      (pow_le_pow_left₀ hl.le h_le_2706 2) (by positivity) (by nlinarith [abs_nonneg C₁])
    linarith
  refine (hol_101.outside_exception_forall fun v : Fin k => hol_101.exists_coeff_not_dvd (ε := s.inu_100 2) (by omega) ?_).mono ?_
    fun _ => id
  · have wed_100 : ((v : ℕ) : ℝ) + 1 ≤ s.lam := le_trans (by exact_mod_cast v.2) hk
    have h1 : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log (Q * ((v : ℕ) + 1)) := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ _)])
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by positivity)
    rw [Sc.inu_100, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith : 0 ≤ s.J)]
  · rw [Sc.inu_100, Sc.inu_100, pow_one]
    calc (k : ℝ) * s.lam⁻¹ ^ 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by gcongr
      _ = s.lam⁻¹ := by field_simp

include hA
theorem eventually_exists_uniform_filtration_bound : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ),
    IsRat d y₁ (s.t + 1) D₁ → IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
      ∃ (z : A.M.F) (R : ℕ), A.type_a_weight_parity_condition z ∧ weighted_atlas_transform.is_bounded_integral_filtration z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 ∧ d.D z ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      hol_101 (s.inu_100 1) fun p : TupleClosureAxioms C₀ s.J => ∀ a b, dist (A.map_105 p.1 z) (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam • (a ⊞₂ b)) ≤
        lo s.weight_pairing_of_twisted_conjugacy s.lam * (dist (A.map_105 p.1 y₁) a + dist (A.map_105 p.1 y₂) b) + 3 := by
  obtain ⟨C', box⟩ := eventually_exists_rat_combination hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [box, eventually_number_field_approximation, aeval_bind_of_aeval_eq 8 1, eval_threshold_atom 2] with s box hw hl ht y₁ y₂ D₁ D₂ h₁ h₂ h_le_6526 h_loc_679
  rw [pow_one] at hl
  have hlo : 0 ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam := by linarith [hw.lower_scale_ge]
  have h_loc_9612 : ((scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam : ℝ≥0) : ℝ) = lo s.weight_pairing_of_twisted_conjugacy s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, h_loc_11357, -, field_condition_of_adjoint_spectrum⟩ := box y₁ y₂ _ _ D₁ D₂ h₁ h₂ (by rw [pow_one]; linarith)
    (by rw [pow_one]; linarith) h_le_6526 h_loc_679
  have hs := h_loc_11357.smul hA (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam)
  rw [h_loc_9612] at hs
  set ρ := ⌈lo s.weight_pairing_of_twisted_conjugacy s.lam * (s.t + 1 + (s.t + 1) + 1)⌉₊ + 2 with hρ
  have h_le_1312 : 0 ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam * (s.t + 1 + (s.t + 1) + 1) := by positivity
  obtain ⟨z, fin, relation_term_weight, hD, mab_100, mean⟩ := hs.modular_transition hA (R' := ρ) one_pos (by
    rw [hρ]; push_cast; linarith [Nat.le_ceil (lo s.weight_pairing_of_twisted_conjugacy s.lam * (s.t + 1 + (s.t + 1) + 1))])
  refine ⟨z, ρ, fin, scale_radius_one_iff.1 relation_term_weight, ?_, by linarith, hD,
    field_condition_of_adjoint_spectrum.mono le_rfl fun p hp a b => ?_⟩
  · have hc := Nat.ceil_lt_add_one h_le_1312
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    rw [hρ]
    push_cast
    nlinarith
  · have e₂ : dist (A.map_105 p.1 (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam • w)) (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam • (a ⊞₂ b)) ≤
        lo s.weight_pairing_of_twisted_conjugacy s.lam * (s.inu_100 1 + (dist (A.map_105 p.1 y₁) a + dist (A.map_105 p.1 y₂) b)) := by
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, h_loc_9612]
      exact mul_le_mul_of_nonneg_left
        ((dist_triangle _ _ _).trans (add_le_add hp (dist_translate_scaled_sum _ _ _ _))) hlo
    have e₃ : lo s.weight_pairing_of_twisted_conjugacy s.lam * s.inu_100 1 ≤ 1 := by
      rw [Sc.inu_100, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    linarith [dist_map_to_residue_field_le p.1 z (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam • w),
      dist_triangle (A.map_105 p.1 z) (A.map_105 p.1 (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam • w)) (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam • (a ⊞₂ b))]

theorem differential_family_estimate_3 (C₁ : ℝ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) {k : ℕ} (z : Fin k → A.M.F)
    (R Q : ℕ) hf hz, 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J →
    ∑ v, d.D (z v) ≤ s.J ^ 4 →
    hol_101 (2 * s.inu_100 1) fun p => ∀ x, dist (A.map_105 p.1 ((integral_tuple_of_filtration z R hf hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))))
      ((𝒮 p).exi_102 (int_109 p.1 (prime_ideal_extension_step k) x Q)) ≤ ∑ v, dist (A.map_105 p.1 (z v)) ((𝒮 p).exi_102 (x v)) + 1 := by
  filter_upwards [eventually_tuple_exception_bound hA h₀ 5, eventually_avoid_small_divisors h₀ C₁, eventually_scale_bounds, eventually_pos_and_antitone] with
    s fib nd ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ ⟨_, _, h_arg_12502, h_arg_8646⟩ 𝒮 k z R Q hf hz hQ hk hR exh_100 hD
  set E := integral_tuple_of_filtration z R hf hz
  have hl : 2 ≤ s.lam := by linarith
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by simp [E, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, integral_tuple_of_filtration, tra_117]
  have hH : E.H = k := rfl
  have h_loc_23798 : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := mul_le_mul hk hR (by positivity) (by positivity)
  have h_mem_945 : s.lam * s.lam ^ 2 * (2 * s.lam) ≤ s.lam ^ 5 := by
    nlinarith [pow_pos (by linarith : 0 < s.lam) 4]
  have h_loc_10335 : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ s.lam ^ 5 := by
    rw [h_loc_4634, hH]
    refine (Real.log_le_self (by positivity)).trans ?_
    nlinarith
  have t1 : s.inu_100 1 ≤ 1 := by rw [Sc.inu_100, pow_one]; exact inv_le_one_of_one_le₀ (by linarith)
  have valuation_of_lie_reduction_1 := h_arg_8646 (by norm_num : 1 ≤ 5)
  refine ((fib E (by rw [h_loc_4634]; nlinarith) h_loc_10335 hD).eve_100 (nd k Q hQ hk exh_100)).mono (by linarith)
    fun p hp x => ?_
  obtain ⟨hp₁, hp₂⟩ := hp
  have hkp : k ≤ p.1.1 := by
    exact_mod_cast hk.trans (h_le_2706.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  let E' : weighted_atlas_transform.Data_1 (A.res p.1).M k :=
    tra_117 (fin_three_cast_injective_1 _ p.1.1 hkp) (fun v => A.map_105 p.1 (z v)) R
      fun v => DenseRationalPlaceSystem.bounded_filtration_map_residue _ (hz v)
  have off : E'.uniform_polynomial_criterion (((Q : ℤ) : _), ((1 : ℤ) : _)) :=
    uniform_criterion_of_nonvanishing E' (fun _ => rfl) fun v h => hp₂ v ((CharP.intCast_eq_zero_iff _ p.1.1 _).1 h)
  have d₁ := hp₁ E' ⟨fun _ => rfl, fun _ => rfl, rfl⟩ ((Q : ℤ), 1) off
  dsimp only at d₁
  have d₂ : dist (E'.exi_113 ((Q : ℤ), (1 : ℤ))) ((𝒮 p).exi_102 (int_109 p.1 (prime_ideal_extension_step k) x Q)) ≤
      ∑ v, dist (A.map_105 p.1 (z v)) ((𝒮 p).exi_102 (x v)) :=
    controlled_differential_dist_le (𝒮 p) hkp E' (fun _ => rfl) off x
  linarith [dist_triangle (A.map_105 p.1 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), 1)))) (E'.exi_113 ((Q : ℤ), (1 : ℤ)))
    ((𝒮 p).exi_102 (int_109 p.1 (prime_ideal_extension_step k) x Q))]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.polynomial_point_condition

module

public import P.PrimeIdealExtensionStep_M21861

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}

theorem prime_measure_bound_le {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l) (hR : (R : ℝ) ≤ l) :
    prime_measure_bound C k R k ≤ 4 * C * l ^ 6 := by
  have h₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₂ : Real.log (2 * k * R) ≤ 2 * l * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  calc prime_measure_bound C k R k ≤ C * l ^ 3 * l ^ 2 * (2 * l) + C * (l * l) ^ 2 * (2 * l * l) := by unfold prime_measure_bound; gcongr
    _ = 4 * C * l ^ 6 := by ring

theorem uniform_criterion_of_avoiding_integers {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (Q, 1)) :=
  uniform_criterion_of_nonvanishing E.toData_1 (fun v => by rw [E.cast, hg]) fun v => by
    have : (0 : ℚ) < Q := by exact_mod_cast hQ
    push_cast
    positivity

theorem box_height_log_bound (hA : UniformBoxBounds d C) {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {R Q : ℕ} (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R)
    (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1]) : d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation * (∑ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation - isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation)) +
      (k + 1) * prime_measure_bound C k R E.H := by
  obtain ⟨main, auxiliary_bound_of_induction, -⟩ := hA.log_measure_condition E R (Q, 1) (.triv A) hR isCoprime_one_right (uniform_criterion_of_avoiding_integers E hg hQ)
    (by simp [DenseRationalPlaceSystem.LocalDivisorSpaces.triv])
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e : ht ((Q : ℤ), 1) = Real.log Q := by simp [ht, hQ]
  have h_loc_13078 : ∑ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v (Q, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => max_eq_right (sub_nonpos.2 (e ▸ Real.log_le_log hQ' (le_trans
      (by simp [DenseRationalPlaceSystem.IntegralUnimodularTuple.u, hg]) (le_abs_self _))))
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => auxiliary_bound_of_induction v
  rw [h_loc_13078] at main
  simp only [d.log_triv_eq_degree, e] at main sum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at sum
  linarith

theorem uniform_measure_of_box_bounds (hA : UniformBoxBounds d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation * (∑ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation - isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation)) +
      s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [eventually_le_scale_parameter (8 * C), eventually_le_scale_parameter 1] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (box_height_log_bound hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ prime_measure_bound C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold prime_measure_bound
    positivity
  calc (k + 1) * prime_measure_bound C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact prime_measure_bound_le hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring

def integral_tuple_of_filtration {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.type_a_weight_parity_condition (z v)) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R) :
    DenseRationalPlaceSystem.IntegralUnimodularTuple A k where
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

theorem eventually_avoid_small_divisors (C₁ : ℝ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    hol_101 (s.inu_100 1) fun p : TupleClosureAxioms C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [eventually_ninth_pow_le_bound h₀, eventually_le_scale (2 * C₁ + 2), eventually_mul_pow_le_scale 1 2, eventually_scale_bounds] with s hn hC h2 ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ k Q hQ hk exh_100
  have hl : 0 < s.lam := by linarith
  have blo_104 : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, hol_101 (s.inu_100 2) fun p : TupleClosureAxioms C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine hol_101.exists_coeff_not_dvd (by omega) ?_
    have wed_100 : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans h_le_2706)
    have height_cons_one_le_sum : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.inu_100 2 * s.J ^ 9 := by
      rw [Sc.inu_100, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ blo_104 (by norm_num)
    have h₃ : 0 ≤ s.inu_100 2 := by unfold Sc.inu_100; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.inu_100 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (hol_101.outside_exception_forall one).mono ?_ fun _ h => h
  calc k * s.inu_100 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.inu_100; gcongr
    _ = s.inu_100 1 := by unfold Sc.inu_100; field_simp

include hA
theorem eventually_exists_uniform_filtration_bound : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.type_a_weight_parity_condition z ∧ weighted_atlas_transform.is_bounded_integral_filtration z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 ∧ d.D z ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      hol_101 (s.inu_100 1) fun p : TupleClosureAxioms C₀ s.J => ∀ a b, dist (A.map_105 p.1 z) (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam • (a ⊞₂ b)) ≤
        lo s.weight_pairing_of_twisted_conjugacy s.lam * (dist (A.map_105 p.1 y₁) a + dist (A.map_105 p.1 y₂) b) + 3 := by
  obtain ⟨C', height_bound_scaled_monomial⟩ := eventually_exists_rat_combination hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [height_bound_scaled_monomial, eventually_number_field_approximation, aeval_bind_of_aeval_eq 8 1, eventually_scale_bounds] with s height_bound_scaled_monomial hw h_loc_9582 ⟨ht, core_of_structural_hypotheses, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ h_le_6526 h_loc_679
  rw [pow_one] at height_bound_scaled_monomial h_loc_9582
  have hlo : 0 ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam := by linarith [hw.lower_scale_ge]
  have e : (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) = lo s.weight_pairing_of_twisted_conjugacy s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, h_loc_10644⟩ := height_bound_scaled_monomial y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) h_le_6526 h_loc_679
  obtain ⟨z, fin, relation_term_weight, hD, mab_100, mean⟩ := (hw₀.smul hA (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam)).modular_transition hA one_pos
    (Nat.le_ceil (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, scale_radius_one_iff.1 relation_term_weight, ?_, by simpa using mean, e ▸ hD, h_loc_10644.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.weight_pairing_of_twisted_conjugacy s.lam * s.inu_100 1 ≤ 1 := by
      rw [Sc.inu_100, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (dist_map_to_residue_field_le p.1 _ _).trans mab_100
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (dist_translate_scaled_sum _ _ a b))
    have h₅ := dist_triangle (A.map_105 p.1 z) (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam • A.map_105 p.1 w) (scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam • (a ⊞₂ b))
    rw [MetricCone.dist_smul_smul, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]

theorem differential_family_estimate_3 (C₁ : ℝ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    hol_101 (2 * s.inu_100 1) fun p => ∀ x, dist (A.map_105 p.1 ((integral_tuple_of_filtration z R hf hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))))
      ((𝒮 p).exi_102 (int_109 p.1 (prime_ideal_extension_step k) x Q)) ≤ ∑ v, dist (A.map_105 p.1 (z v)) ((𝒮 p).exi_102 (x v)) + 1 := by
  filter_upwards [eventually_tuple_exception_bound hA h₀ 5, eventually_avoid_small_divisors h₀ C₁, eventually_pos_and_antitone, eventually_scale_bounds]
    with s hlo_133 hdvd ⟨_, _, _, anti⟩ ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ 𝒮 k z R Q hf hz hQ hk hR exh_100 hD
  have hl : 2 ≤ s.lam := ht.trans core_of_structural_hypotheses
  have arithmetic_compatibility_of_three_comparisons : ((integral_tuple_of_filtration z R hf hz).arithmetic_compatibility_of_three_comparisons : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (integral_tuple_of_filtration z R hf hz).arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, integral_tuple_of_filtration, tra_117]
    rw [this, Nat.cast_mul]
    gcongr
  have hlo_133 := hlo_133 (integral_tuple_of_filtration z R hf hz) (arithmetic_compatibility_of_three_comparisons.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hlo_133.eve_100 (hdvd k Q hQ hk exh_100)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h_le_2706.trans (this.trans p.2.1))
    let D := tra_117 (M := (A.res p.1).M) (fin_three_cast_injective_1 _ p.1 hkp) (fun v => A.map_105 p.1 (z v)) R
      fun v => DenseRationalPlaceSystem.bounded_filtration_map_residue _ (hz v)
    have off : D.uniform_polynomial_criterion ((Q : ℤ), (1 : ℤ)) := uniform_criterion_of_nonvanishing D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := controlled_differential_dist_le (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.inu_100 5 ≤ 1 := by simpa [Sc.inu_100] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((integral_tuple_of_filtration z R hf hz).H : ℝ) * (integral_tuple_of_filtration z R hf hz).arithmetic_compatibility_of_three_comparisons ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring

end Ari_102.PrimeLocalAnalysis.polynomial_point_condition

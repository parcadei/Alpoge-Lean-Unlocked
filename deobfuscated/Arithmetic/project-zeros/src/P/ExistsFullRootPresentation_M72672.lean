module

public import P.IntegralLieMatrixRealization_M45919
public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.ExistsUniformNodeBound_M84754
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.DataReindexShift_M26028

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace PolynomialDeterminants

def integral_matrix_representative (x : OnePoint ℤ) : Matrix (Fin 2) (Fin 2) ℤ := x.elim !![0, 1; -1, 0] gal_200

private def factorial_mem_prime_of_log_norm_bound (s : ℤ) (x : OnePoint ℤ) : ℤ := x.elim 1 (fun c => c - s)

private def node_eval {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) : ℤ := ∏ v, factorial_mem_prime_of_log_norm_bound s (node v)

private def exists_full_root_presentation {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) : ℤ :=
  (node v).elim 0 (fun c => node_eval node s / (c - s))

private def recursive_weight_bound (s M : ℤ) : Matrix (Fin 2) (Fin 2) ℚ := !![(s : ℚ), (M : ℚ); 1, 0]

private lemma matrix_representative_eval (x : OnePoint ℤ) (s : ℤ) :
    (cast_int_matrix ℚ (integral_matrix_representative x)) 0 0 * (s : ℚ) + (cast_int_matrix ℚ (integral_matrix_representative x)) 0 1 * 1 = x.elim 1 (fun c => ((s - c : ℤ) : ℚ)) := by
  induction x using OnePoint.rec with
  | infty => simp [integral_matrix_representative, cast_int_matrix]
  | coe c => simp [integral_matrix_representative, cast_int_matrix, gal_200]; ring

private lemma node_factor_ne_zero {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : DenseRationalPlaceSystem} (E : IntegralUnimodularTuple A k)
    (h_ne_zero_105 : ∀ v, E.exists_factorial_unit_threshold_of_std v = integral_matrix_representative (node v)) (hoff : E.uniform_polynomial_criterion ((s : ℚ), 1)) (v : Fin k) : factorial_mem_prime_of_log_norm_bound s (node v) ≠ 0 := by
  have h := hoff.2 v
  rw [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast v, h_ne_zero_105 v] at h
  simp only at h
  rw [matrix_representative_eval] at h
  induction hx : node v using OnePoint.rec with
  | infty => simp [factorial_mem_prime_of_log_norm_bound]
  | coe c =>
    rw [hx] at h
    simp only [factorial_mem_prime_of_log_norm_bound, OnePoint.elim_some] at h ⊢
    intro h0
    apply h
    have : s - c = 0 := by omega
    simp [this]

private lemma node_eval_ne_zero_of_criterion {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : DenseRationalPlaceSystem} (E : IntegralUnimodularTuple A k)
    (h_ne_zero_105 : ∀ v, E.exists_factorial_unit_threshold_of_std v = integral_matrix_representative (node v)) (hoff : E.uniform_polynomial_criterion ((s : ℚ), 1)) : node_eval node s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => node_factor_ne_zero node s E h_ne_zero_105 hoff v

private lemma node_sub_dvd_node_eval {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) (c : ℤ) (hc : node v = c) :
    c - s ∣ node_eval node s := by
  have : factorial_mem_prime_of_log_norm_bound s (node v) = c - s := by rw [hc]; rfl
  rw [← this]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ v)


private lemma injective_root_presentation {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : node_eval node s ≠ 0)
    (hinj : Function.Injective node) : Function.Injective (exists_full_root_presentation node s) := by
  intro v w h
  apply hinj
  unfold exists_full_root_presentation at h
  induction wed_100 : node v using OnePoint.rec with
  | infty =>
    induction hw : node w using OnePoint.rec with
    | infty => rfl
    | coe c =>
      rw [wed_100, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := node_sub_dvd_node_eval node s w c hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [← h, mul_zero] at hq; exact absurd hq hM
  | coe c =>
    induction hw : node w using OnePoint.rec with
    | infty =>
      rw [wed_100, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := node_sub_dvd_node_eval node s v c wed_100
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [h, mul_zero] at hq; exact absurd hq hM
    | coe c' =>
      rw [wed_100, hw] at h
      simp only [OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := node_sub_dvd_node_eval node s v c wed_100
      obtain ⟨q', hq'⟩ := node_sub_dvd_node_eval node s w c' hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have hc' : c' - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq'; exact hM hq'
      have e1 : node_eval node s / (c - s) = q := by rw [hq, Int.mul_ediv_cancel_left _ hc]
      have e2 : node_eval node s / (c' - s) = q' := by rw [hq', Int.mul_ediv_cancel_left _ hc']
      rw [e1, e2] at h
      subst h
      have tan_101 : q ≠ 0 := by rintro h0; rw [h0, mul_zero] at hq; exact hM hq
      have : (c - s) * q = (c' - s) * q := by rw [← hq, ← hq']
      have := mul_right_cancel₀ tan_101 this
      have : c = c' := by omega
      rw [this]

private lemma abs_factor_le_node_eval {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : node_eval node s ≠ 0) (v : Fin k) :
    |exists_full_root_presentation node s v| ≤ ((node_eval node s).natAbs : ℤ) := by
  unfold exists_full_root_presentation
  induction wed_100 : node v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some]
    obtain ⟨q, hq⟩ := node_sub_dvd_node_eval node s v c wed_100
    have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
    rw [hq, Int.mul_ediv_cancel_left _ hc, Int.natCast_natAbs, abs_mul]
    have : 1 ≤ |c - s| := Int.one_le_abs hc
    nlinarith [abs_nonneg q]

private lemma nat_abs_node_eval_le_pow {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) : (((node_eval node s).natAbs : ℤ) : ℝ) ≤ ((H : ℝ) + |(s : ℝ)|) ^ k := by
  have hz : ((node_eval node s).natAbs : ℤ) ≤ ((H : ℤ) + |s|) ^ k := by
    rw [Int.natCast_natAbs, node_eval, Finset.abs_prod]
    calc ∏ v, |factorial_mem_prime_of_log_norm_bound s (node v)| ≤ ∏ _v : Fin k, ((H : ℤ) + |s|) := by
          gcongr with v _
          induction wed_100 : node v using OnePoint.rec with
          | infty => simp [factorial_mem_prime_of_log_norm_bound]; have : (1 : ℤ) ≤ H := by exact_mod_cast hH
                     linarith [abs_nonneg s]
          | coe c =>
            simp only [factorial_mem_prime_of_log_norm_bound, OnePoint.elim_some]
            have := hn v c wed_100
            calc |c - s| ≤ |c| + |s| := abs_sub _ _
              _ ≤ _ := by linarith
      _ = _ := by simp
  have := (Int.cast_le (R := ℝ)).mpr hz
  simpa using this

private def lifted_tuple_data {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k) (s M : ℤ) (hM : M ≠ 0) : weighted_atlas_transform.Data_1 A.M k where
  g v := E.g v * recursive_weight_bound s M
  det v := by
    rw [Matrix.det_mul]
    refine mul_ne_zero (E.det v) ?_
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [recursive_weight_bound, Matrix.det_fin_two_of] using hM'
  exists_uniform_weight_relation := by
    intro v w hvw h
    apply E.exists_uniform_weight_relation hvw
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simp only [Matrix.mul_apply, Fin.sum_univ_two, recursive_weight_bound, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val'] at h
    apply mul_left_cancel₀ hM'
    linear_combination -h
  z := E.z
  R := E.R
  int := E.int

private def shift_unimodular_tuple {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k) (n : Fin k → ℤ) (hn : Function.Injective n) :
    IntegralUnimodularTuple A k where
  g v := cast_int_matrix ℚ (gal_200 (n v))
  det v := by simp [cast_int_matrix, gal_200, Matrix.det_fin_two]
  exists_uniform_weight_relation := by
    intro v w hvw h
    apply hn.ne hvw
    simp [cast_int_matrix, gal_200] at h
    exact_mod_cast h.symm
  z := E.z
  R := E.R
  int := E.int
  exists_factorial_unit_threshold_of_std v := gal_200 (n v)
  cast _ := rfl
  one v := by simp [gal_200, Matrix.det_fin_two]
  fin := E.fin
  H := ∑ v, valued_linear_size (gal_200 (n v))
  bound v := Finset.single_le_sum (f := fun v => valued_linear_size (gal_200 (n v))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

private lemma finite_fiber_node_eval {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k) (node : Fin k → OnePoint ℤ) (s : ℤ)
    (hinj : Function.Injective node) (h_ne_zero_105 : ∀ v, E.exists_factorial_unit_threshold_of_std v = integral_matrix_representative (node v)) (hoff : E.uniform_polynomial_criterion ((s : ℚ), 1)) :
    E.exi_113 ((s : ℚ), 1) = (shift_unimodular_tuple E (exists_full_root_presentation node s)
      (injective_root_presentation node s (node_eval_ne_zero_of_criterion node s E h_ne_zero_105 hoff) hinj)).exi_113 (1, 0) := by
  have hM := node_eval_ne_zero_of_criterion node s E h_ne_zero_105 hoff
  set E2 := shift_unimodular_tuple E (exists_full_root_presentation node s) (injective_root_presentation node s hM hinj) with double_block_equiv_1
  have h_le_3606 : E2.uniform_polynomial_criterion ((1 : ℚ), 0) := ⟨by simp, fun v => by simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E2, shift_unimodular_tuple, cast_int_matrix, gal_200]⟩
  rw [← E.toData_1.fiber_value_eq_of_criterion hoff, ← E2.toData_1.fiber_value_eq_of_criterion h_le_3606]
  have dif_105 : (recursive_weight_bound s (node_eval node s)).det ≠ 0 := by
    have hM' : (node_eval node s : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [recursive_weight_bound, Matrix.det_fin_two_of] using hM'
  have h2 := weighted_atlas_transform.matrix_action_on_pair E.toData_1 (lifted_tuple_data E s (node_eval node s) hM) (recursive_weight_bound s (node_eval node s)) dif_105
    (fun v => rfl) rfl ((1 : ℚ), 0)
  have hg : ∀ v, ∃ c : ℚ, E2.g ((Function.Embedding.refl (Fin k)) v) 0 =
      c • (lifted_tuple_data E s (node_eval node s) hM).g v 0 := by
    intro v
    simp only [Function.Embedding.refl_apply]
    induction wed_100 : node v using OnePoint.rec with
    | infty =>
      refine ⟨1, ?_⟩
      ext j
      fin_cases j <;> simp [E2, shift_unimodular_tuple, lifted_tuple_data, E.cast v, h_ne_zero_105 v, wed_100, integral_matrix_representative, exists_full_root_presentation, recursive_weight_bound, cast_int_matrix, gal_200,
        Matrix.mul_apply, Fin.sum_univ_two]
    | coe c =>
      obtain ⟨q, hq⟩ := node_sub_dvd_node_eval node s v c wed_100
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have h_cont_63 : exists_full_root_presentation node s v = q := by simp [exists_full_root_presentation, wed_100, hq, Int.mul_ediv_cancel_left _ hc]
      have aev_102 : ((s : ℚ) - c) ≠ 0 := by
        intro h0; apply hc; have : (c : ℚ) - s = 0 := by linarith
        exact_mod_cast this
      refine ⟨1 / ((s : ℚ) - c), ?_⟩
      ext j
      fin_cases j
      · simp [E2, shift_unimodular_tuple, lifted_tuple_data, E.cast v, h_ne_zero_105 v, wed_100, integral_matrix_representative, recursive_weight_bound, cast_int_matrix, gal_200,
          Matrix.mul_apply, Fin.sum_univ_two]
        field_simp
        ring
      · simp [E2, shift_unimodular_tuple, lifted_tuple_data, E.cast v, h_ne_zero_105 v, wed_100, integral_matrix_representative, recursive_weight_bound, cast_int_matrix, gal_200,
          Matrix.mul_apply, Fin.sum_univ_two, h_cont_63, hq]
        field_simp
        ring
  have h3 := weighted_atlas_transform.data_reindex_shift (lifted_tuple_data E s (node_eval node s) hM) E2.toData_1 (Function.Embedding.refl _)
    (fun _ => 0) hg (fun v => by simp [E2, shift_unimodular_tuple, lifted_tuple_data]) (fun w hw => absurd ⟨w, rfl⟩ hw)
    ((1 : ℚ), 0) 1 one_ne_zero
  simp only [one_smul, Finset.sum_const_zero, Int.cast_zero, Mri_100.scalar_action_zero] at h3
  rw [h3, h2]
  simp [recursive_weight_bound]

private lemma log_node_eval_le {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) (hM : node_eval node s ≠ 0) :
    Real.log (2 * ((node_eval node s).natAbs : ℝ)) ≤ 2 * k * Real.log (2 * H + |(s : ℝ)|) := by
  have hb := nat_abs_node_eval_le_pow node s H hH hn
  push_cast at hb
  have h_le_7456 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set X : ℝ := 2 * H + |(s : ℝ)| with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg (s : ℝ); linarith
  have hpos : (0 : ℝ) < 2 * ((node_eval node s).natAbs : ℝ) := by
    have : (0 : ℝ) < ((node_eval node s).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hM
    linarith
  have h1 : ((node_eval node s).natAbs : ℝ) ≤ X ^ k := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (show (H : ℝ) + |(s : ℝ)| ≤ X by linarith) k)
    simpa using hb
  have h2 : 2 * ((node_eval node s).natAbs : ℝ) ≤ X ^ (2 * k) := by
    calc 2 * ((node_eval node s).natAbs : ℝ) ≤ X * X ^ k := by nlinarith [pow_pos (by linarith : (0 : ℝ) < X) k]
      _ = X ^ (k + 1) := by ring
      _ ≤ X ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by  omega)
  calc Real.log (2 * ((node_eval node s).natAbs : ℝ)) ≤ Real.log (X ^ (2 * k)) := Real.log_le_log hpos h2
    _ = 2 * k * Real.log X := by rw [Real.log_pow]; push_cast; ring

theorem exists_unimodular_height_bound : ∃ C : ℝ, ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (E : IntegralUnimodularTuple A k) (node : Fin k → OnePoint ℤ)
    (H R : ℕ) (s : ℤ), 1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v (c : ℤ), node v = c → |c| ≤ H) →
    (∀ v, E.exists_factorial_unit_threshold_of_std v = integral_matrix_representative (node v)) → (∀ v, E.R v = R) → 1 ≤ R → E.uniform_polynomial_criterion ((s : ℚ), 1) →
      d.D (E.exi_113 ((s : ℚ), 1)) ≤ ∑ v, d.D (E.z v) +
        C * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, isi_100 (E.z v) ^ 2 + C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C0, analytic_geometry⟩ := exists_uniform_node_bound
  refine ⟨2 * |C0|, ?_⟩
  intro A d k E node H R s hk hinj hH hn h_ne_zero_105 hR hR1 hoff
  have hM := node_eval_ne_zero_of_criterion node s E h_ne_zero_105 hoff
  have h_inj_67 := injective_root_presentation node s hM hinj
  have hM1 : 1 ≤ (node_eval node s).natAbs := Int.natAbs_pos.mpr hM
  have hb := analytic_geometry A d k (shift_unimodular_tuple E (exists_full_root_presentation node s) h_inj_67) (exists_full_root_presentation node s) (node_eval node s).natAbs R hk h_inj_67 hM1
    (fun v => abs_factor_le_node_eval node s hM v) (fun _ => rfl) hR hR1
  rw [finite_fiber_node_eval E node s hinj h_ne_zero_105 hoff]
  have hL := log_node_eval_le node s H hk hH hn hM
  have hN : 0 ≤ ∑ v, isi_100 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_lt_325 : 0 ≤ Real.log (2 * ((node_eval node s).natAbs : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((node_eval node s).natAbs : ℝ) := by exact_mod_cast hM1
    linarith
  have matrix_comparison_of_local_data : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo_118 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hLr : 0 ≤ Real.log (2 * k * R) := by
    apply Real.log_nonneg
    nlinarith
  have t1 : C0 * k * Real.log (2 * ((node_eval node s).natAbs : ℝ)) * ∑ v, isi_100 (E.z v) ^ 2 ≤
      2 * |C0| * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, isi_100 (E.z v) ^ 2 := by
    have a1 : C0 * k * Real.log (2 * ((node_eval node s).natAbs : ℝ)) * ∑ v, isi_100 (E.z v) ^ 2 ≤
        |C0| * (k * Real.log (2 * ((node_eval node s).natAbs : ℝ)) * ∑ v, isi_100 (E.z v) ^ 2) := by
      have hp : 0 ≤ (k : ℝ) * Real.log (2 * ((node_eval node s).natAbs : ℝ)) * ∑ v, isi_100 (E.z v) ^ 2 := by
        positivity
      calc _ = C0 * ((k : ℝ) * Real.log (2 * ((node_eval node s).natAbs : ℝ)) * ∑ v, isi_100 (E.z v) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C0) hp
    have a2 : (k : ℝ) * Real.log (2 * ((node_eval node s).natAbs : ℝ)) * ∑ v, isi_100 (E.z v) ^ 2 ≤
        k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, isi_100 (E.z v) ^ 2 := by gcongr
    calc _ ≤ |C0| * (k * Real.log (2 * ((node_eval node s).natAbs : ℝ)) * ∑ v, isi_100 (E.z v) ^ 2) := a1
      _ ≤ |C0| * (k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, isi_100 (E.z v) ^ 2) := by gcongr
      _ = _ := by ring
  have t2 : C0 * k * R * Real.log (2 * k * R) ≤ 2 * |C0| * k * R * Real.log (2 * k * R) := by
    have : C0 ≤ 2 * |C0| := by linarith [le_abs_self C0, abs_nonneg C0]
    have hp : 0 ≤ (k : ℝ) * R * Real.log (2 * k * R) := by positivity
    nlinarith
  have e1 : ∑ v, d.D ((shift_unimodular_tuple E (exists_full_root_presentation node s) h_inj_67).z v) = ∑ v, d.D (E.z v) := rfl
  have e2 : ∑ v, isi_100 ((shift_unimodular_tuple E (exists_full_root_presentation node s) h_inj_67).z v) ^ 2 = ∑ v, isi_100 (E.z v) ^ 2 := rfl
  rw [e1, e2] at hb
  linarith

end PolynomialDeterminants

end ExtendedRiemannHypothesis_1.AdicLiftingConditions

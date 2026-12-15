import P.ExistsSubringSpecialization_M47033
import P.ExistsUniversalSupportPolynomial_M09025
import P.FlatSymbolRationalShadow_M88851
import P.AevalWeightedHomogeneousSmul_M40704
import P.MemBinaryWeightFiltrationOfLe_M09082
import P.WittCoefficientConditionOfVariables_M85252
import P.WeightEqHeadAddSum_M15894

noncomputable section
namespace w_arith.Flat.One
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (eval_polynomial_on_witt_lifts relation_term_weight_2)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace finite_place_sum_bounds

section RankLevelSizeBounds

theorem height_bound_of_local_bounds {r : ℕ} (f : AdmissiblePolynomialFamily r) (s l m : ℕ) (hg : 0 < f.local_exponent_sum_sub_correction s l m) :
    (f.local_exponent_sum_sub_correction s l m : ℝ) ≤ (cross_ratios_in_subfield m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + m + 1) := by
  unfold AdmissiblePolynomialFamily.local_exponent_sum_sub_correction at hg ⊢
  have h1 : f.e + m + 1 ≤ cross_ratios_in_subfield m * ((f.e - 1) * l - s * f.e) := by omega
  have h2 : s * f.e ≤ (f.e - 1) * l := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at h1
    omega
  have he : 1 ≤ f.e := by
    by_contra h
    rw [show f.e = 0 by omega] at h2 h1
    simp at h1
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he]
  push_cast
  linarith

theorem one_le_exponent_and_le_sq {r : ℕ} (hr : 1 ≤ r) (f : AdmissiblePolynomialFamily r) : 1 ≤ f.e ∧ f.e ≤ r ^ 2 := by
  rcases f with ⟨j, _ | i⟩
  · simp only [AdmissiblePolynomialFamily.e, Option.elim]
    exact ⟨hr, by nlinarith⟩
  · simp only [AdmissiblePolynomialFamily.e, Option.elim]
    exact ⟨by omega, i.2⟩

end RankLevelSizeBounds

section Ring
variable {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ}

theorem mul_mem_mul_weight_filtration {I : Submodule (padic_matrix_set_transform p) (Pol_101 (padic_matrix_set_transform p) (constant_multi_index ι m))} {a b : ℝ} {x H : Pol_101 (padic_matrix_set_transform p) (constant_multi_index ι m)}
    (hx : x ∈ I * weight_filtration_1 p (constant_multi_index ι m) (padic_matrix_set_transform p) 1 a) (hH : H ∈ weight_filtration_1 p (constant_multi_index ι m) (padic_matrix_set_transform p) 1 b) :
    H * x ∈ I * weight_filtration_1 p (constant_multi_index ι m) (padic_matrix_set_transform p) 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mul_mem_weight_filtration_add_2 hH hn)
  · rw [mul_add]
    exact add_mem hx hy

theorem universal_polynomial_power_bound (y : ι) (C : ℕ) :
    padic_polynomial_hom p (m + 1) (X y ^ C : MvPolynomial ι ℤ) = disjoint_average_norm_dist_bounds p (constant_multi_index ι m) (padic_matrix_set_transform p) (X y) ^ C := by
  simp [padic_polynomial_hom, map_pow]

theorem transform_variable (y : ι) :
    disjoint_average_norm_dist_bounds p (constant_multi_index ι m) (padic_matrix_set_transform p) (X y) = (exists_universal_support_polynomial p (constant_multi_index ι m) (padic_matrix_set_transform p) y).coeff 0 ^ p ^ m := by
  simp [disjoint_average_norm_dist_bounds, constant_multi_index]

end Ring

section Part
variable {p : ℕ} [Fact p.Prime] {r s l m k : ℕ}

theorem leading_term_eq_neg_sum {N₀ D : ℕ} (hN : N₀ ≤ p ^ m * D) :
    ((p ^ m * D - N₀ : ℕ) : ℝ) / p ^ m + (N₀ : ℝ) / p ^ m = D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [Nat.cast_sub hN, ← add_div]
  push_cast
  field_simp
  ring

theorem witt_specialization_bound (hr : 1 ≤ r) (f : AdmissiblePolynomialFamily r) (hk : 4 * (r ^ 2 + 2) * arithmetic_degree_bound_4 s l m + 1 ≤ k)
    (P : Pol_101 (padic_matrix_set_transform p) (exponent_vector 2 (m + 1))) (N₀ : ℕ)
    (hP : P ∈ witt_family_submodule p (padic_matrix_set_transform p) m (fun j => (coordinate_derivative_of_simple_root j : witt_vector_ring p)) (r ^ 2) l (cross_ratios_in_subfield m) s)
    (hhom : P.IsWeightedHomogeneous (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N₀) :
    weighted_moment_condition p (m + 1) k AdmissiblePolynomialFamily.rational_shadow_estimate (weighted_norm_mul_le r) (X (.inr (f, 2)) ^ arithmetic_degree_bound_4 s l m)
      (fun _ : Unit => X (.inr (f, 0)) ^ f.local_exponent_sum_sub_correction s l m) (fun _ => f.local_exponent_sum_sub_correction s l m * f.weighted_norm_mul_le 0) Finset.univ
      (polynomial_index_count s l m + arithmetic_degree_bound_4 s l m * f.weighted_norm_mul_le 2)
      (ev (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (fun i => exists_universal_support_polynomial p (fun _ : SevenIndexConstraint r => m + 1) (padic_matrix_set_transform p) (.inl i)) P) := by
  classical
  haveI : CharP (padic_matrix_set_transform p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨he1, torsion_points_modular_matrix_property⟩ := one_le_exponent_and_le_sq hr f
  by_cases hP0 : P = 0
  · subst hP0
    rw [weighted_moment_condition, map_zero, mul_zero]
    exact zero_mem _
  have hPdeg : P ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (polynomial_index_count s l m : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * ((cross_ratios_in_subfield m : ℝ) * ((l : ℝ) + s))) = (polynomial_index_count s l m : ℝ) := by
      unfold polynomial_index_count
      push_cast
      ring
    rwa [he] at h
  have hframe : P ∈ witt_weight_submodule_1 p (padic_matrix_set_transform p) m (coordinate_derivative_of_simple_root f.1 : witt_vector_ring p) f.e
      ((cross_ratios_in_subfield m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) := by
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h f.1 f.e he1 torsion_points_modular_matrix_property
  obtain ⟨h_loc_2631, h_loc_22298⟩ := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition.polynomial_relation_condition_2.exists_minimal_filtration_degree hhom
  have hN : N₀ ≤ p ^ m * polynomial_index_count s l m := h_loc_22298 _ hP0 hPdeg
  have hW := w_arith.ridout_form_condition.NaturalScalarFamilyCondition.weighted_polynomial_relation
  obtain ⟨w, hw1, exists_norm_reduction⟩ := exists_scaled_log_approximation (K := padic_matrix_set_transform p) (ι := SevenIndexConstraint r) (m := m) w_arith.ridout_form_condition.NaturalScalarFamilyCondition.witt_atlas_criterion
    (exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 2)))
  set c := (exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 2))).coeff 0 ^ (m + 1) with h_arg_12545
  set θ : WittVector p (padic_matrix_set_transform p) := (coordinate_derivative_of_simple_root f.1 : witt_vector_ring p) with hθ
  set L := WittVector.teichmuller p c * exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inl 0) with h_loc_21268
  set U := exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 1)) * w with h_arg_1752
  set x : WittCoordinateLift p (Fin 2) (NormalizedMomentBounds p (m + 1) (SevenIndexConstraint r)) :=
    ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 0)) ^ f.e * U] with h_arg_1444
  set e : WittCoordinateLift p (Fin 2) (NormalizedMomentBounds p (m + 1) (SevenIndexConstraint r)) := ![0, Flat.symbol p (m + 1) f.rational_shadow_estimate * w] with h_arg_11472
  have eval_weighted_homogeneous_smul_1 : c ^ N₀ * ev (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (fun i => exists_universal_support_polynomial p (fun _ : SevenIndexConstraint r => m + 1) (padic_matrix_set_transform p) (.inl i)) P =
      ev (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (x + e) P := by
    rw [← w_arith.ridout_form_condition.NaturalScalarFamilyCondition.witt_homogeneous_scaling p (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) _
      (fun i => exists_universal_support_polynomial p (fun _ : SevenIndexConstraint r => m + 1) (padic_matrix_set_transform p) (.inl i)) c N₀ P hhom]
    refine congrArg (fun g => g P) (ev_eq_of_truncate_eq (K := padic_matrix_set_transform p) (dep := exponent_vector 2 (m + 1))
      (z := fun i => WittVector.teichmuller p c * exists_universal_support_polynomial p (fun _ : SevenIndexConstraint r => m + 1) (padic_matrix_set_transform p) (.inl i))
      (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, L, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := truncate_witt_product_eq (p := p) (m := m) f w hw1
      simp only [x, e, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show exponent_vector 2 (m + 1) 1 = m + 1 from rfl]
      refine hs.trans (congrArg (WittVector.truncate (m + 1)) ?_)
      simp only [L, U, θ]
      ring
  have ten_101 : padic_polynomial_hom p (m + 1) (X (.inr (f, 2)) ^ arithmetic_degree_bound_4 s l m : MvPolynomial (SevenIndexConstraint r) ℤ) =
      c ^ (p ^ m * polynomial_index_count s l m - N₀) * c ^ N₀ := by
    rw [universal_polynomial_power_bound, transform_variable, ← pow_add, Nat.sub_add_cancel hN, h_arg_12545, ← pow_mul, ← pow_mul]
    congr 1
    unfold arithmetic_degree_bound_4
    ring
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ (ω : SevenIndexConstraint r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ,
      (m + 1) * ω (.inr (f, 2)) + ω (.inl 0) ≤ Λ →
      f.e * ω (.inr (f, 0)) + ω (.inr (f, 1)) + m * ω (.inr (f, 2)) ≤ Λ →
      ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)) + m * ω (.inr (f, 2)) ≤ Λ →
      c ∈ weight_filtration_1 p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) ∧
      witt_weight_bound p (padic_matrix_set_transform p) (SevenIndexConstraint r) m ω Λ L ∧ witt_weight_bound p (padic_matrix_set_transform p) (SevenIndexConstraint r) m ω Λ (x 1) ∧
      witt_weight_bound p (padic_matrix_set_transform p) (SevenIndexConstraint r) m ω Λ (e 1) := by
    intro ω hω Λ hL hY int_109
    have hn := witt_weight_bound.exists_universal_support_polynomial (p := p) (K := padic_matrix_set_transform p) (m := m) hW hω (.inr (f, 2))
    have h_loc_7621 := exists_norm_reduction ω _ (hω _) hω hn
    have hc : c ∈ weight_filtration_1 p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) := by
      have := pow_mem_weight_filtration_4 hn.coeff_zero_mem_weight_filtration (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have h0 := hω (.inr (f, 2))
    have hm0 : 0 ≤ (m : ℝ) * ω (.inr (f, 2)) := mul_nonneg (Nat.cast_nonneg _) h0
    have hc1 : 0 ≤ ((m : ℝ) + 1) * ω (.inr (f, 2)) := by positivity
    have hLc := (witt_weight_bound.witt_weight_bound_teichmuller hW hω hc1 hc).mul hW hω hc1 (hω _) (witt_weight_bound.exists_universal_support_polynomial hW hω (.inl 0))
    have measure_bound_1 := (witt_weight_bound.exists_universal_support_polynomial (p := p) (K := padic_matrix_set_transform p) (m := m) hW hω (.inr (f, 0))).pow hW hω (hω _) f.e
    have hUc := (witt_weight_bound.exists_universal_support_polynomial (p := p) (K := padic_matrix_set_transform p) (m := m) hW hω (.inr (f, 1))).mul hW hω (hω _) hm0 h_loc_7621
    have h_loc_23350 : 0 ≤ (f.e : ℝ) * ω (.inr (f, 0)) := mul_nonneg (Nat.cast_nonneg _) (hω _)
    have hY' := measure_bound_1.mul hW hω h_loc_23350 (add_nonneg (hω _) hm0) hUc
    have h_mem_679 := (witt_weight_bound.const (ι := SevenIndexConstraint r) (m := m) hW hω θ).mul hW hω le_rfl (add_nonneg hc1 (hω _)) hLc
    have hx1 := h_mem_679.add hW hω (add_nonneg le_rfl (add_nonneg hc1 (hω _))) (add_nonneg h_loc_23350 (add_nonneg (hω _) hm0)) hY'
    have h_loc_1157 := (witt_weight_bound.const (ι := SevenIndexConstraint r) (m := m) hW hω θ).mul hW hω le_rfl (hω _)
      (witt_weight_bound.exists_universal_support_polynomial hW hω (.inl 0))
    have coefficient_linear_map_3 := (witt_weight_bound.exists_universal_support_polynomial (p := p) (K := padic_matrix_set_transform p) (m := m) hW hω (.inl 1)).fg_adjoin_and_is_transcendence_basis hW hω (hω _) (add_nonneg le_rfl (hω _)) h_loc_1157
    have hnl := hn.mul hW hω (hω _) (le_max_of_le_left (hω _)) coefficient_linear_map_3
    have hYE := measure_bound_1.mul hW hω h_loc_23350 (hω _) (witt_weight_bound.exists_universal_support_polynomial hW hω (.inr (f, 1)))
    have hZ' := (hnl.fg_adjoin_and_is_transcendence_basis hW hω (add_nonneg (hω _) (le_max_of_le_left (hω _))) (add_nonneg h_loc_23350 (hω _)) hYE).mul hW hω
      (le_max_of_le_right (add_nonneg h_loc_23350 (hω _))) hm0 h_loc_7621
    simp only [zero_add] at hx1 hZ'
    refine ⟨hc, hLc.mono (by linarith), hx1.mono (max_le (by linarith) (by linarith)), ?_⟩
    have h_loc_14667 : witt_weight_bound p (padic_matrix_set_transform p) (SevenIndexConstraint r) m ω Λ (Flat.symbol p (m + 1) f.rational_shadow_estimate * w) := by
      rw [flat_symbol_rational_shadow, ← map_intCast (WittVector.map (p := p) (C : padic_matrix_set_transform p →+* NormalizedMomentBounds p (m + 1) (SevenIndexConstraint r))) (coordinate_derivative_of_simple_root f.1)]
      refine hZ'.mono ?_
      have h1 : max (ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)))
          ((f.e : ℝ) * ω (.inr (f, 0)) + ω (.inr (f, 1))) ≤ Λ - m * ω (.inr (f, 2)) :=
        max_le (by linarith) (by linarith)
      linarith
    exact h_loc_14667
  have hX := leading_term_eq_neg_sum (p := p) (m := m) hN
  have h_loc_24386 : 0 ≤ ((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m := by positivity
  have h_mem_1528 : 0 ≤ (N₀ : ℝ) / p ^ m := by positivity
  have hA1 : f.e + 2 * m + 2 ≤ 4 * (r ^ 2 + 2) * (m + 1) := by nlinarith [torsion_points_modular_matrix_property]
  have val_151 : ((f.e + 2 * m + 2 : ℕ) : ℝ) * polynomial_index_count s l m ≤ k := by
    have h := Nat.mul_le_mul_right (polynomial_index_count s l m) hA1
    have h' : 4 * (r ^ 2 + 2) * (m + 1) * polynomial_index_count s l m = 4 * (r ^ 2 + 2) * arithmetic_degree_bound_4 s l m := by
      unfold arithmetic_degree_bound_4
      ring
    exact_mod_cast (show (f.e + 2 * m + 2) * polynomial_index_count s l m ≤ k by omega)
  push_cast at val_151
  have hD0 : (0 : ℝ) ≤ polynomial_index_count s l m := Nat.cast_nonneg _
  have bounded_field_representation_one : ∀ l : SevenIndexConstraint r, (0 : ℝ) ≤ (1 : SevenIndexConstraint r → ℝ) l := fun _ => zero_le_one
  obtain ⟨hc1, coefficient_norm_4, h_le_3738, map_zeta_ratio⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings 1 bounded_field_representation_one (f.e + m + 2)
    (by simp only [Pi.one_apply, mul_one]; linarith) (by simp only [Pi.one_apply, mul_one]; linarith)
    (by simp only [Pi.one_apply, mul_one, max_self]; linarith)
  have hrel : (f.e : ℝ) * f.weighted_norm_mul_le 0 + f.weighted_norm_mul_le 1 = f.weighted_norm_mul_le 2 + 1 := by exact_mod_cast coordinate_weight_balance f
  have hwt : ∀ l : SevenIndexConstraint r, (0 : ℝ) ≤ (weighted_norm_mul_le r l : ℝ) := fun _ => Nat.cast_nonneg _
  obtain ⟨h_loc_8932, h_le_5674, h_loc_20287, h_loc_4923⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings (fun l => (weighted_norm_mul_le r l : ℝ)) hwt ((m + 1) * f.weighted_norm_mul_le 2 + 1)
    (by simp only [weighted_norm_mul_le, Sum.elim_inl, Sum.elim_inr]; push_cast; linarith)
    (by simp only [weighted_norm_mul_le, Sum.elim_inl, Sum.elim_inr]; linarith)
    (by simp only [weighted_norm_mul_le, Sum.elim_inl, Sum.elim_inr, max_self]; push_cast; linarith)
  have h_le_3407 : ∀ (ω : SevenIndexConstraint r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ, 0 ≤ Λ →
      c ∈ weight_filtration_1 p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) →
      witt_weight_bound p (padic_matrix_set_transform p) (SevenIndexConstraint r) m ω Λ L → witt_weight_bound p (padic_matrix_set_transform p) (SevenIndexConstraint r) m ω Λ (x 1) →
      witt_weight_bound p (padic_matrix_set_transform p) (SevenIndexConstraint r) m ω Λ (e 1) →
      c ^ (p ^ m * polynomial_index_count s l m - N₀) * eval_polynomial_on_witt_lifts p (padic_matrix_set_transform p) m P x e ∈ weight_filtration_1 p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) ω
        ((p ^ m * polynomial_index_count s l m - N₀ : ℕ) * ((m + 1) * ω (.inr (f, 2)) / p ^ m) + Λ * ((N₀ : ℝ) / p ^ m)) := by
    intro ω hω Λ hΛ hc hL hx1 he1
    have hei_109 := w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_expansion_condition_holds_1 p (padic_matrix_set_transform p) (constant_multi_index (SevenIndexConstraint r) m) m ω P x e Λ _ hΛ hω ?_ h_loc_2631
    · exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hc _) hei_109
    · intro i j hj
      fin_cases i
      · refine ⟨hL j hj, ?_⟩
        show (e 0).coeff j ∈ _
        rw [show e 0 = 0 from rfl, WittVector.zero_coeff]
        exact zero_mem _
      · exact ⟨hx1 j hj, he1 j hj⟩
  obtain ⟨R, hR⟩ : ∃ R, eval_polynomial_on_witt_lifts p (padic_matrix_set_transform p) m P x e =
      disjoint_average_norm_dist_bounds p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (X (.inr (f, 0))) ^ f.local_exponent_sum_sub_correction s l m * R := by
    by_cases hg : 0 < f.local_exponent_sum_sub_correction s l m
    · have h := witt_weight_divisibility (K := padic_matrix_set_transform p) (ι := SevenIndexConstraint r) (m := m) θ f.e
        ((cross_ratios_in_subfield m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) P (.inr (f, 0)) L U e (f.local_exponent_sum_sub_correction s l m) hframe
        (height_bound_of_local_bounds f s l m hg)
      rw [h_arg_1444]
      exact h
    · exact ⟨eval_polynomial_on_witt_lifts p (padic_matrix_set_transform p) m P x e, by rw [show f.local_exponent_sum_sub_correction s l m = 0 by omega, pow_zero, one_mul]⟩
  have h_loc_23490 : c ^ (p ^ m * polynomial_index_count s l m - N₀) * eval_polynomial_on_witt_lifts p (padic_matrix_set_transform p) m P x e =
      disjoint_average_norm_dist_bounds p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (X (.inr (f, 0))) ^ f.local_exponent_sum_sub_correction s l m *
        (c ^ (p ^ m * polynomial_index_count s l m - N₀) * R) := by
    rw [hR]
    ring
  have hR1 : c ^ (p ^ m * polynomial_index_count s l m - N₀) * R ∈ weight_filtration_1 p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) 1 (k : ℝ) := by
    have tan_101 := h_le_3407 1 bounded_field_representation_one ((f.e : ℝ) + m + 2) (by positivity) hc1
    have tangent_size_one_of_height_axioms := tan_101 coefficient_norm_4
    have rat_norm_inv_two_le_one := tangent_size_one_of_height_axioms h_le_3738
    have hq3 := rat_norm_inv_two_le_one map_zeta_ratio
    have h := mem_weight_filtration_of_mul_pow_1 (K := padic_matrix_set_transform p) (ι := SevenIndexConstraint r) (m := m) (.inr (f, 0)) (f.local_exponent_sum_sub_correction s l m) 1 _ h_loc_23490 hq3
    refine mem_weight_filtration_mono_2 h ?_
    simp only [Pi.one_apply, mul_one]
    have hg0 : (0 : ℝ) ≤ f.local_exponent_sum_sub_correction s l m := Nat.cast_nonneg _
    have hsplit : ((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have key : ((m : ℝ) + 1) * (((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ k := by
      have h1 : ((m : ℝ) + 1) * (((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
            ((((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) h_loc_24386,
          mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) h_mem_1528]
      rw [hX] at h1
      linarith
    linarith
  have h_loc_17074 : c ^ (p ^ m * polynomial_index_count s l m - N₀) * R ∈ weight_filtration_1 p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p)
      (fun l => (weighted_norm_mul_le r l : ℝ)) (((polynomial_index_count s l m + arithmetic_degree_bound_4 s l m * f.weighted_norm_mul_le 2 : ℕ) : ℝ) -
        ((f.local_exponent_sum_sub_correction s l m * f.weighted_norm_mul_le 0 : ℕ) : ℝ)) := by
    have h := mem_weight_filtration_of_mul_pow_1 (K := padic_matrix_set_transform p) (ι := SevenIndexConstraint r) (m := m) (.inr (f, 0)) (f.local_exponent_sum_sub_correction s l m) (fun l => (weighted_norm_mul_le r l : ℝ)) _ h_loc_23490
      (h_le_3407 _ hwt (((m : ℝ) + 1) * f.weighted_norm_mul_le 2 + 1) (by positivity) h_loc_8932 h_le_5674 h_loc_20287 h_loc_4923)
    refine mem_weight_filtration_mono_2 h ?_
    simp only [weighted_norm_mul_le, Sum.elim_inr]
    have hsplit : ((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) * ((m + 1) * (f.weighted_norm_mul_le 2 : ℝ) / p ^ m) =
        (m + 1) * f.weighted_norm_mul_le 2 * (((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    unfold arithmetic_degree_bound_4
    push_cast
    have h_loc_6067 : (0 : ℝ) ≤ f.weighted_norm_mul_le 2 := Nat.cast_nonneg _
    have key : ((m : ℝ) + 1) * f.weighted_norm_mul_le 2 * (((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        (((m : ℝ) + 1) * f.weighted_norm_mul_le 2 + 1) * ((N₀ : ℝ) / p ^ m) ≤
          polynomial_index_count s l m + (m + 1) * polynomial_index_count s l m * f.weighted_norm_mul_le 2 := by
      have h1 : ((m : ℝ) + 1) * f.weighted_norm_mul_le 2 * (((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          (((m : ℝ) + 1) * f.weighted_norm_mul_le 2 + 1) * ((N₀ : ℝ) / p ^ m) =
            ((m : ℝ) + 1) * f.weighted_norm_mul_le 2 * ((((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m) +
              (N₀ : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m := by ring
      rw [h1, hX]
      nlinarith
    linarith
  have h_loc_18474 : ((N₀ : ℝ) / p ^ m) ≤ k := by
    have h1 : (polynomial_index_count s l m : ℝ) ≤ ((f.e : ℝ) + 2 * m + 2) * polynomial_index_count s l m := by nlinarith
    linarith
  have h_loc_3062 : ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) 1 ((m : ℝ) * p ^ j / p ^ m) := by
    have h := exists_norm_reduction 1 1 zero_le_one bounded_field_representation_one
      (by simpa using witt_weight_bound.exists_universal_support_polynomial (p := p) (K := padic_matrix_set_transform p) (m := m) hW bounded_field_representation_one (.inr (f, 2)))
    intro j hj
    simpa using h j hj
  have h_le_6336 : ∀ i, ∀ j ≤ m, (x i).coeff j ∈
      weight_filtration_1 p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) 1 (((f.e : ℝ) + m + 2) * p ^ j / p ^ m) := by
    intro i
    fin_cases i
    · exact coefficient_norm_4
    · exact h_le_3738
  have hH := witt_moment_substitution (p := p) (ι := SevenIndexConstraint r) (κ := AdmissiblePolynomialFamily r) (m := m) (k := k) AdmissiblePolynomialFamily.rational_shadow_estimate f P x w
    ((N₀ : ℝ) / p ^ m) ((f.e : ℝ) + m + 2) (m : ℝ) h_loc_2631 h_loc_18474 (by positivity) (by positivity) h_le_6336 h_loc_3062
  have h_loc_4024 : c ^ (p ^ m * polynomial_index_count s l m - N₀) *
      (ev (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (x + e) P - eval_polynomial_on_witt_lifts p (padic_matrix_set_transform p) m P x e) ∈
        witt_coordinate_span_1 p (m + 1) k AdmissiblePolynomialFamily.rational_shadow_estimate := by
    have h := mul_mem_mul_weight_filtration hH (pow_mem_weight_filtration_4 hc1 (p ^ m * polynomial_index_count s l m - N₀))
    refine SetLike.le_def.1 (mul_le_mul' le_rfl fun z hz => mem_weight_filtration_mono_2 hz ?_) h
    simp only [Pi.one_apply, mul_one]
    have hsplit : ((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have h1 : (((f.e : ℝ) + m + 2) + m) * ((N₀ : ℝ) / p ^ m) +
        ((m : ℝ) + 1) * (((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
          ((((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) h_loc_24386]
    rw [hX] at h1
    linarith
  unfold weighted_moment_condition
  rw [ten_101, mul_assoc, eval_weighted_homogeneous_smul_1]
  have h_loc_1516 : c ^ (p ^ m * polynomial_index_count s l m - N₀) * ev (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (x + e) P =
      c ^ (p ^ m * polynomial_index_count s l m - N₀) * (ev (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (x + e) P - eval_polynomial_on_witt_lifts p (padic_matrix_set_transform p) m P x e) +
        disjoint_average_norm_dist_bounds p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (X (.inr (f, 0))) ^ f.local_exponent_sum_sub_correction s l m *
          (c ^ (p ^ m * polynomial_index_count s l m - N₀) * R) := by
    rw [← h_loc_23490]
    ring
  rw [h_loc_1516]
  refine add_mem ?_ ?_
  · exact Submodule.mem_sup_right h_loc_4024
  · refine Submodule.mem_sup_left ?_
    have hlo_136 : disjoint_average_norm_dist_bounds p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (X (.inr (f, 0))) ^ f.local_exponent_sum_sub_correction s l m ∈
        Submodule.span (padic_matrix_set_transform p) {padic_polynomial_hom p (m + 1) (X (.inr (f, 0)) ^ f.local_exponent_sum_sub_correction s l m : MvPolynomial (SevenIndexConstraint r) ℤ)} := by
      rw [universal_polynomial_power_bound]
      exact Submodule.mem_span_singleton_self _
    have hmem := Submodule.mul_mem_mul hlo_136 (Submodule.mem_inf.2 ⟨hR1, h_loc_17074⟩)
    exact Submodule.mem_iSup_of_mem () (Submodule.mem_iSup_of_mem (Finset.mem_univ ()) hmem)

end Part

end finite_place_sum_bounds

end w_arith.Flat.One

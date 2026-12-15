import Mathlib
import P.ExistsPolynomialSpecialization_M38989
import P.AuxiliaryPolynomialBoundsMono_M16718
import P.PairingBoundOfGeometricDecay_M99989

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.FiniteFamily_2

open Polynomial Metric EllipticFunctionArithmetic.A.FiniteCombinatorics

noncomputable section

section

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)] {N δ : ℕ}

def auxiliary_coefficient_bound (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι)
    (l : Fin (K + 1)) : ℝ :=
  ∑ α, ∑ i, ‖weighted_derivative_table K g (w a α) l i‖

def auxiliary_coefficient_polynomial (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι) (α : J a)
    (l : Fin (K + 1)) : ℂ[X] :=
  complex_polynomial_of_coefficients (fun i => weighted_derivative_table K g (w a α) l i)

def finite_weighted_values (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) : Finset ℂ := by
  classical
  exact insert 0 (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
    (auxiliary_coefficient_polynomial K g w x.1 x.2.1 x.2.2).roots.toFinset)

def polynomial_family_relation (K : ℕ) : Fin (K + 1) → ℤ := fun l => ((l : ℕ) : ℤ)

def complex_parameter_locus (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (L Y : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ u.im ≤ Y ∧ L * ‖eval_product_coeff_relation u‖ ≤ 1 ∧
    (∀ a, Num_100 (auxiliary_coefficient_bound K g w a) (polynomial_family_relation K) L (-2 * Real.pi * u.im)) ∧ ∀ z ∈ finite_weighted_values K g w, 1 ≤ ‖u - z‖}

theorem exponential_term_dominance {K : ℕ} (b : Fin (K + 1) → ℝ) (L : ℝ) (u : ℂ) (k : Fin (K + 1))
    (h : ∀ l, l ≠ k → L * b l * Real.exp ((polynomial_family_relation K l : ℝ) * (-2 * Real.pi * u.im)) ≤
      b k * Real.exp ((polynomial_family_relation K k : ℝ) * (-2 * Real.pi * u.im))) :
    ∀ l, l ≠ k → L * b l * ‖eval_product_coeff_relation u‖ ^ (l : ℕ) ≤ b k * ‖eval_product_coeff_relation u‖ ^ (k : ℕ) := by
  intro l hl
  rw [norm_q_param_1, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  simpa [polynomial_family_relation] using h l hl

theorem weighted_derivative_expansion {K : ℕ} (g : Fin N → ℂ → ℂ) (v : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    exists_polynomial_specialization K g v u = ∑ l : Fin (K + 1), eval_product_coeff_relation u ^ (l : ℕ) * ∑ i, weighted_derivative_table K g v l i * u ^ (i : ℕ) := by
  unfold exists_polynomial_specialization complex_polynomial_family_eval
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exp_nat_mul_1]
  ring

theorem weighted_derivative_estimate (matrix_submodule_law : differential_independence_3) {K : ℕ} (g : Fin N → ℂ → ℂ) (c : ∀ a, ℂ → J a → ℂ)
    (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η L differential_continuity_condition_35 Y : ℝ) (m : ℕ)
    (hr0 : 0 < r) (hlt_103 : 0 ≤ η) (exponential_coordinates : 4 ≤ L) (h_le_3236 : 0 ≤ differential_continuity_condition_35) (hY : 1 ≤ Y)
    (blo_104 : ∀ a, Fintype.card (J a) ≤ m)
    (h_le_2755 : (differential_continuity_condition_35 + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L)
    (hT : ∀ a α, ∀ u, ‖eval_product_coeff_relation u‖ ≤ 1 / 4 → ‖weighted_complex_sum g (w a α) u - exists_polynomial_specialization K g (w a α) u‖ ≤
      differential_continuity_condition_35 * ‖weighted_derivative_table K g (w a α)‖ * ‖eval_product_coeff_relation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ)
    (eva_108 : ∀ a, ∃ α, weighted_derivative_table K g (w a α) ≠ 0)
    (hc : ∀ a α, ∀ u ∈ matrix_point_compatibility, c a u α = weighted_complex_sum g (w a α) u) :
    AuxiliaryPolynomialBounds c r η (complex_parameter_locus K g w L Y) ((finite_weighted_values K g w).card * (Real.log (Y + 1) / Real.log 2 + 2) *
      (K + 1) ^ Fintype.card ι * (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2) := by
  classical
  have h_le_6533 : 0 < 1 / (2 * (δ : ℝ) + 2) := by positivity
  have h_loc_6981 : (0 : ℂ) ∈ finite_weighted_values K g w := by unfold finite_weighted_values; exact Finset.mem_insert_self _ _
  have h_mem_2090 : ∀ a α l, ∀ z ∈ (auxiliary_coefficient_polynomial K g w a α l).roots, z ∈ finite_weighted_values K g w := by
    intro a α l z hz
    unfold finite_weighted_values
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨⟨a, (α, l)⟩, Finset.mem_univ _, Multiset.mem_toFinset.2 hz⟩)
  have stable_subspace_of_commuting_span : ∀ u : ℂ, ∃ z ∈ finite_weighted_values K g w, ∀ z' ∈ finite_weighted_values K g w, ‖u - z‖ ≤ ‖u - z'‖ := fun u =>
    (finite_weighted_values K g w).exists_min_image (fun z => ‖u - z‖) ⟨0, h_loc_6981⟩
  choose finite_type_countable_fibre_relations h_le_1494 h_mem_160 using stable_subspace_of_commuting_span
  let kf : ℂ → ι → Fin (K + 1) := fun u a =>
    if h : Num_100 (auxiliary_coefficient_bound K g w a) (polynomial_family_relation K) L (-2 * Real.pi * u.im) then h.choose else 0
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨h_loc_17183, h_loc_19967, h_arg_12400⟩ := exists_finset_floor_div (Real.log 2) 0 (Real.log (Y + 1)) h_loc_5194
  have analytic_polynomial_condition_of_special_linear : ∀ a l, 0 ≤ auxiliary_coefficient_bound K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h_le_1041 : ∀ u ∈ complex_parameter_locus K g w L Y, ‖u‖ ≤ Y + 1 := by
    rintro u ⟨⟨h1, h2, h3⟩, h4, -⟩
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith
  have h_loc_20960 : ∀ u ∈ complex_parameter_locus K g w L Y, 1 ≤ ‖u - finite_type_countable_fibre_relations u‖ ∧ ‖u - finite_type_countable_fibre_relations u‖ ≤ Y + 1 := fun u hu =>
    ⟨hu.2.2.2.2 _ (h_le_1494 u), (h_mem_160 u 0 h_loc_6981).trans (by simpa using h_le_1041 u hu)⟩
  have hq : ∀ u ∈ complex_parameter_locus K g w L Y, 0 < ‖eval_product_coeff_relation u‖ ∧ ‖eval_product_coeff_relation u‖ ≤ 1 / 4 := by
    intro u hu
    have h3 := hu.2.2.1
    have hp : 0 < ‖eval_product_coeff_relation u‖ := by rw [norm_q_param_1]; exact Real.exp_pos _
    refine ⟨hp, ?_⟩
    nlinarith
  have hkf : ∀ u ∈ complex_parameter_locus K g w L Y, ∀ a, ∀ l, l ≠ kf u a →
      L * auxiliary_coefficient_bound K g w a l * ‖eval_product_coeff_relation u‖ ^ (l : ℕ) ≤ auxiliary_coefficient_bound K g w a (kf u a) * ‖eval_product_coeff_relation u‖ ^ (kf u a : ℕ) := by
    intro u hu a
    have h := hu.2.2.2.1 a
    have : kf u a = h.choose := by simp only [kf, dif_pos h]
    rw [this]
    exact exponential_term_dominance _ L u _ h.choose_spec
  have h_lt_1018 : ∀ u ∈ complex_parameter_locus K g w L Y, ∀ a, 0 < auxiliary_coefficient_bound K g w a (kf u a) := by
    intro u hu a
    obtain ⟨α0, hα0⟩ := eva_108 a
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hα0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
    have hbl : 0 < auxiliary_coefficient_bound K g w a l := by
      refine lt_of_lt_of_le (norm_pos_iff.2 hi) ?_
      exact (Finset.single_le_sum (f := fun i => ‖weighted_derivative_table K g (w a α0) l i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun α => ∑ i, ‖weighted_derivative_table K g (w a α) l i‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α0))
    by_cases hlk : l = kf u a
    · rw [← hlk]; exact hbl
    · have h1 := hkf u hu a l hlk
      have hqp := (hq u hu).1
      have h2 : 0 < L * auxiliary_coefficient_bound K g w a l * ‖eval_product_coeff_relation u‖ ^ (l : ℕ) := by positivity
      have h3 : 0 < auxiliary_coefficient_bound K g w a (kf u a) * ‖eval_product_coeff_relation u‖ ^ (kf u a : ℕ) := lt_of_lt_of_le h2 h1
      exact pos_of_mul_pos_left h3 (by positivity)

  have hFn : ∀ a (k : Fin (K + 1)) (u0 : ℂ), (∀ z ∈ finite_weighted_values K g w, 1 ≤ ‖u0 - z‖) →
      auxiliary_coefficient_bound K g w a k ≤ (Fintype.card (J a) : ℝ) * (((δ : ℝ) + 1) *
        (2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (auxiliary_coefficient_polynomial K g w a α k).eval u0)‖)) := by
    intro a k u0 h_le_8549
    have h_loc_5629 : ∀ α i, ‖weighted_derivative_table K g (w a α) k i‖ ≤
        2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (auxiliary_coefficient_polynomial K g w a α k).eval u0)‖ := by
      intro α i
      have hc' : (auxiliary_coefficient_polynomial K g w a α k).coeff i = weighted_derivative_table K g (w a α) k i := coeff_of_fin_family _ i
      rw [← hc']
      refine (norm_coeff_le_of_root_separation _ u0 (fun z hz => h_le_8549 z (h_mem_2090 a α k z hz)) _).trans ?_
      have hd : (auxiliary_coefficient_polynomial K g w a α k).natDegree ≤ δ := nat_degree_coeff_polynomial_le _
      have hu1 : (1 : ℝ) ≤ 1 + ‖u0‖ := by linarith [norm_nonneg u0]
      have e1 : (2 : ℝ) ^ (auxiliary_coefficient_polynomial K g w a α k).natDegree ≤ 2 ^ δ := pow_le_pow_right₀ (by norm_num) hd
      have e2 : (1 + ‖u0‖) ^ (auxiliary_coefficient_polynomial K g w a α k).natDegree ≤ (1 + ‖u0‖) ^ δ := pow_le_pow_right₀ hu1 hd
      have spe_100 : ‖(auxiliary_coefficient_polynomial K g w a α k).eval u0‖ ≤ ‖(fun α => (auxiliary_coefficient_polynomial K g w a α k).eval u0)‖ :=
        norm_le_pi_norm (fun α => (auxiliary_coefficient_polynomial K g w a α k).eval u0) α
      have : (0 : ℝ) ≤ (1 + ‖u0‖) ^ (auxiliary_coefficient_polynomial K g w a α k).natDegree := by positivity
      calc _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ (auxiliary_coefficient_polynomial K g w a α k).natDegree * ‖(auxiliary_coefficient_polynomial K g w a α k).eval u0‖ := by
            gcongr
        _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(auxiliary_coefficient_polynomial K g w a α k).eval u0‖ := by gcongr
        _ ≤ _ := by gcongr
    unfold auxiliary_coefficient_bound
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => h_loc_5629 α i).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine auxiliary_bounds_of_fibers c r η _ (fun u => (finite_type_countable_fibre_relations u, ⌊Real.log ‖u - finite_type_countable_fibre_relations u‖ / Real.log 2⌋, kf u))
    (finite_weighted_values K g w ×ˢ h_loc_17183 ×ˢ Finset.univ) _ _ ?_ ?_ (by positivity) ?_
  · intro u hu
    obtain ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := h_loc_20960 u hu
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨h_le_1494 u, h_arg_12400 _ (Real.log_nonneg exists_normalized_moment_derivative) (Real.log_le_log (by linarith) has_deriv_at_linear_mul_difference)⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    have h1 : max (Real.log (Y + 1) - 0) 0 = Real.log (Y + 1) := by
      rw [sub_zero]
      exact max_eq_left (Real.log_nonneg (by linarith))
    rw [h1] at h_loc_19967
    push_cast
    have : (0 : ℝ) ≤ (finite_weighted_values K g w).card := by positivity
    have : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ Fintype.card ι := by positivity
    calc ((finite_weighted_values K g w).card : ℝ) * ((h_loc_17183.card : ℝ) * ((K : ℝ) + 1) ^ Fintype.card ι)
        ≤ (finite_weighted_values K g w).card * ((Real.log (Y + 1) / Real.log 2 + 2) * ((K : ℝ) + 1) ^ Fintype.card ι) := by
          gcongr
      _ = _ := by ring
  · rintro ⟨ζ, n, kronecker_mul_vec_apply_1⟩ -
    set h := Real.exp (n * Real.log 2) with hh
    have hlo_133 : ∀ u ∈ {u | u ∈ complex_parameter_locus K g w L Y ∧
        (finite_type_countable_fibre_relations u, ⌊Real.log ‖u - finite_type_countable_fibre_relations u‖ / Real.log 2⌋, kf u) = (ζ, n, kronecker_mul_vec_apply_1)},
        u ∈ complex_parameter_locus K g w L Y ∧ finite_type_countable_fibre_relations u = ζ ∧ kf u = kronecker_mul_vec_apply_1 ∧ h ≤ ‖u - ζ‖ ∧ ‖u - ζ‖ < 2 * h := by
      rintro u ⟨hu, hf⟩
      simp only [Prod.mk.injEq] at hf
      obtain ⟨hz, hn, hk⟩ := hf
      refine ⟨hu, hz, hk, ?_⟩
      have exists_normalized_moment_derivative := (h_loc_20960 u hu).1
      have factorial_smul_divided_power : 0 < ‖u - finite_type_countable_fibre_relations u‖ := by linarith
      have hfl := Int.floor_le (Real.log ‖u - finite_type_countable_fibre_relations u‖ / Real.log 2)
      have hlt := Int.lt_floor_add_one (Real.log ‖u - finite_type_countable_fibre_relations u‖ / Real.log 2)
      rw [hn] at hfl hlt
      rw [le_div_iff₀ h_loc_5194] at hfl
      rw [div_lt_iff₀ h_loc_5194] at hlt
      rw [← hz]
      constructor
      · rw [hh, ← Real.exp_log factorial_smul_divided_power]
        exact Real.exp_le_exp.2 hfl
      · rw [hh, ← Real.exp_log factorial_smul_divided_power]
        have : Real.exp ((n + 1) * Real.log 2) = 2 * Real.exp (n * Real.log 2) := by
          rw [add_mul, one_mul, Real.exp_add, Real.exp_log two_pos]
          ring
        rw [← this]
        exact Real.exp_lt_exp.2 hlt
    have h_le_8549 : ∀ u ∈ {u | u ∈ complex_parameter_locus K g w L Y ∧
        (finite_type_countable_fibre_relations u, ⌊Real.log ‖u - finite_type_countable_fibre_relations u‖ / Real.log 2⌋, kf u) = (ζ, n, kronecker_mul_vec_apply_1)},
        ∀ a α, ∀ z ∈ (auxiliary_coefficient_polynomial K g w a α (kronecker_mul_vec_apply_1 a)).roots, h ≤ ‖u - z‖ := by
      intro u hu a α z hz
      obtain ⟨-, hz', -, h_le_3732, -⟩ := hlo_133 u hu
      rw [← hz'] at h_le_3732
      exact h_le_3732.trans (h_mem_160 u z (h_mem_2090 a α _ z hz))
    apply matrix_submodule_law ι J c (fun a z α => (auxiliary_coefficient_polynomial K g w a α (kronecker_mul_vec_apply_1 a)).eval z) _ ζ h (1 / (2 * (δ : ℝ) + 2)) r η
      (Real.exp_pos _) h_le_6533 hr0 hlt_103
    · intro u hu
      rw [mem_ball, dist_eq_norm]
      exact (hlo_133 u hu).2.2.2.2
    · intro u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := hlo_133 u0 hu0
      have hei_109 := hFn a (kronecker_mul_vec_apply_1 a) u0 hH.2.2.2.2
      refine ⟨differentiableOn_pi.2 fun α => (Polynomial.differentiable _).differentiableOn, ?_, ?_⟩
      · intro h0
        have polynomial_estimate_of_embedding_weights := h_lt_1018 u0 hH a
        rw [hk] at polynomial_estimate_of_embedding_weights
        have h_loc_23187 : (fun α => (auxiliary_coefficient_polynomial K g w a α (kronecker_mul_vec_apply_1 a)).eval u0) = 0 := h0
        rw [h_loc_23187, norm_zero] at hei_109
        simp at hei_109
        linarith
      · intro z hz
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
        refine (norm_eval_le_of_root_separation (auxiliary_coefficient_polynomial K g w a α (kronecker_mul_vec_apply_1 a)) (nat_degree_coeff_polynomial_le _) u0 z h
          (fun ρ' h_loc_17569 => h_le_8549 u0 hu0 a α ρ' h_loc_17569) hz).trans ?_
        exact mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun α => (auxiliary_coefficient_polynomial K g w a α (kronecker_mul_vec_apply_1 a)).eval u0) α) (by norm_num)
    · intro u hu u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := hlo_133 u hu
      obtain ⟨h_ne_zero_173, -, -, -⟩ := hlo_133 u0 hu0
      have hei_109 := hFn a (kronecker_mul_vec_apply_1 a) u0 h_ne_zero_173.2.2.2.2
      obtain ⟨hqp, hq4⟩ := hq u hH
      refine ⟨(eval_product_coeff_relation u ^ (kronecker_mul_vec_apply_1 a : ℕ))⁻¹, ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc a α u (subset_matrix_point_compatibility hH.1), auxiliary_coefficient_polynomial, eval_eq_sum_coeff_mul_pow]
      have hlo_168 := hkf u hH a
      rw [hk] at hlo_168
      have hest := pairing_bound_of_geometric_decay (weighted_derivative_table K g (w a α)) (auxiliary_coefficient_bound K g w a) (kronecker_mul_vec_apply_1 a) L differential_continuity_condition_35 (eval_product_coeff_relation u) u (weighted_complex_sum g (w a α) u)
        (fun l => Finset.single_le_sum (f := fun α => ∑ i, ‖weighted_derivative_table K g (w a α) l i‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α))
        (by linarith) h_le_3236 (norm_pos_iff.1 hqp) (by linarith) hH.2.2.1 hlo_168
        (by rw [← weighted_derivative_expansion]; exact hT a α u hq4)
      refine hest.trans ?_
      set X := ‖(fun α => (auxiliary_coefficient_polynomial K g w a α (kronecker_mul_vec_apply_1 a)).eval u0)‖ with hX
      have h_loc_24386 : 0 ≤ X := norm_nonneg _
      have h_le_5311 : ∀ v ∈ complex_parameter_locus K g w L Y, (1 + ‖v‖) ^ δ ≤ (Y + 2) ^ δ := fun v wed_100 =>
        pow_le_pow_left₀ (by positivity) (by linarith [h_le_1041 v wed_100]) δ
      have h_lt_325 : 0 < L := by linarith
      rw [div_le_iff₀ h_lt_325]
      have h_le_3745 := analytic_polynomial_condition_of_special_linear a (kronecker_mul_vec_apply_1 a)
      have h_loc_3292 : auxiliary_coefficient_bound K g w a (kronecker_mul_vec_apply_1 a) ≤ (m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X)) := by
        refine hei_109.trans ?_
        have : (Fintype.card (J a) : ℝ) ≤ m := by exact_mod_cast blo_104 a
        have := h_le_5311 u0 h_ne_zero_173
        gcongr
      have ten_101 : (Y + 2) ^ (2 * δ) = (Y + 2) ^ δ * (Y + 2) ^ δ := by rw [two_mul, pow_add]
      rw [ten_101] at h_le_2755
      have hK0 : (0 : ℝ) ≤ differential_continuity_condition_35 + K := by positivity
      calc (1 + ‖u‖) ^ δ * auxiliary_coefficient_bound K g w a (kronecker_mul_vec_apply_1 a) * (differential_continuity_condition_35 + K)
          ≤ (Y + 2) ^ δ * ((m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X))) * (differential_continuity_condition_35 + K) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul (h_le_5311 u hH) h_loc_3292 h_le_3745 (by positivity)) hK0
        _ = ((differential_continuity_condition_35 + K) * m * (δ + 1) * 2 ^ δ * ((Y + 2) ^ δ * (Y + 2) ^ δ)) * X := by ring
        _ ≤ (η * L) * X := mul_le_mul_of_nonneg_right h_le_2755 h_loc_24386
        _ = η * X * L := by ring

end

end

end EllipticFunctionArithmetic.A.FiniteFamily_2

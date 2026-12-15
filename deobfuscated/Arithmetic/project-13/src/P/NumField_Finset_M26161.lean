import P.ModelLiftingPrinciples_M89658

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData)

variable {A : MaskedCoefficientBounds} {n : ℕ}

private theorem arithmetic_atlas_estimate (h_loc_21951 : subobject_interval_small_exception_laws) (h_le_3460 : prime_arithmetic_condition_3) (S : SubobjectIntervalQuotient A n) {𝒜 σ : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → augmented_index_sum} {w : σ → 𝒜 → A.Pol_101}
    {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ} (h : S.PeriodicSubmodule Z w a y e p m)
    (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.PeriodicSubmodule Z w a y e' p' m' := by
  classical
  exact (h_loc_21951 S).mono h hm fun P hP hR =>
    (h_le_3460 S P Z w a y e p hP hR).mab_100 y e' p' (by simpa using he) hp

private theorem probability_action_mono {R : ℕ} {D D' : ℝ} {y : A.M.F} (h : A.ProbabilityAction R D y) (hD : D ≤ D') :
    A.ProbabilityAction R D' y :=
  ⟨h.1, h.2.1, h.2.2.trans hD⟩

private theorem div_power_bound {q u l c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hl : 0 ≤ l)
    (hc : c ≤ u) : c * (l / u ^ 5) ≤ l / q ^ 90 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hu0 : 0 < u := one_pos.trans_le hu1
  have h_loc_10071 : q ^ 90 ≤ u ^ 4 :=
    ((pow_le_pow_right₀ hq (by norm_num)).trans hu).trans (le_self_pow₀ hu1 (by norm_num))
  calc c * (l / u ^ 5) ≤ u * (l / u ^ 5) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l / u ^ 4 := by field_simp
    _ ≤ l / q ^ 90 := div_le_div_of_nonneg_left hl (by positivity) h_loc_10071

private theorem real_power_product_bound {q u J c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (blo_104 : u ^ 36 ≤ J)
    (hc : c ≤ u) : c * J ^ (11 / 2 : ℝ) ≤ J ^ 6 / q ^ 20 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have h_loc_16021 : 0 < J := (one_le_pow₀ hu1).trans_lt' one_pos |>.trans_le blo_104
  have hs : u * q ^ 20 ≤ J ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u * q ^ 20 ≤ u * u :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq (by norm_num)).trans hu) (by linarith)
      _ ≤ √J := by
          refine Real.le_sqrt_of_sq_le ?_
          calc (u * u) ^ 2 = u ^ 4 := by ring
            _ ≤ u ^ 36 := pow_le_pow_right₀ hu1 (by norm_num)
            _ ≤ J := blo_104
  rw [le_div_iff₀ (by positivity)]
  calc c * J ^ (11 / 2 : ℝ) * q ^ 20 ≤ u * J ^ (11 / 2 : ℝ) * q ^ 20 := by gcongr
    _ = u * q ^ 20 * J ^ (11 / 2 : ℝ) := by ring
    _ ≤ J ^ (1 / 2 : ℝ) * J ^ (11 / 2 : ℝ) := by gcongr
    _ = J ^ 6 := by
      rw [← Real.rpow_add h_loc_16021, show (1 / 2 : ℝ) + 11 / 2 = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]

private theorem zero_sum_perturbation_bound {u t l J : ℝ} (hu : 1 ≤ u) (ht : u ^ 60 ≤ t) (hl : t ^ 20 ≤ l)
    (blo_104 : l * t ^ 29 ≤ J ^ (1 / 10 : ℝ)) (h_loc_16021 : 0 ≤ J) : t ^ 49 ≤ J := by
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := (one_le_pow₀ hu).trans ht
  have h_le_2584 : t ^ 49 ≤ J ^ (1 / 10 : ℝ) :=
    calc t ^ 49 = t ^ 20 * t ^ 29 := by ring
      _ ≤ l * t ^ 29 := by gcongr
      _ ≤ J ^ (1 / 10 : ℝ) := blo_104
  have hJ1 : 1 ≤ J := by
    by_contra hlt
    have : J ^ (1 / 10 : ℝ) < 1 := Real.rpow_lt_one h_loc_16021 (not_le.1 hlt) (by norm_num)
    linarith [one_le_pow₀ (n := 49) mem_base_of_mem_dvr_localizations]
  calc t ^ 49 ≤ J ^ (1 / 10 : ℝ) := h_le_2584
    _ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    _ = J := Real.rpow_one J

private theorem scaled_product_pow_bound {Q V U n p r j : ℕ} (hq : 100 ≤ Q) (hj : j + 1 ≤ n) (hn : n ≤ Q)
    (hU : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95 ≤ U := by
  have hP1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hn1 : 1 ≤ n := by omega
  have h7 : 6 * n * (p + 1) ^ n + 1 ≤ 7 * n * (p + 1) ^ n := by
    nlinarith [Nat.mul_le_mul hn1 hP1]
  have hQ : 210 * Q ^ 3 * Q ^ 95 ≤ Q ^ 100 :=
    calc 210 * Q ^ 3 * Q ^ 95 = 210 * Q ^ 98 := by ring
      _ ≤ Q ^ 2 * Q ^ 98 := by gcongr; nlinarith
      _ = Q ^ 100 := by ring
  calc (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95
      ≤ n * (30 * n * (7 * n * (p + 1) ^ n) * (r + 1) ^ n) * V * Q ^ 95 := by gcongr
    _ = 210 * n ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by ring
    _ ≤ 210 * Q ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ ≤ Q ^ 100 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ = Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := by ring
    _ ≤ U := hU

private theorem power_bound_of_quadratic_constraint {q u v l J κ c X a z : ℝ} (hq : 100 ≤ q) (hu : 1 ≤ u)
    (hc : c * v * q ^ 95 ≤ u) (hc0 : 0 ≤ c) (wed_100 : 0 ≤ v) (blo_104 : 0 ≤ J) (h_loc_8506 : 0 ≤ κ)
    (hκ : κ ≤ 2 / 5 * l ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ q) (hX : X * q ^ 95 ≤ 3 * J) :
    κ * (a * (z + X)) + c * (l ^ 2 * (v * J) / u) + c * (l ^ 2 * (v * J) / u ^ 3) ≤
      a * κ * z + l / q ^ 90 * l * J := by
  have tan_101 : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have h_le_6741 : X ≤ 3 * J / q ^ 95 := by rw [le_div_iff₀ (by positivity)]; exact hX
  have h1 : κ * (a * X) ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) :=
    calc κ * (a * X) ≤ κ * (a * (3 * J / q ^ 95)) := by gcongr
      _ ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) := by gcongr
  have h3 : c * (l ^ 2 * (v * J) / u ^ 3) ≤ c * (l ^ 2 * (v * J) / u) := by
    gcongr
    exact le_self_pow₀ hu (by norm_num)
  have h2 : c * (l ^ 2 * (v * J) / u) ≤ l ^ 2 * J / q ^ 95 := by
    rw [mul_div_assoc', div_le_div_iff₀ hu0 (by positivity)]
    calc c * (l ^ 2 * (v * J)) * q ^ 95 = c * v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right hc hw
      _ = l ^ 2 * J * u := by ring
  have h_le_491 : 6 / 5 * q + 2 ≤ q ^ 5 := by
    have : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have e1 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) =
      l ^ 2 * J * (6 / 5 * q + 2) / q ^ 95 := by field_simp; ring
  have e2 : l / q ^ 90 * l * J = l ^ 2 * J * q ^ 5 / q ^ 95 := by field_simp
  have h4 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) ≤
      l / q ^ 90 * l * J := by
    rw [e1, e2]; gcongr
  nlinarith

private theorem rational_error_estimate {q u v l J a : ℝ} (hq : 1 ≤ q) (hu : 1 ≤ u) (wed_100 : v * q ^ 95 ≤ u)
    (height_cons_one_le_sum : 0 ≤ v) (blo_104 : 0 ≤ J) (ha : 0 ≤ a) :
    0 + ((1 : ℕ) : ℝ) * (l ^ 2 * (v * J) / u ^ 3) ≤ a + l / q ^ 90 * l * J := by
  have tan_101 : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have h1 : l ^ 2 * (v * J) / u ^ 3 ≤ l ^ 2 * (v * J) / u :=
    div_le_div_of_nonneg_left (by positivity) hu0 (le_self_pow₀ hu (by norm_num))
  have h2 : l ^ 2 * (v * J) / u ≤ l ^ 2 * J / q ^ 95 := by
    rw [div_le_div_iff₀ hu0 (by positivity)]
    calc l ^ 2 * (v * J) * q ^ 95 = v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right wed_100 hw
      _ = l ^ 2 * J * u := by ring
  have h3 : l ^ 2 * J / q ^ 95 ≤ l / q ^ 90 * l * J := by
    rw [show l / q ^ 90 * l * J = l ^ 2 * J / q ^ 90 by ring]
    exact div_le_div_of_nonneg_left hw (by positivity) (pow_le_pow_right₀ hq (by norm_num))
  simp only [Nat.cast_one, one_mul, zero_add]
  linarith

private theorem relation_of_index_lt (j : Fin n) :
    (relation_of_nonmembership (n := n) (fun _ : Unit => (j : ℕ) + 1) : Unit × Fin n → ℝ≥0) =
      Pi.single ((), j) 1 := by
  funext q
  obtain ⟨⟨⟩, i⟩ := q
  simp [relation_of_nonmembership, Pi.single_apply, Fin.ext_iff]

theorem arithmetic_atlas_condition : prime_specialization_of_family_conditions := by
  intro h_loc_21951 h_arg_3385 h_le_3460 h_arg_12437 h_loc_3740 h_loc_24806 h_arg_7048 h_exists_155 h_loc_5702 A n _ S _ _ Q V U p j₀ J t G Ω hP
  classical
  have hL := h_arg_7048 hP
  have hB := h_exists_155 hP
  have hF := h_loc_5702 hP
  have hpb := h_loc_24806 hP
  have h_le_8450 : 100 ≤ Q := hP.par.hundred_le_Q.1
  have h_le_2579 : n ≤ Q := hP.par.hundred_le_Q.2.2.1
  have h_le_1175 : 8 ≤ V := hP.par.hundred_le_Q.2.2.2.1
  have h_le_5864 : Q ^ 100 * V ≤ U := hpb.2.2.2.1.1
  have h_mem_2016 : G.r + 1 ≤ U := hpb.2.2.2.1.2.1
  have h_le_6804 : Ω.r ≤ U := hpb.2.2.2.1.2.2
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h_le_8450
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ Q := by linarith
  have hV : (8 : ℝ) ≤ V := by exact_mod_cast h_le_1175
  have hU : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_le_5864
    exact_mod_cast this
  have dedekind_valuation : (1 : ℝ) ≤ U := (one_le_pow₀ tangent_size_one_of_height_axioms).trans hU
  have hVU : (V : ℝ) * (Q : ℝ) ^ 95 ≤ U := by
    have : V * Q ^ 95 ≤ U := le_trans (by
      calc V * Q ^ 95 ≤ V * Q ^ 100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (by norm_num))
        _ = Q ^ 100 * V := by ring) h_le_5864
    exact_mod_cast this
  have h_mem_842 : 0 ≤ matrix_height_constant A.F := hP.par.size.2.1
  have h_le_4646 : 0 ≤ number_field_prime_constant A.F := (h_arg_3385 (F := A.F) 0 0).2.2.2.2.2.2.2.1
  have hfg : 0 ≤ number_field_constant_1 A.F n := by unfold number_field_constant_1; positivity
  have hsum : (Q : ℝ) ^ 100 * (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n) ≤ J :=
    hP.par.size.2.2.2
  have h_loc_16021 : 0 ≤ J := le_trans (mul_nonneg (by positivity) (by linarith)) hsum
  have h_le_946 : t ^ 49 ≤ J :=
    zero_sum_perturbation_bound dedekind_valuation hP.par.hundred_le_Q.2.2.2.2 hpb.1 hpb.2.1 h_loc_16021
  have h_loc_7220 : (100 : ℝ) ≤ t :=
    (hq.trans ((le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num)).trans hU)).trans
      ((le_self_pow₀ dedekind_valuation (by norm_num)).trans hP.par.hundred_le_Q.2.2.2.2)
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have h_loc_3900 : (U : ℝ) ^ 36 ≤ J :=
    calc (U : ℝ) ^ 36 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ dedekind_valuation (by norm_num)
      _ ≤ t := hP.par.hundred_le_Q.2.2.2.2
      _ ≤ t ^ 49 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
      _ ≤ J := h_le_946
  have height_pair_one : 100 * t ^ 2 ≤ J :=
    calc 100 * t ^ 2 ≤ t * t ^ 2 := by gcongr
      _ = t ^ 3 := by ring
      _ ≤ t ^ 49 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
      _ ≤ J := h_le_946
  have h_le_5406 : number_field_prime_constant A.F ≤ J / (Q : ℝ) ^ 13 := by
    rw [le_div_iff₀ (by positivity)]
    calc number_field_prime_constant A.F * (Q : ℝ) ^ 13 ≤ (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n) *
          (Q : ℝ) ^ 100 :=
          mul_le_mul (by linarith) (pow_le_pow_right₀ tangent_size_one_of_height_axioms (by norm_num)) (by positivity)
            (by linarith)
      _ ≤ J := by linarith
  have h_loc_8506 : 0 ≤ S.κ := le_trans (by positivity) hL.lam.2.1
  refine ⟨fun b z j W hsize h_loc_16461 => ?_, fun Λ _ z hΛ => ?_⟩
  · have hoff : (fun I : Finset (Fin Ω.r) => z + subset_parameter (block_model_of_quotient S Q V U j₀ J t Ω).x I) =
        fun _ => z := by
      funext I
      simp [subset_parameter, block_model_of_quotient]
    have h_loc_22579 : CharZeroCoordinateData W (fun _ : Finset (Fin Ω.r) => z) 0 := hoff ▸ h_loc_16461
    have hj : (j : ℕ) + 1 ≤ n := j.isLt
    have ha0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by positivity
    have h_loc_11852 : ((j : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hj.trans h_le_2579
    cases b with
    | false =>
      obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ Q ^ 13 + 1 ∧
          z = J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := hsize
      have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
      have h_le_5568 : J / (Q : ℝ) ^ 12 ≤ J / 100 :=
        div_le_div_of_nonneg_left h_loc_16021 (by norm_num) (hq.trans (le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num)))
      have h_loc_7658 : J / (Q : ℝ) ^ 13 ≤ J / 100 :=
        div_le_div_of_nonneg_left h_loc_16021 (by norm_num) (hq.trans (le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num)))
      have h_loc_702 : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by gcongr
          _ = J + J / (Q : ℝ) ^ 13 := by field_simp
      have mul_vec_mem_kernel : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      have hxz : (arithmetic_scale S V U J t).x ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := by
        show t ^ 2 ≤ _
        have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
        nlinarith [sq_nonneg t]
      have h_loc_13496 : 4 * (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ≤
          (arithmetic_scale S V U J t).J := by
        show _ ≤ (V : ℝ) * J
        nlinarith
      have hcard : 2 ^ G.r + Fintype.card (Finset (Fin Ω.r)) + 2 ≤ (arithmetic_scale S V U J t).N := by
        show _ ≤ 2 ^ (U + 2)
        have h1 : 2 ^ G.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ Ω.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) h_le_6804
        have h3 : 2 ≤ 2 ^ U :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ U))
        rw [Fintype.card_finset, Fintype.card_fin, pow_add]
        omega
      set c : ℕ := ((j : ℕ) + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n) with h_arg_12545
      have hS := h_loc_3740 (arithmetic_scale S V U J t) hL G _ hF (fun I => (Ω.mon I : A.Pol_101))
        (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ⟨∅, Ω.one⟩ (fun I => Ω.le I) hcard
        hxz h_loc_13496 ((j : ℕ) + 1) hj
      unfold ArithmeticScaleData.weighted_order_bound at hS
      rw [relation_of_index_lt] at hS
      obtain ⟨y, hy1, hy2⟩ := hS W h_loc_22579
      have hle_103 : c * V * Q ^ 95 ≤ U :=
        scaled_product_pow_bound h_le_8450 hj h_le_2579 (hP.par.count G.r G.r_le)
      have hcR : (c : ℝ) * V * (Q : ℝ) ^ 95 ≤ U := by exact_mod_cast hle_103
      have hcU : (c : ℝ) ≤ U := by
        have h1 : (1 : ℝ) ≤ V * (Q : ℝ) ^ 95 :=
          one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ tangent_size_one_of_height_axioms)
        have : (c : ℝ) ≤ c * V * (Q : ℝ) ^ 95 := by
          rw [mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
        linarith
      have h_loc_18914 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast h_le_2579) 5
      have h_loc_13823 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ tangent_size_one_of_height_axioms
      have hX1 : (n : ℝ) ^ 5 * matrix_height_constant A.F + number_field_prime_constant A.F + 2 * number_field_constant_1 A.F n ≤
          3 * (Q : ℝ) ^ 5 * (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n) := by
        have h1 := mul_le_mul_of_nonneg_right h_loc_18914 h_mem_842
        have h2 := le_mul_of_one_le_left h_le_4646 h_loc_13823
        have h3 := le_mul_of_one_le_left hfg h_loc_13823
        have h4 : 0 ≤ (Q : ℝ) ^ 5 * matrix_height_constant A.F := by positivity
        rw [show 3 * (Q : ℝ) ^ 5 * (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n) =
          3 * ((Q : ℝ) ^ 5 * matrix_height_constant A.F) + 3 * ((Q : ℝ) ^ 5 * number_field_prime_constant A.F) +
            3 * ((Q : ℝ) ^ 5 * number_field_constant_1 A.F n) by ring]
        linarith
      have hX : ((n : ℝ) ^ 5 * matrix_height_constant A.F + number_field_prime_constant A.F + 2 * number_field_constant_1 A.F n) *
          (Q : ℝ) ^ 95 ≤ 3 * J :=
        calc ((n : ℝ) ^ 5 * matrix_height_constant A.F + number_field_prime_constant A.F + 2 * number_field_constant_1 A.F n) * (Q : ℝ) ^ 95
            ≤ 3 * (Q : ℝ) ^ 5 * (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n) *
              (Q : ℝ) ^ 95 := by gcongr
          _ = 3 * ((Q : ℝ) ^ 100 * (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n)) := by
              ring
          _ ≤ 3 * J := by linarith
      refine ⟨y, probability_action_mono hy1 ?_, ?_⟩
      · have key := power_bound_of_quadratic_constraint (q := Q) (u := U) (v := V) (l := (S.lam : ℝ)) (J := J)
          (κ := S.κ) (c := c) (a := ((j : ℕ) : ℝ) + 1)
          (z := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13))
          (X := (n : ℝ) ^ 5 * matrix_height_constant A.F + number_field_prime_constant A.F + 2 * number_field_constant_1 A.F n)
          hq dedekind_valuation hcR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_loc_16021 h_loc_8506 hL.lam.2.2 ha0 h_loc_11852 hX
        rw [Nat.cast_succ]
        exact key
      · exact arithmetic_atlas_estimate h_loc_21951 h_le_3460 S hy2 (div_power_bound tangent_size_one_of_height_axioms hU (NNReal.coe_nonneg _) hcU)
          le_rfl (real_power_product_bound tangent_size_one_of_height_axioms hU h_loc_3900 hcU)
    | true =>
      have hz : z = t ^ 2 := hsize
      subst hz
      have hb := (h_arg_12437 _ hL).1 (t ^ 2) le_rfl (hB _ (Finset.mem_insert_self _ _)) j
      have hc := (((h_arg_12437 _ hL).2 (fun _ : Unit => t ^ 2) (fun _ _ : Unit => (1 : A.Pol_101))).2 _ _ _
        hb).2.2 (fun _ : Unit => (∅ : Finset (Fin Ω.r))) (fun _ => t ^ 2)
        (fun _ : Unit => (block_model_of_quotient S Q V U j₀ J t Ω).row true) (fun _ _ _ => rfl) rfl (fun _ v => by
          simp only [gram_form_eq_quadratic_of_sum, BlockMatrixModel.row]
          change (∑ x : Finset (Fin Ω.r), (if x = ∅ then (1 : A.Pol_101) else 0) * (v x : A.Pol_101)) = _
          simp)
      obtain ⟨y, hy1, hy2⟩ := hc W h_loc_22579
      refine ⟨y, probability_action_mono hy1 ?_, arithmetic_atlas_estimate h_loc_21951 h_le_3460 S hy2 ?_ le_rfl ?_⟩
      · exact rational_error_estimate tangent_size_one_of_height_axioms dedekind_valuation hVU (by linarith) h_loc_16021
          (mul_nonneg (mul_nonneg ha0 h_loc_8506) (sq_nonneg t))
      · exact div_power_bound tangent_size_one_of_height_axioms hU (NNReal.coe_nonneg _)
          (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using dedekind_valuation)
      · exact real_power_product_bound tangent_size_one_of_height_axioms hU h_loc_3900 (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using dedekind_valuation)
  · refine ⟨1, fun l => (Ω.finite_exponent_condition_1 (z l)).choose, one_ne_zero, ?_, fun l => ?_⟩
    · have := (h_arg_3385 (F := A.F) 0 0).2.2.2.2.2.2.1 1 J h_loc_16021 (by simpa using Real.one_le_exp h_loc_16021)
      simp only [Int.cast_one] at this
      exact this
    · obtain ⟨h1, h2, h3⟩ := (Ω.finite_exponent_condition_1 (z l)).choose_spec
      refine ⟨by rw [one_mul]; exact h1, h2, fun I => (h3 I).trans ?_⟩
      gcongr
      exact h_le_5406

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

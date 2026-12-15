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
    (j + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95 ≤ U := by
  have hP1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hn1 : 1 ≤ n := by omega
  have h7 : 6 * n * (p + 1) ^ n + 1 ≤ 7 * n * (p + 1) ^ n := by
    nlinarith [Nat.mul_le_mul hn1 hP1]
  have hQ : 245 * Q ^ 3 * Q ^ 95 ≤ Q ^ 100 :=
    calc 245 * Q ^ 3 * Q ^ 95 = 245 * Q ^ 98 := by ring
      _ ≤ Q ^ 2 * Q ^ 98 := by gcongr; nlinarith
      _ = Q ^ 100 := by ring
  calc (j + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95
      ≤ n * (35 * n * (7 * n * (p + 1) ^ n) * (r + 1) ^ n) * V * Q ^ 95 := by gcongr
    _ = 245 * n ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by ring
    _ ≤ 245 * Q ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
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

private theorem relation_of_index_lt (j : Fin n) :
    (relation_of_nonmembership (n := n) (fun _ : Unit => (j : ℕ) + 1) : Unit × Fin n → ℝ≥0) =
      Pi.single ((), j) 1 := by
  funext q
  obtain ⟨⟨⟩, i⟩ := q
  simp [relation_of_nonmembership, Pi.single_apply, Fin.ext_iff]

theorem arithmetic_atlas_condition : prime_specialization_of_family_conditions := by
  intro h_loc_21951 h_arg_3385 h_le_3460 h_loc_3740 h_loc_24806 h_arg_7048 h_loc_5702 A n _ S _ _ Q V U p j₀ J t G Ω hP
  classical
  have hL := h_arg_7048 hP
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
  have hfg : 0 ≤ number_field_constant_1 A.F n := by unfold number_field_constant_1; positivity
  have hsum : (Q : ℝ) ^ 100 * number_field_constant_1 A.F n ≤ J := hP.par.size.2.2.2.2
  have h_loc_16021 : 0 ≤ J := le_trans (mul_nonneg (by positivity) hfg) hsum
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
  have h_loc_8506 : 0 ≤ S.κ := le_trans (by positivity) hL.lam.2.1
  have hx0 : 0 ≤ Ω.x := (Real.log_nonneg (le_max_left _ _)).trans (Ω.le.1 ∅)
  have h_loc_7132 : 0 < J := lt_of_lt_of_le (by positivity) h_le_946
  refine ⟨fun b z j W hsize h_loc_16461 => ?_, fun y z hy hz hx => ?_⟩
  · have hj : (j : ℕ) + 1 ≤ n := j.isLt
    have ha0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by positivity
    have h_loc_11852 : ((j : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hj.trans h_le_2579
    have hz : t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ (b = false → t ^ 2 + Ω.x ≤ z) := by
      obtain ⟨rfl, rfl⟩ | ⟨i, hi, hr, rfl⟩ : (b = true ∧ z = t ^ 2) ∨ ∃ i : ℕ, i ≤ Q ^ 13 + 1 ∧
          (b = false → ⌈2 * Ω.x / (J / (Q : ℝ) ^ 13)⌉₊ ≤ i) ∧
          z = J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := hsize
      · exact ⟨le_rfl, by linarith, fun h => absurd h (by decide)⟩
      have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
      have h_le_5568 : J / (Q : ℝ) ^ 12 ≤ J / 100 :=
        div_le_div_of_nonneg_left h_loc_16021 (by norm_num) (hq.trans (le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num)))
      have h_loc_7658 : J / (Q : ℝ) ^ 13 ≤ J / 100 :=
        div_le_div_of_nonneg_left h_loc_16021 (by norm_num) (hq.trans (le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num)))
      have h_loc_702 : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by gcongr
          _ = J + J / (Q : ℝ) ^ 13 := by field_simp
      have mul_vec_mem_kernel : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      have h12 : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have exc_101 := sq_nonneg t
      refine ⟨by linarith, by linarith, fun h => ?_⟩
      linarith [(div_le_iff₀ (by positivity)).1 (Nat.ceil_le.1 (hr h))]
    have hint : ∀ N : ℤ, |(N : ℝ)| ≤ 1 → lie_hom_of_commutator (N : 𝓞 A.F) ≤ 0 := fun N h =>
      (h_arg_3385 (F := A.F) 0 0).2.2.2.2.2.2.1 N 0 le_rfl (by rwa [Real.exp_zero])
    have bounded_field_representation_one : lie_hom_of_commutator (1 : 𝓞 A.F) ≤ 0 := by simpa using hint 1 (by simp)
    have house_zero_2 : lie_hom_of_commutator (0 : 𝓞 A.F) ≤ 0 := by simpa using hint 0 (by simp)
    have height_bihomogeneous_le : ∀ I : Finset (Fin Ω.r), ring_element_condition_1 n ((block_model_of_quotient S Q V U j₀ J t Ω).row b I) ∧
        max (t ^ 2) (z - if I = ∅ then 0 else Ω.x) + lie_hom_of_commutator ((block_model_of_quotient S Q V U j₀ J t Ω).row b I) ≤ z := by
      intro I
      by_cases hI : I = ∅
      · have e : (block_model_of_quotient S Q V U j₀ J t Ω).row b I = 1 := by
          subst hI
          cases b
          exacts [Ω.one, if_pos rfl]
        rw [e, if_pos hI, sub_zero, max_eq_right hz.1]
        exact ⟨Ω.one ▸ Ω.flat ∅, by linarith⟩
      rw [if_neg hI]
      cases b
      · have := max_le (le_sub_iff_add_le.2 (hz.2.2 rfl)) (le_refl (z - Ω.x))
        exact ⟨Ω.flat I, (add_le_add this (Ω.le.1 I)).trans_eq (sub_add_cancel _ _)⟩
      · have e : (block_model_of_quotient S Q V U j₀ J t Ω).row true I = 0 := if_neg hI
        rw [e]
        exact ⟨fun _ _ _ => ⟨0, by simp⟩, by linarith [max_le hz.1 (sub_le_self z hx0)]⟩
    have hcard : 2 ^ G.r + Fintype.card (Finset (Fin Ω.r)) + 2 ≤ (arithmetic_scale S V U J t).N := by
      show _ ≤ 2 ^ (U + 2)
      have h1 : 2 ^ G.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ Ω.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) h_le_6804
      have h3 : 2 ≤ 2 ^ U :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ U))
      rw [Fintype.card_finset, Fintype.card_fin, pow_add]
      omega
    set c : ℕ := ((j : ℕ) + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n) with h_arg_12545
    have hS := h_loc_3740 (arithmetic_scale S V U J t) hL G _ hF ((block_model_of_quotient S Q V U j₀ J t Ω).row b)
      (fun I => max (t ^ 2) (z - if I = ∅ then 0 else Ω.x)) z ⟨∅, by cases b; exacts [Ω.one, if_pos rfl]⟩
      (fun I => (height_bihomogeneous_le I).1) (fun I => ⟨le_max_left _ _, (height_bihomogeneous_le I).2⟩) hcard
      (show _ ≤ (V : ℝ) * J by nlinarith [hz.2.1]) ((j : ℕ) + 1) hj
    unfold ArithmeticScaleData.weighted_order_bound at hS
    rw [relation_of_index_lt] at hS
    obtain ⟨y, hy1, hy2⟩ := hS W h_loc_16461
    have hle_103 : c * V * Q ^ 95 ≤ U := scaled_product_pow_bound h_le_8450 hj h_le_2579 (hP.par.count G.r G.r_le)
    have hcR : (c : ℝ) * V * (Q : ℝ) ^ 95 ≤ U := by exact_mod_cast hle_103
    have hcU : (c : ℝ) ≤ U := by
      have h1 : (1 : ℝ) ≤ V * (Q : ℝ) ^ 95 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ tangent_size_one_of_height_axioms)
      have : (c : ℝ) ≤ c * V * (Q : ℝ) ^ 95 := by
        rw [mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
      linarith
    have hX : number_field_constant_1 A.F n * (Q : ℝ) ^ 95 ≤ 3 * J := by
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ tangent_size_one_of_height_axioms (show 95 ≤ 100 by norm_num)) hfg]
    refine ⟨y, probability_action_mono hy1 ?_, arithmetic_atlas_estimate h_loc_21951 h_le_3460 S hy2 (div_power_bound tangent_size_one_of_height_axioms hU (NNReal.coe_nonneg _) hcU)
      le_rfl (real_power_product_bound tangent_size_one_of_height_axioms hU h_loc_3900 hcU)⟩
    have key := power_bound_of_quadratic_constraint (q := Q) (u := U) (v := V) (l := (S.lam : ℝ)) (J := J) (κ := S.κ) (c := c)
      (a := ((j : ℕ) : ℝ) + 1) (z := z) hq dedekind_valuation hcR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_loc_16021 h_loc_8506 hL.lam.2.2 ha0 h_loc_11852 hX
    rw [Nat.cast_succ]
    exact key
  · obtain ⟨c, h1, h2, h3⟩ := Ω.finite_exponent_condition_1 y z hy hz hx
    refine ⟨c, h1, h2, fun I => (h3 I).trans (Real.exp_le_exp.2 ?_)⟩
    have h : prime_field_constant A.F ≤ J / (Q : ℝ) ^ 13 := by
      have h_loc_18107 : (Q : ℝ) ^ 13 ≤ t := ((pow_le_pow_right₀ tangent_size_one_of_height_axioms (by norm_num)).trans hU).trans
        ((le_self_pow₀ dedekind_valuation (by norm_num)).trans hP.par.hundred_le_Q.2.2.2.2)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul hP.par.degree.2 h_loc_18107 (by positivity) (by linarith)]
    exact sub_le_sub_right (add_le_add le_rfl h) _

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

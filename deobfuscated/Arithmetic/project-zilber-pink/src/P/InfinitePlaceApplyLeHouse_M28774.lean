import P.LogarithmicBoundOfIdealCondition_M89471

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module

private theorem infinite_place_apply_le_house_1 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (x : F) : w x ≤ house x := by
  rw [← w.norm_embedding_eq x]
  exact norm_embedding_le_house x w.embedding

private theorem house_le_of_infinite_places {F : Type} [Field F] [NumberField F] {x : F}
    {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h _

private theorem log_discriminant_nonneg_3 (F : Type) [Field F] [NumberField F] :
    0 ≤ log_discriminant F := by
  unfold log_discriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private theorem two_le_degree_exponential_bound (F : Type) [Field F] [NumberField F] :
    2 ≤ degree_exponential_bound F := by
  unfold degree_exponential_bound
  have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp (log_discriminant_nonneg_3 F)
  have h3 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ h1
  nlinarith

private theorem finite_integers_of_bounded_house (hb : ideal_height_condition_6) (F : Type) [Field F] [NumberField F]
    {R : ℝ} (hR : 0 < R) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  by_contra h
  have hc := hb F R hR.le
  rw [Set.Infinite.ncard h, Nat.cast_zero] at hc
  have hμ := two_le_degree_exponential_bound F
  have : 0 < (R / (4 * degree_exponential_bound F)) ^ finrank ℚ F := by positivity
  linarith

private theorem le_exp_neg_pos_log {a r R ε : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hε : 0 < ε)
    (h1 : a ≤ R) (h2 : a * r ≤ 2 * ε) :
    a ≤ 2 * R * Real.exp (-Real.posLog (R * r / ε)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rcases le_or_gt (R * r / ε) 1 with h | h
  · rw [(Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (by positivity)]; exact h),
      Real.exp_zero]
    linarith
  · rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact h.le),
      Real.exp_log (by linarith), mul_div_assoc', div_le_iff₀ hε]
    nlinarith [mul_le_mul_of_nonneg_left h2 hR]

private theorem scaled_error_lt_exp_neg {L D ε : ℝ} (hL : 0 ≤ L) (hD : 2 * L + 5 ≤ D)
    (hε : ε ≤ Real.exp (-9 * D)) : 8 * Real.exp (7 * D) * ε < Real.exp (-L) := by
  have h1 : Real.exp (10 + 7 * D + -9 * D) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add, Real.exp_add] at h1
  have h2 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
  have h3 : 0 < Real.exp (7 * D) * Real.exp (-9 * D) := by positivity
  have h4 : Real.exp (7 * D) * ε ≤ Real.exp (7 * D) * Real.exp (-9 * D) :=
    mul_le_mul_of_nonneg_left hε (Real.exp_pos _).le
  nlinarith

private theorem degree_bound_strict_growth {A μ L D : ℝ} (hA : 2 ≤ A) (hμ : 2 ≤ μ) (hL : 0 ≤ L)
    (hD : 2 * Real.log A + 2 * (Real.log (3 * μ) + L) + 5 ≤ D) :
    A ^ 2 * (1 + 8 * Real.exp (6 * D)) < Real.exp (7 * D) / 2 / (4 * μ) := by
  have h_ne_zero_861 : 0 < A := by linarith
  have h3μ : 0 < 3 * μ := by linarith
  have h_le_5514 : A * A * (3 * μ * (3 * μ)) * Real.exp 5 ≤ Real.exp D := by
    have h := Real.exp_le_exp.mpr (show (Real.log A + Real.log A) +
      (Real.log (3 * μ) + Real.log (3 * μ)) + 5 ≤ D by linarith)
    simp only [Real.exp_add, Real.exp_log h_ne_zero_861, Real.exp_log h3μ] at h
    linarith
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  have hμA : 0 < μ * A ^ 2 := by positivity
  have s1 : A * A * (3 * μ * (3 * μ)) * 6 ≤ A * A * (3 * μ * (3 * μ)) * Real.exp 5 :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have s2 : 72 * μ * A ^ 2 < A * A * (3 * μ * (3 * μ)) * 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hμ hμA.le]
  have h_loc_10252 := Real.log_nonneg (show (1 : ℝ) ≤ A by linarith)
  have h_loc_12444 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * μ by linarith)
  have hE : 1 ≤ Real.exp (6 * D) := Real.one_le_exp (by linarith)
  have mul_vec_eq_zero_of_det_ne_zero : A ^ 2 * (1 + 8 * Real.exp (6 * D)) * (2 * (4 * μ)) ≤
      72 * μ * A ^ 2 * Real.exp (6 * D) := by
    nlinarith [mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 8 * μ * A ^ 2)]
  have determinant_product_equations_of_pos : 72 * μ * A ^ 2 * Real.exp (6 * D) < Real.exp D * Real.exp (6 * D) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  rw [div_div, lt_div_iff₀ (by positivity), show 7 * D = D + 6 * D by ring, Real.exp_add]
  linarith

section Dual
variable {F : Type} [Field F] [NumberField F]

private theorem integral_family_mul {ι : Type} (b : ι → 𝓞 F) (x : 𝓞 F) {z : F}
    (hz : integral_family_condition (id : 𝓞 F → 𝓞 F) z) : integral_family_condition b ((x : F) * z) := fun i => by
  obtain ⟨m, hm⟩ := hz (x * b i)
  exact ⟨m, by rw [← hm]; congr 1; simp only [id]; push_cast; ring⟩

private theorem integral_family_add {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : integral_family_condition b x)
    (hy : integral_family_condition b y) : integral_family_condition b (x + y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem integral_family_sub_1 {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : integral_family_condition b x)
    (hy : integral_family_condition b y) : integral_family_condition b (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

end Dual

private theorem integral_family_translation_bound (hb : ideal_height_condition_6) (hi : ideal_box_count_bound_by_norm) (hn : field_height_condition_2)
    (hm : integral_family_condition_1) {F : Type} [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (T : Finset F) (hT : ∀ l, integral_family_condition b l → ∃ t ∈ T, integral_family_condition (id : 𝓞 F → 𝓞 F) (l - t))
    (t : F) {D ε : ℝ} (hε : 0 < ε)
    (h_loc_18716 : 8 * Real.exp (7 * D) * ε < Real.exp (-log_discriminant F))
    (h_loc_9509 : ¬ local_approximation_condition_3 t (Real.exp (7 * D)) ε D) :
    (({s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧
      integral_approximation_condition b ((s : F) * t) ε}.ncard : ℕ) : ℝ) ≤
      T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
  have hlo_118 : 0 < Real.exp (7 * D) := Real.exp_pos _
  have h1 := hn F b T t (Real.exp (7 * D) / 2) ε hT
  rw [show 2 * (Real.exp (7 * D) / 2) = Real.exp (7 * D) by ring] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  obtain ⟨y, I, hI, hmem, h_loc_17868⟩ :=
    hm F t (Real.exp (7 * D)) (2 * ε) hlo_118.le (by positivity) (by linarith)
  set ρ : InfinitePlace F → ℝ := fun w =>
    2 * Real.exp (7 * D) * Real.exp (-Real.posLog (Real.exp (7 * D) * w (t - y) / ε)) with hρ
  have h_lt_505 : ∀ w, 0 ≤ ρ w := fun w => by positivity
  have h_le_1071 : ∀ w, ρ w ≤ 2 * Real.exp (7 * D) := fun w =>
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr Real.posLog_nonneg))
  have hsub : {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) ∧ ∃ η,
      integral_family_condition (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * t - η) ≤ 2 * ε} ⊆
      {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} := by
    rintro s ⟨hs, hη⟩
    obtain ⟨h_mem_2399, hst⟩ := h_loc_17868 s hs hη
    refine ⟨h_mem_2399, fun w => le_exp_neg_pos_log (by positivity) hlo_118.le hε
      ((infinite_place_apply_le_house_1 w _).trans hs) ?_⟩
    rw [← map_mul]
    exact (infinite_place_apply_le_house_1 w _).trans hst
  have hfin : {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.Finite :=
    (finite_integers_of_bounded_house hb F (R := 2 * Real.exp (7 * D)) (by positivity)).subset fun s hs =>
      house_le_of_infinite_places fun w => (hs.2 w).trans (h_le_1071 w)
  have hN : (0 : ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have h_loc_5640 : (finrank ℚ F : ℝ) * D < Real.log (Ideal.absNorm I) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε) := by
    by_contra hle
    exact h_loc_9509 ⟨y, I, hI, hmem, not_lt.mp hle⟩
  have height_bound_prod : ∏ w, ρ w ^ w.mult = (2 * Real.exp (7 * D)) ^ finrank ℚ F *
      Real.exp (-∑ w : InfinitePlace F,
        w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε)) := by
    rw [hρ, Finset.prod_congr rfl (fun w _ => mul_pow _ _ _), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Finset.prod_congr rfl (fun w _ => (Real.exp_nat_mul _ _).symm), ← Real.exp_sum,
      ← Finset.sum_neg_distrib]
    simp only [mul_neg]
  have hlo_102 : (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) ≤
      (2 * Real.exp (6 * D)) ^ finrank ℚ F := by
    have e1 : (2 * Real.exp (6 * D)) ^ finrank ℚ F = (2 * Real.exp (7 * D)) ^ finrank ℚ F *
        Real.exp (-((finrank ℚ F : ℝ) * D)) := by
      rw [show -((finrank ℚ F : ℝ) * D) = (finrank ℚ F : ℝ) * (-D) by ring, Real.exp_nat_mul,
        ← mul_pow, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [height_bound_prod, div_le_iff₀ hN, e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_log hN, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have has_matrix_derivative_at_ratio : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have h_loc_24386 : 0 ≤ (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) :=
    div_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (h_lt_505 w) _) (Nat.cast_nonneg _)
  have scaled_root_bound : ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹) ≤
      2 * Real.exp (6 * D) := by
    calc _ ≤ ((2 * Real.exp (6 * D)) ^ finrank ℚ F) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow h_loc_24386 hlo_102 (by positivity)
      _ = _ := Real.pow_rpow_inv_natCast (by positivity) has_matrix_derivative_at_ratio
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans
    ((hi F I ρ hI h_lt_505).trans (pow_le_pow_left₀ (by positivity) ?_ _))
  linarith

theorem number_field_ideal_condition_holds_4 : polynomial_condition_of_integral_family := by
  intro hb hc hi hn hm F _ _ b G D ε hG hbG hD hε h_le_2467
  classical
  obtain ⟨T, hme_102, hle_123, hT⟩ := hc F b G hbG
  have hL := log_discriminant_nonneg_3 F
  have hμ := two_le_degree_exponential_bound F
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have has_matrix_derivative_at_ratio : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hA : 2 ≤ 2 * (finrank ℚ F : ℝ) * G := by nlinarith
  have h_le_7367 := Real.log_nonneg (show (1 : ℝ) ≤ 2 * finrank ℚ F * G by linarith)
  have h_le_2791 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * degree_exponential_bound F by linarith)
  unfold matrix_height_constant at hD
  have h_loc_18716 : 8 * Real.exp (7 * D) * ε < Real.exp (-log_discriminant F) :=
    scaled_error_lt_exp_neg hL (by linarith) h_le_2467
  set reduction_of_canonical_height_hypotheses := T.filter (fun t => ¬ local_approximation_condition_3 t (Real.exp (7 * D)) ε D) with h_loc_9509
  have hex : ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) / 2 ∧
      ∀ t ∈ reduction_of_canonical_height_hypotheses, ¬ integral_approximation_condition b ((s : F) * t) ε := by
    by_contra hcon
    push Not at hcon
    have hfin := finite_integers_of_bounded_house hb F (R := Real.exp (7 * D) / 2) (by positivity)
    set S : F → Set (𝓞 F) := fun t =>
      {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧ integral_approximation_condition b ((s : F) * t) ε} with hS
    have h_loc_2810 : hfin.toFinset ⊆ reduction_of_canonical_height_hypotheses.biUnion (fun t => hfin.toFinset.filter (· ∈ S t)) := by
      intro s hs
      obtain ⟨t, ht, hst⟩ := hcon s (hfin.mem_toFinset.mp hs)
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hs, hfin.mem_toFinset.mp hs, hst⟩⟩
    have h_loc_14249 : ∀ t ∈ reduction_of_canonical_height_hypotheses, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) ≤
        T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
      intro t ht
      have heq : ((hfin.toFinset.filter (· ∈ S t) : Finset (𝓞 F)) : Set (𝓞 F)) = S t := by
        ext s
        rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      rw [← Set.ncard_coe_finset, heq]
      exact integral_family_translation_bound hb hi hn hm b T hT t hε h_loc_18716 (Finset.mem_filter.mp ht).2
    have hball := hb F (Real.exp (7 * D) / 2) (by positivity)
    rw [Set.ncard_eq_toFinset_card _ hfin] at hball
    have height_linear_forms_le : (hfin.toFinset.card : ℝ) ≤
        reduction_of_canonical_height_hypotheses.card * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) := by
      calc (hfin.toFinset.card : ℝ)
          ≤ ((reduction_of_canonical_height_hypotheses.biUnion (fun t => hfin.toFinset.filter (· ∈ S t))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card h_loc_2810
        _ ≤ ∑ t ∈ reduction_of_canonical_height_hypotheses, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ reduction_of_canonical_height_hypotheses, (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) :=
            Finset.sum_le_sum h_loc_14249
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h_loc_12478 : (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_filter_le _ _
    have hY : (0 : ℝ) ≤ (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by positivity
    have hei_109 : (reduction_of_canonical_height_hypotheses.card : ℝ) * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) ≤
        ((2 * finrank ℚ F * G) ^ 2 * (1 + 8 * Real.exp (6 * D))) ^ finrank ℚ F := by
      calc _ ≤ (2 * (finrank ℚ F : ℝ) * G) ^ finrank ℚ F *
            ((2 * finrank ℚ F * G) ^ finrank ℚ F * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) :=
            mul_le_mul (h_loc_12478.trans hme_102) (mul_le_mul_of_nonneg_right hme_102 hY)
              (by positivity) (by positivity)
        _ = _ := by
            have e : ∀ (a y : ℝ) (n : ℕ), a ^ n * (a ^ n * y ^ n) = (a ^ 2 * y) ^ n := by
              intro a y n
              rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
              ring
            exact e _ _ _
    have hlt := pow_lt_pow_left₀ (degree_bound_strict_growth hA hμ hL hD) (by positivity) has_matrix_derivative_at_ratio
    linarith
  obtain ⟨s, hs, h_arg_6569⟩ := hex
  refine ⟨s, hs.trans (by linarith [Real.exp_pos (7 * D)]), fun g hg h_loc_19040 => ?_⟩
  obtain ⟨t, htT, hgt⟩ := hT g hg
  have hnt : integral_approximation_condition b ((s : F) * t) ε := by
    obtain ⟨h, hh, h_loc_3445⟩ := h_loc_19040
    refine ⟨h - (s : F) * (g - t), integral_family_sub_1 hh (integral_family_mul b s hgt), ?_⟩
    rw [show (s : F) * t - (h - (s : F) * (g - t)) = (s : F) * g - h by ring]
    exact h_loc_3445
  have hden : local_approximation_condition_3 t (Real.exp (7 * D)) ε D := by
    by_contra hno
    exact h_arg_6569 t (Finset.mem_filter.mpr ⟨htT, hno⟩) hnt
  obtain ⟨y, I, hI, hmem, hsum⟩ := hden
  refine ⟨y + (g - t), I, hI, fun x => ?_, ?_⟩
  · rw [hmem x]
    constructor
    · intro h
      rw [mul_add]
      exact integral_family_add h (integral_family_mul id x hgt)
    · intro h
      have h' := integral_family_sub_1 h (integral_family_mul id x hgt)
      rwa [mul_add, add_sub_cancel_right] at h'
  · rw [show g - (y + (g - t)) = t - y by ring]
    exact hsum

end w_arith.AllDegreesForm_1

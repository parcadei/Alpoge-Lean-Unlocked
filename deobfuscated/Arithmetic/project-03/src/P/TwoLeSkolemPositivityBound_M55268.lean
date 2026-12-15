module
public import P.ArithmeticIntegralityProperty_M26121
public import P.HeightIndependenceConditionHolds_M55831

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

private theorem sum_eq_radial_add_complement {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) :
    exponential_power_sum e z m = scaled_exponential_sum e z R m +
      ∑ s ∈ Finset.univ.filter (fun s => ¬ ‖z s‖ = R), e s * z s ^ m := by
  unfold exponential_power_sum scaled_exponential_sum
  rw [Finset.sum_filter_add_sum_filter_not]

private theorem same_sign_of_norm_sub_lt {a b : ℂ} (hb : b.im = 0) (hab : ‖a - b‖ < ‖b‖) :
    (0 < a.re ∧ 0 < b.re) ∨ (a.re < 0 ∧ b.re < 0) := by
  have h_lt_521 : b = (b.re : ℂ) := Complex.ext rfl (by simp [hb])
  have hb' : ‖b‖ = |b.re| := by
    conv_lhs => rw [h_lt_521]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : |a.re - b.re| < |b.re| := by
    calc |a.re - b.re| = |(a - b).re| := by rw [Complex.sub_re]
      _ ≤ ‖a - b‖ := Complex.abs_re_le_norm _
      _ < ‖b‖ := hab
      _ = |b.re| := hb'
  rcases lt_trichotomy b.re 0 with h | h | h
  · rw [abs_of_neg h] at h1
    have := (abs_lt.mp h1).2
    exact Or.inr ⟨by linarith, h⟩
  · rw [h, abs_zero] at h1
    exact absurd h1 (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos h] at h1
    have := (abs_lt.mp h1).1
    exact Or.inl ⟨by linarith, h⟩

private theorem two_le_skolem_positivity_bound (d h : ℕ) : 2 ≤ skolem_positivity_bound_degree_height d h := by
  unfold skolem_positivity_bound_degree_height
  have := Nat.one_le_pow (d * (4 * h + 1)) 3 (by norm_num)
  omega

variable {K : Type} [Field K] [NumberField K]

private theorem exponential_sum_conjugation_bound (h_le_527 : number_field_polynomial_bound_condition_2) (h_loc_4318 : num_105)
    (σ : K →+* ℂ) (τ : K →+* K) (hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) {n h : ℕ}
    (α e : Fin n → K) (hα0 : ∀ s, α s ≠ 0) (h_le_594 : ∀ s, number_field_height (α s) ≤ h)
    (h_le_7546 : ∀ s, number_field_height (e s) ≤ h) {R : ℝ} (s₀ : Fin n) (hs₀ : ‖σ (α s₀)‖ = R)
    (hR : ∀ s, ‖σ (α s)‖ ≤ R) (m : ℕ) :
    ‖∑ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R), σ (e s) * σ (α s) ^ m‖ ≤
      n * (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
        ((1 - 1 / (skolem_positivity_bound_degree_height (Module.finrank ℚ K) h : ℝ)) * R) ^ m) := by
  have hG : (1 : ℝ) ≤ skolem_positivity_bound_degree_height (Module.finrank ℚ K) h := by
    exact_mod_cast Nat.le_of_succ_le (two_le_skolem_positivity_bound _ h)
  have hne_106 : 0 ≤ 1 - 1 / (skolem_positivity_bound_degree_height (Module.finrank ℚ K) h : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hG
  have hlo_118 : 0 ≤ R := hs₀ ▸ norm_nonneg _
  have h_loc_5629 : ∀ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R),
      ‖σ (e s) * σ (α s) ^ m‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) *
        ((1 - 1 / (skolem_positivity_bound_degree_height (Module.finrank ℚ K) h : ℝ)) * R) ^ m := by
    intro s hs
    have hs' : ¬ ‖σ (α s)‖ = R := (Finset.mem_filter.mp hs).2
    have hlt : ‖σ (α s)‖ < ‖σ (α s₀)‖ := hs₀ ▸ lt_of_le_of_ne (hR s) hs'
    have weight_difference_bound := h_le_527 K σ τ hστ (α s) (α s₀) h (hα0 s) (hα0 s₀) (h_le_594 s) (h_le_594 s₀) hlt
    rw [hs₀] at weight_difference_bound
    rw [norm_mul, norm_pow]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) weight_difference_bound m) (by positivity)
      (Real.exp_pos _).le
    exact ((h_loc_4318 K).2.2.2.2.2 σ (e s)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h_le_7546 s) (Nat.cast_nonneg _)))
  have hcard : ((Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R)).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R), ‖σ (e s) * σ (α s) ^ m‖ :=
        norm_sum_le _ _
    _ ≤ (Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R)).card •
          (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
            ((1 - 1 / (skolem_positivity_bound_degree_height (Module.finrank ℚ K) h : ℝ)) * R) ^ m) :=
        Finset.sum_le_card_nsmul _ _ _ h_loc_5629
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem exponential_sum_tuple_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (h_loc_9366 : field_extension_condition_5)
    (h_arg_11423 : quaternary_bound_condition A) (σ : K →+* ℂ) {n h D : ℕ} (α e : Fin n → K)
    (hα : abc_tuple_condition α) (he0 : ∀ s, e s ≠ 0) (h_le_594 : ∀ s, number_field_height (α s) ≤ h)
    (h_le_7546 : ∀ s, number_field_height (e s) ≤ h) (hD : Real.log |(discr K : ℝ)| ≤ D) {R : ℝ}
    (s₀ : Fin n) (hs₀ : ‖σ (α s₀)‖ = R) (t A' : ℕ)
    (hA' : ∀ k ≤ n, A k 0 (Module.finrank ℚ K) t ≤ A') (m : ℕ)
    (hm : (A' : ℝ) * (1 + 2 * n * h + D) ≤ m) :
    R ^ m * Real.exp (-((Module.finrank ℚ K : ℝ) * h + m * ((n * h : ℝ) / (t + 1)))) ≤
      ‖scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m‖ := by
  have hlo_118 : 0 ≤ R := hs₀ ▸ norm_nonneg _
  have hmem : s₀ ∈ Finset.univ.filter (fun s => ‖σ (α s)‖ = R) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩
  have hcard : 1 ≤ (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card :=
    Finset.card_pos.mpr ⟨s₀, hmem⟩
  have h_le_1754 : (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  rcases Nat.lt_or_ge 1 (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card with h2 | h1
  ·
    obtain ⟨ι, hι, hsum, i₀, hi₀⟩ : ∃ ι : Fin (Finset.univ.filter
        (fun s => ‖σ (α s)‖ = R)).card → Fin n, Function.Injective ι ∧
        (∀ f : Fin n → ℂ, ∑ j, f (ι j) = ∑ s ∈ Finset.univ.filter
          (fun s => ‖σ (α s)‖ = R), f s) ∧ ∃ i₀, ι i₀ = s₀ := by
      refine ⟨fun j => ((Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).equivFin.symm j : Fin n),
        fun i j hij => (Finset.equivFin _).symm.injective (Subtype.ext hij), fun f => ?_,
        (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).equivFin ⟨s₀, hmem⟩, by simp⟩
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)) f]
      exact Equiv.sum_comp (Finset.equivFin _).symm (fun x => f x.1)
    have hnr : abc_tuple_condition (fun j => α (ι j)) :=
      ⟨fun j => hα.1 _, fun i j hij => hα.2 _ _ (hι.ne hij)⟩
    have exists_weighted_homogeneous_monic_relation : ∀ j, (Polynomial.C (e (ι j))).natDegree ≤ 0 :=
      fun j => (Polynomial.natDegree_C _).le
    have hP : ∀ j, formHeight_1 (fun i : Fin (0 + 1) => (Polynomial.C (e (ι j))).coeff i) =
        number_field_height (e (ι j)) := by
      intro j
      unfold number_field_height
      congr 1
      funext i
      fin_cases i
      simp
    have h_loc_5760 : ∀ x : Fin (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card → K,
        (∀ j, number_field_height (x j) ≤ h) → ∑ j, number_field_height (x j) ≤ n * h := by
      intro x hx
      calc ∑ j, number_field_height (x j) ≤ ∑ _j : Fin (Finset.univ.filter
            (fun s => ‖σ (α s)‖ = R)).card, (h : ℝ) := Finset.sum_le_sum fun j _ => hx j
        _ = (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card * h := by simp
        _ ≤ n * h := mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_1754) (Nat.cast_nonneg _)
    obtain ⟨hF, hg⟩ := h_loc_9366 K _ (fun j => α (ι j))
    have h_ne_zero_725 := hF.trans (h_loc_5760 _ fun j => h_le_594 _)
    have hrec : abc_polynomial_bound 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) =
        formHeight_1 (fun j => α (ι j)) + ∑ j, number_field_height (e (ι j)) := by
      unfold abc_polynomial_bound
      congr 1
      exact Finset.sum_congr rfl fun j _ => hP j
    have h_le_2507 : (A (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card 0
        (Module.finrank ℚ K) t : ℝ) *
          (1 + abc_polynomial_bound 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) +
            Real.log |(discr K : ℝ)|) ≤ m := by
      have hX : 1 + abc_polynomial_bound 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) +
          Real.log |(discr K : ℝ)| ≤ 1 + 2 * n * h + D := by
        rw [hrec]
        linarith [h_loc_5760 _ fun j => h_le_7546 (ι j)]
      calc _ ≤ (A (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card 0 (Module.finrank ℚ K) t : ℝ) *
            (1 + 2 * n * h + D) :=
            mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
        _ ≤ (A' : ℝ) * (1 + 2 * n * h + D) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hA' _ h_le_1754) (by positivity)
        _ ≤ m := hm
    have h_mem_2016 := h_arg_11423 _ 0 (Module.finrank ℚ K) t h2 K rfl (fun j => α (ι j))
      (fun j => Polynomial.C (e (ι j))) hnr exists_weighted_homogeneous_monic_relation m h_le_2507 (InfinitePlace.mk σ) i₀
      (by rw [Polynomial.eval_C]; exact he0 _)
    have hV : ∑ j, σ (e (ι j)) * σ (α (ι j)) ^ m =
        scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m := by
      unfold scaled_exponential_sum
      exact hsum fun s => σ (e s) * σ (α s) ^ m
    simp only [InfinitePlace.apply, Polynomial.eval_C, map_sum, map_mul, map_pow] at h_mem_2016
    rw [hV, hi₀, hs₀] at h_mem_2016
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hlo_118 _)) h_mem_2016
    have hgn : affineHeight_1 (fun j => α (ι j)) ≤ n * h := hg.trans h_ne_zero_725
    have h3 : 1 / ((t : ℝ) + 1) * m * affineHeight_1 (fun j => α (ι j)) ≤ 1 / ((t : ℝ) + 1) * m * (n * h) :=
      mul_le_mul_of_nonneg_left hgn (by positivity)
    have h4 : 1 / ((t : ℝ) + 1) * m * (n * h) = m * ((n * h : ℝ) / (t + 1)) := by ring
    have h5 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * h := by positivity
    linarith
  ·
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm h1 hcard)
    have is_unit_of_invertible_change : a = s₀ := by
      rw [ha] at hmem
      exact (Finset.mem_singleton.mp hmem).symm
    subst is_unit_of_invertible_change
    have hV : scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m = σ (e a) * σ (α a) ^ m := by
      unfold scaled_exponential_sum
      rw [ha, Finset.sum_singleton]
    rw [hV, norm_mul, norm_pow, hs₀, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlo_118 _)
    refine le_trans (Real.exp_le_exp.mpr ?_) (height_independence_condition_holds K σ (e a) (he0 a))
    have h3 : (Module.finrank ℚ K : ℝ) * formHeight_1 ![e a] ≤ (Module.finrank ℚ K : ℝ) * h :=
      mul_le_mul_of_nonneg_left (h_le_7546 a) (Nat.cast_nonneg _)
    have h4 : (0 : ℝ) ≤ m * ((n * h : ℝ) / (t + 1)) := by positivity
    linarith

theorem polynomial_intermediate_field_bound_1 : tower_condition := by
  intro A h_le_527 h_arg_1374 h_loc_4318 h_loc_9366 h_arg_11423 K _ _ σ τ hστ n h D α e hα he0 h_le_594 h_le_7546 hD hE R h_arg_4228 h_loc_14013
    m hm
  obtain ⟨s₀, hs₀⟩ := h_arg_4228
  have hz : Function.Injective fun s => σ (α s) := by
    intro i j hij
    by_contra eva_108
    have hij' : α i = α j := σ.injective hij
    apply hα.2 i j eva_108 1 one_pos
    rw [hij', div_self (hα.1 j), one_pow]
  have h_loc_17693 := h_arg_1374 n _ _ hz hE R m
  refine ⟨h_loc_17693, ?_⟩
  apply same_sign_of_norm_sub_lt h_loc_17693
  rw [sum_eq_radial_add_complement _ _ R m, add_sub_cancel_left]
  have hlo_118 : 0 < R := hs₀ ▸ norm_pos_iff.mpr ((map_ne_zero σ).mpr (hα.1 s₀))
  have h_le_4422 := two_le_skolem_positivity_bound (Module.finrank ℚ K) h
  obtain ⟨G, h_loc_7129⟩ : ∃ G : ℝ, G = skolem_positivity_bound_degree_height (Module.finrank ℚ K) h := ⟨_, rfl⟩
  have differential_eq : 2 ≤ G := by rw [h_loc_7129]; exact_mod_cast h_le_4422
  have hA' : ∀ k ≤ n, A k 0 (Module.finrank ℚ K)
      (2 * skolem_positivity_bound_degree_height (Module.finrank ℚ K) h * n * h) ≤ (Finset.range (n + 1)).sup
        (fun n' => A n' 0 (Module.finrank ℚ K)
          (2 * skolem_positivity_bound_degree_height (Module.finrank ℚ K) h * n * h)) :=
    fun k hk => Finset.le_sup (f := fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * skolem_positivity_bound_degree_height (Module.finrank ℚ K) h * n * h))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hm1 : (Finset.range (n + 1)).sup (fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * skolem_positivity_bound_degree_height (Module.finrank ℚ K) h * n * h)) * (1 + 2 * n * h + D) ≤ m :=
    le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hm
  have par_101 : 2 * skolem_positivity_bound_degree_height (Module.finrank ℚ K) h * (n + 2 * Module.finrank ℚ K * h) + 1
      ≤ m := le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 1) hm
  set S := (Finset.range (n + 1)).sup (fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * skolem_positivity_bound_degree_height (Module.finrank ℚ K) h * n * h)) with hS
  clear_value S
  have h_loc_12421 : (S : ℝ) * (1 + 2 * n * h + D) ≤ m := by
    exact_mod_cast hm1
  have h_loc_7143 : 2 * G * (n + 2 * (Module.finrank ℚ K : ℝ) * h) + 1 ≤ m := by
    rw [h_loc_7129]
    exact_mod_cast par_101
  have hei_109 := exponential_sum_tuple_bound A h_loc_9366 h_arg_11423 σ α e hα he0 h_le_594 h_le_7546 hD s₀ hs₀ _ _ hA' m h_loc_12421
  have height_linear_forms_le := exponential_sum_conjugation_bound h_le_527 h_loc_4318 σ τ hστ α e hα.1 h_le_594 h_le_7546 s₀ hs₀ h_loc_14013 m
  rw [← h_loc_7129] at height_linear_forms_le
  have ht : (((2 * skolem_positivity_bound_degree_height (Module.finrank ℚ K) h * n * h : ℕ) : ℝ)) = 2 * G * n * h := by
    rw [h_loc_7129]
    push_cast
    ring
  rw [ht] at hei_109
  refine lt_of_le_of_lt height_linear_forms_le (lt_of_lt_of_le ?_ hei_109)
  have hne_106 : 0 < G := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := Fin.pos s₀
    exact_mod_cast this
  have hq : (n * h : ℝ) / (2 * G * n * h + 1) ≤ 1 / (2 * G) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have parabolic_lie_automorphism_iff_real : (m : ℝ) * ((n * h : ℝ) / (2 * G * n * h + 1)) ≤ m / (2 * G) := by
    calc (m : ℝ) * ((n * h : ℝ) / (2 * G * n * h + 1)) ≤ m * (1 / (2 * G)) :=
          mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
      _ = m / (2 * G) := by ring
  have h_le_6811 : (n : ℝ) + 2 * ((Module.finrank ℚ K : ℝ) * h) < m / (2 * G) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h_loc_2946 : (m : ℝ) / G = m / (2 * G) + m / (2 * G) := by
    field_simp
    ring
  have hlo_102 : (n : ℝ) + (Module.finrank ℚ K : ℝ) * h - m / G <
      -((Module.finrank ℚ K : ℝ) * h + m * ((n * h : ℝ) / (2 * G * n * h + 1))) := by
    linarith
  have h_le_5345 : 0 ≤ 1 - 1 / G := by
    rw [sub_nonneg, div_le_one hne_106]
    linarith
  have ten_101 : (1 - 1 / G) ^ m ≤ Real.exp (-(m / G)) := by
    calc (1 - 1 / G) ^ m ≤ Real.exp (-(1 / G)) ^ m :=
          pow_le_pow_left₀ h_le_5345 (Real.one_sub_le_exp_neg _) m
      _ = Real.exp (-(m / G)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  calc (n : ℝ) * (Real.exp ((Module.finrank ℚ K : ℝ) * h) * ((1 - 1 / G) * R) ^ m)
      ≤ Real.exp n * (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
          (Real.exp (-(m / G)) * R ^ m)) := by
        rw [mul_pow]
        refine mul_le_mul hn (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ten_101 (pow_nonneg hlo_118.le _)) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
    _ = R ^ m * Real.exp (n + (Module.finrank ℚ K : ℝ) * h - m / G) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
        ring
    _ < R ^ m * Real.exp (-((Module.finrank ℚ K : ℝ) * h +
          m * ((n * h : ℝ) / (2 * G * n * h + 1)))) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlo_102) (pow_pos hlo_118 m)

end w_arith.Roth_1.Subspace_1

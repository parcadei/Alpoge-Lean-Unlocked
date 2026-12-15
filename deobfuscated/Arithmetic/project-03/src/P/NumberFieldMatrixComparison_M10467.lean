module
public import P.ArithmeticConditionOfMatrixBound_M97727
public import P.AffineChartOfDegreeGrowth_M98793
public import P.ExistsUniformSiegelBound_M63948

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Height Module

def matrix_comparison_degree_bound (g n : ℕ) : ℕ := 2 * (g + 1) * ((n + 1) * g + 1) - 1

def number_field_matrix_comparison_bound (g n : ℕ) : ℕ := 2 * ((n + 1) * g + 1) - 1

def matrix_complexity_bound (M₁ : ℕ → ℕ → ℕ) (M₂ h_arg_6864 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g (matrix_comparison_degree_bound g n) * M₂ g * h_arg_6864 g

def combined_degree_bound_1 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  2 * (C₈ g (number_field_matrix_comparison_bound g n) M d + g * C₁ g (matrix_comparison_degree_bound g n) M d)

def auxiliary_size_bound_2 (M₁ : ℕ → ℕ → ℕ) (M₂ h_arg_6864 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  if g = 0 then 1 else if g = 1 then matrix_complexity_bound M₁ M₂ h_arg_6864 2 n
  else matrix_complexity_bound M₁ M₂ h_arg_6864 g n

def composite_degree_bound_1 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  if g = 0 then 0 else if g = 1 then combined_degree_bound_1 C₁ C₈ 2 n M d
  else combined_degree_bound_1 C₁ C₈ g n M d

private lemma cast_dimension_bound_add_one (g n : ℕ) :
    ((matrix_comparison_degree_bound g n : ℕ) : ℝ) + 1 = 2 * (g + 1) * ((n + 1) * g + 1) := by
  unfold matrix_comparison_degree_bound
  have h : 1 ≤ 2 * (g + 1) * ((n + 1) * g + 1) := (by positivity : 0 < 2 * (g + 1) * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

private lemma cast_degree_bound_add_one (g n : ℕ) :
    ((number_field_matrix_comparison_bound g n : ℕ) : ℝ) + 1 = 2 * ((n + 1) * g + 1) := by
  unfold number_field_matrix_comparison_bound
  have h : 1 ≤ 2 * ((n + 1) * g + 1) := (by positivity : 0 < 2 * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem matrix_bound_pos_and_uniform {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ h_arg_6864 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : degree_bound_compatible M₁ C₁) (h₂ : polynomial_threshold_condition M₂)
    (h₈ : uniform_matrix_estimate_on_multiples h_arg_6864 C₈) (g : ℕ) (hg2 : 2 ≤ g) (n : ℕ) :
    0 < matrix_complexity_bound M₁ M₂ h_arg_6864 g n ∧ ∀ M : ℕ, 0 < M → matrix_complexity_bound M₁ M₂ h_arg_6864 g n ∣ M →
      ∀ d : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
        finrank ℚ L = d → embedded_coordinate_condition i (theta_value_at_level M τ) y →
          2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
            combined_degree_bound_1 C₁ C₈ g n M d := by
  obtain ⟨hM₁, h_loc_4271⟩ := h₁ g hg2 (matrix_comparison_degree_bound g n)
  obtain ⟨hM₂, halg⟩ := h₂ g hg2
  obtain ⟨h_arg_3130, h_loc_2874⟩ := h₈ g hg2
  refine ⟨by unfold matrix_complexity_bound; positivity, fun M h_lt_1269 hM d τ hτ L _ _ i y hd hy => ?_⟩
  unfold matrix_complexity_bound at hM
  have d₁ : M₁ g (matrix_comparison_degree_bound g n) ∣ M := Dvd.dvd.trans ⟨M₂ g * h_arg_6864 g, by ring⟩ hM
  have d₂ : M₂ g ∣ M := Dvd.dvd.trans ⟨M₁ g (matrix_comparison_degree_bound g n) * h_arg_6864 g, by ring⟩ hM
  have h_loc_24672 : h_arg_6864 g ∣ M := Dvd.dvd.trans ⟨M₁ g (matrix_comparison_degree_bound g n) * M₂ g, by ring⟩ hM
  set q : ℝ := ((n : ℝ) + 1) * g + 1 with hq
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have tangent_size_one_of_height_axioms : 1 ≤ q := by rw [hq]; nlinarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_arg_3884
  set η : ℝ := 1 / q with h_arg_14563
  have hε : 0 < ε := by positivity
  have parameter_pos_1 : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by
    rw [h_arg_14563, h_arg_3884, hq]
    apply le_of_eq
    field_simp
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M h_lt_1269 d₂ τ hτ L i y hy
  have hy' : embedded_coordinate_condition i' (theta_value_at_level M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := h_loc_4271 M h_lt_1269 d₁ τ hτ L L' i' y w hy' hw
  have a₈ := h_loc_2874 M h_lt_1269 h_loc_24672 (number_field_matrix_comparison_bound g n) τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have e₁ : 1 / ((matrix_comparison_degree_bound g n : ℕ) + 1 : ℝ) = η / (2 * (g + 1)) := by
    rw [cast_dimension_bound_add_one, h_arg_14563, hq]
    field_simp
  have e₈ : 1 / ((number_field_matrix_comparison_bound g n : ℕ) + 1 : ℝ) = η / 2 := by
    rw [cast_degree_bound_add_one, h_arg_14563, hq]
    field_simp
  rw [e₁] at a₁
  rw [e₈] at a₈
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set K : ℝ := (C₈ g (number_field_matrix_comparison_bound g n) M d : ℝ) + g * (C₁ g (matrix_comparison_degree_bound g n) M d : ℝ)
    with hK
  have h_loc_3471 : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + K := by
    have h0 := logHeight_nonneg y
    nlinarith
  have key := absorb_height_error_1 (log_abs_number_field_discr_nonneg_1 L) hg hε parameter_pos_1 hη h_loc_3471
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [abs_of_nonneg hK0] at key
  have : (combined_degree_bound_1 C₁ C₈ g n M d : ℝ) = 2 * K := by
    rw [hK]
    unfold combined_degree_bound_1
    push_cast
    ring
  rw [this]
  exact key

theorem number_field_matrix_comparison {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ h_arg_6864 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : degree_bound_compatible M₁ C₁) (h₂ : polynomial_threshold_condition M₂)
    (h₈ : uniform_matrix_estimate_on_multiples h_arg_6864 C₈) (hd : theta_value_rank_two_factorization) :
    uniform_polynomial_bounds_1 (auxiliary_size_bound_2 M₁ M₂ h_arg_6864) (composite_degree_bound_1 C₁ C₈) := by
  intro g n
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨by simp [auxiliary_size_bound_2], fun M _ _ d τ _ L _ _ i y _ _ => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := log_abs_number_field_discr_nonneg_1 L
      simp only [composite_degree_bound_1, ↓reduceIte]
      push_cast
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    · obtain ⟨hpos, h2⟩ := matrix_bound_pos_and_uniform h₁ h₂ h₈ 2 le_rfl n
      simp only [auxiliary_size_bound_2, composite_degree_bound_1, one_ne_zero, ↓reduceIte]
      refine ⟨hpos, fun M hM hdvd d τ hτ L _ _ i y exists_weighted_homogeneous_monic_relation hy => ?_⟩
      have hD := log_abs_number_field_discr_nonneg_1 L
      have analytic_geometry : (0 : ℝ) ≤ (combined_degree_bound_1 C₁ C₈ 2 n M d : ℝ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        push_cast
        nlinarith
      obtain ⟨hs, height_bound_prod⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : Der_100 2 M → L :=
        (fun q : Der_100 1 M × Der_100 1 M => y q.1 * y q.2) ∘
          rank_two_equiv_prod M with hY
      have hY' : embedded_coordinate_condition i (theta_value_at_level M (double_period_matrix τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [height_bound_prod c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := h2 M hM hdvd d (double_period_matrix τ) hs L i Y exists_weighted_homogeneous_monic_relation hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have hε0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      push_cast at hb ⊢
      nlinarith
  · have hg0 : g ≠ 0 := by omega
    have hg1 : g ≠ 1 := by omega
    simp only [auxiliary_size_bound_2,     composite_degree_bound_1, hg0, hg1, ↓reduceIte]
    exact matrix_bound_pos_and_uniform           h₁ h₂ h₈ g hg n

private lemma primrec_matrix_bound : Primrec₂ matrix_comparison_degree_bound := by
  have : Primrec fun p : ℕ × ℕ => 2 * (p.1 + 1) * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma primrec_degree_bound : Primrec₂ number_field_matrix_comparison_bound := by
  have : Primrec fun p : ℕ × ℕ => 2 * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma computable_combined_matrix_bound_1 {M₁ : ℕ → ℕ → ℕ} {M₂ h_arg_6864 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable h_arg_6864) : Computable₂ (matrix_complexity_bound M₁ M₂ h_arg_6864) := by
  have a : Computable fun p : ℕ × ℕ => M₁ p.1 (matrix_comparison_degree_bound p.1 p.2) :=
    h₁.comp Computable.fst (primrec_matrix_bound.to_comp)
  have b : Computable fun p : ℕ × ℕ => M₂ p.1 := h₂.comp Computable.fst
  have c : Computable fun p : ℕ × ℕ => h_arg_6864 p.1 := h₈.comp Computable.fst
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp a b) c).of_eq fun p => rfl

private lemma computable_fst_eq_const (k : ℕ) : Computable fun p : ℕ × ℕ => decide (p.1 = k) :=
  (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const k)).to_comp

theorem computable_binary_auxiliary_size_bound {M₁ : ℕ → ℕ → ℕ} {M₂ h_arg_6864 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable h_arg_6864) : Computable₂ (auxiliary_size_bound_2 M₁ M₂ h_arg_6864) := by
  have L := computable_combined_matrix_bound_1 h₁ h₂ h₈
  have L2 : Computable fun p : ℕ × ℕ => matrix_complexity_bound M₁ M₂ h_arg_6864 2 p.2 :=
    L.comp (Computable.const 2) Computable.snd
  have e := Computable.cond (computable_fst_eq_const 0) (Computable.const 1)
    (Computable.cond (computable_fst_eq_const 1) L2 L)
  refine e.of_eq fun p => ?_
  unfold auxiliary_size_bound_2
  by_cases h0 : p.1 = 0 <;> by_cases h1 : p.1 = 1 <;> simp_all

theorem computable_matrix_parameter_bound {C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₈ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => composite_degree_bound_1 C₁ C₈ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have two : ∀ {g : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable g →
      Computable fun x : ℕ × ℕ × ℕ × ℕ => combined_degree_bound_1 C₁ C₈ (g x) x.2.1 x.2.2.1 x.2.2.2 := by
    intro g hg
    have n := (Computable.fst.comp Computable.snd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1)
    have M := (Computable.fst.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1)
    have d := (Computable.snd.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2)
    have h_loc_13946 : Computable fun x : ℕ × ℕ × ℕ × ℕ => number_field_matrix_comparison_bound (g x) x.2.1 :=
      primrec_degree_bound.to_comp.comp hg n
    have i₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => matrix_comparison_degree_bound (g x) x.2.1 :=
      primrec_matrix_bound.to_comp.comp hg n
    have h_loc_12923 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ (g x) (number_field_matrix_comparison_bound (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₈.comp (hg.pair (h_loc_13946.pair (M.pair d)))
    have c₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ (g x) (matrix_comparison_degree_bound (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₁.comp (hg.pair (i₁.pair (M.pair d)))
    exact (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp h_loc_12923 (Primrec.nat_mul.to_comp.comp hg c₁))).of_eq fun x => rfl
  have symmetric_shear_conjugation : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 0) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 0)).to_comp
  have g1 : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 1) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 1)).to_comp
  have e := Computable.cond symmetric_shear_conjugation (Computable.const 0)
    (Computable.cond g1 (two (Computable.const 2)) (two Computable.fst))
  refine e.of_eq fun x => ?_
  unfold composite_degree_bound_1
  by_cases h0 : x.1 = 0 <;> by_cases h1 : x.1 = 1 <;> simp_all

theorem computable_combined_matrix_bound {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ h_arg_6864 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h_arg_13889 : Computable₂ M₁)
    (h_arg_3806 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h_arg_9019 : Computable M₂) (h_arg_6771 : Computable h_arg_6864)
    (h_arg_10209 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₁ : degree_bound_compatible M₁ C₁) (h₂ : polynomial_threshold_condition M₂) (h₈ : uniform_matrix_estimate_on_multiples h_arg_6864 C₈)
    (hd : theta_value_rank_two_factorization) : computable_uniform_polynomial_bounds :=
  ⟨_, _, computable_binary_auxiliary_size_bound h_arg_13889 h_arg_9019 h_arg_6771, computable_matrix_parameter_bound h_arg_3806 h_arg_10209,
    number_field_matrix_comparison h₁ h₂ h₈ hd⟩

end w_arith.AbelianHeights_1

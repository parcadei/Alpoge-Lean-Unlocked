import Mathlib
import P.AffineRelationSystem_M11457

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.AnalyticFamilies.AnalyticCoordinateCharts

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F AnalyticFieldExtensions_1.AnalyticFamilies

theorem eventually_one_le_index_1 : ∀ᶠ m in IrreducibleChartCriterion, 1 ≤ m :=
  Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    (eventually_ge_atTop 1)

theorem exists_power_series_witness {α : Type} {T : ℕ → ℝ} (hT : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T) {S : analytic_index_family α} (hB : ContainsSpecialLinear_1 T S)
    {P : ℕ → α → Prop} (hP : power_series_evaluation_condition S P) : ∃ m x, x ∈ S m ∧ P m x := by
  obtain ⟨η, -, hb⟩ := hB
  obtain ⟨m, hm1, par_101⟩ := (hb.and hP).exists
  have h0 : 0 < T m ^ η := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hT.2 m)) _
  have hc : 0 < (S m).card := by exact_mod_cast h0.trans_le hm1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  exact ⟨m, x, hx, par_101 x hx⟩

theorem total_degree_variable_mul_const_le {σ : Type} (v : σ) (z : ℂ) :
    (MvPolynomial.X v * MvPolynomial.C z : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

theorem variable_total_degree_le_one {σ : Type} (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

theorem analytic_family_finite_bound : AnalyticFieldExtensions_1.AnalyticFamilies.analytic_polynomial_hypothesis_3 := by
  intro n k c c' pr a ζ l
  rcases l with e | l
  · simp only [analytic_relation_polynomials, Sum.elim_inl]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (total_degree_variable_mul_const_le _ _) (variable_total_degree_le_one _))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (total_degree_variable_mul_const_le _ _) (variable_total_degree_le_one _))
  · simp only [analytic_relation_polynomials, Sum.elim_inr]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (variable_total_degree_le_one _))
    rw [MvPolynomial.totalDegree_C]
    exact zero_le_one

theorem analytic_family_polynomial_estimate_1 : AnalyticFieldExtensions_1.AnalyticFamilies.analytic_polynomial_estimate_7 := by
  intro n k c c' pr IndependentResidueFamily a d ζ h l
  obtain ⟨-, -, h_loc_7251, coefficient_linear_map_3⟩ := h
  rcases l with e | l
  · obtain ⟨-, hm, -⟩ := h_loc_7251 e
    simp only [pow_mul_pow_mem] at hm
    simp only [analytic_relation_polynomials, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    linear_combination hm
  · simp only [analytic_relation_polynomials, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linear_combination coefficient_linear_map_3 l

theorem analytic_family_polynomial_bound_1 : AnalyticFieldExtensions_1.AnalyticFamilies.exponent_relation_of_polynomial_vanishing := by
  intro n k c c' pr IndependentResidueFamily T a d d' ζ ζ' h h' hr
  obtain ⟨⟨hG, hIm, -, -⟩, -, hn, twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩ := h
  obtain ⟨⟨-, -, hp', -⟩, hd', -, -, -⟩ := h'
  refine ⟨⟨hG, hIm, fun e => ⟨(hp' e).1, ?_, (hp' e).2.2⟩, fun l => ?_⟩, hd', hn, twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩
  · have h1 := hr (Sum.inl e)
    simp only [analytic_relation_polynomials, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C] at h1
    simp only [pow_mul_pow_mem]
    linear_combination h1
  · have h1 := hr (Sum.inr l)
    simp only [analytic_relation_polynomials, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h1
    linear_combination h1

theorem specialization_bound_mono {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ)} {T T' : ℝ} (hT : T ≤ T') {a : Fin c' → Fin k → ℤ}
    {d : analytic_index_space_1 c c' → ℤ} {ζ : complex_embedding_condition n k → ℂ} (h : analytic_exponent_relation pr IndependentResidueFamily T a d ζ) : analytic_exponent_relation pr IndependentResidueFamily T' a d ζ :=
  ⟨h.1, fun e => (h.2.1 e).trans hT, fun v => (h.2.2.1 v).trans hT, h.2.2.2.1, h.2.2.2.2⟩

def flatten_coordinates {n k : ℕ} (z : complex_embedding_condition n k → ℂ) : Fin (n + k) → ℂ := fun i => z (finSumFinEquiv.symm i)

theorem shifted_cyclic_ratio_flatten {n k : ℕ} (z : complex_embedding_condition n k → ℂ) : shifted_cyclic_ratio (flatten_coordinates z) = z := by
  funext v
  simp [shifted_cyclic_ratio, flatten_coordinates]

theorem shifted_cyclic_ratio_injective {n k : ℕ} {x y : Fin (n + k) → ℂ} (h : shifted_cyclic_ratio x = shifted_cyclic_ratio y) : x = y := by
  funext i
  have h1 := congrFun h (finSumFinEquiv.symm i)
  simpa [shifted_cyclic_ratio] using h1

theorem analytic_polynomial_of_specialization {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ} {m : ℕ}
    {p : Fin (n + k) → ℂ} (h : projective_image_local_pair_relations (projective_image_criterion_of_integer_coeffs pr IndependentResidueFamily T a) m p) : complex_embedding_relation pr IndependentResidueFamily (a m) (shifted_cyclic_ratio p) := by
  obtain ⟨d, ζ, hd, hζ, h0, eva_108, hR, hH⟩ := h
  refine ⟨d, fun s => shifted_cyclic_ratio (ζ s), hd, ?_, ?_, ?_, hR, hH⟩
  · rw [analyticAt_pi_iff]
    intro v
    have hp : AnalyticAt ℂ (fun x : Fin (n + k) → ℂ => x (finSumFinEquiv v)) (ζ 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
        (finSumFinEquiv v)).analyticAt _
    exact hp.comp hζ
  · show shifted_cyclic_ratio (ζ 0) = shifted_cyclic_ratio p
    rw [h0]
  · intro exi_115
    apply eva_108
    filter_upwards [exi_115] with s hs
    exact shifted_cyclic_ratio_injective hs

theorem analytic_family_degree_estimate : AnalyticFieldExtensions_1.AnalyticFamilies.analytic_condition_of_special_linear_exclusion := by
  intro H n k c c' pr IndependentResidueFamily ε hε
  classical
  by_contra eva_108
  have key : ∀ c0 : ℝ, ∃ T : ℝ, 1 ≤ T ∧ ∃ (a : Fin c' → Fin k → ℤ) (Adj_101 : Finset (complex_embedding_condition n k → ℂ)),
      (∀ ζ ∈ Adj_101, ∃ d : analytic_index_space_1 c c' → ℤ, analytic_exponent_relation pr IndependentResidueFamily T a d ζ) ∧ c0 * T ^ ε < (Adj_101.card : ℝ) ∧
      ∀ p ∈ Adj_101, ¬ complex_embedding_relation pr IndependentResidueFamily a p := by
    intro c0
    by_contra h'
    apply eva_108
    refine ⟨c0, fun T hT a Adj_101 h_mem_2392 hc => ?_⟩
    by_contra h''
    exact h' ⟨T, hT, a, Adj_101, h_mem_2392, hc, fun p hp hA => h'' ⟨p, hp, hA⟩⟩
  choose T pol_110 a Adj_101 h_mem_2392 hc hA using fun m : ℕ => key (m : ℝ)
  choose G hG using h_mem_2392
  let T' : ℕ → ℝ := fun m => max (T m) m
  let S : UltrafilterSpecialization (n + k) 0 := fun m => (Adj_101 m).image (fun z => (flatten_coordinates z, (0 : Fin 0 → ℂ)))
  let g : ℕ → X (n + k) 0 → analytic_index_space_1 c c' → ℤ :=
    fun m x => if h : shifted_cyclic_ratio x.1 ∈ Adj_101 m then G m (shifted_cyclic_ratio x.1) h else 0
  refine H n k c c' pr IndependentResidueFamily T' a S g ?_ ?_ ?_
  · refine ⟨?_, fun m => le_trans (pol_110 m) (le_max_left _ _)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) IrreducibleChartCriterion atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
    have hx1 : shifted_cyclic_ratio x.1 ∈ Adj_101 m := by
      rw [← hzx, shifted_cyclic_ratio_flatten]
      exact hz
    have hg : g m x = G m (shifted_cyclic_ratio x.1) hx1 := dif_pos hx1
    refine ⟨?_, ?_⟩
    · show analytic_exponent_relation pr IndependentResidueFamily (T' m) (a m) (g m x) (shifted_cyclic_ratio x.1)
      rw [hg]
      exact specialization_bound_mono (le_max_left _ _) (hG m _ hx1)
    · intro h_loc_16116
      exact hA m _ hx1 (analytic_polynomial_of_specialization h_loc_16116)
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [eventually_one_le_index_1] with m hm
    have hcard : (S m).card = (Adj_101 m).card := by
      refine Finset.card_image_of_injective _ (fun z w hzw => ?_)
      have h1 := congrArg (fun x : X (n + k) 0 => shifted_cyclic_ratio x.1) hzw
      simpa [shifted_cyclic_ratio_flatten] using h1
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h_loc_17865 : 1 ≤ T m ^ ε := Real.one_le_rpow (pol_110 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) h_loc_17865
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (pol_110 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

theorem log_sq_le_rpow_2 (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (4 / η ^ 2) * x ^ η := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div (by linarith) (by linarith)
  have h2 : (x ^ (η / 2)) ^ 2 = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have complex_coordinates : η ≠ 0 := hη.ne'
  calc Real.log x ^ 2 ≤ (x ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (4 / η ^ 2) * (x ^ (η / 2)) ^ 2 := by
      field_simp
      ring
    _ = _ := by rw [h2]

def coordinate_color {N : ℕ} (T : ℕ → ℝ) (m : ℕ) (x : X N 0) (j : Fin N) : Fin 3 :=
  if RationalMatrixFamilyBounds T m < (x.1 j).im then 0 else if (x.1 j).im < -RationalMatrixFamilyBounds T m then 1 else 2

theorem rational_matrix_bound_nonneg (T : ℕ → ℝ) (m : ℕ) : 0 ≤ RationalMatrixFamilyBounds T m := by
  unfold RationalMatrixFamilyBounds
  positivity

theorem analytic_family_elimination_bound : AnalyticFieldExtensions_1.AnalyticFamilies.analytic_polynomial_extension_8 := by
  intro hP n k c c' pr IndependentResidueFamily T a S g hT h_loc_20917 contains_special_linear_2 hMax
  classical
  let F : (Fin (n + k) → Fin 3) → UltrafilterSpecialization (n + k) 0 :=
    fun P m => (S m).filter (fun x => coordinate_color T m x = P)
  obtain ⟨P, S', hs, hb, hsF⟩ := hP (X (n + k) 0) T hT.1 S (Fin (n + k) → Fin 3) F contains_special_linear_2
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, coordinate_color T m x = P := fun m x hx =>
    (Finset.mem_filter.mp (hsF m hx)).2
  let σ : Fin (n + k) → ℝ := fun j => if P j = 1 then -1 else 1
  refine ⟨S', σ, hs, hb, ?_, ?_, ?_⟩
  · intro j
    by_cases h : P j = 1
    · right
      simp [σ, h]
    · left
      simp [σ, h]
  · intro i
    show (if P (Fin.castAdd k i) = 1 then (-1 : ℝ) else 1) = 1
    rw [if_neg]
    intro hPi
    obtain ⟨m, x, hx, h_loc_15028⟩ := exists_power_series_witness hT hb (power_series_condition_restrict h_loc_20917 hs)
    have hIm : 1 / 2 ≤ (x.1 (Fin.castAdd k i)).im := by
      have h1 := h_loc_15028.1.2.2.2.2 i
      simpa [shifted_cyclic_ratio] using h1
    have hp1 : coordinate_color T m x (Fin.castAdd k i) = 1 := by rw [hpat m x hx]; exact hPi
    unfold coordinate_color at hp1
    have hL := rational_matrix_bound_nonneg T m
    split_ifs at hp1 with h1 h2
    · exact absurd hp1 (by decide)
    · linarith
    · exact absurd hp1 (by decide)
  · intro j hj
    have h_mem_2233 : P j = 2 → False := by
      intro h2
      apply hj
      rw [← hMax S' hs hb]
      show _ ∈ AnalyticFieldExtensions_1.GL.rational_specialization_set T S'
      intro η hη
      refine ⟨4 / η ^ 2, Filter.Eventually.of_forall fun m' => ⟨0, fun y hy => ?_⟩⟩
      have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
          (y.1 j).im := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb'
          simp [Pi.single_eq_of_ne hb']
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      have hy2 : coordinate_color T m' y j = 2 := by rw [hpat m' y hy]; exact h2
      unfold coordinate_color at hy2
      have hb2 : |(y.1 j).im| ≤ RationalMatrixFamilyBounds T m' := by
        split_ifs at hy2 with h1 h2'
        · exact absurd hy2 (by decide)
        · exact absurd hy2 (by decide)
        · rw [abs_le]
          constructor <;> linarith
      rw [hsum, sub_zero]
      exact hb2.trans (log_sq_le_rpow_2 η hη (T m') (hT.2 m'))
    refine Filter.Eventually.of_forall fun m x hx => ?_
    have hpj : coordinate_color T m x j = P j := congrFun (hpat m x hx) j
    unfold coordinate_color at hpj
    split_ifs at hpj with h1 h2
    · have hσ : σ j = 1 := by simp [σ, ← hpj]
      show RationalMatrixFamilyBounds T m < σ j * (x.1 j).im
      rw [hσ, one_mul]
      exact h1
    · have hσ : σ j = -1 := by simp [σ, ← hpj]
      show RationalMatrixFamilyBounds T m < σ j * (x.1 j).im
      rw [hσ]
      linarith
    · exact (h_mem_2233 hpj.symm).elim

section filtered_span_condition

variable {N ℓ : ℕ} {T : ℕ → ℝ} {S : UltrafilterSpecialization N ℓ}

theorem specialization_growth_congr {f g : ℕ → X N ℓ → ℂ} (h : specialization_growth_condition_2 T S f) (e : f = g) : specialization_growth_condition_2 T S g := e ▸ h

theorem specialization_growth_one (h_loc_7839 : specialization_growth_one_and_coordinates) (hT : Tendsto T IrreducibleChartCriterion atTop) : specialization_growth_condition_2 T S (fun _ _ => (1 : ℂ)) :=
  (h_loc_7839 N ℓ T hT S).1

theorem specialization_growth_coordinate (h_loc_7839 : specialization_growth_one_and_coordinates) (hT : Tendsto T IrreducibleChartCriterion atTop) (i : Fin N) :
    specialization_growth_condition_2 T S (fun _ x => x.1 i) :=
  (h_loc_7839 N ℓ T hT S).2 i

theorem specialization_growth_mul_const (h_loc_23523 : analytic_polynomial_condition_6) (hT : Tendsto T IrreducibleChartCriterion atTop) (a : ℕ → ℂ) {f : ℕ → X N ℓ → ℂ}
    (hf : specialization_growth_condition_2 T S f) : specialization_growth_condition_2 T S (fun m x => a m * f m x) := h_loc_23523 N ℓ T hT S a f hf

theorem specialization_growth_const_1 (h_loc_23523 : analytic_polynomial_condition_6) (h_loc_7839 : specialization_growth_one_and_coordinates) (hT : Tendsto T IrreducibleChartCriterion atTop) (a : ℕ → ℂ) :
    specialization_growth_condition_2 T S (fun m _ => a m) :=
  specialization_growth_congr (specialization_growth_mul_const h_loc_23523 hT a (specialization_growth_one h_loc_7839 hT)) (by funext m x; simp)

theorem specialization_growth_add (h_le_8729 : analytic_polynomial_bound_2) (hT : Tendsto T IrreducibleChartCriterion atTop) {f g : ℕ → X N ℓ → ℂ} (hf : specialization_growth_condition_2 T S f)
    (hg : specialization_growth_condition_2 T S g) : specialization_growth_condition_2 T S (fun m x => f m x + g m x) := h_le_8729 N ℓ T hT S f g hf hg

theorem specialization_growth_mul (h1b : analytic_polynomial_bound_1) (hT : Tendsto T IrreducibleChartCriterion atTop) {f g : ℕ → X N ℓ → ℂ} (hf : specialization_growth_condition_2 T S f)
    (hg : specialization_growth_condition_2 T S g) : specialization_growth_condition_2 T S (fun m x => f m x * g m x) := h1b N ℓ T hT S f g hf hg

theorem specialization_growth_sub (h_le_8729 : analytic_polynomial_bound_2) (h_loc_23523 : analytic_polynomial_condition_6) (hT : Tendsto T IrreducibleChartCriterion atTop) {f g : ℕ → X N ℓ → ℂ}
    (hf : specialization_growth_condition_2 T S f) (hg : specialization_growth_condition_2 T S g) : specialization_growth_condition_2 T S (fun m x => f m x - g m x) :=
  specialization_growth_congr (specialization_growth_add h_le_8729 hT hf (specialization_growth_mul_const h_loc_23523 hT (fun _ => -1) hg)) (by funext m x; ring)

theorem specialization_growth_finset_sum_1 (h_le_8729 : analytic_polynomial_bound_2) (h_loc_23523 : analytic_polynomial_condition_6) (h_loc_7839 : specialization_growth_one_and_coordinates) (hT : Tendsto T IrreducibleChartCriterion atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, specialization_growth_condition_2 T S (f i)) :
    specialization_growth_condition_2 T S (fun m x => ∑ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact specialization_growth_congr (specialization_growth_const_1 h_loc_23523 h_loc_7839 hT (fun _ => 0)) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact specialization_growth_congr (specialization_growth_add h_le_8729 hT h1 h2) (by funext m x; rw [Finset.sum_insert ha])

theorem specialization_growth_prod (h1b : analytic_polynomial_bound_1) (h_loc_7839 : specialization_growth_one_and_coordinates) (hT : Tendsto T IrreducibleChartCriterion atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, specialization_growth_condition_2 T S (f i)) :
    specialization_growth_condition_2 T S (fun m x => ∏ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact specialization_growth_congr (specialization_growth_one h_loc_7839 hT) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact specialization_growth_congr (specialization_growth_mul h1b hT h1 h2) (by funext m x; rw [Finset.prod_insert ha])

theorem specialization_growth_pow (h1b : analytic_polynomial_bound_1) (h_loc_7839 : specialization_growth_one_and_coordinates) (hT : Tendsto T IrreducibleChartCriterion atTop) {f : ℕ → X N ℓ → ℂ}
    (hf : specialization_growth_condition_2 T S f) (k : ℕ) : specialization_growth_condition_2 T S (fun m x => f m x ^ k) := by
  induction k with
  | zero => exact specialization_growth_congr (specialization_growth_one h_loc_7839 hT) (by funext m x; simp)
  | succ k ih => exact specialization_growth_congr (specialization_growth_mul h1b hT ih hf) (by funext m x; ring)

theorem specialization_growth_polynomial (h_le_8729 : analytic_polynomial_bound_2) (h1b : analytic_polynomial_bound_1) (h_loc_23523 : analytic_polynomial_condition_6) (h_loc_7839 : specialization_growth_one_and_coordinates)
    (hT : Tendsto T IrreducibleChartCriterion atTop) {K : Type} [Fintype K] (a : K → ℕ → X N ℓ → ℂ)
    (ha : ∀ k, specialization_growth_condition_2 T S (a k)) (Q : ℕ → MvPolynomial K ℂ) (δ : ℕ)
    (hQ : ∀ m, (Q m).totalDegree ≤ δ) :
    specialization_growth_condition_2 T S (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) := by
  classical
  let A : Finset (K →₀ ℕ) := Finset.univ.image
    (fun α : K → Fin (δ + 1) => Finsupp.equivFunOnFinite.symm (fun k => (α k : ℕ)))
  have hsub : ∀ m, (Q m).support ⊆ A := by
    intro m d hd
    have h1 := MvPolynomial.le_totalDegree hd
    have hk : ∀ k, d k ≤ δ := by
      intro k
      by_cases hk : k ∈ d.support
      · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
          _ = d.sum (fun _ e => e) := rfl
          _ ≤ δ := h1.trans (hQ m)
      · rw [Finsupp.notMem_support_iff.mp hk]
        exact Nat.zero_le _
    refine Finset.mem_image.mpr ⟨fun k => ⟨d k, Nat.lt_succ_of_le (hk k)⟩, Finset.mem_univ _, ?_⟩
    ext k
    simp
  have e : (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) =
      fun m x => ∑ d ∈ A, (Q m).coeff d * ∏ k, a k m x ^ d k := by
    funext m x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (hsub m) ?_
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [e]
  refine specialization_growth_finset_sum_1 h_le_8729 h_loc_23523 h_loc_7839 hT A _ fun d _ => ?_
  exact specialization_growth_mul_const h_loc_23523 hT (fun m => (Q m).coeff d)
    (specialization_growth_prod h1b h_loc_7839 hT Finset.univ _ fun k _ => specialization_growth_pow h1b h_loc_7839 hT (ha k) (d k))

theorem growth_scaled_linear_exponential (hT : ∀ m, 0 < T m) (A : ℕ → ℂ) (hA : ∀ m, A m ≠ 0)
    (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) : specialization_growth_condition_2 T S (fun m x => A m * eval_product_coeff_relation (L x.1)) := by
  let π : HomogeneousEliminationData ℓ := {
    r := 0
    p := 0
    lam := fun _ => 0
    c := fun _ => 0
    κ := fun j => Fin.elim0 j
    map_c_four_cube_ne_c_six_sq := fun _ j => Fin.elim0 j
    tendsto_lambda_at_top := tendsto_const_nhds }
  refine ⟨π, fun w => eval_product_coeff_relation (L w.2.2), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h0 : ‖π.exists_fixed_tripotent_of_idempotent m x.2‖ = 0 := by
      rw [norm_eq_zero]
      funext j
      exact Fin.elim0 j
    show ‖π.exists_fixed_tripotent_of_idempotent m x.2‖ ≤ T m ^ (-C)
    rw [h0]
    exact Real.rpow_nonneg (hT m).le _
  · have han : AnalyticAt ℂ (fun w : π.W N => eval_product_coeff_relation (L w.2.2)) 0 := by
      show AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) 0
      have hL : AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) => L w.2.2) 0 :=
        ((LinearMap.toContinuousLinearMap L).comp
          ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
            (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) ((Fin 0 → ℂ) × (Fin N → ℂ))))).analyticAt 0
      exact (analyticAt_const.mul hL).cexp'
    refine ⟨han, A, hA, Filter.Eventually.of_forall fun m x _ => ?_⟩
    exact Filter.Eventually.of_forall fun y => rfl

end filtered_span_condition

def complex_analytic_transform : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (ModularForm.E₄ : UpperHalfPlane → ℂ)

def analytic_factor : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : UpperHalfPlane → ℂ)

theorem analytic_on_nhd_eisenstein_series : AnalyticOnNhd ℂ complex_analytic_transform (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem analytic_on_nhd_discriminant : AnalyticOnNhd ℂ analytic_factor (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem q_param_one_eq (w : ℂ) : Function.Periodic.qParam 1 w = eval_product_coeff_relation w := by
  simp [Function.Periodic.qParam, eval_product_coeff_relation]

theorem eisenstein_series_at_nome (τ : UpperHalfPlane) : complex_analytic_transform (eval_product_coeff_relation τ) = ModularForm.E₄ τ := by
  rw [← q_param_one_eq]
  exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ one_mem_strictPeriods_SL
    one_ne_zero

theorem discriminant_q_expansion (τ : UpperHalfPlane) : analytic_factor (eval_product_coeff_relation τ) = ModularForm.discriminant τ := by
  rw [← q_param_one_eq]
  exact SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
    one_ne_zero

theorem norm_nome (w : ℂ) : ‖eval_product_coeff_relation w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  rw [eval_product_coeff_relation, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_nome_le_half (w : ℂ) (hw : 1 / 2 ≤ w.im) : ‖eval_product_coeff_relation w‖ ≤ 1 / 2 := by
  rw [norm_nome]
  have hp := Real.pi_gt_three
  have h1 : -(2 * Real.pi * w.im) ≤ -1 := by nlinarith
  have h2 : Real.exp (-(2 * Real.pi * w.im)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
  have h3 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (-1) := Real.exp_pos _
  nlinarith

theorem q_parameter_add (a b : ℂ) : eval_product_coeff_relation (a + b) = eval_product_coeff_relation a * eval_product_coeff_relation b := by
  unfold eval_product_coeff_relation
  rw [mul_add, Complex.exp_add]

theorem q_parameter_ne_zero (w : ℂ) : eval_product_coeff_relation w ≠ 0 := Complex.exp_ne_zero _

section h_arg_12661

variable {n s' ℓ : ℕ} (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
  (κ' : Fin n → Fin ℓ → ℚ)

theorem paired_matrix_sum_eq_identity
    (h_mem_1416 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (j l : Fin n) :
    ∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l = if l = j then 1 else 0 := by
  have := congrFun (h_mem_1416 j) l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this, Pi.single_apply]

theorem coordinate_reconstruction_sum
    (h_mem_1416 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (z : Fin n → ℂ) (j : Fin n) :
    ∑ i, (κ j i : ℂ) * ∑ l, (μ i l : ℂ) * z l + ∑ i, (κ' j i : ℂ) * ∑ l, (μ' i l : ℂ) * z l =
      z j := by
  have h1 : ∀ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) =
      if l = j then 1 else 0 := by
    intro l
    rw [paired_matrix_sum_eq_identity μ μ' κ κ' h_mem_1416 j l]
    split_ifs <;> simp
  have h2 : z j = ∑ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) * z l := by
    simp_rw [h1]
    simp
  rw [h2]
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem vector_eq_sum_basis_components
    (h_mem_1416 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (v : Fin n → ℚ) :
    v = ∑ k, (∑ j, v j * κ j k) • μ k + ∑ k, (∑ j, v j * κ' j k) • μ' k := by
  funext l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  have h : v l = ∑ j, v j * (∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l) := by
    simp_rw [paired_matrix_sum_eq_identity μ μ' κ κ' h_mem_1416]
    simp
  rw [h]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem coordinate_comparison_of_complement (Λ : Submodule ℚ (Fin n → ℚ))
    (hli : LinearIndependent ℚ μ) (commuting_matrix_polynomial_relation : Submodule.span ℚ (Set.range μ) = Λ)
    (h_mem_1416 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (hcomp : ∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) (i : Fin ℓ) :
    (∀ k, ∑ j, μ' i j * κ j k = 0) ∧ (∀ k, ∑ j, μ' i j * κ' j k = if k = i then 1 else 0) := by
  classical
  have wed_100 := vector_eq_sum_basis_components μ μ' κ κ' h_mem_1416 (μ' i)
  set A : Fin s' → ℚ := fun k => ∑ j, μ' i j * κ j k with hA
  set B : Fin ℓ → ℚ := fun k => ∑ j, μ' i j * κ' j k with hB
  have hmem : (∑ k, (B k - if k = i then 1 else 0) • μ' k) ∈ Λ := by
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := wed_100
    have e : (∑ k, (B k - if k = i then 1 else 0) • μ' k) = -(∑ k, A k • μ k) := by
      have e2 : (∑ k, (if k = i then (1 : ℚ) else 0) • μ' k) = μ' i := by
        simp [ite_smul]
      simp only [sub_smul, Finset.sum_sub_distrib, e2]
      rw [hv']
      abel
    rw [e, ← commuting_matrix_polynomial_relation]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hB0 := hcomp _ hmem
  have h_le_3745 : ∀ k, B k = if k = i then 1 else 0 := by
    intro k
    have := congrFun hB0 k
    simp only [Pi.zero_apply] at this
    linarith
  refine ⟨?_, h_le_3745⟩
  have h_ne_zero_861 : ∑ k, A k • μ k = 0 := by
    have e2 : (∑ k, B k • μ' k) = μ' i := by
      simp_rw [h_le_3745]
      simp [ite_smul]
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := wed_100
    rw [e2] at hv'
    have h3 : ∑ k, A k • μ k + μ' i = 0 + μ' i := by
      rw [zero_add]
      exact hv'.symm
    exact add_right_cancel h3
  exact fun k => (Fintype.linearIndependent_iff.mp hli) A h_ne_zero_861 k

end h_arg_12661

theorem support_exponent_le_total_degree_2 {K : Type} {F : MvPolynomial K ℂ} {d : K →₀ ℕ} (hd : d ∈ F.support)
    (k : K) : d k ≤ F.totalDegree := by
  have h1 := MvPolynomial.le_totalDegree hd
  by_cases hk : k ∈ d.support
  · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
      _ = d.sum (fun _ e => e) := rfl
      _ ≤ F.totalDegree := h1
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem rational_matrix_mul_vec_assoc {n r : ℕ} (a : Fin n → ℚ) (b : Fin n → Fin r → ℚ) (v : Fin r → ℂ) :
    ∑ j, ((a j : ℚ) : ℂ) * ∑ k, ((b j k : ℚ) : ℂ) * v k =
      ∑ k, ((∑ j, a j * b j k : ℚ) : ℂ) * v k := by
  simp only [Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem norm_rat_cast_complex (q : ℚ) : ‖((q : ℚ) : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem norm_rational_dot_product_le {r : ℕ} (a : Fin r → ℚ) (v : Fin r → ℂ) :
    ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by
  calc ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ ∑ i, ‖((a i : ℚ) : ℂ) * v i‖ := norm_sum_le _ _
    _ = ∑ i, |((a i : ℚ) : ℝ)| * ‖v i‖ := by simp only [norm_mul, norm_rat_cast_complex]
    _ ≤ ∑ i, |((a i : ℚ) : ℝ)| * ‖v‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by rw [Finset.sum_mul]

theorem row_sum_abs_le_total {n r : ℕ} (a : Fin n → Fin r → ℚ) (j : Fin n) :
    ∑ l, |((a j l : ℚ) : ℝ)| ≤ ∑ j', ∑ l', |((a j' l' : ℚ) : ℝ)| :=
  Finset.single_le_sum (f := fun j' => ∑ l', |((a j' l' : ℚ) : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

abbrev analytic_parameter_index (c c' s' ℓ : ℕ) : Type := analytic_index_space_1 c c' ⊕ Fin s' ⊕ Fin ℓ

def normalized_section_coefficient {n k c c' s' ℓ : ℕ} (T : ℕ → ℝ) (g : ℕ → X (n + k) 0 → analytic_index_space_1 c c' → ℤ)
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ) :
    analytic_parameter_index c c' s' ℓ → ℕ → X (n + k) 0 → ℂ
  | Sum.inl e, m, x => ((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j
  | Sum.inr (Sum.inr l), m, x => (∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j) / ((T m : ℝ) : ℂ)

abbrev differential_polynomial_index {n k : ℕ} (c c' : ℕ) (IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ)) : Type :=
  analytic_index_space_1 c c' ⊕ {F // F ∈ IndependentResidueFamily} ⊕ Fin c ⊕ Fin c'

structure ConvexCoordinateChart (n k c c' : ℕ) where
  pr : Fin c → Fin n × Fin n
  IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ)
  T : ℕ → ℝ
  a : ℕ → Fin c' → Fin k → ℤ
  g : ℕ → X (n + k) 0 → analytic_index_space_1 c c' → ℤ
  sq : Fin (n + k) → ℚ
  s' : ℕ
  ℓ : ℕ
  μ : Fin s' → Fin (n + k) → ℚ
  μ' : Fin ℓ → Fin (n + k) → ℚ
  κ : Fin (n + k) → Fin s' → ℚ
  κ' : Fin (n + k) → Fin ℓ → ℚ
  x0 : ℕ → X (n + k) 0
  Pm : analytic_index_space_1 c c' → ℕ → MvPolynomial (analytic_index_space_1 c c') ℂ

namespace ConvexCoordinateChart

variable {n k c c' : ℕ} (cd : ConvexCoordinateChart n k c c')

def GeometricallyPrimeLinearPresentation : ℕ := Fintype.card (analytic_parameter_index c c' cd.s' cd.ℓ)

def variable_degree_and_coeff_le : analytic_parameter_index c c' cd.s' cd.ℓ ≃ Fin cd.GeometricallyPrimeLinearPresentation := Fintype.equivFin _

def normalized_coordinate_ratio : analytic_parameter_index c c' cd.s' cd.ℓ → ℕ → X (n + k) 0 → ℂ := normalized_section_coefficient cd.T cd.g cd.μ cd.μ'

def scaled_matrix_product_expansion (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (p : analytic_parameter_index c c' cd.s' cd.ℓ) : ℂ := y.1 (cd.variable_degree_and_coeff_le p)

def analytic_coordinate_value_1 (m : ℕ) (x : X (n + k) 0) (p : analytic_parameter_index c c' cd.s' cd.ℓ) : ℂ :=
  cd.normalized_coordinate_ratio p m x - cd.normalized_coordinate_ratio p m (cd.x0 m)

def phase_pair_condition (x : X (n + k) 0) : Fin cd.ℓ → ℂ := fun l => ∑ j, ((cd.μ' l j : ℚ) : ℂ) * x.1 j

def exists_map_of_aeval_eq_zero_iff (m : ℕ) (x : X (n + k) 0) : X cd.GeometricallyPrimeLinearPresentation cd.ℓ :=
  (fun q => cd.analytic_coordinate_value_1 m x (cd.variable_degree_and_coeff_le.symm q), cd.phase_pair_condition x)

def symmetric_shear_conjugation (m : ℕ) (e : analytic_index_space_1 c c') : ℤ := cd.g m (cd.x0 m) e

def analytic_section_coefficient (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (e : analytic_index_space_1 c c') : ℂ :=
  ((cd.symmetric_shear_conjugation m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * cd.scaled_matrix_product_expansion y (Sum.inl e)

def eq_zero_of_pairing_vanishes (m : ℕ) : Fin (n + k) → ℂ := (cd.x0 m).1

def relation_term_value (m : ℕ) (i : Fin cd.s') : ℂ := ∑ j, ((cd.μ i j : ℚ) : ℂ) * cd.eq_zero_of_pairing_vanishes m j

def inverse_matrix_relations (m : ℕ) : Fin cd.ℓ → ℂ := cd.phase_pair_condition (cd.x0 m)

def complex_sequence_coord (m : ℕ) (j : Fin (n + k)) : ℂ := ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.relation_term_value m i

def coordinate_linear_functional (j : Fin (n + k)) : (Fin cd.GeometricallyPrimeLinearPresentation → ℂ) →ₗ[ℂ] ℂ where
  toFun t := ∑ i, ((cd.κ j i : ℚ) : ℂ) * t (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inl i)))
  map_add' t t' := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a t := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def homogeneous_frobenius_lift (j : Fin (n + k)) : X cd.GeometricallyPrimeLinearPresentation cd.ℓ →ₗ[ℂ] ℂ where
  toFun y := cd.coordinate_linear_functional j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i
  map_add' y y' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

def zeta (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) : Fin (n + k) → ℂ := fun j => cd.complex_sequence_coord m j + cd.homogeneous_frobenius_lift j y

def residue_subspace_element : X cd.GeometricallyPrimeLinearPresentation cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ) := LinearMap.pi fun j => cd.homogeneous_frobenius_lift j

def presentation_coordinate (m : ℕ) (t : Fin cd.GeometricallyPrimeLinearPresentation → ℂ) (j : Fin (n + k)) : ℂ :=
  cd.complex_sequence_coord m j + cd.coordinate_linear_functional j t + ∑ i, ((cd.κ' j i : ℚ) : ℂ) *
    (cd.inverse_matrix_relations m i + ((cd.T m : ℝ) : ℂ) * t (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr i))))

def coefficient_linear_map_3 (m : ℕ) : X cd.GeometricallyPrimeLinearPresentation cd.ℓ →ₗ[ℂ] (Fin cd.ℓ → ℂ) where
  toFun y := fun l => y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr l)))
  map_add' y y' := by
    funext l
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' a y := by
    funext l
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def integral_matrix_cast_eq (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (i : Fin n) : ℂ := eval_product_coeff_relation (cd.zeta m y (Fin.castAdd k i))

def level_operator_lattice_pairs (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (j : Fin k) : ℂ :=
  eval_product_coeff_relation (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j))

def factorial_mem_prime_of_log_norm_bound (D : ℕ) (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) : complex_embedding_condition n k → ℕ → ℂ
  | Sum.inl i, e => (complex_analytic_transform (cd.integral_matrix_cast_eq m y i) ^ 3) ^ e * analytic_factor (cd.integral_matrix_cast_eq m y i) ^ (D - e)
  | Sum.inr j, e => cd.level_operator_lattice_pairs m y j ^ (if cd.sq (Fin.natAdd n j) = 1 then e else D - e)

def encard_ge_of_short_vector (D : ℕ) (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) : complex_embedding_condition n k → ℂ
  | Sum.inl i => analytic_factor (cd.integral_matrix_cast_eq m y i) ^ D
  | Sum.inr j => if cd.sq (Fin.natAdd n j) = 1 then 1 else cd.level_operator_lattice_pairs m y j ^ D

def complex_embedding_value (F : MvPolynomial (complex_embedding_condition n k) ℂ) (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) : ℂ :=
  ∑ d ∈ F.support, F.coeff d * ∏ v, cd.factorial_mem_prime_of_log_norm_bound F.totalDegree m y v (d v)

def evaluate_relation_family : differential_polynomial_index c c' cd.IndependentResidueFamily → ℕ → X cd.GeometricallyPrimeLinearPresentation cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.analytic_section_coefficient m y) (cd.Pm e m)
  | Sum.inr (Sum.inl F), m, y => cd.complex_embedding_value F.1 m y
  | Sum.inr (Sum.inr (Sum.inl e)), m, y =>
      cd.analytic_section_coefficient m y (Sum.inl (e, 0, 0)) * cd.presentation_coordinate m y.1 (Fin.castAdd k (cd.pr e).1) +
        cd.analytic_section_coefficient m y (Sum.inl (e, 0, 1)) - cd.presentation_coordinate m y.1 (Fin.castAdd k (cd.pr e).2) *
          (cd.analytic_section_coefficient m y (Sum.inl (e, 1, 0)) * cd.presentation_coordinate m y.1 (Fin.castAdd k (cd.pr e).1) +
            cd.analytic_section_coefficient m y (Sum.inl (e, 1, 1)))
  | Sum.inr (Sum.inr (Sum.inr l)), m, y =>
      ∑ j, ((cd.a m l j : ℤ) : ℂ) * cd.presentation_coordinate m y.1 (Fin.natAdd n j) - cd.analytic_section_coefficient m y (Sum.inr l)

def DifferentialGeneratingSystem : EmbeddingParameters (projective_image_criterion_of_integer_coeffs cd.pr cd.IndependentResidueFamily cd.T cd.a) where
  GeometricallyPrimeLinearPresentation := cd.GeometricallyPrimeLinearPresentation
  ℓ := cd.ℓ
  order_1 := cd.ℓ
  nonarchimedean_sum_le_one_mul := Fintype.card (differential_polynomial_index c c' cd.IndependentResidueFamily)
  emb := cd.exists_map_of_aeval_eq_zero_iff
  quartic_coordinate := cd.analytic_section_coefficient
  zeta := cd.zeta
  f := fun q => cd.evaluate_relation_family ((Fintype.equivFin (differential_polynomial_index c c' cd.IndependentResidueFamily)).symm q)
  h := cd.coefficient_linear_map_3
  eg := fun e => cd.variable_degree_and_coeff_le (Sum.inl e)
  symmetric_shear_conjugation := cd.symmetric_shear_conjugation
  ThetaOrbitSeparation := cd.μ'

theorem scaled_initial_term_expansion (m : ℕ) (x : X (n + k) 0) (p : analytic_parameter_index c c' cd.s' cd.ℓ) :
    cd.scaled_matrix_product_expansion (cd.exists_map_of_aeval_eq_zero_iff m x) p = cd.analytic_coordinate_value_1 m x p := by
  simp [scaled_matrix_product_expansion, exists_map_of_aeval_eq_zero_iff]

theorem cast_scale_ne_zero (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
  have := hT m
  exact_mod_cast (show cd.T m ≠ 0 by linarith)

theorem analytic_section_coefficient_initial (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.analytic_section_coefficient m (cd.exists_map_of_aeval_eq_zero_iff m x) = nat_matrix_cast (cd.g m x) := by
  funext e
  have adj_101 := cd.cast_scale_ne_zero hT m
  simp only [analytic_section_coefficient, scaled_initial_term_expansion, analytic_coordinate_value_1, normalized_coordinate_ratio, normalized_section_coefficient, symmetric_shear_conjugation, nat_matrix_cast]
  field_simp
  ring

theorem initial_term_first_coordinates (m : ℕ) (x : X (n + k) 0) (i : Fin cd.s') :
    cd.relation_term_value m i + cd.scaled_matrix_product_expansion (cd.exists_map_of_aeval_eq_zero_iff m x) (Sum.inr (Sum.inl i)) = ∑ l, ((cd.μ i l : ℚ) : ℂ) * x.1 l := by
  rw [scaled_initial_term_expansion]
  simp only [analytic_coordinate_value_1, normalized_coordinate_ratio, normalized_section_coefficient, relation_term_value, eq_zero_of_pairing_vanishes]
  ring

theorem initial_term_second_coordinates (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) (l : Fin cd.ℓ) :
    cd.inverse_matrix_relations m l + ((cd.T m : ℝ) : ℂ) * cd.scaled_matrix_product_expansion (cd.exists_map_of_aeval_eq_zero_iff m x) (Sum.inr (Sum.inr l)) = cd.phase_pair_condition x l := by
  have adj_101 := cd.cast_scale_ne_zero hT m
  rw [scaled_initial_term_expansion]
  simp only [analytic_coordinate_value_1, normalized_coordinate_ratio, normalized_section_coefficient, inverse_matrix_relations, phase_pair_condition]
  field_simp
  ring

theorem coordinate_reconstruction_3 (j : Fin (n + k)) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) :
    cd.homogeneous_frobenius_lift j y = ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.scaled_matrix_product_expansion y (Sum.inr (Sum.inl i)) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl

theorem sequence_coordinate_expansion (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = cd.complex_sequence_coord m j + cd.coordinate_linear_functional j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  simp only [zeta, homogeneous_frobenius_lift, LinearMap.coe_mk, AddHom.coe_mk, add_assoc]

theorem scaled_coordinate_expansion (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = ∑ i, ((cd.κ j i : ℚ) : ℂ) * (cd.relation_term_value m i + cd.scaled_matrix_product_expansion y (Sum.inr (Sum.inl i))) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta, coordinate_reconstruction_3, complex_sequence_coord]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem zeta_eq_sequence_add_residue (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) : cd.zeta m y = cd.complex_sequence_coord m + cd.residue_subspace_element y := by
  funext j
  simp [zeta, residue_subspace_element]

theorem zeta_initial_term
    (h_mem_1416 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (x : X (n + k) 0) : cd.zeta m (cd.exists_map_of_aeval_eq_zero_iff m x) = x.1 := by
  funext j
  rw [scaled_coordinate_expansion]
  simp_rw [cd.initial_term_first_coordinates m x]
  exact coordinate_reconstruction_sum cd.μ cd.μ' cd.κ cd.κ' h_mem_1416 x.1 j

theorem coefficient_linear_map_initial (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.coefficient_linear_map_3 m (cd.exists_map_of_aeval_eq_zero_iff m x) = cd.inverse_matrix_relations m := by
  funext l
  have h1 := cd.initial_term_second_coordinates hT m x l
  simp only [scaled_matrix_product_expansion] at h1
  show cd.phase_pair_condition x l - ((cd.T m : ℝ) : ℂ) * (cd.exists_map_of_aeval_eq_zero_iff m x).1 (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr l))) = cd.inverse_matrix_relations m l
  linear_combination -h1

theorem analytic_coordinate_decomposition (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (hh : cd.coefficient_linear_map_3 m y = cd.inverse_matrix_relations m) :
    cd.presentation_coordinate m y.1 = cd.zeta m y := by
  funext j
  have e : ∀ i, y.2 i = cd.inverse_matrix_relations m i + ((cd.T m : ℝ) : ℂ) * y.1 (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr i))) := by
    intro i
    have h1 := congrFun hh i
    change y.2 i - ((cd.T m : ℝ) : ℂ) * y.1 (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr i))) = cd.inverse_matrix_relations m i at h1
    linear_combination h1
  rw [sequence_coordinate_expansion]
  simp only [presentation_coordinate, e]

theorem shifted_cyclic_ratio_inl (x : Fin (n + k) → ℂ) (i : Fin n) : shifted_cyclic_ratio x (Sum.inl i) = x (Fin.castAdd k i) := by
  simp [shifted_cyclic_ratio]

theorem shifted_cyclic_ratio_inr (x : Fin (n + k) → ℂ) (j : Fin k) : shifted_cyclic_ratio x (Sum.inr j) = x (Fin.natAdd n j) := by
  simp [shifted_cyclic_ratio]

theorem eval_doubled_coordinates (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (F : MvPolynomial (complex_embedding_condition n k) ℂ)
    (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im) :
    cd.complex_embedding_value F m y = MvPolynomial.eval (bounded_doubled_coordinates (shifted_cyclic_ratio (cd.zeta m y))) F *
      ∏ v, cd.encard_ge_of_short_vector F.totalDegree m y v := by
  rw [complex_embedding_value, MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have hle := support_exponent_le_total_degree_2 hd v
  rcases v with i | j
  · simp only [factorial_mem_prime_of_log_norm_bound, encard_ge_of_short_vector, bounded_doubled_coordinates, Sum.elim_inl, shifted_cyclic_ratio_inl, integral_matrix_cast_eq]
    have e1 : complex_analytic_transform (eval_product_coeff_relation (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      eisenstein_series_at_nome ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have e2 : analytic_factor (eval_product_coeff_relation (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      discriminant_q_expansion ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have eva_108 := ModularForm.discriminant_ne_zero ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    rw [e1, e2, AnalyticFieldExtensions_1.complex_differential_factor, dif_pos (h i), EllipticFunctionArithmetic.modular_function]
    generalize ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = e at *
    generalize ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = dl at *
    have hp : dl ^ F.totalDegree = dl ^ d (Sum.inl i) * dl ^ (F.totalDegree - d (Sum.inl i)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hp, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ eva_108)]
  · simp only [factorial_mem_prime_of_log_norm_bound, encard_ge_of_short_vector, bounded_doubled_coordinates, Sum.elim_inr, shifted_cyclic_ratio_inr, level_operator_lattice_pairs]
    rcases hsq (Fin.natAdd n j) with h1 | h1
    · rw [if_pos h1, if_pos h1, h1]
      simp
    · have hn : cd.sq (Fin.natAdd n j) ≠ 1 := by rw [h1]; norm_num
      rw [if_neg hn, if_neg hn, h1]
      have hinv : eval_product_coeff_relation (cd.zeta m y (Fin.natAdd n j)) *
          eval_product_coeff_relation (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = 1 := by
        rw [← q_parameter_add]
        push_cast
        rw [show cd.zeta m y (Fin.natAdd n j) + -1 * cd.zeta m y (Fin.natAdd n j) = 0 by ring]
        simp [eval_product_coeff_relation]
      generalize eval_product_coeff_relation (cd.zeta m y (Fin.natAdd n j)) = A at *
      generalize eval_product_coeff_relation (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = B at *
      have hp : B ^ F.totalDegree = B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hp, show A ^ d (Sum.inr j) * (B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j)) =
        (A * B) ^ d (Sum.inr j) * B ^ (F.totalDegree - d (Sum.inr j)) by ring, hinv, one_pow,
        one_mul]

theorem short_vector_factor_ne_zero (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im)
    (D : ℕ) (v : complex_embedding_condition n k) : cd.encard_ge_of_short_vector D m y v ≠ 0 := by
  rcases v with i | j
  · simp only [encard_ge_of_short_vector, integral_matrix_cast_eq]
    rw [discriminant_q_expansion ⟨cd.zeta m y (Fin.castAdd k i), h i⟩]
    exact pow_ne_zero _ (ModularForm.discriminant_ne_zero _)
  · simp only [encard_ge_of_short_vector]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ (q_parameter_ne_zero _)

end ConvexCoordinateChart

namespace ConvexCoordinateChart

variable {n k c c' : ℕ} (cd : ConvexCoordinateChart n k c c')

def specialization_point_condition (m : ℕ) (x : X (n + k) 0) : Prop :=
  analytic_exponent_relation cd.pr cd.IndependentResidueFamily (cd.T m) (cd.a m) (cd.g m x) (shifted_cyclic_ratio x.1) ∧
    ∀ e, MvPolynomial.eval (nat_matrix_cast (cd.g m x)) (cd.Pm e m) = 0

def WittCoordinateLift (S' : UltrafilterSpecialization (n + k) 0) (m : ℕ) : Prop :=
  cd.x0 m ∈ S' m ∧ ∀ x ∈ S' m, cd.specialization_point_condition m x

theorem mem_initial_specialization_iff {S' : UltrafilterSpecialization (n + k) 0} {m : ℕ} {y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ} :
    y ∈ cd.DifferentialGeneratingSystem.induced_specialization S' m ↔ ∃ x ∈ S' m, cd.exists_map_of_aeval_eq_zero_iff m x = y := by
  simp only [EmbeddingParameters.induced_specialization, DifferentialGeneratingSystem]
  exact Finset.mem_image

theorem induced_specialization_evaluation {S' : UltrafilterSpecialization (n + k) 0} {P : ℕ → X cd.GeometricallyPrimeLinearPresentation cd.ℓ → Prop}
    (h : power_series_evaluation_condition S' (fun m x => P m (cd.exists_map_of_aeval_eq_zero_iff m x))) : power_series_evaluation_condition (cd.DifferentialGeneratingSystem.induced_specialization S') P :=
  h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := cd.mem_initial_specialization_iff.1 hy
    exact hm x hx

theorem initial_term_left_inverse (hT : ∀ m, 1 ≤ cd.T m)
    (h_mem_1416 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i) (m : ℕ) (x : X (n + k) 0) :
    cd.presentation_coordinate m (cd.exists_map_of_aeval_eq_zero_iff m x).1 = x.1 := by
  rw [cd.analytic_coordinate_decomposition m _ (cd.coefficient_linear_map_initial hT m x), cd.zeta_initial_term h_mem_1416]

theorem eventual_specialization_of_basis (hT : ∀ m, 1 ≤ cd.T m)
    (h_mem_1416 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : UltrafilterSpecialization (n + k) 0)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ᶠ m in IrreducibleChartCriterion, cd.WittCoordinateLift S' m) (G : differential_polynomial_index c c' cd.IndependentResidueFamily) :
    power_series_evaluation_condition S' (fun m x => cd.evaluate_relation_family G m (cd.exists_map_of_aeval_eq_zero_iff m x) = 0) := by
  filter_upwards [exists_ad_nilpotent_eigenvector_of_row_pairings] with m hm x hx
  obtain ⟨int_109, hP⟩ := hm.2 x hx
  obtain ⟨⟨h_le_3485, hIm, h_loc_7251, coefficient_linear_map_3⟩, -, -, -, -⟩ := int_109
  rcases G with e | F | e | l
  · simp only [evaluate_relation_family]
    rw [cd.analytic_section_coefficient_initial hT]
    exact hP e
  · simp only [evaluate_relation_family]
    have has_fderiv_at_im_of_has_deriv_at : ∀ i, 0 < (cd.zeta m (cd.exists_map_of_aeval_eq_zero_iff m x) (Fin.castAdd k i)).im := by
      intro i
      rw [cd.zeta_initial_term h_mem_1416]
      have := hIm i
      rwa [shifted_cyclic_ratio_inl] at this
    rw [cd.eval_doubled_coordinates hsq F.1 m _ has_fderiv_at_im_of_has_deriv_at, cd.zeta_initial_term h_mem_1416, h_le_3485 F.1 F.2, zero_mul]
  · simp only [evaluate_relation_family]
    rw [cd.initial_term_left_inverse hT h_mem_1416, cd.analytic_section_coefficient_initial hT]
    have hM := (h_loc_7251 e).2.1
    simp only [pow_mul_pow_mem, shifted_cyclic_ratio_inl] at hM
    linear_combination hM
  · simp only [evaluate_relation_family]
    rw [cd.initial_term_left_inverse hT h_mem_1416, cd.analytic_section_coefficient_initial hT]
    have hL := coefficient_linear_map_3 l
    simp only [shifted_cyclic_ratio_inr] at hL
    linear_combination hL

theorem scaled_coordinate_expansion_1 (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (j : Fin (n + k)) :
    ((cd.sq j : ℚ) : ℂ) * cd.zeta m y j = ((cd.sq j : ℚ) : ℂ) * cd.complex_sequence_coord m j +
      (((cd.sq j : ℚ) : ℂ) • cd.coordinate_linear_functional j) y.1 + ∑ i, ((cd.sq j * cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [sequence_coordinate_expansion, LinearMap.smul_apply, smul_eq_mul]
  simp only [Rat.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem specialization_of_analytic_hypotheses (h_le_8729 : analytic_polynomial_bound_2) (h1b : analytic_polynomial_bound_1) (h_loc_23523 : analytic_polynomial_condition_6) (h_loc_7839 : specialization_growth_one_and_coordinates) (h_loc_10516 : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield cd.T)
    (hq : AnalyticFieldExtensions_1.GL.specialization_growth_of_cross_ratios) (S'' : UltrafilterSpecialization cd.GeometricallyPrimeLinearPresentation cd.ℓ) (hbase : Base cd.T S'')
    (h_loc_1181 : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in IrreducibleChartCriterion, ‖eval_product_coeff_relation (cd.complex_sequence_coord m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      power_series_evaluation_condition S'' (fun m y => RationalMatrixFamilyBounds cd.T m < (cd.complex_sequence_coord m (Fin.castAdd k i) + cd.coordinate_linear_functional (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im))
    (h_loc_769 : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      power_series_evaluation_condition S'' (fun m y => RationalMatrixFamilyBounds cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im))
    (δ : ℕ) (exists_weighted_homogeneous_monic_relation : ∀ e m, (cd.Pm e m).totalDegree ≤ δ) (G : differential_polynomial_index c c' cd.IndependentResidueFamily) :
    specialization_growth_condition_2 cd.T S'' (cd.evaluate_relation_family G) := by
  have hT := h_loc_10516.1
  have h_mem_894 : ∀ m, 0 < cd.T m := fun m => lt_of_lt_of_le one_pos (h_loc_10516.2 m)
  have image_mem_target : ∀ p, specialization_growth_condition_2 cd.T S'' (fun _ y => cd.scaled_matrix_product_expansion y p) := fun p => specialization_growth_coordinate h_loc_7839 hT (cd.variable_degree_and_coeff_le p)
  have aG : ∀ e, specialization_growth_condition_2 cd.T S'' (fun m y => cd.analytic_section_coefficient m y e) := fun e =>
    specialization_growth_add h_le_8729 hT (specialization_growth_const_1 h_loc_23523 h_loc_7839 hT _) (specialization_growth_mul_const h_loc_23523 hT _ (image_mem_target _))
  have galois_integral_label : ∀ j, specialization_growth_condition_2 cd.T S'' (fun _ y => cd.coordinate_linear_functional j y.1) := fun j =>
    specialization_growth_congr (specialization_growth_finset_sum_1 h_le_8729 h_loc_23523 h_loc_7839 hT Finset.univ
      (fun i _ y => ((cd.κ j i : ℚ) : ℂ) * cd.scaled_matrix_product_expansion y (Sum.inr (Sum.inl i)))
      fun i _ => specialization_growth_mul_const h_loc_23523 hT (fun _ => ((cd.κ j i : ℚ) : ℂ)) (image_mem_target _)) (by funext m y; rfl)
  have level_integer_value : ∀ j, specialization_growth_condition_2 cd.T S'' (fun m y => cd.presentation_coordinate m y.1 j) := by
    intro j
    refine specialization_growth_congr (specialization_growth_add h_le_8729 hT (specialization_growth_add h_le_8729 hT (specialization_growth_const_1 h_loc_23523 h_loc_7839 hT
      (fun m => cd.complex_sequence_coord m j)) (galois_integral_label j)) (specialization_growth_finset_sum_1 h_le_8729 h_loc_23523 h_loc_7839 hT Finset.univ
        (fun i m y => ((cd.κ' j i : ℚ) : ℂ) * (cd.inverse_matrix_relations m i + ((cd.T m : ℝ) : ℂ) *
          cd.scaled_matrix_product_expansion y (Sum.inr (Sum.inr i))))
        fun i _ => specialization_growth_mul_const h_loc_23523 hT (fun _ => ((cd.κ' j i : ℚ) : ℂ))
          (specialization_growth_add h_le_8729 hT (specialization_growth_const_1 h_loc_23523 h_loc_7839 hT (fun m => cd.inverse_matrix_relations m i))
            (specialization_growth_mul_const h_loc_23523 hT (fun m => ((cd.T m : ℝ) : ℂ)) (image_mem_target _))))) ?_
    funext m y
    rfl
  have adjoint_intertwining_eq : ∀ (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (Metric.ball 0 1) → ∀ i,
      specialization_growth_condition_2 cd.T S'' (fun m y => φ (cd.integral_matrix_cast_eq m y i)) := by
    intro φ hφ i
    refine specialization_growth_congr (hq cd.GeometricallyPrimeLinearPresentation cd.ℓ cd.T h_loc_10516 S'' hbase (fun m => cd.complex_sequence_coord m (Fin.castAdd k i))
      (cd.coordinate_linear_functional (Fin.castAdd k i)) (cd.κ' (Fin.castAdd k i)) φ hφ (h_loc_1181 i)) ?_
    funext m y
    rw [integral_matrix_cast_eq, sequence_coordinate_expansion]
  have coordinate_local_weight : ∀ j, specialization_growth_condition_2 cd.T S'' (fun m y => cd.level_operator_lattice_pairs m y j) := by
    intro j
    rcases h_loc_769 j with h0 | h1
    · refine specialization_growth_congr (growth_scaled_linear_exponential h_mem_894 (fun m => eval_product_coeff_relation (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) *
        cd.complex_sequence_coord m (Fin.natAdd n j))) (fun m => q_parameter_ne_zero _)
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.coordinate_linear_functional (Fin.natAdd n j))) ?_
      funext m y
      rw [level_operator_lattice_pairs, cd.scaled_coordinate_expansion_1, ← q_parameter_add]
      congr 1
      simp [h0]
    · have h_exists_120 : power_series_evaluation_condition S'' (fun m y => RationalMatrixFamilyBounds cd.T m <
          ((fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.complex_sequence_coord m (Fin.natAdd n j)) m +
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.coordinate_linear_functional (Fin.natAdd n j)) y.1 +
            ∑ i, (((fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) i : ℚ) : ℂ) *
              y.2 i).im) := by
        refine h1.mono fun m hm y hy => ?_
        have h2 : RationalMatrixFamilyBounds cd.T m <
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im := hm y hy
        rw [cd.scaled_coordinate_expansion_1] at h2
        exact h2
      refine specialization_growth_congr (hq cd.GeometricallyPrimeLinearPresentation cd.ℓ cd.T h_loc_10516 S'' hbase
        (fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.complex_sequence_coord m (Fin.natAdd n j))
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.coordinate_linear_functional (Fin.natAdd n j))
        (fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) id analyticOnNhd_id
        (Or.inr h_exists_120)) ?_
      funext m y
      rw [level_operator_lattice_pairs, cd.scaled_coordinate_expansion_1]
      rfl
  rcases G with e | F | e | l
  · exact specialization_growth_congr (specialization_growth_polynomial h_le_8729 h1b h_loc_23523 h_loc_7839 hT (fun e' m y => cd.analytic_section_coefficient m y e') aG
      (fun m => cd.Pm e m) δ (fun m => exists_weighted_homogeneous_monic_relation e m)) (by funext m y; rfl)
  · refine specialization_growth_finset_sum_1 h_le_8729 h_loc_23523 h_loc_7839 hT _ _ fun d _ => specialization_growth_mul_const h_loc_23523 hT _ ?_
    refine specialization_growth_prod h1b h_loc_7839 hT _ _ fun v _ => ?_
    rcases v with i | j
    · exact specialization_growth_congr (specialization_growth_mul h1b hT (specialization_growth_pow h1b h_loc_7839 hT
        (specialization_growth_pow h1b h_loc_7839 hT (adjoint_intertwining_eq complex_analytic_transform analytic_on_nhd_eisenstein_series i) 3) _) (specialization_growth_pow h1b h_loc_7839 hT (adjoint_intertwining_eq analytic_factor analytic_on_nhd_discriminant i) _))
        (by funext m y; rfl)
    · exact specialization_growth_congr (specialization_growth_pow h1b h_loc_7839 hT (coordinate_local_weight j) _) (by funext m y; rfl)
  · exact specialization_growth_congr (specialization_growth_sub h_le_8729 h_loc_23523 hT (specialization_growth_add h_le_8729 hT
      (specialization_growth_mul h1b hT (aG _) (level_integer_value _)) (aG _))
      (specialization_growth_mul h1b hT (level_integer_value _) (specialization_growth_add h_le_8729 hT (specialization_growth_mul h1b hT (aG _) (level_integer_value _)) (aG _))))
      (by funext m y; rfl)
  · exact specialization_growth_congr (specialization_growth_sub h_le_8729 h_loc_23523 hT (specialization_growth_finset_sum_1 h_le_8729 h_loc_23523 h_loc_7839 hT Finset.univ _
      fun j _ => specialization_growth_mul_const h_loc_23523 hT (fun m => ((cd.a m l j : ℤ) : ℂ)) (level_integer_value _)) (aG _))
      (by funext m y; rfl)

end ConvexCoordinateChart

namespace ConvexCoordinateChart

variable {n k c c' : ℕ} (cd : ConvexCoordinateChart n k c c')

def coordinate_bilinear_form : ℝ := ∑ j, ∑ i, |((cd.κ j i : ℚ) : ℝ)|

def analytic_scale : ℝ := ∑ j, ∑ i, |((cd.κ' j i : ℚ) : ℝ)|

theorem coordinate_bilinear_form_nonneg : 0 ≤ cd.coordinate_bilinear_form :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem analytic_coordinate_bound_nonneg : 0 ≤ cd.analytic_scale :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem norm_coordinate_sum_le (j : Fin (n + k)) (t : Fin cd.GeometricallyPrimeLinearPresentation → ℂ) : ‖cd.coordinate_linear_functional j t‖ ≤ cd.coordinate_bilinear_form * ‖t‖ := by
  have h1 : ‖cd.coordinate_linear_functional j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) *
      ‖fun i => t (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inl i)))‖ := norm_rational_dot_product_le (cd.κ j) _
  have h2 : ‖fun i => t (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inl i)))‖ ≤ ‖t‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun i => norm_le_pi_norm t _
  calc ‖cd.coordinate_linear_functional j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) * ‖t‖ :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ ≤ cd.coordinate_bilinear_form * ‖t‖ := mul_le_mul_of_nonneg_right (row_sum_abs_le_total cd.κ j) (norm_nonneg _)

theorem norm_homogeneous_lift_le (j : Fin (n + k)) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) : ‖cd.homogeneous_frobenius_lift j y‖ ≤ (cd.coordinate_bilinear_form + cd.analytic_scale) * ‖y‖ := by
  have e : cd.homogeneous_frobenius_lift j y = cd.coordinate_linear_functional j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl
  have h1 := cd.norm_coordinate_sum_le j y.1
  have h2 : ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ ≤ cd.analytic_scale * ‖y.2‖ :=
    (norm_rational_dot_product_le (cd.κ' j) y.2).trans
      (mul_le_mul_of_nonneg_right (row_sum_abs_le_total cd.κ' j) (norm_nonneg _))
  have h3 := norm_fst_le y
  have h4 := norm_snd_le y
  rw [e]
  calc ‖cd.coordinate_linear_functional j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖
      ≤ ‖cd.coordinate_linear_functional j y.1‖ + ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ := norm_add_le _ _
    _ ≤ cd.coordinate_bilinear_form * ‖y.1‖ + cd.analytic_scale * ‖y.2‖ := add_le_add h1 h2
    _ ≤ cd.coordinate_bilinear_form * ‖y‖ + cd.analytic_scale * ‖y‖ := add_le_add (mul_le_mul_of_nonneg_left h3 cd.coordinate_bilinear_form_nonneg)
        (mul_le_mul_of_nonneg_left h4 cd.analytic_coordinate_bound_nonneg)
    _ = (cd.coordinate_bilinear_form + cd.analytic_scale) * ‖y‖ := by ring

theorem norm_residue_subspace_element_le (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) : ‖cd.residue_subspace_element y‖ ≤ (cd.coordinate_bilinear_form + cd.analytic_scale) * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg cd.coordinate_bilinear_form_nonneg cd.analytic_coordinate_bound_nonneg)
    (norm_nonneg _))).2 fun j => cd.norm_homogeneous_lift_le j y

theorem exists_affine_zeta_expansion (h_loc_10696 : Tendsto cd.T IrreducibleChartCriterion atTop) :
    ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ (h_loc_1633 : Fin (n + k) → ℂ) (to_laurent_series : X cd.GeometricallyPrimeLinearPresentation cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ)),
      (∀ x, cd.zeta m x = h_loc_1633 + to_laurent_series x) ∧ ∀ x, ‖to_laurent_series x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [h_loc_10696.eventually_ge_atTop (cd.coordinate_bilinear_form + cd.analytic_scale)] with m hm
  refine ⟨cd.complex_sequence_coord m, cd.residue_subspace_element, fun x => cd.zeta_eq_sequence_add_residue m x, fun x => ?_⟩
  rw [Real.rpow_one]
  exact (cd.norm_residue_subspace_element_le x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem inj_on_initial_term
    (h_mem_1416 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (A : Set (X (n + k) 0)) : Set.InjOn (cd.exists_map_of_aeval_eq_zero_iff m) A := by
  intro x _ x' _ h
  have h1 : x.1 = x'.1 := by rw [← cd.zeta_initial_term h_mem_1416 m x, ← cd.zeta_initial_term h_mem_1416 m x', h]
  exact Prod.ext h1 (Subsingleton.elim _ _)

theorem basis_decomposition_identity (Λ : Submodule ℚ (Fin (n + k) → ℚ)) (hli : LinearIndependent ℚ cd.μ)
    (commuting_matrix_polynomial_relation : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (h_mem_1416 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0) (m : ℕ)
    (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) : y.2 = fun i => ∑ j, ((cd.μ' i j : ℚ) : ℂ) * cd.zeta m y j := by
  funext i
  simp_rw [scaled_coordinate_expansion]
  rw [show (∑ j, ((cd.μ' i j : ℚ) : ℂ) * (∑ k, ((cd.κ j k : ℚ) : ℂ) *
      (cd.relation_term_value m k + cd.scaled_matrix_product_expansion y (Sum.inr (Sum.inl k))) + ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k)) =
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ j k : ℚ) : ℂ) *
        (cd.relation_term_value m k + cd.scaled_matrix_product_expansion y (Sum.inr (Sum.inl k))) +
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k from by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _]
  rw [rational_matrix_mul_vec_assoc (fun j => cd.μ' i j) cd.κ (fun k => cd.relation_term_value m k + cd.scaled_matrix_product_expansion y (Sum.inr (Sum.inl k))),
    rational_matrix_mul_vec_assoc (fun j => cd.μ' i j) cd.κ' y.2]
  obtain ⟨hA, hB⟩ := coordinate_comparison_of_complement cd.μ cd.μ' cd.κ cd.κ' Λ hli commuting_matrix_polynomial_relation h_mem_1416 hcomp i
  simp only [hA, hB]
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem continuous_zeta_coordinate (m : ℕ) (j : Fin (n + k)) :
    Continuous fun y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ => cd.zeta m y j := by
  have : (fun y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ => cd.zeta m y j) = fun y => cd.complex_sequence_coord m j + cd.homogeneous_frobenius_lift j y := rfl
  rw [this]
  exact continuous_const.add (cd.homogeneous_frobenius_lift j).continuous_of_finiteDimensional

theorem analytic_section_coefficient_formula (m : ℕ) (e : analytic_index_space_1 c c') :
    Continuous fun y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ => cd.analytic_section_coefficient m y e := by
  have : (fun y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ => cd.analytic_section_coefficient m y e) =
      fun y => ((cd.symmetric_shear_conjugation m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.variable_degree_and_coeff_le (Sum.inl e)) := rfl
  rw [this]
  fun_prop

theorem specialization_value_eq (hT : ∀ m, 1 ≤ cd.T m) (S' : UltrafilterSpecialization (n + k) 0) :
    ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ cd.DifferentialGeneratingSystem.induced_specialization S' m, ∀ x' ∈ cd.DifferentialGeneratingSystem.induced_specialization S' m, cd.DifferentialGeneratingSystem.h m x = cd.DifferentialGeneratingSystem.h m x' := by
  refine Filter.Eventually.of_forall fun m y hy y' hy' => ?_
  obtain ⟨x, -, rfl⟩ := cd.mem_initial_specialization_iff.1 hy
  obtain ⟨x', -, rfl⟩ := cd.mem_initial_specialization_iff.1 hy'
  show cd.coefficient_linear_map_3 m (cd.exists_map_of_aeval_eq_zero_iff m x) = cd.coefficient_linear_map_3 m (cd.exists_map_of_aeval_eq_zero_iff m x')
  rw [cd.coefficient_linear_map_initial hT, cd.coefficient_linear_map_initial hT]

theorem second_component_dist_le (hT : ∀ m, 1 ≤ cd.T m) : ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∀ x x' : X cd.GeometricallyPrimeLinearPresentation cd.ℓ,
    ‖x.2 - x'.2‖ ≤ cd.T m ^ C * (‖x.1 - x'.1‖ + ‖cd.coefficient_linear_map_3 m x - cd.coefficient_linear_map_3 m x'‖) := by
  refine ⟨1, Filter.Eventually.of_forall fun m y y' => ?_⟩
  have pol_110 := hT m
  rw [Real.rpow_one]
  set w := y - y' with hw
  have hw1 : y.1 - y'.1 = w.1 := rfl
  have exists_norm_reduction : y.2 - y'.2 = w.2 := rfl
  have h_loc_7383 : cd.coefficient_linear_map_3 m y - cd.coefficient_linear_map_3 m y' = cd.coefficient_linear_map_3 m w := by rw [hw, map_sub]
  rw [hw1, exists_norm_reduction, h_loc_7383]
  have h_le_4595 : ‖((cd.T m : ℝ) : ℂ)‖ = cd.T m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hk : ∀ l, ‖w.2 l‖ ≤ ‖cd.coefficient_linear_map_3 m w‖ + cd.T m * ‖w.1‖ := by
    intro l
    have e1 : cd.coefficient_linear_map_3 m w l = w.2 l - ((cd.T m : ℝ) : ℂ) * w.1 (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr l))) := rfl
    have e : w.2 l = cd.coefficient_linear_map_3 m w l + ((cd.T m : ℝ) : ℂ) * w.1 (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr l))) := by
      rw [e1]
      ring
    rw [e]
    calc _ ≤ ‖cd.coefficient_linear_map_3 m w l‖ + ‖((cd.T m : ℝ) : ℂ) * w.1 (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr l)))‖ :=
          norm_add_le _ _
      _ ≤ ‖cd.coefficient_linear_map_3 m w‖ + cd.T m * ‖w.1‖ := by
        rw [norm_mul, h_le_4595]
        exact add_le_add (norm_le_pi_norm _ l)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by linarith))
  have wed_100 : ‖w.2‖ ≤ ‖cd.coefficient_linear_map_3 m w‖ + cd.T m * ‖w.1‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg _)))).2 hk
  have ha := norm_nonneg (cd.coefficient_linear_map_3 m w)
  have hb := norm_nonneg w.1
  nlinarith [mul_le_mul_of_nonneg_right pol_110 ha]

theorem evaluate_relation_family_eq_zero {m : ℕ} {y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ} (hf : ∀ i, cd.DifferentialGeneratingSystem.f i m y = 0) (G : differential_polynomial_index c c' cd.IndependentResidueFamily) :
    cd.evaluate_relation_family G m y = 0 := by
  have := hf (Fintype.equivFin (differential_polynomial_index c c' cd.IndependentResidueFamily) G)
  simpa [DifferentialGeneratingSystem] using this

end ConvexCoordinateChart

namespace ConvexCoordinateChart

variable {n k c c' : ℕ} (cd : ConvexCoordinateChart n k c c')

theorem eventual_relation_of_specialization (hT : ∀ m, 1 ≤ cd.T m)
    (h_mem_1416 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : UltrafilterSpecialization (n + k) 0)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ᶠ m in IrreducibleChartCriterion, cd.WittCoordinateLift S' m) :
    ∀ᶠ m in IrreducibleChartCriterion, ∀ x₀ ∈ cd.DifferentialGeneratingSystem.induced_specialization S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.DifferentialGeneratingSystem.f i m x = 0) →
      cd.DifferentialGeneratingSystem.h m x = cd.DifferentialGeneratingSystem.h m x₀ →
        (projective_image_criterion_of_integer_coeffs cd.pr cd.IndependentResidueFamily cd.T cd.a).CanonicalAnticommutationRelations m (cd.DifferentialGeneratingSystem.quartic_coordinate m x) (cd.DifferentialGeneratingSystem.zeta m x) := by
  filter_upwards [exists_ad_nilpotent_eigenvector_of_row_pairings] with m hm y₀ hy₀
  obtain ⟨x, hx, rfl⟩ := cd.mem_initial_specialization_iff.1 hy₀
  obtain ⟨int_109, -⟩ := hm.2 x hx
  obtain ⟨⟨-, hIm, h_loc_7251, -⟩, -, -, -, -⟩ := int_109
  have h_loc_8439 := cd.zeta_initial_term h_mem_1416 m x
  have hg0 := cd.analytic_section_coefficient_initial hT m x
  have h_loc_5142 : ∀ᶠ y in 𝓝 (cd.exists_map_of_aeval_eq_zero_iff m x), ∀ i : Fin n, 0 < (cd.zeta m y (Fin.castAdd k i)).im := by
    refine Filter.eventually_all.2 fun i => ?_
    have h0 : 0 < (cd.zeta m (cd.exists_map_of_aeval_eq_zero_iff m x) (Fin.castAdd k i)).im := by
      rw [h_loc_8439]
      have := hIm i
      rwa [shifted_cyclic_ratio_inl] at this
    exact ((Complex.continuous_im.comp (cd.continuous_zeta_coordinate m _)).tendsto _).eventually
      (lt_mem_nhds h0)
  have h_det : ∀ᶠ y in 𝓝 (cd.exists_map_of_aeval_eq_zero_iff m x), ∀ e : Fin c,
      cd.analytic_section_coefficient m y (Sum.inl (e, 0, 0)) * cd.analytic_section_coefficient m y (Sum.inl (e, 1, 1)) -
        cd.analytic_section_coefficient m y (Sum.inl (e, 0, 1)) * cd.analytic_section_coefficient m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    have hc : Continuous fun y => cd.analytic_section_coefficient m y (Sum.inl (e, 0, 0)) * cd.analytic_section_coefficient m y (Sum.inl (e, 1, 1)) -
        cd.analytic_section_coefficient m y (Sum.inl (e, 0, 1)) * cd.analytic_section_coefficient m y (Sum.inl (e, 1, 0)) :=
      ((cd.analytic_section_coefficient_formula m _).mul (cd.analytic_section_coefficient_formula m _)).sub
        ((cd.analytic_section_coefficient_formula m _).mul (cd.analytic_section_coefficient_formula m _))
    have h0 : cd.analytic_section_coefficient m (cd.exists_map_of_aeval_eq_zero_iff m x) (Sum.inl (e, 0, 0)) * cd.analytic_section_coefficient m (cd.exists_map_of_aeval_eq_zero_iff m x) (Sum.inl (e, 1, 1)) -
        cd.analytic_section_coefficient m (cd.exists_map_of_aeval_eq_zero_iff m x) (Sum.inl (e, 0, 1)) * cd.analytic_section_coefficient m (cd.exists_map_of_aeval_eq_zero_iff m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
      rw [hg0]
      exact (h_loc_7251 e).1
    exact hc.continuousAt.eventually_ne h0
  have h_loc_14075 : ∀ᶠ y in 𝓝 (cd.exists_map_of_aeval_eq_zero_iff m x), ∀ e : Fin c, (cd.pr e).1 = (cd.pr e).2 →
      cd.analytic_section_coefficient m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : (cd.pr e).1 = (cd.pr e).2
    · have h0 : cd.analytic_section_coefficient m (cd.exists_map_of_aeval_eq_zero_iff m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
        rw [hg0]
        exact (h_loc_7251 e).2.2 he
      exact ((cd.analytic_section_coefficient_formula m _).continuousAt.eventually_ne h0).mono fun y hy _ => hy
    · exact Filter.Eventually.of_forall fun y h => absurd h he
  filter_upwards [h_loc_5142, h_det, h_loc_14075] with y has_fderiv_at_im_of_has_deriv_at dif_105 commute_adjoin_of_commute_pow hf hh
  have hfG := cd.evaluate_relation_family_eq_zero hf
  change cd.coefficient_linear_map_3 m y = cd.coefficient_linear_map_3 m (cd.exists_map_of_aeval_eq_zero_iff m x) at hh
  have hzf : cd.presentation_coordinate m y.1 = cd.zeta m y := cd.analytic_coordinate_decomposition m y (hh.trans (cd.coefficient_linear_map_initial hT m x))
  show analytic_relation_system cd.pr cd.IndependentResidueFamily (cd.a m) (cd.analytic_section_coefficient m y) (shifted_cyclic_ratio (cd.zeta m y))
  refine ⟨fun F hF => ?_, fun i => ?_, fun e => ⟨dif_105 e, ?_, commute_adjoin_of_commute_pow e⟩, fun l => ?_⟩
  · have h1 := hfG (Sum.inr (Sum.inl ⟨F, hF⟩))
    simp only [evaluate_relation_family] at h1
    rw [cd.eval_doubled_coordinates hsq F m y has_fderiv_at_im_of_has_deriv_at] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Finset.prod_ne_zero_iff.mpr fun v _ =>
      cd.short_vector_factor_ne_zero m y has_fderiv_at_im_of_has_deriv_at _ v)
  · rw [shifted_cyclic_ratio_inl]
    exact has_fderiv_at_im_of_has_deriv_at i
  · have h2 := hfG (Sum.inr (Sum.inr (Sum.inl e)))
    simp only [evaluate_relation_family] at h2
    rw [hzf] at h2
    simp only [pow_mul_pow_mem, shifted_cyclic_ratio_inl]
    linear_combination h2
  · have h3 := hfG (Sum.inr (Sum.inr (Sum.inr l)))
    simp only [evaluate_relation_family] at h3
    rw [hzf] at h3
    simp only [shifted_cyclic_ratio_inr]
    linear_combination h3

theorem specialization_of_complementary_basis (hT : ∀ m, 1 ≤ cd.T m) (Λ : Submodule ℚ (Fin (n + k) → ℚ))
    (hli : LinearIndependent ℚ cd.μ) (commuting_matrix_polynomial_relation : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (h_mem_1416 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0)
    (hinj : ∀ u : Fin cd.s' → ℂ, Function.Injective fun h_loc_4744 : (Fin cd.s' → ℂ) × (Fin cd.ℓ → ℂ) =>
        fun j => ∑ i, ((cd.κ j i : ℚ) : ℂ) * (u i + h_loc_4744.1 i) + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * h_loc_4744.2 i)
    (S' : UltrafilterSpecialization (n + k) 0) :
    ∀ᶠ m in IrreducibleChartCriterion, ∀ x₀ ∈ cd.DifferentialGeneratingSystem.induced_specialization S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.DifferentialGeneratingSystem.f i m x = 0) →
      cd.DifferentialGeneratingSystem.h m x = cd.DifferentialGeneratingSystem.h m x₀ → cd.DifferentialGeneratingSystem.quartic_coordinate m x = cd.DifferentialGeneratingSystem.quartic_coordinate m x₀ →
        cd.DifferentialGeneratingSystem.zeta m x = cd.DifferentialGeneratingSystem.zeta m x₀ → x = x₀ := by
  refine Filter.Eventually.of_forall fun m y₀ _ =>
    Filter.Eventually.of_forall fun y _ hh hg hz => ?_
  change cd.coefficient_linear_map_3 m y = cd.coefficient_linear_map_3 m y₀ at hh
  change cd.analytic_section_coefficient m y = cd.analytic_section_coefficient m y₀ at hg
  change cd.zeta m y = cd.zeta m y₀ at hz
  have adj_101 := cd.cast_scale_ne_zero hT m
  have h2 : y.2 = y₀.2 := by
    rw [cd.basis_decomposition_identity Λ hli commuting_matrix_polynomial_relation h_mem_1416 hcomp m y, cd.basis_decomposition_identity Λ hli commuting_matrix_polynomial_relation h_mem_1416 hcomp m y₀, hz]
  have hτ : (fun i => cd.scaled_matrix_product_expansion y (Sum.inr (Sum.inl i))) = fun i => cd.scaled_matrix_product_expansion y₀ (Sum.inr (Sum.inl i)) := by
    have := @hinj (cd.relation_term_value m) (fun i => cd.scaled_matrix_product_expansion y (Sum.inr (Sum.inl i)), y.2)
      (fun i => cd.scaled_matrix_product_expansion y₀ (Sum.inr (Sum.inl i)), y₀.2) (by
        funext j
        have e1 := cd.scaled_coordinate_expansion m y j
        have e2 := cd.scaled_coordinate_expansion m y₀ j
        simp only
        rw [← e1, ← e2, hz])
    exact congrArg Prod.fst this
  have h1 : y.1 = y₀.1 := by
    funext q
    obtain ⟨p, rfl⟩ := cd.variable_degree_and_coeff_le.surjective q
    change cd.scaled_matrix_product_expansion y p = cd.scaled_matrix_product_expansion y₀ p
    rcases p with e | i | l
    · have := congrFun hg e
      simp only [analytic_section_coefficient] at this
      exact mul_left_cancel₀ adj_101 (add_left_cancel this)
    · exact congrFun hτ i
    · have := congrFun hh l
      change y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr l))) =
        y₀.2 l - ((cd.T m : ℝ) : ℂ) * y₀.1 (cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr l))) at this
      rw [h2] at this
      exact mul_left_cancel₀ adj_101 (sub_right_injective this)
  exact Prod.ext h1 h2

end ConvexCoordinateChart

theorem residue_family_coordinate_bound {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ)} {T : ℝ} {a : Fin c' → Fin k → ℤ}
    {d : analytic_index_space_1 c c' → ℤ} {y : Fin (n + k) → ℂ} (h : analytic_exponent_relation pr IndependentResidueFamily T a d (shifted_cyclic_ratio y)) (j : Fin (n + k)) :
    ‖y j‖ ≤ T ∧ |(y j).re| ≤ 1 := by
  have h1 := h.2.2.1 (finSumFinEquiv.symm j)
  have h2 := h.2.2.2.1 (finSumFinEquiv.symm j)
  simp only [shifted_cyclic_ratio, Equiv.apply_symm_apply] at h1 h2
  exact ⟨h1, h2⟩

theorem analytic_specialization_reduction {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {IndependentResidueFamily : Finset (MvPolynomial (complex_embedding_condition n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ}
    {S : UltrafilterSpecialization (n + k) 0} {g : ℕ → X (n + k) 0 → analytic_index_space_1 c c' → ℤ} {s' ℓ : ℕ}
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ)
    (pol_110 : ∀ m, 1 ≤ T m) (h_loc_19712 : power_series_evaluation_condition S (fun m x => analytic_exponent_relation pr IndependentResidueFamily (T m) (a m) (g m x) (shifted_cyclic_ratio x.1)))
    (hμ : ∀ i, μ i ∈ AnalyticFieldExtensions_1.GL.Loc T S) (p : analytic_parameter_index c c' s' ℓ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖normalized_section_coefficient T g μ μ' p m x - c0‖ ≤ C * T m ^ η := by
  intro η hη
  have h_le_209 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (pol_110 m) hη.le
  rcases p with e | i | l
  · refine ⟨1, ?_⟩
    filter_upwards [h_loc_19712] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have hb := (hm x hx).2.1 e
    have h_mem_894 : 0 < T m := by linarith [pol_110 m]
    simp only [normalized_section_coefficient, sub_zero, one_mul]
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_mem_894]
    exact ((div_le_one h_mem_894).2 hb).trans (h_le_209 m)
  · have hL : μ i ∈ AnalyticFieldExtensions_1.GL.rational_specialization_set T S := hμ i
    obtain ⟨C, hC⟩ := hL η hη
    refine ⟨(∑ j, |((μ i j : ℚ) : ℝ)|) + |C|, ?_⟩
    filter_upwards [hC, h_loc_19712] with m hc hr
    obtain ⟨c0, hc0⟩ := hc
    refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
    have int_109 := hr x hx
    simp only [normalized_section_coefficient]
    set w : ℂ := ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j with hw
    have twisted_real_part_cosine_bound : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re := by
      simp [hw, Complex.re_sum, Complex.mul_re]
    have has_fderiv_at_im_of_has_deriv_at : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).im - c0 := by
      simp [hw, Complex.im_sum, Complex.mul_im]
    have h1 : |∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have : |(x.1 j).re| ≤ 1 := (residue_family_coordinate_bound int_109 j).2
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans_eq (mul_one _)
    have h2 := hc0 x hx
    have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [h_le_209 m])
    calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
          |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (∑ j, |((μ i j : ℚ) : ℝ)|) + |C| * T m ^ η := by
          rw [twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at]
          exact add_le_add h1 (h2.trans h3)
      _ ≤ ((∑ j, |((μ i j : ℚ) : ℝ)|) + |C|) * T m ^ η := by
          have := h_le_209 m
          have hB : 0 ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith
  · refine ⟨∑ j, |((μ' l j : ℚ) : ℝ)|, ?_⟩
    filter_upwards [h_loc_19712] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have h_mem_894 : 0 < T m := by linarith [pol_110 m]
    have hB : 0 ≤ ∑ j, |((μ' l j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hb : ‖x.1‖ ≤ T m :=
      (pi_norm_le_iff_of_nonneg h_mem_894.le).2 fun j => (residue_family_coordinate_bound (hm x hx) j).1
    simp only [normalized_section_coefficient, sub_zero]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_mem_894, div_le_iff₀ h_mem_894]
    calc ‖∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j‖ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * ‖x.1‖ :=
          norm_rational_dot_product_le _ _
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m := mul_le_mul_of_nonneg_left hb hB
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m ^ η * T m :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB (h_le_209 m)) h_mem_894.le

theorem analytic_family_polynomial_estimate : AnalyticFieldExtensions_1.AnalyticFamilies.analytic_image_condition_2 := by
  intro hcell hq transcendence_basis_scaled_option h_le_8729 h1b h_loc_23523 h_loc_7839 h_arg_12042 pf pc n k c c' pr IndependentResidueFamily T a S g σ h_loc_10516 h_loc_20917 contains_special_linear_2 hσ h_loc_10208
    h_loc_21703 Pm δ exists_weighted_homogeneous_monic_relation h_loc_542
  obtain ⟨s', ℓ, μ, μ', κ, κ', exists_bounded_automorphy_factor_1, hli, commuting_matrix_polynomial_relation, h_mem_1416, h_le_4696, hcomp, h_inj_63⟩ :=
    transcendence_basis_scaled_option (n + k) (AnalyticFieldExtensions_1.GL.Loc T S)
  have pol_110 : ∀ m, 1 ≤ T m := h_loc_10516.2
  have h_loc_10696 : Tendsto T IrreducibleChartCriterion atTop := h_loc_10516.1
  have hμ : ∀ i, μ i ∈ AnalyticFieldExtensions_1.GL.Loc T S := fun i => commuting_matrix_polynomial_relation ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_loc_19712 : power_series_evaluation_condition S (fun m x => analytic_exponent_relation pr IndependentResidueFamily (T m) (a m) (g m x) (shifted_cyclic_ratio x.1)) :=
    power_series_evaluation_condition_mono h_loc_20917 (fun m x h => h.1)
  obtain ⟨S', x0, η', hsub, h_loc_13464, complex_coordinates, hx0, hcb⟩ := hcell pf pc (X (n + k) 0) T h_loc_10516 S
    (Fintype.card (analytic_parameter_index c c' s' ℓ))
    (fun q => normalized_section_coefficient T g μ μ' ((Fintype.equivFin (analytic_parameter_index c c' s' ℓ)).symm q))
    (fun q => analytic_specialization_reduction μ μ' pol_110 h_loc_19712 hμ _) contains_special_linear_2
  let cd : ConvexCoordinateChart n k c c' :=
    ⟨pr, IndependentResidueFamily, T, a, g, fun j => if σ j = 1 then 1 else -1, s', ℓ, μ, μ', κ, κ', x0, Pm⟩
  have hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1 := by
    intro j
    show (if σ j = 1 then (1 : ℚ) else -1) = 1 ∨ (if σ j = 1 then (1 : ℚ) else -1) = -1
    split_ifs
    · left; rfl
    · right; rfl
  have h_loc_13738 : ∀ j, ((cd.sq j : ℚ) : ℝ) = σ j := by
    intro j
    show (((if σ j = 1 then (1 : ℚ) else -1 : ℚ)) : ℝ) = σ j
    rcases hσ j with h | h
    · rw [if_pos h, h]
      simp
    · rw [if_neg (by rw [h]; norm_num), h]
      simp
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ᶠ m in IrreducibleChartCriterion, cd.WittCoordinateLift S' m := by
    filter_upwards [hx0, h_loc_19712, Filter.eventually_all.2 h_loc_542] with m h0 hr hp
    exact ⟨h0, fun x hx => ⟨hr x (hsub m hx), fun e => hp e x (hsub m hx)⟩⟩
  have hbase : Base T (cd.DifferentialGeneratingSystem.induced_specialization S') := by
    refine ⟨η', complex_coordinates, cd.induced_specialization_evaluation ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [pol_110 m]) _)).2
      fun q => hm q x hx
  have h_loc_1181 : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in IrreducibleChartCriterion, ‖eval_product_coeff_relation (cd.complex_sequence_coord m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      power_series_evaluation_condition (cd.DifferentialGeneratingSystem.induced_specialization S') (fun m y => RationalMatrixFamilyBounds cd.T m < (cd.complex_sequence_coord m (Fin.castAdd k i) +
        cd.coordinate_linear_functional (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im) := by
    intro i
    by_cases hj : (Pi.single (Fin.castAdd k i) (1 : ℚ) : Fin (n + k) → ℚ) ∈ AnalyticFieldExtensions_1.GL.Loc T S
    · left
      have hk := (h_le_4696 _).1 hj
      refine ⟨hk, ?_⟩
      filter_upwards [hx0, h_loc_19712] with m h0 hr
      have hz := hr (x0 m) (hsub m h0)
      have e : cd.complex_sequence_coord m (Fin.castAdd k i) = (x0 m).1 (Fin.castAdd k i) := by
        have := coordinate_reconstruction_sum μ μ' κ κ' h_mem_1416 (x0 m).1 (Fin.castAdd k i)
        rw [hk] at this
        simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
          add_zero] at this
        exact this
      rw [e]
      have has_fderiv_at_im_of_has_deriv_at := hz.2.2.2.2 i
      rw [ConvexCoordinateChart.shifted_cyclic_ratio_inl] at has_fderiv_at_im_of_has_deriv_at
      exact norm_nome_le_half _ has_fderiv_at_im_of_has_deriv_at
    · right
      refine cd.induced_specialization_evaluation ?_
      filter_upwards [power_series_condition_restrict (h_loc_21703 _ hj) hsub] with m hm x hx
      have h1 : RationalMatrixFamilyBounds T m < σ (Fin.castAdd k i) * (x.1 (Fin.castAdd k i)).im := hm x hx
      rw [h_loc_10208 i, one_mul] at h1
      show RationalMatrixFamilyBounds T m < (cd.complex_sequence_coord m (Fin.castAdd k i) + cd.coordinate_linear_functional (Fin.castAdd k i) (cd.exists_map_of_aeval_eq_zero_iff m x).1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * (cd.exists_map_of_aeval_eq_zero_iff m x).2 l).im
      rw [← cd.sequence_coordinate_expansion m (cd.exists_map_of_aeval_eq_zero_iff m x) _, cd.zeta_initial_term h_mem_1416 m x]
      exact h1
  have h_loc_769 : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      power_series_evaluation_condition (cd.DifferentialGeneratingSystem.induced_specialization S') (fun m y => RationalMatrixFamilyBounds cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im) := by
    intro j
    by_cases hj : (Pi.single (Fin.natAdd n j) (1 : ℚ) : Fin (n + k) → ℚ) ∈ AnalyticFieldExtensions_1.GL.Loc T S
    · exact Or.inl ((h_le_4696 _).1 hj)
    · right
      refine cd.induced_specialization_evaluation ?_
      filter_upwards [power_series_condition_restrict (h_loc_21703 _ hj) hsub] with m hm x hx
      have h1 : RationalMatrixFamilyBounds T m < σ (Fin.natAdd n j) * (x.1 (Fin.natAdd n j)).im := hm x hx
      show RationalMatrixFamilyBounds T m < (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m (cd.exists_map_of_aeval_eq_zero_iff m x) (Fin.natAdd n j)).im
      rw [cd.zeta_initial_term h_mem_1416 m x, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul, h_loc_13738]
      exact h1
  refine ⟨S', cd.DifferentialGeneratingSystem, hsub, h_loc_13464, ?_, ?_⟩
  · exact {
      inj := fun m => cd.inj_on_initial_term h_mem_1416 m _
      base := hbase
      analytic_generator_condition_1 := fun q => cd.specialization_of_analytic_hypotheses h_le_8729 h1b h_loc_23523 h_loc_7839 h_loc_10516 hq _ hbase h_loc_1181 h_loc_769 δ exists_weighted_homogeneous_monic_relation _
      zero_locus_evaluation := fun q => cd.induced_specialization_evaluation (cd.eventual_specialization_of_basis pol_110 h_mem_1416 hsq S' exists_ad_nilpotent_eigenvector_of_row_pairings _)
      exists_generator_eval_eq := fun e => ⟨Fintype.equivFin (differential_polynomial_index c c' IndependentResidueFamily) (Sum.inl e), fun m x => by
        show cd.evaluate_relation_family ((Fintype.equivFin (differential_polynomial_index c c' cd.IndependentResidueFamily)).symm
          (Fintype.equivFin (differential_polynomial_index c c' cd.IndependentResidueFamily) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      embedding_eval_eq := fun m x _ => cd.analytic_section_coefficient_initial pol_110 m x
      zeta_emb_eq_fst := fun m x _ => cd.zeta_initial_term h_mem_1416 m x
      generator_injective := fun e e' h => Sum.inl_injective (cd.variable_degree_and_coeff_le.injective h)
      coordinate_eq_affine := fun m x e => rfl
      eventually_exists_chart := cd.exists_affine_zeta_expansion h_loc_10696
      coeff_derivative_recurrence := fun m x => cd.basis_decomposition_identity _ hli commuting_matrix_polynomial_relation h_mem_1416 hcomp m x
      chain_eq_of_comparable_steps := by
        show ℓ + Module.finrank ℚ (AnalyticFieldExtensions_1.GL.Loc T S) = n + k
        rw [← commuting_matrix_polynomial_relation, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      rational_sum_not_mem_lattice := fun h_ne_zero_319 hκ hm => hκ (hcomp h_ne_zero_319 hm)
      length_lower_bound := le_rfl
      eventually_constant_on := cd.specialization_value_eq pol_110 S'
      h_bound := fun _ => cd.second_component_dist_le pol_110
      encode := cd.eventual_relation_of_specialization pol_110 h_mem_1416 hsq S' exists_ad_nilpotent_eigenvector_of_row_pairings
      eq_of_coefficient_map_eq := cd.specialization_of_complementary_basis pol_110 _ hli commuting_matrix_polynomial_relation h_mem_1416 hcomp h_inj_63 S' }
  · unfold EmbeddingParameters.ValuationPreservingRealization
    exact ⟨rfl, fun l => cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr l)), fun m x l => rfl⟩

end

end AnalyticFieldExtensions_1.AnalyticFamilies.AnalyticCoordinateCharts

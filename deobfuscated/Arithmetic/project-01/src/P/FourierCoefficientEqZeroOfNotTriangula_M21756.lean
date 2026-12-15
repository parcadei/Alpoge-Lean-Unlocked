module
public import P.PeriodCoordinatesMemDomain_M13119

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

open MeasureTheory Set

private lemma integral_exp_integer_frequency {P : ℝ} (hP : 0 < P) (k : ℤ) {c : ℂ}
    (hc : c * P = 2 * Real.pi * I * k) :
    ∫ x in Icc (0 : ℝ) P, exp (c * x) = if k = 0 then (P : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hP.le]
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  split_ifs with hk
  · subst hk
    have hc0 : c = 0 := by simpa [hP'] using hc
    simp [hc0]
  · have hc0 : c ≠ 0 := by
      rintro rfl
      have : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
        have := Real.pi_pos.ne'
        simp [hk, I_ne_zero, this]
      exact this (by simpa using hc.symm)
    rw [integral_exp_mul_complex hc0, hc]
    have h1 : exp (2 * Real.pi * I * k) = 1 := by
      rw [show (2 : ℂ) * Real.pi * I * k = k * (2 * Real.pi * I) by ring]
      exact exp_int_mul_two_pi_mul_I k
    simp [h1]

private def triangular_fourier_term (M : ℕ) (k : ℤ) (n : upper_triangular_indices g → ℤ) (v : ℝ × (upper_triangular_indices g → ℝ)) : ℂ :=
  exp (k * I * v.1) * ∏ p, exp (2 * Real.pi * I * n p / (M : ℂ) ^ 2 * v.2 p)

private def pair_decomposition_weight (M : ℕ) (n : upper_triangular_indices g → ℤ) : ℂ :=
  exp (2 * Real.pi * I * ∑ p, (n p : ℂ) * (upper_triangular_weight_1 g p * I) / (M : ℂ) ^ 2)

private lemma continuous_fourier_character (M : ℕ) (k : ℤ) (n : upper_triangular_indices g → ℤ) :
    Continuous (triangular_fourier_term M k n) := by
  unfold triangular_fourier_term
  fun_prop

private lemma norm_fourier_character_eq_one (M : ℕ) (k : ℤ) (n : upper_triangular_indices g → ℤ) (v : ℝ × (upper_triangular_indices g → ℝ)) :
    ‖triangular_fourier_term M k n v‖ = 1 := by
  simp only [triangular_fourier_term, norm_mul, norm_prod]
  have h1 : ‖exp (k * I * v.1)‖ = 1 := by
    rw [show (k : ℂ) * I * v.1 = ((k * v.1 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  refine Finset.prod_eq_one fun p _ => ?_
  rw [show 2 * Real.pi * I * n p / (M : ℂ) ^ 2 * v.2 p = ((2 * Real.pi * n p / M ^ 2 * v.2 p : ℝ) : ℂ) * I by
    push_cast; ring]
  exact norm_exp_ofReal_mul_I _

private lemma fourier_character_zero_1 (M : ℕ) (k : ℤ) (n : upper_triangular_indices g → ℤ) : triangular_fourier_term M k n 0 = 1 := by
  simp [triangular_fourier_term]

private lemma continuous_period_coordinates : Continuous (period_coordinates_on_grid (g := g)) := by
  refine continuous_pi fun t => ?_
  cases t with
  | none => simp only [period_coordinates_on_grid, Option.elim]; fun_prop
  | some p => simp only [period_coordinates_on_grid, Option.elim]; fun_prop

private lemma pair_weight_translate (M d d₀ : ℕ) (m m₀ : upper_triangular_indices g → ℤ)
    (v : ℝ × (upper_triangular_indices g → ℝ)) :
    theta_exponential_summand M d m (period_coordinates_on_grid v) * exp (-(d₀ * v.1 * I)) *
        exp (-(2 * Real.pi * I * ∑ p, (m₀ p : ℂ) * (v.2 p + upper_triangular_weight_1 g p * I) / (M : ℂ) ^ 2)) =
      pair_decomposition_weight M (m - m₀) * triangular_fourier_term M ((d : ℤ) - d₀) (m - m₀) v := by
  simp only [theta_exponential_summand, period_coordinates_on_grid, pair_decomposition_weight, triangular_fourier_term, Option.elim, ← exp_nat_mul, ← exp_sum,
    ← exp_add]
  congr 1
  have hs : ∑ p, (m p : ℂ) * (v.2 p + upper_triangular_weight_1 g p * I) / (M : ℂ) ^ 2 -
      ∑ p, (m₀ p : ℂ) * (v.2 p + upper_triangular_weight_1 g p * I) / (M : ℂ) ^ 2 =
      ∑ p, ((m - m₀) p : ℂ) * (upper_triangular_weight_1 g p * I) / (M : ℂ) ^ 2 +
        ∑ p, ((m - m₀) p : ℂ) * v.2 p / (M : ℂ) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  have ht : ∑ p, 2 * Real.pi * I * ((m - m₀) p : ℂ) / (M : ℂ) ^ 2 * v.2 p =
      2 * Real.pi * I * ∑ p, ((m - m₀) p : ℂ) * v.2 p / (M : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ht]
  push_cast
  linear_combination (2 * Real.pi * I) * hs

private lemma fourier_character_orthogonality {M : ℕ} (hM : 0 < M) (d d₀ : ℕ) (m m₀ : upper_triangular_indices g → ℤ) :
    ∫ v in Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : upper_triangular_indices g → ℝ) (fun _ => (M : ℝ) ^ 2),
        triangular_fourier_term M ((d : ℤ) - d₀) (m - m₀) v =
      if d = d₀ ∧ m = m₀ then ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (upper_triangular_indices g)) : ℝ) : ℂ)
      else 0 := by
  simp only [triangular_fourier_term]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun θ : ℝ => exp ((((d : ℤ) - d₀ : ℤ) : ℂ) * I * θ))
    (fun X : upper_triangular_indices g → ℝ => ∏ p, exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * X p)),
    ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun p (x : ℝ) => exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * x))]
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 := integral_exp_integer_frequency (P := 2 * Real.pi) (by positivity) ((d : ℤ) - d₀)
    (c := (((d : ℤ) - d₀ : ℤ) : ℂ) * I) (by push_cast; ring)
  have h2 : ∀ p, ∫ x in Icc (0 : ℝ) ((M : ℝ) ^ 2), exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * x) =
      if (m - m₀) p = 0 then (((M : ℝ) ^ 2 : ℝ) : ℂ) else 0 := fun p =>
    integral_exp_integer_frequency hP _ (by push_cast; field_simp)
  simp only [Pi.zero_apply]
  rw [h1]
  simp_rw [h2]
  rw [Fintype.prod_ite_zero]
  by_cases hd : d = d₀
  · by_cases hm : m = m₀
    · subst hd hm
      simp [Finset.prod_const, pow_mul]
    · have : ¬ ∀ i, (m - m₀) i = 0 := fun h => hm (funext fun i => sub_eq_zero.mp (h i))
      simp only [this, hm, and_false, ↓reduceIte, mul_zero]
  · have : ¬ ((d : ℤ) - d₀ = 0) := by omega
    simp [this, hd]

private lemma pair_weight_zero_1 (M : ℕ) : pair_decomposition_weight (g := g) M 0 = 1 := by
  simp [pair_decomposition_weight]

theorem period_series_of_locally_finite_weights {M : ℕ} (hM : 0 < M) {F : polynomial_index_space_1 g} {I : Type} {d : I → ℕ}
    {m : I → upper_triangular_indices g → ℤ} {a : I → ℂ} (hm : ∀ i, triangular_exponent_condition (m i))
    (hfin : ∀ D B : ℕ, {i | d i ≤ D ∧ triangular_index_weight_1 (m i) ≤ B}.Finite)
    (hF : ∀ x : complex_coordinate_domain g, HasSum (fun i => a i * theta_exponential_summand M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * theta_exponential_summand M (d i) (m i) x.1‖) (d₀ : ℕ) (m₀ : upper_triangular_indices g → ℤ) :
    fourier_coefficient_linear_map M d₀ m₀ F = ∑' i, if d i = d₀ ∧ m i = m₀ then a i else 0 := by
  classical
  set B : Set (ℝ × (upper_triangular_indices g → ℝ)) :=
    Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : upper_triangular_indices g → ℝ) (fun _ => (M : ℝ) ^ 2) with hB
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  set w : I → ℂ := fun i => a i * pair_decomposition_weight M (m i - m₀) with hw
  set φ : I → ℝ × (upper_triangular_indices g → ℝ) → ℂ := fun i => triangular_fourier_term M ((d i : ℤ) - d₀) (m i - m₀) with hφ
  have hint : ∀ v, polynomial_phase M d₀ m₀ F v = ∑' i, w i * φ i v := by
    intro v
    have wed_100 := (hF ⟨period_coordinates_on_grid v, period_coordinates_mem_domain v⟩).1.tsum_eq
    simp only [polynomial_phase]
    rw [show holomorphic_subalgebra.exists_countable_compatible_extension F (period_coordinates_on_grid v) = F.1 ⟨period_coordinates_on_grid v, period_coordinates_mem_domain v⟩ from
      holomorphic_subalgebra.extend_apply_coe_1 F ⟨_, period_coordinates_mem_domain v⟩, ← wed_100, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun i => ?_
    simp only [hw, hφ]
    rw [mul_assoc (a i) (pair_decomposition_weight M (m i - m₀)), ← pair_weight_translate]
    ring
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℂ, ∀ i, w i = a i * theta_exponential_summand M (d i) (m i) (period_coordinates_on_grid 0) * K0 := by
    refine ⟨exp (-(d₀ * ((0 : ℝ × (upper_triangular_indices g → ℝ)).1 : ℂ) * Complex.I)) *
      exp (-(2 * Real.pi * Complex.I * ∑ p, (m₀ p : ℂ) *
        (((0 : ℝ × (upper_triangular_indices g → ℝ)).2 p : ℂ) + upper_triangular_weight_1 g p * Complex.I) / (M : ℂ) ^ 2)), fun i => ?_⟩
    have := pair_weight_translate M (d i) d₀ (m i) m₀ 0
    rw [fourier_character_zero_1, mul_one] at this
    simp only [hw]
    rw [← this]
    ring
  have hws : Summable fun i => ‖w i‖ := by
    refine ((hF ⟨period_coordinates_on_grid 0, period_coordinates_mem_domain 0⟩).2.mul_right ‖K0‖).congr fun i => ?_
    rw [hK0 i, norm_mul (a i * _)]
  set s := Function.support w with hs
  have aev_102 : s.Countable := hws.of_norm.countable_support
  have : Countable s := aev_102.to_subtype
  have hsub : ∀ v, ∑' j : s, w j * φ j v = ∑' i, w i * φ i v := fun v =>
    tsum_subtype_eq_of_support_subset (f := fun i => w i * φ i v) (Function.support_mul_subset_left _ _)
  have hInt : ∀ j : s, Integrable (fun v => w j * φ j v) (volume.restrict B) := fun j =>
    (continuous_const.mul (continuous_fourier_character _ _ _)).continuousOn.integrableOn_compact hBc
  have h_loc_2605 : Summable fun j : s => ∫ v in B, ‖w j * φ j v‖ := by
    refine ((hws.subtype s).mul_left (volume.real B)).congr fun j => ?_
    simp [hφ, norm_fourier_character_eq_one, integral_const]
  have hN : ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (upper_triangular_indices g)) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (upper_triangular_indices g)) := by positivity
    exact_mod_cast this.ne'
  have hS : (fun i => if d i = d₀ ∧ m i = m₀ then a i else 0).support ⊆ s := by
    intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    simp [hs, hw, hi.1.2, pair_weight_zero_1, hi.2]
  rw [show fourier_coefficient_linear_map M d₀ m₀ F = ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (upper_triangular_indices g)) : ℝ) : ℂ)⁻¹ *
      ∫ v in B, polynomial_phase M d₀ m₀ F v from rfl]
  simp_rw [hint, ← hsub]
  rw [← integral_tsum_of_summable_integral_norm hInt h_loc_2605, ← tsum_mul_left,
    ← tsum_subtype_eq_of_support_subset hS]
  refine tsum_congr fun j => ?_
  have hj := fourier_character_orthogonality hM (d j) d₀ (m j) m₀
  rw [← hB] at hj
  rw [integral_const_mul, hφ]
  simp only
  rw [hj]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    simp only [hw, h2, sub_self, pair_weight_zero_1]
    field_simp
  · simp

theorem defined_over_with_bound.fourier_coefficient_mem_field {L : Subfield ℂ} {M : ℕ} (hM : 0 < M) {F : polynomial_index_space_1 g}
    (hF : defined_over_with_bound L M F) (d : ℕ) (m : upper_triangular_indices g → ℤ) : fourier_coefficient_linear_map M d m F ∈ L := by
  classical
  obtain ⟨J, d', m', a, h_ne_zero_72, hm, hfin, hF'⟩ := hF
  rw [period_series_of_locally_finite_weights hM hm hfin hF' d m]
  have pairing_sub_left := hfin d (triangular_index_weight_1 m).toNat
  rw [tsum_eq_sum (s := pairing_sub_left.toFinset) fun i hi => ?_]
  · exact Subfield.sum_mem _ fun i _ => by
      split_ifs
      exacts [h_ne_zero_72 i, L.zero_mem]
  · simp only [Set.Finite.mem_toFinset] at hi
    simp only [ite_eq_right_iff, and_imp]
    rintro h1 rfl
    exact absurd ⟨h1.le, Int.self_le_toNat _⟩ hi

theorem defined_over_with_bound.fourier_coefficient_eq_zero_of_not_triangular {L : Subfield ℂ} {M : ℕ} (hM : 0 < M)
    {F : polynomial_index_space_1 g} (hF : defined_over_with_bound L M F) (d : ℕ) {m : upper_triangular_indices g → ℤ} (hm : ¬ triangular_exponent_condition m) :
    fourier_coefficient_linear_map M d m F = 0 := by
  obtain ⟨J, d', m', a, -, hm', hfin, hF'⟩ := hF
  rw [period_series_of_locally_finite_weights hM hm' hfin hF' d m]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  simp only [ite_eq_right_iff, and_imp]
  rintro - rfl
  exact absurd (hm' i) hm

theorem defined_over_with_bound.theta_series_derivative_summable {L : Subfield ℂ} {M : ℕ} (hM : 0 < M) {F : polynomial_index_space_1 g}
    (hF : defined_over_with_bound L M F) (x : complex_coordinate_domain g) :
    HasSum (fun q : ℕ × (upper_triangular_indices g → ℤ) => fourier_coefficient_linear_map M q.1 q.2 F * theta_exponential_summand M q.1 q.2 x.1) (F.1 x) ∧
      Summable fun q : ℕ × (upper_triangular_indices g → ℤ) => ‖fourier_coefficient_linear_map M q.1 q.2 F * theta_exponential_summand M q.1 q.2 x.1‖ := by
  classical
  obtain ⟨J, d, m, a, -, hm, hfin, hF'⟩ := hF
  set φ : J → ℕ × (upper_triangular_indices g → ℤ) := fun i => (d i, m i) with hφ
  set f : J → ℂ := fun i => a i * theta_exponential_summand M (d i) (m i) x.1 with hf
  have hsum : Summable fun i => ‖f i‖ := (hF' x).2
  have hlo_133 : ∀ q : ℕ × (upper_triangular_indices g → ℤ),
      ∑' b : φ ⁻¹' {q}, f b = fourier_coefficient_linear_map M q.1 q.2 F * theta_exponential_summand M q.1 q.2 x.1 := by
    intro q
    have hq : ∀ b : φ ⁻¹' {q}, d b = q.1 ∧ m b = q.2 := fun b => Prod.ext_iff.mp b.2
    calc ∑' b : φ ⁻¹' {q}, f b = ∑' b : φ ⁻¹' {q}, a b * theta_exponential_summand M q.1 q.2 x.1 :=
          tsum_congr fun b => by
            show a b * theta_exponential_summand M (d b) (m b) x.1 = _
            rw [(hq b).1, (hq b).2]
      _ = ∑' i, (φ ⁻¹' {q}).indicator (fun i => a i * theta_exponential_summand M q.1 q.2 x.1) i :=
          tsum_subtype (φ ⁻¹' {q}) (fun i => a i * theta_exponential_summand M q.1 q.2 x.1)
      _ = ∑' i, (if d i = q.1 ∧ m i = q.2 then a i else 0) * theta_exponential_summand M q.1 q.2 x.1 := by
          refine tsum_congr fun i => ?_
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, hφ, Prod.ext_iff]
          split_ifs <;> simp
      _ = _ := by rw [period_series_of_locally_finite_weights hM hm hfin hF' q.1 q.2, tsum_mul_right]
  have h1 : HasSum (fun q => ∑' b : φ ⁻¹' {q}, f b) (F.1 x) := (hF' x).1.tsum_fiberwise φ
  have h2 : HasSum (fun q => ∑' b : φ ⁻¹' {q}, ‖f b‖) (∑' i, ‖f i‖) := hsum.hasSum.tsum_fiberwise φ
  refine ⟨by simpa only [hlo_133] using h1, ?_⟩
  refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) h2.summable
  rw [← hlo_133 q]
  exact norm_tsum_le_tsum_norm (hsum.subtype _)

theorem defined_over_with_bound.zero_of_fourier_coefficients_vanish {M : ℕ} (hM : 0 < M) {F : polynomial_index_space_1 g} (hF : defined_over_with_bound ⊤ M F)
    (h : ∀ d m, fourier_coefficient_linear_map M d m F = 0) : F = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  have hx := (hF.theta_series_derivative_summable hM x).1
  simp only [h, zero_mul] at hx
  rw [hx.unique hasSum_zero]
  rfl

end w_arith.AbelianHeights_1

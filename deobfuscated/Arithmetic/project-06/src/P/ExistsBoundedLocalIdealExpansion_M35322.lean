import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace prime_degree_condition_3

variable {A : MaskedCoefficientBounds} {n : ℕ}

theorem epsilon_nonneg_1 (L : ArithmeticScaleData A n) : 0 ≤ L.ε := by
  unfold ArithmeticScaleData.ε
  positivity

theorem height_nonneg_of_separation {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 0 ≤ L.h := by
  have blo_104 : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold ArithmeticScaleData.h
  positivity

theorem first_scale_nonneg {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.prime_density_constant.2.2.1

theorem periodic_submodule_mono (S : SubobjectIntervalQuotient A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → augmented_index_sum} {w : σ → 𝒜 → A.Pol_101} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.PeriodicSubmodule Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.PeriodicSubmodule Z w a y e' p' m' := by
  unfold SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.hol_101 SubobjectIntervalQuotient.weighted_realization_estimate at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP h_loc_24806 => ⟨(hq P hP h_loc_24806).1, fun E hE => ((hq P hP h_loc_24806).2 E ?_).trans he⟩⟩
  unfold modular_observable_condition at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.Pol_101} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z int_109
  obtain ⟨y, ⟨exists_map_of_commuting_action, h_loc_19286, exists_gl_of_dyadic_inverse⟩, hr⟩ := h Z int_109
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨exists_map_of_commuting_action, h_loc_19286, exists_gl_of_dyadic_inverse.trans hD⟩, periodic_submodule_mono _ hr (mul_le_mul_of_nonneg_right hc' (epsilon_nonneg_1 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (first_scale_nonneg hL))⟩

theorem exists_bounded_local_ideal_expansion (hp : number_field_prime_condition_7) (L : ArithmeticScaleData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (hw : ∀ P, projective_direction_relation P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨MaskedCoefficientBounds.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, weighted_atlas_transform.is_bounded_integral_filtration.mono PrimeLocalAnalysis.AverageEstimates.bounded_integral_filtration_zero (Nat.zero_le _),
    by simp [A.degree_zero_1]⟩, ?_⟩
  unfold SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.hol_101 SubobjectIntervalQuotient.weighted_realization_estimate
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : g_of_lefschetz_and_symmetric_operators L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [g_of_lefschetz_and_symmetric_operators, map_111]
  rw [h0, gauge_eq_zero_iff] at exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_loc_10644 : A.map_105 P 0 = 0 := gauge_eq_zero_iff.1 (by rw [MaskedCoefficientBounds.integrality_test_map_residue]; exact gauge_eq_zero_iff.2 rfl)
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_10644, dist_self]
  simp

theorem exists_complementary_rank_minor (hp : number_field_prime_condition_7) {L : ArithmeticScaleData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.Pol_101} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z int_109
  obtain ⟨y, hy, hr⟩ := h Z int_109
  refine ⟨y, hy, ?_⟩
  unfold SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.hol_101 SubobjectIntervalQuotient.weighted_realization_estimate at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP h_loc_24806 => ⟨(hq P hP h_loc_24806).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP h_loc_24806).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP h_loc_24806).2 E hE

theorem lift_change_index (hm : prime_arithmetic_condition_3) {L : ArithmeticScaleData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.Pol_101} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.Pol_101) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, gram_form_eq_quadratic_of_sum w' α v = gram_form_eq_quadratic_of_sum w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have int_109 : CharZeroCoordinateData (Z' ∘ f) z 0 := by
    have := w_arith.E.residue_measure_theorem.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ int_109
  refine ⟨y, hy, ?_⟩
  unfold SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.hol_101 at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP h_loc_24806 => ?_⟩
  have off : uniform_polynomial_criterion (permute_configuration 1 (Z' ∘ f)) (cont_diff_at_complex_linear_apply (fun v => v ∘ f) Z') 0 := by
    change PrimeLocalAnalysis.thi_100 (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [PrimeLocalAnalysis.thi_100]
  have gram_form_eq_sum : weight_map_compatible (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP h_loc_24806)).carry Z' _ w' 1 0 (fun α => int_109.1 α) off gram_form_eq_sum

theorem lift_single_coordinate (hf : prime_decomposition_condition) (hb : number_field_prime_condition_13) {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z int_109
  obtain ⟨y, R, ⟨exists_map_of_commuting_action, -, hy⟩, hr⟩ := hB j Z int_109
  have hπ : 0 < L.π := hL.analytic_component_size.1
  have extended_function_family : L.S.Inv_100 Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.analytic_component_size.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.analytic_component_size.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x int_109).1 L.S (fun _ => hz) P hP
    unfold modular_observable_condition at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.PeriodicSubmodule Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact periodic_submodule_mono _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [height_nonneg_of_separation hL]
  have off : uniform_polynomial_criterion (permute_configuration 1 (cont_diff_at_complex_linear_apply id Z)) Z L.π := by
    change PrimeLocalAnalysis.thi_100 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [PrimeLocalAnalysis.thi_100] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.hundred_le_u_of_scale_separation.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos exists_map_of_commuting_action hD hrep extended_function_family
    (fun α => int_109.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.analytic_component_size.2.2.2.2.1) hsum
  refine ⟨y', hy', periodic_submodule_mono _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [first_scale_nonneg hL]

end prime_degree_condition_3

theorem finite_nonnegative_real_property : prime_degree_of_decomposition := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => prime_degree_condition_3.lift_single_coordinate hf hb hL z hz hB j, fun z w =>
    ⟨prime_degree_condition_3.exists_bounded_local_ideal_expansion hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => prime_degree_condition_3.mono hL h hD hc, fun f hf ha => prime_degree_condition_3.exists_complementary_rank_minor hp h f hf ha,
        fun f z' w' hf hz hw => prime_degree_condition_3.lift_change_index hm h f z' w' hf hz hw⟩⟩⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

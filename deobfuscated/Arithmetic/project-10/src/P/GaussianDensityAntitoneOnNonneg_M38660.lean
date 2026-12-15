import P.MeasureBoundOfPrimeDecomposition_M57609
import P.VanishingOfTorsionVanishing_M32309

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102.Pri_101.prime_power_bound_condition (HomogeneousEliminationData admissible_polynomial_family_estimate transform_germ_unique)
open Ari_102.Pri_101.PolynomialElimination_2 (RelationTerm)

section h_arg_7418
variable {v : ℝ≥0}

private theorem gaussian_density_antitone_on_nonneg {u u' : ℝ} (hu : 0 ≤ u) (h : u ≤ u') :
    gaussianPDFReal 0 v u' ≤ gaussianPDFReal 0 v u := by
  simp only [gaussianPDFReal, sub_zero]
  gcongr

private theorem gaussian_density_le_at_zero (u : ℝ) : gaussianPDFReal 0 v u ≤ gaussianPDFReal 0 v 0 := by
  simp only [gaussianPDFReal, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

private theorem gaussian_measure_lower_bound (wed_100 : v ≠ 0) {s : Set ℝ} (hs : MeasurableSet s) {c : ℝ}
    (h : ∀ x ∈ s, c ≤ gaussianPDFReal 0 v x) :
    ENNReal.ofReal c * volume s ≤ gaussianReal 0 v s := by
  rw [gaussianReal_apply 0 wed_100, ← setLIntegral_const]
  exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (h x hx)

private theorem gaussian_measure_upper_bound (wed_100 : v ≠ 0) {s : Set ℝ} {c : ℝ}
    (h : ∀ x ∈ s, gaussianPDFReal 0 v x ≤ c) :
    gaussianReal 0 v s ≤ ENNReal.ofReal c * volume s := by
  rw [gaussianReal_apply 0 wed_100, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (h x hx)

private theorem gaussian_strip_measure_lower_bound (wed_100 : v ≠ 0) {A Δ R : ℝ} (abv_100 : 6 ≤ Δ) (hA : Δ ≤ A) (hR : 2 * Δ ≤ R) :
    ENNReal.ofReal ((Δ - 6) * gaussianPDFReal 0 v A * (Δ * gaussianPDFReal 0 v (2 * Δ))) ≤
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧
        q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ Δ + 6 ≤ A + Δ - q.1 ∧ A + Δ - q.1 < 2 * Δ} := by
  have hS : MeasurableSet {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧
      q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ Δ + 6 ≤ A + Δ - q.1 ∧ A + Δ - q.1 < 2 * Δ} := by
    measurability
  rw [Measure.prod_apply hS]
  have h_loc_2874 : ∀ z ∈ Set.Ioc (A - Δ) (A - 6),
      ENNReal.ofReal (Δ * gaussianPDFReal 0 v (2 * Δ)) ≤ gaussianReal 0 v (Prod.mk z ⁻¹'
        {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧ q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧
          Δ + 6 ≤ A + Δ - q.1 ∧ A + Δ - q.1 < 2 * Δ}) := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hz
    refine le_trans ?_ (measure_mono (s := Set.Ico (A - z) (A + Δ - z)) ?_)
    · have h := gaussian_measure_lower_bound wed_100 measurableSet_Ico (s := Set.Ico (A - z) (A + Δ - z))
        (c := gaussianPDFReal 0 v (2 * Δ))
        fun x hx => gaussian_density_antitone_on_nonneg (by linarith [hx.1]) (by linarith [hx.2])
      rw [Real.volume_Ico, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)] at h
      convert h using 2
      ring
    · intro x hx
      obtain ⟨hx₁, hx₂⟩ := hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hei_109 : ENNReal.ofReal ((Δ - 6) * gaussianPDFReal 0 v A) ≤
      gaussianReal 0 v (Set.Ioc (A - Δ) (A - 6)) := by
    have h := gaussian_measure_lower_bound wed_100 measurableSet_Ioc (s := Set.Ioc (A - Δ) (A - 6))
      (c := gaussianPDFReal 0 v A) fun x hx => gaussian_density_antitone_on_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)] at h
    convert h using 2
    ring
  calc ENNReal.ofReal ((Δ - 6) * gaussianPDFReal 0 v A * (Δ * gaussianPDFReal 0 v (2 * Δ)))
      = ENNReal.ofReal (Δ * gaussianPDFReal 0 v (2 * Δ)) *
          ENNReal.ofReal ((Δ - 6) * gaussianPDFReal 0 v A) := by
        rw [← ENNReal.ofReal_mul (by have := gaussianPDFReal_nonneg 0 v (2 * Δ); positivity),
          mul_comm]
    _ ≤ ENNReal.ofReal (Δ * gaussianPDFReal 0 v (2 * Δ)) *
          gaussianReal 0 v (Set.Ioc (A - Δ) (A - 6)) := by gcongr
    _ = ∫⁻ _ in Set.Ioc (A - Δ) (A - 6), ENNReal.ofReal (Δ * gaussianPDFReal 0 v (2 * Δ))
          ∂gaussianReal 0 v := (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc h_loc_2874
    _ ≤ _ := setLIntegral_le_lintegral _ _

private theorem gaussian_shifted_strip_bound (wed_100 : v ≠ 0) {A Δ R k : ℝ} (hΔ : 0 ≤ Δ) (hc : 0 ≤ A - Δ - 6 - k) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)) {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧
        q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ A + Δ - q.1 - k ∈ Set.Icc Δ (2 * Δ + 6)} ≤
      ENNReal.ofReal ((Δ + 6) * gaussianPDFReal 0 v (A - Δ - 6 - k) *
        (Δ * gaussianPDFReal 0 v 0)) := by
  have hS : MeasurableSet {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧
      q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ A + Δ - q.1 - k ∈ Set.Icc Δ (2 * Δ + 6)} := by
    measurability
  rw [Measure.prod_apply hS]
  have h_loc_2874 : ∀ z, gaussianReal 0 v (Prod.mk z ⁻¹' {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧
      q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ A + Δ - q.1 - k ∈ Set.Icc Δ (2 * Δ + 6)}) ≤
      (Set.Icc (A - Δ - 6 - k) (A - k)).indicator
        (fun _ => ENNReal.ofReal (Δ * gaussianPDFReal 0 v 0)) z := by
    intro z
    by_cases hz : z ∈ Set.Icc (A - Δ - 6 - k) (A - k)
    · rw [Set.indicator_of_mem hz]
      refine (measure_mono (t := Set.Icc (A - z) (A - z + Δ)) ?_).trans ?_
      · intro x hx
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
      · refine (gaussian_measure_upper_bound wed_100 (c := gaussianPDFReal 0 v 0)
          fun x _ => gaussian_density_le_at_zero x).trans ?_
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        apply le_of_eq
        congr 1
        ring
    · rw [Set.indicator_of_notMem hz]
      refine (measure_mono_null (fun x hx => ?_) measure_empty).le
      exfalso
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc] at hx
      exact hz ⟨by linarith [hx.2.2.2.2.2], by linarith [hx.2.2.2.2.1]⟩
  have height_linear_forms_le : gaussianReal 0 v (Set.Icc (A - Δ - 6 - k) (A - k)) ≤
      ENNReal.ofReal ((Δ + 6) * gaussianPDFReal 0 v (A - Δ - 6 - k)) := by
    refine (gaussian_measure_upper_bound wed_100 (c := gaussianPDFReal 0 v (A - Δ - 6 - k))
      fun x hx => gaussian_density_antitone_on_nonneg hc hx.1).trans ?_
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    apply le_of_eq
    congr 1
    ring
  calc _ ≤ ∫⁻ z, (Set.Icc (A - Δ - 6 - k) (A - k)).indicator
          (fun _ => ENNReal.ofReal (Δ * gaussianPDFReal 0 v 0)) z ∂gaussianReal 0 v :=
        lintegral_mono h_loc_2874
    _ = ENNReal.ofReal (Δ * gaussianPDFReal 0 v 0) *
          gaussianReal 0 v (Set.Icc (A - Δ - 6 - k) (A - k)) :=
        lintegral_indicator_const measurableSet_Icc _
    _ ≤ ENNReal.ofReal (Δ * gaussianPDFReal 0 v 0) *
          ENNReal.ofReal ((Δ + 6) * gaussianPDFReal 0 v (A - Δ - 6 - k)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by have := gaussianPDFReal_nonneg 0 v 0; positivity), mul_comm]

private theorem gaussian_density_product_comparison {A N Δ b : ℝ} (hb : 1 ≤ b) (wed_100 : 0 < (v : ℝ))
    (h80 : 80 * b ≤ Δ) (h_mem_1866 : Δ ≤ N) (hAN : 8 * b * (A * N) ≤ v) :
    (Δ + 6) * gaussianPDFReal 0 v (A - 2 * N) * (Δ * gaussianPDFReal 0 v 0) ≤
      Real.exp (1 / (2 * b)) *
        ((Δ - 6) * gaussianPDFReal 0 v A * (Δ * gaussianPDFReal 0 v (2 * Δ))) := by
  have hΔ : 0 ≤ Δ := by linarith
  have abv_100 : 0 ≤ Δ - 6 := by linarith
  have h₁ : Δ + 6 ≤ Real.exp (1 / (4 * b)) * (Δ - 6) := by
    have h12 : 12 ≤ (Δ - 6) / (4 * b) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / (4 * b))) abv_100
    have : (1 / (4 * b) + 1) * (Δ - 6) = (Δ - 6) / (4 * b) + (Δ - 6) := by ring
    linarith
  have h₂ : Real.exp (-(A - 2 * N) ^ 2 / (2 * v)) ≤ Real.exp (1 / (4 * b)) *
      (Real.exp (-A ^ 2 / (2 * v)) * Real.exp (-(2 * Δ) ^ 2 / (2 * v))) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hsq : Δ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hΔ h_mem_1866 2
    have key : (4 * (A * N) - 4 * N ^ 2 + 4 * Δ ^ 2) / (2 * v) ≤ 1 / (4 * b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ b)]
    have e : -(A - 2 * N) ^ 2 / (2 * v) = (4 * (A * N) - 4 * N ^ 2 + 4 * Δ ^ 2) / (2 * v) +
        (-A ^ 2 / (2 * v) + -(2 * Δ) ^ 2 / (2 * v)) := by
      field_simp
      ring
    rw [e]
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (1 / (2 * b)) = Real.exp (1 / (4 * b)) * Real.exp (1 / (4 * b)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hg : ∀ u, gaussianPDFReal 0 v u =
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-u ^ 2 / (2 * v)) := fun u => by
    rw [gaussianPDFReal, sub_zero]
  have h0 : Real.exp (-(0 : ℝ) ^ 2 / (2 * v)) = 1 := by simp
  rw [hg, hg, hg, hg, h0, parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have hC : 0 ≤ (√(2 * Real.pi * v))⁻¹ := by positivity
  calc (Δ + 6) * ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(A - 2 * N) ^ 2 / (2 * v))) *
        (Δ * ((√(2 * Real.pi * v))⁻¹ * 1))
      = ((√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * v))⁻¹ * Δ) *
          ((Δ + 6) * Real.exp (-(A - 2 * N) ^ 2 / (2 * v))) := by ring
    _ ≤ ((√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * v))⁻¹ * Δ) *
          ((Real.exp (1 / (4 * b)) * (Δ - 6)) * (Real.exp (1 / (4 * b)) *
            (Real.exp (-A ^ 2 / (2 * v)) * Real.exp (-(2 * Δ) ^ 2 / (2 * v))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Real.exp_pos _).le
          (mul_nonneg (Real.exp_pos _).le abv_100)) (by positivity)
    _ = _ := by ring

private theorem exponential_le_gaussian_product {A Δ σ m d i : ℝ} (hσ : 0 < σ) (hi : 1 ≤ i)
    (wed_100 : (v : ℝ) = i * σ ^ 2) (hA : A = m * σ) (hd : d = Δ / σ) (h80 : 80 ≤ Δ)
    (h_loc_3836 : 192 * Δ ≤ σ) :
    Real.exp (-m ^ 2 / (2 * i)) * d ^ 2 / (8 * i) ≤
      (Δ - 6) * gaussianPDFReal 0 v A * (Δ * gaussianPDFReal 0 v (2 * Δ)) := by
  have hg : ∀ u, gaussianPDFReal 0 v u =
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-u ^ 2 / (2 * v)) := fun u => by
    rw [gaussianPDFReal, sub_zero]
  have h_loc_12429 : (√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * v))⁻¹ = (2 * Real.pi * (i * σ ^ 2))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), wed_100]
  have eA : Real.exp (-A ^ 2 / (2 * v)) = Real.exp (-m ^ 2 / (2 * i)) := by
    congr 1
    rw [wed_100, hA]
    field_simp
  have ht := Real.add_one_le_exp (-(2 * Δ) ^ 2 / (2 * v))
  have h_loc_18716 : (2 * Δ) ^ 2 / (2 * v) ≤ 1 / 1000 := by
    rw [wed_100, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 192 * Δ) h_loc_3836 2,
      mul_le_mul_of_nonneg_right hi (sq_nonneg σ)]
  have double_block_equiv_1 : 999 / 1000 ≤ Real.exp (-(2 * Δ) ^ 2 / (2 * v)) := by
    rw [neg_div] at ht ⊢
    linarith
  have key : 2 * Real.pi * Δ ≤ 8 * (Δ - 6) * Real.exp (-(2 * Δ) ^ 2 / (2 * v)) := by
    nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left double_block_equiv_1 (by linarith : (0 : ℝ) ≤ Δ - 6),
      mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by linarith : (0 : ℝ) ≤ Δ)]
  rw [hg, hg, eA]
  calc Real.exp (-m ^ 2 / (2 * i)) * d ^ 2 / (8 * i)
      = Real.exp (-m ^ 2 / (2 * i)) * (Δ ^ 2 / (8 * i * σ ^ 2)) := by
        rw [hd]
        field_simp
    _ ≤ Real.exp (-m ^ 2 / (2 * i)) *
          (Δ * (Δ - 6) * Real.exp (-(2 * Δ) ^ 2 / (2 * v)) / (2 * Real.pi * (i * σ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left key
          (by positivity : (0 : ℝ) ≤ Δ * i * σ ^ 2)]
    _ = _ := by
        rw [div_eq_mul_inv _ (2 * Real.pi * (i * σ ^ 2)), ← h_loc_12429]
        ring

end h_arg_7418

private theorem gaussian_pi_measure_eq_prod {B : Type} [Fintype B] (j : B → ℕ) (κ : ℝ) (S : B → Set (ℝ × ℝ)) :
    (admissible_polynomial_family_estimate j κ).real (Set.univ.pi S) = ∏ β, ((gaussianReal 0 ((j β + 1) * κ).toNNReal).prod
      (gaussianReal 0 ((j β + 1) * κ).toNNReal)).real (S β) := by
  rw [measureReal_def, admissible_polynomial_family_estimate, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private theorem bounded_inter_eq_pi (P : HomogeneousEliminationData) {B : Type} (Q : B → ℝ → Prop) :
    P.BoundedProductRing ∩ {ω : Ari_102.Pri_101.prime_power_bound_condition.Ari_100 B | ∀ β, Q β (P.y ω β)} =
      Set.univ.pi fun β => {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧
        q.2 < P.R ∧ Q β (P.A + P.Δ - q.1)} := by
  ext ω
  simp only [HomogeneousEliminationData.BoundedProductRing, HomogeneousEliminationData.prime_arithmetic_families, Ari_102.Pri_101.prime_power_bound_condition.elliptic_quotient_parameter, HomogeneousEliminationData.y, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_univ_pi]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩ β
    exact ⟨(h₁ β).1, (h₁ β).2, (h₂ β).1, (h₂ β).2, h₃ β⟩
  · intro h
    exact ⟨⟨fun β => ⟨(h β).1, (h β).2.1⟩, fun β => ⟨(h β).2.2.1, (h β).2.2.2.1⟩⟩,
      fun β => (h β).2.2.2.2⟩

theorem box_measure_bound : polynomial_measure_condition_28 := by
  intro scale ι _ _ dep n a e σ P h_linIndep_45 log_height_le_of_size_bound hP
  obtain ⟨h80, h_loc_9582, -, h_loc_19667, h3, hAN, h_loc_21473, -⟩ := scale _ _ _ _ _ _ log_height_le_of_size_bound hP
  set b := Fintype.card (RelationTerm dep) with hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast log_height_le_of_size_bound.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast log_height_le_of_size_bound.order
  have ha : 3 ≤ a := log_height_le_of_size_bound.tail.1
  have he : 0 < e := log_height_le_of_size_bound.field_tower_derivation_property_of_uniformity.1
  have hσ : 0 < σ := by
    have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < b := by linarith
    have form_nonneg_of_mem : (0 : ℝ) < n := by linarith
    have ha0 : 0 < a := by linarith
    have := log_height_le_of_size_bound.fil_101
    have : 0 < 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 := by positivity
    linarith
  have hA : P.A = n * a * σ := by subst hP; rfl
  have hR : P.R = σ ^ 2 := by subst hP; rfl
  have hΔ : P.Δ = (e / (2 * b)) ^ 2 / (n * a) * σ := by
    subst hP
    simp only [idempotent_glue_mul]
    ring
  have h_le_264 : 80 ≤ P.Δ := by nlinarith
  have lie_103 : 0 ≤ P.N := by linarith
  have h_le_6715 : P.Δ ≤ P.A := by linarith
  have h_le_5309 : 2 * P.Δ ≤ P.R := by rw [hR]; nlinarith
  have h_le_3448 : 0 ≤ P.A - 2 * P.N := by linarith
  have h_loc_8305 : ∀ β : RelationTerm dep, 0 < ((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2 := fun β => by positivity
  have height_cons_one_le_sum : ∀ β : RelationTerm dep, (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal ≠ 0 := fun β =>
    (Real.toNNReal_pos.2 (h_loc_8305 β)).ne'
  have h_loc_23247 : ∀ β : RelationTerm dep,
      ((((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal : ℝ) = ((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2 := fun β =>
    Real.coe_toNNReal _ (h_loc_8305 β).le
  have hei_109 : ∀ β : RelationTerm dep,
      (P.Δ - 6) * gaussianPDFReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal P.A *
        (P.Δ * gaussianPDFReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal (2 * P.Δ)) ≤
      ((gaussianReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
        (gaussianReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
        {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
          P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} := fun β =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
      (gaussian_strip_measure_lower_bound (height_cons_one_le_sum β) (by linarith) h_le_6715 h_le_5309)
  refine ⟨(admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real
    (P.BoundedProductRing ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}), ?_, le_rfl, fun I => ?_, ?_⟩
  · rw [bounded_inter_eq_pi P (fun _ y => P.Δ + 6 ≤ y ∧ y < 2 * P.Δ), gaussian_pi_measure_eq_prod]
    have h2 : 2 * weighted_depth_bound dep n a e = ∏ β : RelationTerm dep,
        Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
          ((e / (2 * b)) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1)) := by
      unfold weighted_depth_bound
      ring
    rw [h2]
    refine Finset.prod_le_prod₀ (fun β _ => by positivity) fun β _ => le_trans ?_ (hei_109 β)
    refine exponential_le_gaussian_product hσ (by simp) (h_loc_23247 β) hA ?_ h_le_264 (by linarith)
    rw [hΔ]
    field_simp
  · rw [bounded_inter_eq_pi P
      (fun β y => y - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)),
      bounded_inter_eq_pi P (fun _ y => P.Δ + 6 ≤ y ∧ y < 2 * P.Δ), gaussian_pi_measure_eq_prod, gaussian_pi_measure_eq_prod]
    have height_linear_forms_le : ∀ β : RelationTerm dep,
        ((gaussianReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
          (gaussianReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
          {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
            P.A + P.Δ - q.1 - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈
              Set.Icc P.Δ (2 * P.Δ + 6)} ≤
        Real.exp (1 / (2 * b)) *
          ((gaussianReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
            (gaussianReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
            {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} := fun β => by
      have hk : (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ≤ P.N + 1 := by
        split_ifs
        · exact (Nat.ceil_lt_add_one lie_103).le
        · linarith
      have matrix_comparison_of_local_data : 0 ≤ (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) := by split_ifs <;> positivity
      have hc : P.A - 2 * P.N ≤ P.A - P.Δ - 6 - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) := by
        linarith
      have hg₀ := gaussianPDFReal_nonneg 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal 0
      have mem_bot_of_is_algebraic := gaussianPDFReal_nonneg 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal
        (P.A - P.Δ - 6 - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0))
      have hj : (1 : ℝ) ≤ (transform_germ_unique dep β : ℝ) + 1 := by simp
      have h_le_2857 : 8 * b * (P.A * P.N) ≤
          ((((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal : ℝ) := by
        rw [h_loc_23247 β]
        nlinarith [mul_le_mul_of_nonneg_right hj (sq_nonneg σ)]
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
        (gaussian_shifted_strip_bound (height_cons_one_le_sum β) (by linarith) (h_le_3448.trans hc))).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hei_109 β) (Real.exp_pos _).le)
      refine le_trans ?_ (gaussian_density_product_comparison (N := P.N) hb1 (by rw [h_loc_23247 β]; exact h_loc_8305 β)
        (by linarith) (by linarith) h_le_2857)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (gaussian_density_antitone_on_nonneg h_le_3448 hc) (by linarith)) ?_
      positivity
    calc _ ≤ ∏ β : RelationTerm dep, Real.exp (1 / (2 * b)) *
          ((gaussianReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
            (gaussianReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
            {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} :=
          Finset.prod_le_prod₀ (fun β _ => measureReal_nonneg) fun β _ => height_linear_forms_le β
      _ = Real.exp (1 / (2 * b)) ^ b * ∏ β : RelationTerm dep,
          ((gaussianReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
            (gaussianReal 0 (((transform_germ_unique dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
            {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun β _ => measureReal_nonneg)
          rw [← Real.exp_nat_mul, show (b : ℝ) * (1 / (2 * b)) = 1 / 2 by field_simp]
          have := Real.exp_one_lt_d9
          have := Real.exp_le_exp.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)
          linarith
  · refine (Ari_102.Pri_101.prime_power_bound_condition.IntegrableFunctions_4.measure_coordinate_tail_le (transform_germ_unique dep) (by positivity)
      (by rw [hR]; positivity)).trans ?_
    have hsum : ∑ β : RelationTerm dep, ((transform_germ_unique dep β : ℝ) + 1) ≤ b * n := by
      calc ∑ β : RelationTerm dep, ((transform_germ_unique dep β : ℝ) + 1) ≤ ∑ _β : RelationTerm dep, (n : ℝ) :=
            Finset.sum_le_sum fun β _ => by
              have := β.2
              have := h_linIndep_45 β.1.1
              exact_mod_cast (show transform_germ_unique dep β + 1 ≤ n by simp only [transform_germ_unique]; omega)
        _ = b * n := by simp [hb]
    rw [hR, div_le_div_iff₀ (by positivity) hσ]
    have : (b : ℝ) * n ≤ σ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ σ ^ 2 * σ)]

end w_arith.PrimeSumEstimates

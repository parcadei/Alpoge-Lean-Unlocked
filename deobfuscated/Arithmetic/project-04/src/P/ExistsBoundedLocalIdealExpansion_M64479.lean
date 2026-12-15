import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace mv_polynomial_measure_condition

open MeasureTheory Set
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

def derivation_scalar_integrality (n : ℕ) : Prop := ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.radial_contraction_condition → (∀ i, U.DifferentiablePointGerm (g i)) → 0 ≤ c →
    ∀ x₀ ∈ U.Ω, 0 < sq_le_sum_norm_pow_sq g x₀ →
    ∃ F ∈ U.exists_polynomial_of_independent_ratios (U.vanishing_of_torsion_vanishing g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.exists_nearby_value_with_bounded_finset (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.paired_integrals_eq_diagonal (fun x => ‖F x‖ₑ ^ 2 * U.vanishing_of_torsion_vanishing g c (n + 1) x) ≤
        ENNReal.ofReal ((C : ℝ) * (1 + exists_bounded_radical_certificate (U.p x₀)) ^ n * sq_le_sum_norm_pow_sq g x₀ ^ (-c))

theorem hyperbolic_bound_nonneg {m : ℕ} (v : Space_1 m) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem radical_certificate_head_tail {m : ℕ} (v : Space_1 (m + 1)) : exists_bounded_radical_certificate v = ‖v 0‖ ^ 2 + exists_bounded_radical_certificate (Fin.tail v : Space_1 m) := by
  unfold exists_bounded_radical_certificate
  rw [Fin.sum_univ_succ]
  rfl

theorem lintegral_zero_dimensional (G : Space_1 0 → ℝ≥0∞) : ∫⁻ ξ, G ξ = G 0 := by
  have h : G = fun _ => G 0 := funext fun ξ => congrArg G (Subsingleton.elim ξ 0)
  rw [h, lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem exists_bounded_local_ideal_expansion : derivation_scalar_integrality 0 := by
  classical
  refine ⟨1, ?_⟩
  intro X _ U ι _ g c _ _ _ x₀ hx₀ hs
  let F : X → ℂ := fun x => if x = x₀ then 1 else 0
  have hsum : U.paired_integrals_eq_diagonal (fun x => ‖F x‖ₑ ^ 2 * U.vanishing_of_torsion_vanishing g c (0 + 1) x) =
      ENNReal.ofReal (sq_le_sum_norm_pow_sq g x₀ ^ (-c)) := by
    unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
    rw [lintegral_zero_dimensional]
    have hmem : x₀ ∈ U.exists_nearby_value_with_bounded_finset 0 := ⟨hx₀, Subsingleton.elim _ _⟩
    rw [tsum_eq_single (⟨x₀, hmem⟩ : U.exists_nearby_value_with_bounded_finset 0)]
    · simp only [F, BoundaryClosedFlags.vanishing_of_torsion_vanishing, ite_true]
      have h0 : exists_bounded_radical_certificate (U.p x₀) = 0 := by simp [exists_bounded_radical_certificate]
      rw [h0, ENNReal.ofReal_rpow_of_pos hs]
      simp
    · intro y hy
      have : (y : X) ≠ x₀ := fun h => hy (Subtype.ext h)
      simp [F, this]
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro O σ _
    have h : F ∘ σ = fun _ => (F ∘ σ) 0 := funext fun ξ => congrArg (F ∘ σ) (Subsingleton.elim ξ 0)
    rw [h]
    exact differentiableOn_const _
  · intro x hx
    have : x ≠ x₀ := fun h => hx (h ▸ hx₀)
    simp [F, this]
  · rw [hsum]; exact ENNReal.ofReal_lt_top
  · simp [F]
  · intro x _ eva_108
    simp [F, eva_108]
  · rw [hsum]
    simp

theorem slice_base_change_delta_ne_zero {X : Type} {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (x₀ : X)
    (h : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0) :
    (U.slice (Fin.cons (U.p x₀ 0) 0)).Δ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (MvPolynomial.eval (Fin.tail (U.p x₀))) h0
  simp only [BoundaryClosedFlags.slice, map_zero] at h1
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁] at h1
  rw [MvPolynomial.eval]
  convert h1 using 2
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.tail]

theorem resolution_step_of_smooth (h_diff_7 : valued_field_extension_condition_3) (ring_hom_ext_of_surjective_mod : GermEmbedding) (n : ℕ) (ih : derivation_scalar_integrality n) : derivation_scalar_integrality (n + 1) := by
  obtain ⟨C₁, hC₁⟩ := ih
  obtain ⟨C₂, hC₂⟩ := ring_hom_ext_of_surjective_mod n
  refine ⟨C₂ * C₁, ?_⟩
  intro X _ U ι _ g c hU hg hc x₀ hx₀ hs
  set a : Space_1 (n + 1) := Fin.cons (U.p x₀ 0) 0 with ha
  have hΔ : (U.slice a).Δ ≠ 0 := slice_base_change_delta_ne_zero U x₀ (hU.2.1 x₀ hx₀)
  obtain ⟨hS, -, h_loc_22819, -⟩ := (h_diff_7 n X U hU).2 a hΔ
  have h_mem_2308 : ∀ x ∈ U.Ω, U.p x 0 = U.p x₀ 0 → x ∈ (U.slice a).Ω := by
    intro x hx hx0
    refine ⟨hx, ?_⟩
    simp [a, hx0]
  have h_mem_1622 : x₀ ∈ (U.slice a).Ω := h_mem_2308 x₀ hx₀ rfl
  obtain ⟨f, hf, hf1, eq_zero_of_rat_mul_integral, hfm⟩ :=
    hC₁ X (U.slice a) ι g c hS (fun i => h_loc_22819 _ (hg i)) hc x₀ h_mem_1622 hs
  obtain ⟨F, hF, hFf, h_monic_9⟩ := hC₂ X U a ι g c (n + 1) hU hΔ hg hc (by omega) f hf
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · rw [hFf h_mem_1622]; exact hf1
  · intro x hx eva_108
    have hxp : U.p x = U.p x₀ := hx.2
    have hxS : x ∈ (U.slice a).Ω := h_mem_2308 x hx.1 (by rw [hxp])
    rw [hFf hxS]
    refine eq_zero_of_rat_mul_integral x ⟨hxS, ?_⟩ eva_108
    show Fin.tail (U.p x) = Fin.tail (U.p x₀)
    rw [hxp]
  · have hna : exists_bounded_radical_certificate a = ‖U.p x₀ 0‖ ^ 2 := by
      rw [radical_certificate_head_tail]
      have : exists_bounded_radical_certificate (Fin.tail a : Space_1 n) = 0 := by simp [exists_bounded_radical_certificate, a, Fin.tail]
      rw [this]; simp [a]
    have hnp := radical_certificate_head_tail (U.p x₀)
    have hT := hyperbolic_bound_nonneg (Fin.tail (U.p x₀) : Space_1 n)
    have hA : 0 ≤ ‖U.p x₀ 0‖ ^ 2 := by positivity
    have aev_102 : 0 ≤ sq_le_sum_norm_pow_sq g x₀ ^ (-c) := Real.rpow_nonneg hs.le _
    have key : (1 + exists_bounded_radical_certificate a) * (1 + exists_bounded_radical_certificate (Fin.tail (U.p x₀) : Space_1 n)) ^ n ≤
        (1 + exists_bounded_radical_certificate (U.p x₀)) ^ (n + 1) := by
      rw [pow_succ', hna, hnp]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) n)
        (pow_nonneg (by linarith) n) (by linarith)
    calc _ ≤ _ := h_monic_9
      _ ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (1 + exists_bounded_radical_certificate a) * ENNReal.ofReal
            ((C₁ : ℝ) * (1 + exists_bounded_radical_certificate ((U.slice a).p x₀)) ^ n * sq_le_sum_norm_pow_sq g x₀ ^ (-c)) := by gcongr
      _ = ENNReal.ofReal ((C₂ : ℝ) * (1 + exists_bounded_radical_certificate a) *
            ((C₁ : ℝ) * (1 + exists_bounded_radical_certificate (Fin.tail (U.p x₀) : Space_1 n)) ^ n * sq_le_sum_norm_pow_sq g x₀ ^ (-c))) := by
          rw [← ENNReal.ofReal_coe_nnreal (p := C₂), ← ENNReal.ofReal_mul C₂.coe_nonneg,
            ← ENNReal.ofReal_mul (p := (C₂ : ℝ) * (1 + exists_bounded_radical_certificate a))
              (mul_nonneg C₂.coe_nonneg (by linarith [hyperbolic_bound_nonneg a]))]
          rfl
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          have e1 : (C₂ : ℝ) * (1 + exists_bounded_radical_certificate a) *
              ((C₁ : ℝ) * (1 + exists_bounded_radical_certificate (Fin.tail (U.p x₀) : Space_1 n)) ^ n * sq_le_sum_norm_pow_sq g x₀ ^ (-c)) =
              ((C₂ : ℝ) * C₁ * sq_le_sum_norm_pow_sq g x₀ ^ (-c)) *
                ((1 + exists_bounded_radical_certificate a) * (1 + exists_bounded_radical_certificate (Fin.tail (U.p x₀) : Space_1 n)) ^ n) := by ring
          have e2 : (C₂ : ℝ) * C₁ * (1 + exists_bounded_radical_certificate (U.p x₀)) ^ (n + 1) * sq_le_sum_norm_pow_sq g x₀ ^ (-c) =
              ((C₂ : ℝ) * C₁ * sq_le_sum_norm_pow_sq g x₀ ^ (-c)) * (1 + exists_bounded_radical_certificate (U.p x₀)) ^ (n + 1) := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_left key
            (mul_nonneg (mul_nonneg C₂.coe_nonneg C₁.coe_nonneg) aev_102)

theorem all (h_diff_7 : valued_field_extension_condition_3) (ring_hom_ext_of_surjective_mod : GermEmbedding) : ∀ n, derivation_scalar_integrality n
  | 0 => exists_bounded_local_ideal_expansion
  | n + 1 => resolution_step_of_smooth h_diff_7 ring_hom_ext_of_surjective_mod n (all h_diff_7 ring_hom_ext_of_surjective_mod n)

end mv_polynomial_measure_condition

theorem mv_polynomial_measure_condition : core_normalization := by
  intro _ h_diff_7 ring_hom_ext_of_surjective_mod n
  obtain ⟨C, hC⟩ := mv_polynomial_measure_condition.all h_diff_7 ring_hom_ext_of_surjective_mod n
  exact ⟨C, hC⟩

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

module
public import P.PeriodCoordinateLocus_M72827
public import P.SmoothHomogeneousPresentation_M58529
public import P.AnalyticFinitenessPrinciple_M79849
public import P.AnalyticNumberFieldProperty_M50897

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Filter Topology IntermediateFieldDifferential

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}
  {hM : 0 < M} {b : Der_100 g M}

private abbrev theta_coordinate_family (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Der_100 g M)
    (z : Fin g → ℂ) : Der_100 g M → ℂ :=
  fun c => the_102 M τ z c / the_102 M τ z b

private def chart_section_transition (hM : 0 < M) (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (b c : Der_100 g M) : affine_chart_to_sections hM ρ b :=
  ⟨evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩

private def eval_at_rank_coordinate (hM : 0 < M) (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (b : Der_100 g M) (Q : MvPolynomial (Der_100 g M) L) : affine_chart_to_sections hM ρ b :=
  aeval (chart_section_transition hM ρ b) Q

private theorem variable_images_ne_zero (hb : evaluation_coordinate hM ρ b ≠ 0) :
    ρ (X b) ≠ 0 ∧ ρ (X (standard_derivation_conditions hM)) ≠ 0 := by
  have h1 : ((evaluation_coordinate hM ρ b : evaluation_field hM ρ) : F) ≠ 0 := fun h =>
    hb (Subtype.ext h)
  exact div_ne_zero_iff.mp h1

private theorem coe_evaluation_coordinate (hb : evaluation_coordinate hM ρ b ≠ 0) (c : Der_100 g M) :
    ((evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b : evaluation_field hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  have h0 := (variable_images_ne_zero hb).2
  change (ρ (X c) / ρ (X (standard_derivation_conditions hM))) / (ρ (X b) / ρ (X (standard_derivation_conditions hM))) = _
  exact div_div_div_cancel_right₀ h0 _ _

private theorem evaluation_coordinate_eq_theta_ratio (hS : SmoothHomogeneousPresentation i τ ρ) (hb : evaluation_coordinate hM ρ b ≠ 0)
    (c : Der_100 g M) :
    ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ (evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b) z =
      the_102 M τ z c / the_102 M τ z b := by
  filter_upwards [evaluation_div hS (variable_images_ne_zero hb).1 (coe_evaluation_coordinate hb c)]
    with z hz
  change complex_coordinate_function i τ ρ
    ((evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b : evaluation_field hM ρ) : F) z = _
  rw [hz.2]
  simp [complex_polynomial_evaluation, twisted_theta_evaluation]

private theorem eval_chart_section (hS : SmoothHomogeneousPresentation i τ ρ) (hb : evaluation_coordinate hM ρ b ≠ 0)
    (Q : MvPolynomial (Der_100 g M) L) :
    ∀ᶠ z in complex_vector_filter g,
      evaluation_field_function i τ ((eval_at_rank_coordinate hM ρ b Q : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) z =
        eval (theta_coordinate_family M τ b z) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [evaluation_extends_embedding (hM := hM) hS a] with z hz
    simpa [eval_at_rank_coordinate] using hz
  | add p q hp hq =>
    filter_upwards [hp, hq, evaluation_field_function_add hS (eval_at_rank_coordinate hM ρ b p : evaluation_field hM ρ)
      (eval_at_rank_coordinate hM ρ b q)] with z h1 h2 h3
    have : ((eval_at_rank_coordinate hM ρ b (p + q) : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) =
        (eval_at_rank_coordinate hM ρ b p : evaluation_field hM ρ) + eval_at_rank_coordinate hM ρ b q := by
      simp [eval_at_rank_coordinate]
    rw [this, h3, h1, h2, map_add, eval_add]
  | mul_X p c hp =>
    filter_upwards [hp, evaluation_coordinate_eq_theta_ratio hS hb c,
      evaluation_field_mul hS (eval_at_rank_coordinate hM ρ b p : evaluation_field hM ρ)
        (evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b)] with z h1 h2 h3
    have : ((eval_at_rank_coordinate hM ρ b (p * X c) : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) =
        (eval_at_rank_coordinate hM ρ b p : evaluation_field hM ρ) *
          (evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b) := by
      simp [eval_at_rank_coordinate, chart_section_transition]
    rw [this, h3, h1, h2, map_mul, eval_mul, map_X, eval_X]

private theorem theta_ratio_polynomial_evaluation (φ : affine_chart_to_sections hM ρ b →+* ℂ) (z₀ : Fin g → ℂ)
    (h_loc_8339 : ∀ a : L, φ (algebraMap L (affine_chart_to_sections hM ρ b) a) = i a)
    (h_loc_7355 : ∀ c, φ (chart_section_transition hM ρ b c) = the_102 M τ z₀ c / the_102 M τ z₀ b)
    (Q : MvPolynomial (Der_100 g M) L) :
    φ (eval_at_rank_coordinate hM ρ b Q) = eval (theta_coordinate_family M τ b z₀) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [eval_at_rank_coordinate, h_loc_8339]
  | add p q hp hq => simp only [eval_at_rank_coordinate, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p c hp =>
    simp only [eval_at_rank_coordinate, map_mul, aeval_X, map_X, eval_X] at hp ⊢
    rw [hp, h_loc_7355]

private theorem chart_sections_eq_coordinate_eval (hb : evaluation_coordinate hM ρ b ≠ 0) (r : evaluation_field hM ρ) :
    ∃ Qs NoetherianSetSystem : MvPolynomial (Der_100 g M) L,
      ((eval_at_rank_coordinate hM ρ b NoetherianSetSystem : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) ≠ 0 ∧
      r * (eval_at_rank_coordinate hM ρ b NoetherianSetSystem : affine_chart_to_sections hM ρ b) = eval_at_rank_coordinate hM ρ b Qs := by
  have h0 := (variable_images_ne_zero hb).2
  have bounded_field_representation_one : evaluation_coordinate hM ρ (standard_derivation_conditions hM) = 1 := Subtype.ext (div_self h0)
  obtain ⟨x, hx⟩ := r
  refine IntermediateField.adjoin_induction (F := L)
    (s := Set.range fun c => ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)))
    (p := fun x hx => ∃ Qs NoetherianSetSystem : MvPolynomial (Der_100 g M) L,
      ((eval_at_rank_coordinate hM ρ b NoetherianSetSystem : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) ≠ 0 ∧
      (⟨x, hx⟩ : evaluation_field hM ρ) * (eval_at_rank_coordinate hM ρ b NoetherianSetSystem : affine_chart_to_sections hM ρ b) =
        eval_at_rank_coordinate hM ρ b Qs) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨c, rfl⟩
    refine ⟨X c, X (standard_derivation_conditions hM), ?_, ?_⟩
    · simp only [eval_at_rank_coordinate, aeval_X, chart_section_transition, bounded_field_representation_one]
      exact div_ne_zero one_ne_zero hb
    · simp only [eval_at_rank_coordinate, aeval_X, chart_section_transition, bounded_field_representation_one]
      change evaluation_coordinate hM ρ c * (1 / evaluation_coordinate hM ρ b) = evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b
      rw [mul_one_div]
  · intro a
    refine ⟨C a, 1, by simp [eval_at_rank_coordinate], ?_⟩
    simp only [eval_at_rank_coordinate, map_one, aeval_C, OneMemClass.coe_one, mul_one]
    rfl
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, ?_, ?_⟩
    · simp only [eval_at_rank_coordinate, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [eval_at_rank_coordinate, map_mul, map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
        at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : evaluation_field hM ρ) + ⟨y, hy⟩) * _ = _
      linear_combination
        (↑(aeval (chart_section_transition hM ρ b) t₂) : evaluation_field hM ρ) * h₁ +
        (↑(aeval (chart_section_transition hM ρ b) t₁) : evaluation_field hM ρ) * h₂
  · rintro x hx ⟨s₁, t₁, ht₁, h₁⟩
    by_cases hs : ((eval_at_rank_coordinate hM ρ b s₁ : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) = 0
    · refine ⟨0, 1, by simp [eval_at_rank_coordinate], ?_⟩
      have hx0 : (⟨x, hx⟩ : evaluation_field hM ρ) = 0 := by
        rw [hs] at h₁
        exact (mul_eq_zero.mp h₁).resolve_right ht₁
      change (⟨x, hx⟩ : evaluation_field hM ρ)⁻¹ * _ = _
      rw [hx0, inv_zero, zero_mul, eval_at_rank_coordinate, map_zero, ZeroMemClass.coe_zero]
    · refine ⟨t₁, s₁, hs, ?_⟩
      have hx0 : (⟨x, hx⟩ : evaluation_field hM ρ) ≠ 0 := by
        rintro h
        rw [h, zero_mul] at h₁
        exact hs h₁.symm
      change (⟨x, hx⟩ : evaluation_field hM ρ)⁻¹ * _ = _
      rw [← h₁, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * s₂, t₁ * t₂, ?_, ?_⟩
    · simp only [eval_at_rank_coordinate, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [eval_at_rank_coordinate, map_mul, MulMemClass.coe_mul] at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : evaluation_field hM ρ) * ⟨y, hy⟩) * _ = _
      linear_combination
        ((⟨y, hy⟩ : evaluation_field hM ρ) *
          (↑(aeval (chart_section_transition hM ρ b) t₂) : evaluation_field hM ρ)) * h₁ +
        (↑(aeval (chart_section_transition hM ρ b) s₁) : evaluation_field hM ρ) * h₂

private theorem exists_algebraic_relation_of_smooth_chart (hS : SmoothHomogeneousPresentation i τ ρ)
    (h_loc_10636 : ∀ (n : ℕ) (r : Fin n → evaluation_field hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → evaluation_field hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : affine_chart_to_sections hM ρ b →+* ℂ)
    (hAlg : ∀ k : affine_chart_to_sections hM ρ b, IsAlgebraic L (k : evaluation_field hM ρ) →
      ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : evaluation_field hM ρ)) : F) z = φ k)
    (s t : affine_chart_to_sections hM ρ b) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (x y : Fin n → affine_chart_to_sections hM ρ b),
      (∀ᵐ z, ∑ j, c j *
        evaluation_field_function i τ ((s * x j - t * y j : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) z = 0) →
      ∑ j, c j * φ (x j) ≠ 0 → ∃ u v : affine_chart_to_sections hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  intro n
  induction n with
  | zero => intro c x y _ h; simp at h
  | succ n ih =>
    intro c x y hz eva_108
    set w : Fin (n + 1) → affine_chart_to_sections hM ρ b := fun k => s * x k - t * y k with hw
    have hc : c ≠ 0 := by rintro rfl; simp at eva_108
    obtain ⟨e, he, h_ne_zero_207, hsum⟩ := h_loc_10636 (n + 1) (fun k => (w k : evaluation_field hM ρ)) c hc hz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h_ne_zero_207
    have halg : ∀ k, IsAlgebraic L (e k / e j) := fun k =>
      mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr (he k))
        (mem_algebraicClosure_iff.mpr (he j)))
    set a : Fin (n + 1) → affine_chart_to_sections hM ρ b :=
      fun k => ⟨e k / e j, Algebra.subset_adjoin (Or.inl (halg k))⟩ with ha
    have haj : a j = 1 := Subtype.ext (div_self hj)
    have hW : ((∑ k, a k * w k : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) = 0 := by
      have : ((∑ k, a k * w k : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) =
          (∑ k, e k * (w k : evaluation_field hM ρ)) / e j := by
        rw [Finset.sum_div]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        change e k / e j * _ = _
        ring
      rw [this, hsum, zero_div]
    set X' := ∑ k, a k * x k
    set Y' := ∑ k, a k * y k
    have hrel : s * X' = t * Y' := by
      have h1 : s * X' - t * Y' = ∑ k, a k * w k := by
        simp only [X', Y', hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [← sub_eq_zero, h1]
      exact Subtype.ext hW
    by_cases hX : φ X' = 0
    swap
    · exact ⟨X', Y', hX, hrel⟩
    have hX2 : φ (x j) + ∑ k, φ (a (j.succAbove k)) * φ (x (j.succAbove k)) = 0 := by
      have := hX
      simp only [X', map_sum, map_mul] at this
      rw [Fin.sum_univ_succAbove _ j, haj, map_one, one_mul] at this
      exact this
    have hA : ∀ᵐ z, ∑ k, φ (a k) * evaluation_field_function i τ (w k : evaluation_field hM ρ) z = 0 := by
      have h0 : ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ (0 : evaluation_field hM ρ) z = 0 := by
        filter_upwards [evaluation_extends_embedding (hM := hM) hS 0] with z hz
        simpa using hz
      filter_upwards [ae_of_eventually (evaluation_field_function_sum hS Finset.univ
          (fun k => (a k : evaluation_field hM ρ) * (w k : evaluation_field hM ρ))),
        ae_of_eventually ((Filter.eventually_all (ι := Fin (n + 1))).2 fun k =>
          evaluation_field_mul hS (a k : evaluation_field hM ρ) (w k)),
        ae_all_iff.2 fun k => hAlg (a k) (halg k), ae_of_eventually h0] with z h1 h2 h3 h4
      have hW' : (∑ k, (a k : evaluation_field hM ρ) * (w k : evaluation_field hM ρ)) = 0 := by
        rw [← hW]
        push_cast
        rfl
      rw [hW', h4] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h2 k, show evaluation_field_function i τ (a k : evaluation_field hM ρ) z = φ (a k) from h3 k]
    refine ih (fun k => c (j.succAbove k) - c j * φ (a (j.succAbove k)))
      (fun k => x (j.succAbove k)) (fun k => y (j.succAbove k)) ?_ ?_
    · filter_upwards [hz, hA] with z h1 h2
      rw [Fin.sum_univ_succAbove _ j] at h1 h2
      rw [haj, map_one, one_mul] at h2
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      change c j * _ + ∑ k, c (j.succAbove k) * _ = 0 at h1
      linear_combination h1 - c j * h2
    · intro h
      apply eva_108
      rw [Fin.sum_univ_succAbove _ j]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
      linear_combination h + c j * hX2

private theorem exists_algebraic_relation_of_smooth_presentation (hS : SmoothHomogeneousPresentation i τ ρ)
    (h_loc_10636 : ∀ (n : ℕ) (r : Fin n → evaluation_field hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → evaluation_field hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : affine_chart_to_sections hM ρ b →+* ℂ)
    (hAlg : ∀ k : affine_chart_to_sections hM ρ b, IsAlgebraic L (k : evaluation_field hM ρ) →
      ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : evaluation_field hM ρ)) : F) z = φ k)
    (s t : affine_chart_to_sections hM ρ b) {ι : Type} [Fintype ι] (c : ι → ℂ) (x y : ι → affine_chart_to_sections hM ρ b)
    (hz : ∀ᵐ z, ∑ j, c j *
        evaluation_field_function i τ ((s * x j - t * y j : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) z = 0)
    (eva_108 : ∑ j, c j * φ (x j) ≠ 0) : ∃ u v : affine_chart_to_sections hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  set e := Fintype.equivFin ι
  refine exists_algebraic_relation_of_smooth_chart hS h_loc_10636 φ hAlg s t (Fintype.card ι) (c ∘ e.symm) (x ∘ e.symm)
    (y ∘ e.symm) ?_ ?_
  · filter_upwards [hz] with z hz
    rw [← hz]
    exact e.symm.sum_comp (fun j => c j *
      evaluation_field_function i τ ((s * x j - t * y j : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) z)
  · rwa [show ∑ k, (c ∘ e.symm) k * φ ((x ∘ e.symm) k) = ∑ j, c j * φ (x j) from
      e.symm.sum_comp (fun j => c j * φ (x j))]

private theorem eval_eq_sum_coeff_mul_monomial {σ : Type} (v : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval v P = ∑ d ∈ P.support, P.coeff d * eval v (monomial d 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial, eval_monomial, one_mul]

private theorem eval_theta_coordinate (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : Der_100 g M) (P : MvPolynomial (Der_100 g M) ℂ) (w : period_coordinate_locus M τ b) :
    aeval (theta_coordinate_function M τ b) P w = eval (theta_coordinate_family M τ b w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp => simp [hp, theta_coordinate_function, theta_coordinate_family]

theorem intermediate_field_matrix_criterion_2 : analytic_field_condition_of_local_period_loci := by
  intro hAn h_loc_10636 hDiv g
  obtain ⟨M₁, hM₁, h_loc_10636⟩ := h_loc_10636 g
  obtain ⟨M₂, hM₂, hDiv⟩ := hDiv g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ h_loc_8339 hAlg hz₀ h_loc_7355 r hr
  obtain ⟨H, U, hU, h_mem_1780, h_arg_3697, hae⟩ := hr
  have h_loc_13232 := h_loc_10636 M hM ((Dvd.intro _ rfl).trans hdvd) τ hτ L i y hy F ρ hρ
  have hDiv' := hDiv M hM ((Dvd.intro_left _ rfl).trans hdvd) τ hτ b
  have hθ : ∀ c, Continuous fun z => the_102 M τ z c := fun c =>
    (differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn).continuous
  have hS : SmoothHomogeneousPresentation i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn,
      fun Q hQ => analytic_number_field_property hAn analytic_finiteness_principle g M τ hτ L i Q hQ⟩
  have h_loc_5149 : ∀ c, φ (chart_section_transition hM ρ b c) =
      the_102 M τ z₀ c / the_102 M τ z₀ b := h_loc_7355
  have hb : evaluation_coordinate hM ρ b ≠ 0 := by
    intro h0
    have h1 := h_loc_5149 b
    have h2 : chart_section_transition hM ρ b b = 0 := Subtype.ext (by simp [chart_section_transition, h0])
    rw [h2, map_zero, div_self hz₀] at h1
    exact zero_ne_one h1
  obtain ⟨Qs, NoetherianSetSystem, h_loc_18107, exists_log_height_bound_of_monic⟩ := chart_sections_eq_coordinate_eval hb r
  set Ps := map i Qs
  set WittCoordinateLift := map i NoetherianSetSystem
  set V := U ∩ {z | the_102 M τ z b ≠ 0} with hV
  have hVo : IsOpen V := hU.inter (isOpen_ne_fun (hθ b) continuous_const)
  have hcont : ∀ P : MvPolynomial (Der_100 g M) ℂ,
      ContinuousOn (fun z => eval (theta_coordinate_family M τ b z) P)
        {z | the_102 M τ z b ≠ 0} := fun P =>
    (continuous_eval P).comp_continuousOn
      (continuousOn_pi.2 fun c => (hθ c).continuousOn.div (hθ b).continuousOn fun _ hz => hz)
  have h_loc_5482 : Set.EqOn (fun z => eval (theta_coordinate_family M τ b z) Ps)
      (fun z => eval (theta_coordinate_family M τ b z) WittCoordinateLift * H z) V := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Fin g → ℂ))) ?_ hVo
      ((hcont Ps).mono Set.inter_subset_right)
      (((hcont WittCoordinateLift).mono Set.inter_subset_right).mul
        (h_arg_3697.continuousOn.mono Set.inter_subset_left))
    have h1 : ∀ᵐ z ∂(volume.restrict V), evaluation_field_function i τ r z = H z :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hae
    filter_upwards [h1, ae_restrict_of_ae (ae_of_eventually (eval_chart_section hS hb Qs)),
      ae_restrict_of_ae (ae_of_eventually (eval_chart_section hS hb NoetherianSetSystem)),
      ae_restrict_of_ae (ae_of_eventually (evaluation_field_mul hS r
        (eval_at_rank_coordinate hM ρ b NoetherianSetSystem : evaluation_field hM ρ)))] with z h1 h2 h3 h4
    rw [← h2, ← exists_log_height_bound_of_monic, h4, h1, h3, mul_comm]
  have hmem : ∀ P, aeval (theta_coordinate_function M τ b) P ∈ period_function_algebra M τ b := fun P => by
    rw [period_function_algebra, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  obtain ⟨u, v, hu0, huv⟩ := hDiv' ⟨z₀, hz₀⟩ ⟨_, hmem Ps⟩ ⟨_, hmem WittCoordinateLift⟩ ⟨H, h_arg_3697 z₀ h_mem_1780, by
    filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds
      (show (⟨z₀, hz₀⟩ : period_coordinate_locus M τ b) ∈ Subtype.val ⁻¹' U from h_mem_1780)] with w hw
    rw [eval_theta_coordinate, eval_theta_coordinate]
    exact h_loc_5482 ⟨hw, w.2⟩⟩
  have hsurj : ∀ u : period_function_algebra M τ b, ∃ P,
      (u : period_coordinate_locus M τ b → ℂ) = aeval (theta_coordinate_function M τ b) P := fun u => by
    have : (u : period_coordinate_locus M τ b → ℂ) ∈ Algebra.adjoin ℂ (Set.range (theta_coordinate_function M τ b)) :=
      u.2
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  obtain ⟨matrix_index_condition, h_loc_14659⟩ := hsurj u
  obtain ⟨analytic_ideal_condition_1, h_mem_1051⟩ := hsurj v
  have h_loc_24996 : ∀ z, the_102 M τ z b ≠ 0 →
      eval (theta_coordinate_family M τ b z) Ps * eval (theta_coordinate_family M τ b z) matrix_index_condition =
        eval (theta_coordinate_family M τ b z) WittCoordinateLift * eval (theta_coordinate_family M τ b z) analytic_ideal_condition_1 := by
    intro z hz
    have := congrFun (congrArg Subtype.val huv) ⟨z, hz⟩
    simp only [MulMemClass.coe_mul, Pi.mul_apply, h_loc_14659, h_mem_1051] at this
    change aeval (theta_coordinate_function M τ b) Ps _ * _ = aeval (theta_coordinate_function M τ b) WittCoordinateLift _ * _
      at this
    simpa only [eval_theta_coordinate] using this
  have h_loc_19033 : eval (theta_coordinate_family M τ b z₀) matrix_index_condition ≠ 0 := by
    have := hu0
    rw [h_loc_14659, eval_theta_coordinate] at this
    exact this
  set ι := matrix_index_condition.support ⊕ analytic_ideal_condition_1.support
  set c : ι → ℂ := Sum.elim (fun d => matrix_index_condition.coeff d) (fun d => analytic_ideal_condition_1.coeff d)
  set h_loc_10924 : ι → MvPolynomial (Der_100 g M) L :=
    Sum.elim (fun d => monomial (d : Der_100 g M →₀ ℕ) 1) (fun _ => 0)
  set h_loc_682 : ι → MvPolynomial (Der_100 g M) L :=
    Sum.elim (fun _ => 0) (fun d => monomial (d : Der_100 g M →₀ ℕ) 1)
  have h_loc_12994 : ∀ᵐ z, the_102 M τ z b ≠ 0 := by
    have := analytic_finiteness_principle g (fun z => the_102 M τ z b) (hAn g M τ hτ b)
      ⟨z₀, hz₀⟩
    exact ae_iff.2 (by simpa using this)
  refine (exists_algebraic_relation_of_smooth_presentation hS h_loc_13232 φ hAlg (eval_at_rank_coordinate hM ρ b Qs)
    (eval_at_rank_coordinate hM ρ b NoetherianSetSystem) c (fun k => eval_at_rank_coordinate hM ρ b (h_loc_10924 k))
    (fun k => eval_at_rank_coordinate hM ρ b (h_loc_682 k)) ?_ ?_).elim fun u' huv' => ?_
  · filter_upwards [h_loc_12994, ae_of_eventually (eval_chart_section hS hb Qs),
      ae_of_eventually (eval_chart_section hS hb NoetherianSetSystem),
      ae_of_eventually ((Filter.eventually_all (ι := ι)).2 fun k =>
        eval_chart_section hS hb (h_loc_10924 k)),
      ae_of_eventually ((Filter.eventually_all (ι := ι)).2 fun k =>
        eval_chart_section hS hb (h_loc_682 k)),
      ae_of_eventually ((Filter.eventually_all (ι := ι)).2 fun k =>
        evaluation_field_function_add hS ((eval_at_rank_coordinate hM ρ b Qs : evaluation_field hM ρ) *
          (eval_at_rank_coordinate hM ρ b (h_loc_10924 k) : evaluation_field hM ρ))
          (-((eval_at_rank_coordinate hM ρ b NoetherianSetSystem : evaluation_field hM ρ) *
          (eval_at_rank_coordinate hM ρ b (h_loc_682 k) : evaluation_field hM ρ)))),
      ae_of_eventually ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_eval_neg hS ((eval_at_rank_coordinate hM ρ b NoetherianSetSystem : evaluation_field hM ρ) *
          (eval_at_rank_coordinate hM ρ b (h_loc_682 k) : evaluation_field hM ρ))),
      ae_of_eventually ((Filter.eventually_all (ι := ι)).2 fun k =>
        evaluation_field_mul hS (eval_at_rank_coordinate hM ρ b Qs : evaluation_field hM ρ)
          (eval_at_rank_coordinate hM ρ b (h_loc_10924 k) : evaluation_field hM ρ)),
      ae_of_eventually ((Filter.eventually_all (ι := ι)).2 fun k =>
        evaluation_field_mul hS (eval_at_rank_coordinate hM ρ b NoetherianSetSystem : evaluation_field hM ρ)
          (eval_at_rank_coordinate hM ρ b (h_loc_682 k) : evaluation_field hM ρ))]
      with z hz hs ht hx hy log_height_add_le_of_finrank_le hneg hm1 par_101
    have hk : ∀ k, evaluation_field_function i τ ((eval_at_rank_coordinate hM ρ b Qs * eval_at_rank_coordinate hM ρ b (h_loc_10924 k) -
        eval_at_rank_coordinate hM ρ b NoetherianSetSystem * eval_at_rank_coordinate hM ρ b (h_loc_682 k) : affine_chart_to_sections hM ρ b) :
          evaluation_field hM ρ) z =
        eval (theta_coordinate_family M τ b z) Ps * eval (theta_coordinate_family M τ b z) (map i (h_loc_10924 k)) -
        eval (theta_coordinate_family M τ b z) WittCoordinateLift * eval (theta_coordinate_family M τ b z) (map i (h_loc_682 k)) := by
      intro k
      have : ((eval_at_rank_coordinate hM ρ b Qs * eval_at_rank_coordinate hM ρ b (h_loc_10924 k) -
          eval_at_rank_coordinate hM ρ b NoetherianSetSystem * eval_at_rank_coordinate hM ρ b (h_loc_682 k) : affine_chart_to_sections hM ρ b) :
            evaluation_field hM ρ) =
          (eval_at_rank_coordinate hM ρ b Qs : evaluation_field hM ρ) *
            (eval_at_rank_coordinate hM ρ b (h_loc_10924 k) : evaluation_field hM ρ) +
          -((eval_at_rank_coordinate hM ρ b NoetherianSetSystem : evaluation_field hM ρ) *
            (eval_at_rank_coordinate hM ρ b (h_loc_682 k) : evaluation_field hM ρ)) := by
        push_cast
        ring
      rw [this, log_height_add_le_of_finrank_le k, hneg k, hm1 k, par_101 k, hs, ht, hx k, hy k]
      ring
    simp only [hk]
    rw [Fintype.sum_sum_type]
    simp only [c, h_loc_10924, h_loc_682, Sum.elim_inl, Sum.elim_inr, map_zero, mul_zero, zero_sub,
      sub_zero, map_monomial, map_one, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_coe_sort matrix_index_condition.support (fun d => matrix_index_condition.coeff d * (eval (theta_coordinate_family M τ b z) Ps *
        eval (theta_coordinate_family M τ b z) (monomial d 1))),
      Finset.sum_coe_sort analytic_ideal_condition_1.support (fun d => analytic_ideal_condition_1.coeff d * (eval (theta_coordinate_family M τ b z) WittCoordinateLift *
        eval (theta_coordinate_family M τ b z) (monomial d 1)))]
    have e1 := eval_eq_sum_coeff_mul_monomial (theta_coordinate_family M τ b z) matrix_index_condition
    have e2 := eval_eq_sum_coeff_mul_monomial (theta_coordinate_family M τ b z) analytic_ideal_condition_1
    have h := h_loc_24996 z hz
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum] at h
    rw [← sub_eq_add_neg, sub_eq_zero]
    convert h using 2 <;> ring
  · rw [Fintype.sum_sum_type]
    simp only [c, h_loc_10924, Sum.elim_inl, Sum.elim_inr, theta_ratio_polynomial_evaluation φ z₀ h_loc_8339 h_loc_5149, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero, map_monomial, map_one]
    rw [Finset.sum_coe_sort matrix_index_condition.support (fun d => matrix_index_condition.coeff d *
      eval (theta_coordinate_family M τ b z₀) (monomial d 1)), ← eval_eq_sum_coeff_mul_monomial]
    exact h_loc_19033
  obtain ⟨v', hu', huv'⟩ := huv'
  refine ⟨v', u', hu', mul_left_cancel₀ h_loc_18107 ?_⟩
  have h := congrArg Subtype.val huv'
  simp only [MulMemClass.coe_mul] at h
  calc _ = (r * (eval_at_rank_coordinate hM ρ b NoetherianSetSystem : evaluation_field hM ρ)) * (u' : _) := by ring
    _ = _ := by rw [exists_log_height_bound_of_monic, h]

end w_arith.AbelianHeights_1

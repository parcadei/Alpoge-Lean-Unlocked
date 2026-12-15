module

public import P.ThetaFrameLocus_M78757

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix MvPolynomial Filter Topology

private def derivation_frame_coordinates {g : ℕ} (M : ℕ) (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Der_100 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => s * theta_value_at_level M τ c) (fun f => s ^ matrix_size_bound_3 g * derivation_divergence M τ f)

private lemma upper_triangular_basis_matrix_apply {g : ℕ} (p : upper_triangular_indices g) (a b : Fin g) :
    upper_triangular_basis_matrix p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [upper_triangular_basis_matrix, Matrix.single_apply]

private lemma exists_upper_triangular_basis_expansion {g : ℕ} {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : ∃ t : upper_triangular_indices g → ℂ, ∑ q, t q • upper_triangular_basis_matrix q = X := by
  refine ⟨fun q => if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, upper_triangular_basis_matrix_apply]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : upper_triangular_indices g)]
    · by_cases h : a = b
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : upper_triangular_indices g)]
    · simp [hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma siegel_imaginary_identity (g : ℕ) : Siegel_1 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

private lemma siegel_convex_combination_1 {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : Siegel_1 A)
    (hB : Siegel_1 B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Siegel_1 (a • A + b • B) := by
  refine ⟨(hA.1.smul a).add (hB.1.smul b), ?_⟩
  have e : (a • A + b • B).map Complex.im = a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hB.2
  · exact (hA.2.smul ha').add_posSemidef (hB.2.posSemidef.smul hb)

private lemma differentiable_derivation_coordinates {g M : ℕ} (hθ : polynomial_relation_condition_8) (hW : polynomial_relation_condition_54)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : Siegel_1 (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, Siegel_1 (τ₀ + z • D)) ∧
    (∀ c : Der_100 g M,
      DifferentiableAt ℂ (fun z => theta_value_at_level M (τ₀ + z • D) c) z₀) ∧
    ∀ f : Frame g M, DifferentiableAt ℂ (fun z => derivation_divergence M (τ₀ + z • D) f) z₀ := by
  obtain ⟨t, ht⟩ := exists_upper_triangular_basis_expansion hD
  set σ := τ₀ + z₀ • D with hσ
  have h_loc_17868 : ∀ z : ℂ, τ₀ + z • D = upper_triangular_deformation σ ((z - z₀) • t) := by
    intro z
    have e : ∑ p, ((z - z₀) • t) p • upper_triangular_basis_matrix p = (z - z₀) • D := by
      rw [← ht, Finset.smul_sum]
      simp [mul_smul]
    rw [upper_triangular_deformation, hσ, e, sub_smul]
    abel
  have hdiff : Differentiable ℂ fun z : ℂ => (z - z₀) • t := by fun_prop
  have h0 : (z₀ - z₀) • t = 0 := by simp
  obtain ⟨ε, hε, hS, hC⟩ := hθ g M σ hz₀
  obtain ⟨ε', hε', -, hF⟩ := hW g M σ hz₀
  refine ⟨?_, fun c => ?_, fun f => ?_⟩
  · have hball : ∀ᶠ z in 𝓝 z₀, (z - z₀) • t ∈ Metric.ball (0 : upper_triangular_indices g → ℂ) ε :=
      hdiff.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds 0 hε)
    filter_upwards [hball] with z hz
    rw [h_loc_17868]
    exact hS _ (by simpa using hz)
  · have hd : DifferentiableAt ℂ (fun u => theta_value_at_level M (upper_triangular_deformation σ u) c)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hC c).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε)
    have e : (fun z => theta_value_at_level M (τ₀ + z • D) c) =
        (fun u => theta_value_at_level M (upper_triangular_deformation σ u) c) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, h_loc_17868 z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)
  · have hd : DifferentiableAt ℂ (fun u => derivation_divergence M (upper_triangular_deformation σ u) f)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hF f).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε')
    have e : (fun z => derivation_divergence M (τ₀ + z • D) f) =
        (fun u => derivation_divergence M (upper_triangular_deformation σ u) f) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, h_loc_17868 z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)

private lemma differentiable_at_aeval_1 {ι : Type*} {x : ℂ → ι → ℂ} {z₀ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun z => x z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (x z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx n)

private lemma siegel_polynomial_relation_along_line {g M : ℕ} (hθ : polynomial_relation_condition_8) (hW : polynomial_relation_condition_54)
    {P Q : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ}
    (hPQ : ∀ x ∈ theta_frame_locus g M, aeval x (P * Q) = 0) {τ₀ τ₁ : Matrix (Fin g) (Fin g) ℂ}
    (h_loc_6163 : Siegel_1 τ₀) (hτ₁ : Siegel_1 τ₁) {s₀ : ℂ} (s₁ : ℂ)
    (hP : aeval (derivation_frame_coordinates M s₀ τ₀) P ≠ 0) : aeval (derivation_frame_coordinates M s₁ τ₁) Q = 0 := by
  set D := τ₁ - τ₀ with h_arg_1973
  have hD : D.IsSymm := hτ₁.1.sub h_loc_6163.1
  set Ω : Set ℂ := {z | Siegel_1 (τ₀ + z • D)} with h_mem_2487
  have hopen : IsOpen Ω := isOpen_iff_mem_nhds.2 fun z hz => (differentiable_derivation_coordinates (M := M) hθ hW hD hz).1
  have hconv : Convex ℝ Ω := by
    intro z hz w hw a b ha hb hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have e : τ₀ + (a • z + b • w) • D = a • (τ₀ + z • D) + b • (τ₀ + w • D) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (-τ₀ i j) * hab'
    show Siegel_1 _
    rw [e]
    exact siegel_convex_combination_1 hz hw ha hb hab
  have h_loc_24996 : ∀ R : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ,
      DifferentiableOn ℂ
        (fun z => aeval (derivation_frame_coordinates M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) R) Ω := by
    intro R z hz
    obtain ⟨-, hc, hf⟩ := differentiable_derivation_coordinates (M := M) hθ hW hD hz
    have hs : DifferentiableAt ℂ (fun z : ℂ => s₀ + z * (s₁ - s₀)) z := by fun_prop
    refine (differentiable_at_aeval_1 (fun i => ?_) R).differentiableWithinAt
    rcases i with c | f
    · exact hs.mul (hc c)
    · exact (hs.pow _).mul (hf f)
  set semiring_polynomial := fun z => aeval (derivation_frame_coordinates M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) P
  set jet_eval := fun z => aeval (derivation_frame_coordinates M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) Q
  have h0 : (0 : ℂ) ∈ Ω := by simpa [h_mem_2487] using h_loc_6163
  have h1 : (1 : ℂ) ∈ Ω := by simpa [h_mem_2487, h_arg_1973] using hτ₁
  have height_bound_prod : ∀ z ∈ Ω, semiring_polynomial z * jet_eval z = 0 := by
    intro z hz
    have := hPQ (derivation_frame_coordinates M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) ⟨_, hz, _, rfl⟩
    simpa [semiring_polynomial, jet_eval, derivation_frame_coordinates] using this
  have hP0 : semiring_polynomial 0 ≠ 0 := by simpa [semiring_polynomial] using hP
  have h_loc_19607 : ∀ᶠ z in 𝓝 (0 : ℂ), semiring_polynomial z ≠ 0 :=
    ((h_loc_24996 P).differentiableAt (hopen.mem_nhds h0)).continuousAt.eventually_ne hP0
  have h_loc_23395 : jet_eval =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [h_loc_19607, hopen.mem_nhds h0] with z hz h_mem_1646
    exact (mul_eq_zero.1 (height_bound_prod z h_mem_1646)).resolve_left hz
  have house_zero_2 := ((h_loc_24996 Q).analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected h0 h_loc_23395 h1
  simpa [jet_eval, h_arg_1973] using house_zero_2

public theorem siegel_polynomial_relation_2 : polynomial_complexity_condition_4 := by
  intro hθ hW g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ) ∈ frame_relation_ideal g M := by
      rw [htop]
      exact Submodule.mem_top
    rw [frame_relation_ideal, mem_vanishingIdeal_iff] at h1
    have := h1 _ ⟨_, siegel_imaginary_identity g, 0, rfl⟩
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    simp only [frame_relation_ideal, mem_vanishingIdeal_iff] at hPQ hP ⊢
    push Not at hP
    obtain ⟨_, ⟨τ₀, h_loc_6163, s₀, rfl⟩, hx₀⟩ := hP
    rintro _ ⟨τ₁, hτ₁, s₁, rfl⟩
    exact siegel_polynomial_relation_along_line hθ hW hPQ h_loc_6163 hτ₁ s₁ hx₀

end w_arith.AbelianHeights_1

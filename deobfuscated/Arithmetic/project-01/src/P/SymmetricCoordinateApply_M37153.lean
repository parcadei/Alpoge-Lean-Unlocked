module
public import P.PeriodFrameValue_M35908

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private def upper_entry (Δ : Matrix (Fin g) (Fin g) ℂ) : upper_triangular_indices g → ℂ :=
  fun p => if p.1.1 = p.1.2 then Δ p.1.1 p.1.1 / 2 else Δ p.1.1 p.1.2

private theorem symmetric_coordinate_apply (p : upper_triangular_indices g) (i j : Fin g) :
    upper_triangular_basis_matrix p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [upper_triangular_basis_matrix, Matrix.single_apply]

private theorem sum_upper_entries_smul_basis {Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) :
    ∑ p, upper_entry Δ p • upper_triangular_basis_matrix p = Δ := by
  ext i j
  rw [Matrix.sum_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [upper_entry, symmetric_coordinate_apply, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ _ eva_108
      simp only [Matrix.smul_apply, symmetric_coordinate_apply, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact absurd hab (not_le.2 h)
      · rintro ⟨rfl, rfl⟩
        exact eva_108 rfl
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [upper_entry, symmetric_coordinate_apply]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ _ eva_108
      simp only [Matrix.smul_apply, symmetric_coordinate_apply, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact eva_108 rfl
      · rintro ⟨rfl, rfl⟩
        exact eva_108 rfl
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [upper_entry, symmetric_coordinate_apply, h.ne, h.ne', hΔ.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ _ eva_108
      simp only [Matrix.smul_apply, symmetric_coordinate_apply, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact eva_108 rfl
      · rintro ⟨rfl, rfl⟩
        exact absurd hab (not_le.2 h)
    · simp

private theorem eventually_siegel_and_differentiable (hs : mv_polynomial_elimination_hypothesis) (M : ℕ)
    {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) (z₀ w : Fin g → ℂ) {μ₀ : ℂ}
    (h₀ : Siegel_1 (τ₀ + μ₀ • Δ)) :
    ∀ᶠ μ in 𝓝 μ₀, Siegel_1 (τ₀ + μ • Δ) ∧ ∀ c : Der_100 g M,
      DifferentiableAt ℂ (fun ν => the_102 M (τ₀ + ν • Δ) (z₀ + ν • w) c) μ := by
  obtain ⟨ε, hε0, hε, hθ⟩ := hs g M _ h₀
  let T : ℂ → (upper_triangular_indices g → ℂ) × (Fin g → ℂ) := fun ν => ((ν - μ₀) • upper_entry Δ, z₀ + ν • w)
  have h_loc_84 : ∀ ν, upper_triangular_deformation (τ₀ + μ₀ • Δ) (T ν).1 = τ₀ + ν • Δ := by
    intro ν
    have e : ∑ p, ((ν - μ₀) • upper_entry Δ) p • upper_triangular_basis_matrix p = (ν - μ₀) • Δ := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, sum_upper_entries_smul_basis hΔ]
    change τ₀ + μ₀ • Δ + ∑ p, ((ν - μ₀) • upper_entry Δ) p • upper_triangular_basis_matrix p = _
    rw [e, sub_smul]
    abel
  have hT : Differentiable ℂ T := by
    intro ν
    exact (((differentiableAt_id).sub_const μ₀).smul_const _).prodMk
      ((differentiableAt_const _).add ((differentiableAt_id).smul_const _))
  have hO : IsOpen (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have adj_101 : T μ₀ ∈ Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    simp [T, hε0]
  filter_upwards [hT.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds adj_101)] with ν hν
  refine ⟨?_, fun c => ?_⟩
  · rw [← h_loc_84]
    exact hε _ (by simpa using (Set.mem_prod.1 hν).1)
  · have hd := ((hθ c).differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hν)
    refine (hd.comp ν (hT ν)).congr_of_eventuallyEq (Eventually.of_forall fun ν' => ?_)
    change _ = the_102 M (upper_triangular_deformation (τ₀ + μ₀ • Δ) (T ν').1) (T ν').2 c
    rw [h_loc_84]

private theorem differentiable_at_aeval_1 {σ : Type} {x : ℂ → σ → ℂ} {μ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun ν => x ν i) μ) (P : MvPolynomial σ ℂ) :
    DifferentiableAt ℂ (fun ν => aeval (x ν) P) μ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx i)

private def theta_parameter_family (M : ℕ) (s r : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Der_100 g M ⊕ Der_100 g M → ℂ :=
  Sum.elim (s • period_coordinate_value M τ) (r • fun c => the_102 M τ z c)

private theorem eventually_siegel_along_line (hs : mv_polynomial_elimination_hypothesis) (M : ℕ)
    {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) (s₀ s₁ r₀ r₁ : ℂ) (z₀ w : Fin g → ℂ)
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) {μ₀ : ℂ}
    (h₀ : Siegel_1 (τ₀ + μ₀ • Δ)) :
    ∀ᶠ μ in 𝓝 μ₀, Siegel_1 (τ₀ + μ • Δ) ∧ DifferentiableAt ℂ (fun ν => aeval
      (theta_parameter_family M (s₀ + ν * s₁) (r₀ + ν * r₁) (τ₀ + ν • Δ) (z₀ + ν • w)) P) μ := by
  filter_upwards [eventually_siegel_and_differentiable hs M hΔ z₀ w h₀,
    eventually_siegel_and_differentiable hs M hΔ 0 0 h₀] with μ hμ hμ'
  refine ⟨hμ.1, differentiable_at_aeval_1 (fun i => ?_) P⟩
  rcases i with c | c
  · have := ((differentiableAt_const s₀).add ((differentiableAt_id).mul_const s₁)).mul (hμ'.2 c)
    simp only [smul_zero, add_zero] at this
    exact this
  · have := ((differentiableAt_const r₀).add ((differentiableAt_id).mul_const r₁)).mul (hμ.2 c)
    exact this

private theorem convex_siegel_line_preimage_1 {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (h_loc_6163 : τ₀.IsSymm)
    (hΔ : Δ.IsSymm) : Convex ℝ {μ : ℂ | Siegel_1 (τ₀ + μ • Δ)} := by
  intro a ha b hb u v hu wed_100 huv
  refine ⟨h_loc_6163.add (hΔ.smul _), ?_⟩
  have e : (τ₀ + (u • a + v • b) • Δ).map Complex.im =
      u • (τ₀ + a • Δ).map Complex.im + v • (τ₀ + b • Δ).map Complex.im := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re]
    linear_combination (-(τ₀ i j).im) * huv
  rw [e]
  rcases hu.eq_or_lt with rfl | hu'
  · rw [zero_add] at huv
    subst huv
    simpa using hb.2
  · exact (ha.2.smul hu').add_posSemidef (hb.2.posSemidef.smul wed_100)

private theorem siegel_imaginary_identity : Siegel_1 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem differential_polynomial_condition_holds : polynomial_divisibility_condition := by
  intro hs g M
  have hmem : ∀ {s r : ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ}, Siegel_1 τ →
      theta_parameter_family M s r τ z ∈ paired_coordinate_locus g M := fun {s r τ z} hτ => ⟨τ, hτ, z, s, r, rfl⟩
  refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) ∈
        rank_relation_ideal g M := htop ▸ Submodule.mem_top
    simp only [rank_relation_ideal, mem_vanishingIdeal_iff] at h1
    simpa using h1 _ (hmem (s := 0) (r := 0) (z := 0) siegel_imaginary_identity)
  · rw [or_iff_not_imp_left]
    intro hP
    simp only [rank_relation_ideal, mem_vanishingIdeal_iff, not_forall] at hP hPQ ⊢
    obtain ⟨x₁, ⟨τ₁, hτ₁, z₁, s₁, r₁, rfl⟩, hx₁⟩ := hP
    rintro x ⟨τ, hτ, z, s, r, rfl⟩
    have hΔ : (τ - τ₁).IsSymm := hτ.1.sub hτ₁.1
    let L : ℂ → Der_100 g M ⊕ Der_100 g M → ℂ := fun ν =>
      theta_parameter_family M (s₁ + ν * (s - s₁)) (r₁ + ν * (r - r₁)) (τ₁ + ν • (τ - τ₁))
        (z₁ + ν • (z - z₁))
    let D : Set ℂ := {μ | Siegel_1 (τ₁ + μ • (τ - τ₁))}
    have hL : ∀ (R : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) μ, μ ∈ D →
        ∀ᶠ ν in 𝓝 μ, ν ∈ D ∧ DifferentiableAt ℂ (fun ν => aeval (L ν) R) ν :=
      fun R μ h => eventually_siegel_along_line hs M hΔ s₁ (s - s₁) r₁ (r - r₁) z₁ (z - z₁) R h
    have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun μ h => (hL Q μ h).mono fun _ h => h.1
    have h_loc_16574 : DifferentiableOn ℂ (fun ν => aeval (L ν) Q) D :=
      fun μ h => (hL Q μ h).self_of_nhds.2.differentiableWithinAt
    have h0 : (0 : ℂ) ∈ D := by simpa [D] using hτ₁
    have h1 : (1 : ℂ) ∈ D := by simpa [D] using hτ
    have exi_115 : (fun ν => aeval (L ν) Q) =ᶠ[𝓝 0] 0 := by
      have eva_108 : ∀ᶠ ν in 𝓝 (0 : ℂ), aeval (L ν) P ≠ 0 :=
        (hL P 0 h0).self_of_nhds.2.continuousAt.eventually_ne (by simpa [L, theta_parameter_family] using hx₁)
      filter_upwards [eva_108, hD.mem_nhds h0] with ν hν h_arg_11
      have h := hPQ (L ν) (hmem h_arg_11)
      rw [map_mul] at h
      exact (mul_eq_zero.1 h).resolve_left hν
    have h := (h_loc_16574.analyticOnNhd hD).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_siegel_line_preimage_1 hτ₁.1 hΔ).isPreconnected h0 exi_115 h1
    simpa [L, theta_parameter_family] using h

end w_arith.AbelianHeights_1

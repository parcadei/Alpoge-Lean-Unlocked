module
public import P.PolynomialRelationCondition_M49949

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem exists_upper_triangular_expansion (D : Matrix (Fin g) (Fin g) ℂ) (hD : D.IsSymm) :
    ∃ v : upper_triangular_indices g → ℂ, ∑ p, v p • upper_triangular_basis_matrix p = D := by
  refine ⟨fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.2 / 2 else D p.1.1 p.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : upper_triangular_indices g)]
  · rcases lt_trichotomy a b with h | rfl | h
    · simp [upper_triangular_basis_matrix, min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp only [upper_triangular_basis_matrix, min_self, max_self, ite_true, Matrix.smul_apply,
        Matrix.add_apply, single_apply, and_self, smul_eq_mul]
      ring
    · simp [upper_triangular_basis_matrix, min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hD.apply b a]
  · rintro ⟨⟨i, j⟩, hij⟩ - hp
    have h1 : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_left hij, max_eq_right hij]))
    have h2 : ¬(j = a ∧ i = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_right hij, max_eq_left hij]))
    simp [upper_triangular_basis_matrix, h1, h2]
  · simp

private theorem siegel_convex_combination {A B : Matrix (Fin g) (Fin g) ℂ} (hA : Siegel_1 A)
    (hB : Siegel_1 B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Siegel_1 ((a : ℂ) • A + (b : ℂ) • B) := by
  unfold Siegel_1 at *
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, submodule_independence⟩ := hB
  refine ⟨(hA1.smul _).add (hB1.smul _), ?_⟩
  have is_unit_of_matrix_base_change : ((a : ℂ) • A + (b : ℂ) • B).map Complex.im =
      a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [is_unit_of_matrix_base_change]
  rcases ha.lt_or_eq with ha' | rfl
  · exact (hA2.smul ha').add_posSemidef (submodule_independence.posSemidef.smul hb)
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using submodule_independence

private theorem convex_siegel_line (τ₀ D : Matrix (Fin g) (Fin g) ℂ) :
    Convex ℝ {z : ℂ | Siegel_1 (τ₀ + z • D)} := by
  intro x hx y hy a b ha hb hab
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have key : τ₀ + (a • x + b • y) • D = (a : ℂ) • (τ₀ + x • D) + (b : ℂ) • (τ₀ + y • D) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(τ₀ i j)) * hab'
  rw [Set.mem_ofPred_eq, key]
  exact siegel_convex_combination hx hy ha hb hab

private theorem siegel_imaginary_identity : Siegel_1 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [h]
  exact PosDef.one

private theorem differentiable_at_theta_line (hS : polynomial_relation_condition_8) (M : ℕ)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : Siegel_1 (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, Siegel_1 (τ₀ + z • D)) ∧
      ∀ c : Der_100 g M,
        DifferentiableAt ℂ (fun z => theta_value_at_level M (τ₀ + z • D) c) z₀ := by
  obtain ⟨v, wed_100⟩ := exists_upper_triangular_expansion D hD
  obtain ⟨ε, hε, hball, hC⟩ := hS g M _ hz₀
  have h_loc_17868 : ∀ z : ℂ, τ₀ + z • D = upper_triangular_deformation (τ₀ + z₀ • D) ((z - z₀) • v) := by
    intro z
    have hsum : ∑ p, ((z - z₀) • v) p • upper_triangular_basis_matrix p = (z - z₀) • D := by
      rw [← wed_100, Finset.smul_sum]
      simp [smul_smul]
    unfold upper_triangular_deformation
    rw [hsum, sub_smul]
    abel
  have hdl : Differentiable ℂ fun z : ℂ => (z - z₀) • v := by fun_prop
  have hmem : ∀ᶠ z in 𝓝 z₀, (z - z₀) • v ∈ Metric.ball (0 : upper_triangular_indices g → ℂ) ε := by
    refine hdl.continuous.continuousAt.eventually_mem ?_
    simpa using Metric.ball_mem_nhds (0 : upper_triangular_indices g → ℂ) hε
  refine ⟨hmem.mono fun z hz => ?_, fun c => ?_⟩
  · rw [h_loc_17868 z]
    exact hball _ (mem_ball_zero_iff.mp hz)
  · have hd : DifferentiableAt ℂ (fun t => theta_value_at_level M (upper_triangular_deformation (τ₀ + z₀ • D) t) c)
        ((z₀ - z₀) • v) := by
      rw [sub_self, zero_smul]
      exact ((hC c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero
    have heq : (fun z => theta_value_at_level M (τ₀ + z • D) c) =
        (fun t => theta_value_at_level M (upper_triangular_deformation (τ₀ + z₀ • D) t) c) ∘ fun z => (z - z₀) • v := by
      funext z
      simp only [Function.comp_apply, ← h_loc_17868 z]
    rw [heq]
    exact hd.comp z₀ (hdl z₀)

private theorem differentiable_at_aeval {ι : Type*} (F : ℂ → ι → ℂ) {z₀ : ℂ}
    (hF : ∀ i, DifferentiableAt ℂ (fun z => F z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (F z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    fun_prop
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    fun_prop

theorem polynomial_differential_bound : polynomial_elimination_condition_47 := by
  intro hS g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Der_100 g M) ℂ) ∈ theta_relation_ideal g M := by
      rw [htop]
      exact Submodule.mem_top
    have hmem : period_coordinate_value M (I • (1 : Matrix (Fin g) (Fin g) ℂ)) ∈ derivation_coordinate_locus g M :=
      ⟨_, siegel_imaginary_identity, 1, by simp⟩
    have := (mem_vanishingIdeal_iff.mp h1) _ hmem
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    unfold theta_relation_ideal at hP hPQ ⊢
    rw [mem_vanishingIdeal_iff] at hP hPQ ⊢
    push Not at hP
    obtain ⟨x₀, ⟨τ₀, h_loc_6163, s₀, rfl⟩, hx₀⟩ := hP
    rintro x ⟨τ₁, hτ₁, s₁, rfl⟩
    set D := τ₁ - τ₀ with h_arg_1973
    have hD : D.IsSymm := hτ₁.1.sub h_loc_6163.1
    set Ω : Set ℂ := {z : ℂ | Siegel_1 (τ₀ + z • D)} with h_mem_2487
    let F : ℂ → Der_100 g M → ℂ := fun z c =>
      (s₀ + z * (s₁ - s₀)) * theta_value_at_level M (τ₀ + z • D) c
    have h_mem_60 : ∀ z ∈ Ω, F z ∈ derivation_coordinate_locus g M := fun z hz =>
      ⟨τ₀ + z • D, hz, s₀ + z * (s₁ - s₀), by funext c; simp [F, period_coordinate_value]⟩
    have h_diff_80 : ∀ z ∈ Ω, ∀ c, DifferentiableAt ℂ (fun w => F w c) z := by
      intro z hz c
      exact ((differentiableAt_const s₀).add (differentiableAt_id.mul_const _)).mul
        ((differentiable_at_theta_line hS M hD hz).2 c)
    have hopen : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun z hz => (differentiable_at_theta_line hS M hD hz).1
    have h0 : (0 : ℂ) ∈ Ω := by simpa [h_mem_2487] using h_loc_6163
    have h1 : (1 : ℂ) ∈ Ω := by simpa [h_mem_2487, h_arg_1973] using hτ₁
    have hF0 : F 0 = s₀ • period_coordinate_value M τ₀ := by funext c; simp [F, period_coordinate_value]
    have dimension_eq : F 1 = s₁ • period_coordinate_value M τ₁ := by funext c; simp [F, period_coordinate_value, h_arg_1973]
    have house_zero_2 : ∀ z ∈ Ω, aeval (F z) P * aeval (F z) Q = 0 := by
      intro z hz
      have h := hPQ (F z) (h_mem_60 z hz)
      rwa [map_mul] at h
    have hfne : ∀ᶠ z in 𝓝 (0 : ℂ), aeval (F z) P ≠ 0 :=
      (differentiable_at_aeval F (h_diff_80 0 h0) P).continuousAt.eventually_ne (by rwa [hF0])
    have exi_115 : (fun z => aeval (F z) Q) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hopen.mem_nhds h0, hfne] with z hz hfz
      exact (mul_eq_zero.mp (house_zero_2 z hz)).resolve_left hfz
    have hdiff : DifferentiableOn ℂ (fun z => aeval (F z) Q) Ω := fun z hz =>
      (differentiable_at_aeval F (h_diff_80 z hz) Q).differentiableWithinAt
    have szp_100 := (hdiff.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_siegel_line τ₀ D).isPreconnected h0 exi_115
    simpa [dimension_eq] using szp_100 h1

end w_arith.AbelianHeights_1

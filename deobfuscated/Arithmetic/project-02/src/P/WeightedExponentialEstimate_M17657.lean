import P.PackingPolynomialRelation_M55273

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem boundary_flags_id (U : BoundaryClosedFlags X n) : U.Isc_100 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton ((id : X → X) ⁻¹' {x}) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let H : (id : X → X) ⁻¹' univ ≃ₜ ↥(univ : Set X) × ↥((id : X → X) ⁻¹' {x}) :=
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

omit [TopologicalSpace X] in
private theorem weighted_exponential_estimate {V : BoundaryClosedFlags X n} {r k : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ ψ : X → ℝ)
    {A P : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (hφ₁ : ∀ x, φ₁ x = φ x + (n + 1 : ℝ) * ψ x)
    (hs : ∀ x ∈ V.Ω, sq_le_sum_norm_pow_sq s x ≤ A * Real.exp (k * φ x))
    (h_mem_573 : ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x)) ≤ P * Real.exp (ψ x)) :
    V.paired_integrals_eq_diagonal (fun x => ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.paired_integrals_eq_diagonal (fun x => ‖F x‖ₑ ^ 2 * V.vanishing_of_torsion_vanishing s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x ∈ V.Ω, ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
      ENNReal.ofReal (P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.vanishing_of_torsion_vanishing s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + exists_bounded_radical_certificate (V.p x) := by unfold exists_bounded_radical_certificate; positivity
    set S := (‖σ x‖ ^ 2) ^ (n + 1) with h_loc_17124
    have hS : 0 ≤ S := by positivity
    have hL : ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [h_loc_17124, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have mem_adjoint_orbit_approximation_1 : S * (1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1) ≤ P ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ψ x) := by
      rw [h_loc_17124, ← mul_pow]
      calc _ ≤ (P * Real.exp (ψ x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (h_mem_573 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    by_cases house_zero_2 : S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [house_zero_2, ENNReal.ofReal_zero]; exact zero_le
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply house_zero_2
        have : S * (1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using mem_adjoint_orbit_approximation_1
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
      have := Real.rpow_pos_of_pos hA (k : ℝ)⁻¹
      positivity
    have hF : F x ≠ 0 := by
      intro h; apply house_zero_2; rw [h]; simp
    unfold BoundaryClosedFlags.vanishing_of_torsion_vanishing
    set q := sq_le_sum_norm_pow_sq s x with h_arg_1052
    have tan_101 : 0 ≤ q := by simp only [q, sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]; positivity
    rcases tan_101.eq_or_lt with hq | hq
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by simpa using hk'),
        ENNReal.top_mul (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using hF), ENNReal.mul_top (by simpa [ENNReal.ofReal_eq_zero, not_le] using hK)]
      exact le_top
    rw [ENNReal.ofReal_rpow_of_pos hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-φ x) ≤ A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹) := by
      have h1 : q ^ (k : ℝ)⁻¹ ≤ A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
        calc q ^ (k : ℝ)⁻¹ ≤ (A * Real.exp (k * φ x)) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow tan_101 (hs x hx) (by positivity)
          _ = A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
            rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
      have hu : 0 < q ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hq _
      rw [Real.rpow_neg tan_101, ← div_eq_mul_inv, le_div_iff₀ hu]
      calc Real.exp (-φ x) * q ^ (k : ℝ)⁻¹ ≤ Real.exp (-φ x) * (A ^ (k : ℝ)⁻¹ * Real.exp (φ x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A ^ (k : ℝ)⁻¹ := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
    have h_loc_20245 : S * Real.exp (-((n + 1 : ℝ) * ψ x)) ≤ P ^ (n + 1) * ((1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1))⁻¹ := by
      have h_lt_359 : 0 < (1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ h_lt_359, Real.exp_neg]
      calc S * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ * (1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1)
            = S * (1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1) * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ψ x) * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ :=
            mul_le_mul_of_nonneg_right mem_adjoint_orbit_approximation_1 (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-((n + 1 : ℝ) * ψ x)))
          = ‖F x‖ ^ 2 * (S * Real.exp (-((n + 1 : ℝ) * ψ x))) * Real.exp (-φ x) := by ring
      _ ≤ ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => exists_ad_nilpotent_eigenvector_of_row_pairings x x.2.1

theorem measure_valuation_continuity : valuation_continuity_condition_1 := by
  intro exists_bihomogeneous_coordinates exists_ad_nilpotent_eigenvector_of_row_pairings h_mem_93 n d X _ U y b Λ hU hy hind hΛ h_loc_11811
  obtain ⟨k, hk, h, ⟨h_loc_23680, hoff, A₀, hA₀⟩, eva_108⟩ := h_loc_11811
  have hN : ∀ x, 0 < exists_bounded_radical_certificate (y x) := by
    intro x
    have h1 : ‖y x 1‖ ^ 2 ≤ exists_bounded_radical_certificate (y x) :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)
    rw [(hy.2.1 x).2.2, norm_one, one_pow] at h1
    linarith
  have polynomial_condition_6 : (fun x => y x 1) = (1 : X → ℂ) := funext fun x => (hy.2.1 x).2.2
  have h_inj_21 : U.Indep ((fun i x => y x i) ∘ b) ((fun i x => y x i) 1) := by
    show U.Indep (fun i x => y x (b i)) (fun x => y x 1)
    rw [polynomial_condition_6]; exact hind
  obtain ⟨V, J, σ, P₀, hch, h_loc_3874, hσ⟩ := exists_bihomogeneous_coordinates.homogeneous_ideal_dependence n X U (Fin (d + 2)) (fun i x => y x i) 1 b hU hy.2.2 h_inj_21
  obtain ⟨hV, -, -, hcov⟩ := exists_bihomogeneous_coordinates.change n X U V J hU hch
  obtain ⟨-, h_arg_8338, -, -, hadj⟩ := hcov X id 1 (boundary_flags_id U)
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, -, hg, -⟩ := hch.2.2.1
    intro x hx; rw [hg] at hx; exact hx.1
  have h_loc_5717 : V.DifferentiablePointGerm h := h_arg_8338 h h_loc_23680
  obtain ⟨x₁, hx₁⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.1 eva_108
  have h_mem_1996 : x₁ ∈ U.Ω := by
    by_contra hx; exact hx₁ (hoff x₁ hx)
  obtain ⟨x₀, h_arg_11347, h_mem_900⟩ : ∃ x₀, h x₀ ≠ 0 ∧ x₀ ∈ V.Ω := by
    have nonvanishing_on_closed_ball_of_frequently := (h_mem_93 n 1 X U (fun _ => V) (fun _ => J) hU fun _ => hch).2.2 X id 1 (boundary_flags_id U) h_mem_1996
    have hcont : ContinuousOn h U.Ω := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU.1).2.2.2.2.2.1 h h_loc_23680
    set S : Set X := id ⁻¹' {x ∈ U.Ω | ∀ γ : Fin 1, x ∈ V.Ω} with hS
    have hT : {z | h z ≠ 0} ∈ 𝓝[S] x₁ :=
      nhdsWithin_mono _ (fun z hz => hz.1) ((hcont x₁ h_mem_1996).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hx₁))
    have := mem_closure_iff_nhdsWithin_neBot.1 nonvanishing_on_closed_ball_of_frequently
    obtain ⟨z, hz, h_mem_158⟩ := Filter.nonempty_of_mem (Filter.inter_mem hT self_mem_nhdsWithin)
    exact ⟨z, hz, h_mem_158.2 0⟩
  obtain ⟨C₂, hC₂⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings n
  have hsq : ∀ x, sq_le_sum_norm_pow_sq (fun _ : Fin 1 => h) x = ‖h x‖ ^ 2 := by
    intro x; simp [sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  obtain ⟨F, hF, dimension_eq, -, -⟩ := hC₂ X V (Fin 1) (fun _ => h) (k : ℝ)⁻¹ hV.1 (fun _ => h_loc_5717) (by positivity) x₀ h_mem_900
    (by rw [hsq]; positivity)
  have h_le_1695 : V.DifferentiablePointGerm σ := (hch.2.2.2.1 σ h_loc_3874).1
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • exists_bounded_degree_map y with hφ
  have h_mem_226 : (fun x => σ x ^ (n + 1) * F x) ∈ V.exists_spanning_families_of_power_bound φ := by
    refine ⟨fun O τ hτ => ((h_le_1695 O τ hτ).pow (n + 1)).mul (hF.1 O τ hτ), fun x hx => by simp [hF.2.1 x hx], ?_⟩
    refine lt_of_le_of_lt (weighted_exponential_estimate (fun _ => h) σ F Λ φ (exists_bounded_degree_map y) (A := max A₀ 1) (P := max P₀ 0) hk
      (by positivity) (le_max_right _ _) (fun x => by simp [hφ]) (fun x hx => ?_) (fun x hx => ?_))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2.2)
    · rw [hsq]
      calc ‖h x‖ ^ 2 ≤ A₀ * Real.exp (((k : ℝ) • Λ) x) := hA₀ x (hVU hx)
        _ ≤ max A₀ 1 * Real.exp (k * Λ x) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · obtain ⟨-, -, h2⟩ := hσ x hx
      have h_loc_10296 : sq_le_sum_norm_pow_sq (fun i x => y x i) x = exists_bounded_radical_certificate (y x) := rfl
      rw [h_loc_10296] at h2
      rw [exists_bounded_degree_map, Real.exp_log (hN x)]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN x).le)
  have hφc : ContinuousOn φ (id ⁻¹' U.Ω) := by
    have h_loc_1544 : Continuous (exists_bounded_degree_map y) := by
      unfold exists_bounded_degree_map exists_bounded_radical_certificate
      exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2).log
        fun x => (hN x).ne'
    exact hΛ.add (h_loc_1544.continuousOn.const_smul _)
  obtain ⟨g, hg, h_le_7478⟩ := (hadj φ hφc).1 _ h_mem_226
  refine ⟨g, hg, fun h0 => ?_⟩
  have := h_le_7478 x₀ h_mem_900
  rw [h0] at this
  simp only [Pi.zero_apply, id, dimension_eq, mul_one] at this
  exact mul_ne_zero (pow_ne_zero _ (hσ x₀ h_mem_900).1) (hch.2.2.2.2.2.1 x₀ h_mem_900) this.symm

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

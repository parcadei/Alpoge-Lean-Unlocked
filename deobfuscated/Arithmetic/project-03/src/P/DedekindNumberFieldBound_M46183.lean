module
public import P.DedekindExtensionCondition_M18511

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private lemma proportional_of_common_generator {L E W : Type} [Field L] [Field E] [Algebra L E]
    [AddCommGroup W] [Module E W] {ω ω' h_loc_16306 : W} {a a' : L} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : ω = algebraMap L E a • h_loc_16306) (h' : ω' = algebraMap L E a' • h_loc_16306) :
    ∃ b : L, b ≠ 0 ∧ ω = algebraMap L E b • ω' := by
  refine ⟨a / a', div_ne_zero ha ha', ?_⟩
  rw [h, h', smul_smul, ← map_mul, div_mul_cancel₀ a ha']

private lemma theta_scalar_lower_bound {g M : ℕ} {L : Type} [Field L] {i : L →+* ℂ}
    {y : Der_100 g M → L} {τ : Matrix (Fin g) (Fin g) ℂ} {infinite_place_bounds_1 : ℂ} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (h_ne_zero_697 : theta_value_at_level M τ = infinite_place_bounds_1 • (i ∘ y))
    (hei_109 : b₀ ≤ (⨆ c, ‖theta_value_at_level M τ c‖) ^ 4 * (τ.map Complex.im).det) : infinite_place_bounds_1 ≠ 0 := by
  rintro rfl
  rw [h_ne_zero_697] at hei_109
  simp only [zero_smul, Pi.zero_apply, norm_zero, Real.iSup_const_zero] at hei_109
  norm_num at hei_109
  linarith

theorem dedekind_number_field_bound_7 : arithmetic_frame_condition_2 := by
  intro h_loc_8082 hNF h_loc_20356 hTS hTR g
  obtain ⟨M₁, hM₁, h_arg_9999⟩ := hNF g
  obtain ⟨M₂, hM₂, h_arg_3822⟩ := h_loc_20356 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM height_ratio_le τ hτ L _ _ i y h_loc_758 hζ h_loc_20176 F _ _ ρ hcone m m' hm hm'
  obtain ⟨N₁, δ, b₀, -, hb₀, -, hei_109, hconst, -, hsep⟩ :=
    h_arg_3822 M hM (dvd_trans (dvd_mul_left M₂ M₁) height_ratio_le)
  obtain ⟨m₀, hm₀⟩ := h_arg_9999 M hM (dvd_trans (dvd_mul_right M₁ M₂) height_ratio_le) τ hτ L i y h_loc_758 hζ F ρ
    hcone
  obtain ⟨infinite_place_bounds_1, h_ne_zero_697⟩ := h_loc_758
  have hε : rank_condition_coefficient (g := g) M 1 = fun _ => 1 := funext ((hTS g M hM 1).2.2)
  have exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [hTR]; exact hcone
  have h_loc_23040 := hm₀ i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
    (fun c => ((hTS g M hM 1).2.1 c).symm) τ infinite_place_bounds_1 hτ (by rw [hε]; exact exists_det_difference_representation)
    (by funext c; simp only [hε, Equiv.refl_apply, one_mul]; exact congrFun h_ne_zero_697 c)
  rw [hε] at h_loc_23040
  have h_ne_zero_225 : infinite_place_bounds_1 ≠ 0 := theta_scalar_lower_bound hb₀ h_ne_zero_697 (hei_109 τ hτ)
  have hc₀ : infinite_place_bounds_1 ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ h_ne_zero_225) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnorm : ∀ c : Der_100 g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => norm_one
  have h_loc_24606 := hsep τ hτ L i y ⟨infinite_place_bounds_1, h_ne_zero_697⟩ F ρ hcone i τ (Equiv.refl _) (fun _ => 1) hτ hnorm exists_det_difference_representation
  have hconst' := hconst τ hτ L i y ⟨infinite_place_bounds_1, h_ne_zero_697⟩ hζ h_loc_20176 F ρ hcone i τ (Equiv.refl _) (fun _ => 1)
    hτ hnorm exists_det_difference_representation
  obtain ⟨a, ha, parabolic_automorphism_of_scale⟩ :=
    h_loc_8082 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m m₀ _ hτ hnorm exists_det_difference_representation h_loc_24606 hconst' hc₀
      h_loc_23040 hm
  obtain ⟨a', ha', h_le_2030⟩ :=
    h_loc_8082 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m' m₀ _ hτ hnorm exists_det_difference_representation h_loc_24606 hconst' hc₀
      h_loc_23040 hm'
  exact proportional_of_common_generator ha ha' parabolic_automorphism_of_scale h_le_2030

end w_arith.AbelianHeights_1

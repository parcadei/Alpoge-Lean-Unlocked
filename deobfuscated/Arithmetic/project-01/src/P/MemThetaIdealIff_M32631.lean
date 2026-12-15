module
public import P.PolynomialArithmeticConstraint_M38771

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private theorem mem_theta_ideal_iff {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Der_100 g M) L) :
    P ∈ period_relation_ideal L i τ M ↔
      ∀ z, eval (fun c => the_102 M τ z c) (P.map i) = 0 := by
  rw [period_relation_ideal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => the_102 M τ z c) P
  rw [MvPolynomial.coe_eval₂Hom, Pi.zero_apply, MvPolynomial.eval_map]
  exact Eq.congr_left h

private theorem shift_derivation_index_one (hM : 0 < M) (c : Der_100 g M) :
    shift_derivation_index hM 1 c = c := by
  refine Prod.ext rfl (funext fun j => Fin.ext ?_)
  simp [shift_derivation_index, Nat.mod_eq_of_lt (c.2 j).isLt]

private theorem rank_condition_coefficient_one (c : Der_100 g M) : rank_condition_coefficient M 1 c = 1 := by
  simp [rank_condition_coefficient, Nat.div_eq_of_lt (c.2 _).isLt]

private theorem map_level_coeff_one (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (φ : ℂ ≃+* ℂ) (hφ : ∀ a, φ (i a) = i a) :
    φ (complex_level_coefficient M 1) = complex_level_coefficient M 1 := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero _ hM.ne'
  have hi : IsPrimitiveRoot (i ζ) (M ^ 2) := hζ.map_of_injective i.injective
  have he : IsPrimitiveRoot (complex_level_coefficient M 1) (M ^ 2) := by
    have := Complex.isPrimitiveRoot_exp (M ^ 2) hM2
    simpa [complex_level_coefficient, mul_div_assoc] using this
  have : NeZero (M ^ 2) := ⟨hM2⟩
  obtain ⟨j, -, hj⟩ := hi.eq_pow_of_pow_eq_one he.pow_eq_one
  rw [← hj, ← map_pow, hφ]

variable (M) in
private theorem period_matrix_group_relation (hM : 0 < M)
    (h_loc_11407 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → theta_value_at_level M τ ≠ 0)
    (hC : positive_level_condition g M hM) (hS : siegel_action_of_period_relation g M)
    (hR : ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      matrix_congruence_condition_1 M γ → Siegel_1 τ →
        period_relation_ideal ℂ (RingHom.id ℂ) (siegel_action γ τ) M = period_relation_ideal ℂ (RingHom.id ℂ) τ M)
    (hD : height_parameter_condition_2) : genus_measure_bound g M := by
  intro τ hτ L _ _ i y hy hζ
  obtain ⟨infinite_place_bounds_1, h_ne_zero_697⟩ := hy
  have h_loc_9197 : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) →
      ∀ P ∈ period_relation_ideal ℂ (RingHom.id ℂ) τ M,
        P.map (φ : ℂ →+* ℂ) ∈ period_relation_ideal ℂ (RingHom.id ℂ) τ M := by
    intro φ hφ P hP
    obtain ⟨τ', κ, hτ', hθ, hrel⟩ := hC φ 1 (Nat.coprime_one_left M)
      (by simpa using map_level_coeff_one hM i hζ φ hφ) (Equiv.refl _)
      (fun c => (shift_derivation_index_one hM c).symm) τ hτ
    simp only [rank_condition_coefficient_one, one_mul, Equiv.refl_apply] at hθ hrel
    have h_loc_10794 : theta_value_at_level M τ' = (κ * φ infinite_place_bounds_1) • (i ∘ y) := by
      funext c
      have := congrFun hθ c
      rw [h_ne_zero_697] at this
      simpa [hφ, mul_assoc] using this
    have h_ne_zero_225 : infinite_place_bounds_1 ≠ 0 := by
      rintro rfl
      exact h_loc_11407 τ hτ (by simpa using h_ne_zero_697)
    have h_loc_758 : theta_value_at_level M τ' = (κ * φ infinite_place_bounds_1 / infinite_place_bounds_1) • theta_value_at_level M τ := by
      rw [h_loc_10794, h_ne_zero_697, smul_smul, div_mul_cancel₀ _ h_ne_zero_225]
    have eva_108 : κ * φ infinite_place_bounds_1 / infinite_place_bounds_1 ≠ 0 := by
      intro h0
      exact h_loc_11407 τ' hτ' (by rw [h_loc_758, h0, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hS τ τ' hτ hτ' ⟨_, eva_108, h_loc_758⟩
    rw [← hR γ τ hγ hτ, mem_theta_ideal_iff, MvPolynomial.map_id]
    rw [mem_theta_ideal_iff, MvPolynomial.map_id] at hP
    exact (hrel P).mp hP
  have hcomap : Ideal.comap (MvPolynomial.map i) (period_relation_ideal ℂ (RingHom.id ℂ) τ M) =
      period_relation_ideal L i τ M := by
    ext P
    rw [Ideal.mem_comap, mem_theta_ideal_iff, mem_theta_ideal_iff, MvPolynomial.map_id]
  rw [← hcomap]
  exact hD L i _ _ h_loc_9197

theorem number_field_coefficient_property_1 : number_field_polynomial_condition_145 := by
  intro h_loc_11407 hC hS hR hD g
  obtain ⟨M₁, hM₁, h₁⟩ := hC g
  obtain ⟨M₂, hM₂, h₂⟩ := hS g
  obtain ⟨M₃, h_loc_4806, h₃⟩ := hR g
  obtain ⟨M₄, h_loc_2953, h₄⟩ := h_loc_11407 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M :=
    (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₂ : M₂ ∣ M :=
    (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₃ : M₃ ∣ M := (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans hdvd)
  have h_le_4040 : M₄ ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  exact period_matrix_group_relation M hM (h₄ M hM h_le_4040) (h₁ M hM d₁) (h₂ M hM d₂)
    (fun γ τ hγ hτ => h₃ M hM d₃ γ τ hγ hτ) hD

end w_arith.AbelianHeights_1

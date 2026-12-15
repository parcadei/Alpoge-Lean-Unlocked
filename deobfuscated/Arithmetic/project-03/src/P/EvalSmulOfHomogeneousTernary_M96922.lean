module
public import P.DegreeGrowthCondition_M60167

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix MvPolynomial RealPolynomialCoordinates

private lemma eval_smul_of_homogeneous_ternary {σ : Type*} {G : MvPolynomial σ ℂ} {k : ℕ}
    (hG : G.IsHomogeneous k) (κ : ℂ) (v : σ → ℂ) :
    eval (κ • v) G = κ ^ k * eval v G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private lemma uniformization_point_int_smul {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℕ)
    (p q : Fin g → ℤ) :
    weierstrass_uniformization_point τ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) =
      (c : ℂ) • weierstrass_uniformization_point τ p q := by
  unfold weierstrass_uniformization_point
  have hp : (fun j => (((c : ℤ) * p j : ℤ) : ℂ)) = (c : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp
  have hq : (fun j => (((c : ℤ) * q j : ℤ) : ℂ)) = (c : ℂ) • fun j => (q j : ℂ) := by
    funext j; simp
  rw [hp, hq, Matrix.mulVec_smul, smul_add]

private lemma scaled_period_vector_mul {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) {m c : ℕ}
    (hc : 0 < c) (p q : Fin g → ℤ) :
    scaled_period_vector τ m p q =
      scaled_period_vector τ (m * c) (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) := by
  unfold scaled_period_vector
  rw [uniformization_point_int_smul, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

private lemma matrix_condition_of_level_dvd (hV : uniformization_differentiability_condition) {k : ℕ → ℕ}
    {m : ℕ → ℕ → ℕ → ℕ} (hk : degree_growth_condition_4 k) (hm : polynomial_bound_condition_6 m)
    {g M : ℕ} (hM : 0 < M) (hmM : m g 2 (k g) ∣ M) : uniform_rank_condition g M := by
  intro τ τ' hτ hτ' h_loc_758 z
  have h_loc_11894 := (hk g).2
  have h_loc_17519 := (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).2
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := h_loc_11894 τ' hτ' (theta_coordinates 2 τ z) hy fun G hG h_mem_816 => by
    refine h_loc_17519 τ G hτ hG (fun p q => ?_) z
    rw [scaled_period_vector_mul τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := h_loc_758 (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := h_mem_816 (scaled_period_vector τ' (m g 2 (k g) * c) (fun j => (c : ℤ) * p j)
      fun j => (c : ℤ) * q j)
    rw [heq, eval_smul_of_homogeneous_ternary hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

private lemma matrix_group_condition_of_even_level (hB : differential_continuity_condition_8)
    (h_le_8207 : multivariate_polynomial_condition_2) (hInj : exists_double_period_translation_1)
    (blo_104 : exists_congruent_symplectic_siegel_action) {g M : ℕ} (h_loc_11000 : uniform_rank_condition g M)
    (hM : 0 < M) (h2 : 2 ∣ M) : polynomial_complexity_condition_9 g M := by
  intro τ τ' hτ hτ' h_loc_758
  have h_loc_13670 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_loc_758
  obtain ⟨R, b, hF'⟩ := h_le_8207 g τ τ' hτ hτ' (h_loc_11000 τ τ' hτ hτ' h_loc_13670)
  have outside_exceptional_primes : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ scaled_period_vector τ M p q + b =
      scaled_period_vector τ' M p q + ((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (scaled_period_vector τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := h_loc_13670 p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact blo_104 g M τ τ' R b hM h2 hτ hτ' hF' outside_exceptional_primes

theorem polynomial_coordinate_criterion_2 : polynomial_growth_condition_11 := by
  intro hB hV h_le_8207 hInj blo_104 hC k m K hk hm hK g M hM h_loc_6888 hKM τ₁ τ₂ h₁ h₂ h_loc_758 z
  have h_ne_209 : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) h_loc_6888
  have hmM : m g 2 (k g) ∣ M := dvd_trans (dvd_mul_left _ 2) h_loc_6888
  have h_mem_990 := matrix_group_condition_of_even_level hB h_le_8207 hInj blo_104
    (matrix_condition_of_level_dvd hV hk hm hM hmM) hM h_ne_209
  obtain ⟨γ, hγ, hcong, hτ⟩ := h_mem_990 τ₁ τ₂ h₁ h₂ h_loc_758
  obtain ⟨ε, h_loc_4254, h_arg_5293⟩ := (hK g 2 le_rfl).2 M hM hKM h_ne_209 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := h_arg_5293 τ₁ h₁
  obtain ⟨κ, hκ, h_loc_8836⟩ := h_loc_758
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', h_loc_19963, eva_108⟩ := hC g M τ₁ c hM h_ne_209 h₁
    have e₁ := congrFun h_loc_8836 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [theta_value_at_level, Pi.smul_apply, smul_eq_mul] at e₁ eva_108
    rw [h_loc_4254 c c' h_loc_19963]
    apply mul_right_cancel₀ eva_108
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end w_arith.AbelianHeights_1

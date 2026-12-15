module
public import P.WeierstrassUniformizationPoint_M60445

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private def integer_residue (M : ℕ) (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % (M : ℤ)).toNat, by
    have h0 : 0 ≤ x % (M : ℤ) := Int.emod_nonneg x (by exact_mod_cast hM.ne')
    have h1 : x % (M : ℤ) < M := Int.emod_lt_of_pos x (by exact_mod_cast hM)
    generalize x % (M : ℤ) = t at h0 h1
    omega⟩

private lemma cast_residue_eq_cast_mod (M : ℕ) (hM : 0 < M) (x : ℤ) :
    (((integer_residue M hM x : ℕ)) : ℂ) = ((x % (M : ℤ) : ℤ) : ℂ) := by
  have h0 : 0 ≤ x % (M : ℤ) := Int.emod_nonneg x (by exact_mod_cast hM.ne')
  change (((x % (M : ℤ)).toNat : ℕ) : ℂ) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]

private def theta_series_lattice_term (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Der_100 g M) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

private lemma theta_deformation_eq_tsum (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Der_100 g M) : the_102 M τ z c = ∑' n, theta_series_lattice_term M τ z c n := rfl

private lemma symmetric_dot_product_comm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u v : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]

private lemma theta_exponent_translate {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u P w : Fin g → ℂ) :
    (Real.pi : ℂ) * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (τ *ᵥ P + w)) =
      ((Real.pi : ℂ) * I * ((u + P) ⬝ᵥ τ *ᵥ (u + P)) + 2 * Real.pi * I * ((u + P) ⬝ᵥ w)) +
        (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w)) := by
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [symmetric_dot_product_comm hτ u P]
  ring

private lemma theta_exponent_shift {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u P w u' s l r : Fin g → ℂ) (hu : u + P = u') (hw : w = s + l)
    (hl : exp (2 * Real.pi * I * (u' ⬝ᵥ l)) = exp (2 * Real.pi * I * (r ⬝ᵥ l))) :
    exp ((Real.pi : ℂ) * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (τ *ᵥ P + w))) =
      exp ((Real.pi : ℂ) * I * (u' ⬝ᵥ τ *ᵥ u') + 2 * Real.pi * I * (u' ⬝ᵥ s)) *
        (exp (2 * Real.pi * I * (r ⬝ᵥ l)) *
          exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w))) := by
  have hsplit : u' ⬝ᵥ w = u' ⬝ᵥ s + u' ⬝ᵥ l := by rw [hw, dotProduct_add]
  rw [theta_exponent_translate hτ, hu, ← hl, hsplit]
  simp only [← exp_add]
  congr 1
  ring

private lemma exp_two_pi_int_dot_eq_one (m l : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (l j : ℂ))) = 1 := by
  have h : ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (l j : ℂ)) = ((∑ j, m j * l j : ℤ) : ℂ) := by
    simp [dotProduct]
  rw [h, show 2 * (Real.pi : ℂ) * I * ((∑ j, m j * l j : ℤ) : ℂ) =
    ((∑ j, m j * l j : ℤ) : ℂ) * (2 * Real.pi * I) by ring]
  exact exp_int_mul_two_pi_mul_I _

private lemma fraction_eq_add_remainder {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) (a : ℕ) (p k R : ℂ)
    (h : (M : ℂ) * k + R = (a : ℂ) * ((M / N : ℕ) : ℂ) + p) :
    (a : ℂ) / N + (M : ℂ)⁻¹ * p = k + R / M := by
  have hN : 0 < N := Nat.pos_of_dvd_of_pos hNM hM
  have hd : (M : ℂ) = N * ((M / N : ℕ) : ℂ) := by exact_mod_cast (Nat.mul_div_cancel' hNM).symm
  have has_matrix_derivative_at_ratio : ((M / N : ℕ) : ℂ) ≠ 0 := by
    have : 0 < M / N := Nat.div_pos (Nat.le_of_dvd hM hNM) hN
    exact_mod_cast this.ne'
  have hR : R = (a : ℂ) * ((M / N : ℕ) : ℂ) + p - M * k := by linear_combination h
  have lie_103 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hR, hd]
  field_simp
  ring

private def matrix_residue (N M : ℕ) (a : ℕ) (p : ℤ) : ℤ := (a : ℤ) * ((M / N : ℕ) : ℤ) + p

private lemma complex_quotient_remainder_identity (N M : ℕ) (a : ℕ) (p : ℤ) :
    (M : ℂ) * ((matrix_residue N M a p / (M : ℤ) : ℤ) : ℂ) +
        ((matrix_residue N M a p % (M : ℤ) : ℤ) : ℂ) =
      (a : ℂ) * ((M / N : ℕ) : ℂ) + p := by
  have h' : ((((M : ℤ) * (matrix_residue N M a p / (M : ℤ)) +
      matrix_residue N M a p % (M : ℤ) : ℤ)) : ℂ) = ((matrix_residue N M a p : ℤ) : ℂ) := by
    rw [Int.mul_ediv_add_emod]
  push_cast at h'
  rw [h', matrix_residue, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]

private lemma theta_scaled_period_translation {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) (p q : Fin g → ℤ) :
    ∃ (Φ : Der_100 g N → ℂ) (c' : Der_100 g N → Der_100 g M),
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm → ∀ c,
        the_102 N τ (scaled_period_vector τ M p q) c =
          exp (-((Real.pi : ℂ) * I * (((M : ℂ)⁻¹ • fun j => (p j : ℂ)) ⬝ᵥ
            τ *ᵥ ((M : ℂ)⁻¹ • fun j => (p j : ℂ))))) * (Φ c * theta_value_at_level M τ (c' c)) := by
  set P : Fin g → ℂ := (M : ℂ)⁻¹ • fun j => (p j : ℂ) with hP
  let A : Der_100 g N → Fin g → ℤ := fun c j => matrix_residue N M (c.1 j) (p j)
  let B : Der_100 g N → Fin g → ℤ := fun c j => matrix_residue N M (c.2 j) (q j)
  let w : Der_100 g N → Fin g → ℂ := fun c j => (M : ℂ)⁻¹ * q j + ((c.2 j : ℕ) : ℂ) / N
  let c' : Der_100 g N → Der_100 g M := fun c =>
    (fun j => integer_residue M hM (A c j), fun j => integer_residue M hM (B c j))
  let r : Der_100 g N → Fin g → ℂ := fun c j => (((c' c).1 j : ℕ) : ℂ) / M
  let l : Der_100 g N → Fin g → ℂ := fun c j => ((B c j / (M : ℤ) : ℤ) : ℂ)
  refine ⟨fun c => exp (2 * Real.pi * I * (r c ⬝ᵥ l c)) * exp (-(2 * Real.pi * I * (P ⬝ᵥ w c))),
    c', fun τ hτ c => ?_⟩
  have hz : (fun j => scaled_period_vector τ M p q j + ((c.2 j : ℕ) : ℂ) / N) = τ *ᵥ P + w c := by
    funext j
    simp only [scaled_period_vector, weierstrass_uniformization_point, hP, mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, w]
    ring
  have h_loc_5629 : ∀ n : Fin g → ℤ, theta_series_lattice_term N τ (scaled_period_vector τ M p q) c n =
      theta_series_lattice_term M τ 0 (c' c) (n + fun j => A c j / (M : ℤ)) *
        (exp (2 * Real.pi * I * (r c ⬝ᵥ l c)) *
          exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w c))) := by
    intro n
    simp only [theta_series_lattice_term]
    rw [hz]
    refine theta_exponent_shift hτ _ P (w c) _ _ (l c) (r c) ?_ ?_ ?_
    · funext j
      have hs := fraction_eq_add_remainder hM hNM (c.1 j) _ _ _ (complex_quotient_remainder_identity N M (c.1 j) (p j))
      simp only [Pi.add_apply, hP, Pi.smul_apply, smul_eq_mul, Int.cast_add, c', A]
      rw [cast_residue_eq_cast_mod]
      linear_combination hs
    · funext j
      have hs := fraction_eq_add_remainder hM hNM (c.2 j) _ _ _ (complex_quotient_remainder_identity N M (c.2 j) (q j))
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, w, l, c', B]
      rw [cast_residue_eq_cast_mod]
      linear_combination hs
    · show exp (2 * Real.pi * I *
          (((fun j => (((n + fun j => A c j / (M : ℤ)) j : ℤ) : ℂ)) + r c) ⬝ᵥ
            fun j => ((B c j / (M : ℤ) : ℤ) : ℂ))) = _
      rw [add_dotProduct, mul_add, exp_add, exp_two_pi_int_dot_eq_one, one_mul]
  calc the_102 N τ (scaled_period_vector τ M p q) c
      = ∑' n, theta_series_lattice_term N τ (scaled_period_vector τ M p q) c n := rfl
    _ = ∑' n, theta_series_lattice_term M τ 0 (c' c) (n + fun j => A c j / (M : ℤ)) *
        (exp (2 * Real.pi * I * (r c ⬝ᵥ l c)) *
          exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w c))) :=
        tsum_congr h_loc_5629
    _ = (∑' n, theta_series_lattice_term M τ 0 (c' c) (n + fun j => A c j / (M : ℤ))) *
        (exp (2 * Real.pi * I * (r c ⬝ᵥ l c)) *
          exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w c))) :=
        tsum_mul_right
    _ = theta_value_at_level M τ (c' c) *
        (exp (2 * Real.pi * I * (r c ⬝ᵥ l c)) *
          exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w c))) :=
        congrArg (· * _) ((Equiv.addRight fun j => A c j / (M : ℤ)).tsum_eq _)
    _ = _ := by
        rw [sub_eq_add_neg, exp_add]
        ring

public theorem complex_matrix_condition_holds : differential_continuity_condition_8 := by
  intro g N M τ τ' p q hM hNM hτ hτ' h_loc_758
  obtain ⟨κ, hκ, hθ⟩ := h_loc_758
  obtain ⟨Φ, c', h⟩ := theta_scaled_period_translation (g := g) hM hNM p q
  set P : Fin g → ℂ := (M : ℂ)⁻¹ • fun j => (p j : ℂ)
  refine ⟨κ * exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ' *ᵥ P))) /
      exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P))),
    div_ne_zero (mul_ne_zero hκ (exp_ne_zero _)) (exp_ne_zero _), ?_⟩
  funext c
  simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul]
  rw [h τ hτ c, h τ' hτ' c, hθ, Pi.smul_apply, smul_eq_mul]
  field_simp

end w_arith.AbelianHeights_1

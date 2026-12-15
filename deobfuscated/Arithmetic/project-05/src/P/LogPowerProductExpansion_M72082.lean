import P.CosetDeterminantAbsoluteValueBound_M63982

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial Module Height AmpleCotangent_1.PolynomialHeights

private theorem polynomial_bound_card_pos {q : ℕ} (hq : 0 < q) (N : ℕ) : 0 < Fintype.card (polynomial_bound_data_1 q N) := by
  refine Fintype.card_pos_iff.mpr ⟨⟨fun i => if i = ⟨0, hq⟩ then Fin.last N else 0, ?_⟩⟩
  simp [apply_ite (fun x : Fin (N + 1) => (x : ℕ))]

private theorem selected_product_homogeneous_1 {K α π : Type} [Field K] {q m a N₀ : ℕ}
    {ω : α → MvPolynomial (Fin q) K} {l : π → MvPolynomial (Fin q) K} (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (selected_polynomial_product ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

private theorem log_power_product_expansion {n q m a N₀ R : ℕ} (hq : 0 < q) :
    Real.log ((((2 * n + 1) ^ (2 * n) * q ^ m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) =
      (q * a * R : ℕ) * Real.log ((2 * n + 1) ^ (2 * n) * q ^ m) + (q * N₀ * R : ℕ) * Real.log (2 * q) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h₁ : ((2 * n + 1 : ℝ) ^ (2 * n) * (q : ℝ) ^ m) ≠ 0 := by positivity
  have h₂ : (2 * q : ℝ) ≠ 0 := by positivity
  push_cast
  rw [Real.log_mul (pow_ne_zero _ h₁) (pow_ne_zero _ h₂), Real.log_pow, Real.log_pow]
  push_cast
  ring

private theorem normalized_weight_bound {q a k N₀ m R h residue_fiber_transform cH d C₁ C₂ : ℝ} (hD : 0 < N₀ + a * m) (hR : 0 < R)
    (hyp : (q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h ≤
      q * a * R * cH + (N₀ + a * m) * R * residue_fiber_transform + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂)) :
    ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h ≤
      residue_fiber_transform + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂) := by
  have h_le_487 : 0 < (N₀ + a * m) * R := mul_pos hD hR
  have e : ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h -
      (residue_fiber_transform + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂)) =
      ((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * residue_fiber_transform + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R) := by
    field_simp
    ring
  have : (((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * residue_fiber_transform + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h_le_487.le
  linarith

theorem number_field_absolute_value_bound_26 : number_field_absolute_value_condition_82 := by
  intro h_arg_10365 h_loc_18302 h_arg_1869 h_loc_22129 h_loc_15176 h_arg_1597 h_loc_10724 h_loc_2605 F ι τ _ _ _ n Λ ρ s z q y hq hcard hm hW hΛ h_loc_12065
    h_loc_17045 h_loc_10636
  have hz : z ≠ 0 := by simpa using h_loc_10636.ne_zero 0
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hz
  obtain ⟨N₀, hN₀⟩ := h_arg_10365 F q s.m (Fin s.N) (reflected_polynomial_derivation_bound s z y b₀) (h_loc_18302 F τ Λ s z q y b₀)
    (h_arg_1869 F ι τ Λ ρ s z q y b₀ h_loc_12065 h_loc_17045 h_loc_10636 hb₀)
  refine ⟨N₀, fun a ha => ?_⟩
  obtain ⟨hl, h_arg_2661⟩ := h_loc_22129 F τ q z y
  have hlo_136 := h_loc_15176 F q (Fin s.N) (τ × τ) (reflected_polynomial_derivation_bound s z y b₀) (coordinate_minor_polynomial_1 z y) s.m N₀ s.pos
    (h_loc_18302 F τ Λ s z q y b₀) hl (h_arg_2661 h_loc_10636) hN₀ a
  obtain ⟨complexity_select_option, aeval_factorization⟩ := h_arg_1597 F q (N₀ + a * s.m) ((Fin a → Fin s.N) × (Fin N₀ → τ × τ))
    (fun AB => selected_polynomial_product (reflected_polynomial_derivation_bound s z y b₀) (coordinate_minor_polynomial_1 z y) AB.1 AB.2)
    (fun AB => selected_product_homogeneous_1 (h_loc_18302 F τ Λ s z q y b₀) hl AB.1 AB.2) hlo_136
  have hloc := fun v => h_loc_10724 F ι τ v n Λ ρ s z q y b₀ a N₀ complexity_select_option hq hcard hm hW hΛ h_loc_12065 h_loc_17045 h_loc_10636 hb₀
  set R := Fintype.card (polynomial_bound_data_1 q (N₀ + a * s.m))
  have hL : (1 : ℝ) ≤ ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key := h_loc_2605 F _ q (q * a * R * s.k + (N₀ + a * s.m) * R * (q + 1)) (q * a * R * (s.W + s.k)) (q * a * R)
    ((N₀ + a * s.m) * R) (2 * q * N₀ * R) τ (Σ i, (s.σ i).support)
    ((Fin (q + 1) → τ) × (Fin (q + 1) → τ)) τ _ (z b₀) z (fun p => (s.σ p.1).coeff p.2)
    (fun p => jacobian_minor Λ z (Fin.cons z y) p.1 p.2) z hL aeval_factorization hb₀ hz (fun v _ => (hloc v).1)
    (fun v wed_100 => (hloc v).2 (AdmissibleAbsValues.isNonarchimedean v wed_100))
  rw [log_power_product_expansion hq] at key
  change _ ≤ _ * coeffHeight_1 s.σ + _ * number_field_family_height_1 Λ z y + _ + _ at key
  have hR : (0 : ℝ) < R := Nat.cast_pos.mpr (polynomial_bound_card_pos hq _)
  have hD : (0 : ℝ) < N₀ + a * s.m := by
    have : (0 : ℝ) < a * s.m := mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr s.pos)
    positivity
  push_cast at key
  exact normalized_weight_bound hD hR (by linarith)

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

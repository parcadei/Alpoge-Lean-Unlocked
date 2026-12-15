import P.NumberFieldCoordinateConditions_M62711
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.FinitePolynomialFamily
open MvPolynomial Matrix
variable {ι T : Type} [Fintype ι] [AddCommGroup T] {x : T → ι → Q} {e : ℕ}

theorem scaled_from_cols_weight_le (p : OrthogonalTripotentDecomposition e ι) (c : Q) (z : ι → Q) : p ⬝ᵥ compare_compatible_matrix_images e (c • z) = p ⬝ᵥ compare_compatible_matrix_images e z * c ^ e := by
  simp only [dotProduct, compare_compatible_matrix_images, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by ring
theorem chart_linear_comp_eq_transition (p : OrthogonalTripotentDecomposition e ι) : ∃ P : MvPolynomial ι Q, ∀ z, P.eval z = p ⬝ᵥ compare_compatible_matrix_images e z :=
  ⟨∑ w, C (p w) * ∏ s, X (w s), fun z => by simp [dotProduct, compare_compatible_matrix_images]⟩
theorem exists_alg_equiv_of_fixed_values (γ : Q ≃+* Q) (p : OrthogonalTripotentDecomposition e ι) (z : ι → Q) : γ ((γ.symm ∘ p) ⬝ᵥ compare_compatible_matrix_images e z) = p ⬝ᵥ compare_compatible_matrix_images e (γ ∘ z) := by
  simp [dotProduct, compare_compatible_matrix_images]

theorem fg_adjoin_and_is_transcendence_basis (of : ∀ e (P : MvPolynomial ι Q), P.IsHomogeneous e → ∃ p : OrthogonalTripotentDecomposition e ι, ∀ y, P.eval y = p ⬝ᵥ compare_compatible_matrix_images e y) {k : LevelFieldConditions} {β : ℕ}
    (cut : CutOutInWeight_1 β x) (exists_independent_descent : ∀ γ : Q ≃+* Q, (∀ z ∈ k, γ z = z) → ∃ ρ : T ≃+ T, ∀ a, HomogeneousEliminationData (x (ρ a)) (γ ∘ x a)) {a : T}
    (exists_invariant_of_bounded_degree : ∀ m : ℤ, LocalAutomorphismCompatibility k (x (m • a))) (ir : ∀ p q, padic_matrix_polynomial_condition (fun m : ℤ => x (m • a)) (p * q) →
      padic_matrix_polynomial_condition (fun m : ℤ => x (m • a)) p ∨ padic_matrix_polynomial_condition (fun m : ℤ => x (m • a)) q) {Γ : AddSubgroup T}
    (h : (Γ : Set T) = is_algebraic_of_mem_adjoin_1 x (AddSubgroup.zmultiples a)) : a ∈ Γ ∧
    (∀ y ≠ 0, (∀ P, padic_matrix_polynomial_condition (fun b : Γ => x b) P → P.eval y = 0) → ∃ b : Γ, HomogeneousEliminationData y (x b)) ∧
    (∀ P P', padic_matrix_polynomial_condition (fun b : Γ => x b) (P * P') → padic_matrix_polynomial_condition (fun b : Γ => x b) P ∨ padic_matrix_polynomial_condition (fun b : Γ => x b) P') ∧
    ∀ (γ : Q ≃ₐ[k] Q) (b : Γ), ∃ b' : Γ, HomogeneousEliminationData (x b') (γ ∘ x b) := by
  have m0 : a ∈ Γ := h.ge fun e p o => o a (AddSubgroup.mem_zmultiples a)
  have up : ∀ P, padic_matrix_polynomial_condition (fun m : ℤ => x (m • a)) P → padic_matrix_polynomial_condition (fun b : Γ => x b) P := fun P v b c => by
    choose p hp using fun e => of e _ (homogeneousComponent_isHomogeneous e P)
    have s : ∀ (z : ι → Q) (c : Q), P.eval (c • z) =
        (∑ d ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial d (p d ⬝ᵥ compare_compatible_matrix_images d z)).eval c := fun z c => by
      rw [Polynomial.eval_finset_sum]
      refine (congrArg (eval (c • z)) (sum_homogeneousComponent P).symm).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun d _ => ?_))
      rw [hp, scaled_from_cols_weight_le, Polynomial.eval_monomial]
    rw [s, Finset.sum_eq_zero fun d l => ?_, Polynomial.eval_zero]
    rw [h.le b.2 d (p d) ?_, map_zero]
    rintro _ ⟨m, rfl⟩
    simpa [Polynomial.coeff_monomial, Finset.mem_range_succ_iff.1 l, Finset.mem_range.1 l] using congrArg (·.coeff d)
      (Polynomial.funext (q := 0) fun c => (s _ c).symm.trans ((v m c).trans Polynomial.eval_zero.symm))
  refine ⟨m0, fun y frame_residual o => ?_, fun P P' v => (ir P P' fun m => v ⟨_, zsmul_mem m0 m⟩).imp (up P) (up P'), fun γ b => ?_⟩
  · have w : ∀ e (p : OrthogonalTripotentDecomposition e ι), (∀ b ∈ Γ, p ⬝ᵥ compare_compatible_matrix_images e (x b) = 0) → p ⬝ᵥ compare_compatible_matrix_images e y = 0 := fun e p z => by
      obtain ⟨P, hP⟩ := chart_linear_comp_eq_transition p
      exact (hP y).symm.trans (o P fun b c => by rw [hP, scaled_from_cols_weight_le, z b b.2, zero_mul])
    obtain ⟨b, c, c0, rfl⟩ := cut y frame_residual fun p z => w _ p fun b _ => z b
    exact ⟨⟨b, h.ge fun e p z => (mul_eq_zero.1 ((scaled_from_cols_weight_le p c _).symm.trans (w e p fun b m => h.le m e p z))).resolve_right
      (pow_ne_zero e c0)⟩, c, c0, rfl⟩
  · obtain ⟨ρ, hρ⟩ := exists_independent_descent γ.toRingEquiv fun z m => γ.commutes ⟨z, m⟩
    refine ⟨⟨ρ b, h.ge fun e p z => ?_⟩, hρ b⟩
    obtain ⟨c, -, aeval_tower_eq_eval_map⟩ := hρ b
    rw [aeval_tower_eq_eval_map, scaled_from_cols_weight_le, ← exists_alg_equiv_of_fixed_values, h.le b.2 e _ ?_, map_zero, zero_mul]
    rintro _ ⟨m, rfl⟩
    obtain ⟨y, h_loc_19286, d, d0, exists_valuation_witnesses⟩ := exists_invariant_of_bounded_degree m
    have q : γ.toRingEquiv ∘ x (m • a) = (γ d / d) • x (m • a) := by
      rw [exists_valuation_witnesses, smul_smul, div_mul_cancel₀ _ d0]
      exact funext fun i => (map_mul γ d (y i)).trans (congrArg (γ d * ·) (γ.commutes ⟨_, h_loc_19286 i⟩))
    refine γ.toRingEquiv.injective ?_
    rw [exists_alg_equiv_of_fixed_values, q, scaled_from_cols_weight_le, z _ ⟨m, rfl⟩, zero_mul, map_zero]

theorem height_eq_of_complex_coordinates_eq (hk : siegel_uniformization_of_galois_compatibility) {κ : Type} [Fintype κ] (σ : κ ≃ ι) {y : κ → Q} {z : ι → Q} (h : HomogeneousEliminationData y (z ∘ σ)) : ht y = ht z :=
  ((hk κ κ y y).2.1 _ h).trans (le_antisymm ((hk ι κ z _).2.2.2.2.2.1 fun j => .inr ⟨σ j, 1, IsOfFinOrder.one, (one_mul _).symm⟩)
    ((hk κ ι _ z).2.2.2.2.2.1 fun j => .inr ⟨σ.symm j, 1, IsOfFinOrder.one, by simp⟩))

theorem iterate_two_pow_le_ack (g : ℕ) : 2 * (8 * g) ≤ ack 5 g := by
  have a := (ack_succ_right_le_ack_succ_left 3 (g + 1)).trans (ack_succ_right_le_ack_succ_left 4 g)
  rw [ack_three, add_assoc, add_assoc, pow_add] at a
  have b : g < 2 ^ g := Nat.lt_two_pow_self
  refine le_trans ?_ a
  omega
theorem exists_uniform_valuation_bound_of_is_algebraic {d r w : ℕ} (d0 : 0 < d) (h : r ≤ w * d) (n : ℕ) : (2 * r) ^ n ≤ (2 * d) ^ ((1 + w) * n) := by
  rw [pow_mul, pow_add, pow_one]
  refine Nat.pow_le_pow_left ((Nat.mul_le_mul_left 2 h).trans ?_) n
  rw [mul_comm w, ← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le
theorem pow_le_pow_of_exponent_bound {d r w a a' b c c' : ℕ} (d0 : 0 < d) (h : r ≤ w * d) (l : a ≤ a') (m : 9 * (1 + w) * (a' + b) ≤ c) (l' : c ≤ c') :
    (2 * r) ^ a ≤ (2 * d) ^ c' :=
  (exists_uniform_valuation_bound_of_is_algebraic d0 h a).trans (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul_left (1 + w) l]))
theorem power_growth_estimate_of_le_pow {d r w a a' b c n : ℕ} {t q : ℝ} (d0 : 0 < d) (h : r ≤ w * d) (l : a ≤ a') (exi_122 : 0 < b) (m : 9 * (1 + w) * (a' + b) ≤ c)
    (hn : n ≤ (2 * d) ^ b) (h1 : 1 ≤ (2 * r : ℝ) ^ a * t) (h2 : t ≤ (16 * (1 : ℕ) + 1) * (((n : ℤ) : ℝ) ^ 2 * q))
    (h3 : ((2 * d) ^ c : ℕ) * q ≤ 1) (q0 : 0 ≤ q) : False := by
  have k : (2 * r) ^ a * n ^ 2 * 2 ^ 5 ≤ (2 * d) ^ c := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (exists_uniform_valuation_bound_of_is_algebraic d0 h a) (Nat.pow_le_pow_left hn 2)) (Nat.pow_le_pow_left (by omega : 2 ≤ 2 * d) 5)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul_left (1 + w) l])
  have k' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 k) q0
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 * r) ^ a)
  generalize (((2 * d) ^ c : ℕ) : ℝ) = N at h3 k'
  push_cast at k' this
  linarith

end CanonicalHeights_1.P.FinitePolynomialFamily

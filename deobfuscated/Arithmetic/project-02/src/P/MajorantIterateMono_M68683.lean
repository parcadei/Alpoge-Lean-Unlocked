import P.ModelLiftingPrinciples_M30599

open NumberField Module w_arith.V.EffectiveForm_1

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Cone Genus_1

private theorem number_field_finset_bound_mono (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) {g n r r' : ℕ} {ε ε' B B' : ℝ}
    (h : sharp_mordell_bound_with_epsilon g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : sharp_mordell_bound_with_epsilon g n r' ε' B' := by
  intro F _ _ hF A χ S hA hχ hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (sums_1.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

private theorem polynomial_size_bounds_mono_2 {Q : System} {s s' : ℕ} (h : Q.Pol_100 s) (hs : s ≤ s') : Q.Pol_100 s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded_1 s P → Bounded_1 s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

private theorem lt_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem pow_le_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {b k : ℕ} (hk : k ≤ b + 2) : (b + 2) ^ k ≤ G b :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 b)

private theorem add_le_iterate_succ_of_le_iterate_2 {f : ℕ → ℕ} (hf : ∀ b, b < f b) (b k : ℕ) : b + k ≤ f^[k] b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := hf (f^[k] b)
    omega

private theorem maj_100 {f : ℕ → ℕ} (hf : ∀ b, b < f b) {k k' : ℕ} (h : k ≤ k') (b : ℕ) :
    f^[k] b ≤ f^[k'] b :=
  Function.monotone_iterate_of_id_le (fun x => (hf x).le) h b

private theorem add_le_jump {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 99 ≤ jump_1 G b := by
  have h₁ := add_le_iterate_succ_of_le_iterate_2 (lt_prime_power_window hG) b (G^[99] b)
  have h₂ := add_le_iterate_succ_of_le_iterate_2 (lt_prime_power_window hG) b 99
  show b + 99 ≤ G^[G^[99] b] b
  omega

private theorem monotone_jump {G : ℕ → ℕ} (hG : Num_100 G) : Monotone (jump_1 G) := by
  intro b b' h
  show G^[G^[99] b] b ≤ G^[G^[99] b'] b'
  exact ((hG.1.iterate _) h).trans (maj_100 (lt_prime_power_window hG) ((hG.1.iterate 99) h) b')

private theorem prime_power_window_aux_bounds {G : ℕ → ℕ} (hG : Num_100 G) {g s : ℕ} (hg : g ≤ s) :
    G (jump_1 G s) + jump_1 G s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ jump_1 (jump_1 G) s := by
  have inc := lt_prime_power_window hG
  have hJs := add_le_jump hG s
  set J := jump_1 G s with blo_104
  set G₂ := G (G J) with hG₂
  have e₁ : 4 * g + 4 ≤ (J + 2) ^ 2 := by nlinarith
  have e₂ : (4 * g + 4) ^ 2 ≤ G J := (Nat.pow_le_pow_left e₁ 2).trans (by
    rw [← pow_mul]
    exact pow_le_of_prime_power_window hG (by omega))
  have e₃ : (4 * g + 2) ^ 4 ≤ G J := by
    have : (4 * g + 2) ^ 4 ≤ ((J + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    refine this.trans ?_
    rw [← pow_mul]
    exact pow_le_of_prime_power_window hG (by omega)
  have two : 2 ^ (4 * g + 4) ^ 2 ≤ G₂ := by
    set x := (4 * g + 4) ^ 2
    calc 2 ^ x ≤ (x + 2) ^ x := Nat.pow_le_pow_left (by omega) x
      _ ≤ G x := pow_le_of_prime_power_window hG (by omega)
      _ ≤ G₂ := hG.1 e₂
  have fac : small g ≤ G₂ := by
    set y := (4 * g + 2) ^ 4
    calc small g = y.factorial := rfl
      _ ≤ y ^ y := Nat.factorial_le_pow y
      _ ≤ (y + 2) ^ y := Nat.pow_le_pow_left (by omega) y
      _ ≤ G y := pow_le_of_prime_power_window hG (by omega)
      _ ≤ G₂ := hG.1 e₃
  have exi_138 : 3 * J + 1 ≤ G₂ := by
    have : (J + 2) ^ 2 ≤ G J := pow_le_of_prime_power_window hG (by omega)
    have := inc (G J)
    nlinarith
  have one : G J ≤ G₂ := (inc _).le
  have three : G (jump_1 G s) + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ G^[3] J := by
    have exists_close_square_root : G₂ * G₂ ≤ G G₂ := by
      rw [← pow_two]
      exact (Nat.pow_le_pow_left (by omega) 2).trans (pow_le_of_prime_power_window hG (by omega))
    have : J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ J * (3 * G₂) := Nat.mul_le_mul_left _ (by omega)
    calc G J + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ (3 * J + 1) * G₂ := by nlinarith
      _ ≤ G₂ * G₂ := Nat.mul_le_mul_right _ exi_138
      _ ≤ G G₂ := exists_close_square_root
      _ = G^[3] J := rfl
  have four : G^[3] J ≤ jump_1 G J := by
    show G^[3] J ≤ G^[G^[99] J] J
    have := add_le_iterate_succ_of_le_iterate_2 inc J 99
    exact maj_100 inc (by omega) J
  have exists_auxiliary_scale : jump_1 G J ≤ jump_1 (jump_1 G) s := by
    show (jump_1 G)^[2] s ≤ (jump_1 G)^[(jump_1 G)^[99] s] s
    have h_loc_1503 : ∀ b, b < jump_1 G b := fun b => by have := add_le_jump hG b; omega
    have := add_le_iterate_succ_of_le_iterate_2 h_loc_1503 s 99
    exact maj_100 h_loc_1503 (by omega) s
  exact three.trans (four.trans exists_auxiliary_scale)

theorem number_field_polynomial_reduction_4 : abstract_requirement := by
  intro finite_condition_of_radial_contraction exists_universal_chart_overlap exists_bihomogeneous_coordinates filtered_piece_le_homogeneous_image h_arg_5889 G hG height s g n pos hgn
  have hg : g ≤ s := le_of_add_le_left hgn
  have le : s ≤ jump_1 G s := by have := add_le_jump hG s; omega
  have h := h_arg_5889 g n (jump_1 G s) (1 / ((jump_1 G s : ℕ) + 1)) (G (jump_1 G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := exists_universal_chart_overlap G (jump_1 G) ⟨hG, fun _ => le_rfl⟩ g n S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (polynomial_size_bounds_mono_2 size (monotone_jump hG hgn)) (exists_bihomogeneous_coordinates g n S Q co cell pos hQ)
      (filtered_piece_le_homogeneous_image g n S Q co cell pos hQ)⟩
  refine number_field_finset_bound_mono finite_condition_of_radial_contraction.sums_1 h le (by gcongr) ?_
  exact_mod_cast prime_power_window_aux_bounds hG hg

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance

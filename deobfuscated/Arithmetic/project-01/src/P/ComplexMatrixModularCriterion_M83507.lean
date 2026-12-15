module
public import P.ComplexMatrixDimension_M50626
import P.SymplecticLevelCondition_M20477
import P.ExistsNonzeroSiegelFactor_M91956

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private lemma matrix_congruence_iff_map_eq_one {ι : Type} [DecidableEq ι] (n : ℕ)
    (γ : Matrix ι ι ℤ) : matrix_congruence_condition_2 n γ ↔ γ.map (Int.cast : ℤ → ZMod n) = 1 := by
  constructor
  · intro h
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (h i j)
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    by_cases hij : i = j <;> simp [one_apply, hij]
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1
    have := congrFun (congrFun h i) j
    rw [Matrix.map_apply] at this
    rw [Matrix.sub_apply, Int.cast_sub, this]
    by_cases hij : i = j <;> simp [one_apply, hij]

private lemma matrix_congruence_mul {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {γ δ : Matrix ι ι ℤ} (hγ : matrix_congruence_condition_2 n γ) (hδ : matrix_congruence_condition_2 n δ) :
    matrix_congruence_condition_2 n (γ * δ) := by
  rw [matrix_congruence_iff_map_eq_one] at hγ hδ ⊢
  have := Matrix.map_mul (f := Int.castRingHom (ZMod n)) (L := γ) (M := δ)
  simp only [Int.coe_castRingHom] at this
  rw [this, hγ, hδ, Matrix.one_mul]

private lemma matrix_congruence_from_blocks {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hA : matrix_congruence_condition_2 2 A) (hB : ∀ i j, (2 : ℤ) ∣ B i j) (hC : ∀ i j, (2 : ℤ) ∣ C i j)
    (hD : matrix_congruence_condition_2 2 D) : matrix_congruence_condition_2 2 (fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [one_apply] using hA i j
  · simpa [one_apply] using hB i j
  · simpa [one_apply] using hC i j
  · simpa [one_apply] using hD i j

private lemma int_mul_bottom_right (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma complex_mul_bottom_left (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma complex_mul_bottom_right (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma period_matrix_transform_cocycle (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hu : IsUnit (siegel_action_denominator γ₂ τ).det) :
    siegel_action_denominator (γ₁ * γ₂) τ =
      siegel_action_denominator γ₁ (siegel_action γ₂ τ) * siegel_action_denominator γ₂ τ := by
  have is_unit_of_matrix_base_change : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) =
      γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
    simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := siegel_action γ₂ τ with hτ₂
  set Q₂ := siegel_action_denominator γ₂ τ with hQ₂
  have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
    rw [hτ₂, siegel_action, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have h_loc_1895 : siegel_action_denominator γ₁ τ₂ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
  have h_loc_23159 : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
  have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
      G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
  rw [siegel_action_denominator, is_unit_of_matrix_base_change, complex_mul_bottom_left, complex_mul_bottom_right, h_loc_1895, h2, h1, h_loc_23159]
  noncomm_ring

private def fourth_root_character (a : ZMod 4) : ℂ := if a = 1 then 1 else -1

private lemma matrix_character_eq_det_character (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    integral_matrix_phase γ = fourth_root_character ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) := rfl

private lemma odd_character_mul {a b : ZMod 4} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) :
    fourth_root_character (a * b) = fourth_root_character a * fourth_root_character b := by
  have e : (3 : ZMod 4) * 3 = 1 := by decide
  have n : (3 : ZMod 4) ≠ 1 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [fourth_root_character, e, n]

private lemma matrix_congruence_bottom_right {n : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : matrix_congruence_condition_2 n γ) : matrix_congruence_condition_2 n γ.toBlocks₂₂ := fun i j => by
  simpa [toBlocks₂₂, one_apply] using h (Sum.inr i) (Sum.inr j)

private lemma det_eq_one_mod_of_congruence {n : ℕ} {D : Matrix (Fin g) (Fin g) ℤ}
    (h : matrix_congruence_condition_2 n D) : ((D.det : ℤ) : ZMod n) = 1 := by
  rw [matrix_congruence_iff_map_eq_one] at h
  have := RingHom.map_det (Int.castRingHom (ZMod n)) D
  simp only [Int.coe_castRingHom, RingHom.mapMatrix_apply] at this
  rw [this, h, det_one]

private lemma bottom_right_det_mod_four {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : matrix_congruence_condition_2 2 γ) :
    ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 ∨ ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 3 := by
  have h2 := det_eq_one_mod_of_congruence (matrix_congruence_bottom_right h)
  have h2' : γ.toBlocks₂₂.det % 2 = 1 := by
    have := (ZMod.intCast_eq_intCast_iff' (γ.toBlocks₂₂.det) 1 2).1 (by simpa using h2)
    simpa using this
  have h4 : γ.toBlocks₂₂.det % 4 = 1 ∨ γ.toBlocks₂₂.det % 4 = 3 := by omega
  rw [← ZMod.intCast_mod (γ.toBlocks₂₂.det) 4]
  have finite_prime_condition_of_max_valuation_diff : ((4 : ℕ) : ℤ) = 4 := rfl
  rcases h4 with h4 | h4 <;> rw [finite_prime_condition_of_max_valuation_diff, h4] <;> simp

private lemma four_dvd_even_matrix_product {M N : Matrix (Fin g) (Fin g) ℤ} (hM : ∀ i j, (2 : ℤ) ∣ M i j)
    (hN : ∀ i j, (2 : ℤ) ∣ N i j) (i j : Fin g) : (4 : ℤ) ∣ (M * N) i j := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => by
    have := mul_dvd_mul (hM i k) (hN k j)
    norm_num at this
    exact this

private lemma congruence_character_mul {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : matrix_congruence_condition_2 2 γ) (hδ : matrix_congruence_condition_2 2 δ) :
    integral_matrix_phase (γ * δ) = integral_matrix_phase γ * integral_matrix_phase δ := by
  have hC : ∀ i j, (2 : ℤ) ∣ γ.toBlocks₂₁ i j := fun i j => by
    simpa [toBlocks₂₁, one_apply] using hγ (Sum.inr i) (Sum.inl j)
  have hB : ∀ i j, (2 : ℤ) ∣ δ.toBlocks₁₂ i j := fun i j => by
    simpa [toBlocks₁₂, one_apply] using hδ (Sum.inl i) (Sum.inr j)
  have house_zero_2 : (γ.toBlocks₂₁ * δ.toBlocks₁₂).map (Int.cast : ℤ → ZMod 4) = 0 := by
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast four_dvd_even_matrix_product hC hB i j)
  have hmul : ∀ M N : Matrix (Fin g) (Fin g) ℤ,
      (M * N).map (Int.cast : ℤ → ZMod 4) =
        M.map (Int.cast : ℤ → ZMod 4) * N.map (Int.cast : ℤ → ZMod 4) := fun M N => by
    simpa using Matrix.map_mul (f := Int.castRingHom (ZMod 4)) (L := M) (M := N)
  have dif_105 : ∀ M : Matrix (Fin g) (Fin g) ℤ,
      ((M.det : ℤ) : ZMod 4) = (M.map (Int.cast : ℤ → ZMod 4)).det := fun M => by
    simpa using RingHom.map_det (Int.castRingHom (ZMod 4)) M
  have key : (((γ * δ).toBlocks₂₂.det : ℤ) : ZMod 4) =
      ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) * ((δ.toBlocks₂₂.det : ℤ) : ZMod 4) := by
    rw [dif_105, dif_105, dif_105, int_mul_bottom_right, Matrix.map_add _ Int.cast_add, house_zero_2, zero_add, hmul,
      det_mul]
  rw [matrix_character_eq_det_character, matrix_character_eq_det_character, matrix_character_eq_det_character, key,
    odd_character_mul (bottom_right_det_mod_four hγ) (bottom_right_det_mod_four hδ)]

private lemma character_eq_one_of_level_four {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : matrix_congruence_condition_2 4 γ) : integral_matrix_phase γ = 1 := by
  rw [matrix_character_eq_det_character, det_eq_one_mod_of_congruence (matrix_congruence_bottom_right h)]
  simp [fourth_root_character]

private lemma matrix_congruence_of_dvd {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hnm : n ∣ m) (h : matrix_congruence_condition_2 m γ) : matrix_congruence_condition_2 n γ := fun i j =>
  dvd_trans (Int.natCast_dvd_natCast.2 hnm) (h i j)

private lemma congruence_inverse_transpose {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (h : matrix_congruence_condition_2 2 U) : matrix_congruence_condition_2 2 (U⁻¹)ᵀ := by
  rw [matrix_congruence_iff_map_eq_one] at h ⊢
  have hm := Matrix.map_mul (f := Int.castRingHom (ZMod 2)) (L := U) (M := U⁻¹)
  rw [mul_nonsing_inv _ hU] at hm
  have hm' : (U⁻¹).map (Int.cast : ℤ → ZMod 2) = 1 := by
    have h' : U.map (Int.castRingHom (ZMod 2)) = 1 := by simpa using h
    rw [h', Matrix.one_mul] at hm
    simpa using hm.symm
  rw [Matrix.transpose_map, hm', transpose_one]

private lemma symplectic_and_congruent_mod_two {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : symplectic_level_condition δ) : δ ∈ symplecticGroup (Fin g) ℤ ∧ matrix_congruence_condition_2 2 δ := by
  have h1 : matrix_congruence_condition_2 2 (1 : Matrix (Fin g) (Fin g) ℤ) := fun i j => by simp
  have h0 : ∀ i j, (2 : ℤ) ∣ (0 : Matrix (Fin g) (Fin g) ℤ) i j := fun i j => by simp
  have h2 : ∀ (B : Matrix (Fin g) (Fin g) ℤ) i j, (2 : ℤ) ∣ (2 • B) i j := fun B i j => by
    simp [Matrix.smul_apply]
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, hU, double_le_scaled_pow, rfl⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp, by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp⟩,
      matrix_congruence_from_blocks h1 (h2 B) h0 h1⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp, by simp⟩,
      matrix_congruence_from_blocks h1 h0 (h2 B) h1⟩
  · have hinv : U * U⁻¹ = 1 := mul_nonsing_inv _ hU
    exact ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
      rw [← transpose_mul, mul_eq_one_comm.1 hinv]; simp⟩,
      matrix_congruence_from_blocks double_le_scaled_pow h0 h0 (congruence_inverse_transpose hU double_le_scaled_pow)⟩

private lemma exists_siegel_factor_with_prescribed_square (hT : representation_condition_2)
    (hL : lattice_condition_1) (hU : exists_siegel_factor_sq_eq_det_mul_det)
    {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h : symplectic_level_condition δ) :
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ ∧ ∃ s : ℂ, siegel_factor_condition δ τ s ∧
      s ^ 2 = integral_matrix_phase δ * (siegel_action_denominator δ τ).det := by
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, dif_105, double_le_scaled_pow, rfl⟩
  · obtain ⟨τ, hτ, s, hs, wed_100⟩ := hT g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [wed_100, matrix_character_eq_det_character, toBlocks_fromBlocks₂₂, det_one]
    simp [fourth_root_character]
  · obtain ⟨τ, hτ, s, hs, wed_100⟩ := hL g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [wed_100, matrix_character_eq_det_character, toBlocks_fromBlocks₂₂, det_one]
    simp [fourth_root_character]
  · obtain ⟨τ, hτ, s, hs, wed_100⟩ := hU g U dif_105 double_le_scaled_pow
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [wed_100, matrix_character_eq_det_character, toBlocks_fromBlocks₂₂, det_transpose]
    have hm : U.det * (U⁻¹).det = 1 := by rw [← det_mul, mul_nonsing_inv _ dif_105, det_one]
    congr 1
    rcases Int.isUnit_iff.1 dif_105 with h1 | h1
    · have : (U⁻¹).det = 1 := by rw [h1] at hm; omega
      rw [this, h1]
      simp [fourth_root_character]
    · have : (U⁻¹).det = -1 := by rw [h1] at hm; omega
      have n : (-1 : ZMod 4) ≠ 1 := by decide
      rw [this, h1]
      simp [fourth_root_character, n]

private lemma siegel_imaginary_identity (g : ℕ) : Siegel_1 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem complex_matrix_modular_criterion : complex_matrix_factorization_condition := by
  intro hC h_loc_21030 h_loc_8050 hT hL hU g
  have h_loc_5383 : ∀ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, symplectic_level_condition δ →
      ∀ τ, Siegel_1 τ → ∀ s, siegel_factor_condition δ τ s →
        s ^ 2 = integral_matrix_phase δ * (siegel_action_denominator δ τ).det := by
    intro δ hδ τ hτ s hs
    obtain ⟨commuting_matrix_polynomial_relation, h2⟩ := symplectic_and_congruent_mod_two hδ
    obtain ⟨c, hc⟩ := hC g δ commuting_matrix_polynomial_relation h2
    obtain ⟨τ₀, h_loc_6163, s₀, hs₀, wed_100⟩ := exists_siegel_factor_with_prescribed_square hT hL hU hδ
    have h_loc_2247 : (siegel_action_denominator δ τ₀).det ≠ 0 :=
      (matrix_group_condition_holds g δ commuting_matrix_polynomial_relation τ₀ h_loc_6163).1.ne_zero
    have hc0 : c = integral_matrix_phase δ := by
      have h := hc τ₀ h_loc_6163 s₀ hs₀
      rw [wed_100] at h
      exact (mul_right_cancel₀ h_loc_2247 h).symm
    rw [hc τ hτ s hs, hc0]
  have key : ∀ δ ∈ Submonoid.closure {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ |
      symplectic_level_condition δ}, δ ∈ symplecticGroup (Fin g) ℤ ∧ matrix_congruence_condition_2 2 δ ∧
        ∀ τ, Siegel_1 τ → ∀ s, siegel_factor_condition δ τ s →
          s ^ 2 = integral_matrix_phase δ * (siegel_action_denominator δ τ).det := by
    intro δ hδ
    induction hδ using Submonoid.closure_induction_left with
    | one =>
      have h1 : symplectic_level_condition (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
        Or.inl ⟨0, Matrix.isSymm_zero, by simp [fromBlocks_one]⟩
      exact ⟨(symplectic_and_congruent_mod_two h1).1, (symplectic_and_congruent_mod_two h1).2, h_loc_5383 1 h1⟩
    | mul_left x hx y hy ih =>
      obtain ⟨h_arg_2317, hy2, h_loc_22216⟩ := ih
      obtain ⟨h_arg_6964, hx2⟩ := symplectic_and_congruent_mod_two hx
      have hxy : x * y ∈ symplecticGroup (Fin g) ℤ := mul_mem h_arg_6964 h_arg_2317
      have hxy2 : matrix_congruence_condition_2 2 (x * y) := matrix_congruence_mul hx2 hy2
      refine ⟨hxy, hxy2, fun τ hτ s hs => ?_⟩
      obtain ⟨h_loc_14012, h_loc_10052, -⟩ := matrix_group_condition_holds g y h_arg_2317 τ hτ
      have h_loc_99 : IsUnit (siegel_action_denominator y τ).det := h_loc_14012
      have hyS : Siegel_1 (siegel_action y τ) := h_loc_10052
      obtain ⟨s₂, -, hs₂⟩ := exists_nonzero_siegel_factor h_arg_2317 hy2 hτ
      obtain ⟨s₁, -, hs₁⟩ := exists_nonzero_siegel_factor h_arg_6964 hx2 hyS
      have h12 := h_loc_21030 g x y h_arg_6964 h_arg_2317 τ hτ s₁ s₂ hs₁ hs₂
      obtain ⟨c, hc⟩ := hC g (x * y) hxy hxy2
      have hss : s ^ 2 = (s₁ * s₂) ^ 2 := by rw [hc τ hτ s hs, hc τ hτ _ h12]
      rw [hss, mul_pow, h_loc_5383 x hx _ hyS s₁ hs₁, h_loc_22216 τ hτ s₂ hs₂, period_matrix_transform_cocycle x y τ h_loc_99,
        det_mul, congruence_character_mul hx2 hy2]
      ring
  intro γ hγ h4
  have h2 : matrix_congruence_condition_2 2 γ := matrix_congruence_of_dvd (by norm_num) h4
  obtain ⟨-, -, hQ⟩ := key γ (h_loc_8050 g γ hγ h2)
  have hτ := siegel_imaginary_identity g
  obtain ⟨s, -, hs⟩ := exists_nonzero_siegel_factor hγ h2 hτ
  refine ⟨_, hτ, s, hs, ?_⟩
  rw [hQ _ hτ s hs, character_eq_one_of_level_four h4, one_mul]

end w_arith.AbelianHeights_1

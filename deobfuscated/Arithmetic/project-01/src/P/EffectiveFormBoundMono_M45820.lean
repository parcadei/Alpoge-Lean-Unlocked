import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

private theorem effective_form_bound_mono (hL : bombieri_lang_height_conjecture_1) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (hL σ σ g g' P P).1 h hP

private theorem bounded_of_variable_or_constant (hL : bombieri_lang_height_conjecture_1) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : (∃ i, P = X i) ∨ P = 1 ∨ P = 0) : Bounded_1 1 P := by
  obtain ⟨-, hz, hX, hC, -⟩ := hL σ σ 1 1 P P
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · exact hX i
  · simpa using hC 1 (by norm_num)
  · exact hz

private theorem integer_polynomial_bounded (hL : bombieri_lang_height_conjecture_1) {σ : Type} {g : ℕ} (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ g) : Bounded_1 g (m : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g g 0 0).2.2.2.1 m hm
  rwa [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]

private theorem bounded_neg (hL : bombieri_lang_height_conjecture_1) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) : Bounded_1 g (-P) :=
  (hL σ σ g g P P).2.2.2.2.1 hP

private theorem bounded_add_2 (hL : bombieri_lang_height_conjecture_1) {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (P + Q) :=
  (hL σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem mv_polynomial_mul_bounded_add (hL : bombieri_lang_height_conjecture_1) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (hL σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow_1 (hL : bombieri_lang_height_conjecture_1) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem bounded_sum_and_prod (hL : bombieri_lang_height_conjecture_1) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded_1 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h s f hf

private theorem bounded_det_2 (hL : bombieri_lang_height_conjecture_1) {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded_1 g (M i j)) :
    Bounded_1 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h M hM

variable {s r : ℕ} {φ : Type}

private theorem matrix_entry_poly_bounded (hL : bombieri_lang_height_conjecture_1) {γ : Type} (j : Fin (s + 1)) (f : φ)
    (q : Fin (s + r) × Fin (s + r)) : Bounded_1 1 (matrix_entry_poly (γ := γ) j f q) := by
  apply bounded_of_variable_or_constant hL
  unfold matrix_entry_poly
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)

private theorem bounded_adjugate_entry (hL : bombieri_lang_height_conjecture_1) (𝓛 : PointedFieldExtension (Fin s) r) (j : Fin (s + 1))
    (f : φ) (k i : Fin (s + r)) :
    Bounded_1 ((s + r) * (1 + (s + r))) ((polynomial_block_matrix (φ := φ) 𝓛 j f).adjugate k i) := by
  rw [Matrix.adjugate_apply]
  have h := bounded_det_2 hL (g := 1) ((polynomial_block_matrix (φ := φ) 𝓛 j f).updateRow i (Pi.single k 1))
    (fun a b => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · apply bounded_of_variable_or_constant hL
        rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact matrix_entry_poly_bounded hL j f (a, b))
  simpa using h

private theorem infinite_place_theta_matrix_bounded (hL : bombieri_lang_height_conjecture_1) {g : ℕ} (P : SplitIndexSystem s r φ)
    (𝓛 : PointedFieldExtension (Fin s) r) (hσ : ∀ (j : ℕ) k, P.σ j k ≤ g) (j : Fin (s + 1)) (f : φ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) : Bounded_1 (g + 2) (infinite_place_theta_matrix P 𝓛 j f l k) := by
  have hu : Bounded_1 1 (eventually_norm_sub_fderiv_le_second_variable (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) :=
    bounded_of_variable_or_constant hL (Or.inl ⟨_, rfl⟩)
  have wed_100 : Bounded_1 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply bounded_of_variable_or_constant hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : Bounded_1 1 (P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := 𝓛.γ)) j l k) := by
    apply bounded_of_variable_or_constant hL
    unfold SplitIndexSystem.valuation_comparison_of_linear_forms
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := mv_polynomial_mul_bounded_add hL (mv_polynomial_mul_bounded_add hL hu (bounded_pow_1 hL wed_100 (P.σ j k))) hF
  refine effective_form_bound_mono hL ?_ h
  have := hσ j k
  omega

theorem indexed_coordinate_polynomial_bounded : split_indexed_coordinate_poly_bound := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f l i
  obtain ⟨hN, -, hg⟩ := hS
  obtain ⟨-, -, -, h_loc_17433, h_arg_12112, -⟩ := hN
  have hσ : ∀ (j : ℕ) k, P.σ j k ≤ g := fun j k => (h_arg_12112 j).2 k
  have hng : s + r ≤ g := by omega
  have hA : Bounded_1 (g + 2 + (s + r) * (1 + (s + r)) + (s + r))
      ((infinite_place_theta_matrix P 𝓛 j f * (polynomial_block_matrix 𝓛 j f).adjugate) l i) := by
    rw [Matrix.mul_apply]
    have h := (bounded_sum_and_prod hL Finset.univ _ (fun k _ =>
      mv_polynomial_mul_bounded_add hL (infinite_place_theta_matrix_bounded hL P 𝓛 hσ j f l k) (bounded_adjugate_entry hL 𝓛 j f k i))).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have he : Bounded_1 g (((P.shape f).e l : ℤ) : Poly 𝓛.γ s r φ) := by
    apply integer_polynomial_bounded hL
    have h1 := (h_loc_17433 f).1 l
    have h2 : W < 2 ^ g := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    omega
  have hy : Bounded_1 1 (split_coordinate_poly (γ := 𝓛.γ) P j f i) := by
    apply bounded_of_variable_or_constant hL
    unfold split_coordinate_poly
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : Bounded_1 ((s + r) * 1) (∏ i' : Fin (s + r), matrix_entry_poly (γ := 𝓛.γ) j f (i', i')) := by
    have h := (bounded_sum_and_prod hL Finset.univ _ (fun i' _ =>
      matrix_entry_poly_bounded (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := mv_polynomial_mul_bounded_add hL (mv_polynomial_mul_bounded_add hL he hy) hd
  have hB' : Bounded_1 (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := effective_form_bound_mono hL (by omega) hB
  have hsub := bounded_add_2 hL hA (bounded_neg hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine effective_form_bound_mono hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end w_arith.FixedDegree_1

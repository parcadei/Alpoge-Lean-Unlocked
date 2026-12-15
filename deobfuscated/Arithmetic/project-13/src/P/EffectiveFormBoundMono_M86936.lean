import P.ExistsGeometricBoundOfGenerators_M29086

namespace w_arith.FixedDegree_1
open Fintype (card)
open PolynomialSubstitution_12 (polynomial_index_family)

namespace split_system_polynomial_image_condition

theorem cardinality_polynomial_bound (s r : ℕ) (φ : Type) [Fintype φ] :
    card (polynomial_index_family s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [polynomial_index_family, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem succ_mul_le_prime_power_window {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem add_mul_le_iterate {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end split_system_polynomial_image_condition

theorem polynomial_image_property : split_system_polynomial_image_condition := by
  intro s r φ _
  rw [split_system_polynomial_image_condition.cardinality_polynomial_bound]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := split_system_polynomial_image_condition.succ_mul_le_prime_power_window (n := s + r) hs
  have h2 := split_system_polynomial_image_condition.add_mul_le_iterate (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

theorem multivariate_reduction_holds : bounded_mul_prod_pow_sub := by
  intro hL σ ι _ F a N B b k ha hF
  have ten_101 : ∀ i, Bounded_1 (N * B) (F i ^ (N - k i)) := fun i =>
    (hL σ σ ((N - k i) * B) (N * B) (F i ^ (N - k i)) 0).1
      (Nat.mul_le_mul_right B (Nat.sub_le N (k i)))
      ((hL σ σ B 0 (F i) 0).2.2.2.2.2.2.2.1 (hF i) (N - k i))
  have height_bound_prod : Bounded_1 (card ι * (N * B)) (∏ i, F i ^ (N - k i)) := by
    have h := ((hL σ ι (N * B) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun i => F i ^ (N - k i)) fun i _ => ten_101 i).2
    simpa [Finset.card_univ] using h
  exact (hL σ σ b (card ι * (N * B)) a (∏ i, F i ^ (N - k i))).2.2.2.2.2.2.1 ha height_bound_prod

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12
open Fintype (card)

namespace quadratic_polynomial_bound

variable {σ : Type}

theorem effective_form_bound_mono (hL : bombieri_lang_height_conjecture_1) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (hL σ σ g g' P P).1 h hP

theorem bounded_zero_1 (hL : bombieri_lang_height_conjecture_1) (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem degree_coeff_bound_variable (hL : bombieri_lang_height_conjecture_1) (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem bounded_of_variable_or_constant (hL : bombieri_lang_height_conjecture_1) : Bounded_1 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem bounded_pderiv_3 (hL : bombieri_lang_height_conjecture_1) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (i : σ) :
    Bounded_1 (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename_of_le {τ : Type} (hL : bombieri_lang_height_conjecture_1) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P)
    (f : σ → τ) : Bounded_1 g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem bounded_det_2 (hL : bombieri_lang_height_conjecture_1) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded_1 g (M i j)) : Bounded_1 (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem nested_polynomial_eval_iterate (hL : bombieri_lang_height_conjecture_1) {s r : ℕ} {φ γ : Type} (P : SplitIndexSystem s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded_1 1 (P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := γ) (φ := φ)) j l k) := by
  unfold SplitIndexSystem.valuation_comparison_of_linear_forms
  split_ifs
  · exact degree_coeff_bound_variable hL _
  · exact bounded_of_variable_or_constant hL
  · exact bounded_zero_1 hL 1

theorem split_index_bounded (hL : bombieri_lang_height_conjecture_1) {s r : ℕ} {φ γ : Type} (P : SplitIndexSystem s r φ) (j : ℕ) :
    Bounded_1 ((s + r) * (1 + (s + r))) (split_index_polynomial_1 (γ := γ) (φ := φ) P j) :=
  bounded_det_2 hL _ fun _ _ => nested_polynomial_eval_iterate hL P j _ _

theorem etale_jacobian_bounded (hL : bombieri_lang_height_conjecture_1) {s r g : ℕ} {φ : Type} (𝓛 : PointedFieldExtension (Fin s) r)
    (h : 𝓛.Pol_100 g) : Bounded_1 (r * (2 * g + r)) (etale_jacobian_matrix (φ := φ) 𝓛) := by
  unfold etale_jacobian_matrix complement_jacobian
  refine bounded_rename_of_le hL (bounded_det_2 hL _ fun i j => ?_) _
  exact bounded_pderiv_3 hL (bounded_rename_of_le hL (h.2.2 i) _) _

end quadratic_polynomial_bound

open quadratic_polynomial_bound in
theorem quadratic_polynomial_bound_holds : quadratic_polynomial_bound := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact effective_form_bound_mono hL h1 (degree_coeff_bound_variable hL _)
  · exact effective_form_bound_mono hL h1 (degree_coeff_bound_variable hL _)
  · exact effective_form_bound_mono hL h1 (by simpa [split_index_polynomial, size] using degree_coeff_bound_variable hL _)
  · refine effective_form_bound_mono hL ?_ (split_index_bounded hL P j)
    nlinarith
  · refine effective_form_bound_mono hL h1 ?_
    show Bounded_1 1 (matrix_entry_poly _ _ _)
    simpa [matrix_entry_poly] using degree_coeff_bound_variable hL _
  · refine effective_form_bound_mono hL ?_ (etale_jacobian_bounded hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12
open Fintype (card)

namespace polynomial_divisibility_condition_2

theorem card_polynomial_variables_le {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (polynomial_variable_type_1 s r φ) ≤ (g + 2) ^ 3 := by
  simp only [polynomial_variable_type_1, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem split_system_height_estimate (hL : bombieri_lang_height_conjecture_1) (hF : bounded_mul_prod_pow_sub) (hU : quadratic_polynomial_bound)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : SplitIndexSystem s r φ} {𝓛 : PointedFieldExtension (Fin s) r}
    (hP : split_system_bounds D W T θ e t g P 𝓛) (k : polynomial_variable_type_1 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : Bounded_1 b a) : Bounded_1 (b + 9 * (g + 2) ^ 7) (exists_affine_germ_fraction P 𝓛 g k a) := by
  have hc : card (polynomial_variable_type_1 s r φ) ≤ (g + 2) ^ 3 :=
    card_polynomial_variables_le (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (split_index_polynomial P 𝓛) a (place_degree_bound g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (polynomial_variable_type_1 s r φ) * (place_degree_bound g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (place_degree_bound g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have h_loc_14860 : (g + 2) ^ 3 * (place_degree_bound g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [place_degree_bound]; ring
  omega

theorem ten_mul_seventh_pow_le (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end polynomial_divisibility_condition_2

open polynomial_divisibility_condition_2 in
theorem polynomial_divisibility_1 : polynomial_divisibility_condition_2 := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlo_156 := ten_mul_seventh_pow_le g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : Bounded_1 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ polynomial_index_family s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := split_system_height_estimate hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : exists_affine_germ_fraction P 𝓛 g (fun _ => 0) 1 = exists_denominator_of_polynomial_relation P 𝓛 g := by
      simp [exists_affine_germ_fraction, exists_denominator_of_polynomial_relation]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := split_system_height_estimate hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

namespace auxiliary_complexity_bounds

variable {σ : Type}

private lemma mono (hL : bombieri_lang_height_conjecture_1) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma bounded_variable (hL : bombieri_lang_height_conjecture_1) (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma bounded_zero_3 (hL : bombieri_lang_height_conjecture_1) (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma bounded_one_2 (hL : bombieri_lang_height_conjecture_1) (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma bounded_variable_pow (hL : bombieri_lang_height_conjecture_1) (i : σ) (k : ℕ) :
    Bounded_1 k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (bounded_variable hL i) k

private lemma bounded_variable_mul_pow (hL : bombieri_lang_height_conjecture_1) (i i' : σ) (k : ℕ) :
    Bounded_1 (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (bounded_variable hL i) (bounded_variable_pow hL i' k)

end auxiliary_complexity_bounds

open auxiliary_complexity_bounds in
theorem auxiliary_complexity_bounds_hold : auxiliary_complexity_bounds := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, Bounded_1 ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (bounded_variable hL i)
  have h0 : Bounded_1 ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := bounded_zero_3 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact bounded_one_2 hL _
  · unfold matrix_entry_poly
    split_ifs
    · exact hX _
    · exact h0
  · unfold split_coordinate_poly
    split_ifs
    · exact hX _
    · exact h0
  · unfold source_coordinate_polynomial exists_geometric_bound_of_generators eventually_norm_sub_fderiv_le_second_variable
    have := hW f l
    exact mono hL (by omega) (bounded_variable_mul_pow hL _ _ _)
  · unfold target_coordinate_polynomial eventually_norm_sub_fderiv_le_second_variable
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (bounded_variable_pow hL _ _)
  · unfold parameter_polynomial exists_geometric_bound_of_generators
    exact mono hL (by split_ifs <;> omega) (bounded_variable_pow hL _ _)

end w_arith.FixedDegree_1

end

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

end

module
public import P.ExistsAlgClosedValuationExtension_M83298

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime.rational_matrix_bound_3
open Module AbcStatement_1 Filter w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion

section Algebra
variable {K : Type} [Field K] [CharZero K]

theorem derivation_pairing_add {ι : Type} [Fintype ι] (f g : ι → K) (v h : Derivation ℚ K K) :
    reflected_polynomial_derivation_bound f g (v + h) = reflected_polynomial_derivation_bound f g v + reflected_polynomial_derivation_bound f g h := by
  simp only [reflected_polynomial_derivation_bound, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

theorem derivation_pairing_smul {ι : Type} [Fintype ι] (f g : ι → K) (a : K) (v : Derivation ℚ K K) :
    reflected_polynomial_derivation_bound f g (a • v) = a * reflected_polynomial_derivation_bound f g v := by
  simp only [reflected_polynomial_derivation_bound, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem reflected_derivation_neg {ι : Type} [Fintype ι] (f g : ι → K) (v : Derivation ℚ K K) :
    reflected_polynomial_derivation_bound f g (-v) = -reflected_polynomial_derivation_bound f g v := by
  simp only [reflected_polynomial_derivation_bound, Derivation.neg_apply, neg_div, mul_neg, Finset.sum_neg_distrib]

theorem derivation_span_congr {ι ι' κ : Type} [Fintype ι] [Fintype ι'] {f g : ι → K} {f' g' : ι' → K}
    {b : κ → Derivation ℚ K K} (h : ∀ x, reflected_polynomial_derivation_bound f g (b x) = reflected_polynomial_derivation_bound f' g' (b x)) {v : Derivation ℚ K K}
    (wed_100 : v ∈ Submodule.span K (Set.range b)) : reflected_polynomial_derivation_bound f g v = reflected_polynomial_derivation_bound f' g' v := by
  induction wed_100 using Submodule.span_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact h y
  | zero => simp [reflected_polynomial_derivation_bound]
  | add x y _ _ hx hy => rw [derivation_pairing_add, derivation_pairing_add, hx, hy]
  | smul a x _ hx => rw [derivation_pairing_smul, derivation_pairing_smul, hx]

theorem reflected_derivation_factor_coordinate {n : ℕ} (f γ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0) (v : Derivation ℚ K K) :
    reflected_polynomial_derivation_bound f γ v = γ l * reflected_polynomial_derivation_bound f (fun k => γ k / γ l) v := by
  simp only [reflected_polynomial_derivation_bound, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by field_simp

theorem derivation_bound_of_vanishing (bracket : absolute_value_independence_condition) {n : ℕ} (f γ e φ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0)
    (he : ∀ k (D : Derivation ℚ K K), D (γ k / γ l) = e k * (D (φ k) / φ k)) (x y : Derivation ℚ K K)
    (hx : reflected_polynomial_derivation_bound f γ x = 0) (hy : reflected_polynomial_derivation_bound f γ y = 0) :
    reflected_polynomial_derivation_bound f γ ⁅x, y⁆ = ∑ k, γ l * e k * (x (f k) / f k * (y (φ k) / φ k) - x (φ k) / φ k * (y (f k) / f k)) := by
  have hx' : reflected_polynomial_derivation_bound f (fun k => γ k / γ l) x = 0 := by
    rw [reflected_derivation_factor_coordinate f γ hl] at hx; exact (mul_eq_zero.1 hx).resolve_left hl
  have hy' : reflected_polynomial_derivation_bound f (fun k => γ k / γ l) y = 0 := by
    rw [reflected_derivation_factor_coordinate f γ hl] at hy; exact (mul_eq_zero.1 hy).resolve_left hl
  rw [reflected_derivation_factor_coordinate f γ hl, bracket K (Fin n) f _ x y hx' hy', alternating_log_derivation_pairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [he k y, he k x]; ring

def ternary_weighted_coordinate {n : ℕ} (g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then 0 else if χ k = 1 then g k else 1 + g k

def selected_coordinate_1 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then f k else if χ k = 1 then g k else 1 + g k

theorem derivation_eq_scaled_log_derivative {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n)
    (h0 : χ k = 0 → g k = 0) (h1 : χ k = 1 → g k ≠ 0) (h2 : χ k ≠ 0 → χ k ≠ 1 → 1 + g k ≠ 0)
    (D : Derivation ℚ K K) : D (g k) = ternary_weighted_coordinate g χ k * (D (selected_coordinate_1 f g χ k) / selected_coordinate_1 f g χ k) := by
  unfold ternary_weighted_coordinate selected_coordinate_1
  by_cases c0 : χ k = 0
  · simp [c0, h0 c0]
  by_cases c1 : χ k = 1
  · simp only [if_neg c0, if_pos c1]; field_simp [h1 c1]
  · simp only [if_neg c0, if_neg c1]
    have h := h2 c0 c1
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp

theorem log_derivative_factors_cases {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) :
    (χ k = 0 → ternary_weighted_coordinate g χ k = 0 ∧ selected_coordinate_1 f g χ k = f k) ∧
    (χ k = 1 → ternary_weighted_coordinate g χ k = g k ∧ selected_coordinate_1 f g χ k = g k) ∧
    (χ k = 2 → ternary_weighted_coordinate g χ k = 1 + g k ∧ selected_coordinate_1 f g χ k = 1 + g k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp +decide [ternary_weighted_coordinate, selected_coordinate_1, h]

end Algebra

section ArithmeticHypotheses

theorem hilbert_growth_bound_nonneg {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ) (A : ι → κ → F) :
    0 ≤ hilbert_growth_and_card_bound w A :=
  Real.iSup_nonneg fun _ => w.nonneg _

theorem abs_one_add_eq_one_1 {w : AbsoluteValue ℚ ℝ} (hw : IsNonarchimedean w) {x : ℚ} (hx : w x < 1) :
    w (1 + x) = 1 := by
  have h1 : w (1 + x) ≤ 1 := (hw 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  have h2 : (1 : ℝ) ≤ max (w (1 + x)) (w (-x)) := by
    have := hw (1 + x) (-x); rwa [add_neg_cancel_right, map_one] at this
  rw [map_neg_eq_map] at h2
  rcases le_max_iff.1 h2 with h | h
  · exact le_antisymm h1 h
  · exact absurd h (not_le.2 hx)

theorem bounded_coeff_linear_relation {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq κ] (w : AbsoluteValue ℚ ℝ)
    (N : ℝ) (hN : ∀ (A : ι → κ ⊕ Unit → ℚ) (c : Unit → τ → ℚ) (l : τ → ι), 0 < hilbert_growth_and_card_bound w A →
      (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
      w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ≤
        etale_solution_of_coarsening w N * hilbert_growth_and_card_bound w A)
    (A : ι → κ ⊕ Unit → ℚ) (γ : τ → ℚ) (l : τ → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < hilbert_growth_and_card_bound w A) (hρ : ρ ≠ 0)
    (hγ : ∀ k, w (γ k) ≤ w ρ) (h_loc_19218 : w ρ ≤ B) (exists_det_difference_representation : ∀ a, ∑ k, γ k * A (l k) (.inl a) = 0) :
    w (∑ k, γ k * A (l k) (.inr ())) * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ≤ etale_solution_of_coarsening w N * B * hilbert_growth_and_card_bound w A := by
  have h_lt_517 : 0 < w ρ := w.pos_iff.2 hρ
  have hsum : ∀ x, ∑ k, γ k / ρ * A (l k) x = (∑ k, γ k * A (l k) x) / ρ := fun x => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A (fun _ k => γ k / ρ) l hA
    (fun _ k => by rw [map_div₀, div_le_one h_lt_517]; exact hγ k)
    (fun _ a => by rw [hsum, exists_det_difference_representation a, zero_div])
  rw [Matrix.det_unique, Matrix.of_apply, hsum, map_div₀] at h
  set S := w (∑ k, γ k * A (l k) (.inr ()))
  set V₁ := hilbert_growth_and_card_bound w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ := hilbert_growth_bound_nonneg w _
  have hS : 0 ≤ S := w.nonneg _
  have hs : 0 ≤ etale_solution_of_coarsening w N := by
    by_contra hneg
    have h0 : 0 ≤ S / w ρ * V₁ := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hA]
  calc S * V₁ = w ρ * (S / w ρ * V₁) := by field_simp
    _ ≤ w ρ * (etale_solution_of_coarsening w N * hilbert_growth_and_card_bound w A) := mul_le_mul_of_nonneg_left h h_lt_517.le
    _ ≤ B * (etale_solution_of_coarsening w N * hilbert_growth_and_card_bound w A) := mul_le_mul_of_nonneg_right h_loc_19218 (mul_nonneg hs hA.le)
    _ = etale_solution_of_coarsening w N * B * hilbert_growth_and_card_bound w A := by ring

theorem paired_rational_relation {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {n : ℕ}
    (w : AbsoluteValue ℚ ℝ) (N : ℝ)
    (hN : ∀ (A : ι → κ ⊕ μ → ℚ) (c : Fin n ⊕ Fin n → ℚ) (l r : Fin n ⊕ Fin n → ι), 0 < hilbert_growth_and_card_bound w A →
      (∀ t, w (c t) ≤ 1) →
      (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
      w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ^ 2 ≤ etale_solution_of_coarsening w N * hilbert_growth_and_card_bound w A ^ 2)
    (A : ι → κ ⊕ μ → ℚ) (C : Fin n → ℚ) (affine_lie_morphism_of_torsion_fixed h_arg_2114 : Fin n → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < hilbert_growth_and_card_bound w A) (hρ : ρ ≠ 0)
    (hC : ∀ k, w (C k) ≤ w ρ) (h_loc_19218 : w ρ ≤ B)
    (h_loc_1568 : ∀ a x, ∑ k, (C k * A (affine_lie_morphism_of_torsion_fixed k) (.inl a) * A (h_arg_2114 k) x - C k * A (h_arg_2114 k) (.inl a) * A (affine_lie_morphism_of_torsion_fixed k) x) = 0 ∧
      ∑ k, (C k * A (affine_lie_morphism_of_torsion_fixed k) x * A (h_arg_2114 k) (.inl a) - C k * A (h_arg_2114 k) x * A (affine_lie_morphism_of_torsion_fixed k) (.inl a)) = 0) :
    w (Matrix.of fun a b => ∑ k, (C k * A (affine_lie_morphism_of_torsion_fixed k) (.inr a) * A (h_arg_2114 k) (.inr b) -
        C k * A (h_arg_2114 k) (.inr a) * A (affine_lie_morphism_of_torsion_fixed k) (.inr b))).det * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ^ 2 ≤
      etale_solution_of_coarsening w N * B ^ Fintype.card μ * hilbert_growth_and_card_bound w A ^ 2 := by
  have h_lt_517 : 0 < w ρ := w.pos_iff.2 hρ
  set c : Fin n ⊕ Fin n → ℚ := Sum.elim (fun k => C k / ρ) fun k => -(C k / ρ)
  set l : Fin n ⊕ Fin n → ι := Sum.elim affine_lie_morphism_of_torsion_fixed h_arg_2114
  set r : Fin n ⊕ Fin n → ι := Sum.elim h_arg_2114 affine_lie_morphism_of_torsion_fixed
  have key : ∀ x y, ∑ t, c t * A (l t) x * A (r t) y =
      (∑ k, (C k * A (affine_lie_morphism_of_torsion_fixed k) x * A (h_arg_2114 k) y - C k * A (h_arg_2114 k) x * A (affine_lie_morphism_of_torsion_fixed k) y)) / ρ := fun x y => by
    simp only [c, l, r, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A c l r hA
    (fun t => by
      rcases t with k | k
      · simp only [c, Sum.elim_inl]; rw [map_div₀, div_le_one h_lt_517]; exact hC k
      · simp only [c, Sum.elim_inr]; rw [map_neg_eq_map, map_div₀, div_le_one h_lt_517]; exact hC k)
    (fun a x => ⟨by rw [key, (h_loc_1568 a x).1, zero_div], by rw [key, (h_loc_1568 a x).2, zero_div]⟩)
  set M := Matrix.of fun a b => ∑ k, (C k * A (affine_lie_morphism_of_torsion_fixed k) (.inr a) * A (h_arg_2114 k) (.inr b) -
    C k * A (h_arg_2114 k) (.inr a) * A (affine_lie_morphism_of_torsion_fixed k) (.inr b))
  have hM : (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)) = ρ⁻¹ • M := by
    ext a b; simp only [Matrix.of_apply, key, Matrix.smul_apply, smul_eq_mul, M]; ring
  rw [hM, Matrix.det_smul, map_mul, map_pow, map_inv₀] at h
  set S := w M.det
  set V₁ := hilbert_growth_and_card_bound w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ ^ 2 := sq_nonneg _
  have hS : 0 ≤ S := w.nonneg _
  have hp : 0 < w ρ ^ Fintype.card μ := pow_pos h_lt_517 _
  have hs : 0 ≤ etale_solution_of_coarsening w N := by
    by_contra hneg
    have h0 : 0 ≤ (w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2 := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) (pow_pos hA 2)]
  calc S * V₁ ^ 2 = w ρ ^ Fintype.card μ * ((w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2) := by
        rw [inv_pow]; field_simp
    _ ≤ w ρ ^ Fintype.card μ * (etale_solution_of_coarsening w N * hilbert_growth_and_card_bound w A ^ 2) := mul_le_mul_of_nonneg_left h hp.le
    _ ≤ B ^ Fintype.card μ * (etale_solution_of_coarsening w N * hilbert_growth_and_card_bound w A ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_lt_517.le h_loc_19218 _) (mul_nonneg hs (pow_pos hA 2).le)
    _ = etale_solution_of_coarsening w N * B ^ Fintype.card μ * hilbert_growth_and_card_bound w A ^ 2 := by ring

end ArithmeticHypotheses

section Values
variable (𝒮 : SmoothHomogeneousPresentation)

theorem valuation_sum_mul (values : ded_100) {τ : Type} [Fintype τ] (a b : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, a k * b k) = ∑ k, 𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Bool × τ)
    (fun p => if p.1 then a p.2 else b p.2) (∑ k, MvPolynomial.X (true, k) * MvPolynomial.X (false, k))
  simpa using h

theorem valuation_sum_product_sub (values : ded_100) {τ : Type} [Fintype τ] (a b c d e : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, (a k * b k * c k - a k * d k * e k)) =
      ∑ k, (𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) * 𝒮.𝔸.val i (c k) -
        𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (d k) * 𝒮.𝔸.val i (e k)) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Fin 5 × τ) (fun p => ![a, b, c, d, e] p.1 p.2)
    (∑ k, (MvPolynomial.X (0, k) * MvPolynomial.X (1, k) * MvPolynomial.X (2, k) -
      MvPolynomial.X (0, k) * MvPolynomial.X (3, k) * MvPolynomial.X (4, k)))
  simpa using h

theorem derivation_coordinate_matrix_apply (X : MonicPolynomialSystem 𝒮) {κ : Type} (Φ : Finset X.K) (v : κ → Derivation ℚ X.K X.K) (i : ℕ)
    (w : Option Nat.Primes) {f : X.K} (hf : f ∈ Φ) (h : X.parametrization_support_condition i w f) (a : κ) :
    exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w ⟨f, hf⟩ a = 𝒮.𝔸.val i (X.ι (v a f / f)) := by
  unfold exists_complementary_rank_minor; exact if_pos h

theorem normalized_log_square_eq_twice_height (X : MonicPolynomialSystem 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (u : κ → Derivation ℚ X.K X.K) (i : ℕ) :
    (∑ᶠ w, Real.log (hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X u) i w) ^ 2)) / 𝒮.J i =
      2 * (derivation_height X Φ u i / 𝒮.J i) := by
  simp only [Real.log_pow, derivation_height]
  rw [← mul_finsum]; push_cast; ring

end Values

end w_arith.V.weighted_order_bound.is_surjective_mod_prime.rational_matrix_bound_3

namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime
open Module AbcStatement_1 Filter w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion rational_matrix_bound_3

theorem prime_abs_value_condition_holds : prime_abs_value_condition_2 := by
  intro values exists_finsupp_finite_place_exponents prime_absolute_value_condition_5 prime_abs_value_condition_1 filtered_piece_le_homogeneous_image h_arg_7547 bracket 𝒮 X Φ n r c r' f₀ g₀ b v t μ 𝒯 hΦ hb wed_100 ht hlo_136
    hinv exists_det_difference_representation hlast h_loc_1568 dif_105 h_arg_3353 h_loc_18716
  classical
  obtain ⟨hq, -, -, eva_108, -, -, -, h_ne_zero_704⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨mat_106, hnon, -⟩ := exists_finsupp_finite_place_exponents
  have hb₁ : IndependentTriple X fun x : Fin r ⊕ Fin c => b (.inl x) :=
    ⟨fun _ => hb.1 _, hb.2.comp Sum.inl Sum.inl_injective⟩
  have hu : IndependentTriple X fun a : Fin r => b (.inl (.inl a)) :=
    ⟨fun _ => hb.1 _, hb.2.comp (fun a : Fin r => Sum.inl (Sum.inl a)) (Sum.inl_injective.comp Sum.inl_injective)⟩
  obtain ⟨hV, h_loc_13299⟩ := prime_absolute_value_condition_5 𝒮 X Φ _ b r' v hΦ hb wed_100 hlo_136
  obtain ⟨hV₁, h_arg_14709⟩ := prime_absolute_value_condition_5 𝒮 X Φ _ (fun x : Fin r ⊕ Fin c => b (.inl x)) (r + c)
    (fun j => b (.inl (finSumFinEquiv.symm j))) hΦ hb₁
    ⟨fun _ => hb₁.1 _, hb₁.2.comp _ finSumFinEquiv.symm.injective⟩
    (congrArg (Submodule.span X.K) (finSumFinEquiv.symm.surjective.range_comp _).symm)
  obtain ⟨h_ne_zero_1096, h_arg_1485⟩ := prime_absolute_value_condition_5 𝒮 X Φ _ (fun a : Fin r => b (.inl (.inl a))) r
    (fun a => b (.inl (.inl a))) hΦ hu hu rfl
  obtain ⟨N₁, hN₁⟩ := filtered_piece_le_homogeneous_image Φ (Fin r ⊕ Fin c) Unit (Fin n)
  obtain ⟨N₂, hN₂⟩ := h_arg_7547 Φ (Fin r) (Fin c) (Fin n ⊕ Fin n)
  have h_loc_19329 : ∀ p ∈ 𝒯, ∀ z ∈ Submodule.span X.K (Set.range b), reflected_polynomial_derivation_bound p.1 p.2 z = reflected_polynomial_derivation_bound f₀ g₀ z :=
    fun p hp _ hz => derivation_span_congr (h_arg_3353 p hp).1 hz
  have hmem : ∀ x y : Fin r ⊕ Fin c, ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
    hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
  have h_loc_22191 : ∀ p ∈ 𝒯, ∀ x, reflected_polynomial_derivation_bound p.1 p.2 (b (.inl x)) = 0 := fun p hp x => ((h_arg_3353 p hp).1 _).trans (exists_det_difference_representation x)
  have coefficient_linear_map_3 : ∀ p ∈ 𝒯, ∀ z, ∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k) =
      t * X.ι (reflected_polynomial_derivation_bound f₀ g₀ (b z)) := by
    intro p hp z
    rw [← (h_arg_3353 p hp).1 z, reflected_polynomial_derivation_bound, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  obtain ⟨C, hC⟩ : ∃ C : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → 𝒮.𝔸.L,
      C = fun p l χ k => t * X.ι (p.2 l * ternary_weighted_coordinate (fun k => p.2 k / p.2 l) χ k) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → X.K,
      φ = fun p l χ k => selected_coordinate_1 p.1 (fun k => p.2 k / p.2 l) χ k := ⟨_, rfl⟩
  have h_mem_2467 : ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3), p.2 l ≠ 0 →
      (∀ k, χ k = 0 → p.2 k / p.2 l = 0) → (∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0) →
      (∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0) → ∀ x y : Fin r ⊕ Fin c,
      ∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) * X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k)) =
        t * X.ι (reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl x), b (.inl y)⁆) := by
    intro p hp l χ hl h0 h1 h2 x y
    subst hC hφ
    rw [← h_loc_19329 p hp _ (hmem x y), derivation_bound_of_vanishing bracket p.1 p.2 _ _ hl
      (fun k D => derivation_eq_scaled_log_derivative p.1 (fun k => p.2 k / p.2 l) χ k (h0 k) (h1 k) (h2 k) D) _ _
      (h_loc_22191 p hp x) (h_loc_22191 p hp y), map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [map_mul, map_sub]; ring
  obtain ⟨signed_level_action_growth_bounds, h_arg_12052⟩ : ∃ signed_level_action_growth_bounds : Matrix (Fin c) (Fin c) 𝒮.𝔸.L,
      signed_level_action_growth_bounds = Matrix.of fun a a' => t * X.ι (reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := ⟨_, rfl⟩
  have hML : signed_level_action_growth_bounds.det =
      t ^ c * X.ι (Matrix.of fun a a' => reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det := by
    have h : signed_level_action_growth_bounds = t • X.ι.mapMatrix (Matrix.of fun a a' => reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := by
      ext a a'; simp [h_arg_12052]
    rw [h, Matrix.det_smul, Fintype.card_fin, RingHom.map_det]
  have inverse_matrix_relations : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := (hq 0).mono fun i h => by simpa using h
  have h_ne_zero_846 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k, t * X.ι (p.2 k) ≠ 0 → 𝒮.𝔸.val i (t * X.ι (p.2 k)) ≠ 0 :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => by
      by_cases h0 : t * X.ι (p.2 k) = 0
      · exact Eventually.of_forall fun i h => (h h0).elim
      · exact (eva_108 _ h0).mono fun i hi _ => hi
  have coordinate_projection_1 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ z, 𝒮.𝔸.val i (∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k)) =
      ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * 𝒮.𝔸.val i (X.ι (b z (p.1 k) / p.1 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun z => valuation_sum_mul 𝒮 values _ _
  have h_mem_301 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) * X.ι (p.2 k / p.2 l)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) * 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_mul _ _
  have h_mem : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l,
      𝒮.𝔸.val i (1 + X.ι (p.2 k / p.2 l)) = 1 + 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l =>
      (𝒮.𝔸.val_add 1 _).mp (𝒮.𝔸.val_one.mono fun i h1 h => by rw [h, h1])
  have h_mem_1590 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) + t * X.ι (p.2 k)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) + 𝒮.𝔸.val i (t * X.ι (p.2 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_add _ _
  have h_mem_870 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3) (x y : Fin r ⊕ Fin c),
      𝒮.𝔸.val i (∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) *
          X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k))) =
      ∑ k, (𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (p.1 k) / p.1 k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (φ p l χ k) / φ p l χ k)) -
        𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (φ p l χ k) / φ p l χ k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (p.1 k) / p.1 k))) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun l => eventually_all.2 fun χ =>
      eventually_all.2 fun x => eventually_all.2 fun y => valuation_sum_product_sub 𝒮 values _ _ _ _ _
  have h_loc_5963 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i signed_level_action_growth_bounds.det = (signed_level_action_growth_bounds.map (𝒮.𝔸.val i)).det := h_ne_zero_704 (Fin c) signed_level_action_growth_bounds
  have signed_level_compact_cover_criterion : ∀ᶠ i in 𝒮.U, ∀ w,
      rational_place_norm w (𝒮.𝔸.val i (t * X.ι (reflected_polynomial_derivation_bound f₀ g₀ (b (.inr ()))))) *
          hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ≤
        etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N₁ * bound 𝒮 μ i w ^ 1 * hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X b) i w) ∧
      rational_place_norm w (𝒮.𝔸.val i
          (t ^ c * X.ι (Matrix.of fun a a' => reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)) *
          hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2 ≤
        etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N₂ * bound 𝒮 μ i w ^ c *
          hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2 := by
    filter_upwards [h_loc_18716, inverse_matrix_relations, h_ne_zero_846, coordinate_projection_1, h_mem_301, h_mem, h_mem_1590, h_mem_870, h_loc_5963, hV, hV₁] with
      i hs e0 h_arg_11054 h_arg_9836 h_mem_2045 h_arg_563 add_mem_1 h_arg_9309 h_mem_1408 h_loc_18471 h_arg_13380
    intro w
    obtain ⟨p, hp, hlo_148⟩ := hs w
    obtain ⟨k₀, hk₀⟩ : ∃ k, p.2 k ≠ 0 := by
      by_contra hcon; push_neg at hcon
      apply hlast; rw [← (h_arg_3353 p hp).1]; simp [reflected_polynomial_derivation_bound, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun k => exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (t * X.ι (p.2 k)))) ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      fun k => hl k (Finset.mem_univ _)
    have h_lt_112 : 0 < exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      lt_of_lt_of_le ((exists_alg_closed_valuation_extension w).pos_iff.2 (h_arg_11054 p hp k₀ (mul_ne_zero ht ((map_ne_zero _).2 hk₀)))) (hle k₀)
    have hρ : 𝒮.𝔸.val i (t * X.ι (p.2 l)) ≠ 0 := (exists_alg_closed_valuation_extension w).pos_iff.1 h_lt_112
    have h_ne_zero_920 : p.2 l ≠ 0 := by
      intro h0; apply hρ; rw [h0, map_zero, mul_zero, e0]
    have h_loc_19218 : exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (t * X.ι (p.2 l))) ≤ bound 𝒮 μ i w := by rw [mat_106]; exact (hlo_148 l).2.2
    have hA : ∀ z, ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * exists_complementary_rank_minor X Φ (derivation_coordinates X b) i w ⟨p.1 k, (hlo_148 k).1⟩ z =
        𝒮.𝔸.val i (t * X.ι (reflected_polynomial_derivation_bound f₀ g₀ (b z))) := fun z => by
      rw [← coefficient_linear_map_3 p hp z, h_arg_9836 p hp z]
      exact Finset.sum_congr rfl fun k _ => by simp only [derivation_coordinate_matrix_apply 𝒮 X Φ b i w (hlo_148 k).1 (hlo_148 k).2.1]
    refine ⟨?_, ?_⟩
    ·
      have h := bounded_coeff_linear_relation (exists_alg_closed_valuation_extension w) N₁ (hN₁ ℚ (exists_alg_closed_valuation_extension w)) (exists_complementary_rank_minor X Φ (derivation_coordinates X b) i w)
        (fun k => 𝒮.𝔸.val i (t * X.ι (p.2 k))) (fun k => ⟨p.1 k, (hlo_148 k).1⟩) _ _ (h_loc_18471.1 w) hρ hle h_loc_19218
        (fun a => (hA (.inl a)).trans (by rw [exists_det_difference_representation a, map_zero, mul_zero, e0]))
      rw [hA, mat_106] at h
      rw [pow_one]; exact h
    ·
      obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
          if p.2 k / p.2 l = 0 then 0 else if X.parametrization_support_condition i w (p.2 k / p.2 l) then 1 else 2 := ⟨_, rfl⟩
      have h_mem_2233 : ∀ k, (χ k = 0 ∧ p.2 k / p.2 l = 0) ∨
          (χ k = 1 ∧ p.2 k / p.2 l ≠ 0 ∧ X.parametrization_support_condition i w (p.2 k / p.2 l)) ∨
          (χ k = 2 ∧ p.2 k / p.2 l ≠ 0 ∧ ¬ X.parametrization_support_condition i w (p.2 k / p.2 l)) := by
        intro k; subst hχ
        by_cases h0 : p.2 k / p.2 l = 0
        · exact Or.inl ⟨by simp only [if_pos h0], h0⟩
        · by_cases h1 : X.parametrization_support_condition i w (p.2 k / p.2 l)
          · exact Or.inr (Or.inl ⟨by simp only [if_neg h0, if_pos h1], h0, h1⟩)
          · exact Or.inr (Or.inr ⟨by simp only [if_neg h0, if_neg h1], h0, h1⟩)
      have ex := fun k => log_derivative_factors_cases p.1 (fun k => p.2 k / p.2 l) χ k
      have h_le_7483 : ∀ k, C p l χ k = t * X.ι (p.2 l * ternary_weighted_coordinate (fun k => p.2 k / p.2 l) χ k) :=
        fun k => by rw [hC]
      have h_loc_3979 : ∀ k, φ p l χ k = selected_coordinate_1 p.1 (fun k => p.2 k / p.2 l) χ k := fun k => by rw [hφ]
      have nor_101 : ∀ k, ¬ X.parametrization_support_condition i w (p.2 k / p.2 l) →
          (∃ q, w = some q) ∧ 1 + p.2 k / p.2 l ∈ Φ ∧ X.parametrization_support_condition i w (1 + p.2 k / p.2 l) ∧
            1 + p.2 k / p.2 l ≠ 0 := by
        intro k hna
        simp only [MonicPolynomialSystem.parametrization_support_condition, not_forall] at hna
        obtain ⟨q, hwq, _, hne1⟩ := hna
        subst hwq
        have hmul := h_mem_2045 p hp k l
        rw [mul_assoc, ← map_mul, mul_div_cancel₀ _ h_ne_zero_920] at hmul
        have hg1 : exists_alg_closed_valuation_extension (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) ≤ 1 := by
          have h := hle k
          rw [hmul, map_mul] at h
          exact (mul_le_iff_le_one_right h_lt_112).1 h
        have hlt : exists_alg_closed_valuation_extension (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) < 1 :=
          lt_of_le_of_ne hg1 (by rw [mat_106]; exact hne1)
        have h1 : exists_alg_closed_valuation_extension (some q) (𝒮.𝔸.val i (X.ι (1 + p.2 k / p.2 l))) = 1 := by
          rw [map_add, map_one, h_arg_563 p hp k l]; exact abs_one_add_eq_one_1 (hnon q) hlt
        have h_ne_zero_207 : 1 + p.2 k / p.2 l ≠ 0 := by
          intro h0; rw [h0, map_zero, e0, map_zero] at h1; exact zero_ne_one h1
        refine ⟨⟨q, rfl⟩, ((h_arg_3353 p hp).2 k l).2.resolve_left h_ne_zero_207, ?_, h_ne_zero_207⟩
        intro q' hq' _
        cases hq'
        rw [← mat_106]; exact h1
      have h0 : ∀ k, χ k = 0 → p.2 k / p.2 l = 0 := fun k h => by
        rcases h_mem_2233 k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
        · exact absurd (h.symm.trans h') (by decide)
      have h1 : ∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0 := fun k h => by
        rcases h_mem_2233 k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
        · exact absurd (h.symm.trans h') (by decide)
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
      have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0 := fun k c0 c1 => by
        rcases h_mem_2233 k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, hg, hna⟩
        · exact absurd h' c0
        · exact absurd h' c1
        · exact (nor_101 k hna).2.2.2
      have hφ' : ∀ k, φ p l χ k ∈ Φ ∧ X.parametrization_support_condition i w (φ p l χ k) := by
        intro k; rw [h_loc_3979 k]
        rcases h_mem_2233 k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, hg, hna⟩
        · rw [((ex k).1 h).2]; exact ⟨(hlo_148 k).1, (hlo_148 k).2.1⟩
        · rw [((ex k).2.1 h).2]; exact ⟨((h_arg_3353 p hp).2 k l).1.resolve_left hg, ha⟩
        · rw [((ex k).2.2 h).2]; exact ⟨(nor_101 k hna).2.1, (nor_101 k hna).2.2.1⟩
      have h_le_5179 : ∀ k, exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (C p l χ k)) ≤ exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (t * X.ι (p.2 l))) := by
        intro k; rw [h_le_7483 k]
        rcases h_mem_2233 k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, hg, hna⟩
        · simp only [((ex k).1 h).1, mul_zero, map_zero, e0]; exact h_lt_112.le
        · simp only [((ex k).2.1 h).1]; rw [mul_div_cancel₀ _ h_ne_zero_920]; exact hle k
        · obtain ⟨⟨q, hq⟩, -⟩ := nor_101 k hna
          simp only [((ex k).2.2 h).1]
          rw [mul_add, mul_one, mul_div_cancel₀ _ h_ne_zero_920, map_add, mul_add, add_mem_1 p hp k l]
          subst hq
          exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
      have hB : ∀ x y : Fin r ⊕ Fin c, ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hlo_148 k).1⟩ x *
            exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ y -
          𝒮.𝔸.val i (C p l χ k) *
            exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ x *
            exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hlo_148 k).1⟩ y) =
          𝒮.𝔸.val i (t * X.ι (reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl x), b (.inl y)⁆)) := fun x y => by
        rw [← h_mem_2467 p hp l χ h_ne_zero_920 h0 h1 h2 x y, h_arg_9309 p hp l χ x y]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [derivation_coordinate_matrix_apply 𝒮 X Φ _ i w (hlo_148 k).1 (hlo_148 k).2.1, derivation_coordinate_matrix_apply 𝒮 X Φ _ i w (hφ' k).1 (hφ' k).2]
      have h := paired_rational_relation (exists_alg_closed_valuation_extension w) N₂ (hN₂ ℚ (exists_alg_closed_valuation_extension w))
        (exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w)
        (fun k => 𝒮.𝔸.val i (C p l χ k)) (fun k => ⟨p.1 k, (hlo_148 k).1⟩) (fun k => ⟨φ p l χ k, (hφ' k).1⟩)
        _ _ (h_arg_13380.1 w) hρ h_le_5179 h_loc_19218
        (fun a x => ⟨(hB (.inl a) x).trans (by rw [h_loc_1568 a x, map_zero, mul_zero, e0]),
          (hB x (.inl a)).trans (by rw [← lie_skew, reflected_derivation_neg, h_loc_1568 a x, neg_zero, map_zero, mul_zero, e0])⟩)
      have h_loc_618 : (Matrix.of fun a a' : Fin c => ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hlo_148 k).1⟩ (.inr a) *
            exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a') -
          𝒮.𝔸.val i (C p l χ k) *
            exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a) *
            exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hlo_148 k).1⟩ (.inr a'))).det =
          𝒮.𝔸.val i
            (t ^ c * X.ι (Matrix.of fun a a' => reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det) := by
        rw [← hML, h_mem_1408]; congr 1; ext a a'
        rw [Matrix.of_apply, hB (.inr a) (.inr a'), h_arg_12052]; rfl
      rw [h_loc_618, mat_106, Fintype.card_fin] at h
      exact h
  have lin := prime_abs_value_condition_1 𝒮
    (fun i w => hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w))
    (fun i w => hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X b) i w)) _ _ μ N₁ 1
    (t * X.ι (reflected_polynomial_derivation_bound f₀ g₀ (b (.inr ())))) (mul_ne_zero ht ((map_ne_zero _).2 hlast))
    (by
      filter_upwards [signed_level_compact_cover_criterion, hV, hV₁] with i hL wed_100 hv₁
      exact ⟨hv₁.2, wed_100.2, fun w => ⟨hv₁.1 w, wed_100.1 w, (hL w).1⟩⟩) h_arg_14709 h_loc_13299
  have smooth_bilinear_compact_bound := prime_abs_value_condition_1 𝒮
    (fun i w => hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2)
    (fun i w => hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2) _ _ μ N₂ c
    (t ^ c * X.ι (Matrix.of fun a a' => reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)
    (mul_ne_zero (pow_ne_zero _ ht) ((map_ne_zero _).2 dif_105))
    (by
      filter_upwards [signed_level_compact_cover_criterion, hV₁, h_ne_zero_1096] with i hL hv₁ hv₀
      refine ⟨hv₀.2.subset fun w hw => ?_, hv₁.2.subset fun w hw => ?_,
        fun w => ⟨pow_pos (hv₀.1 w) 2, pow_pos (hv₁.1 w) 2, (hL w).2⟩⟩
      all_goals (rw [Function.mem_support] at hw ⊢; rw [Real.log_pow] at hw; exact right_ne_zero_of_mul hw))
    ((h_arg_1485.const_mul 2).congr fun i => (normalized_log_square_eq_twice_height 𝒮 X Φ _ i).symm)
    ((h_arg_14709.const_mul 2).congr fun i => (normalized_log_square_eq_twice_height 𝒮 X Φ _ i).symm)
  push_cast at lin smooth_bilinear_compact_bound
  linarith

end w_arith.V.weighted_order_bound.is_surjective_mod_prime

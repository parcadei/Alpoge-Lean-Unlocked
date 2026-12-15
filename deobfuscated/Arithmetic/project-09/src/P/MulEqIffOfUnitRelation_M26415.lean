module
public import P.IndependentTriple_M16869

@[expose] public section

noncomputable section
namespace w_arith.V.is_adapted_family
open MvPolynomial

namespace bounded_degree_numerator_representation

theorem eval_rat_func_x {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    eval_nested_mv_polynomial c x (X v) = Sum.elim c x v := by
  simp [eval_nested_mv_polynomial]

theorem eval_rat_func_const {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : ℤ) :
    eval_nested_mv_polynomial c x (C a) = a := by
  simp [eval_nested_mv_polynomial]

theorem exists_homogenization_eval {γ ι φ : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : IndependentTriple ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          eval_nested_mv_polynomial c' x Q = (c' none * x (.inl none)) ^ K * eval_nested_mv_polynomial c t P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ => ⟨C a * (X (.inl none) * X (.inr (.inl none))) ^ K, ?_⟩⟩
    intro R _ c' x c t _ _
    simp only [map_mul, map_pow, eval_rat_func_x, eval_rat_func_const, Sum.elim_inl, Sum.elim_inr]
    ring
  | add p q hp hq =>
    obtain ⟨preserves_product_and_polynomial, h_loc_8746⟩ := hp
    obtain ⟨paired_coordinate_map_1, h_le_7507⟩ := hq
    refine ⟨max preserves_product_and_polynomial paired_coordinate_map_1, fun K hK => ?_⟩
    obtain ⟨place_specialization_with_period_witness, hQp⟩ := h_loc_8746 K ((le_max_left _ _).trans hK)
    obtain ⟨Qq, hQq⟩ := h_le_7507 K ((le_max_right _ _).trans hK)
    refine ⟨place_specialization_with_period_witness + Qq, fun R _ c' x c t hc hx => ?_⟩
    rw [map_add, map_add, hQp R c' x c t hc hx, hQq R c' x c t hc hx, mul_add]
  | mul_X p v hp =>
    obtain ⟨K₀, hK₀⟩ := hp
    refine ⟨K₀ + 1, fun K hK => ?_⟩
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨Q, hQ⟩ := hK₀ K' (by omega)
    rcases v with g | l
    · refine ⟨Q * X (.inl (some g)) * X (.inr (.inl none)), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr, hc]
      ring
    · refine ⟨Q * X (.inr (.inl (some l))) * X (.inl none), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr, hx]
      ring

theorem exists_universal_integer_polynomial {γ ι φ κ : Type} [Fintype κ] (P : κ → MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : κ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : IndependentTriple ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          ∀ k, eval_nested_mv_polynomial c' x (Q k) = (c' none * x (.inl none)) ^ K * eval_nested_mv_polynomial c t (P k) := by
  choose K₀ hK₀ using fun k => exists_homogenization_eval (φ := φ) (P k)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  choose Q hQ using fun k => hK₀ k K ((Finset.le_sup (Finset.mem_univ k)).trans hK)
  exact ⟨Q, fun R _ c' x c t hc hx k => hQ k R c' x c t hc hx⟩

theorem nested_evaluation_eq {γ ι ζ φ : Type} (𝒜 : SeparatingFormFamily γ ι ζ φ) (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : eval_polynomial_mv_polynomial c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_polynomial_mv_polynomial c t Θ q = eval_nested_mv_polynomial c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = eval_nested_mv_polynomial c t (-𝒜.W.coeff 0) := by
    rw [eval_polynomial_mv_polynomial, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, eval_polynomial_mv_polynomial, Polynomial.eval₂_at_apply]

theorem mul_eq_iff_of_unit_relation {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u) (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem mul_eq_iff_cleared_equation {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d) (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [mul_eq_iff_of_unit_relation hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end bounded_degree_numerator_representation

open bounded_degree_numerator_representation in
theorem finite_polynomial_condition_13 : compatible_presentation_of_degree_one := by
  intro γ ι ζ φ _ _ 𝒜 A e hW
  classical
  obtain ⟨K₁, h₁⟩ := exists_homogenization_eval (φ := φ) 𝒜.D
  obtain ⟨K₂, h₂⟩ := exists_homogenization_eval (φ := φ) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0))
  obtain ⟨K₃, h₃⟩ := exists_universal_integer_polynomial (φ := φ) fun f => (𝒜.β f).eval (-𝒜.W.coeff 0)
  obtain ⟨padic_subfield, h₄⟩ := exists_universal_integer_polynomial (φ := φ) fun group_action_of_lie_data : φ × ζ =>
    (𝒜.z group_action_of_lie_data.1 group_action_of_lie_data.2).eval (-𝒜.W.coeff 0)
  obtain ⟨h_loc_12850, h₅⟩ := exists_universal_integer_polynomial (φ := φ) fun f =>
    𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)
  set K := K₁ + K₂ + K₃ + padic_subfield + h_loc_12850 with hK
  obtain ⟨evaluation_hom_condition, hD⟩ := h₁ K (by omega)
  obtain ⟨bilinear_indexed_matrix, hP⟩ := h₂ K (by omega)
  obtain ⟨h_loc_6597, hB⟩ := h₃ K (by omega)
  obtain ⟨compatible_residues, int_109⟩ := h₄ K (by omega)
  obtain ⟨h_loc_18442, hE⟩ := h₅ K (by omega)
  refine ⟨(X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * evaluation_hom_condition * (∏ f, h_loc_6597 f) *
        (∏ f, (X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ A * h_loc_18442 f),
    X (.inl none) * X (.inr (.inl none)) * bilinear_indexed_matrix * evaluation_hom_condition * (∏ f, h_loc_6597 f) *
      (∏ f, (X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f false)))) *
      X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e,
    fun l => Option.elim l
      ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
        (X (.inr (.inl none)) ^ A * evaluation_hom_condition * (∏ f, h_loc_6597 f) *
          (∏ f, (X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f false)))) *
          X (.inr (.inr (.inr 1)))) *
        (X (.inr (.inr (.inr 1))) *
            ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ A * h_loc_18442 f -
          X (.inr (.inr (.inr 0))) *
            ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f false)) ^ A * h_loc_18442 f))
      fun h_arg_473 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
        (X (.inr (.inl none)) ^ A * (∏ f, h_loc_6597 f) *
          (∏ f, (X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f false)))) *
          X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ A * h_loc_18442 f) *
        (X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation h_arg_473.1 h_arg_473.2.1)) * compatible_residues (h_arg_473.1, h_arg_473.2.2)),
    fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩⟩
  · simp only [map_mul, map_pow, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have scaled_root_bound := nested_evaluation_eq 𝒜 hW c t Θ hΘ
    have h_loc_8291 : ∀ j s, eval_nested_mv_polynomial c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f s)) ^ A * h_loc_18442 f) =
        (c' none * x (.inl none)) ^ K *
          triple_coordinate_term A x (eval_nested_mv_polynomial c t 𝒜.D) (fun f => eval_nested_mv_polynomial c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, eval_rat_func_x, Sum.elim_inr, hE R c' x c t hc hx, map_prod, triple_coordinate_term,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [scaled_root_bound, map_mul, map_pow, map_prod, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_loc_8291]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            int_109 R c' x c t hc hx, h_loc_8291] at h'
          exact (mul_eq_iff_of_unit_relation hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_loc_8291] at h'
          exact (mul_eq_iff_cleared_equation hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_loc_8291]
          exact (mul_eq_iff_cleared_equation hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            int_109 R c' x c t hc hx, h_loc_8291]
          exact (mul_eq_iff_of_unit_relation hu hD' (by ring)).mpr (hs f s i)

end w_arith.V.is_adapted_family

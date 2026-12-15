import P.ExistsDenominatorOfPolynomialRelation_M70909

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open MvPolynomial

theorem eval_rat_func_x {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    eval_sum_vars c x (X v) = Sum.elim c x v := by
  simp [eval_sum_vars]

private theorem eval_rat_func_const {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : ℤ) :
    eval_sum_vars c x (C a) = a := by
  simp [eval_sum_vars]

private theorem exists_homogenization_eval {γ ι φ : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : MvPolynomial (Option γ ⊕ polynomial_index_family ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : polynomial_index_family ι φ → R) (c : γ → R)
        (t : ι → R), (∀ g, c' (some g) = c' none * c g) →
        (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          eval_sum_vars c' x Q = (c' none * x (.inl none)) ^ K * eval_sum_vars c t P := by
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

private theorem exists_universal_integer_polynomial {γ ι φ κ : Type} [Finite κ]
    (P : κ → MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : κ → MvPolynomial (Option γ ⊕ polynomial_index_family ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : polynomial_index_family ι φ → R) (c : γ → R)
        (t : ι → R), (∀ g, c' (some g) = c' none * c g) →
        (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          ∀ k, eval_sum_vars c' x (Q k) = (c' none * x (.inl none)) ^ K * eval_sum_vars c t (P
              k) := by
  have := Fintype.ofFinite κ
  choose K₀ hK₀ using fun k => exists_homogenization_eval (φ := φ) (P k)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  choose Q hQ using fun k => hK₀ k K ((Finset.le_sup (Finset.mem_univ k)).trans hK)
  exact ⟨Q, fun R _ c' x c t hc hx k => hQ k R c' x c t hc hx⟩

theorem nested_evaluation_eq {γ ι ζ φ : Type} (𝒜 : ParametricPolynomialData γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R)
    (h : eval_parameter_polynomial c t Θ 𝒜.W = 0) (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_parameter_polynomial c t Θ q = eval_sum_vars c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = eval_sum_vars c t (-𝒜.W.coeff 0) := by
    rw [eval_parameter_polynomial, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, eval_parameter_polynomial, Polynomial.eval₂_at_apply]

theorem mul_eq_iff_of_unit_relation {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d)
    (hu : IsUnit u) (hn : u * n = d * b) : d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem mul_eq_iff_cleared_equation {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s)) (hn : u * s * n = d * (m * s - u * v)) :
    d * a = n ↔ m * s = u * (v + a * s) := by
  rw [mul_eq_iff_of_unit_relation hd hus hn]
  constructor <;> intro h <;> linear_combination -h

theorem exists_compatible_presentation_of_degree_one {γ ι ζ φ : Type} [Fintype ζ] [Fintype φ] (𝒜 : ParametricPolynomialData γ ι ζ φ) (A e
    : ℕ)
    (hW : 𝒜.W.natDegree = 1) : ∃ den cof num, CompatiblePolynomialPresentation 𝒜 A e den cof num := by
  classical
  set θ := -𝒜.W.coeff 0
  obtain ⟨K₁, h₁⟩ := exists_homogenization_eval (φ := φ) 𝒜.D
  obtain ⟨K₂, h₂⟩ := exists_homogenization_eval (φ := φ) (∏ f, (𝒜.β f).eval θ)
  obtain ⟨K₃, h₃⟩ := exists_universal_integer_polynomial (φ := φ) fun f => (𝒜.β f).eval θ
  obtain ⟨padic_subfield, h₄⟩ := exists_universal_integer_polynomial (φ := φ) fun group_action_of_lie_data : φ × ζ =>
    (𝒜.z group_action_of_lie_data.1 group_action_of_lie_data.2).eval θ
  obtain ⟨h_loc_12850, h₅⟩ := exists_universal_integer_polynomial (φ := φ) fun f =>
    𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval θ
  set K := K₁ + K₂ + K₃ + padic_subfield + h_loc_12850
  obtain ⟨evaluation_hom_condition, hD⟩ := h₁ K (by omega)
  obtain ⟨bilinear_indexed_matrix, hP⟩ := h₂ K (by omega)
  obtain ⟨h_loc_6597, hB⟩ := h₃ K (by omega)
  obtain ⟨compatible_residues, int_109⟩ := h₄ K (by omega)
  obtain ⟨h_loc_18442, hE⟩ := h₅ K (by omega)
  set N : MvPolynomial (Option γ ⊕ polynomial_index_family ι φ) ℤ := X (.inl none) * X (.inr (.inl none))
  set n : MvPolynomial (Option γ ⊕ polynomial_index_family ι φ) ℤ :=
    ∏ f, X (.inr (polynomial_index_family.exists_denominator_of_polynomial_relation f true)) * X (.inr (polynomial_index_family.exists_denominator_of_polynomial_relation f false))
  set S : Fin 4 → Bool → MvPolynomial (Option γ ⊕ polynomial_index_family ι φ) ℤ := fun j s =>
    ∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (polynomial_index_family.exists_denominator_of_polynomial_relation f s)) ^ A * h_loc_18442 f
  set U : Fin 2 → MvPolynomial (Option γ ⊕ polynomial_index_family ι φ) ℤ := fun j => X (.inr (.inr (.inr j)))
  set y : MvPolynomial (Option γ ⊕ polynomial_index_family ι φ) ℤ := X (.inr (.inl none)) ^ A
  refine ⟨N ^ (K + 1) * (y * evaluation_hom_condition * (∏ f, h_loc_6597 f) * n * U 0 * U 1 * S 2 true),
    N * bilinear_indexed_matrix * evaluation_hom_condition * (∏ f, h_loc_6597 f) * n * U 0 * N ^ K * X (.inr (.inl none)) ^ e,
    fun l => Option.elim l
      (N ^ (K + 1) * (y * evaluation_hom_condition * (∏ f, h_loc_6597 f) * n * U 1) * (U 1 * S 2 true - U 0 * S 3 false))
      fun h_arg_473 => N ^ (K + 1) * (y * (∏ f, h_loc_6597 f) * n * U 0 * U 1 * S 2 true) *
        (X (.inr (polynomial_index_family.exists_denominator_of_polynomial_relation h_arg_473.1 h_arg_473.2.1)) * compatible_residues (h_arg_473.1, h_arg_473.2.2)),
    fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩⟩
  · simp only [N, map_mul, map_pow, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have scaled_root_bound := nested_evaluation_eq 𝒜 hW c t Θ hΘ
    have hS : ∀ j s, eval_sum_vars c' x (S j s) = (c' none * x (.inl none)) ^ K *
        triple_coordinate_term A x (eval_sum_vars c t 𝒜.D)
            (fun f => eval_sum_vars c t ((𝒜.β f).eval θ)) j s := by
      intro j s
      simp only [S, map_sum, map_mul, map_pow, eval_rat_func_x, Sum.elim_inr, hE R c' x c t hc hx,
        map_prod, triple_coordinate_term, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [scaled_root_bound, N, n, U, y, map_mul, map_pow, map_prod, eval_rat_func_x, Sum.elim_inl,
      Sum.elim_inr, hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hS]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
        h2.pow A, true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx, int_109 R c' x c t hc hx, hS] at h'
          exact (mul_eq_iff_of_unit_relation hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hS] at h'
          exact (mul_eq_iff_cleared_equation hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hS]
          exact (mul_eq_iff_cleared_equation hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx, int_109 R c' x c t hc hx, hS]
          exact (mul_eq_iff_of_unit_relation hu hD' (by ring)).mpr (hs f s i)

end ExplicitBounds_1.height_bound_with_error.is_adapted_family

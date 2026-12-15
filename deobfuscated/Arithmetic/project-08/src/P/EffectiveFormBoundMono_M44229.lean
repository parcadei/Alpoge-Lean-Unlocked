module
public import P.DerivationExtensionCriterion_M12791
public import P.LinearFormsDeterminantBound_M85769
public import P.ResidueCongrMul_M76217
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open AbcStatement_1 Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (exists_alg_closed_valuation_extension AbsoluteValueExtensionLaws)
open Matrix

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb hg, hz⟩

private theorem arithmetic_scale_of_bound_le (X : AnalyticLocalSection) {g e e' : ℕ} {J : ℝ} (h : X.ArithmeticScaleConditions g e J) (he : e' ≤ e) :
    X.ArithmeticScaleConditions g e' J := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  have lie_bracket_eq_zero_of_ne : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨h1, h2, ⟨lie_bracket_eq_zero_of_ne.trans h3, fun k => le_trans ?_ (h4 k)⟩,
    fun f hf => h5 f (alg_111 hf he)⟩
  have h0 : 0 ≤ ht (X.z.val (X.c k)) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right lie_bracket_eq_zero_of_ne h0

private theorem derivation_algebraic_size_bound {G G' : ℕ → ℕ} (hGG' : Lift G G') (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (X : AnalyticLocalSection)
    {g : ℕ} {J : ℝ} (h_le_2285 : X.ArithmeticScaleConditions g (G' g) J) (d : Derivation ℚ X.K X.K) {f : X.K}
    (hf : Alg_102 g X.y f) (hd : Alg_102 (G g) X.y (d f)) : d f / f ∈ X.z.A := by
  let B : FinitelyIndexedField := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := h_le_2285.1.indep }
  have hG := hGG'.1
  have hf' : Alg_102 (G g) X.y f := alg_111 hf (hG.le_iterate_of_growth 1 g)
  have hinv : Alg_102 (G (G g)) X.y f⁻¹ := (exists_bihomogeneous_coordinates.1 B (G g) f f hf' hf').2.2.2.1
  have hd' : Alg_102 (G (G g)) X.y (d f) := alg_111 hd (hG.le_iterate_of_growth 1 (G g))
  have hq : Alg_102 (G (G (G g))) X.y (d f * f⁻¹) := (exists_bihomogeneous_coordinates.1 B (G (G g)) _ _ hd' hinv).2.1
  rw [div_eq_mul_inv]
  exact h_le_2285.2.2.2 _ (alg_111 hq (hGG'.le (i := 3) le_rfl (by norm_num)))

private theorem mul_three_pow_le_exp_lift {G G' : ℕ → ℕ} (hGG' : Lift G G') {r g : ℕ} (hr : r ≤ g) :
    (r : ℝ) * 3 ^ r ≤ Real.exp (G' g) := by
  have hG := hGG'.1
  have rea_104 : r ≤ G^[2] g := hr.trans (hG.le_iterate_of_growth 2 g)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
  have hp : 3 ^ r ≤ G^[3] g := hG.pow_le_span_bounded_monomials h3 rea_104
  have hlo_128 : r ≤ G^[3] g := hG.up rea_104 (by norm_num)
  have hn : r * 3 ^ r ≤ G' g := hGG'.le (hG.mat_101 hlo_128 hp) (by norm_num)
  have hn' : (r : ℝ) * 3 ^ r ≤ G' g := by exact_mod_cast hn
  linarith [Real.add_one_le_exp (G' g : ℝ)]

theorem prime_absolute_value_comparison : prime_absolute_value_condition_15 := by
  intro exists_finsupp_finite_place_exponents short G G' hGG' exists_bihomogeneous_coordinates deriv h_arg_583 X E Φ r g v Λ J h_le_2285 h_loc_13319 hme_109
  classical
  have has_deriv_at_radial_eval := deriv X g (Fin r) v h_le_2285.1 hme_109
  have hr : r ≤ g := by
    have h1 := has_deriv_at_radial_eval.1
    have h2 := h_le_2285.1.card_le
    rw [Fintype.card_fin] at h1
    omega
  have h_loc_21560 : X.ArithmeticScaleConditions g (G g) J := arithmetic_scale_of_bound_le X h_le_2285 (hGG'.le (i := 1) le_rfl (by norm_num))
  have hvol := fun w => ((h_arg_583 X E Φ g (Fin r) v J h_loc_21560 h_loc_13319 hme_109).1 w).1
  set x : Φ → Fin r → ℚ := fun f => X.row v f with hx
  set R : Option Nat.Primes → Φ → Fin r → ℚ :=
    fun w f => if X.parametrization_support_condition E w f then X.row v f else 0 with hR
  have h_lt_205 : ∀ w, 0 < hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (R w) := fun w => hvol w
  have h_loc_15028 : ∀ w f, R w f = x f ∨ R w f = 0 := fun w f => by
    by_cases h : X.parametrization_support_condition E w f
    · left; simp only [hR, hx, h, ↓reduceIte]
    · right; simp only [hR, h, ↓reduceIte]
  have key := is_surjective_mod_prime.polynomial_system_elimination_condition.short_vector_estimate exists_finsupp_finite_place_exponents short x R h_loc_15028 h_lt_205 (Real.exp_pos (-Λ))
    (Finset.prod_pos fun p _ => (x p.1 p.2).den_pos)
    (fun f a => is_surjective_mod_prime.PrimeNorms.den_mul_eq_one_of_dvd (Finset.dvd_prod_of_mem
      (fun p : Φ × Fin r => (x p.1 p.2).den) (Finset.mem_univ (f, a))))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (f := fun p : Φ × Fin r => |(x p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (f, a))))
  rcases key with ⟨θ, h_ne_zero_1249, hθ, -⟩ | ⟨e, P, he0, he, -⟩
  · left
    refine ⟨θ, h_ne_zero_1249, fun w => ?_⟩
    obtain ⟨fr, c, dif_105, hc, hsum⟩ := hθ w
    have szp_100 : ∀ k, X.parametrization_support_condition E w (fr k) := fun k => by
      by_contra hk
      exact dif_105 (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [hR, hk])
    have height_bihomogeneous_le : ∀ k a, R w (fr k) a = X.row v (fr k) a := fun k a => by
      simp only [hR, szp_100 k, ↓reduceIte]
    refine ⟨fun k => (fr k : X.K), c, fun k => ⟨(fr k).2, szp_100 k, ?_⟩, ?_, fun a => ?_⟩
    · have h1 := hc k
      rcases w with _ | q
      · simpa [bound] using h1
      · simpa [bound] using h1
    · intro h0
      apply dif_105
      have hmem : ∀ a i, v a (fr i : X.K) / (fr i : X.K) ∈ X.z.A := fun a i =>
        derivation_algebraic_size_bound hGG' exists_bihomogeneous_coordinates X h_le_2285 (v a) (h_loc_13319.1.2 _ (fr i).2)
          (has_deriv_at_radial_eval.2.1 a _ (h_loc_13319.1.2 _ (fr i).2))
      have e1 := w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.det_mem_and_map_1 X.z
        (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)) fun a i => hmem a i
      have e2 : (Matrix.of fun b a => R w (fr b) a) =
          ((Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).map X.z.val)ᵀ := by
        ext b a
        rw [Matrix.of_apply, height_bihomogeneous_le]
        rfl
      rw [e2, Matrix.det_transpose, ← e1]
      have h_loc_23187 : (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).det = 0 := h0
      rw [h_loc_23187]
      exact w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.place_val_zero X.z
    · rw [hsum a]
      simp only [height_bihomogeneous_le]
  · right
    refine ⟨eᵀ, by rwa [Matrix.det_transpose], fun w f hf dependent_of_height_axioms a => ?_⟩
    have e1 : (eᵀ *ᵥ X.row v f) a = ∑ b, R w ⟨f, hf⟩ b * e b a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hR, dependent_of_height_axioms, ↓reduceIte]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [e1]
    refine (he w ⟨f, hf⟩ a).trans ?_
    rcases w with _ | q
    · simp only [Option.elim, bound]
      rw [Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm (Real.exp Λ)]
      exact mul_le_mul_of_nonneg_right (mul_three_pow_le_exp_lift hGG' hr) (Real.exp_pos _).le
    · simp [bound]

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime

import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

private lemma bounded_mv_polynomial_variable_of_one_le {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    Bounded_1 n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma bounded_one_3 {σ : Type} (n : ℕ) : Bounded_1 n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma boolean_coordinate_size_bound {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    Bounded_1 n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact bounded_one_3 n
  · exact bounded_mv_polynomial_variable_of_one_le hn _

private lemma polynomial_relation_of_invertible_denominator (hF : multivariate_polynomial_condition_21) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : polynomial_index_family s r φ → R) (E : R) (hE : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : eval_nested_mv_polynomial c x a = E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 a) := by
  have hle_121 : E * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g = 1 := by
    rw [mul_comm]
    simpa [exists_denominator_of_polynomial_relation, map_prod, map_pow] using hE
  have h := hF R (polynomial_variable_type_1 s r φ) (fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) (place_degree_bound g) 0 E
    (eval_nested_mv_polynomial c x a) (fun _ => Nat.zero_le _) hle_121
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [exists_affine_germ_fraction, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem exists_bounded_nested_eval_representation : weighted_level_bounded_degree_representation := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr h_loc_576 R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, Bounded_1 ((g + 2) ^ 4) a → q (eval_nested_mv_polynomial c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, polynomial_relation_of_invertible_denominator hF P 𝓛 g c x E hE a⟩
  have exists_uniform_residue_bound : ∀ j f i, q (E * eval_nested_mv_polynomial c x (variable_substitution_1 P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (h_loc_576 j f i).1, rfl⟩
  have exists_valuation_extension_adjoin : ∀ j f i a, variable_substitution_1 P 𝓛 g j f i = exists_affine_germ_fraction P 𝓛 g 0 a → q (eval_nested_mv_polynomial c x a) :=
    fun j f i a h => ⟨_, (h_loc_576 j f i).1, by rw [h]; exact polynomial_relation_of_invertible_denominator hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (bounded_mv_polynomial_variable_of_one_le hpos _), fun k => free _ (bounded_mv_polynomial_variable_of_one_le hpos _)⟩,
    fun a => ⟨free _ (bounded_mv_polynomial_variable_of_one_le hpos _), free _ (boolean_coordinate_size_bound hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact exists_valuation_extension_adjoin 0 f (.inl (.inl (.inl none))) _ rfl
  · exact exists_uniform_residue_bound 0 f _
  · exact exists_uniform_residue_bound 0 f _
  · exact exists_uniform_residue_bound _ f _
  · exact exists_valuation_extension_adjoin 0 f (.inr none) _ rfl
  · exact exists_valuation_extension_adjoin (j.getD 0) f (.inr (some q')) _ rfl

end w_arith.FixedDegree_1

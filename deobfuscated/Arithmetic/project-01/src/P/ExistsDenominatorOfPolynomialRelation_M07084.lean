module
public import P.ResidueEvaluationCondition_M28601
public import P.ExistsHomogeneousSubstitution_M58809
public import P.PolynomialSizeSumLe_M40799
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.PolynomialSpecialization_14 w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.finsupp_integer_weight_compatibility
  w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.rational_shadow_condition
open Fintype (card)

namespace specialized_derivation_monomial_condition

section Eval
variable {κ K : Type} {s : ℕ} [CommRing K] (c : κ → K) (t : Fin s → K) (ϑ : K)

theorem eval_nested_mul (p q : Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial c t ϑ (p * q) = eval_polynomial_mv_polynomial c t ϑ p * eval_polynomial_mv_polynomial c t ϑ q := Polynomial.eval₂_mul _ _

theorem eval_nested_polynomial_sum {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial c t ϑ (∑ j ∈ u, p j) = ∑ j ∈ u, eval_polynomial_mv_polynomial c t ϑ (p j) := Polynomial.eval₂_finsetSum _ _ _ _

theorem eval_nested_polynomial_prod {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial c t ϑ (∏ j ∈ u, p j) = ∏ j ∈ u, eval_polynomial_mv_polynomial c t ϑ (p j) := Polynomial.eval₂_finsetProd _ _ _ _

end Eval

variable {γ σ π : Type} [Fintype γ] [Fintype σ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (emb : γ → π)

def exists_denominator_of_polynomial_relation : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  rational_shadow_condition.lift emb (Polynomial.derivative 𝒮.W * 𝒮.B * ∏ l, 𝒮.A l)

def exists_cleared_numerator (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (D : ℕ) (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ l, rational_shadow_condition.lift emb (exists_homogeneous_substitution (pderiv l ρ) 𝒮.A 𝒮.B D) * substitution_coordinate_polynomial 𝒮 emb Z l

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (ϑ : K)

omit [Fintype γ] in
theorem nested_evaluation_product : eval_polynomial_mv_polynomial p t ϑ (exists_denominator_of_polynomial_relation 𝒮 emb) = eval_polynomial_mv_polynomial (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) *
    eval_polynomial_mv_polynomial (p ∘ emb) t ϑ 𝒮.B * ∏ l, eval_polynomial_mv_polynomial (p ∘ emb) t ϑ (𝒮.A l) := by
  rw [exists_denominator_of_polynomial_relation, rational_shadow_condition.eval_rename_matrix, eval_nested_mul, eval_nested_mul, eval_nested_polynomial_prod]

theorem nested_evaluation_nonvanishing (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hB : eval_polynomial_mv_polynomial (p ∘ emb) t ϑ 𝒮.B ≠ 0)
    (hW : eval_polynomial_mv_polynomial (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) (hA : ∀ l, eval_polynomial_mv_polynomial (p ∘ emb) t ϑ (𝒮.A l) ≠ 0) :
    eval_polynomial_mv_polynomial p t ϑ (exists_cleared_numerator 𝒮 emb ρ D Z) = eval_polynomial_mv_polynomial (p ∘ emb) t ϑ 𝒮.B ^ (D + 2) *
      eval_polynomial_mv_polynomial (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) * ∑ l, aeval (𝒮.exists_geometric_bound_of_generators (p ∘ emb) t ϑ) (pderiv l ρ) *
        (𝒮.exists_geometric_bound_of_generators (p ∘ emb) t ϑ l * 𝒮.extended_substitution (p ∘ emb) t ϑ (fun k => eval_nested_mv_polynomial p t (Z k)) l) := by
  rw [exists_cleared_numerator, eval_nested_polynomial_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hH : eval_polynomial_mv_polynomial (p ∘ emb) t ϑ (exists_homogeneous_substitution (pderiv l ρ) 𝒮.A 𝒮.B D) =
      eval_polynomial_mv_polynomial (p ∘ emb) t ϑ 𝒮.B ^ D * aeval (𝒮.exists_geometric_bound_of_generators (p ∘ emb) t ϑ) (pderiv l ρ) :=
    eval_homogeneous_substitution_1 (eval_nested_mv_polynomial (p ∘ emb) t) ϑ _ _ _ (hD l) hB
  rw [eval_nested_mul, rational_shadow_condition.eval_rename_matrix, hH, eval_nested_substitution_1 𝒮 emb p t ϑ Z l hW (hA l) hB, MonicPolynomialSystem.exists_geometric_bound_of_generators]
  field_simp
  ring


theorem nested_polynomial_chain_rule (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    (𝒮.Regular_1 (p ∘ emb) t ϑ → ∑ l, aeval (𝒮.exists_geometric_bound_of_generators (p ∘ emb) t ϑ) (pderiv l ρ) *
      (𝒮.exists_geometric_bound_of_generators (p ∘ emb) t ϑ l * 𝒮.extended_substitution (p ∘ emb) t ϑ (fun k => eval_nested_mv_polynomial p t (Z k)) l) = 0) ↔
    (eval_polynomial_mv_polynomial (p ∘ emb) t ϑ 𝒮.W = 0 → eval_polynomial_mv_polynomial p t ϑ (exists_denominator_of_polynomial_relation 𝒮 emb) ≠ 0 →
      eval_polynomial_mv_polynomial p t ϑ (exists_cleared_numerator 𝒮 emb ρ D Z) = 0) := by
  constructor
  · intro h h_ne_zero_699 hden
    rw [nested_evaluation_product] at hden
    obtain ⟨h_loc_4403, hA⟩ := mul_ne_zero_iff.mp hden
    obtain ⟨hW, hB⟩ := mul_ne_zero_iff.mp h_loc_4403
    rw [Finset.prod_ne_zero_iff] at hA
    rw [nested_evaluation_nonvanishing 𝒮 emb p t ϑ ρ hD Z hB hW fun l => hA l (Finset.mem_univ l),
      h ⟨h_ne_zero_699, hW, fun l => div_ne_zero (hA l (Finset.mem_univ l)) hB⟩, mul_zero]
  · rintro h ⟨h_ne_zero_699, hW, hc⟩
    by_cases hB : eval_polynomial_mv_polynomial (p ∘ emb) t ϑ 𝒮.B = 0
    · exact Finset.sum_eq_zero fun l _ => absurd (by rw [MonicPolynomialSystem.exists_geometric_bound_of_generators, hB, div_zero]) (hc l)
    have hA : ∀ l, eval_polynomial_mv_polynomial (p ∘ emb) t ϑ (𝒮.A l) ≠ 0 := fun l => (div_ne_zero_iff.mp (hc l)).1
    have hnum := h h_ne_zero_699 (by
      rw [nested_evaluation_product]
      exact mul_ne_zero (mul_ne_zero hW hB) (Finset.prod_ne_zero_iff.mpr fun l _ => hA l))
    rw [nested_evaluation_nonvanishing 𝒮 emb p t ϑ ρ hD Z hB hW hA] at hnum
    exact (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (pow_ne_zero _ hB) hW)

theorem cubic_power_bounds {x k : ℕ} (hx : 1 ≤ x) (hk : k ≤ x) :
    1 ≤ x ^ 3 ∧ x ≤ x ^ 3 ∧ x * x ≤ x ^ 3 ∧ k * x ≤ x ^ 3 ∧ k * (k * x) ≤ x ^ 3 ∧ x * (x * x) = x ^ 3 := by
  have h2 : x * x ≤ x ^ 3 :=
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 3 := by ring
  have h1 : x ≤ x * x := Nat.le_mul_of_pos_right _ hx
  have hkx : k * x ≤ x * x := Nat.mul_le_mul_right _ hk
  refine ⟨hx.trans (h1.trans h2), h1.trans h2, h2, hkx.trans h2, ?_, by ring⟩
  calc k * (k * x) ≤ x * (x * x) := Nat.mul_le_mul hk hkx
    _ = x ^ 3 := by ring

omit [Fintype γ] in
theorem denominator_polynomial_cubic_size_bound (h_loc_6245 : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (hW : Sized_1 x x 𝒮.W) (hB : Sized_1 x x 𝒮.B) (hA : ∀ l, Sized_1 x x (𝒮.A l)) :
    Sized_1 (128 * x ^ 3) (128 * x ^ 3) (exists_denominator_of_polynomial_relation 𝒮 emb) := by
  have height_bound_prod : Sized_1 (card (σ ⊕ Fin r) * x) (card (σ ⊕ Fin r) * (x + card (σ ⊕ Fin r) * x + 1))
      (∏ l, 𝒮.A l) := by
    have h := residue_condition_prod_pow 𝒮.A hA (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact h
  have h := rational_shadow_condition.sized_lift h_loc_6245 (sized_mul (sized_mul (sized_derivative hW) hB) height_bound_prod)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := cubic_power_bounds (by omega) hl
  refine sized_mono h ?_ ?_
  · linarith
  · nlinarith

theorem bounded_polynomial_substitution (h_loc_6245 : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x) (hγ : card γ ≤ x) (hs : s ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (hρ : Bounded_1 x ρ)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (int_109 : ∀ k, Bounded_1 x (Z k)) (hW : Sized_1 x x 𝒮.W)
    (hB : Sized_1 x x 𝒮.B) (hA : ∀ l, Sized_1 x x (𝒮.A l)) :
    Sized_1 (128 * x ^ 3) (128 * x ^ 3) (exists_cleared_numerator 𝒮 emb ρ (2 * x) Z) := by
  have h_loc_5629 : ∀ l ∈ (Finset.univ : Finset (σ ⊕ Fin r)), Sized_1 (2 * x * x + 3 * x)
      (2 * x * (x + 2 * x * x + 1) + 2 * x + (9 * x + 5 + (card γ + s)) + (2 * x * x + 1))
      (rational_shadow_condition.lift emb (exists_homogeneous_substitution (pderiv l ρ) 𝒮.A 𝒮.B (2 * x)) * substitution_coordinate_polynomial 𝒮 emb Z l) := fun l _ =>
    sized_mul (rational_shadow_condition.sized_lift h_loc_6245 (homogeneous_substitution_size_bound (pderiv l ρ) (bombieri_lang_height_conjecture_1.bounded_pderiv_3 hρ l) 𝒮.A 𝒮.B hA hB))
      (sized_of_injective_embedding 𝒮 h_loc_6245 int_109 hW hB l (hA l))
  obtain ⟨h1, h2, h3, h4, h5, abv_100⟩ := cubic_power_bounds (by omega) hl
  refine sized_mono (sized_sum_univ _ _ h_loc_5629) ?_ ?_
  · nlinarith
  · rw [Finset.card_univ]
    nlinarith

theorem le_majorant_of_le_pow_1 {a g : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) : 128 * (a + g + 2) ^ 3 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  have hx : 2 ≤ a + g + 2 := by omega
  calc 128 * (a + g + 2) ^ 3 ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 3 :=
        Nat.mul_le_mul_right _ ((show 128 = 2 ^ 7 by norm_num).trans_le (Nat.pow_le_pow_left hx 7))
    _ = (a + g + 2) ^ 10 := by ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

end specialized_derivation_monomial_condition

open specialized_derivation_monomial_condition in
theorem multivariate_polynomial_size_estimate : polynomial_growth_condition := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b i
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := hS
  have hl : card (σ ⊕ Fin r) ≤ a := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha)
  have hσ : card σ ≤ a := by
    rw [Fintype.card_sum] at hl
    omega
  have h_loc_6245 : Function.Injective (Sum.inl : γ → γ ⊕ polynomial_family_index γ σ s r n) := Sum.inl_injective
  let Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ polynomial_family_index γ σ s r n) ⊕ Fin s) ℤ :=
    Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0
  have int_109 : ∀ k, Bounded_1 (a + g + 2) (Z k) := by
    rintro (k | k)
    · exact bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
    · exact bombieri_lang_height_conjecture_1.bounded_zero_1 _
  have hx : 2 ≤ a + g + 2 := by omega
  have hW' : Sized_1 (a + g + 2) (a + g + 2) 𝒮.W := sized_mono hW (by omega) (by omega)
  have hB' : Sized_1 (a + g + 2) (a + g + 2) 𝒮.B := sized_mono hB (by omega) (by omega)
  have hA' : ∀ l, Sized_1 (a + g + 2) (a + g + 2) (𝒮.A l) := fun l => sized_mono (hA l) (by omega) (by omega)
  have hG' := le_majorant_of_le_pow_1 (g := g) hG
  refine ⟨exists_denominator_of_polynomial_relation 𝒮 Sum.inl, exists_cleared_numerator 𝒮 Sum.inl (ρ i) (2 * (a + g + 2)) Z,
    sized_mono (denominator_polynomial_cubic_size_bound 𝒮 Sum.inl h_loc_6245 hx (by omega) hW' hB' hA') hG' hG',
    sized_mono (bounded_polynomial_substitution 𝒮 Sum.inl h_loc_6245 hx (by omega) (by omega) (by omega) (ρ i)
      (bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) (hρ i)) Z int_109 hW' hB' hA') hG' hG', ?_⟩
  intro S _ S' _ _ c u t ϑ
  have hD : ∀ l, (pderiv l (ρ i)).totalDegree ≤ 2 * (a + g + 2) := fun l =>
    (bombieri_lang_height_conjecture_1.total_degree_pderiv_le_of_le_succ _ _).trans ((hρ i).1.trans (by omega))
  have hz : (fun k => eval_nested_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t (Z k)) = Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) 0 := by
    funext k
    rcases k with k | k <;> simp [Z, eval_nested_mv_polynomial, indexed_coordinate_family]
  have h := nested_polynomial_chain_rule 𝒮 Sum.inl (algebraMap S S' ∘ Sum.elim c u) t ϑ (ρ i) hD Z
  rw [hz] at h
  exact h

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion

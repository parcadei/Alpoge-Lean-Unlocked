module
public import P.ProjectiveImageCriterion_M90199
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.Order
open MvPolynomial w_arith.V.EffectiveForm_1

section h_arg_6098
variable {σ : Type}

theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 hg h

theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

theorem bounded_of_variable_or_constant (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]; exact (bombieri_lang_height_conjecture_holds_1 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_pderiv_3 {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (i : σ) :
    Bounded_1 (2 * g) (pderiv i P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 h i

theorem bounded_sum_of_card_le_pow_two {α : Type} {g : ℕ} (s : Finset α) (f : α → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ α g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem bounded_sum_variables {ι : Type} [Fintype ι] {g : ℕ} (hg : 1 ≤ g) :
    Bounded_1 (g + Fintype.card ι) (∑ i, X i : MvPolynomial ι ℤ) :=
  bounded_sum_of_card_le_pow_two _ _ fun i _ => effective_form_bound_mono (degree_coeff_bound_variable i) hg

theorem bounded_var_pow (i : σ) (k : ℕ) : Bounded_1 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (degree_coeff_bound_variable i) k

end h_arg_6098

section Elements
variable {G : ℕ → ℕ}

theorem alg_111 {K τ : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, effective_form_bound_mono hb hg, he⟩

theorem alg_of_size_normalized_eval (hR : Pol_100.is_adapted_family G) (E : FinitelyIndexedField) {g : ℕ} {ι : Type} {w : ι → E.K}
    (hw : ∀ l, Alg_102 g E.y (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded_1 g P) :
    Alg_102 (G g) E.y (aeval w P) :=
  (hR E g ι).1 w _ hw ⟨P, 1, hP, bounded_of_variable_or_constant g, by simp, by simp⟩

theorem algebraic_size_sum (hR : Pol_100.is_adapted_family G) (E : FinitelyIndexedField) {g : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : ∀ l, Alg_102 g E.y (w l)) (hg : 1 ≤ g) : Alg_102 (G (g + Fintype.card ι)) E.y (∑ l, w l) := by
  have h := alg_of_size_normalized_eval hR E (fun l => alg_111 (hw l) (Nat.le_add_right g (Fintype.card ι)))
    (bounded_sum_variables (ι := ι) hg)
  simpa using h

theorem is_algebraic_adjoin_of_alg_of_size (E : FinitelyIndexedField) {g : ℕ} {x : E.K} (h : Alg_102 g E.y x) :
    IsAlgebraic (gen E.y) x := by
  obtain ⟨H, h0, -, he⟩ := h
  have h_linIndep_45 : ¬ AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim x E.y) := fun hi => by
    have h1 := hi.eq_zero_of_aeval_eq_zero (map (algebraMap ℤ ℚ) H) (by rw [aeval_map_algebraMap]; exact he)
    exact h0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using h1))
  have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) x := by
    by_contra hx
    exact h_linIndep_45 (AlgebraicIndependent.option_iff.mpr ⟨E.indep, hx⟩)
  exact halg.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range E.y))

end Elements

end w_arith.number_field_absolute_value_condition_33.Order

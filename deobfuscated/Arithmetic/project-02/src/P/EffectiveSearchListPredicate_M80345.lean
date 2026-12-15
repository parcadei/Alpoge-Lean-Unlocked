import P.RelationIffExistsNonzero_M06405
noncomputable section
namespace w_arith.EffectiveForm_1.ComputablePolynomial
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable
open scoped Classical

abbrev polynomial_coefficient_type : Type := (List Sea_100 × ℕ × ℕ × ℕ) × Sea_100

theorem effective_search_list_predicate (T : GrowthDualityHypotheses) (C : EffectiveForm_1.vanishing_relation_or_matrix_point_bound) :
    uniform_padic_predicate fun (a : List Sea_100 × ℕ × ℕ × ℕ) (_ : ℕ → ℂ) => EffectiveForm_1.search_family_condition_1 a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hc : RingExpr fun (q : polynomial_coefficient_type × ℕ) w => bound_of_adjoint_spectral_condition (w 1) (fun i => w (2 * i)) q.2 :=
    T.term.cons (φ := fun (_ : polynomial_coefficient_type) w => w 1) (ψ := fun (q : polynomial_coefficient_type × ℕ) w => w (2 * q.2))
      (T.term.var (Computable.const 1)) (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp)
  have com_102 : RingExpr fun (b : polynomial_coefficient_type) w => b.2.val (bound_of_adjoint_spectral_condition (w 1) fun i => w (2 * i)) :=
    T.term.val (c := fun b : polynomial_coefficient_type => b.2) Computable.snd hc
  have S1 : sequence_relation_property fun (b : polynomial_coefficient_type) w => b.2.val (bound_of_adjoint_spectral_condition (w 1) fun i => w (2 * i)) ≠ 0 :=
    counting_factors_ne_zero T com_102 (theta_term_at_zero T)
  have wed_100 : Primrec fun s : polynomial_coefficient_type × ℕ => if s.2 = 0 then 1 else 2 * (s.2 - 1) :=
    Primrec.ite (primrec_pred_eq_zero.comp Primrec.snd) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
  have hNF : uniform_padic_predicate fun (b : polynomial_coefficient_type) w => ∃ x, EffectiveForm_1.Proj b.1.1 b.1.2.1 x ∧ EffectiveForm_1.IndexedFunctionCompatibility b.1.2.1 x ∧
      EffectiveForm_1.coefficient_sequence_condition b.1.2.1 x b.1.2.2.1 b.1.2.2.2 (fun i => bound_of_adjoint_spectral_condition (w 1) (fun i => w (2 * i)) (i + 1))
        (bound_of_adjoint_spectral_condition (w 1) (fun i => w (2 * i)) 0) :=
    uniform_padic_predicate_reindex_2 T (effective_form_relation T) (f := fun b : polynomial_coefficient_type => b.1) Computable.fst wed_100.to_comp fun b w => by simp
  have paired_coordinate_locus_1 := C polynomial_coefficient_type _ hNF
  have decode_assignment : uniform_padic_predicate fun (b : polynomial_coefficient_type) γ => ∃ τ, b.2.val (bound_of_adjoint_spectral_condition τ γ) ≠ 0 :=
    uniform_padic_congr (uniform_padic_exists_1 T S1.1) fun b γ => by
      simp only [first_iterate_eq_joint_value, interleave_even_1]
      exact exists_complex_iff_exists_sequence
  have E2 : uniform_padic_predicate fun (b : polynomial_coefficient_type) γ => ¬∃ τ, b.2.val (bound_of_adjoint_spectral_condition τ γ) ≠ 0 ∧ ¬∃ x, EffectiveForm_1.Proj b.1.1 b.1.2.1 x ∧
      EffectiveForm_1.IndexedFunctionCompatibility b.1.2.1 x ∧ EffectiveForm_1.coefficient_sequence_condition b.1.2.1 x b.1.2.2.1 b.1.2.2.2 γ τ :=
    C polynomial_coefficient_type _ (uniform_padic_congr (uniform_padic_exists_1 T (T.computation_data.and S1.1 paired_coordinate_locus_1)) fun b γ => by
      simp only [first_iterate_eq_joint_value, interleave_even_1]
      exact exists_complex_iff_exists_sequence)
  have h_loc_22948 := T.computation_data.any (l := fun a : List Sea_100 × ℕ × ℕ × ℕ => algebraic_search_list a.2.2.2) (T.computation_data.and decode_assignment E2)
    (computable_algebraic_search_list_1.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hodd := uniform_padic_predicate_reindex_2 T h_loc_22948 (f := fun a : List Sea_100 × ℕ × ℕ × ℕ => a)
    (v := fun s : (List Sea_100 × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1) Computable.id
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
    (S := fun a w => ∃ p ∈ algebraic_search_list a.2.2.2, (∃ τ, p.val (bound_of_adjoint_spectral_condition τ fun i => w (2 * i + 1)) ≠ 0) ∧
      ¬∃ τ, p.val (bound_of_adjoint_spectral_condition τ fun i => w (2 * i + 1)) ≠ 0 ∧ ¬∃ x, EffectiveForm_1.Proj a.1 a.2.1 x ∧ EffectiveForm_1.IndexedFunctionCompatibility a.2.1 x ∧
        EffectiveForm_1.coefficient_sequence_condition a.2.1 x a.2.2.1 a.2.2.2 (fun i => w (2 * i + 1)) τ) fun _ _ => Iff.rfl
  refine uniform_padic_congr (uniform_padic_exists_1 T hodd) fun a _ => ?_
  simp only [interleave_odd]
  constructor
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, mem_search_list_iff.2 hp, h1, ?_⟩
    rintro ⟨τ, hτ, hn⟩
    exact hn (h2 τ hτ)
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, mem_search_list_iff.1 hp, h1, fun τ hτ => ?_⟩
    by_contra hn
    exact h2 ⟨τ, hτ, hn⟩

end w_arith.EffectiveForm_1.ComputablePolynomial

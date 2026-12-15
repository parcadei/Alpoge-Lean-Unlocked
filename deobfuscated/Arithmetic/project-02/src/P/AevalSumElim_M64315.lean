module
public import P.EliminationPolynomialAtNone_M03344
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.IntegralPolynomialCoordinates
open MvPolynomial AbcStatement_1 w_arith.V.EffectiveForm_1
open Fintype (card)

namespace polynomial_relation_of_specialization_invariance

def as_polynomial_in_last_variable {γ : Type} (p : MvPolynomial (γ ⊕ Unit) ℤ) : Polynomial (MvPolynomial γ ℤ) :=
  optionEquivLeft ℤ γ (rename (Sum.elim some fun _ => none) p)

theorem aeval_sum_elim_2 {γ A B : Type} [CommRing A] {_ : Algebra ℤ A} [CommRing B] {_ : Algebra ℤ B} (ψ : A →+* B) (c : γ → A) (t : B)
    (p : MvPolynomial (γ ⊕ Unit) ℤ) :
    aeval (Sum.elim (ψ ∘ c) fun _ => t) p = (((as_polynomial_in_last_variable p).map (aeval c).toRingHom).map ψ).eval t := by
  suffices h : (aeval (R := ℤ) (Sum.elim (ψ ∘ c) fun _ => t)).toRingHom =
      ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom ψ)).comp
        ((Polynomial.mapRingHom (aeval c).toRingHom).comp
          ((optionEquivLeft ℤ γ : MvPolynomial (Option γ) ℤ →+* Polynomial (MvPolynomial γ ℤ)).comp
            (rename (R := ℤ) (Sum.elim some fun _ => none)).toRingHom)) from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · rintro (j | u) <;> simp

theorem polynomial_eq_zero_of_eval_at_indeterminate {F : Type} [Field F] (q : Polynomial F)
    (h : (q.map (algebraMap F (AlgebraicClosure (RatFunc F)))).eval
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) = 0) : q = 0 := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
    map_eq_zero_iff _ (algebraMap (RatFunc F) _).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))] at h
  exact h

end polynomial_relation_of_specialization_invariance

open polynomial_relation_of_specialization_invariance in
theorem polynomial_root_condition_1 : polynomial_relation_of_specialization_invariance := by
  intro h_arg_14714 γ ι κ F _ _ _ _ _ M g Y c hcard hY
  classical
  have h_le_1564 : card ι ≤ M := by
    rw [Fintype.card_option] at hcard
    omega
  have hbounded : ∀ i, Bounded_1 g (rename sum_option_reassoc (Y i)) := fun i => bombieri_lang_height_conjecture_1.bounded_rename_of_le (hY i) _
  obtain ⟨μ, R, hμ, h_loc_2581, hR, hme_100⟩ := h_arg_14714 (γ ⊕ Unit) ι κ (AlgebraicClosure (RatFunc F)) M g
    (fun i => rename sum_option_reassoc (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) h_le_1564 hbounded
  have h_ne_zero_465 : (as_polynomial_in_last_variable μ).map (aeval c).toRingHom ≠ 0 := by
    intro h0
    apply h_loc_2581
    rw [aeval_sum_elim_2, h0]
    simp
  have h_mem_243 : ∀ r ∈ R, (as_polynomial_in_last_variable r).map (aeval c).toRingHom = 0 := by
    intro r hr
    have hr0 := (hR r hr).2
    rw [aeval_sum_elim_2] at hr0
    exact polynomial_eq_zero_of_eval_at_indeterminate _ hr0
  have exists_mvpolynomial_of_bivariate : height_polynomial_bound (w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g - 1) (as_polynomial_in_last_variable μ) :=
    bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1 (bombieri_lang_height_conjecture_1.bounded_rename_of_le hμ _)
  by_cases hS : w_arith.IntegralPolynomialCoordinates.mv_polynomial_family_specialization (fun i => rename sum_option_reassoc (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)
  · left
    obtain ⟨t, ht⟩ : ∃ t : Fin (w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g + 1),
        ((as_polynomial_in_last_variable μ).map (aeval c).toRingHom).eval ((t : ℕ) : F) ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      refine h_ne_zero_465 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun t : Fin (w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g + 1) => ((t : ℕ) : F))
        (fun a b hab => Fin.ext (Nat.cast_injective hab)) hno ?_)
      rw [Fintype.card_fin]
      have := (Polynomial.natDegree_map_le (f := (aeval c).toRingHom) (p := as_polynomial_in_last_variable μ)).trans exists_mvpolynomial_of_bivariate.1
      omega
    refine ⟨t, Nat.lt_succ_iff.mp t.2, ?_⟩
    have h_loc_24996 : (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ : Unit => ((t : ℕ) : F)) =
        Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ : Unit => ((t : ℕ) : AlgebraicClosure F) := by
      funext x
      rcases x with j | u <;> simp
    rw [h_loc_24996]
    refine (hme_100 (AlgebraicClosure F) _ ?_ ?_).2 hS
    · rw [aeval_sum_elim_2, Polynomial.eval_map_algebraMap,
        ← map_natCast (algebraMap F (AlgebraicClosure F)), Polynomial.aeval_algebraMap_apply,
        Polynomial.coe_aeval_eq_eval]
      exact (map_ne_zero _).2 ht
    · intro r hr
      rw [aeval_sum_elim_2, h_mem_243 r hr]
      simp
  · right
    refine ⟨as_polynomial_in_last_variable μ, exists_mvpolynomial_of_bivariate.1.trans (Nat.sub_le _ _),
      fun k => bombieri_lang_height_conjecture_1.effective_form_bound_mono (Nat.sub_le _ _) (exists_mvpolynomial_of_bivariate.2 k), h_ne_zero_465, ?_⟩
    intro y hy
    by_contra eva_108
    apply hS
    refine (hme_100 (AlgebraicClosure F) (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none)
      ?_ ?_).1 ⟨y ∘ some, fun i => ?_⟩
    · rw [aeval_sum_elim_2, Polynomial.eval_map_algebraMap]
      exact eva_108
    · intro r hr
      rw [aeval_sum_elim_2, h_mem_243 r hr]
      simp
    · have hcomp : (Sum.elim (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none) (y ∘ some) ∘
          sum_option_reassoc) = Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y := by
        funext x
        rcases x with j | _ | l <;> rfl
      have hyi := hy i
      rw [aeval_rename, hcomp]
      simp only [aeval_def, algebraMap_int_eq] at hyi ⊢
      exact hyi

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.IntegralPolynomialCoordinates

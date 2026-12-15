module
public import P.EffectiveFormBoundMono_M50778

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace number_field_absolute_value_comparison_1

variable {σ τ : Type}

theorem bounded_sub_variables (a b : σ) : Bounded_1 2 (X a - X b : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, -, hneg, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X b) (X b)
  obtain ⟨-, -, -, -, -, log_height_add_le_of_finrank_le, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X a) (-X b)
  rw [sub_eq_add_neg]
  exact log_height_add_le_of_finrank_le (local_field_condition.degree_coeff_bound_variable a) (hneg (local_field_condition.degree_coeff_bound_variable b))

theorem bounded_rename_of_le {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (f : σ → τ) : Bounded_1 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ τ g g P P
  exact h hP f

theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q
  exact h hP hQ

theorem bounded_pow_1 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g P P
  exact h hP k

theorem bounded_sum_of_card_le_pow_two {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0
  exact (h s f hf).1

theorem aeval_variable {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (s : σ) :
    @aeval ℤ S σ _ _ inst f (X s) = f s :=
  aeval_X f s

theorem aeval_int_constant {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (a : ℤ) :
    @aeval ℤ S σ _ _ inst f (C a) = a := by
  rw [aeval_C]
  exact eq_intCast _ a

end number_field_absolute_value_comparison_1

theorem absolute_value_comparison_of_theta_locus : number_field_absolute_value_comparison_1 := by
  intro G G' blo_104 hT E g R x _ hR exists_weighted_homogeneous_monic_relation h_loc_16179 hx
  classical
  have hL : Lift G G' := theta_locus_at.lift (i := 0) blo_104
  have h_loc_23042 : Pol_100.rational_matrix_height_condition G := hT.1.2.2.2.2.2.2.2.2.1
  let y' : Option E.τ → (RatFunc E.K) := fun o => o.elim RatFunc.X fun j => algebraMap E.K (RatFunc E.K) (E.y j)
  have hind : AlgebraicIndependent ℚ y' := by
    have h0 : AlgebraicIndependent E.K fun _ : PUnit.{1} => (RatFunc.X : (RatFunc E.K)) :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := E.K))
    have h1 := AlgebraicIndependent.sumElim_comp (A := (RatFunc E.K)) E.indep h0
    refine (algebraicIndependent_equiv' ((Equiv.optionEquivSumPUnit E.τ).trans (Equiv.sumComm _ _)) ?_).2 h1
    funext o
    cases o <;> rfl
  let E' : FinitelyIndexedField := { K := (RatFunc E.K), τ := Option E.τ, y := y', indep := hind }
  let auxiliary_coordinate_polynomial : Option E.τ ⊕ Fin (g + 1) → Polynomial E.K :=
    Sum.elim (fun o => o.elim Polynomial.X fun j => Polynomial.C (E.y j)) fun i => Polynomial.C (R.coeff i)
  let w : Option E.τ ⊕ Fin (g + 1) → E'.K := Sum.elim y' fun i => algebraMap E.K (RatFunc E.K) (R.coeff i)
  let w' : Option E.τ ⊕ Fin (g + 1) → E.K := Sum.elim (fun o => o.elim x E.y) fun i => R.coeff i
  let h : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ :=
    ∑ i : Fin (g + 1), X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ)
  have hw : w = algebraMap (Polynomial E.K) (RatFunc E.K) ∘ auxiliary_coordinate_polynomial := by
    funext l
    rcases l with (_ | j) | i
    · simp [w, auxiliary_coordinate_polynomial, y', RatFunc.algebraMap_X]
    · simp [w, auxiliary_coordinate_polynomial, y', RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    · simp [w, auxiliary_coordinate_polynomial, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hw' : w' = Polynomial.evalRingHom x ∘ auxiliary_coordinate_polynomial := by
    funext l
    rcases l with (_ | j) | i <;> simp [w', auxiliary_coordinate_polynomial]
  have h_loc_680 : aeval auxiliary_coordinate_polynomial h = R := by
    simp only [h, auxiliary_coordinate_polynomial, map_sum, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Option.elim_none]
    rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (R.coeff i) * Polynomial.X ^ i) (g + 1)]
    conv_rhs => rw [R.as_sum_range' (g + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have key : ∀ f : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ,
      @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w f = algebraMap (Polynomial E.K) (RatFunc E.K) (aeval auxiliary_coordinate_polynomial f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [number_field_absolute_value_comparison_1.aeval_int_constant (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, number_field_absolute_value_comparison_1.aeval_variable (inst := Ring.toIntAlgebra E'.K), aeval_X,
        congrFun hw l]
      rfl
  have eva_108 : @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w h ≠ 0 := by
    rw [key, h_loc_680]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).2 hR
  have key₂ : ∀ (v : Option E.τ → E.K) (P : MvPolynomial (Option E.τ) ℤ),
      @aeval ℤ E'.K (Option E.τ) _ _ (Ring.toIntAlgebra E'.K) (fun o => algebraMap E.K (RatFunc E.K) (v o)) P =
        algebraMap E.K (RatFunc E.K) (aeval v P) := by
    intro v P
    induction P using MvPolynomial.induction_on with
    | C a => rw [number_field_absolute_value_comparison_1.aeval_int_constant (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, number_field_absolute_value_comparison_1.aeval_variable (inst := Ring.toIntAlgebra E'.K), aeval_X]
  have hsize : ∀ l, Alg_102 (2 * g + 2) E'.y (w l) := by
    rintro (o | i)
    · refine ⟨X none - X (some o), fun h0 => ?_, local_field_condition.effective_form_bound_mono (by omega) (number_field_absolute_value_comparison_1.bounded_sub_variables _ _), ?_⟩
      · exact absurd (X_injective (sub_eq_zero.1 h0)) (by simp)
      · simp [w, E']
    · obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := h_loc_16179 (i : ℕ)
      refine ⟨rename (Option.map some) H, fun h0 => h_ne_zero_173 (rename_injective _ (Option.map_injective (Option.some_injective _))
        (h0.trans (map_zero _).symm)), local_field_condition.effective_form_bound_mono (by omega) (number_field_absolute_value_comparison_1.bounded_rename_of_le h_loc_24104 _), ?_⟩
      rw [aeval_rename]
      have e : ((fun o : Option (Option E.τ) => o.elim (w (Sum.inr i)) E'.y) ∘ Option.map some) =
          fun o : Option E.τ => (algebraMap E.K (RatFunc E.K) (o.elim (R.coeff i) E.y) : E'.K) := by
        funext o
        cases o <;> rfl
      rw [e]
      exact (key₂ (fun o => o.elim (R.coeff i) E.y) H).trans (by rw [h_loc_17913, map_zero])
  have hh : Bounded_1 (2 * g + 2) h := by
    have := number_field_absolute_value_comparison_1.bounded_sum_of_card_le_pow_two (g := g + 1) (Finset.univ : Finset (Fin (g + 1)))
      (fun i => (X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ) : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ))
      fun i _ => local_field_condition.effective_form_bound_mono (by have := i.2; omega)
        (number_field_absolute_value_comparison_1.mv_polynomial_mul_bounded_add (local_field_condition.degree_coeff_bound_variable _) (number_field_absolute_value_comparison_1.bounded_pow_1 (local_field_condition.degree_coeff_bound_variable _) _))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact local_field_condition.effective_form_bound_mono (by omega) this
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hHs⟩ := h_loc_23042 E' (2 * g + 2) _ w Sum.inl h rfl hsize hh eva_108
  have hspec : Specialises_1 w w' := by
    intro f hf
    rw [key] at hf
    have hf' : aeval auxiliary_coordinate_polynomial f = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).1 hf
    rw [hw', local_field_condition.aeval_int_comp_ring_hom, hf', map_zero]
  have house_zero_2 : aeval w' h = 0 := by
    rw [hw', local_field_condition.aeval_int_comp_ring_hom, h_loc_680]
    simpa using hx
  refine ⟨H, h_ne_zero_173, local_field_condition.effective_form_bound_mono ?_ h_loc_24104, hHs E.K w' hspec house_zero_2⟩
  have h1 : 2 * g + 2 ≤ G g :=
    le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (blo_104.1.2 g))
  exact hL.le (i := 2) (show G (2 * g + 2) ≤ G^[2] g from blo_104.1.1 h1) (by norm_num)

end Corollaries_1.LogCotangent_1

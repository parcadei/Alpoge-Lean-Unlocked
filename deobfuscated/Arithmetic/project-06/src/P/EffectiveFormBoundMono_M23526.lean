module
public import P.NumberFieldExtensionHypothesis_M04836

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field
open Fintype (card)

namespace MvPolynomialDegree_1

theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b =>
    calc b ≤ b + 2 := Nat.le_add_right b 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G b := hG.2 b
  exact Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family hij b

theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded_1 e P) :
    Bounded_1 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end MvPolynomialDegree_1

open MvPolynomialDegree_1 in
theorem finite_field_theorem : exceptional_of_dependent_specialization := by
  intro G hG exists_bihomogeneous_coordinates g σ ν F _ _ _ _ _ S X c' x' c x hS commuting_matrix_polynomial_relation h_linIndep_45
  let E : FinitelyIndexedField := ⟨X.K, S.U ⊕ S.T, S.exists_embedding_transcendental_image c' (x' ∘ .inl), hS.indep⟩
  have extended_function_family : E.Inv_100 (G g) (x' ∘ .inl) := by
    refine ⟨?_, ?_, fun l => hS.size.2.1 (.inl l)⟩
    · have := hS.card_le
      change card (S.U ⊕ S.T) ≤ G g
      omega
    · have h1 : card σ ≤ card (σ ⊕ ν) := by rw [Fintype.card_sum]; omega
      have := hS.card_le
      omega
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := exists_bihomogeneous_coordinates.2.2.1 E (G g) σ (x' ∘ .inl) extended_function_family h_linIndep_45
  refine ⟨H, h_ne_zero_173, effective_form_bound_mono (maj_100 hG (by norm_num : 2 ≤ 10) g) h_loc_24104, ?_⟩
  have h' : aeval (Sum.elim c' x') (rename (Sum.inr ∘ Sum.inl : σ → S.γ ⊕ (σ ⊕ ν)) H) = 0 := by
    rw [aeval_rename]
    exact h_loc_17913
  have := commuting_matrix_polynomial_relation _ h'
  rw [aeval_rename] at this
  exact this

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep

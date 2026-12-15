module
public import P.NumberFieldExtensionHypothesis_M04836

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field

namespace MvPolynomialExpansion_2

theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  have h : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun a => prime_power_window_bounds_1 hG a) k _

theorem effective_form_bound_mono {a b : ℕ} (hab : a ≤ b) {ι : Type} {P : MvPolynomial ι ℤ} (h : Bounded_1 a P) : Bounded_1 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

theorem exceptional_mono_1 {a b : ℕ} (hab : a ≤ b) {ι R : Type} [CommRing R] {t : ι → R} (h : Exceptional_1 a t) :
    Exceptional_1 b t := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hab hb, he⟩

end MvPolynomialExpansion_2

open MvPolynomialExpansion_2 in
theorem finite_family_theorem_1 : exceptional_or_exists_field_valued_point := by
  intro G hG exists_bihomogeneous_coordinates h_arg_9737 g σ ν _ _ _ _ S X c' x' 𝒢 hS h_loc_15553 F _ c x hspec
  let E : FinitelyIndexedField := { K := X.K, τ := S.U ⊕ S.T, y := S.exists_embedding_transcendental_image c' (x' ∘ .inl), indep := hS.indep }
  have h_le_6153 : G g ≤ G^[30] g := maj_100 hG (i := 1) (by norm_num) g
  have hcard := hS.card_le
  have map_product_le_add_degree_1 : E.Inv_100 (G^[30] g) (Sum.elim c' x') := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (S.U ⊕ S.T) ≤ _
      omega
    · rw [Fintype.card_sum]
      omega
    · rintro (j | l)
      · exact exceptional_mono_1 h_le_6153 (hS.size.1 j)
      · exact exceptional_mono_1 h_le_6153 (hS.size.2.1 l)
  obtain ⟨h, hb, eva_108, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_arg_9737 E (G^[30] g) _ (Sum.elim c' x') 𝒢 map_product_le_add_degree_1 hS.top h_loc_15553
  by_cases hz : aeval (Sum.elim c x) h = 0
  · left
    let T : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hT : Sum.elim c' x' ∘ T = E.y := by
      funext k
      rcases k with j | i <;> rfl
    have halg : ∀ l, Alg_102 (G (G^[30] g)) E.y (Sum.elim c' x' l) := fun l =>
      exceptional_mono_1 (prime_power_window_bounds_1 hG _) (map_product_le_add_degree_1.2.2 l)
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_arg_3169⟩ :=
      exists_bihomogeneous_coordinates.2.2.2.2.2.2.2.2.1 E (G (G^[30] g)) _ (Sum.elim c' x') T h hT halg hb eva_108
    have h32 : G (G (G^[30] g)) ≤ G^[60] g := by
      have e : G (G (G^[30] g)) = G^[2 + 30] g := by rw [Function.iterate_add_apply]; rfl
      rw [e]
      exact maj_100 hG (by norm_num) g
    refine ⟨H, h_ne_zero_173, effective_form_bound_mono h32 h_loc_24104, ?_⟩
    have wed_100 := h_arg_3169 F (Sum.elim c x) hspec hz
    convert wed_100 using 3
    funext k
    rcases k with j | i <;> rfl
  · right
    obtain ⟨z, h_loc_22566, hzw⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F (Sum.elim c x) hspec hz
    exact ⟨z, h_loc_22566, fun j => hzw (.inl j), fun l => hzw (.inr l)⟩

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep

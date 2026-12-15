module
public import P.FgAdjoinAndIsTranscendenceBasis_M56140
public import P.InvariantSiegelFamily_M34407
public import P.LeSizeParameter_M94570

@[expose] public section

namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open MvPolynomial w_arith.V.EffectiveForm_1

theorem algebraic_size_of_bounded_family {G : ℕ → ℕ} (h_loc_21843 : Num_100 G) (h_loc_23042 : Pol_100.rational_matrix_height_condition G) (E : FinitelyIndexedField)
    {ι κ : Type} (W : ι → E.K) (valuation_endomorphism_commutes : E.τ → ι) (hτ : W ∘ valuation_endomorphism_commutes = E.y) (a : κ → E.K) (m : ℕ)
    (hW : ∀ l, Alg_102 (EffectiveForm_1.iterate_bound G m) E.y (W l))
    (ha : ∀ j, Alg_102 (EffectiveForm_1.iterate_bound G m) E.y (a j))
    (A : MvPolynomial κ ℤ) (hA : Bounded_1 (EffectiveForm_1.iterate_bound G m) A) (h_ne_zero_861 : aeval a A ≠ 0)
    {F : Type} [Field F] (x : ι → F) (b : κ → F) (hspec : Specialises_1 (Sum.elim W a) (Sum.elim x b))
    (stable_subspace_of_commuting_span : ¬ Exceptional_1 (G (EffectiveForm_1.growth_step G m)) (x ∘ valuation_endomorphism_commutes)) : aeval b A ≠ 0 := by
  intro hb
  have hτ' : Sum.elim W a ∘ (Sum.inl ∘ valuation_endomorphism_commutes) = E.y := hτ
  have extended_function_family : ∀ l, Alg_102 (EffectiveForm_1.iterate_bound G m) E.y (Sum.elim W a l) := by
    rintro (l | j)
    exacts [hW l, ha j]
  have eva_108 : aeval (Sum.elim W a) (rename Sum.inr A) ≠ 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_22190⟩ := h_loc_23042 E (EffectiveForm_1.iterate_bound G m) (ι ⊕ κ) (Sum.elim W a) (Sum.inl ∘ valuation_endomorphism_commutes)
    (rename Sum.inr A) hτ' extended_function_family (Bounded_1.rename Sum.inr hA) eva_108
  have house_zero_2 : aeval (Sum.elim x b) (rename Sum.inr A) = 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  have hle : EffectiveForm_1.iterate_bound G m ≤ EffectiveForm_1.growth_step G m :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hlo_167 : G (EffectiveForm_1.iterate_bound G m) ≤ G (EffectiveForm_1.growth_step G m) := h_loc_21843.1 hle
  exact stable_subspace_of_commuting_span ⟨H, h_ne_zero_173, h_loc_24104.mono hlo_167, h_loc_22190 F (Sum.elim x b) hspec house_zero_2⟩

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2

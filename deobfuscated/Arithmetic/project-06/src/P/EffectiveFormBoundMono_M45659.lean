module
public import P.NumberFieldExtensionHypothesis_M04836

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
open AbcStatement_1 NumberField Height MvPolynomial Module
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field

namespace NumberFieldPolynomialRing_1

theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun n =>
    show n ≤ G n from (show n ≤ n + 2 by omega).trans ((Nat.le_self_pow (by omega) (n + 2)).trans (hG.2 n))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family k b)

theorem iterate_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (maj_100 hL.1 hi b).trans (hL.2 b)

theorem effective_form_bound_mono {τ : Type} {e e' : ℕ} {H : MvPolynomial τ ℤ} (h : Bounded_1 e H) (he : e ≤ e') : Bounded_1 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right two_pos he)⟩

theorem exceptional_mono_1 {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : Exceptional_1 e t) (he : e ≤ e') :
    Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb he, hz⟩

theorem arithmetic_tuple_bound_mono {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : bounded_field_coordinates e r t) (he : e ≤ e') : bounded_field_coordinates e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

theorem specializes_right {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : Specialises_1 (Sum.elim c' x') (Sum.elim c x)) : Specialises_1 x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

theorem one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (zero_le_logHeight₁ y) (Nat.cast_nonneg _)

end NumberFieldPolynomialRing_1

open NumberFieldPolynomialRing_1 in
theorem number_field_extension_criterion_13 : number_field_extension_condition_119 := by
  intro hTU h_loc_11122 hlo_138 h_loc_11712 hle_120 uniform_number_field_tuple_estimate h_le_5518 lattice_period_condition_holds h_loc_17789 G G' hL h_loc_2020 h_mem_229 h_loc_6384 h_loc_19122 hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT h_loc_14065 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', ConstantSectionPresentation, h_loc_732, h_loc_18029, hSp, h_lt_505⟩ := h_loc_6384 g σ ν F ρ S x v c hcard hρ hS hT h_loc_14065
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (exceptional_mono_1 (hlo_138 G hG h_loc_2020 g σ ν F S X c' x' c x h_loc_18029 hSp hind)
      (iterate_le_lift hL (by norm_num) g))
  obtain ⟨v', hT', hv', blo_104⟩ := hle_120 G hG h_loc_2020 h_mem_229 g σ ν ρ S X c' x' hcard hρ h_loc_18029 h_lt_505
    (h_loc_11122 σ ν X.K F ρ x' x (specializes_right hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, aev_100, x₀, e, hFG, h_loc_4304, h_loc_2086⟩ := h_le_5518 hTU h_loc_17789 σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, h_loc_15553, h_arg_14248, hrel⟩ :=
    lattice_period_condition_holds G hG h_loc_2020 hSR g σ ν S X c' x' v' ConstantSectionPresentation K₀ ι aev_100 x₀ e hcard h_loc_732 h_loc_18029 hv' blo_104 hFG h_loc_4304 h_loc_2086
  rcases h_loc_11712 G hG h_loc_2020 h_loc_19122 g σ ν S X c' x' 𝒢 h_loc_18029 h_loc_15553 F c x hSp with hE | ⟨z, h_loc_22566, bounded_integral_weighted_coeff, hzx⟩
  · exact .inr (.inl (exceptional_mono_1 hE (iterate_le_lift hL (by norm_num) g)))
  have com_102 := uniform_number_field_tuple_estimate hTU σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => h_loc_22566 _ (h_arg_14248 s l)
  have hle : (G^[60] g' : ℝ) ≤ G' g' := by exact_mod_cast iterate_le_lift hL (by norm_num) g'
  refine .inr (.inr (arithmetic_tuple_bound_mono (hrel F g' r hg' hr z x v c h_loc_22566 hzx bounded_integral_weighted_coeff com_102 hV ?_ ?_)
    (iterate_le_lift hL (by norm_num) g)))
  · exact (mul_le_mul_of_nonneg_right hle (one_add_log_abs_discr_nonneg F)).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right hle (ht_nonneg_of_number_field _)).trans (hc j)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep

module
public import P.GrowthDualityHypotheses_M48503
public import P.EffectiveFormBoundMono_M50778
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound
open MvPolynomial w_arith.V.EffectiveForm_1

namespace AlgebraicIndependence

theorem rational_eval_of_projective_valuation {σ C : Type} [Field C] [CharZero C] {x : σ → C} (hx : AlgebraicIndependent ℚ x)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  refine hP (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [map_zero]
  exact hx (h.trans (map_zero _).symm)

theorem algebraic_of_derivations_vanish {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0)
    (c : C) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
  set F := IntermediateField.adjoin ℚ (Set.range y)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  by_contra hc
  have hi : AlgebraicIndependent F (fun _ : Unit => c) := algebraicIndependent_unique_type_iff.mpr hc
  obtain ⟨D, hD1⟩ := IntegralExtensions_2.exists_derivation_of_algebraic_independent (E := F) (C := C) (K := C) hi fun _ => (1 : C)
  let D' : Derivation ℚ C C := D.restrictScalars ℚ
  have hE : ∀ e : E, D' (algebraMap E C e) = 0 := fun e =>
    IntegralExtensions_2.derivation_zero_of_algebraic_3 (E := ℚ) (K := C) D'
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (algebraMap E C).toRatAlgHom)
  obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (E := ℚ) (C := E) (K := C) D' hE
  have height_cons_one_le_sum : v = 0 := hD v fun l => by
    rw [wed_100]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (wed_100 c).trans (hD1 ())
  rw [height_cons_one_le_sum, Derivation.zero_apply] at h1
  exact zero_ne_one h1

theorem alg_106 {τ C : Type} [CommRing C] (u : τ → C) (i : τ) {g : ℕ} (hg : 2 ≤ g) :
    Alg_102 g u (u i) := by
  refine ⟨X none - X (some i), sub_ne_zero.2 fun h => Option.some_ne_none i (X_injective h).symm, ?_, by simp⟩
  have hX : ∀ j : Option τ, Bounded_1 1 (X j : MvPolynomial (Option τ) ℤ) := fun j =>
    (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 0 0 0 0).2.2.1 j
  have hn : Bounded_1 1 (-X (some i) : MvPolynomial (Option τ) ℤ) :=
    (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 1 (X (some i)) 0).2.2.2.2.1 (hX _)
  have h2 : Bounded_1 (1 + 1) (X none + -X (some i) : MvPolynomial (Option τ) ℤ) :=
    (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 1 (X none) (-X (some i))).2.2.2.2.2.1 (hX _) hn
  rw [sub_eq_add_neg]
  exact local_field_condition.effective_form_bound_mono (by omega) h2

end AlgebraicIndependence

open AlgebraicIndependence

theorem algebraically_independent_size_estimate {G : ℕ → ℕ} (hG : Pol_100.EquivariantRadialContraction G) (h_loc_21843 : Num_100 G) {E C : Type} [Field E]
    [CharZero E] [Field C] [CharZero C]
    [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C) (hu : AlgebraicIndependent ℚ u)
    {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, Alg_102 g u (y l))
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0) (i : Fin a) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), height_polynomial_bound (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom (u i) = 0 := by
  classical
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ i).elim0
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) C := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨algebraic_of_derivations_vanish y hD⟩
  obtain ⟨t, h_loc_18247, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Fintype t := ((Set.finite_range y).subset h_loc_18247).fintype
  choose e he using fun s : t => h_loc_18247 s.2
  have h_inj_73 : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim (u i) Subtype.val
  let EB : FinitelyIndexedField := ⟨C, Fin a, u, hu⟩
  have extended_function_family : EB.Inv_100 g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e h_inj_73
      omega
    · rintro (_ | s)
      · exact alg_106 u i (by omega)
      · change Alg_102 g u (s : C)
        rw [← he s]
        exact hy _
  have h_linIndep_45 : ¬ AlgebraicIndependent ℚ z := by
    rw [ht.1.option_iff_transcendental]
    intro trace_bound_of_entry_bounds
    refine trace_bound_of_entry_bounds ?_
    have := ht.isAlgebraic
    rw [Subtype.range_coe] at this ⊢
    exact Algebra.IsAlgebraic.isAlgebraic (u i)
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := hG.2.2.1 EB g (Option t) z extended_function_family h_linIndep_45
  have h_le_7478 : G g ≤ G (G g) := by
    refine h_loc_21843.1 ?_
    have h1 := h_loc_21843.2 g
    have h2 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hP0 : optionEquivLeft ℤ t H ≠ 0 := fun h => h_ne_zero_173 ((optionEquivLeft ℤ t).injective (h.trans (map_zero _).symm))
  have hPb := local_field_condition.height_bound_option_equiv_left_1 h_loc_24104
  have h_loc_11337 : (y ∘ e) = Subtype.val := funext he
  refine ⟨(optionEquivLeft ℤ t H).map (rename e).toRingHom, ⟨(Polynomial.natDegree_map_le).trans
    (hPb.1.trans h_le_7478), fun k => ?_⟩, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_25116, -⟩ := bombieri_lang_height_conjecture_holds_1 t κ (G (G g)) 0 ((optionEquivLeft ℤ t H).coeff k) 0
    exact h_loc_25116 (local_field_condition.effective_form_bound_mono h_le_7478 (hPb.2 k)) e
  · obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ t H).coeff k ≠ 0 := by
      by_contra szp_100
      push_neg at szp_100
      exact hP0 (Polynomial.ext fun k => by rw [szp_100 k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h_loc_11337]
    exact rational_eval_of_projective_valuation ht.1 hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [h_loc_11337.symm]
    rw [hcomp, local_field_condition.eval_two_option_equiv_left_eq_aeval_1]
    exact h_loc_9833

theorem exists_height_bounded_polynomial_relation {C : Type} [Field C] [CharZero C] {τ : Type} {u : τ → C}
    (hu : AlgebraicIndependent ℚ u) {g : ℕ} {c : C} (hc : Alg_102 g u c) :
    ∃ R : Polynomial (MvPolynomial τ ℤ), height_polynomial_bound g R ∧ aeval u R.leadingCoeff ≠ 0 ∧
      R.eval₂ (aeval u).toRingHom c = 0 := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := hc
  refine ⟨optionEquivLeft ℤ τ H, local_field_condition.height_bound_option_equiv_left_1 h_loc_24104, ?_, ?_⟩
  · refine rational_eval_of_projective_valuation hu (Polynomial.leadingCoeff_ne_zero.2 fun h => h_ne_zero_173 ?_)
    exact (optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm)
  · rw [AlgHom.toRingHom_eq_coe, local_field_condition.eval_two_option_equiv_left_eq_aeval_1]
    exact h_loc_9833

end Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound

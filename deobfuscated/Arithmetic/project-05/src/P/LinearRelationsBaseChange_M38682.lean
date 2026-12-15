module
public import P.RationalEvalOfProjectiveValuation_M19450

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
open MvPolynomial w_arith.V.EffectiveForm_1

namespace polynomial_absolute_value_bound

theorem is_algebraic_of_derivations_vanish_1 {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (c : C)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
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
  have h0 : v c = 0 := hD v fun l => by
    rw [wed_100]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (wed_100 c).trans (hD1 ())
  rw [h0] at h1
  exact zero_ne_one h1

theorem linear_relations_base_change {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (h_loc_24045 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) → ∀ i, ∑ a, h_loc_24045 i a * v a = 0) (w : Fin n → Ω)
    (hw : ∀ i, ∑ a, lam i a • w a = 0) (j : Fin p') : ∑ a, h_loc_24045 j a • w a = 0 := by
  classical
  let L : Fin p → (Fin n → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let L' : (Fin n → E) →ₗ[E] E := ∑ a, h_loc_24045 j a • LinearMap.proj a
  have hL : ∀ i v, L i v = ∑ a, lam i a * v a := fun i v => by simp [L]
  have hL' : ∀ v, L' v = ∑ a, h_loc_24045 j a * v a := fun v => by simp [L']
  have hmem : L' ∈ Submodule.span E (Set.range L) := mem_span_of_iInf_ker_le_ker fun v wed_100 => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at wed_100
    rw [LinearMap.mem_ker, hL']
    exact h v (fun i => (hL i v) ▸ wed_100 i) j
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hmem
  have h_loc_16179 : ∀ a, h_loc_24045 j a = ∑ i, c i * lam i a := fun a => by
    have := congrArg (fun f : (Fin n → E) →ₗ[E] E => f (Pi.single a 1)) hc
    simp [hL, hL', Pi.single_apply] at this
    exact this.symm
  calc ∑ a, h_loc_24045 j a • w a = ∑ a, ∑ i, (c i * lam i a) • w a := by simp_rw [h_loc_16179, Finset.sum_smul]
    _ = ∑ i, c i • ∑ a, lam i a • w a := by
      rw [Finset.sum_comm]
      simp_rw [Finset.smul_sum, mul_smul]
    _ = 0 := by simp [hw]

end polynomial_absolute_value_bound

open growth_duality_local_valuation_bound.AlgebraicIndependence

theorem radial_contraction_of_independent {G : ℕ → ℕ} (hG : Pol_100.EquivariantRadialContraction G) (h_loc_21843 : Num_100 G) {E C : Type} [Field E] [CharZero E]
    [Field C] [CharZero C] [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C)
    (hu : AlgebraicIndependent ℚ u) {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, Alg_102 g u (y l)) (c : C) (hc : Alg_102 g u c)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), height_polynomial_bound (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom c = 0 := by
  classical
  have h_loc_20285 : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) c :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (polynomial_absolute_value_bound.is_algebraic_of_derivations_vanish_1 y c hD)
  obtain ⟨t, denominator_mul_height_le_prod⟩ := (AlgebraicIndependent.matroid ℚ C).exists_isBasis (Set.range y)
  obtain ⟨hind, h_loc_18247, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 denominator_mul_height_le_prod
  have hct : IsAlgebraic (Algebra.adjoin ℚ t) c :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis denominator_mul_height_le_prod).2 h_loc_20285
  have hti : AlgebraicIndependent ℚ (Subtype.val : t → C) := hind
  have : Fintype t := ((Set.finite_range y).subset h_loc_18247).fintype
  choose e he using fun s : t => h_loc_18247 s.2
  have h_inj_73 : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim c Subtype.val
  let EB : FinitelyIndexedField := ⟨C, Fin a, u, hu⟩
  have extended_function_family : EB.Inv_100 g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e h_inj_73
      omega
    · rintro (_ | s)
      · exact hc
      · change Alg_102 g u (s : C)
        rw [← he s]
        exact hy _
  have h_linIndep_45 : ¬ AlgebraicIndependent ℚ z := by
    rw [hti.option_iff_transcendental]
    intro trace_bound_of_entry_bounds
    refine trace_bound_of_entry_bounds ?_
    rw [Subtype.range_coe]
    exact hct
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
      push Not at szp_100
      exact hP0 (Polynomial.ext fun k => by rw [szp_100 k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h_loc_11337]
    exact rational_eval_of_projective_valuation hti hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [h_loc_11337.symm]
    rw [hcomp, local_field_condition.eval_two_option_equiv_left_eq_aeval_1]
    exact h_loc_9833

theorem kernel_equivalence_base_change {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (h_loc_24045 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) ↔ ∀ i, ∑ a, h_loc_24045 i a * v a = 0) (w : Fin n → Ω) :
    (∀ i, ∑ a, lam i a • w a = 0) ↔ ∀ i, ∑ a, h_loc_24045 i a • w a = 0 := by
  exact ⟨fun hw => polynomial_absolute_value_bound.linear_relations_base_change lam h_loc_24045 (fun v => (h v).1) w hw,
    fun hw => polynomial_absolute_value_bound.linear_relations_base_change h_loc_24045 lam (fun v => (h v).2) w hw⟩

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8

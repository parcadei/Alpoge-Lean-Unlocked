module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.OneMatrixAction_M60378
public import P.ExceptionalSingleton_M20375
public import P.ExistsBoundedNatEvalNeZero_M78663
public import P.IterateLeMajorant_M64495

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem exceptional_algebra_map {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {v : σ → A}
    (h : Exceptional_1 e v) : Exceptional_1 e fun i => f (v i) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, hb, (intermediate_field_condition_108.aeval_alg_hom_apply f.toIntAlgHom v H).trans (by rw [hz, map_zero])⟩

private theorem algebraic_size_under_embedding {τ F : Type} [CommRing F] {m : ℕ} {y : τ → F} {x : F}
    (h : Exceptional_1 m fun _ : Unit => x) : Alg_102 m y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option τ)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ : Unit => (none : Option τ)) H,
    fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

private theorem aeval_int_algebra_map {σ A B : Type} [CommRing A] [CommRing B] [Algebra A B] (v : σ → A)
    (p : MvPolynomial σ ℤ) : aeval (fun i => algebraMap A B (v i)) p = algebraMap A B (aeval v p) :=
  intermediate_field_condition_108.aeval_alg_hom_apply (algebraMap A B).toIntAlgHom v p

private theorem aeval_sum_elim_constants {n κ E A : Type} [CommRing E] [CommRing A] [Algebra E A] (c : κ → E)
    (y : n ⊕ Unit → A) (F : MvPolynomial (n ⊕ κ) ℤ) :
    aeval y (aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i) : n ⊕ κ → MvPolynomial (n ⊕ Unit) E) F) =
      aeval (Sum.elim (fun l => y (Sum.inl l)) fun i => algebraMap E A (c i)) F := by
  refine (intermediate_field_condition_108.aeval_alg_hom_apply (aeval y : MvPolynomial (n ⊕ Unit) E →ₐ[E] A).toRingHom.toIntAlgHom
    _ F).symm.trans ?_
  refine congrArg (fun f => (aeval f : MvPolynomial (n ⊕ κ) ℤ →ₐ[ℤ] A) F) ?_
  funext j
  rcases j with l | i <;> simp

theorem homogeneous_presentation_growth_bound_1 {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (h_loc_7162 : prime_ideal_bound_1 G) (S : SmoothHomogeneousPresentation) {g m : ℕ}
    (hgm : g ≤ m) (hr : S.r + 1 ≤ m) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.FieldValuedPoint K₀} {h_loc_18639 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    {T₀ : Finset (Fin (S.r + 1))} (int_109 : S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀) {κ : Type} (c : κ → S.E)
    (hc : ∀ i, Exceptional_1 m fun _ : Unit => c i)
    (F : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hF : Bounded_1 m F)
    (hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) F ≠ 0) :
    ∃ (q : S.G.FieldValuedPoint S.E) (x : Fin (S.r + 1) → S.E), S.ω.projective_chart_condition_1 h_loc_18639 x ∧ q.BaseChangeCompatibility x ∧
      (∀ l, Exceptional_1 (G^[6] m) fun _ : Unit => x l) ∧ aeval (Sum.elim x c) F ≠ 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  have h_measurable_43 : ∀ b, b ≤ G b := valued_point_condition.self_le_of_prime_power_window_1 hG
  set v₀ : Fin (S.r + 1) ⊕ κ → K₀ := Sum.elim ζ fun i => algebraMap S.E K₀ (c i) with hv₀
  set inv₀ : K₀ := (aeval v₀ F)⁻¹ with h_arg_5698
  let v : Fin (S.r + 1) ⊕ Unit → K₀ := Sum.elim ζ fun _ => inv₀
  let t : T₀ → AlgebraicClosure K₀ := fun s => algebraMap K₀ (AlgebraicClosure K₀) (ζ s)
  let w : Fin (S.r + 1) ⊕ Unit → AlgebraicClosure K₀ := fun j => algebraMap K₀ (AlgebraicClosure K₀) (v j)
  obtain ⟨hind, h_mem_1736, hsize⟩ :=
    lifted_polynomial_growth.algebraic_independent_of_bounded_coordinates S (Ω := AlgebraicClosure K₀) int_109.2.2.1 int_109.2.2.2
  let E : FinitelyIndexedField := FinitelyIndexedField.mk (AlgebraicClosure K₀) (Empty ⊕ T₀)
    (lifted_polynomial_growth.restricted_coordinates S (Ω := AlgebraicClosure K₀) ζ T₀) hind
  have hinv : Alg_102 (G m) (lifted_polynomial_growth.restricted_coordinates S (Ω := AlgebraicClosure K₀) ζ T₀)
      (algebraMap K₀ (AlgebraicClosure K₀) inv₀) := by
    refine (hT.1.2.1 E m (Fin (S.r + 1) ⊕ κ)).1 (fun j => algebraMap K₀ (AlgebraicClosure K₀) (v₀ j)) _
      (fun j => ?_) ⟨1, F, bounded_of_variable_or_constant m, hF, ?_, ?_⟩
    · rcases j with l | i
      · exact (hsize l).mono hgm
      · change Alg_102 m _ (algebraMap K₀ (AlgebraicClosure K₀) (algebraMap S.E K₀ (c i)))
        rw [← IsScalarTower.algebraMap_apply]
        exact algebraic_size_under_embedding (exceptional_algebra_map (algebraMap S.E (AlgebraicClosure K₀)) (hc i))
    · rw [aeval_int_algebra_map]
      exact (map_ne_zero _).2 hF0
    · rw [aeval_int_algebra_map, map_one, ← map_mul, h_arg_5698, mul_inv_cancel₀ hF0, map_one]
  have hw : ∀ j, Alg_102 (G m) (lifted_polynomial_growth.restricted_coordinates S (Ω := AlgebraicClosure K₀) ζ T₀) (w j) := by
    rintro (l | ⟨⟩)
    · exact (hsize l).mono (hgm.trans (h_measurable_43 m))
    · exact hinv
  have hcard : Fintype.card Empty + Fintype.card T₀ + Fintype.card (Fin (S.r + 1) ⊕ Unit) ≤ G m := by
    have h1 : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
    have h2 : 2 * m + 2 ≤ G m := le_trans (by nlinarith)
      ((Nat.pow_le_pow_right (by omega : 0 < m + 2) (by omega : 2 ≤ m + 2)).trans (hG.2 m))
    simp only [Fintype.card_empty, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  obtain ⟨a, ha0, h_le_2157, ha⟩ := h_loc_7162 (G m) (AlgebraicClosure K₀) S.E Empty T₀ (Fin (S.r + 1) ⊕ Unit)
    (fun i => i.elim) t w hcard hind h_mem_1736 hw
  obtain ⟨cg, hcg, h_arg_7693⟩ := SmoothHomogeneousPresentation.exists_bounded_nat_eval_ne_zero_1 ha0 h_le_2157
  obtain ⟨w', h_arg_2208, commuting_matrix_polynomial_relation⟩ := ha (G (G m)) cg (hG.1 (h_measurable_43 m)) hcg h_arg_7693
  have hspec : ∀ q : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E, aeval v q = 0 → aeval w' q = 0 := fun q hq => by
    have h := commuting_matrix_polynomial_relation (rename Sum.inr q) (by
      rw [aeval_rename]
      exact (intermediate_field_condition_108.aeval_alg_hom_apply (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) v q).trans
        (by rw [hq, map_zero]))
    rw [aeval_rename] at h
    exact h
  obtain ⟨hΛ, h_loc_7612, hρ⟩ := int_109.1
  have hxo : w' (Sum.inl h_loc_18639) = 1 := by
    have h := hspec (X (Sum.inl h_loc_18639) - 1) (by simp [v, h_loc_7612])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have h_lt_1343 : ∀ i, aeval (fun l => w' (Sum.inl l)) (S.ρ i) = 0 := fun i => by
    have h := hspec (rename Sum.inl (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename, aeval_map_algebraMap]
      exact hρ i)
    rw [aeval_rename, aeval_map_algebraMap] at h
    exact h
  obtain ⟨q, hq⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous h_lt_1343
    ⟨h_loc_18639, hΛ, show w' (Sum.inl h_loc_18639) ≠ 0 by rw [hxo]; exact one_ne_zero⟩
  refine ⟨q, fun l => w' (Sum.inl l), ⟨hΛ, hxo, h_lt_1343⟩, hq, fun l => ?_, ?_⟩
  · have h3 : G^[3] m ≤ G^[6] m := Function.monotone_iterate_of_id_le h_measurable_43 (by norm_num) m
    exact (lifted_polynomial_growth.exceptional_singleton (h_arg_2208 (Sum.inl l))).mono h3
  ·
    let P : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E :=
      aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i)) F
    have h := hspec (P * X (Sum.inr ()) - 1) (by
      rw [map_sub, map_mul, aeval_X, map_one, aeval_sum_elim_constants]
      exact sub_eq_zero.2 (mul_inv_cancel₀ hF0))
    rw [map_sub, map_mul, aeval_X, map_one, aeval_sum_elim_constants, sub_eq_zero] at h
    intro h0
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [show (Sum.elim (fun l => w' (Sum.inl l)) fun i => c i) = Sum.elim (fun l => w' (Sum.inl l)) c from rfl,
      h0, zero_mul] at h
    exact zero_ne_one h

end Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift

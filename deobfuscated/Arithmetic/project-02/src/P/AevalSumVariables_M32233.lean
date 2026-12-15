module
public import P.GrowthDualityHypotheses_M48503
public import P.OneMatrixAction_M60378
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.finite_place_condition_of_bounded_valuations
open MvPolynomial w_arith.V.EffectiveForm_1 HomogeneousCoefficientSystem

variable (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E
    Ω]

private theorem aeval_sum_variables {ι L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (v : ι → L) (a : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial ι S.E)
    (f : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval v (aeval a f) = aeval (fun i => aeval v (a i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem compatible_points_base_change {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : is_specialization_over S.E ξ y) {P Q :
    S.G.FieldValuedPoint Ω}
    {p q : S.G.FieldValuedPoint S.E} {a b : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.BaseChangeCompatibility fun l => aeval ξ (a
        l))
    (hQ : Q.BaseChangeCompatibility fun l => aeval ξ (b l)) (hp : p.BaseChangeCompatibility fun l => aeval y (a l)) (hq : q.BaseChangeCompatibility fun l =>
        aeval y (b l)) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (P - Q).BaseChangeCompatibility (fun l => aeval ξ (c l)) ∧ (p - q).BaseChangeCompatibility fun l => aeval y (c l) := by
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E p q _ _ hp hq
  have exi_115 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (v : ι
      → L) l,
      aeval v (aeval (Sum.elim a b) (S.G.law j l)) =
        aeval (Sum.elim (fun l => aeval v (a l)) fun l => aeval v (b l)) (S.G.law j l) := by
    intro L _ _ _ _ v l
    rw [aeval_sum_variables]
    exact congrArg (fun w => aeval w (S.G.law j l)) (funext fun i => by rcases i with i | i <;> rfl)
  have hy0 : aeval y (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := by rw [exi_115]; exact hj
  have h_ne_zero_246 : aeval ξ (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := fun h => hy0 (hs _ h)
  refine ⟨fun l => aeval (Sum.elim a b) (S.G.law j l), ?_, ?_⟩
  · have h := S.G.sound Ω P Q _ _ hP hQ j l₀ (by rw [← exi_115]; exact h_ne_zero_246)
    simp only [← exi_115] at h
    exact h
  · have h := S.G.sound S.E p q _ _ hp hq j l₀ hj
    simp only [← exi_115] at h
    exact h

theorem base_change_polynomial_coordinates {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : is_specialization_over S.E ξ y) {P :
    S.G.FieldValuedPoint Ω}
    {p : S.G.FieldValuedPoint S.E} {a : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.BaseChangeCompatibility fun l => aeval ξ (a l))
    (hp : p.BaseChangeCompatibility fun l => aeval y (a l)) (n : ℕ) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (n • P).BaseChangeCompatibility (fun l => aeval ξ (c l)) ∧ (n • p).BaseChangeCompatibility fun l => aeval y (c l) := by
  obtain ⟨z, hz, hz'⟩ := compatible_points_base_change S hs hP hP hp hp
  rw [sub_self] at hz hz'
  induction n with
  | zero => exact ⟨z, by simpa using hz, by simpa using hz'⟩
  | succ n ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    obtain ⟨d, hd, hd'⟩ := compatible_points_base_change S hs hz hc hz' hc'
    obtain ⟨e, he, lie_bracket_eq_zero_of_ne⟩ := compatible_points_base_change S hs hP hd hp hd'
    refine ⟨e, ?_, ?_⟩
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at he
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at lie_bracket_eq_zero_of_ne

theorem exists_coordinates_of_normalized_tuple {x : Fin (S.r + 1) → Ω} {o : Fin (S.r + 1)} (hx : (0 : S.G.FieldValuedPoint
    Ω).BaseChangeCompatibility x)
    (ho : x o = 1) : ∃ e : Fin (S.r + 1) → S.E, ∀ l, algebraMap S.E Ω (e l) = x l := by
  obtain ⟨-, e, -, he⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous (0 : S.G.FieldValuedPoint S.E)
  have h0 : (0 : S.G.FieldValuedPoint Ω).BaseChangeCompatibility fun l => algebraMap S.E Ω (e l) := by
    have h := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) he
    rw [map_zero] at h
    exact h
  obtain ⟨u, hu, h_loc_24253⟩ := hx.exists_nonzero_smul_of_common_image h0
  have h_loc_22284 : algebraMap S.E Ω (e o) = u := by simpa [ho] using congrFun h_loc_24253 o
  have h_loc_15568 : e o ≠ 0 := fun h => hu (by rw [← h_loc_22284, h, map_zero])
  refine ⟨fun l => e l / e o, fun l => ?_⟩
  have hl : algebraMap S.E Ω (e l) = u * x l := by simpa using congrFun h_loc_24253 l
  rw [map_div₀, hl, h_loc_22284]
  field_simp

theorem eq_zero_of_specializes_zero {η : S.G.FieldValuedPoint Ω} (h : (0 : S.G.FieldValuedPoint Ω).Specialises_1 S.E η) : η = 0
    := by
  obtain ⟨o, x, hx, h_le_7752⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous η
  obtain ⟨-, c, -, h_loc_12695⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous (0 : S.G.FieldValuedPoint Ω)
  have hc0 : c o ≠ 0 := FieldValuedPoint.Specialises_1.local_factor_congruence h h_loc_12695 h_le_7752 (by rw [hx.2.1]; exact one_ne_zero)
  have h_loc_23780 : (0 : S.G.FieldValuedPoint Ω).BaseChangeCompatibility ((c o)⁻¹ • c) := h_loc_12695.smul (inv_ne_zero hc0)
  have h_loc_15319 : ((c o)⁻¹ • c) o = 1 := by simp [hc0]
  obtain ⟨e, he⟩ := exists_coordinates_of_normalized_tuple S h_loc_23780 h_loc_15319
  have commuting_matrix_polynomial_relation := (FieldValuedPoint.specialises_iff_vanishing h_loc_23780 h_le_7752 h_loc_15319 hx.2.1).1 h
  have hxe : x = (c o)⁻¹ • c := funext fun l => by
    have h1 := commuting_matrix_polynomial_relation (X l - C (e l)) (by simp [he])
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, he] at h1
    exact h1
  rw [hxe] at h_le_7752
  exact h_le_7752.ext h_loc_23780

theorem zero_mem_binary_witt_polynomials : (0 : S.G.FieldValuedPoint S.E) ∈ S.binary_witt_polynomials (0 : S.G.FieldValuedPoint Ω) := by
  have h := S.witt_polynomials_map_invariant (Algebra.ofId S.E Ω) (0 : S.G.FieldValuedPoint S.E)
  rw [map_zero] at h
  rw [h]
  exact fun _ _ _ h0 => h0

theorem torsion_point_bound_of_szpiro [CharZero Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin
    (S.r + 1) → Ω}
    (hP : P.BaseChangeCompatibility ξ) (hIn : S.ω.projective_chart_condition_1 o ξ) {n : ℕ} (hn : n ≠ 0) (h_le_6114 : n • P = 0) (l : Fin (S.r +
        1)) :
    IsAlgebraic S.E (ξ l) := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine IntegralExtensions_2.is_algebraic_of_derivations_zero fun D => ?_
  have com_102 : ∀ a, S.ω.value_1 a o ξ (D.restrictScalars S.k) = 0 := by
    intro a
    have h2 : S.G.gram_form_eq_quadratic_of_sum S.homogeneous a (D.restrictScalars S.k) (n • P) =
        n • S.G.gram_form_eq_quadratic_of_sum S.homogeneous a (D.restrictScalars S.k) P := map_nsmul _ _ _
    rw [h_le_6114, map_zero] at h2
    rw [← S.G.sum_assignment_terms S.homogeneous a _ hP hIn]
    have h3 : (n : Ω) * S.G.gram_form_eq_quadratic_of_sum S.homogeneous a (D.restrictScalars S.k) P = 0 := by
      rw [← nsmul_eq_mul]; exact h2.symm
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hn)
  exact S.spanning Ω o ξ hIn (D.restrictScalars S.k) com_102 l

end Corollaries_1.LogCotangent_1.finite_place_condition_of_bounded_valuations

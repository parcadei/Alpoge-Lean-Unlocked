module
public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

open Classical in
private lemma exists_point_equiv_with_scaled_coordinate (h_mem_1423 : serre_uniformity_statement) (W : WeierstrassCurve ℤ_[p])
    (C : VariableChange ℤ_[p]) :
    ∃ e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r := by
  have hW : C.baseChange ℚ_[p] • W.baseChange ℚ_[p] = (C • W).baseChange ℚ_[p] :=
    map_variableChange W C _
  have h := h_mem_1423 ℚ_[p] (W.baseChange ℚ_[p]) (C.baseChange ℚ_[p])
  rw [hW] at h
  exact h

open Classical in
private lemma padic_point_equiv_x_coordinate (h_loc_19040 : curve_prime_trace_condition) (h_loc_2973 : padic_curve_reduction_condition)
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r)
    (P : ((C • W).baseChange ℚ_[p]).toAffine.Point) :
    P ∈ nonsingularPoints_1 (C • W) ↔ e P ∈ nonsingularPoints_1 W := by
  cases P with
  | zero =>
    refine iff_of_true (zero_mem_nonsingular_points _) ?_
    convert zero_mem_nonsingular_points W
    exact map_zero e
  | some x y h =>
    have eva_108 : e (.some x y h) ≠ 0 :=
      (map_ne_zero_iff e e.injective).2 (Affine.Point.some_ne_zero h)
    have hx := he _ (Affine.Point.some_ne_zero h)
    generalize e (.some x y h) = Q at eva_108 hx ⊢
    cases Q with
    | zero => exact absurd rfl eva_108
    | some X Y h' =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
      obtain ⟨h_loc_5482, h_arg_10837⟩ := h_loc_2973 p W C x y X _ hx rfl
      rw [some_mem_nonsingular_points_iff, some_mem_nonsingular_points_iff, not_iff_not, h_arg_10837]
      have hXY := h_loc_5482.1 h.1
      exact ⟨fun hs => h_loc_19040 p W X _ X Y hXY h'.1 hs (by simp),
        fun hs => h_loc_19040 p W X Y X _ h'.1 hXY hs (by simp)⟩

theorem prime_curve_valuation_estimate : weierstrass_local_hypothesis_2 := by
  classical
  intro h_mem_1423 h_loc_19040 h_loc_2973 p _ W C
  obtain ⟨e, he⟩ := exists_point_equiv_with_scaled_coordinate h_mem_1423 W C
  have himage : e '' nonsingularPoints_1 (C • W) = nonsingularPoints_1 W := by
    ext Q
    refine ⟨fun ⟨P, hP, hPQ⟩ => hPQ ▸ (padic_point_equiv_x_coordinate h_loc_19040 h_loc_2973 W C e he P).1 hP,
      fun hQ => ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩⟩
    rw [padic_point_equiv_x_coordinate h_loc_19040 h_loc_2973 W C e he, e.apply_symm_apply]
    exact hQ
  rw [localIndex_1, localIndex_1, ← himage, ← AddSubgroup.index_map_equiv _ e, AddMonoidHom.map_closure]
  rfl

end Corollaries_1

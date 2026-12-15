module

public import P.RationalBoxApproximation_M51188

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ModularCounting

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {σ Pl h_arg_11590 : Type} [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ)

def box_coordinate_shift {q : σ → ℕ} (v : ℤ) (X : Box q) (α : σ) : ℤ :=
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then (q α : ℤ) * e.evaluate_linear_data v X π else 0
  | Sum.inr _ => 0

def translate_box_1 {Q₀ q : σ → ℕ} (v : ℤ) (b : Box Q₀) (X : Box q) : Box Q₀ :=
  fun α => b α + ((box_coordinate_shift e v X α : ℤ) : ZMod (Q₀ α))

omit [Fintype Pl] [DecidableEq Pl] in
theorem linear_data_zero_or_one {q : σ → ℕ} [∀ α, NeZero (q α)] {v : ℤ} (wed_100 : 0 ≤ v)
    (h_le_85 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (X : Box q) (π : Pl) : e.evaluate_linear_data v X π = 0 ∨ e.evaluate_linear_data v X π = 1 := by
  have hq : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : ((X (e.up π)).val : ℤ) < q (e.up π) := by exact_mod_cast ZMod.val_lt _
  have h2 : ((X (e.lo π)).val : ℤ) < q (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have h3 : v * ((X (e.lo π)).val : ℤ) ≤ q (e.up π) :=
    le_trans (mul_le_mul_of_nonneg_left h2.le wed_100) (h_le_85 π)
  have h0 : 0 ≤ ((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ) := by positivity
  have has_matrix_derivative_at_ratio : 0 ≤ (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / q (e.up π) :=
    Int.ediv_nonneg h0 hq.le
  have has_deriv_at_linear_mul_difference : (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / q (e.up π) < 2 := by
    rw [Int.ediv_lt_iff_lt_mul hq]; linarith
  unfold endpoint_order_condition.evaluate_linear_data
  omega

omit [Fintype Pl] [DecidableEq Pl] in
theorem polynomial_estimate_combine_coordinates {Q₀ q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (q α)] (v : ℤ)
    (b : Box Q₀) (X : Box q) (hw : ∀ π, (b (e.lo π)).val + (X (e.lo π)).val < Q₀ (e.lo π)) :
    e.finite_polynomial_system_estimate v (combine_residue_families_1 b X) = translate_box_1 e v (combine_residue_families_1 (e.finite_polynomial_system_estimate v b) (e.finite_polynomial_system_estimate v X)) X := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [endpoint_order_condition.finite_polynomial_system_estimate, Equiv.coe_fn_mk, endpoint_order_condition.translate_box, translate_box_1, box_coordinate_shift, combine_residue_families_1,
        Equiv.symm_apply_apply]
      simp only [ite_true]
      set u := e (Sum.inl (π, 0)) with hu
      set l := e.lo π with hl'
      have hl : (b l + (((X l).val : ℕ) : ZMod (Q₀ l))).val = (b l).val + (X l).val := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) (hw π)),
          Nat.mod_eq_of_lt (hw π)]
      have hx : ((X u + ((v * ((X l).val : ℤ) : ℤ) : ZMod (q u))).val : ℤ) =
          (((X u).val : ℤ) + v * (X l).val) % q u := by
        have h5 : X u + ((v * ((X l).val : ℤ) : ℤ) : ZMod (q u)) =
            (((((X u).val : ℤ) + v * (X l).val : ℤ)) : ZMod (q u)) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
        rw [h5, ZMod.val_intCast]
      have h_mem_1210 : e.evaluate_linear_data v X π = (((X u).val : ℤ) + v * (X l).val) / q u := rfl
      have key : ((((X u + ((v * ((X l).val : ℤ) : ℤ) : ZMod (q u))).val : ℕ) : ZMod (Q₀ u))) +
          (((q u : ℤ) * e.evaluate_linear_data v X π : ℤ) : ZMod (Q₀ u)) = ((((X u).val : ℤ) + v * (X l).val : ℤ) : ZMod (Q₀ u)) := by
        rw [← Int.cast_natCast, hx, h_mem_1210, ← Int.cast_add, Int.emod_add_mul_ediv]
      rw [hl, add_assoc (b u + _), key]
      push_cast
      ring
    · simp only [endpoint_order_condition.finite_polynomial_system_estimate, Equiv.coe_fn_mk, endpoint_order_condition.translate_box, translate_box_1, box_coordinate_shift, combine_residue_families_1,
        Equiv.symm_apply_apply]
      simp
  · simp only [endpoint_order_condition.finite_polynomial_system_estimate, Equiv.coe_fn_mk, endpoint_order_condition.translate_box, translate_box_1, box_coordinate_shift, combine_residue_families_1,
      Equiv.symm_apply_apply]
    simp

omit [Fintype Pl] [DecidableEq Pl] in
theorem card_residue_carry_le_sq (Q q : ℕ) [NeZero Q] [NeZero q] :
    Fintype.card {x : ZMod Q × ZMod q // Q ≤ x.1.val + x.2.val} ≤ q * q := by
  have h := Fintype.card_le_of_injective
    (fun x : {x : ZMod Q × ZMod q // Q ≤ x.1.val + x.2.val} =>
      ((x.1.2, ⟨x.1.1.val + x.1.2.val - Q, by
        have h1 := ZMod.val_lt x.1.1
        have h2 := ZMod.val_lt x.1.2
        have h3 := x.2
        omega⟩) : ZMod q × Fin q)) (by
      rintro ⟨⟨a, y⟩, ha⟩ ⟨⟨a', y'⟩, ha'⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      have : a.val = a'.val := by simp only at ha ha'; omega
      have : a = a' := ZMod.val_injective _ this
      subst this
      rfl)
  simpa [Fintype.card_prod, ZMod.card] using h

variable {σ' : Type} [Fintype σ'] [DecidableEq σ']

theorem card_carry_pairs_le {Q₀ q : σ' → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (q α)] (α : σ') :
    ((Finset.univ.filter fun p : Box Q₀ × Box q => Q₀ α ≤ (p.1 α).val + (p.2 α).val).card : ℝ) ≤
      (q α : ℝ) / Q₀ α * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by
  let E : Box Q₀ × Box q ≃ (ZMod (Q₀ α) × ZMod (q α)) ×
      ((∀ j : {j // j ≠ α}, ZMod (Q₀ j)) × (∀ j : {j // j ≠ α}, ZMod (q j))) :=
    (Equiv.prodCongr (Equiv.piSplitAt α _) (Equiv.piSplitAt α _)).trans (Equiv.prodProdProdComm _ _ _ _)
  have hc : (Finset.univ.filter fun p : Box Q₀ × Box q => Q₀ α ≤ (p.1 α).val + (p.2 α).val).card =
      Fintype.card {x : ZMod (Q₀ α) × ZMod (q α) // Q₀ α ≤ x.1.val + x.2.val} *
        Fintype.card ((∀ j : {j // j ≠ α}, ZMod (Q₀ j)) × (∀ j : {j // j ≠ α}, ZMod (q j))) := by
    rw [← Fintype.card_subtype, ← Fintype.card_prod]
    refine Fintype.card_congr ((E.subtypeEquiv ?_).trans (Equiv.prodSubtypeFstEquivSubtypeProd))
    intro p
    rfl
  have hΓ : Fintype.card (Box Q₀) = Q₀ α * Fintype.card (∀ j : {j // j ≠ α}, ZMod (Q₀ j)) := by
    rw [Fintype.card_congr (Equiv.piSplitAt α _), Fintype.card_prod, ZMod.card]
  have hΔ : Fintype.card (Box q) = q α * Fintype.card (∀ j : {j // j ≠ α}, ZMod (q j)) := by
    rw [Fintype.card_congr (Equiv.piSplitAt α _), Fintype.card_prod, ZMod.card]
  have hw := card_residue_carry_le_sq (Q₀ α) (q α)
  rw [hc, hΓ, hΔ, Fintype.card_prod]
  have hQ : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hw' : (Fintype.card {x : ZMod (Q₀ α) × ZMod (q α) // Q₀ α ≤ x.1.val + x.2.val} : ℝ) ≤ q α * q α := by
    exact_mod_cast hw
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ hQ]
  have h0 : (0 : ℝ) ≤ Fintype.card (∀ j : {j // j ≠ α}, ZMod (Q₀ j)) * Fintype.card (∀ j : {j // j ≠ α}, ZMod (q j)) := by
    positivity
  calc (Fintype.card {x : ZMod (Q₀ α) × ZMod (q α) // Q₀ α ≤ x.1.val + x.2.val} : ℝ) *
        ((Fintype.card (∀ j : {j // j ≠ α}, ZMod (Q₀ j)) : ℝ) * Fintype.card (∀ j : {j // j ≠ α}, ZMod (q j))) *
        Q₀ α ≤ (q α * q α) *
        ((Fintype.card (∀ j : {j // j ≠ α}, ZMod (Q₀ j)) : ℝ) * Fintype.card (∀ j : {j // j ≠ α}, ZMod (q j))) *
        Q₀ α := by gcongr
    _ = _ := by ring

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ModularCounting

import P.TendstoOfFlatValuationTransfer_M36406

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def weighted_extension_bound (φ : AbsoluteValueExtensionPoint L t → ℝ) (r : ℝ) : Prop := Isn_100 φ ∧ mul_volume_ball_le_lintegral_of_circle_average φ = r

namespace weighted_extension_bound

variable (h : ValuationActionHypotheses L t) {φ ψ : AbsoluteValueExtensionPoint L t → ℝ} {r r' : ℝ}
include h

theorem exists_bounded_local_ideal_expansion : weighted_extension_bound (fun _ : AbsoluteValueExtensionPoint L t => 0) 0 := ⟨nonsingular_zero_1, h.valuation_extension_condition_77.exists_bounded_local_ideal_expansion⟩

theorem add (a : weighted_extension_bound φ r) (a' : weighted_extension_bound ψ r') : weighted_extension_bound (fun b => φ b + ψ b) (r + r') :=
  ⟨h.map₂ (· + ·) _ _ (by simp) a.1 a'.1, (h.valuation_extension_condition_77.add _ _ a.1 a'.1).trans (by rw [a.2, a'.2])⟩

theorem expansion_const_mul (c : ℝ) (a : weighted_extension_bound φ r) : weighted_extension_bound (fun b => c * φ b) (c * r) :=
  ⟨h.map₂ (fun x _ => c * x) _ _ (by simp) a.1 a.1, (h.valuation_extension_condition_77.smul c _ a.1).trans (by rw [a.2])⟩

theorem group_condition_mul_right (c : ℝ) (a : weighted_extension_bound φ r) : weighted_extension_bound (fun b => φ b * c) (r * c) := by
  simpa only [mul_comm] using a.expansion_const_mul h c

theorem exi_106 (a : weighted_extension_bound φ r) : weighted_extension_bound (fun b => -φ b) (-r) := by simpa using a.expansion_const_mul h (-1)

theorem fg_adjoin_and_is_transcendence_basis (a : weighted_extension_bound φ r) (a' : weighted_extension_bound ψ r') : weighted_extension_bound (fun b => φ b - ψ b) (r - r') := by
  simpa only [sub_eq_add_neg] using a.add h (a'.exi_106 h)

theorem pol_100 {J : Type} (s : Finset J) {φ : J → AbsoluteValueExtensionPoint L t → ℝ} {r : J → ℝ} (a : ∀ j ∈ s, weighted_extension_bound (φ j) (r j)) :
    weighted_extension_bound (fun b => ∑ j ∈ s, φ j b) (∑ j ∈ s, r j) := by
  induction s using Finset.induction_on with
  | empty => simpa using exists_bounded_local_ideal_expansion h
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (a j (Finset.mem_insert_self _ _)).add h (ih fun i hi => a i (Finset.mem_insert_of_mem hi))

theorem le (a : weighted_extension_bound φ r) (a' : weighted_extension_bound ψ r') (hle : ∀ b, φ b ≤ ψ b) : r ≤ r' :=
  a.2 ▸ a'.2 ▸ h.valuation_extension_condition_77.mono h.both a.1 a'.1 hle

end weighted_extension_bound

variable {F ι : Type} [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] [Fintype ι] {s : ι → F}

theorem affine_height_estimate (hF : Inv_100) (ht : TrivialPolynomialReduction L t) (hs : s ≠ 0) (x : Place_1 Ω F) :
    weighted_extension_bound (fun b : AbsoluteValueExtensionPoint L t => eta_100 (exists_column_choice_for_det_product s x b.1)) (-affineHeight_1 L s t x) :=
  ⟨((hF L Ω F t ht ι s hs).1 x).2.2.2.2.1, by simp [affineHeight_1]⟩

theorem polynomial_size_valuation_family (k : NormalLevelSubgroup) (hN : derivation_iterate_bound) (ht : TrivialPolynomialReduction L t) (hs : s ≠ 0) {σ : F} (h0 : σ ≠ 0)
    (hσ : σ ∈ galois_double_theta_translate Ω (exists_linear_derivation_matrix Ω s)) :
    weighted_extension_bound (fun b : AbsoluteValueExtensionPoint L t => eta_100 (valuation_at_level s 1 b.1 σ)) (bivariate_polynomial_size (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s 1 b.1) σ) :=
  ⟨((k.valuation_group_data.degree L Ω t ht F F F).line _ _ σ (hN L Ω F t ht ι s hs 1) (by simpa using hσ) h0).1, rfl⟩

end w_arith.ValuedFieldExtensions_5.Inter

module
public import P.AbsoluteValueExtensionLaws_M72557
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.adapted_basis_valuation_height_bound
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

variable {τ K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

private theorem valuation_of_mem_not_mem_sq {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem val_one_3 : z.val 1 = 1 := by rw [valuation_of_mem_not_mem_sq z (one_mem _)]; exact map_one z.φ

private theorem point_val_zero_1 : z.val 0 = 0 := by rw [valuation_of_mem_not_mem_sq z (zero_mem _)]; exact map_zero z.φ

theorem mem_of_algebraic_size {e g : ℕ} {y : τ → K} (hz : point_complexity_bound e y z) (hg : g ≤ e) {c : K} (hc : Alg_102 g y c) :
    c ∈ z.A := by
  obtain ⟨H, hH, ⟨hd, hs⟩, wed_100⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, wed_100⟩

theorem has_value_at_add {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [valuation_of_mem_not_mem_sq z ha, valuation_of_mem_not_mem_sq z hc, valuation_of_mem_not_mem_sq z (add_mem ha hc), ← map_add]; rfl

theorem residue_congr_mul {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [valuation_of_mem_not_mem_sq z ha, valuation_of_mem_not_mem_sq z hc, valuation_of_mem_not_mem_sq z (mul_mem ha hc), ← map_mul]; rfl

theorem valuation_bound_of_curve_expansion {a : K} (ha : a ∈ z.A) (m : ℕ) : z.val (a ^ m) = z.val a ^ m := by
  rw [valuation_of_mem_not_mem_sq z ha, valuation_of_mem_not_mem_sq z (pow_mem ha m), ← map_pow]; rfl

theorem map_inv_of_mem {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← residue_congr_mul z ha ha', mul_inv_cancel₀ h0, val_one_3]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem place_aeval {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (z.val ∘ ξ) p := by
  let h_mem_1825 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_mem_1825 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_mem_1825 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_mem_1825 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_mem_1825) = z.val ∘ ξ := funext fun i => (valuation_of_mem_not_mem_sq z (hξ i)).symm
  rw [valuation_of_mem_not_mem_sq z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem specialises_valuation {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) : Specialises_1 ξ (z.val ∘ ξ) := by
  intro f hf
  rw [← place_aeval z hξ f, hf, point_val_zero_1]

end w_arith.MonotoneChainCompleteness.adapted_basis_valuation_height_bound

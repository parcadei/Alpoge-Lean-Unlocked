import P.PolynomialSizeBounds_M30886

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses
  w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.is_adapted_family (specialize CompatiblePolynomialPresentation IndependentTriple pol_104)
open w_arith.V.EffectiveForm_1 (Bounded_1 quot_of_size_height_bound)
open AbcStatement_1 (ht)
open Fintype (card)

private theorem eval_nested_eq_aeval_sum_elim {γ ι F : Type} [Field F] (c : γ → F) (t : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_nested_mv_polynomial c t P = aeval (Sum.elim c t) P := by
  simp [eval_nested_mv_polynomial, aeval_def, algebraMap_int_eq]

private theorem height_bound_of_coefficients {γ ι : Type} [Fintype γ] [Fintype ι] {G : ℕ → ℕ}
    (quot : quot_of_size_height_bound G) {g : ℕ}
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F)
    (t : ι → F)
    (blo_104 : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J) (hct : ∀ l, ht (t l) ≤ g * J)
    {P D : MvPolynomial (γ ⊕ ι) ℤ}
    (hP : Bounded_1 g P) (h_loc_20842 : Bounded_1 g D) (hD : eval_nested_mv_polynomial c t D ≠ 0) :
    ht (eval_nested_mv_polynomial c t P / eval_nested_mv_polynomial c t D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  have hq : w_arith.V.EffectiveForm_1.Quo_100 g (Sum.elim c t) (eval_nested_mv_polynomial c t P / eval_nested_mv_polynomial c t D) := by
    refine ⟨P, D, hP, h_loc_20842, ?_, ?_⟩
    · rwa [← eval_nested_eq_aeval_sum_elim]
    · rw [← eval_nested_eq_aeval_sum_elim, ← eval_nested_eq_aeval_sum_elim, mul_div_cancel₀ _ hD]
  have h := quot g F (γ ⊕ ι) (Sum.elim c t) _ hq
  have h_loc_16021 : (0 : ℝ) ≤ J := zero_le_one.trans blo_104
  have hsum : ∑ l, ht (Sum.elim c t l) ≤ (g : ℝ) * J + g * (g * J) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ a, ht (c a) ≤ (g : ℝ) * J := by
      calc ∑ a, ht (c a) ≤ ∑ _a : γ, J := Finset.sum_le_sum fun a _ => hc a
        _ = (card γ : ℝ) * J := by simp
        _ ≤ (g : ℝ) * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) h_loc_16021
    have h2 : ∑ l, ht (t l) ≤ (g : ℝ) * (g * J) := by
      calc ∑ l, ht (t l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hct l
        _ = (card ι : ℝ) * (g * J) := by simp
        _ ≤ (g : ℝ) * (g * J) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (mul_nonneg (Nat.cast_nonneg _) h_loc_16021)
    linarith
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (eval_nested_mv_polynomial c t P / eval_nested_mv_polynomial c t D) ≤ G g * (1 + ∑ l, ht (Sum.elim c t l)) := h
    _ ≤ G g * (((g : ℝ) * g + g + 1) * J) := by
      refine mul_le_mul_of_nonneg_left ?_ hG
      nlinarith
    _ = (G g * (g * g + g + 1) : ℕ) * J := by push_cast; ring
theorem number_field_coefficient_estimate_1 {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] (𝒜 : Int_103 γ ι ζ φ μ κ)
    {G : ℕ → ℕ}
    (quot : quot_of_size_height_bound G) {g : ℕ} (hsize : 𝒜.Pol_100 g) (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type)
        [Field F]
    [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (blo_104 : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J)
    (hct : ∀ l, ht (t l) ≤ g * J) (hD : eval_nested_mv_polynomial c t 𝒜.D ≠ 0) :
    (∀ j f i, ht (eval_nested_mv_polynomial c t (𝒜.z j f i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J) ∧
      ∀ j f, ht (eval_nested_mv_polynomial c t (𝒜.β j f) / eval_nested_mv_polynomial c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  obtain ⟨h_loc_20842, hz, hβ, -⟩ := hsize
  exact ⟨fun j f i => height_bound_of_coefficients quot hγ hι F J c t blo_104 hc hct (hz j f i) h_loc_20842 hD,
    fun j f => height_bound_of_coefficients quot hγ hι F J c t blo_104 hc hct (hβ j f) h_loc_20842 hD⟩

end w_arith.FixedDegree_1

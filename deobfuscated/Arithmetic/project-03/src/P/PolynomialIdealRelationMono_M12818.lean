module
public import P.ModelLiftingPrinciples_M00923
public import P.PolynomialSystemLocalHeightEstimate_M56052

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.V.EffectiveForm_1
open w_arith.translated_modular_norm (number_field_log_bound)

def place_selection_height_lt_div (G : ℕ → ℕ) : Prop :=
  Num_100 G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, Bounded_1 s q) → polynomial_ideal_relation (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), number_field_log_bound F ≤ J / G s →
        vanishes_on_ideal_1 (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        place_selection_height (fun f => t (β f)) a b < J / s

theorem polynomial_ideal_relation_mono {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι} {k k' : ℕ}
    (hk : k ≤ k') (h : polynomial_ideal_relation I z β k) : polynomial_ideal_relation I z β k' := by
  intro p _ hp x₀ h₀ h₁
  obtain ⟨R, hR, h₂⟩ := h p (hk.trans_lt hp) x₀ h₀ h₁
  exact ⟨R, fun f => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 (hR f) a ha).trans (Nat.cast_le.2 hk), h₂⟩

theorem polynomial_bound_of_window_extension (exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws) {G G' : ℕ → ℕ} (hG : Lift G G') (hG' : Num_100 G')
    (h : polynomial_system_local_height_estimate G) : place_selection_height_lt_div G' := by
  refine ⟨hG', ?_⟩
  intro ι ζ φ _ _ _ S z β s hs h1 h2 h3 hS hf F _ _ hd J t a b hD exc_101 hz hβ h_ne_zero_1056 hfin hinf
  have ten_101 : 3 * s ≤ G s := by
    have h4 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.1.2 s
    nlinarith
  have hle : G (3 * s) ≤ G' s :=
    (hG.1.1 ten_101).trans (((exists_bihomogeneous_coordinates G hG.1).2.2.2.1 2 99 s s (by norm_num) le_rfl).trans (hG.2 s))
  have h_loc_46 : (G (3 * s) : ℝ) ≤ G' s := Nat.cast_le.2 hle
  have hpos : (0 : ℝ) < G' s := Nat.cast_pos.2 ((Nat.zero_le s).trans_lt ((exists_bihomogeneous_coordinates G' hG').1 s))
  have h_le_8600 : 1 ≤ number_field_log_bound F := by
    have h5 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h5
    unfold number_field_log_bound
    linarith
  have hq : 0 < J / G' s := by linarith
  have blo_104 : 0 < J := (div_pos_iff_of_pos_right hpos).1 hq
  have h_lt_54 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have scale : ∀ x : ℝ, x ≤ J / G' s → (G (3 * s) : ℝ) * x ≤ J := fun x hx =>
    calc (G (3 * s) : ℝ) * x ≤ G (3 * s) * (J / G' s) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      _ ≤ G' s * (J / G' s) := mul_le_mul_of_nonneg_right h_loc_46 hq.le
      _ = J := mul_div_cancel₀ J hpos.ne'
  have up : ∀ x : ℝ, x ≤ s * J → x ≤ ((3 * s : ℕ) : ℝ) * J := fun x hx => by
    push_cast
    nlinarith [mul_pos h_lt_54 blo_104]
  have key := h ι ζ φ S z β (3 * s) (by omega)
    (fun q hq => ⟨(hS q hq).1.trans (by omega), (hS q hq).2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩)
    (polynomial_ideal_relation_mono (by omega) hf) F (by omega) J t a b (scale _ hD) (fun q hq => exc_101 q (Ideal.subset_span hq))
    (fun f i => up _ (hz f i)) (fun f => ⟨h_ne_zero_1056 f, up _ (hβ f)⟩) hfin fun v i => scale _ (by
      rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]
        exact hq.le
      · exact (Real.log_le_iff_le_exp h0).2 (hinf v i))
  rw [lt_div_iff₀ h_lt_54]
  push_cast at key
  nlinarith

theorem place_selection_height_lt_div.scalar_extension_of_polynomial_bound {G : ℕ → ℕ} (h : place_selection_height_lt_div G) : w_arith.scalar_extension_condition_1.polynomial_system_local_height_estimate G := h

theorem polynomial_bound_of_iterated_jump_1 (s : ModelLiftingPrinciples) {G : ℕ → ℕ} (hG : Num_100 G) (curve_equation_bounds : faltings_coset_bound_1 G) :
    place_selection_height_lt_div (jump_1^[8] G) :=
  polynomial_bound_of_window_extension s.exists_bihomogeneous_coordinates (lift_iterated_jump s.exists_bihomogeneous_coordinates hG 7 0).2 (lift_iterated_jump s.exists_bihomogeneous_coordinates hG 8 0).2.1
    (arithmetic_bound_of_evaluation_bounds s hG curve_equation_bounds)

end w_arith.scalar_extension_condition_1.EffectiveForm_1

module
public import P.AbsoluteValueExtensionLaws_M72557

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.height_bound_of_extension
open AbcStatement_1 NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1

private theorem effective_form_bound_mono {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hgh : g ≤ h) (hP : Bounded_1 g P) :
    Bounded_1 h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : Alg_102 g y x) : Alg_102 h y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono hgh hb, hz⟩

theorem invariant_siegel_family_mono_2 (E : FinitelyIndexedField) {ι : Type} [Fintype ι] {w : ι → E.K} {g h : ℕ} (hgh : g ≤ h) (hw : E.Inv_100 g w) :
    E.Inv_100 h w :=
  ⟨hw.1.trans hgh, hw.2.1.trans hgh, fun l => alg_111 hgh (hw.2.2 l)⟩

theorem point_complexity_antitone {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : FieldValuedPoint K F} {e e' : ℕ} (hee : e' ≤ e)
    (hz : point_complexity_bound e y z) : point_complexity_bound e' y z :=
  fun f hf => hz f (alg_111 hee hf)

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) hij
  rw [Function.iterate_succ_apply']
  exact prime_power_window_bounds_1 hG _

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {n : ℕ} (hn : 1 ≤ n) :
    Alg_102 n y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hn
  · simp [MvPolynomial.support_X, MvPolynomial.coeff_X, Nat.one_le_two_pow]

theorem factorial_scaling_siegel_invariant {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.integral_subfield_condition_1 G) (E : FinitelyIndexedField) (g : ℕ) {α : Type}
    [Fintype α] (a : α → E.K) (ha : E.Inv_100 g a) (c : ℚ) (hc : c = g.factorial ∨ c = (g.factorial : ℚ)⁻¹) :
    E.Inv_100 (G^[4] g) (fun i => a i * c) ∧ Alg_102 (G^[4] g) E.y (c : E.K) := by
  have hle : ∀ n, g ≤ G^[n] g := fun n => maj_100 hG (Nat.zero_le n) g
  have h_le_5527 : g.factorial ≤ G g :=
    calc g.factorial ≤ g ^ g := Nat.factorial_le_pow g
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have continuous_matrix_eq : 1 ≤ G g := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 g)
  obtain ⟨k, hk⟩ : ∃ k : E.K, k = ((g.factorial : ℤ) : E.K) := ⟨_, rfl⟩
  have valuation_condition_of_analytic_hypotheses : Alg_102 (G^[2] g) E.y k := by
    rw [hk]
    exact (hL E (G g) 0 0 (zero_alg_of_size E.y continuous_matrix_eq) (zero_alg_of_size E.y continuous_matrix_eq)).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact h_le_5527.trans Nat.lt_two_pow_self.le)
  have hai : ∀ n i, Alg_102 (G^[n] g) E.y (a i) := fun n i => alg_111 (hle n) (ha.2.2 i)
  have h_loc_15953 : Alg_102 (G^[3] g) E.y k⁻¹ := (hL E (G^[2] g) k k valuation_condition_of_analytic_hypotheses valuation_condition_of_analytic_hypotheses).2.2.2.1
  have hcard : Fintype.card E.τ ≤ G^[4] g ∧ Fintype.card α ≤ G^[4] g :=
    ⟨ha.1.trans (hle 4), ha.2.1.trans (hle 4)⟩
  rcases hc with rfl | rfl
  · have h_loc_24255 : (((g.factorial : ℚ)) : E.K) = k := by simp [hk]
    simp only [h_loc_24255]
    have neg_three_quarters_lt_im : G^[3] g ≤ G^[4] g := maj_100           hG (by norm_num) g
    have h_loc_19667 : G^[2] g ≤ G^[4] g := maj_100           hG (by norm_num) g
    exact ⟨⟨hcard.1, hcard.2, fun i => alg_111            neg_three_quarters_lt_im
      ((hL E (G^[2] g) (a i) k (hai 2 i) valuation_condition_of_analytic_hypotheses).2.1 : Alg_102 (G^[3] g) E.y (a i * k))⟩, alg_111 h_loc_19667 valuation_condition_of_analytic_hypotheses⟩
  · have h_loc_24255 : (((g.factorial : ℚ)⁻¹ : ℚ) : E.K) = k⁻¹ := by simp [hk]
    simp only [h_loc_24255]
    exact ⟨⟨hcard.1, hcard.2, fun i => (hL E (G^[3] g) (a i) k⁻¹  (hai 3 i) h_loc_15953).2.1⟩,
      alg_111 (maj_100 hG (i := 3) (j := 4)                       (by norm_num) g) h_loc_15953⟩

end w_arith.MonotoneChainCompleteness.height_bound_of_extension

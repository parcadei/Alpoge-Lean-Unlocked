module
public import P.IsComputable_M56867

public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1

open AbcStatement_1 NumberField Height Module w_arith.V.EffectiveForm_1 MvPolynomial

namespace computable_family_condition

theorem effective_form_bound_mono {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptional_mono_1 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, effective_form_bound_mono h hb, hz⟩

theorem quot_of_size_mono {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, eva_108, heq⟩ := hx
  exact ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, eva_108, heq⟩

theorem pair_bound_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : height_index_condition g P T) : height_index_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => exceptional_mono_1 h (hP.2.2.1 b), fun j => effective_form_bound_mono h (hP.2.2.2 j)⟩

theorem invariant_height_bound_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : w_arith.V.AffineRatioCover.SeparatingFormFamily P m k f} (h𝒞 : invariant_family_height_bound g 𝒞) : invariant_family_height_bound g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨effective_form_bound_mono h (h𝒞.2.1 t).1, effective_form_bound_mono h (h𝒞.2.1 t).2⟩,
    fun t i a => effective_form_bound_mono h (h𝒞.2.2.1 t i a), fun t a l i => quot_of_size_mono h (h𝒞.2.2.2 t a l i)⟩

theorem linear_bound_of_coupled_inequalities {X Y A t ε m B E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (h_le_1032 : 2 * A * ε ≤ 1)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (h1 : X ≤ A * (1 + Y)) (h2 : Y ≤ m * t + ε * X + B) (hE : 2 * A * m ≤ E)
    (hC : 2 * A * (1 + B) ≤ C) : X ≤ E * t + C := by
  have h_loc_1940 : 0 ≤ E := le_trans (by positivity) hE
  have analytic_geometry : 0 ≤ C := le_trans (by positivity) hC
  rcases lt_or_ge X 0 with hX | hX
  · have : 0 ≤ E * t := mul_nonneg h_loc_1940 ht
    linarith
  have h3 : A * Y ≤ A * (m * t) + (A * ε) * X + A * B := by nlinarith
  have h4 : (2 * A * ε) * X ≤ X := by nlinarith
  have h5 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem pair_height_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.projective_height_1 y := by
  unfold Pair.projective_height_1
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

end computable_family_condition

open computable_family_condition in
theorem family_computability : computable_family_condition := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  set d := finrank ℚ F
  set c := g + d
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  have combine_polynomial_atlases : c ≤ G c := hG.le_iterate_of_growth 1 c
  have mem_bot_of_is_algebraic : G g ≤ G c := hG.1 (by omega)
  have continuous_matrix_eq : G g ≤ G^[1] c := mem_bot_of_is_algebraic
  have h_loc_16025 : 2 * G c ≤ G^[2] c := hG.mat_101 (i := 1) (by have := hG.add_two_le_majorant_1 c; simp; omega) le_rfl
  have h_le_6157 : G (2 * G c) ≤ G^[3] c := hG.apply_le_iterate_succ h_loc_16025
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (exceptional_mono_1 (hL.le continuous_matrix_eq (by norm_num)) hE)
  rcases hV (2 * G c) P T m 0 (P.n + 1) f 𝒞 p q (pair_bound_mono (by omega) hP)
      (invariant_height_bound_mono (by omega) h𝒞) (fun i => effective_form_bound_mono (by omega) (hpq i).1) (fun i => (hpq i).2)
      F (by omega) y hy with hE | hV1
  · exact Or.inl (exceptional_mono_1 (hL.le h_le_6157 (by norm_num)) hE)
  right
  have hd : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := hG.add_two_le_majorant_1 g; exact_mod_cast (show 0 < G g by omega)
  simp only [Nat.cast_zero, zero_add] at hV1
  refine linear_bound_of_coupled_inequalities hA (by have := pair_height_nonneg P y; have := log_abs_discr_nonneg_2 F; positivity)
    ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ hV1 ?_ ?_
  · rw [mul_one_div, div_le_one (by positivity)]
    have : (G g : ℝ) ≤ G c := by exact_mod_cast mem_bot_of_is_algebraic
    push_cast
    linarith
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((d : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / d) * d := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h2 : 2 * G g ≤ G^[2] g := hG.mat_101 (i := 1) (by have := hG.add_two_le_majorant_1 g; simp; omega) le_rfl
    have par_101 : m ≤ G^[2] g := by have := hG.le_iterate_of_growth 2 g; omega
    have h3 : 2 * G g * m ≤ G' g := hL.le (hG.mat_101 h2 par_101) (by norm_num)
    exact_mod_cast h3
  · have h4 : 1 + G (2 * G c) ≤ G^[4] c := hG.lev_100 (hG.up (show 1 ≤ G^[3] c by
      have := hG.le_iterate_of_growth 3 c; have := hG.add_two_le_majorant_1 c; have := hG.iterate_le_size_add_mul (i := 1) (j := 3) (b := c) (by norm_num) le_rfl; simp at *; omega) le_rfl) h_le_6157
    have h5 : 2 * G g ≤ G^[5] c := hG.mat_101 (hG.up (show 2 ≤ G^[1] c by have := hG.add_two_le_majorant_1 c; simp; omega)
      (by norm_num)) (hG.up continuous_matrix_eq (by norm_num))
    have abv_100 : 2 * G g * (1 + G (2 * G c)) ≤ G' c := hL.le (hG.mat_101 h5 (hG.up h4 (by norm_num))) (by norm_num)
    exact_mod_cast abv_100

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1

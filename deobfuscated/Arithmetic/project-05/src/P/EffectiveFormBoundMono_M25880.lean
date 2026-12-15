module
public import P.StableLiftOfPrimePowerWindow_M96912

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Lang_1
open AbcStatement_1 NumberField Height MvPolynomial Module

private theorem effective_form_bound_mono {σ : Type} {P : MvPolynomial σ ℤ} {a b : ℕ} (h : Bounded_1 a P)
    (hab : a ≤ b) : Bounded_1 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {t : σ → F} {a b : ℕ}
    (h : Exceptional_1 a t) (hab : a ≤ b) : Exceptional_1 b t :=
  let ⟨H, hH, hb, ht⟩ := h
  ⟨H, hH, effective_form_bound_mono hb hab, ht⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {a b : ℕ}
    (h : Quo_100 a w x) (hab : a ≤ b) : Quo_100 b w x :=
  let ⟨u, v, hu, wed_100, eva_108, he⟩ := h
  ⟨u, v, effective_form_bound_mono hu hab, effective_form_bound_mono wed_100 hab, eva_108, he⟩

private theorem pair_bound_mono {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {a b : ℕ}
    (h : height_index_condition a P T) (hab : a ≤ b) : height_index_condition b P T :=
  ⟨h.1.trans hab, h.2.1, fun i => exceptional_mono_1 (h.2.2.1 i) hab,
    fun j => effective_form_bound_mono (h.2.2.2 j) hab⟩

private theorem invariant_height_bound_mono {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : AffineRatioCover.SeparatingFormFamily P m k f} {a b : ℕ} (h : invariant_family_height_bound a 𝒞) (hab : a ≤ b) : invariant_family_height_bound b 𝒞 :=
  ⟨h.1.trans hab, fun t => ⟨effective_form_bound_mono (h.2.1 t).1 hab, effective_form_bound_mono (h.2.1 t).2 hab⟩,
    fun t i c => effective_form_bound_mono (h.2.2.1 t i c) hab,
    fun t c l i => quot_of_size_mono (h.2.2.2 t c l i) hab⟩

private theorem pair_height_nonneg (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.projective_height_1 y := by
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_)
    (Nat.cast_nonneg _)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem uniform_exponent_degree_bounds_of_lift : number_field_extension_condition_29 := by
  intro G G' hGG' hS hV g P T m f 𝒞 hP h𝒞 hf hq F _ _ y hy
  have hG := hGG'.1
  obtain ⟨p, q, hp, hH⟩ := hS g P T f hP hf hq
  have hgg : g ≤ 2 * G g + g := Nat.le_add_left g _
  have hV' := hV (2 * G g + g) P T m 0 (P.n + 1) f 𝒞 p q (pair_bound_mono hP hgg)
    (invariant_height_bound_mono h𝒞 hgg) (fun i => effective_form_bound_mono (hp i).1 (by omega)) (fun i => (hp i).2)
    F y hy
  have h2 : G g + G g ≤ G^[2] g := hG.lev_100 (i := 1) le_rfl le_rfl
  have h3 : 2 * G g + g ≤ G^[3] g := by
    rw [two_mul]; exact hG.lev_100 h2 (hG.le_iterate_of_growth 2 g)
  rcases hH F y hy with hE | h_loc_2874
  · exact Or.inl (exceptional_mono_1 hE (hGG'.le (i := 1) le_rfl (by norm_num)))
  rcases hV' with hE | h_arg_10119
  · exact Or.inl (exceptional_mono_1 hE (hGG'.le (hG.apply_le_iterate_succ h3) (by norm_num)))
  right
  set d := finrank ℚ F
  set b := g + d
  have hm : m ≤ G^[2] g := hG.up ((h𝒞.1.trans' (by omega)).trans (hG.le_iterate_of_growth 0 g)) (by norm_num)
  have hA : 2 * G g * m ≤ G' g := hGG'.le (hG.mat_101 (by omega) hm) (by norm_num)
  have hb2 : G g + G g ≤ G^[2] b := h2.trans (hG.iterate_le_size_add_mul le_rfl (by omega))
  have hR : G (2 * G g + g + d) ≤ G^[4] b := by
    refine hG.apply_le_iterate_succ ?_
    rw [two_mul, add_assoc]; exact hG.lev_100 hb2 (hG.le_iterate_of_growth 2 b)
  have hB : 2 * G g + 2 * G g * G (2 * G g + g + d) ≤ G' b := by
    have h4 : 2 * G g ≤ G^[4] b := hG.up (i := 2) (by omega) (by norm_num)
    have := hG.lev_100 (hG.up h4 (by norm_num : 4 ≤ 5)) (hG.mat_101 h4 hR)
    exact hGG'.le this (by norm_num)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have htc := pair_height_nonneg P y
  have hA' : (2 * G g * m : ℝ) ≤ G' g := by exact_mod_cast hA
  have hB' : (2 * G g + 2 * G g * G (2 * G g + g + d) : ℝ) ≤ G' b := by exact_mod_cast hB
  simp only [faltings_coset_bound, Nat.cast_zero, zero_add] at h_arg_10119 ⊢
  push_cast at h_arg_10119 ⊢
  set h := logHeight y / d
  set L := logHeight (fun i => aeval y (p i)) / d
  set R : ℝ := ↑(G (2 * G g + g + d))
  set D := 1 + Real.log |(discr F : ℝ)|
  have h0 : 0 ≤ h := div_nonneg (logHeight_nonneg _) hd.le
  have h_le_8420 : h ≤ G g * (1 + L) := by
    rw [div_le_iff₀ hd]
    calc logHeight y ≤ G g * (d + logHeight fun i => aeval y (p i)) := h_loc_2874
      _ = G g * (1 + L) * d := by simp only [L]; field_simp
  have hε : (G g : ℝ) * (1 / (2 * G g + g + 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_le_422 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hlo_118 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hl : h ≤ 2 * G g + 2 * G g * m * P.projective_height_1 y + 2 * G g * R * D := by
    nlinarith [mul_le_mul_of_nonneg_left h_arg_10119 h_le_422, mul_le_mul_of_nonneg_right hε h0]
  nlinarith [mul_le_mul_of_nonneg_right hA' htc,
    mul_le_mul_of_nonneg_right hB' (by linarith : (0 : ℝ) ≤ D),
    mul_nonneg h_le_422 (by linarith : (0 : ℝ) ≤ D - 1)]

end w_arith.V.EffectiveForm_1.Lang_1

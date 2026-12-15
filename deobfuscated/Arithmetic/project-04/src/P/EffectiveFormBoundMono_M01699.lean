module

public import P.NumberFieldExtensionCondition_M94356

public section

namespace w_arith.V.Bounded_1.ExplicitInequalities_1

open AbcStatement_1 NumberField Height Module w_arith.V.EffectiveForm_1 MvPolynomial

private theorem effective_form_bound_mono {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono_1 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, effective_form_bound_mono h hb, hz⟩

private theorem quot_of_size_mono {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, eva_108, heq⟩ := hx
  exact ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, eva_108, heq⟩

private theorem pair_bound_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : height_index_condition g P T) : height_index_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => exceptional_mono_1 h (hP.2.2.1 b), fun j => effective_form_bound_mono h (hP.2.2.2 j)⟩

private theorem invariant_height_bound_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : AffineRatioCover.SeparatingFormFamily P m k f} (h𝒞 : invariant_family_height_bound g 𝒞) : invariant_family_height_bound g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨effective_form_bound_mono h (h𝒞.2.1 t).1, effective_form_bound_mono h (h𝒞.2.1 t).2⟩,
    fun t i a => effective_form_bound_mono h (h𝒞.2.2.1 t i a), fun t a l i => quot_of_size_mono h (h𝒞.2.2.2 t a l i)⟩

private theorem quadratic_le_self_power_1 (x : ℕ) : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  rw [h2]
  nlinarith

private theorem prime_power_window_sq {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x :=
  (quadratic_le_self_power_1 x).trans (hG.2 x)

private theorem three_mul_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : 3 * x ≤ G x := by
  have := prime_power_window_sq hG x
  nlinarith

private theorem iterate_mono_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hb : ∀ k, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((three_mul_le_prime_power_window hG _).trans' (by omega))
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb k)

private theorem iterate_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (iterate_mono_of_prime_power_window hL.1 hk b).trans (hL.2 b)

private theorem linear_bound_of_coupled_inequalities {X Y A t B L m E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (h1 : X ≤ A * (1 + Y)) (h2 : Y ≤ m * t + 1 / (2 * A) * X + B * (1 + L)) (hE : 2 * A * m ≤ E)
    (hC : 2 * A * (1 + B) ≤ C) : X ≤ E * t + C * (1 + L) := by
  have h3 : A * Y ≤ A * (m * t) + X / 2 + A * B * (1 + L) := by
    have := mul_le_mul_of_nonneg_left h2 hA.le
    have e : A * (m * t + 1 / (2 * A) * X + B * (1 + L)) = A * (m * t) + X / 2 + A * B * (1 + L) := by
      field_simp
    linarith
  have h4 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  have h5 : 2 * A * (1 + B) * (1 + L) ≤ C * (1 + L) := mul_le_mul_of_nonneg_right hC (by linarith)
  nlinarith

private theorem pair_height_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.projective_height_1 y := by
  unfold Pair.projective_height_1
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem uniform_exponent_degree_bounds_of_lift : number_field_extension_condition_29 := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  obtain ⟨g', hg'⟩ : ∃ g', g' + 1 = 2 * G g := ⟨2 * G g - 1, by have := prime_power_window_sq hG g; omega⟩
  have h_le_7478 : g ≤ G g := (three_mul_le_prime_power_window hG g).trans' (by omega)
  have h_le_8053 : G g ≤ g' := by have := prime_power_window_sq hG g; omega
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (exceptional_mono_1 (iterate_le_lift hL (k := 1) (by norm_num) g) hE)
  rcases hV g' P T m 0 (P.n + 1) f 𝒞 p q (pair_bound_mono (h_le_7478.trans h_le_8053) hP)
      (invariant_height_bound_mono (h_le_7478.trans h_le_8053) h𝒞) (fun i => effective_form_bound_mono h_le_8053 (hpq i).1) (fun i => (hpq i).2)
      F y hy with hE | hV1
  · refine Or.inl (exceptional_mono_1 ?_ hE)
    have h1 : g' ≤ G (G g) := by have := three_mul_le_prime_power_window hG (G g); omega
    exact (hG.1 h1).trans (iterate_le_lift hL (k := 3) (by norm_num) g)
  right
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := prime_power_window_sq hG g; exact_mod_cast (show 0 < G g by omega)
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G g : ℝ) := by exact_mod_cast hg'
  simp only [faltings_coset_bound, Nat.cast_zero, zero_add, hc] at hV1 ⊢
  refine linear_bound_of_coupled_inequalities hA (pair_height_nonneg P y) (log_abs_discr_nonneg_2 F) ?_ hV1 ?_ ?_
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h1 : 2 * G g * m ≤ G (G g) := by have := prime_power_window_sq hG (G g); nlinarith
    have h2 := iterate_le_lift     hL (k := 2) (by norm_num) g
    exact_mod_cast (show 2 * G g * m ≤ G' g from h1.trans h2)
  · set c := g + finrank ℚ F
    set x := G^[3] c
    have hx3 : x = G (G (G c)) := rfl
    have mem_bot_of_is_algebraic : G g ≤ G c := hG.1 (by omega)
    have hcx : c ≤ G c := (three_mul_le_prime_power_window hG c).trans' (by omega)
    have hB : G (g' + finrank ℚ F) ≤ x := by
      have : g' + finrank ℚ F ≤ G (G c) := by have := three_mul_le_prime_power_window hG (G c); omega
      exact hx3 ▸ hG.1 this
    have hx : 2 * G g * (1 + G (g' + finrank ℚ F)) ≤ G x := by
      have := prime_power_window_sq hG x
      have : G g ≤ x := by
        have := three_mul_le_prime_power_window hG (G c)
        have := three_mul_le_prime_power_window hG (G (G c))
        omega
      nlinarith
    have h5 : G x ≤ G' c := iterate_le_lift hL (k := 4) (by norm_num) c
    exact_mod_cast hx.trans h5

end w_arith.V.Bounded_1.ExplicitInequalities_1

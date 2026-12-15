module
public import P.Sized_M15158

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.weighted_order_bound

section Value
variable {G : ℕ → ℕ} {g₁ : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} (z : FieldValuedPoint K F)

private theorem point_val_of_mem {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem point_val_one : z.val 1 = 1 := by rw [point_val_of_mem z (one_mem _)]; exact map_one z.φ

private theorem point_val_zero : z.val 0 = 0 := by rw [point_val_of_mem z (zero_mem _)]; exact map_zero z.φ

private theorem point_val_mul_1 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [point_val_of_mem z ha, point_val_of_mem z hc, point_val_of_mem z (mul_mem ha hc), ← map_mul]; rfl

private theorem val_inv_1 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← point_val_mul_1 z ha ha', mul_inv_cancel₀ h0, point_val_one]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem specialization_aeval {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let h_mem_1825 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_mem_1825 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_mem_1825 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_mem_1825 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_mem_1825) = fun i => z.val (ξ i) := funext fun i => (point_val_of_mem z (hξ i)).symm
  rw [point_val_of_mem z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem mem_of_algebraic_size (hG : Num_100 G) (hz : point_complexity_bound (G g₁) y z) {c : K} (hc : Alg_102 g₁ y c) :
    c ∈ z.A := by
  have hg : g₁ ≤ G g₁ := by
    have h1 : g₁ < (g₁ + 2) ^ (g₁ + 2) :=
      lt_of_lt_of_le (by omega : g₁ < g₁ + 2) (Nat.le_self_pow (by omega) _)
    exact (h1.trans_le (hG.2 g₁)).le
  obtain ⟨H, hH, ⟨hd, hs⟩, wed_100⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, wed_100⟩

theorem specialization_mul_of_bounded_size (hG : Num_100 G) (hz : point_complexity_bound (G g₁) y z) {a c : K}
    (ha : Alg_102 g₁ y a) (hc : Alg_102 g₁ y c) : z.val (a * c) = z.val a * z.val c :=
  point_val_mul_1 z (mem_of_algebraic_size z hG hz ha) (mem_of_algebraic_size z hG hz hc)

theorem val_inv_and_ne_zero (hG : Num_100 G) (hz : point_complexity_bound (G g₁) y z) {c : K}
    (hc : Alg_102 g₁ y c) (hci : Alg_102 g₁ y c⁻¹) (h0 : c ≠ 0) :
    z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 :=
  val_inv_1 z (mem_of_algebraic_size z hG hz hc) (mem_of_algebraic_size z hG hz hci) h0

end Value

section MarkedSubalgebraFamily
variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_nat_cast_le_one_of_number_field (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  have h : ((n : 𝓞 F) : F) = n := by simp
  rw [← h, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one F w.maximalIdeal _

omit [NumberField F] in
private theorem infinite_place_nat_cast_1 (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

theorem finite_place_factor_eq_one (w : FinitePlace F) (S : ℝ) : etale_solution_of_coarsening w.1 S = 1 := by
  have h : IsNonarchimedean (w.1 : F → ℝ) := fun a b => FinitePlace.add_le w a b
  simp only [etale_solution_of_coarsening, h, ite_true]

omit [NumberField F] in
theorem infinite_place_factor_eq_self (w : InfinitePlace F) (S : ℝ) : etale_solution_of_coarsening w.1 S = S := by
  suffices hn : ¬ IsNonarchimedean (w.1 : F → ℝ) by simp only [etale_solution_of_coarsening, hn, ite_false]
  intro h
  have h1 := h 1 1
  have h2 : w.1 ((1 : F) + 1) = 2 := by
    have := infinite_place_nat_cast_1 w 2
    norm_num at this
    rw [one_add_one_eq_two]
    exact this
  rw [h2, map_one, max_self] at h1
  norm_num at h1

omit [NumberField F] in
theorem le_mul_of_place_bound (w : InfinitePlace F) {S R N : ℕ} (hS : S ≤ R) (hN : 0 < N)
    {a X : ℝ} (hX : 0 ≤ X) (h : w (N : F) * a ≤ etale_solution_of_coarsening w.1 S * X) : a ≤ R * X := by
  rw [infinite_place_factor_eq_self, infinite_place_nat_cast_1] at h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSR : (S : ℝ) * X ≤ R * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hX
  rcases le_or_gt 0 a with ha | ha
  · nlinarith
  · nlinarith

private theorem finite_place_factorial_le (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (h_le_7064 : N ≤ S) :
    w (S.factorial : F) ≤ w (N : F) := by
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hN h_le_7064
  rw [hq, Nat.cast_mul, map_mul]
  calc w (N : F) * w (q : F) ≤ w (N : F) * 1 :=
        mul_le_mul_of_nonneg_left (finite_place_nat_cast_le_one_of_number_field w q) (apply_nonneg _ _)
    _ = w (N : F) := mul_one _

theorem factorial_mul_le_of_place_bound (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (h_le_7064 : N ≤ S)
    {a X : ℝ} (ha : 0 ≤ a) (h : w (N : F) * a ≤ etale_solution_of_coarsening w.1 S * X) : w (S.factorial : F) * a ≤ X := by
  rw [finite_place_factor_eq_one, one_mul] at h
  exact (mul_le_mul_of_nonneg_right (finite_place_factorial_le w hN h_le_7064) ha).trans h

theorem place_nat_eq_one_of_factorial (w : FinitePlace F) {S : ℕ} (h : w (S.factorial : F) = 1)
    {N : ℕ} (hN : 0 < N) (h_le_7064 : N ≤ S) : w (N : F) = 1 :=
  le_antisymm (finite_place_nat_cast_le_one_of_number_field w N) (h ▸ finite_place_factorial_le w hN h_le_7064)

end MarkedSubalgebraFamily

private theorem aeval_homogeneous_smul_4 {σ L : Type} [CommRing L] {g : MvPolynomial σ ℤ} {d : ℕ}
    (hg : g.IsHomogeneous d) (c : L) (y : σ → L) :
    aeval (fun i => c * y i) g = c ^ d * aeval y g := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hg (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring
theorem point_height_bound_of_sized {G : ℕ → ℕ} (hG : Num_100 G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K} (log_height_le_of_size_bound : Sized_1 P T g₁ m k u f) {F : Type}
    [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (hz : point_complexity_bound (G g₁) (P.x ∘ T) z)
    (w : FinitePlace F) (hD : ¬ AffineRatioCover.finite_place_point_condition_1 P (fun b => z.val (P.x b)) w) (b : Fin (P.M + 1))
    (hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) :
    ∃ j, aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 ∧
      w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹) ≤ 1 := by
  set y : Fin (P.M + 1) → F := fun b' => z.val (P.x b') with hy
  have hmem : ∀ {c : P.K}, Alg_102 g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    mem_of_algebraic_size z hG hz hc
  obtain ⟨j, hj⟩ : ∃ j, ∀ b', w (y b') ^ P.deg j ≤ w (aeval y (P.g j)) := by
    simpa only [AffineRatioCover.finite_place_point_condition_1, not_forall, not_exists, not_lt] using hD
  have hyb : 1 ≤ w (y b) := by
    have h0 := hb 0
    rwa [P.x_zero, point_val_one, map_one] at h0
  have h_ne_zero_1025 : y b ≠ 0 := by
    intro h
    rw [h, map_zero] at hyb
    norm_num at hyb
  have hinv : z.val (P.x b)⁻¹ = (y b)⁻¹ :=
    (val_inv_1 z (hmem (log_height_le_of_size_bound.coord b).1) (hmem (log_height_le_of_size_bound.coord b).2) (P.x_ne b)).1
  have h_loc_12721 : ∀ i, z.val (P.x i / P.x b) = (y b)⁻¹ * y i := fun i => by
    rw [div_eq_mul_inv, point_val_mul_1 z (hmem (log_height_le_of_size_bound.coord i).1) (hmem (log_height_le_of_size_bound.coord b).2), hinv, mul_comm]
  have com_102 :
      z.val (aeval (fun i => P.x i / P.x b) (P.g j)) = (y b)⁻¹ ^ P.deg j * aeval y (P.g j) := by
    rw [specialization_aeval z _ (fun i => hmem (log_height_le_of_size_bound.ratio i b)) (P.g j)]
    simp only [h_loc_12721]
    exact aeval_homogeneous_smul_4 (P.homogeneous j) _ y
  have bounded_field_representation_one : 1 ≤ w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))) := by
    rw [com_102, map_mul, map_pow, map_inv₀]
    have hpos : 0 < w (y b) ^ P.deg j := pow_pos (lt_of_lt_of_le one_pos hyb) _
    rw [inv_pow, ← div_eq_inv_mul, one_le_div hpos]
    exact hj b
  have eva_108 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 := by
    intro h
    rw [h, point_val_zero, map_zero] at bounded_field_representation_one
    norm_num at bounded_field_representation_one
  refine ⟨j, eva_108, ?_⟩
  rw [(val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.form j b).1 (log_height_le_of_size_bound.form j b).2 eva_108).1, map_inv₀]
  exact inv_le_one_of_one_le₀ bounded_field_representation_one

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4

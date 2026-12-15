module
public import P.PolynomialHeightBoundMono_M81384
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.NumberFieldTower_3
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

section FiltrationBreakpoints
variable {F : Type} [Field F] [NumberField F]

def polynomial_height_growth_condition (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  degree_and_coeff_height_bound_1 p (G^[k] g) (G^[k] g * (1 + H))

def bivariate_height_condition_2 (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (A : F[X][X]) : Prop :=
  bivariate_height_condition A (G^[k] g) (G^[k] g) (G^[k] g * (1 + H))

variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

theorem polynomial_height_of_bounds (hH : 0 ≤ H) {p : F[X]} {D k X : ℕ} {c : ℝ} (h : degree_and_coeff_height_bound_1 p D c)
    (hD : D ≤ G^[k] g) (hX : X ≤ G^[k] g) (hc : c ≤ X * (1 + H)) : polynomial_height_growth_condition G g k H p :=
  polynomial_height_bound_mono h hD (hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by linarith)))

theorem bivariate_height_condition_of_iterate_bounds (hH : 0 ≤ H) {A : F[X][X]} {derivation_y_eq IsHypersurfacePresentation k X : ℕ} {c : ℝ}
    (h : bivariate_height_condition A derivation_y_eq IsHypersurfacePresentation c) (hlo_117 : derivation_y_eq ≤ G^[k] g) (h_loc_9617 : IsHypersurfacePresentation ≤ G^[k] g) (hX : X ≤ G^[k] g)
    (hc : c ≤ X * (1 + H)) : bivariate_height_condition_2 G g k H A :=
  ⟨h.1.trans hlo_117, fun i => polynomial_height_of_bounds hH (h.2 i) h_loc_9617 hX hc⟩

theorem polynomial_height_condition_mono (hG : Num_100 G) (hH : 0 ≤ H) {p : F[X]} {k k' : ℕ}
    (h : polynomial_height_growth_condition G g k H p) (hk : k ≤ k') : polynomial_height_growth_condition G g k' H p :=
  polynomial_height_of_bounds hH h (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem polynomial_height_level_mono (hG : Num_100 G) (hH : 0 ≤ H) {A : F[X][X]} {k k' : ℕ}
    (h : bivariate_height_condition_2 G g k H A) (hk : k ≤ k') : bivariate_height_condition_2 G g k' H A :=
  bivariate_height_condition_of_iterate_bounds hH h (hG.up le_rfl hk) (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem succ_le_iterate_succ (hG : Num_100 G) {k x : ℕ} (hx : x ≤ G^[k] g) : x + 1 ≤ G^[k + 1] g :=
  le_trans (by simp) (hG.pow_le_iterate_succ_of_prime_power_window (i := k) (b := g) (x := x + 1) (y := 1) (by omega)
    (by omega))

theorem double_add_le_next_iterate (hG : Num_100 G) {k x : ℕ} (hx : x ≤ G^[k] g) :
    2 * x + 4 ≤ G^[k + 1] g :=
  le_trans (by nlinarith) (hG.pow_le_iterate_succ_of_prime_power_window (i := k) (b := g) (x := x + 2) (y := 2) (by omega)
    (by omega))

theorem polynomial_height_sub (hG : Num_100 G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : polynomial_height_growth_condition G g k H p) (hq : polynomial_height_growth_condition G g k H q) : polynomial_height_growth_condition G g (k + 1) H (p - q) := by
  refine polynomial_height_of_bounds hH (polynomial_height_bound_sub hp hq) (hG.up le_rfl (by omega))
    (double_add_le_next_iterate hG le_rfl) ?_
  push_cast
  nlinarith

theorem polynomial_height_condition_mul (hG : Num_100 G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : polynomial_height_growth_condition G g k H p) (hq : polynomial_height_growth_condition G g k H q) : polynomial_height_growth_condition G g (k + 2) H (p * q) := by
  have h1 := double_add_le_next_iterate hG (g := g) (k := k) le_rfl
  have h2 := succ_le_iterate_succ hG (g := g) (k := k) le_rfl
  refine polynomial_height_of_bounds hH (polynomial_height_bound_mul hp hq) ?_ (hG.mat_101 h1 h2) ?_
  · exact hG.up (hG.lev_100 le_rfl le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem polynomial_height_nat_mul (hG : Num_100 G) (hH : 0 ≤ H) {p : F[X]} {k n : ℕ}
    (hn : n ≤ G^[k] g) (hp : polynomial_height_growth_condition G g k H p) : polynomial_height_growth_condition G g (k + 1) H ((n : F[X]) * p) := by
  refine polynomial_height_of_bounds hH (height_bound_nat_mul n hp) (hG.up le_rfl (by omega)) (hG.lev_100 le_rfl hn) ?_
  push_cast
  nlinarith

theorem extension_bound_finset_sum (hG : Num_100 G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι)
    (f : ι → F[X][X]) {k : ℕ} (hs : s.card ≤ G^[k] g)
    (h : ∀ i ∈ s, bivariate_height_condition_2 G g k H (f i)) :
    bivariate_height_condition_2 G g (k + 2) H (∑ i ∈ s, f i) := by
  refine bivariate_height_condition_of_iterate_bounds hH (bivariate_height_bound_sum s f h) (hG.up le_rfl (by omega)) (hG.up le_rfl (by omega))
    (hG.mat_101 (hG.up hs (Nat.le_succ k)) (succ_le_iterate_succ hG le_rfl)) ?_
  push_cast
  have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
  calc (s.card : ℝ) * ((G^[k] g : ℕ) * (1 + H) + 1)
      ≤ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = s.card * ((G^[k] g : ℕ) + 1) * (1 + H) := by ring

theorem constant_le_iterate (hG : Num_100 G) {k c : ℕ} (hc : c ≤ 1000) : c ≤ G^[k + 2] g := by
  have h := hG.thousand_le_majorant (G^[k] g)
  rw [← Function.iterate_add_apply, Nat.add_comm 2 k] at h
  omega

theorem polynomial_height_prod (hG : Num_100 G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X])
    {k : ℕ} (hs : s.card ≤ G^[k] g) (h : ∀ i ∈ s, polynomial_height_growth_condition G g k H (f i)) :
    polynomial_height_growth_condition G g (k + 3) H (∏ i ∈ s, f i) := by
  have h1 := double_add_le_next_iterate hG (g := g) (k := k) le_rfl
  have h2 := succ_le_iterate_succ hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ s.card ≤ G^[k + 2] g := hG.pow_le_span_bounded_monomials h1 (hG.up hs (by omega))
  refine polynomial_height_of_bounds hH (polynomial_height_bound_prod s f (by positivity) h) ?_
    (hG.mat_101 hp (hG.up h2 (by omega))) ?_
  · exact hG.up (hG.mat_101 hs le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ s.card := by positivity
    push_cast
    have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
    calc (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * ((G^[k] g : ℕ) * (1 + H) + 1)
        ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
          mul_le_mul_of_nonneg_left this hq
      _ = _ := by ring

theorem factorial_growth_bound_1 (hG : Num_100 G) (hH : 0 ≤ H) {k r : ℕ} (hr : r ≤ G^[k] g) :
    r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) ≤ G^[k + 5] g ∧
      (r.factorial : ℝ) *
          ((2 * (G^[k] g : ℕ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1) ≤
        ((r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
  have h1 := double_add_le_next_iterate hG (g := g) (k := k) le_rfl
  have h2 := succ_le_iterate_succ hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ r ≤ G^[k + 2] g := hG.pow_le_span_bounded_monomials h1 (hG.up hr (by omega))
  have h3 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) ≤ G^[k + 3] g :=
    hG.mat_101 hp (hG.up h2 (by omega))
  have h4 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1 ≤ G^[k + 4] g :=
    hG.lev_100 h3 (hG.up (constant_le_iterate hG (k := k) (by norm_num)) (by omega))
  refine ⟨hG.mat_101 (hG.up (hG.factorial_mul_exp_pow_le hr) (by omega)) h4, ?_⟩
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ r := by positivity
  have hf : (0 : ℝ) ≤ r.factorial := Nat.cast_nonneg _
  push_cast
  have : (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1 ≤
      ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg hq hH, mul_nonneg (mul_nonneg hq h0) hH]
  calc (r.factorial : ℝ) *
        ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ r.factorial *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this hf
    _ = _ := by ring

theorem polynomial_height_det (hG : Num_100 G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, polynomial_height_growth_condition G g k H (M i j)) :
    polynomial_height_growth_condition G g (k + 5) H M.det := by
  obtain ⟨hb, hc⟩ := factorial_growth_bound_1 hG hH (g := g) hr
  exact polynomial_height_of_bounds hH (polynomial_height_bound_det M (by positivity) h)
    (hG.up (hG.mat_101 hr le_rfl) (by omega)) hb hc

theorem polynomial_height_adjugate (hG : Num_100 G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, polynomial_height_growth_condition G g k H (M i j))
    (i j : Fin r) : polynomial_height_growth_condition G g (k + 5) H (M.adjugate i j) := by
  obtain ⟨hb, hc⟩ := factorial_growth_bound_1 hG hH (g := g) hr
  exact polynomial_height_of_bounds hH (height_bound_adjugate M (by positivity) h i j)
    (hG.up (hG.mat_101 hr le_rfl) (by omega)) hb hc

theorem product_height_bound (hG : Num_100 G) (hH : 0 ≤ H) {A B : F[X][X]} {k : ℕ}
    (hA : bivariate_height_condition_2 G g k H A) (hB : bivariate_height_condition_2 G g k H B) : bivariate_height_condition_2 G g (k + 4) H (A * B) := by
  have h1 := double_add_le_next_iterate hG (g := g) (k := k) le_rfl
  have h2 := succ_le_iterate_succ hG (g := g) (k := k) le_rfl
  have h3 : (2 * G^[k] g + 4) * (G^[k] g + 1) + 1 ≤ G^[k + 3] g :=
    hG.lev_100 (hG.up (hG.mat_101 h1 h2) (by omega)) (constant_le_iterate hG (by norm_num))
  have hd : G^[k] g + G^[k] g ≤ G^[k + 4] g := hG.up (hG.lev_100 le_rfl le_rfl) (by omega)
  refine bivariate_height_condition_of_iterate_bounds hH (bivariate_height_bound_mul hA hB) hd hd
    (hG.mat_101 (hG.up h1 (by omega)) h3) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  have e1 : ((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1 ≤ 2 * (G^[k] g : ℕ) + 4 := by linarith
  have e2 : (((G^[k] g : ℕ) : ℝ) + 1) *
      ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1
      ≤ ((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1) *
        ((((G^[k] g : ℕ) : ℝ) + 1) *
          ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

theorem extension_bound_const_mul (hG : Num_100 G) (hH : 0 ≤ H) {p : F[X]} {A : F[X][X]} {k : ℕ}
    (hp : polynomial_height_growth_condition G g k H p) (hA : bivariate_height_condition_2 G g k H A) : bivariate_height_condition_2 G g (k + 2) H (C p * A) := by
  have h1 := double_add_le_next_iterate hG (g := g) (k := k) le_rfl
  have h2 := succ_le_iterate_succ hG (g := g) (k := k) le_rfl
  refine bivariate_height_condition_of_iterate_bounds hH (bivariate_height_bound_const_mul hp hA) (hG.up le_rfl (by omega))
    (hG.up (hG.lev_100 le_rfl le_rfl) (by omega)) (hG.mat_101 h1 h2) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem eliminant_height_bound (hG : Num_100 G) (hH : 0 ≤ H) {P A : F[X][X]} {k : ℕ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P g) (hP : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (hA : bivariate_height_condition_2 G g k H A) : polynomial_height_growth_condition G g (k + 7) H (elimination_polynomial P A) := by
  have hg : g ≤ G^[k] g := hG.le_iterate_of_growth k g
  have hnk : P.natDegree ≤ G^[k] g := exists_weighted_homogeneous_monic_relation.1.trans hg
  have h := height_bound_monic_reduction hm hn exists_weighted_homogeneous_monic_relation hP hH hA
  set N := G^[k] g with hN
  set n := P.natDegree with hn'
  have a1 : n + 1 ≤ G^[k + 3] g := hG.up (succ_le_iterate_succ hG hnk) (by omega)
  have a2 : N + 2 ≤ G^[k + 3] g := hG.up ((by omega : N + 2 ≤ 2 * N + 4).trans
    (double_add_le_next_iterate hG (g := g) (k := k) le_rfl)) (by omega)
  have a3 : (n + N) * g + 2 ≤ G^[k + 3] g :=
    hG.lev_100 (hG.mat_101 (hG.lev_100 hnk le_rfl) (hG.up hg (by omega)))
      (constant_le_iterate hG (k := k) (c := 2) (by norm_num))
  have le_one_sub_inv_mul : (2 * g + 6) ^ (n + N) ≤ G^[k + 3] g := by
    have evr_100 : 2 * g + 6 ≤ G^[k + 2] g := (by omega : 2 * g + 6 ≤ 2 * (N + 1) + 4).trans
      (double_add_le_next_iterate hG (succ_le_iterate_succ hG le_rfl))
    exact hG.pow_le_span_bounded_monomials evr_100 (hG.up (hG.lev_100 hnk le_rfl) (by omega))
  have hX : (n + 1) * (N + 2) * ((n + N) * g + 2) * (2 * g + 6) ^ (n + N) * (N + 2) ≤
      G^[k + 7] g :=
    hG.mat_101 (hG.mat_101 (hG.mat_101 (hG.mat_101 a1 a2) (hG.up a3 (by omega)))
      (hG.up le_one_sub_inv_mul (by omega))) (hG.up a2 (by omega))
  refine polynomial_height_of_bounds hH h ?_ hX ?_
  · exact hG.up (hG.lev_100 (hG.up le_rfl (by omega)) (hG.mat_101 (hG.lev_100 hnk le_rfl)
      (hG.up hg (by omega)))) (by omega)
  · have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hc : (N : ℝ) * (1 + H) + H + 2 ≤ ((N : ℝ) + 2) * (1 + H) := by nlinarith
    have hq : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
        (2 * (g : ℝ) + 6) ^ (n + N) := by positivity
    calc ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          ((N : ℝ) * (1 + H) + H + 2)
        ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          (((N : ℝ) + 2) * (1 + H)) := mul_le_mul_of_nonneg_left hc hq
      _ = _ := by push_cast; ring

theorem polynomial_height_of_exact_division (hG : Num_100 G) (hH : 0 ≤ H) {D N Q : F[X]} {k : ℕ} (hD0 : D ≠ 0)
    (hD : polynomial_height_growth_condition G g k H D) (hN : ∀ j, ht (N.coeff j) ≤ G^[k] g * (1 + H))
    (hQ : Q.natDegree ≤ G^[k] g) (h_loc_16574 : D * Q = N) : polynomial_height_growth_condition G g (k + 5) H Q := by
  have h := height_bound_exact_quotient hD0 hD.2 hN hQ h_loc_16574
  set M := G^[k] g with hM
  have a1 : (M + 1) * (M + 1) ≤ G^[k + 2] g :=
    hG.mat_101 (succ_le_iterate_succ hG le_rfl) (succ_le_iterate_succ hG le_rfl)
  have a2 : M + (M + 1) * (M + 1) + 1 ≤ G^[k + 4] g :=
    hG.lev_100 (hG.lev_100 (hG.up le_rfl (by omega)) a1) (constant_le_iterate hG (k := k + 1) (by norm_num))
  have hX : 2 ^ M * (M + (M + 1) * (M + 1) + 1) ≤ G^[k + 5] g :=
    hG.mat_101 (hG.up (hG.two_pow_succ_le_of_scale_separation (le_rfl : M ≤ G^[k] g)) (by omega)) a2
  refine polynomial_height_of_bounds hH h (hG.up le_rfl (by omega)) hX ?_
  have h0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hc : (M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1 ≤
      ((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (2 : ℝ) ^ M * ((M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1)
      ≤ 2 ^ M * (((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by push_cast; ring

end FiltrationBreakpoints

end Corollaries_1.Curves_1.NumberFieldTower_3

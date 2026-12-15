import P.ValuationExtensionCondition_M44674

noncomputable section

namespace w_arith.LevelSeven_1.Field

open NumberField IsDedekindDomain ValueGroupArithmetic
open Classical Height Module

namespace number_field_finiteness_condition_holds

def binary_cubic_coordinates {R : Type} [CommRing R] (X Y : R) : Fin 4 → R :=
  ![2 * X ^ 4 * Y ^ 2, 2 * Y ^ 2, -(Y ^ 4 * (X + 1) ^ 4), -((X + 1) ^ 4)]

def map_111 {R : Type} [CommRing R] (X Y : R) : Prop := (X + 1) ^ 2 * (Y + 1) ^ 2 = 2 * X * Y

def Lw {R : Type} [CommRing R] (W : R) : R := (W ^ 2 + 2) * (W ^ 2 - 4 * W + 8) * (2 * W ^ 2 - 2 * W + 1)

def integral_outside_places_2 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (t : Fin 4 → F) : Prop :=
  ∀ v ∉ S, v.valuation F (t 0) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (t j)

theorem sum_squares_fourth_power {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) : (A ^ 2 + B ^ 2) ^ 4 = 2 * C ^ 4 * E ^ 4 := by
  linear_combination ((A ^ 2 + B ^ 2) ^ 3 + (A ^ 2 + B ^ 2) ^ 2 * (α * C * E)
    + (A ^ 2 + B ^ 2) * (α * C * E) ^ 2 + (α * C * E) ^ 3) * h1 + C ^ 4 * E ^ 4 * hα

theorem product_sum_squares_identity {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) (h2 : C ^ 2 + E ^ 2 = α * A * B) :
    (A ^ 2 + B ^ 2) ^ 2 * (C ^ 2 + E ^ 2) ^ 2 = 2 * A ^ 2 * B ^ 2 * C ^ 2 * E ^ 2 := by
  linear_combination ((A ^ 2 + B ^ 2) * (C ^ 2 + E ^ 2) + α ^ 2 * A * B * C * E)
    * ((C ^ 2 + E ^ 2) * h1 + α * C * E * h2) + (A * B * C * E) ^ 2 * hα

theorem exists_scaled_binary_cubic_coordinates (K : Type) [Field K] [CharZero K] (u : Fin 4 → K) (hu : ∀ j, u j ≠ 0) (h : field_tower_principle_1 u) :
    ∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), X ≠ 0 ∧ Y ≠ 0 ∧ lam ≠ 0 ∧ map_111 X Y ∧
      ∀ j, u (σ j) = lam * binary_cubic_coordinates X Y j := by
  obtain ⟨σ, α, A, B, C, E, hα, h_loc_20418, h_loc_21539, h_loc_1703, h_loc_24171, h1, h2⟩ := h
  have hA : A ≠ 0 := by
    rintro rfl; exact hu (σ 0) (by linear_combination -h_loc_20418)
  have hB : B ≠ 0 := by
    rintro rfl; exact hu (σ 1) (by linear_combination -h_loc_21539)
  have hC : C ≠ 0 := by
    rintro rfl; exact hu (σ 2) (by linear_combination h_loc_1703)
  have hE : E ≠ 0 := by
    rintro rfl; exact hu (σ 3) (by linear_combination h_loc_24171)
  have h4 := sum_squares_fourth_power α A B C E hα h1
  have hg := product_sum_squares_identity α A B C E hα h1 h2
  refine ⟨σ, (A / B) ^ 2, (C / E) ^ 2, B ^ 8 / (2 * ((C / E) ^ 2) ^ 2),
    by positivity, by positivity,
    div_ne_zero (pow_ne_zero _ hB) (mul_ne_zero two_ne_zero (by positivity)), ?_, ?_⟩
  · unfold map_111
    field_simp
    linear_combination hg
  · intro j
    fin_cases j
    · simp only [binary_cubic_coordinates]
      simp
      rw [← h_loc_20418]
      field_simp
    · simp only [binary_cubic_coordinates]
      simp
      rw [← h_loc_21539]
      field_simp
    · simp only [binary_cubic_coordinates]
      simp
      rw [← neg_eq_iff_eq_neg.mpr h_loc_1703]
      field_simp
      linear_combination h4
    · simp only [binary_cubic_coordinates]
      simp
      rw [← neg_eq_iff_eq_neg.mpr h_loc_24171]
      field_simp
      linear_combination h4

theorem add_one_ne_zero_on_curve {K : Type} [Field K] [CharZero K] (X Y : K) (hY : Y ≠ 0) (hG : map_111 X Y) : X + 1 ≠ 0 := by
  intro h
  have hX : X = -1 := by linear_combination h
  unfold map_111 at hG
  rw [hX] at hG
  have : (2 : K) * Y = 0 := by linear_combination hG
  rcases mul_eq_zero.1 this with h2 | h2
  · exact two_ne_zero h2
  · exact hY h2

theorem scaled_coordinate_ratio_fourth_power {K : Type} [Field K] (X Y lam : K) (hY : Y ≠ 0) (hl : lam ≠ 0)
    (hX1 : X + 1 ≠ 0) :
    4 * (lam * binary_cubic_coordinates X Y 0) * (lam * binary_cubic_coordinates X Y 1) / ((lam * binary_cubic_coordinates X Y 2) * (lam * binary_cubic_coordinates X Y 3)) =
      (2 * X / (X + 1) ^ 2) ^ 4 := by
  simp only [binary_cubic_coordinates, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  field_simp
  ring

theorem scaled_coordinate_ratio_identity {K : Type} [Field K] [CharZero K] (X Y lam : K) (hY : Y ≠ 0)
    (hl : lam ≠ 0) (hX1 : X + 1 ≠ 0) :
    ((2 * X / (X + 1) ^ 2) ^ 4 + 4 - (lam * binary_cubic_coordinates X Y 0 + lam * binary_cubic_coordinates X Y 1) ^ 2 /
        ((lam * binary_cubic_coordinates X Y 2) * (lam * binary_cubic_coordinates X Y 3))) / 4 =
      2 * (2 * X / (X + 1) ^ 2) ^ 3 - 5 * (2 * X / (X + 1) ^ 2) ^ 2 +
        4 * (2 * X / (X + 1) ^ 2) := by
  simp only [binary_cubic_coordinates, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  field_simp
  ring

theorem rational_expression_identity {K : Type} [Field K] [CharZero K] (W c r : K) (hr : r = W ^ 4)
    (hc : c = 2 * W ^ 3 - 5 * W ^ 2 + 4 * W) (hL : Lw W ≠ 0) :
    W = -(5 * c ^ 2 - 4 * c * r - 16 * c - 45 * r) / (2 * c ^ 2 - 40 * c + 34 * r + 64) := by
  have h4 : (2 * c ^ 2 - 40 * c + 34 * r + 64) = 4 * Lw W := by
    subst hr hc; unfold Lw; ring
  have eva_108 : (2 * c ^ 2 - 40 * c + 34 * r + 64) ≠ 0 := by
    rw [h4]; exact mul_ne_zero (by norm_num) hL
  rw [eq_div_iff eva_108]
  subst hr hc
  ring

theorem binary_cubic_range_dichotomy {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (X Y lam : K) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hl : lam ≠ 0) (hG : map_111 X Y) (hF : ∀ j, lam * binary_cubic_coordinates X Y j ∈ Set.range ι) :
    2 * X / (X + 1) ^ 2 ∈ Set.range ι ∨ Lw (2 * X / (X + 1) ^ 2) = 0 := by
  have hX1 := add_one_ne_zero_on_curve X Y hY hG
  obtain ⟨s0, h0⟩ := hF 0
  obtain ⟨s1, h1⟩ := hF 1
  obtain ⟨s2, h2⟩ := hF 2
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, h3⟩ := hF 3
  by_cases hL : Lw (2 * X / (X + 1) ^ 2) = 0
  · exact Or.inr hL
  left
  obtain ⟨r, hr⟩ : ∃ r : F, ι r = (2 * X / (X + 1) ^ 2) ^ 4 :=
    ⟨4 * s0 * s1 / (s2 * mul_vec_eq_zero_of_det_ne_zero), by
      simp only [map_div₀, map_mul, map_ofNat, h0, h1, h2, h3]
      exact scaled_coordinate_ratio_fourth_power X Y lam hY hl hX1⟩
  obtain ⟨c, hc⟩ : ∃ c : F, ι c = 2 * (2 * X / (X + 1) ^ 2) ^ 3 - 5 * (2 * X / (X + 1) ^ 2) ^ 2 +
      4 * (2 * X / (X + 1) ^ 2) :=
    ⟨(r + 4 - (s0 + s1) ^ 2 / (s2 * mul_vec_eq_zero_of_det_ne_zero)) / 4, by
      simp only [map_div₀, map_mul, map_add, map_sub, map_pow, map_ofNat, h0, h1, h2, h3, hr]
      exact scaled_coordinate_ratio_identity X Y lam hY hl hX1⟩
  refine ⟨-(5 * c ^ 2 - 4 * c * r - 16 * c - 45 * r) / (2 * c ^ 2 - 40 * c + 34 * r + 64), ?_⟩
  simp only [map_div₀, map_neg, map_mul, map_add, map_sub, map_pow, map_ofNat, hr, hc]
  exact (rational_expression_identity _ _ _ rfl rfl hL).symm

theorem mem_range_or_eighth_pow_eq_one {F K : Type} [Field F] [Field K] (ι : F →+* K) (Z : K) (int_109 : Z ≠ 0)
    (he : Z + Z⁻¹ ∈ Set.range ι) (h4 : Z ^ 4 ∈ Set.range ι) : Z ∈ Set.range ι ∨ Z ^ 8 = 1 := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := h4
  have h2 : Z ^ 2 = ι a * Z - 1 := by
    rw [ha]; field_simp; ring
  have h_loc_2751 : Z ^ 4 = (ι a ^ 3 - 2 * ι a) * Z - ι a ^ 2 + 1 := by
    linear_combination (Z ^ 2 + ι a * Z + ι a ^ 2 - 1) * h2
  by_cases hc : ι a ^ 3 - 2 * ι a = 0
  · right
    linear_combination (Z ^ 4 + (ι a ^ 3 - 2 * ι a) * Z + (1 - ι a ^ 2)) * h_loc_2751 +
      ((ι a ^ 3 - 2 * ι a) * Z ^ 2 + 2 * (1 - ι a ^ 2) * Z + ι a) * hc
  · left
    have hc' : ι a * ι a * ι a - (ι a + ι a) ≠ 0 := by
      intro h; apply hc; linear_combination h
    refine ⟨(b + a * a - 1) / (a * a * a - (a + a)), ?_⟩
    rw [map_div₀]
    simp only [map_sub, map_add, map_mul, map_one, hb]
    rw [div_eq_iff hc']
    linear_combination h_loc_2751

theorem binary_cubic_descent_of_range {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (X Y lam : K) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hl : lam ≠ 0) (hG : map_111 X Y) (hF : ∀ j, lam * binary_cubic_coordinates X Y j ∈ Set.range ι)
    (hW : 2 * X / (X + 1) ^ 2 ∈ Set.range ι) :
    (X ∈ Set.range ι ∨ X ^ 8 = 1) ∧ (Y ∈ Set.range ι ∨ Y ^ 8 = 1) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hX1 : X + 1 ≠ 0 := by
    intro h
    have hg := hG
    unfold map_111 at hg
    rw [h] at hg
    have h0 : 2 * X * Y = 0 := by rw [← hg]; ring
    simp [hX, hY] at h0
  obtain ⟨w, hw⟩ := hW
  obtain ⟨a0, h0⟩ := hF 0
  obtain ⟨a1, h1⟩ := hF 1
  obtain ⟨a2, h2'⟩ := hF 2
  obtain ⟨a3, h3⟩ := hF 3
  simp only [binary_cubic_coordinates] at h0 h1 h2' h3
  simp at h0 h1 h2' h3
  constructor
  · apply mem_range_or_eighth_pow_eq_one ι X hX
    · refine ⟨2 / w - 2, ?_⟩
      rw [map_sub, map_div₀, hw, map_ofNat]
      field_simp
      ring
    · refine ⟨a0 / a1, ?_⟩
      rw [map_div₀, h0, h1]
      field_simp
  · apply mem_range_or_eighth_pow_eq_one ι Y hY
    · refine ⟨w - 2, ?_⟩
      rw [map_sub, hw, map_ofNat]
      field_simp
      unfold map_111 at hG
      linear_combination -hG
    · refine ⟨a2 / a3, ?_⟩
      rw [map_div₀, h2', h3]
      field_simp

theorem finite_roots_of_eval_zero_ne_zero {K : Type} [Field K] (q : Polynomial K) (h : q.eval 0 ≠ 0) :
    {x : K | q.eval x = 0}.Finite :=
  Polynomial.finite_setOfPred_isRoot (fun h0 => h (by rw [h0, Polynomial.eval_zero]))

theorem finite_quadratic_roots_1 {K : Type} [Field K] (a b c : K) (hc : c ≠ 0) :
    {x : K | a * x ^ 2 + b * x + c = 0}.Finite := by
  refine (finite_roots_of_eval_zero_ne_zero (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c) (by simpa using hc)).subset ?_
  intro x hx
  simpa using hx

theorem finite_auxiliary_roots (K : Type) [Field K] [CharZero K] : {w : K | Lw w = 0}.Finite := by
  refine (finite_roots_of_eval_zero_ne_zero ((Polynomial.X ^ 2 + Polynomial.C 2) *
    (Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 8) *
    (Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C 1))
    (by norm_num)).subset ?_
  intro w hw
  simpa [Lw] using hw

theorem finite_eighth_roots_unity (K : Type) [Field K] : {x : K | x ^ 8 = 1}.Finite := by
  refine (finite_roots_of_eval_zero_ne_zero (Polynomial.X ^ 8 - Polynomial.C 1) (by simp)).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp [hx]

theorem finite_exceptional_curve_points (K : Type) [Field K] [CharZero K] :
    {p : K × K | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ map_111 p.1 p.2 ∧
      (Lw (2 * p.1 / (p.1 + 1) ^ 2) = 0 ∨ p.1 ^ 8 = 1 ∨ p.2 ^ 8 = 1)}.Finite := by
  have hR := finite_auxiliary_roots K
  have hU := finite_eighth_roots_unity K
  have hU' : {x : K | x ^ 8 = 1 ∧ x ≠ -1}.Finite := hU.subset (fun x hx => hx.1)
  have hlo_118 : ∀ w : K, w ∈ {w : K | Lw w = 0} → w ≠ 0 := by
    intro w hw h0
    rw [Set.mem_ofPred_eq, h0] at hw
    norm_num [Lw] at hw
  have hsq : ∀ y : K, y ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1} → (y + 1) ^ 2 ≠ 0 := by
    intro y hy
    refine pow_ne_zero 2 (fun h => hy.2 ?_)
    linear_combination h
  have hA : ((⋃ w ∈ {w : K | Lw w = 0}, {x : K | w * x ^ 2 + (2 * w - 2) * x + w = 0}) ∪
      {x : K | x ^ 8 = 1} ∪ ⋃ y ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1},
        {x : K | (y + 1) ^ 2 * x ^ 2 + (2 * (y + 1) ^ 2 - 2 * y) * x + (y + 1) ^ 2 = 0}).Finite :=
    ((hR.biUnion fun w hw => finite_quadratic_roots_1 _ _ _ (hlo_118 w hw)).union hU).union
      (hU'.biUnion fun y hy => finite_quadratic_roots_1 _ _ _ (hsq y hy))
  have hB : ((⋃ w ∈ {w : K | Lw w = 0}, {y : K | 1 * y ^ 2 + (2 - w) * y + 1 = 0}) ∪
      {y : K | y ^ 8 = 1} ∪ ⋃ x ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1},
        {y : K | (x + 1) ^ 2 * y ^ 2 + (2 * (x + 1) ^ 2 - 2 * x) * y + (x + 1) ^ 2 = 0}).Finite :=
    ((hR.biUnion fun w _ => finite_quadratic_roots_1 _ _ _ one_ne_zero).union hU).union
      (hU'.biUnion fun x hx => finite_quadratic_roots_1 _ _ _ (hsq x hx))
  refine (hA.prod hB).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hG, hc⟩
  simp only at hx hy hG hc
  unfold map_111 at hG
  have hx1 : x + 1 ≠ 0 := by
    intro h
    have h' : 2 * x * y = 0 := by rw [← hG, h]; ring
    simp [hx, hy] at h'
  have hy1 : y + 1 ≠ 0 := by
    intro h
    have h' : 2 * x * y = 0 := by rw [← hG, h]; ring
    simp [hx, hy] at h'
  have hW : 2 * x / (x + 1) ^ 2 * (x + 1) ^ 2 = 2 * x := div_mul_cancel₀ _ (pow_ne_zero 2 hx1)
  rw [Set.mem_prod]
  rcases hc with hL | h_loc_9582 | h_loc_9582
  · refine ⟨Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_biUnion (x := 2 * x / (x + 1) ^ 2)
      hL ?_)), Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_biUnion
      (x := 2 * x / (x + 1) ^ 2) hL ?_))⟩
    · simp only [Set.mem_ofPred_eq]
      linear_combination hW
    · simp only [Set.mem_ofPred_eq]
      have h' : (x + 1) ^ 2 * (1 * y ^ 2 + (2 - 2 * x / (x + 1) ^ 2) * y + 1) = 0 := by
        linear_combination hG - y * hW
      exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hx1)
  · refine ⟨Set.mem_union_left _ (Set.mem_union_right _ h_loc_9582), Set.mem_union_right _
      (Set.mem_biUnion (x := x) ⟨h_loc_9582, fun h => hx1 (by rw [h]; ring)⟩ ?_)⟩
    simp only [Set.mem_ofPred_eq]
    linear_combination hG
  · refine ⟨Set.mem_union_right _
      (Set.mem_biUnion (x := y) ⟨h_loc_9582, fun h => hy1 (by rw [h]; ring)⟩ ?_),
      Set.mem_union_left _ (Set.mem_union_right _ h_loc_9582)⟩
    simp only [Set.mem_ofPred_eq]
    linear_combination hG

theorem binary_cubic_permutation_composition {F : Type} [Field F] (s : Fin 4 → F) (π τ : Equiv.Perm (Fin 4))
    (c k x y x' y' : F) (hs : ∀ j, s (π j) = c * binary_cubic_coordinates x y j)
    (hτ : ∀ j, binary_cubic_coordinates x y (τ j) = k * binary_cubic_coordinates x' y' j) :
    ∀ j, s ((π * τ) j) = (c * k) * binary_cubic_coordinates x' y' j := by
  intro j
  rw [Equiv.Perm.mul_apply, hs, hτ, mul_assoc]

theorem binary_cubic_swap_coordinates {F : Type} [Field F] (x y : F) (hx : x ≠ 0) :
    ∀ j, binary_cubic_coordinates x y (Equiv.swap 0 1 j) = x ^ 4 * binary_cubic_coordinates x⁻¹ y j := by
  intro j
  fin_cases j <;> simp [binary_cubic_coordinates, Equiv.swap_apply_of_ne_of_ne] <;> field_simp <;> ring

theorem degree_filtration_inv {F : Type} [Field F] (x y : F) (hx : x ≠ 0) (hG : map_111 x y) :
    map_111 x⁻¹ y := by
  unfold map_111 at hG ⊢
  have h : x⁻¹ + 1 = (x + 1) * x⁻¹ := by field_simp; ring
  rw [h, mul_pow, mul_right_comm, hG]
  field_simp

theorem coordinate_swap_scaling {F : Type} [Field F] (x y : F) (h2 : (2 : F) ≠ 0) (hx : x ≠ 0)
    (hx1 : x + 1 ≠ 0) (hG : map_111 x y) :
    ∀ j, binary_cubic_coordinates x y ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) j) =
      (-(x + 1) ^ 4 / (2 * x ^ 2)) * binary_cubic_coordinates y x j := by
  unfold map_111 at hG
  intro j
  fin_cases j <;> simp [binary_cubic_coordinates, Equiv.swap_apply_of_ne_of_ne, Equiv.Perm.mul_apply] <;> field_simp
  all_goals linear_combination (-((x + 1) ^ 2 * (y + 1) ^ 2 + 2 * x * y)) * hG

theorem product_degree_filtration_symm {F : Type} [Field F] (x y : F) (hG : map_111 x y) : map_111 y x := by
  unfold map_111 at hG ⊢
  linear_combination hG

theorem exists_coordinate_permutation {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (s : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (c x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) (hG : map_111 x y)
    (hs : ∀ j, s (σ j) = c * binary_cubic_coordinates x y j) (i : Fin 4) :
    ∃ (π : Equiv.Perm (Fin 4)) (c x' y' : F), π 0 = i ∧ c ≠ 0 ∧ x' ≠ 0 ∧ y' ≠ 0 ∧ map_111 x' y' ∧
      ∀ j, s (π j) = c * binary_cubic_coordinates x' y' j := by
  have hx1 : x + 1 ≠ 0 := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx) hy
    unfold map_111 at hG
    rw [← hG, h]
    ring
  have hk : (-(x + 1) ^ 4 / (2 * x ^ 2)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hx1)) (mul_ne_zero h2 (pow_ne_zero _ hx))
  have h_le_7763 := binary_cubic_permutation_composition s σ _ c _ x y y x hs (coordinate_swap_scaling x y h2 hx hx1 hG)
  obtain ⟨k, rfl⟩ : ∃ k, σ k = i := ⟨σ.symm i, by simp⟩
  fin_cases k
  · exact ⟨σ, c, x, y, rfl, hc, hx, hy, hG, hs⟩
  · exact ⟨σ * Equiv.swap 0 1, c * x ^ 4, x⁻¹, y, by simp, mul_ne_zero hc (pow_ne_zero _ hx),
      inv_ne_zero hx, hy, degree_filtration_inv x y hx hG,
      binary_cubic_permutation_composition s σ _ c _ x y x⁻¹ y hs (binary_cubic_swap_coordinates x y hx)⟩
  · exact ⟨_, _, y, x, by simp [Equiv.swap_apply_of_ne_of_ne], mul_ne_zero hc hk, hy, hx,
      product_degree_filtration_symm x y hG, h_le_7763⟩
  · exact ⟨_, _, y⁻¹, x, by simp [Equiv.swap_apply_of_ne_of_ne],
      mul_ne_zero (mul_ne_zero hc hk) (pow_ne_zero _ hy), inv_ne_zero hy, hx,
      degree_filtration_inv y x hy (product_degree_filtration_symm x y hG),
      binary_cubic_permutation_composition s _ _ _ _ y x y⁻¹ x h_le_7763 (binary_cubic_swap_coordinates y x hy)⟩

theorem binary_cubic_coordinates_descent {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (s : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (x y : F) (lam : K) (hx : x ≠ 0) (hy : y ≠ 0) (hl : lam ≠ 0)
    (hG : map_111 (ι x) (ι y)) (hs : ∀ j, ι (s (σ j)) = lam * binary_cubic_coordinates (ι x) (ι y) j) (i : Fin 4) :
    ∃ (π : Equiv.Perm (Fin 4)) (c x' y' : F), π 0 = i ∧ c ≠ 0 ∧ x' ≠ 0 ∧ y' ≠ 0 ∧ map_111 x' y' ∧
      ∀ j, s (π j) = c * binary_cubic_coordinates x' y' j := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' := congrArg ι h
    rw [map_ofNat, map_zero] at h'
    exact two_ne_zero h'
  have hι : Function.Injective ι := ι.injective
  have hG' : map_111 x y := by
    unfold map_111 at hG ⊢
    apply hι
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat]
    exact hG
  have is_unit_of_matrix_base_change : ∀ j, ι (binary_cubic_coordinates x y j) = binary_cubic_coordinates (ι x) (ι y) j := by
    intro j
    have h_loc_4137 : ι 2 = 2 := map_ofNat ι 2
    fin_cases j <;> simp [binary_cubic_coordinates, h_loc_4137]
  have hx1 : x + 1 ≠ 0 := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx) hy
    unfold map_111 at hG'
    rw [← hG', h]
    ring
  have h3 : binary_cubic_coordinates x y 3 ≠ 0 := by
    simp [binary_cubic_coordinates, hx1]
  have homogeneous_pred : lam = ι (s (σ 3) / binary_cubic_coordinates x y 3) := by
    rw [map_div₀, hs 3, is_unit_of_matrix_base_change, mul_div_assoc, div_self, mul_one]
    rw [← is_unit_of_matrix_base_change]
    exact (map_ne_zero ι).2 h3
  have hsF : ∀ j, s (σ j) = s (σ 3) / binary_cubic_coordinates x y 3 * binary_cubic_coordinates x y j := by
    intro j
    apply hι
    rw [map_mul, ← homogeneous_pred, is_unit_of_matrix_base_change, hs j]
  have hc : s (σ 3) / binary_cubic_coordinates x y 3 ≠ 0 := by
    intro h
    apply hl
    rw [homogeneous_pred, h, map_zero]
  exact exists_coordinate_permutation h2 s σ _ x y hx hy hc hG' hsF i

theorem binary_cubic_local_condition {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (s : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (c x y : F) (i : Fin 4) (hπ : π 0 = i) (hc : c ≠ 0)
    (hs : ∀ j, s (π j) = c * binary_cubic_coordinates x y j)
    (h : ∀ v ∉ S, v.valuation F (s i) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    integral_outside_places_2 S (binary_cubic_coordinates x y) := by
  intro v wed_100 heq
  have key : (Finset.univ.sup fun j => v.valuation F (s j)) =
      v.valuation F c * Finset.univ.sup fun j => v.valuation F (binary_cubic_coordinates x y j) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      have hj : s j = c * binary_cubic_coordinates x y (π.symm j) := by
        rw [← hs, Equiv.apply_symm_apply]
      rw [hj, map_mul]
      exact mul_le_mul_right
        (Finset.le_sup (f := fun j => v.valuation F (binary_cubic_coordinates x y j)) (Finset.mem_univ _)) _
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun j => v.valuation F (binary_cubic_coordinates x y j))
      rw [hj, ← map_mul, ← hs]
      exact Finset.le_sup (f := fun j => v.valuation F (s j)) (Finset.mem_univ (π j))
  apply h v wed_100
  rw [← hπ, hs 0, map_mul, heq, key, mul_left_comm]

theorem curve_quadratic_square_identity {F : Type} [Field F] [CharZero F] (x y : F) (hy : y ≠ 0)
    (hG : map_111 x y) :
    -x * (2 * x ^ 2 + 3 * x + 2) = ((x + 1) ^ 2 * (y ^ 2 - 1) / (2 * y)) ^ 2 := by
  unfold map_111 at hG
  have h_loc_21959 : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  rw [div_pow, eq_div_iff (pow_ne_zero 2 h_loc_21959)]
  linear_combination (-((x + 1) ^ 2 * (y - 1) ^ 2 + 2 * x * y)) * hG

theorem exists_valuation_eq_exp {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {z : F} (hz : z ≠ 0) : ∃ k : ℤ, v.valuation F z = WithZero.exp k :=
  ⟨WithZero.log (v.valuation F z), (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hz)).symm⟩

theorem local_quadratic_order_estimate {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hG : map_111 x y) (h2 : v.valuation F 2 = 1) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0) :
    (v.valuation F x < 1 → ∃ m : ℕ, 0 < m ∧ v.valuation F x = WithZero.exp (-(2 * m : ℤ)) ∧
      v.valuation F (binary_cubic_coordinates x y 0) =
        WithZero.exp (-(8 * m : ℤ)) * Finset.univ.sup fun j => v.valuation F (binary_cubic_coordinates x y j)) ∧
    (1 < v.valuation F x → ∃ m : ℕ, 0 < m ∧ v.valuation F x = WithZero.exp (2 * m : ℤ)) ∧
    (v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1 → ∃ m : ℕ, 0 < m ∧
      v.valuation F (2 * x ^ 2 + 3 * x + 2) = WithZero.exp (-(2 * m : ℤ))) := by
  have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
  have hV3 : v.valuation F 3 ≤ 1 := by
    have h3 : (3 : F) = 1 + 2 := by norm_num
    rw [h3]
    exact Valuation.map_add_le _ (by rw [map_one]) h2.le
  have hsq := curve_quadratic_square_identity x y hy hG
  have hs0 : (x + 1) ^ 2 * (y ^ 2 - 1) / (2 * y) ≠ 0 := by
    intro h
    have h0 : -x * (2 * x ^ 2 + 3 * x + 2) ≠ 0 := mul_ne_zero (neg_ne_zero.2 hx) hg
    rw [hsq, h] at h0
    exact h0 (by ring)
  obtain ⟨admissible_of_bounded_matrix_tests, hkx⟩ := exists_valuation_eq_exp v hx
  obtain ⟨group_preserves_bilinear_form, h_lt_130⟩ := exists_valuation_eq_exp v hg
  obtain ⟨translated_coordinate_estimate, galois_compatibility_of_surjective_hom⟩ := exists_valuation_eq_exp v hs0
  have hsum : admissible_of_bounded_matrix_tests + group_preserves_bilinear_form = 2 * translated_coordinate_estimate := by
    have h := congrArg (v.valuation F) hsq
    rw [map_pow, Valuation.map_mul, Valuation.map_neg, hkx, h_lt_130, galois_compatibility_of_surjective_hom, ← WithZero.exp_add,
      ← WithZero.exp_nsmul, WithZero.exp_inj] at h
    simpa [nsmul_eq_mul] using h
  have h_loc_12155 : v.valuation F (3 * x) ≤ WithZero.exp admissible_of_bounded_matrix_tests := by
    rw [Valuation.map_mul, hkx]
    exact mul_le_of_le_one_left' hV3
  have hx2 : v.valuation F (2 * x ^ 2) = WithZero.exp (2 * admissible_of_bounded_matrix_tests) := by
    rw [Valuation.map_mul, map_pow, h2, one_mul, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]
    norm_num
  have hA : admissible_of_bounded_matrix_tests < 0 → group_preserves_bilinear_form = 0 := by
    intro hk
    have hlt : v.valuation F (2 * x ^ 2 + 3 * x) < v.valuation F 2 := by
      rw [h2]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [hx2, e0, WithZero.exp_lt_exp]; omega
      · exact lt_of_le_of_lt h_loc_12155 (by rw [e0, WithZero.exp_lt_exp]; exact hk)
    have h_loc_3394 := Valuation.map_add_eq_of_lt_right _ hlt
    rw [h2, h_lt_130, e0, WithZero.exp_inj] at h_loc_3394
    exact h_loc_3394
  have hB : 0 < admissible_of_bounded_matrix_tests → group_preserves_bilinear_form = 2 * admissible_of_bounded_matrix_tests := by
    intro hk
    have hlt : v.valuation F (3 * x + 2) < v.valuation F (2 * x ^ 2) := by
      rw [hx2]
      refine Valuation.map_add_lt _ ?_ ?_
      · exact lt_of_le_of_lt h_loc_12155 (by rw [WithZero.exp_lt_exp]; omega)
      · rw [h2, e0, WithZero.exp_lt_exp]; omega
    have h_loc_3394 := Valuation.map_add_eq_of_lt_left _ hlt
    rw [← add_assoc, h_lt_130, hx2, WithZero.exp_inj] at h_loc_3394
    exact h_loc_3394
  refine ⟨fun hlt => ?_, fun hlt => ?_, fun hlt => ?_⟩
  · have hk : admissible_of_bounded_matrix_tests < 0 := by rw [hkx, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hg0 := hA hk
    refine ⟨(-translated_coordinate_estimate).toNat, by omega, ?_, ?_⟩
    · rw [hkx, WithZero.exp_inj]; omega
    have hx1 : v.valuation F     (x + 1) = 1 := by
      rw [Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hlt), map_one]
    have h_loc_10308 := congrArg (v.valuation F) (show (x + 1) ^ 2 * (y + 1) ^ 2 = 2 * x * y from hG)
    rw [Valuation.map_mul, map_pow, map_pow, hx1, one_pow, one_mul, Valuation.map_mul,
      Valuation.map_mul, h2,     one_mul] at h_loc_10308
    obtain ⟨eventually_residue_span_bound, h_loc_646⟩ := exists_valuation_eq_exp v hy
    have hy1 : v.valuation F     y = 1 := by
      rcases lt_trichotomy eventually_residue_span_bound 0 with h | h | h
      · have hy' : v.valuation   F y < v.valuation F 1 := by
          rw [h_loc_646, map_one,  e0, WithZero.exp_lt_exp]; exact h
        rw [Valuation.map_add_eq_of_lt_right _ hy', map_one, one_pow, hkx, h_loc_646,
          ← WithZero.exp_add,    e0, WithZero.exp_inj] at h_loc_10308
        omega
      · rw [h_loc_646, h]; rfl
      · have hy' : v.valuation   F 1 < v.valuation F y := by
          rw [h_loc_646, map_one,  e0, WithZero.exp_lt_exp]; exact h
        rw [Valuation.map_add_eq_of_lt_left _ hy', hkx, h_loc_646, ← WithZero.exp_add,
          ← WithZero.exp_nsmul,  WithZero.exp_inj, nsmul_eq_mul] at h_loc_10308
        push_cast at h_loc_10308
        omega
    have height_cons_one_le_sum : v.valuation F (binary_cubic_coordinates x y 0) = WithZero.exp (4 * admissible_of_bounded_matrix_tests) := by
      simp only [binary_cubic_coordinates, Matrix.cons_val_zero]
      rw [Valuation.map_mul,     Valuation.map_mul, map_pow, map_pow, h2, hy1, hkx, one_pow,
        one_mul, mul_one, ←      WithZero.exp_nsmul, nsmul_eq_mul]
      norm_num
    have hv1 : v.valuation F     (binary_cubic_coordinates x y 1) = 1 := by
      simp [binary_cubic_coordinates, h2, hy1]
    have polynomial_span_condition_holds : v.valuation F (binary_cubic_coordinates x y 2) = 1 := by
      simp [binary_cubic_coordinates, hy1, hx1]
    have h_le_6051 : v.valuation F (binary_cubic_coordinates x y 3) = 1 := by
      simp [binary_cubic_coordinates, hx1]
    have hsup : (Finset.univ.sup fun j => v.valuation F (binary_cubic_coordinates x y j)) = 1 := by
      refine le_antisymm (Finset.sup_le fun j _ => ?_) (hv1.symm.le.trans
        (Finset.le_sup (f :=     fun j => v.valuation F (binary_cubic_coordinates x y j)) (Finset.mem_univ 1)))
      fin_cases j
      · simp only [Fin.zero_eta, height_cons_one_le_sum, e0, WithZero.exp_le_exp]; omega
      · exact (show v.valuation  F (binary_cubic_coordinates x y 1) ≤ 1 from hv1.le)
      · exact (show v.valuation  F (binary_cubic_coordinates x y 2) ≤ 1 from polynomial_span_condition_holds.le)
      · exact (show v.valuation  F (binary_cubic_coordinates x y 3) ≤ 1 from h_le_6051.le)
    rw [hsup, mul_one, height_cons_one_le_sum,  WithZero.exp_inj]
    omega
  · have hk : 0 < admissible_of_bounded_matrix_tests := by rw [hkx, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hg0 := hB hk
    refine ⟨(admissible_of_bounded_matrix_tests / 2).toNat, by omega, ?_⟩
    rw [hkx, WithZero.exp_inj];  omega
  · have hk : group_preserves_bilinear_form < 0 := by rw [h_lt_130, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hx0 : admissible_of_bounded_matrix_tests = 0 := by
      rcases lt_trichotomy admissible_of_bounded_matrix_tests 0 with h | h | h
      · have := hA h; omega
      · exact h
      · have := hB h; omega
    refine ⟨(-translated_coordinate_estimate).toNat, by omega, ?_⟩
    rw [h_lt_130, WithZero.exp_inj]; omega

theorem log_norm_le_local_height {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : F) (k : ℕ) (hx : x ≠ 0) (h : v.valuation F x ≤ WithZero.exp (-(k : ℤ))) :
    (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have wed_100 : WithZero.exp (k : ℤ) ≤ v.valuation F x⁻¹ := by
    rw [map_inv₀]
    have h1 : WithZero.exp (k : ℤ) = (WithZero.exp (-(k : ℤ)))⁻¹ := by
      rw [WithZero.exp_neg, inv_inv]
    rw [h1]
    have eva_108 : WithZero.exp (-(k : ℤ)) ≠ 0 := WithZero.exp_ne_zero
    exact (inv_le_inv₀ (zero_lt_iff.mpr eva_108) (zero_lt_iff.mpr h0)).mpr h
  have hN : (1 : NNReal) < (Ideal.absNorm v.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have uniform_intermediate_valuation_condition_1 : FinitePlace.mk v x⁻¹ =
      (WithZeroMulInt.toNNReal hN.ne_zero (v.valuation F x⁻¹) : ℝ) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  have hmono := (WithZeroMulInt.toNNReal_strictMono hN).monotone wed_100
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : WithZeroMulInt.toNNReal hN.ne_zero (WithZero.exp (k : ℤ)) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ k := by
    rw [WithZeroMulInt.toNNReal_neg_apply hN.ne_zero (x := WithZero.exp (k : ℤ))
      (by exact WithZero.coe_ne_zero)]
    exact zpow_natCast _ k
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at hmono
  have hle : ((Ideal.absNorm v.asIdeal : ℝ)) ^ k ≤ FinitePlace.mk v x⁻¹ := by
    rw [uniform_intermediate_valuation_condition_1]; exact_mod_cast hmono
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    have : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hN
    linarith
  calc (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      = Real.log ((Ideal.absNorm v.asIdeal : ℝ) ^ k) := by rw [Real.log_pow]
    _ ≤ Real.log (FinitePlace.mk v x⁻¹) := Real.log_le_log (pow_pos hpos k) hle
    _ ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
        rw [Real.posLog_apply]; exact le_max_right _ _

theorem place_count_mul_le_height {F : Type} [Field F] [NumberField F] (x : F) (k : ℕ)
    (P : HeightOneSpectrum (𝓞 F) → Prop) (hx : x ≠ 0)
    (hP : ∀ v, P v → v.valuation F x ≤ WithZero.exp (-(k : ℤ))) :
    (k : ℝ) * count_1 P ≤ logHeight₁ x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using zero_le_logHeight₁ x
  set g : FinitePlace F → ℝ := fun w => Real.posLog (w x⁻¹) with h_arg_10410
  set f : FinitePlace F → ℝ := fun w =>
    if P w.maximalIdeal then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_arg_849
  have hfg : ∀ w, (k : ℝ) * f w ≤ g w := by
    intro w
    simp only [h_arg_849, h_arg_10410]
    split_ifs with hp
    · have := log_norm_le_local_height w.maximalIdeal x k hx (hP _ hp)
      rwa [FinitePlace.mk_maximalIdeal] at this
    · simp [Real.posLog_nonneg]
  have h_loc_15643 : ∀ w, f w ≠ 0 → 0 < f w := by
    intro w hw
    simp only [h_arg_849] at hw ⊢
    split_ifs at hw ⊢ with hp
    · apply Real.log_pos
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    · exact absurd rfl hw
  have hgs : (Function.support g).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    apply hw
    simp only [h_arg_10410]
    rw [h1, Real.posLog_one]
  have pairing_sub_left : (Function.support fun w => (k : ℝ) * f w).Finite := by
    refine hgs.subset ?_
    intro w hw
    simp only [Function.mem_support] at hw ⊢
    have h1 : 0 < f w := h_loc_15643 w (right_ne_zero_of_mul hw)
    have h2 := hfg w
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h3 : 0 < (k : ℝ) * f w := mul_pos hk' h1
    intro h0
    linarith
  have h_loc_18314 : count_1 P = ∑ᶠ w, f w := by
    unfold count_1
    simp_rw [finsum_eq_if]
    exact (finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F))).symm
  have h_loc_1904 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  calc (k : ℝ) * count_1 P = ∑ᶠ w, (k : ℝ) * f w := by rw [h_loc_18314, mul_finsum]
    _ ≤ ∑ᶠ w, g w := finsum_le_finsum pairing_sub_left hgs hfg
    _ ≤ logHeight₁ x⁻¹ := by
        rw [NumberField.logHeight₁_eq]
        linarith
    _ = logHeight₁ x := logHeight₁_inv x

theorem quadratic_log_height_bound_1 (F : Type) [Field F] [NumberField F] :
    ∃ C : ℝ, ∀ x : F, logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + C := by
  refine ⟨2 * ((totalWeight F : ℝ) * Real.log 2) + 2 * logHeight₁ (2 : F) + logHeight₁ (3 : F),
    fun x => ?_⟩
  have e : (2 : F) * x ^ 2 + 3 * x + 2 = x * (2 * x + 3) + 2 := by ring
  rw [e]
  have h1 := logHeight₁_add_le (x * (2 * x + 3)) (2 : F)
  have h2 := logHeight₁_mul_le x (2 * x + 3)
  have h3 := logHeight₁_add_le (2 * x) (3 : F)
  have h4 := logHeight₁_mul_le (2 : F) x
  linarith

theorem prime_count_mono {F : Type} [Field F] [NumberField F]
    (P Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : {v | Q v}.Finite) (h : ∀ v, P v → Q v) :
    count_1 P ≤ count_1 Q := by
  have hP : {v | P v}.Finite := hQ.subset fun v wed_100 => h v wed_100
  have hd : Disjoint {v | P v} ({v | Q v} \ {v | P v}) := Set.disjoint_sdiff_right
  have hu : {v | P v} ∪ ({v | Q v} \ {v | P v}) = {v | Q v} :=
    Set.union_sdiff_cancel fun v wed_100 => h v wed_100
  have e := finsum_mem_union
    (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal)) hd hP
    (hQ.subset Set.sdiff_subset)
  rw [hu] at e
  have h0 : 0 ≤ ∑ᶠ (v) (_ : v ∈ {v | Q v} \ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  change ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ (v) (_ : v ∈ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal)
  linarith

theorem place_count_union_le {F : Type} [Field F] [NumberField F] (P Q : HeightOneSpectrum (𝓞 F) → Prop)
    (hP : {v | P v}.Finite) (hQ : {v | Q v}.Finite) :
    count_1 (fun v => P v ∨ Q v) ≤ count_1 P + count_1 Q := by
  have e := finsum_mem_union_inter
    (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal)) hP hQ
  have h0 : 0 ≤ ∑ᶠ (v) (_ : v ∈ {v | P v} ∩ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  change ∑ᶠ (v) (_ : v ∈ {v | P v} ∪ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) +
      ∑ᶠ (v) (_ : v ∈ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal)
  linarith

theorem finite_valuation_support_2 {F : Type} [Field F] [NumberField F] (x : F) (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v wed_100
  have h0 : 0 < v.valuation F x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  rcases lt_or_gt_of_ne wed_100 with h | h
  · right
    show 1 < v.valuation F x⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ h0).2 h
  · exact Or.inl h

theorem coordinate_prime_count_bound (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) :
    ∃ C : ℝ, ∀ x y : F, x ≠ 0 → y ≠ 0 → map_111 x y → 2 * x ^ 2 + 3 * x + 2 ≠ 0 → integral_outside_places_2 S (binary_cubic_coordinates x y) →
      count_1 (fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + C := by
  obtain ⟨C1, integral_finset⟩ := quadratic_log_height_bound_1 F
  obtain ⟨A, hA⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1) := ⟨_, fun v => Iff.rfl⟩
  have h_finite_2 : {v | A v}.Finite :=
    (hS.union (finite_valuation_support_2 (2 : F) two_ne_zero)).subset fun v wed_100 => (hA v).1 wed_100
  refine ⟨count_1 A + C1 / 2, ?_⟩
  intro x y hx hy hG hg h_loc_9582
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v wed_100 => by
    rw [hA, not_or, not_not] at wed_100; exact wed_100
  obtain ⟨Z, int_109⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨local_subgroup_bound, h_loc_3456⟩ : ∃ local_subgroup_bound : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, local_subgroup_bound v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have h_le_452 : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v wed_100
    obtain ⟨h_lt_65, hlt⟩ := (int_109 v).1 wed_100
    obtain ⟨h_mem_1658, h2⟩ := hoff v h_lt_65
    obtain ⟨m, hm, hxm, h_ne_88⟩ := (local_quadratic_order_estimate v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at h_ne_88
      exact h_loc_9582 v h_mem_1658 h_ne_88
    rw [hxm, WithZero.exp_le_exp]
    omega
  have hPb : ∀ v, Pl v → v.valuation F x⁻¹ ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v wed_100
    obtain ⟨h_lt_65, hlt⟩ := (hPl v).1 wed_100
    obtain ⟨h_mem_1658, h2⟩ := hoff v h_lt_65
    obtain ⟨m, hm, hxm⟩ := (local_quadratic_order_estimate v x y hx hy hG h2 hg).2.1 hlt
    rw [map_inv₀, hxm, ← WithZero.exp_neg, WithZero.exp_le_exp]
    omega
  have h_loc_1919 : ∀ v, local_subgroup_bound v → v.valuation F (2 * x ^ 2 + 3 * x + 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v wed_100
    obtain ⟨h_lt_65, hlt⟩ := (h_loc_3456 v).1 wed_100
    obtain ⟨h_mem_1658, h2⟩ := hoff v h_lt_65
    obtain ⟨m, hm, hgm⟩ := (local_quadratic_order_estimate v x y hx hy hG h2 hg).2.2 hlt
    rw [hgm, WithZero.exp_le_exp]
    omega
  have h_loc_5869 := place_count_mul_le_height x 4 Z hx h_le_452
  have h_loc_21733 := place_count_mul_le_height x⁻¹ 2 Pl (inv_ne_zero hx) hPb
  have combine_polynomial_atlases := place_count_mul_le_height _ 2 local_subgroup_bound hg h_loc_1919
  rw [logHeight₁_inv] at h_loc_21733
  have hI := integral_finset x
  have hxf := finite_valuation_support_2 x hx
  have h_loc_4560 : {v | Z v}.Finite := hxf.subset fun v wed_100 => ne_of_lt ((int_109 v).1 wed_100).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v wed_100 => ne_of_gt ((hPl v).1 wed_100).2
  have hGf : {v | local_subgroup_bound v}.Finite :=
    (finite_valuation_support_2 _ hg).subset fun v wed_100 => ne_of_lt ((h_loc_3456 v).1 wed_100).2
  have h_finite_106 : {v | Pl v ∨ local_subgroup_bound v}.Finite := (hPf.union hGf).subset fun v wed_100 => wed_100
  have h_finite_112 : {v | Z v ∨ (Pl v ∨ local_subgroup_bound v)}.Finite := (h_loc_4560.union h_finite_106).subset fun v wed_100 => wed_100
  have h_finite_111 : {v | A v ∨ (Z v ∨ (Pl v ∨ local_subgroup_bound v))}.Finite := (h_finite_2.union h_finite_112).subset fun v wed_100 => wed_100
  have hcov : ∀ v, (1 < v.valuation F x ∨ v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) →
      A v ∨ (Z v ∨ (Pl v ∨ local_subgroup_bound v)) := by
    intro v wed_100
    by_cases h_lt_65 : A v
    · exact Or.inl h_lt_65
    right
    rcases wed_100 with h | h
    · exact Or.inr (Or.inl ((hPl v).2 ⟨h_lt_65, h⟩))
    · rw [Valuation.map_mul] at h
      by_cases hx1 : v.valuation F x < 1
      · exact Or.inl ((int_109 v).2 ⟨h_lt_65, hx1⟩)
      · refine Or.inr (Or.inr ((h_loc_3456 v).2 ⟨h_lt_65, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := prime_count_mono _ _ h_finite_111 hcov
  have h2 := place_count_union_le A _ h_finite_2 h_finite_112
  have h3 := place_count_union_le Z _ h_loc_4560 h_finite_106
  have h4 := place_count_union_le Pl local_subgroup_bound hPf hGf
  push_cast at h_loc_5869 h_loc_21733 combine_polynomial_atlases
  linarith

def integral_test_polynomial : Polynomial ℤ :=
  Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2
    + Polynomial.C 2 * Polynomial.X + Polynomial.C 0

theorem cubic_polynomial_expansion : integral_test_polynomial.map (Int.castRingHom ℚ) =
    Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2
      + Polynomial.C 2 * Polynomial.X + Polynomial.C 0 := by
  simp [integral_test_polynomial, Polynomial.C_ofNat]

theorem rational_cubic_degree_eq_three : (integral_test_polynomial.map (Int.castRingHom ℚ)).natDegree = 3 := by
  rw [cubic_polynomial_expansion]
  exact Polynomial.natDegree_cubic (by norm_num)

theorem rational_cubic_separable : (integral_test_polynomial.map (Int.castRingHom ℚ)).Separable := by
  rw [cubic_polynomial_expansion]
  refine ⟨Polynomial.C (-9 / 7) * Polynomial.X + Polynomial.C (-18 / 7),
    Polynomial.C (3 / 7) * Polynomial.X ^ 2 + Polynomial.C (15 / 14) * Polynomial.X
      + Polynomial.C (1 / 2), ?_⟩
  apply Polynomial.funext
  intro r
  simp
  ring

theorem cubic_coeff_abs_le_three : ∀ i, |integral_test_polynomial.coeff i| ≤ ((3 : ℕ) : ℤ) := by
  intro i
  simp only [integral_test_polynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> (try omega) <;> norm_num

theorem aeval_factored_cubic {F : Type} [Field F] [CharZero F] (x : F) :
    Polynomial.aeval x (integral_test_polynomial.map (Int.castRingHom ℚ)) = x * (2 * x ^ 2 + 3 * x + 2) := by
  rw [cubic_polynomial_expansion]
  simp
  ring

theorem quadratic_prime_support_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (hA : polynomial_bound_spec_2 A) (F : Type) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    ∃ B : ℝ, ∀ x y : F, x ≠ 0 → y ≠ 0 → map_111 x y → 2 * x ^ 2 + 3 * x + 2 ≠ 0 →
      integral_outside_places_2 S (binary_cubic_coordinates x y) → logHeight₁ x ≤ B := by
  obtain ⟨C, hC⟩ := coordinate_prime_count_bound F S hS
  have h_loc_9470 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨36 / 5 * (C + (finrank ℚ F : ℝ) *
    ((A integral_test_polynomial.natDegree 3 (finrank ℚ F) 8 : ℝ) * (1 + Real.log |(discr F : ℝ)|))),
    fun x y hx hy hG hg hO => ?_⟩
  have h1 := hC x y hx hy hG hg hO
  have eva_108 : Polynomial.aeval x (integral_test_polynomial.map (Int.castRingHom ℚ)) ≠ 0 := by
    rw [aeval_factored_cubic]
    exact mul_ne_zero hx hg
  have h2 := hA integral_test_polynomial rational_cubic_separable 3 (finrank ℚ F) 8 cubic_coeff_abs_le_three F rfl x eva_108
  rw [rational_cubic_degree_eq_three, aeval_factored_cubic] at h2
  unfold ht at h2
  have key := mul_le_mul_of_nonneg_right h2 h_loc_9470.le
  rw [mul_assoc, div_mul_cancel₀ _ h_loc_9470.ne', add_mul, div_mul_cancel₀ _ h_loc_9470.ne'] at key
  have hc : ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 := by norm_num
  rw [hc] at key
  linarith

theorem finite_curve_fiber {K : Type} [Field K] [CharZero K] (x : K) :
    {y : K | map_111 x y}.Finite := by
  let q : Polynomial K := Polynomial.C ((x + 1) ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (2 * (x + 1) ^ 2 - 2 * x) * Polynomial.X + Polynomial.C ((x + 1) ^ 2)
  have exi_115 : ∀ y, q.eval y = (x + 1) ^ 2 * (y + 1) ^ 2 - 2 * x * y := by
    intro y
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have hq : q ≠ 0 := by
    intro h0
    have e0 := exi_115 0
    have e1 := exi_115 1
    rw [h0, Polynomial.eval_zero] at e0 e1
    have hx2 : (x + 1) ^ 2 = 0 := by linear_combination -e0
    have hx1 : x + 1 = 0 := by simpa using hx2
    have hx : x = -1 := by linear_combination hx1
    subst hx
    norm_num at e1
  refine (q.roots.toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_ofPred_eq, map_111] at hy
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hq, Polynomial.IsRoot.def, exi_115]
  linear_combination hy

theorem finite_quadratic_roots {K : Type} [Field K] [CharZero K] :
    {x : K | 2 * x ^ 2 + 3 * x + 2 = 0}.Finite := by
  let q : Polynomial K := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X
    + Polynomial.C 2
  have exi_115 : ∀ x, q.eval x = 2 * x ^ 2 + 3 * x + 2 := by
    intro x
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
  have hq : q ≠ 0 := by
    intro h0
    have e0 := exi_115 0
    rw [h0, Polynomial.eval_zero] at e0
    norm_num at e0
  refine (q.roots.toFinset.finite_toSet).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hq, Polynomial.IsRoot.def, exi_115]
  exact hx


theorem finite_integral_curve_points (A : ℕ → ℕ → ℕ → ℕ → ℕ) (hA : polynomial_bound_spec_2 A) (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    {p : F × F | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ map_111 p.1 p.2 ∧ integral_outside_places_2 S (binary_cubic_coordinates p.1 p.2)}.Finite := by
  obtain ⟨B, hB⟩ := quadratic_prime_support_bound A hA F S hS
  have hX : {x : F | logHeight₁ x ≤ B ∨ 2 * x ^ 2 + 3 * x + 2 = 0}.Finite :=
    ((NumberField.finite_setOfPred_logHeight₁_le F B).union finite_quadratic_roots).subset
      fun x hx => hx
  refine (hX.biUnion fun x _ => (Set.finite_singleton x).prod (finite_curve_fiber x)).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hG, hO⟩
  refine Set.mem_biUnion (x := x) ?_ (Set.mk_mem_prod rfl hG)
  by_cases hg : 2 * x ^ 2 + 3 * x + 2 = 0
  · exact Or.inr hg
  · exact Or.inl (hB x y hx hy hG hg hO)

theorem finite_scaled_coordinate_descent {F K : Type} [Field F] [Field K] (ι : F →+* K) (T : Set (K × K))
    (hT : T.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ ∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), (X, Y) ∈ T ∧
      ∀ j, ι (s (σ j)) = lam * binary_cubic_coordinates X Y j}.Finite := by
  have hfin : ((Set.univ : Set (Equiv.Perm (Fin 4))) ×ˢ T).Finite := Set.finite_univ.prod hT
  refine Set.Finite.of_finite_image (f := fun (s : Fin 4 → F) (k : Fin 4) => ι (s k))
    ((hfin.image (fun q : Equiv.Perm (Fin 4) × (K × K) => fun k =>
      (binary_cubic_coordinates q.2.1 q.2.2 (q.1.symm 0))⁻¹ * binary_cubic_coordinates q.2.1 q.2.2 (q.1.symm k))).subset ?_) ?_
  · rintro _ ⟨s, ⟨h0, σ, X, Y, lam, hXY, hs⟩, rfl⟩
    refine ⟨(σ, (X, Y)), ⟨Set.mem_univ _, hXY⟩, ?_⟩
    have h_loc_23187 := hs (σ.symm 0)
    rw [Equiv.apply_symm_apply, h0, map_one] at h_loc_23187
    have hl : lam = (binary_cubic_coordinates X Y (σ.symm 0))⁻¹ := eq_inv_of_mul_eq_one_left h_loc_23187.symm
    funext k
    have hk := hs (σ.symm k)
    rw [Equiv.apply_symm_apply] at hk
    simp only [hk, hl]
  · intro a _ b _ hab
    funext k
    exact ι.injective (congrFun hab k)

theorem finite_normalized_coordinate_family {F : Type} [Field F] (G : Set (F × F)) (hG : G.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ ∃ (π : Equiv.Perm (Fin 4)) (c : F) (p : F × F), p ∈ G ∧
      ∀ j, s (π j) = c * binary_cubic_coordinates p.1 p.2 j}.Finite := by
  have hfin : ((Set.univ : Set (Equiv.Perm (Fin 4))) ×ˢ G).Finite := Set.finite_univ.prod hG
  refine (hfin.image (fun q : Equiv.Perm (Fin 4) × (F × F) => fun k =>
      (binary_cubic_coordinates q.2.1 q.2.2 (q.1.symm 0))⁻¹ * binary_cubic_coordinates q.2.1 q.2.2 (q.1.symm k))).subset ?_
  rintro s ⟨h0, π, c, p, hp, hs⟩
  refine ⟨(π, p), ⟨Set.mem_univ _, hp⟩, ?_⟩
  have h_loc_23187 := hs (π.symm 0)
  rw [Equiv.apply_symm_apply, h0] at h_loc_23187
  have hc : c = (binary_cubic_coordinates p.1 p.2 (π.symm 0))⁻¹ := eq_inv_of_mul_eq_one_left h_loc_23187.symm
  funext k
  have hk := hs (π.symm k)
  rw [Equiv.apply_symm_apply] at hk
  simp only [hk, hc]

theorem finite_normalized_quadruples {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (T : Set (K × K))
    (G : Set (F × F)) (hT : T.Finite) (hG : G.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ (∀ j, s j ≠ 0) ∧
      ((∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), (X, Y) ∈ T ∧ ∀ j, ι (s (σ j)) = lam * binary_cubic_coordinates X Y j) ∨
        ∃ (π : Equiv.Perm (Fin 4)) (c : F) (p : F × F), p ∈ G ∧ ∀ j, s (π j) = c * binary_cubic_coordinates p.1 p.2 j)}.Finite := by
  refine ((finite_scaled_coordinate_descent ι T hT).union (finite_normalized_coordinate_family G hG)).subset ?_
  rintro s ⟨h0, -, h | h⟩
  · exact Or.inl ⟨h0, h⟩
  · exact Or.inr ⟨h0, h⟩

end number_field_finiteness_condition_holds

theorem number_field_finiteness_condition_holds : number_field_finiteness_condition_1 := by
  intro A hA F _ _ S i hS
  refine (number_field_finiteness_condition_holds.finite_normalized_quadruples (algebraMap F (AlgebraicClosure F)) _ _
    (number_field_finiteness_condition_holds.finite_exceptional_curve_points (AlgebraicClosure F))
    (number_field_finiteness_condition_holds.finite_integral_curve_points A hA F S hS)).subset ?_
  rintro s ⟨h0, hP, hY, hloc⟩
  have eva_108 : ∀ j, algebraMap F (AlgebraicClosure F) (s j) ≠ 0 := fun j =>
    (map_ne_zero _).2 (hP.2.1 j)
  obtain ⟨σ, X, Y, lam, hX, h_mem_1528, hl, hG, hs⟩ := number_field_finiteness_condition_holds.exists_scaled_binary_cubic_coordinates _ _ eva_108 hY
  refine ⟨h0, hP.2.1, ?_⟩
  have hF : ∀ j, lam * number_field_finiteness_condition_holds.binary_cubic_coordinates X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)) :=
    fun j => ⟨s (σ j), hs j⟩
  rcases number_field_finiteness_condition_holds.binary_cubic_range_dichotomy _ X Y lam hX h_mem_1528 hl hG hF with hW | hL
  · obtain ⟨hx, hy⟩ := number_field_finiteness_condition_holds.binary_cubic_descent_of_range _ X Y lam hX h_mem_1528 hl hG hF hW
    by_cases hE : X ^ 8 = 1 ∨ Y ^ 8 = 1
    · exact Or.inl ⟨σ, X, Y, lam, ⟨hX, h_mem_1528, hG, Or.inr hE⟩, hs⟩
    · rw [not_or] at hE
      obtain ⟨x, rfl⟩ := hx.resolve_right hE.1
      obtain ⟨y, rfl⟩ := hy.resolve_right hE.2
      obtain ⟨π, c, x', y', hπ, hc, hx', hy', hg, hs'⟩ := number_field_finiteness_condition_holds.binary_cubic_coordinates_descent _ s σ x y lam
        (by rintro rfl; exact hX (map_zero _)) (by rintro rfl; exact h_mem_1528 (map_zero _)) hl hG hs i
      exact Or.inr ⟨π, c, (x', y'),
        ⟨hx', hy', hg, number_field_finiteness_condition_holds.binary_cubic_local_condition S s π c x' y' i hπ hc hs' hloc⟩, hs'⟩
  · exact Or.inl ⟨σ, X, Y, lam, ⟨hX, h_mem_1528, hG, Or.inl hL⟩, hs⟩

end w_arith.LevelSeven_1.Field

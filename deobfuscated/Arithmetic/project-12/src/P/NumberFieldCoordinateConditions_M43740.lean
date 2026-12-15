import P.ParameterFamilyControl_M87680

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom
open Classical

namespace singular_value_mem_ideal_sq

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

lemma eq_lex_coordinates_of_ne_zero (x : Γ) (hx : x ≠ 0) : x = mk (eta_100 x) (-sum_109 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, eta_100, sum_109]

lemma exists_subobject_with_dyadic_bound (r r' : ℝ) (n n' : ℤ) : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

lemma compatible_correspondences_mul (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

lemma mk_zero_zero_1 : mk 0 0 = 1 := rfl

lemma eq_one_of_frame_mul_eq (x : Γ) (hx : x ≠ 0) (h1 : eta_100 x = 0) (h2 : sum_109 x = 0) : x = 1 := by
  rw [eq_lex_coordinates_of_ne_zero x hx, h1, h2]; rfl

lemma valuation_add_sq_le {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (a ^ 2) ≤ m)
    (hb : w (b ^ 2) ≤ m) : w ((a + b) ^ 2) ≤ m := by
  rw [map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) hb
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) ha

lemma le_sqrt_mul_rpow_of_sq_le {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h

structure PeriodUniformization (F : Type) where
  A : F
  B : F
  C : F

section
variable {F : Type} [Field F] (t : F)

def val (x : PeriodUniformization F) : F := x.A ^ 2 + t * x.B ^ 2 + 2 * x.C
def tensor_sum_mem_of_mul_left (x y : PeriodUniformization F) : PeriodUniformization F := ⟨x.A * y.A + t * x.B * y.B, x.A * y.B + y.A * x.B,
  -(2 * (t * x.A * y.A * x.B * y.B)) + x.C * (y.A ^ 2 + t * y.B ^ 2) + y.C * (x.A ^ 2 + t * x.B ^ 2)
    + 2 * (x.C * y.C)⟩
def period_uniformization_trans (x y : PeriodUniformization F) : PeriodUniformization F := ⟨x.A + y.A, x.B + y.B, x.C + y.C - x.A * y.A - t * x.B * y.B⟩
def Le (w : Valuation F Γ) (x : PeriodUniformization F) (m : Γ) : Prop :=
  w (x.A ^ 2) ≤ m ∧ w (t * x.B ^ 2) ≤ m ∧ w x.C ≤ m

lemma residue_congr_mul (x y : PeriodUniformization F) : val t (tensor_sum_mem_of_mul_left t x y) = val t x * val t y := by
  unfold val tensor_sum_mem_of_mul_left; ring
lemma has_value_at_add (x y : PeriodUniformization F) : val t (period_uniformization_trans t x y) = val t x + val t y := by
  unfold val period_uniformization_trans; ring

variable {t}

lemma family_action_mul (w : Valuation F Γ) (a b : F) : w ((a * b) ^ 2) = w (a ^ 2) * w (b ^ 2) := by
  rw [mul_pow, map_mul]

lemma weighted_square_add_le (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (t * a ^ 2) ≤ m)
    (hb : w (t * b ^ 2) ≤ m) : w (t * (a + b) ^ 2) ≤ m := by
  rw [map_mul, map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) _) hb
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) _) ha

lemma set_lintegral_le_mul_of_subset (w : Valuation F Γ) (h2 : w 2 ≤ 1) (x y : PeriodUniformization F) (m n : Γ) (hx : Le t w x m)
    (hy : Le t w y n) : Le t w (tensor_sum_mem_of_mul_left t x y) (m * n) := by
  obtain ⟨xa, filtration_height_data, definable_exists_of_reindexing⟩ := hx
  obtain ⟨distinguished_group_element, yb, derivation_expansion_with_integral_remainder⟩ := hy
  have e1 : w ((x.A * y.A) ^ 2) ≤ m * n := by rw [family_action_mul]; exact mul_le_mul' xa distinguished_group_element
  have e2 : w ((t * x.B * y.B) ^ 2) ≤ m * n := by
    have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' filtration_height_data yb
  have spe_100 : w (t * (x.A * y.B) ^ 2) ≤ m * n := by
    have : t * (x.A * y.B) ^ 2 = x.A ^ 2 * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' xa yb
  have finite_prime_condition_of_max_valuation_diff : w (t * (y.A * x.B) ^ 2) ≤ m * n := by
    have : t * (y.A * x.B) ^ 2 = (t * x.B ^ 2) * y.A ^ 2 := by ring
    rw [this, map_mul]; exact mul_le_mul' filtration_height_data distinguished_group_element
  have integral_polynomial_hypothesis_of_aux_conditions : w (t * x.A * y.A * x.B * y.B) ≤ m * n := by
    have h : w (t * x.A * y.A * x.B * y.B) ^ 2 ≤ (m * n) ^ 2 := by
      have : (t * x.A * y.A * x.B * y.B) ^ 2 =
          x.A ^ 2 * (t * x.B ^ 2) * (y.A ^ 2 * (t * y.B ^ 2)) := by
        ring
      rw [← map_pow, this, Valuation.map_mul w (x.A ^ 2 * (t * x.B ^ 2)),
        Valuation.map_mul w (x.A ^ 2),
        Valuation.map_mul w (y.A ^ 2), mul_pow, sq m, sq n]
      exact mul_le_mul' (mul_le_mul' xa filtration_height_data) (mul_le_mul' distinguished_group_element yb)
    exact le_sqrt_mul_rpow_of_sq_le h
  have two : ∀ e : F, w (2 * e) ≤ w e := fun e => by
    rw [map_mul]; exact mul_le_of_le_one_left' h2
  refine ⟨valuation_add_sq_le w _ _ _ e1 e2, weighted_square_add_le w _ _ _ spe_100 finite_prime_condition_of_max_valuation_diff, ?_⟩
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [Valuation.map_neg]; exact le_trans (two _) integral_polynomial_hypothesis_of_aux_conditions
  · rw [map_mul]; exact mul_le_mul' definable_exists_of_reindexing (w.map_add_le distinguished_group_element yb)
  · rw [map_mul, mul_comm m n]; exact mul_le_mul' derivation_expansion_with_integral_remainder (w.map_add_le xa filtration_height_data)
  · exact le_trans (two _) (by rw [map_mul]; exact mul_le_mul' definable_exists_of_reindexing derivation_expansion_with_integral_remainder)

lemma lintegral_le_of_exceptional_set (w : Valuation F Γ) (_h2 : w 2 ≤ 1) (x y : PeriodUniformization F) (m : Γ) (hx : Le t w x m)
    (hy : Le t w y m) : Le t w (period_uniformization_trans t x y) m := by
  obtain ⟨xa, filtration_height_data, definable_exists_of_reindexing⟩ := hx
  obtain ⟨distinguished_group_element, yb, derivation_expansion_with_integral_remainder⟩ := hy
  refine ⟨valuation_add_sq_le w _ _ _ xa distinguished_group_element, weighted_square_add_le w _ _ _ filtration_height_data yb, ?_⟩
  have hA : w (x.A * y.A) ≤ m := by
    have h : w (x.A * y.A) ^ 2 ≤ m ^ 2 := by
      rw [← map_pow, mul_pow, Valuation.map_mul w (x.A ^ 2), sq m]; exact mul_le_mul' xa distinguished_group_element
    exact le_sqrt_mul_rpow_of_sq_le h
  have hB : w (t * x.B * y.B) ≤ m := by
    have h : w (t * x.B * y.B) ^ 2 ≤ m ^ 2 := by
      have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
      rw [← map_pow, this, Valuation.map_mul w (t * x.B ^ 2), sq m]; exact mul_le_mul' filtration_height_data yb
    exact le_sqrt_mul_rpow_of_sq_le h
  show w (x.C + y.C - x.A * y.A - t * x.B * y.B) ≤ m
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine w.map_add_le (w.map_add_le (w.map_add_le definable_exists_of_reindexing derivation_expansion_with_integral_remainder) ?_) ?_
  · rw [Valuation.map_neg]; exact hA
  · rw [Valuation.map_neg]; exact hB

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

lemma valuation_scalar_1 (a ρ s : K) (hs : s ≠ 0) : H.v a ρ (ι s) = mk (Real.log ‖s‖) 0 := by
  have h0 : H.v a ρ (ι s) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs
  rw [eq_lex_coordinates_of_ne_zero _ h0, H.norm, H.real, neg_zero]

lemma valuation_scalar_mono (a ρ s s' : K) (h : ‖s‖ ≤ ‖s'‖) : H.v a ρ (ι s) ≤ H.v a ρ (ι s') := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  have hs' : s' ≠ 0 := by
    intro h'; rw [h', norm_zero] at h; exact hs (norm_le_zero_iff.mp h)
  rw [valuation_scalar_1 H a ρ s hs, valuation_scalar_1 H a ρ s' hs', exists_subobject_with_dyadic_bound]
  rcases (Real.log_le_log (norm_pos_iff.mpr hs) h).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

lemma constant_valuation_strict_mono (a ρ s s' : K) (h : ‖s‖ < ‖s'‖) : H.v a ρ (ι s) < H.v a ρ (ι s') := by
  have hs' : s' ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    have eva_108 : H.v a ρ (ι s') ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K F)).mpr hs')
    exact zero_lt_iff.mpr eva_108
  rw [valuation_scalar_1 H a ρ s hs, valuation_scalar_1 H a ρ s' hs']
  apply lt_of_not_ge
  rw [exists_subobject_with_dyadic_bound]
  have := Real.log_lt_log (norm_pos_iff.mpr hs) h
  rintro (h1 | ⟨h1, -⟩) <;> linarith

lemma constant_valuation_le_one (a ρ s : K) (h : ‖s‖ ≤ 1) : H.v a ρ (ι s) ≤ 1 := by
  simpa using valuation_scalar_mono H a ρ s 1 (by simpa using h)

lemma valuation_constant_lt_one_1 (a ρ s : K) (h : ‖s‖ < 1) : H.v a ρ (ι s) < 1 := by
  simpa using constant_valuation_strict_mono H a ρ s 1 (by simpa using h)

lemma valuation_scalar_eq_one_1 (a ρ s : K) (h : ‖s‖ = 1) : H.v a ρ (ι s) = 1 := by
  have hs : s ≠ 0 := by rintro rfl; simp at h
  rw [valuation_scalar_1 H a ρ s hs, h, Real.log_one, mk_zero_zero_1]

lemma valuation_normalized_coordinate_1 (a ρ : K) (hA : SmallRangeSequence c a ρ) : H.v a ρ ((z - ι a) / ι ρ) = 1 := by
  have := H.pow_dvd_of_mem_sup_span a ρ hA Polynomial.X
  rwa [Polynomial.aeval_X, Polynomial.support_X (R := PadicAlgCl p), Finset.sup_singleton,
    Polynomial.coeff_X_one,
    map_one, map_one] at this

lemma valuation_sub_center_eq_radius (a ρ : K) (hA : SmallRangeSequence c a ρ) : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  rw [← mul_div_cancel₀ (z - ι a) hρ, map_mul, valuation_normalized_coordinate_1 H a ρ hA, mul_one]

lemma center_and_radius_le_linear_value (a ρ r : K) (hA : SmallRangeSequence c a ρ) :
    H.v a ρ (ι (a - r)) ≤ H.v a ρ (z - ι r) ∧ H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι r) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  set P : Polynomial K := Polynomial.C ρ * Polynomial.X + Polynomial.C (a - r) with h_loc_20177
  have hP : Polynomial.aeval ((z - ι a) / ι ρ) P = z - ι r := by
    simp only [h_loc_20177, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_sub]
    rw [mul_div_cancel₀ _ hρ]; ring
  have hg := H.pow_dvd_of_mem_sup_span a ρ hA P
  rw [hP] at hg
  have c0 : P.coeff 0 = a - r := by simp [h_loc_20177]
  have c1 : P.coeff 1 = ρ := by simp [h_loc_20177]
  constructor
  · by_cases h0 : a - r = 0
    · rw [h0, map_zero, map_zero]; exact zero_le
    have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c0]; exact h0))
    rw [hg]; simp only [c0] at this; exact this
  · have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c1]; exact hA.2.1))
    rw [hg]; simp only [c1] at this; exact this

lemma valuation_embedded_scalar_eq_one (b : K) (hb : GeneratedFunctionAlgebra c b) (s : K) (hs : s ≠ 0) : H.u b (ι s) = 1 :=
  eq_one_of_frame_mul_eq _ (by rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs)
    ((H.place b hb).1.1 _) ((H.place b hb).1.2 s)

lemma embedded_value_le_one (b : K) (hb : GeneratedFunctionAlgebra c b) (s : K) : H.u b (ι s) ≤ 1 := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  · exact (valuation_embedded_scalar_eq_one H b hb s hs).le

lemma sum_compl_eq_zero_of_nonneg : sum_109 (0 : Γ) = 0 := by simp [sum_109]

lemma valuation_coordinate_sub_center (b : K) (hb : GeneratedFunctionAlgebra c b) : H.u b (z - ι b) = mk 0 (-1) := by
  have h1 := (H.place b hb).2
  have h0 : H.u b (z - ι b) ≠ 0 := by
    intro h; rw [h, sum_compl_eq_zero_of_nonneg] at h1; exact absurd h1 (by norm_num)
  rw [eq_lex_coordinates_of_ne_zero _ h0, (H.place b hb).1.1, h1]

lemma center_difference_lt_one (b : K) (hb : GeneratedFunctionAlgebra c b) : H.u b (z - ι b) < 1 := by
  rw [valuation_coordinate_sub_center H b hb, ← mk_zero_zero_1]
  apply lt_of_not_ge
  rw [exists_subobject_with_dyadic_bound]
  rintro (h | ⟨-, h⟩) <;> norm_num at h

lemma valuation_coordinate_le_one (b : K) (hb : GeneratedFunctionAlgebra c b) : H.u b z ≤ 1 := by
  have := (H.u b).map_add_le (center_difference_lt_one H b hb).le (embedded_value_le_one H b hb b)
  rwa [sub_add_cancel] at this

lemma other_center_difference_eq_one (b : K) (hb : GeneratedFunctionAlgebra c b) (r : K) (hr : r ≠ b) : H.u b (z - ι r) = 1 := by
  have : z - ι r = (z - ι b) + ι (b - r) := by rw [map_sub]; ring
  rw [this, (H.u b).map_add_eq_of_lt_right, valuation_embedded_scalar_eq_one H b hb _ (sub_ne_zero.mpr hr.symm)]
  rw [valuation_embedded_scalar_eq_one H b hb _ (sub_ne_zero.mpr hr.symm)]
  exact center_difference_lt_one H b hb

lemma valuation_le_one_of_weighted_square (b : K) (hb : GeneratedFunctionAlgebra c b) (B : F) (h : H.u b ((z - ι b) * B ^ 2) ≤ 1) : H.u b B ≤ 1 := by
  by_cases hB : B = 0
  · rw [hB, map_zero]; exact zero_le
  have h0 : H.u b B ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hB
  rw [map_mul, map_pow, valuation_coordinate_sub_center H b hb, eq_lex_coordinates_of_ne_zero _ h0, (H.place b hb).1.1, sq, compatible_correspondences_mul, compatible_correspondences_mul,
    ← mk_zero_zero_1, exists_subobject_with_dyadic_bound] at h
  rw [eq_lex_coordinates_of_ne_zero _ h0, (H.place b hb).1.1, ← mk_zero_zero_1, exists_subobject_with_dyadic_bound]
  rcases h with h | ⟨-, h⟩
  · norm_num at h
  · right; constructor
    · rfl
    · omega


lemma norm_two_le_one : ‖(2 : K)‖ ≤ 1 := by
  have := IsUltrametricDist.norm_natCast_le_one K 2
  simpa using this

lemma valuation_two_le_one (a ρ : K) : H.v a ρ 2 ≤ 1 := by
  have := constant_valuation_le_one H a ρ 2 norm_two_le_one
  rwa [map_ofNat] at this

lemma local_valuation_two_le_one (b : K) (hb : GeneratedFunctionAlgebra c b) : H.u b 2 ≤ 1 := by
  have := embedded_value_le_one H b hb 2
  rwa [map_ofNat] at this

def period_uniformization_of_element (h : F) : PeriodUniformization F := ⟨h, 0, 0⟩

lemma val_square_eq (t h : F) : val t (period_uniformization_of_element h) = h ^ 2 := by simp [val, period_uniformization_of_element]

lemma square_valuation_bound (t : F) (w : Valuation F Γ) (h : F) : Le t w (period_uniformization_of_element h) (w (h ^ 2)) := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp [period_uniformization_of_element]

def Num_100 (a : K) (reduction_of_canonical_height_hypotheses : Set K) (y : F) : Prop := ∃ x : PeriodUniformization F, val (z - ι a) x = y ∧
  (∀ ρ, SmallRangeSequence c a ρ → Le (z - ι a) (H.v a ρ) x (H.v a ρ y)) ∧
  (GeneratedFunctionAlgebra c a → Le (z - ι a) (H.u a) x (H.u a y)) ∧
  ∀ b, GeneratedFunctionAlgebra c b → b ∉ reduction_of_canonical_height_hypotheses → Le (z - ι a) (H.u b) x 1

lemma prime_power_window_comparison (a : K) (reduction_of_canonical_height_hypotheses h_arg_8345 : Set K) (hb : reduction_of_canonical_height_hypotheses ⊆ h_arg_8345) (y : F) (h : Num_100 H a reduction_of_canonical_height_hypotheses y) :
    Num_100 H a h_arg_8345 y := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  exact ⟨x, h1, h2, h3, fun b hb1 hb2 => h4 b hb1 (fun h' => hb2 (hb h'))⟩

lemma prime_power_window_mul (a : K) (reduction_of_canonical_height_hypotheses : Set K) (y y' : F) (h : Num_100 H a reduction_of_canonical_height_hypotheses y) (h' : Num_100 H a reduction_of_canonical_height_hypotheses y') :
    Num_100 H a reduction_of_canonical_height_hypotheses (y * y') := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  obtain ⟨x', h_loc_21736, h2', h_loc_24669, h_loc_2751⟩ := h'
  refine ⟨tensor_sum_mem_of_mul_left (z - ι a) x x', by rw [residue_congr_mul, h1, h_loc_21736], fun ρ hρ => ?_, fun ha => ?_,
    fun b hb hb' => ?_⟩
  · rw [map_mul]; exact set_lintegral_le_mul_of_subset _ (valuation_two_le_one H a ρ) _ _ _ _ (h2 ρ hρ) (h2' ρ hρ)
  · rw [map_mul]; exact set_lintegral_le_mul_of_subset _ (local_valuation_two_le_one H a ha) _ _ _ _ (h3 ha) (h_loc_24669 ha)
  · rw [← one_mul (1 : Γ)]; exact set_lintegral_le_mul_of_subset _ (local_valuation_two_le_one H b hb) _ _ _ _ (h4 b hb hb') (h_loc_2751 b hb hb')

lemma prime_power_window_sq (a : K) (reduction_of_canonical_height_hypotheses : Set K) (h : F) (hh : ∀ b, GeneratedFunctionAlgebra c b → b ∉ reduction_of_canonical_height_hypotheses → H.u b h ≤ 1) :
    Num_100 H a reduction_of_canonical_height_hypotheses (h ^ 2) := by
  refine ⟨period_uniformization_of_element h, val_square_eq _ _, fun ρ _ => square_valuation_bound _ _ _, fun _ => square_valuation_bound _ _ _,
    fun b hb hb' => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [period_uniformization_of_element]; rw [map_pow]; exact pow_le_one' (hh b hb hb') 2
  · simp [period_uniformization_of_element]
  · simp [period_uniformization_of_element]

lemma prime_power_window_algebra_map (a s : K) : Num_100 H a ∅ (ι s) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
  have : ι s = (ι r) ^ 2 := by rw [← map_pow, hr]
  rw [this]; exact prime_power_window_sq H a ∅ (ι r) (fun b hb _ => embedded_value_le_one H b hb r)

lemma prime_power_window_one (a : K) (reduction_of_canonical_height_hypotheses : Set K) : Num_100 H a reduction_of_canonical_height_hypotheses 1 := by
  have := prime_power_window_sq H a reduction_of_canonical_height_hypotheses 1 (fun b _ _ => by rw [map_one])
  rwa [one_pow] at this

lemma prime_power_window_linear (a r : K) : Num_100 H a ∅ (z - ι r) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a - r) two_pos
  refine ⟨⟨ι s, 1, 0⟩, ?_, ?_, ?_, ?_⟩
  · simp only [val]; rw [← map_pow, hs, map_sub]; ring
  · intro ρ hρ
    obtain ⟨h1, h2⟩ := center_and_radius_le_linear_value H a ρ r hρ
    refine ⟨?_, ?_, ?_⟩
    · show H.v a ρ ((ι s) ^ 2) ≤ _
      rw [← map_pow, hs]; exact h1
    · show H.v a ρ ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one, valuation_sub_center_eq_radius H a ρ hρ]; exact h2
    · show H.v a ρ 0 ≤ _
      rw [map_zero]; exact zero_le
  · intro ha
    by_cases hra : r = a
    · subst hra
      refine ⟨?_, ?_, ?_⟩
      · show H.u r ((ι s) ^ 2) ≤ _
        rw [← map_pow, hs, sub_self, map_zero, map_zero]; exact zero_le
      · show H.u r ((z - ι r) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]
      · show H.u r 0 ≤ _
        rw [map_zero]; exact zero_le
    · rw [other_center_difference_eq_one H a ha r hra]
      refine ⟨?_, ?_, ?_⟩
      · show H.u a ((ι s) ^ 2) ≤ _
        rw [← map_pow]; exact embedded_value_le_one H a ha _
      · show H.u a ((z - ι a) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]; exact (center_difference_lt_one H a ha).le
      · show H.u a 0 ≤ _
        rw [map_zero]; exact zero_le
  · intro b hb _
    refine ⟨?_, ?_, ?_⟩
    · show H.u b ((ι s) ^ 2) ≤ _
      rw [← map_pow]; exact embedded_value_le_one H b hb _
    · show H.u b ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one]; exact (H.u b).map_sub_le (valuation_coordinate_le_one H b hb) (embedded_value_le_one H b hb a)
    · show H.u b 0 ≤ _
      rw [map_zero]; exact zero_le

lemma prime_power_window_inv (a r : K) (hz : z - ι r ≠ 0) : Num_100 H a {r} (z - ι r)⁻¹ := by
  have := prime_power_window_mul H a {r} _ _ (prime_power_window_comparison H a ∅ {r} (Set.empty_subset _) _ (prime_power_window_linear H a r))
    (prime_power_window_sq H a {r} (z - ι r)⁻¹ (fun b hb h_loc_19016 => by
      rw [map_inv₀, other_center_difference_eq_one H b hb r (fun h => h_loc_19016 (by rw [h]; rfl)), inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hz, one_mul] at this

lemma window_multiset_prod (a : K) (reduction_of_canonical_height_hypotheses : Set K) (m : Multiset F) (hm : ∀ y ∈ m, Num_100 H a reduction_of_canonical_height_hypotheses y) :
    Num_100 H a reduction_of_canonical_height_hypotheses m.prod :=
  Multiset.prod_induction _ m (fun y y' h h' => prime_power_window_mul H a reduction_of_canonical_height_hypotheses y y' h h') (prime_power_window_one H a reduction_of_canonical_height_hypotheses) hm

lemma aeval_pair_eq_eval_two (P : Polynomial K) : Polynomial.aeval z P =
    ι P.leadingCoeff * (P.roots.map (fun r => z - ι r)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

lemma eval_zero_iff_mem_ideal (a : K) (P : Polynomial K) : Num_100 H a ∅ (Polynomial.aeval z P) := by
  rw [aeval_pair_eq_eval_two]
  refine prime_power_window_mul H a ∅ _ _ (prime_power_window_algebra_map H a _) (window_multiset_prod H a ∅ _ fun y hy => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hy
  exact prime_power_window_linear H a r

lemma prime_power_window_inv_aeval (a : K) (Q : Polynomial K) (hz : ∀ r, z - ι r ≠ 0) :
    Num_100 H a {r | r ∈ Q.roots} (Polynomial.aeval z Q)⁻¹ := by
  rw [aeval_pair_eq_eval_two, mul_inv, ← map_inv₀, ← Multiset.prod_map_inv]
  refine prime_power_window_mul H a _ _ _ (prime_power_window_comparison H a ∅ _ (Set.empty_subset _) _ (prime_power_window_algebra_map H a _))
    (window_multiset_prod H a _ _ fun y hy => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  exact prime_power_window_comparison H a {r} _ (by simpa using hr) _ (prime_power_window_inv H a r (hz r))

section
variable {w : Valuation F Γ}

lemma valuation_congruence_mul {a b a' b' : F} (ha : w a ≤ 1) (hb' : w b' ≤ 1) (h1 : w (a - a') < 1)
    (h2 : w (b - b') < 1) : w (a * b - a' * b') < 1 := by
  have : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left ha _) (by rw [one_mul]; exact h2)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left hb' _) (by rw [one_mul]; exact h1)

lemma eval_bind_pow_eq_iterate {a b : F} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) < 1) (n : ℕ) :
    w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, map_zero]; exact zero_lt_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_congruence_mul (by rw [map_pow]; exact pow_le_one' ha n) hb ih h

lemma valuation_monomial_sub_lt_one (X Y : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hY : ∀ i, w (Y i) ≤ 1)
    (h : ∀ i, w (X i - Y i) < 1) (e : Fin 3 → ℕ) :
    w (∏ i, X i ^ e i - ∏ i, Y i ^ e i) < 1 := by
  simp only [Fin.prod_univ_three]
  have p1 : ∀ i, w (X i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hX i) _
  have p2 : ∀ i, w (Y i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hY i) _
  have d : ∀ i, w (X i ^ e i - Y i ^ e i) < 1 := fun i => eval_bind_pow_eq_iterate (hX i) (hY i) (h i) _
  refine valuation_congruence_mul (by rw [map_mul]; exact mul_le_one' (p1 0) (p1 1)) (p2 2) ?_ (d 2)
  exact valuation_congruence_mul (p1 0) (p2 1) (d 0) (d 1)

lemma polynomial_eval_congr_mod_maximal {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (y : Fin 3 → K) (hX : ∀ i, w (X i) ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : ∀ i, w (X i - ι (y i)) < 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i - ι (∑ j ∈ s, cf j * ∏ i, y i ^ e j i)) < 1 := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply w.map_sum_lt' zero_lt_one
  intro j _
  rw [map_mul, map_prod, ← mul_sub, map_mul]
  simp only [map_pow]
  refine lt_of_le_of_lt (mul_le_mul_left (hw _ (hc j)) _) ?_
  rw [one_mul]
  exact valuation_monomial_sub_lt_one X (fun i => ι (y i)) hX (fun i => hw _ (hy i)) h (e j)

lemma valuation_sum_monomials_le_one {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i) ≤ 1 := by
  apply w.map_sum_le
  intro j _
  rw [map_mul, map_prod]
  exact mul_le_one' (hw _ (hc j)) (Finset.prod_le_one fun i _ => by
    rw [map_pow]; exact pow_le_one' (hX i) _)
end

lemma norm_sum_monomials_lt_one {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (y : Fin 3 → K) (hy : ∀ i, ‖y i‖ < 1) (hs : ∀ j ∈ s, ‖cf j‖ < 1 ∨ e j ≠ 0) :
    ‖∑ j ∈ s, cf j * ∏ i, y i ^ e j i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | eva_108
  · simp
  obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty eva_108
    (fun j => cf j * ∏ i, y i ^ e j i)
  refine lt_of_le_of_lt hle ?_
  rw [norm_mul, norm_prod]
  simp only [norm_pow]
  have h_le_3549 : ∀ t : Finset (Fin 3), ∏ i ∈ t, ‖y i‖ ^ e j i ≤ 1 := fun t =>
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (norm_nonneg _) _)
      (fun i _ => pow_le_one₀ (norm_nonneg _) (hy i).le)
  have hnn : ∀ t : Finset (Fin 3), 0 ≤ ∏ i ∈ t, ‖y i‖ ^ e j i := fun t =>
    Finset.prod_nonneg (fun i _ => pow_nonneg (norm_nonneg _) _)
  rcases hs j hj with h | h
  · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (h_le_3549 _)
  · obtain ⟨i0, mul_vec_mem_kernel⟩ := Function.ne_iff.mp h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    refine mul_lt_one_of_nonneg_of_lt_one_right (hc j)
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hnn _)) ?_
    exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_lt_one₀ (norm_nonneg _) (hy i0) mul_vec_mem_kernel) (h_le_3549 _)

lemma aeval_eq_sum_support (X : Fin 3 → F) (B : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval X B = ∑ d ∈ B.support, ι (B.coeff d) * ∏ i, X i ^ d i := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']

def matrix_pair_compatible_1 (a : K) (w : Valuation F Γ) : Prop :=
  (∃ ρ, SmallRangeSequence c a ρ ∧ w = H.v a ρ) ∨ (∃ b, GeneratedFunctionAlgebra c b ∧ w = H.u b)

lemma valuation_embedding_le_one (a : K) {w : Valuation F Γ} (hw : matrix_pair_compatible_1 H a w) (s : K) (hs : ‖s‖ ≤ 1) :
    w (ι s) ≤ 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact constant_valuation_le_one H a ρ s hs
  · exact embedded_value_le_one H b hb s

lemma valuation_eq_one_of_norm_eq_one (a : K) {w : Valuation F Γ} (hw : matrix_pair_compatible_1 H a w) (s : K) (hs : ‖s‖ = 1) :
    w (ι s) = 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact valuation_scalar_eq_one_1 H a ρ s hs
  · exact valuation_embedded_scalar_eq_one H b hb s (by rintro rfl; simp at hs)

lemma compatible_valuation_two_le_one (a : K) {w : Valuation F Γ} (hw : matrix_pair_compatible_1 H a w) : w 2 ≤ 1 := by
  have := valuation_embedding_le_one H a hw 2 norm_two_le_one
  rwa [map_ofNat] at this

lemma norm_center_lt_one {a ρ : K} (hA : SmallRangeSequence c a ρ) : ‖a‖ < 1 := by
  rcases hA.1 with h | rfl
  · exact h.1
  · simp

lemma valuation_coordinate_lt_one (a ρ : K) (hA : SmallRangeSequence c a ρ) : H.v a ρ z < 1 := by
  have := (H.v a ρ).map_add_lt (show H.v a ρ (z - ι a) < 1 by
      rw [valuation_sub_center_eq_radius H a ρ hA]; exact valuation_constant_lt_one_1 H a ρ ρ hA.2.2.1)
    (valuation_constant_lt_one_1 H a ρ a (norm_center_lt_one hA))
  rwa [sub_add_cancel] at this

lemma valuation_constant_div_coordinate_lt_one (a ρ : K) (hA : SmallRangeSequence c a ρ) : H.v a ρ (ι c / z) < 1 := by
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := center_and_radius_le_linear_value H a ρ 0 hA
  simp only [sub_zero, map_zero] at l1 exists_square_decomposition_of_quartic
  have hc : H.v a ρ (ι c) < H.v a ρ z := by
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · have h3 := hA.2.2.2
      rw [max_eq_right h] at h3
      exact lt_of_lt_of_le (constant_valuation_strict_mono H a ρ c ρ h3) exists_square_decomposition_of_quartic
    · have h3 := hA.2.2.2
      rw [max_eq_left h] at h3
      exact lt_of_lt_of_le (constant_valuation_strict_mono H a ρ c a h3) l1
  have hz : H.v a ρ z ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
  rw [map_div₀]
  apply lt_of_not_ge
  intro h1
  have := mul_le_mul_left h1 (H.v a ρ z)
  rw [one_mul, div_mul_cancel₀ _ hz] at this
  exact absurd hc (not_lt.mpr this)


lemma family_le_mono (t : F) (w : Valuation F Γ) (x : PeriodUniformization F) (m m' : Γ) (h : Le t w x m) (hm : m ≤ m') :
    Le t w x m' := ⟨h.1.trans hm, h.2.1.trans hm, h.2.2.trans hm⟩

def definable_coordinate_bounds (s : K) : K := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose

lemma chosen_sqrt_sq (s : K) : definable_coordinate_bounds s ^ 2 = s := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose_spec

lemma norm_transform_le_one (s : K) (hs : ‖s‖ ≤ 1) : ‖definable_coordinate_bounds s‖ ≤ 1 := by
  have : ‖definable_coordinate_bounds s‖ ^ 2 ≤ 1 := by rw [← norm_pow, chosen_sqrt_sq]; exact hs
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

def valuation_neighborhood (a : K) (y : F) : Prop :=
  ∃ x : PeriodUniformization F, val (z - ι a) x = y ∧ ∀ w, matrix_pair_compatible_1 H a w → Le (z - ι a) w x 1

lemma valuation_neighborhood_mul (a : K) {y y' : F} (h : valuation_neighborhood H a y) (h' : valuation_neighborhood H a y') : valuation_neighborhood H a (y * y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', h_loc_21736, h2'⟩ := h'
  refine ⟨tensor_sum_mem_of_mul_left _ x x', by rw [residue_congr_mul, h1, h_loc_21736], fun w hw => ?_⟩
  rw [← one_mul (1 : Γ)]; exact set_lintegral_le_mul_of_subset _ (compatible_valuation_two_le_one H a hw) _ _ _ _ (h2 w hw) (h2' w hw)

lemma valuation_neighborhood_add (a : K) {y y' : F} (h : valuation_neighborhood H a y) (h' : valuation_neighborhood H a y') : valuation_neighborhood H a (y + y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', h_loc_21736, h2'⟩ := h'
  exact ⟨period_uniformization_trans _ x x', by rw [has_value_at_add, h1, h_loc_21736], fun w hw =>
    lintegral_le_of_exceptional_set _ (compatible_valuation_two_le_one H a hw) _ _ _ (h2 w hw) (h2' w hw)⟩

lemma square_mem_valuation_neighborhood (a : K) (h : F) (hh : ∀ w, matrix_pair_compatible_1 H a w → w h ≤ 1) : valuation_neighborhood H a (h ^ 2) :=
  ⟨period_uniformization_of_element h, val_square_eq _ _, fun w hw => family_le_mono _ _ _ _ _ (square_valuation_bound _ _ _)
    (by rw [map_pow]; exact pow_le_one' (hh w hw) 2)⟩

lemma valuation_neighborhood_zero (a : K) : valuation_neighborhood H a 0 := by
  have := square_mem_valuation_neighborhood H a 0 (fun w _ => by rw [map_zero]; exact zero_le)
  rwa [sq, mul_zero] at this

lemma valuation_neighborhood_one (a : K) : valuation_neighborhood H a 1 := by
  have := square_mem_valuation_neighborhood H a 1 (fun w _ => by rw [map_one])
  rwa [one_pow] at this

lemma valuation_neighborhood_constant (a s : K) (hs : ‖s‖ ≤ 1) : valuation_neighborhood H a (ι s) := by
  have := square_mem_valuation_neighborhood H a (ι (definable_coordinate_bounds s)) (fun w hw => valuation_embedding_le_one H a hw _ (norm_transform_le_one s hs))
  rwa [← map_pow, chosen_sqrt_sq] at this

lemma valuation_neighborhood_sum_1 (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, valuation_neighborhood H a (f j)) :
    valuation_neighborhood H a (∑ j ∈ s, f j) :=
  Finset.sum_induction f (valuation_neighborhood H a) (fun _ _ => valuation_neighborhood_add H a) (valuation_neighborhood_zero H a) h

lemma valuation_neighborhood_prod (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, valuation_neighborhood H a (f j)) :
    valuation_neighborhood H a (∏ j ∈ s, f j) :=
  Finset.prod_induction f (valuation_neighborhood H a) (fun _ _ => valuation_neighborhood_mul H a) (valuation_neighborhood_one H a) h

lemma valuation_neighborhood_pow (a : K) {y : F} (h : valuation_neighborhood H a y) (n : ℕ) : valuation_neighborhood H a (y ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact valuation_neighborhood_one H a
  | succ n ih => rw [pow_succ]; exact valuation_neighborhood_mul H a ih h

lemma valuation_neighborhood_inv (a : K) {y : F} (h : valuation_neighborhood H a y) (h1 : ∀ w, matrix_pair_compatible_1 H a w → w y = 1) : valuation_neighborhood H a y⁻¹ := by
  by_cases hy : y = 0
  · rw [hy, inv_zero]; exact valuation_neighborhood_zero H a
  have := valuation_neighborhood_mul H a h (square_mem_valuation_neighborhood H a y⁻¹ (fun w hw => by rw [map_inv₀, h1 w hw, inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hy, one_mul] at this

def period_coordinate_eq_ratio (a : K) : PeriodUniformization F := ⟨ι (definable_coordinate_bounds a), 1, 0⟩

lemma coordinate_reconstruction_1 (a : K) : val (z - ι a) (period_coordinate_eq_ratio a) = z := by
  simp only [val, period_coordinate_eq_ratio]; rw [← map_pow, chosen_sqrt_sq]; ring

lemma valuation_sub_center_le_one (a : K) {w : Valuation F Γ} (hw : matrix_pair_compatible_1 H a w) : w (z - ι a) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [valuation_sub_center_eq_radius H a ρ hρ]; exact constant_valuation_le_one H a ρ ρ hρ.2.2.1.le
  · exact (H.u b).map_sub_le (valuation_coordinate_le_one H b hb) (embedded_value_le_one H b hb a)

lemma valuation_neighborhood_coordinate (a : K) (ha : ‖a‖ ≤ 1) : valuation_neighborhood H a z :=
  ⟨period_coordinate_eq_ratio a, coordinate_reconstruction_1 a, fun w hw =>
    ⟨by rw [map_pow]; exact pow_le_one' (valuation_embedding_le_one H a hw _ (norm_transform_le_one a ha)) 2,
    by simp only [period_coordinate_eq_ratio]; rw [one_pow, mul_one]; exact valuation_sub_center_le_one H a hw, by simp [period_coordinate_eq_ratio]⟩⟩

lemma centered_coordinate_relative_bound (a : K) (hc : c ≠ 0) {w : Valuation F Γ} (hw : matrix_pair_compatible_1 H a w) :
    Le (z - ι a) w (period_coordinate_eq_ratio a) (w z) := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := center_and_radius_le_linear_value H a ρ 0 hρ
    simp only [sub_zero, map_zero] at l1 exists_square_decomposition_of_quartic
    refine ⟨by simp only [period_coordinate_eq_ratio]; rw [← map_pow, chosen_sqrt_sq]; exact l1, ?_, by simp [period_coordinate_eq_ratio]⟩
    simp only [period_coordinate_eq_ratio]; rw [one_pow, mul_one, valuation_sub_center_eq_radius H a ρ hρ]; exact exists_square_decomposition_of_quartic
  · have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have coordinate_height_bound_one : H.u b z = 1 := by simpa using other_center_difference_eq_one H b hb 0 analytic_polynomial_condition_of_special_linear.symm
    rw [coordinate_height_bound_one]
    refine ⟨by simp only [period_coordinate_eq_ratio]; rw [map_pow]; exact pow_le_one' (embedded_value_le_one H b hb _) 2, ?_, by simp [period_coordinate_eq_ratio]⟩
    simp only [period_coordinate_eq_ratio]; rw [one_pow, mul_one]; exact (H.u b).map_sub_le (valuation_coordinate_le_one H b hb) (embedded_value_le_one H b hb a)

lemma valuation_scalar_div_coordinate_le_one (a : K) {w : Valuation F Γ} (hw : matrix_pair_compatible_1 H a w) : w (ι c / z) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · exact (valuation_constant_div_coordinate_lt_one H a ρ hρ).le
  · by_cases hc : c = 0
    · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
      rw [e0, map_zero]; exact zero_le
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have coordinate_height_bound_one : H.u b z = 1 := by simpa using other_center_difference_eq_one H b hb 0 analytic_polynomial_condition_of_special_linear.symm
    rw [map_div₀, coordinate_height_bound_one, div_one]; exact embedded_value_le_one H b hb c

lemma valuation_neighborhood_constant_div (a : K) (hz : z ≠ 0) : valuation_neighborhood H a (ι c / z) := by
  by_cases hc : c = 0
  · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
    rw [e0]; exact valuation_neighborhood_zero H a
  have e : ι c / z = z * (ι (definable_coordinate_bounds c) / z) ^ 2 := by
    rw [div_pow, ← map_pow, chosen_sqrt_sq]; field_simp
  refine ⟨tensor_sum_mem_of_mul_left _ (period_coordinate_eq_ratio a) (period_uniformization_of_element (ι (definable_coordinate_bounds c) / z)), by rw [residue_congr_mul, coordinate_reconstruction_1, val_square_eq, ← e], fun w hw => ?_⟩
  refine family_le_mono _ _ _ _ _ (set_lintegral_le_mul_of_subset _ (compatible_valuation_two_le_one H a hw) _ _ _ _ (centered_coordinate_relative_bound H a hc hw) (square_valuation_bound _ _ _)) ?_
  rw [← map_mul, ← e]; exact valuation_scalar_div_coordinate_le_one H a hw

def e2 (m : Fin 3 →₀ ℕ) : Fin 3 → ℕ := ![m 0, m 1, 2 * (m 2 / 2)]

def eval_ternary_polynomial (Ψ : MvPolynomial (Fin 3) K) (X : Fin 3 → F) : F :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), ι (Ψ.coeff m) * ∏ i, X i ^ e2 m i

def ternary_evaluation (Ψ : MvPolynomial (Fin 3) K) (y : Fin 3 → K) : K :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), Ψ.coeff m * ∏ i, y i ^ e2 m i


variable {η : F} (hf : H.AuxiliarySizeBounds η)
include hf

lemma exists_small_coordinate_approximation (a : K) {w : Valuation F Γ} (hw : matrix_pair_compatible_1 H a w) : ∃ y : Fin 3 → K, (∀ i, ‖y i‖ < 1) ∧
    ∀ i, w (![z, ι c / z, η] i - ι (y i)) < 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · refine ⟨fun _ => 0, fun _ => by simp, fun i => ?_⟩
    fin_cases i
    · simpa using valuation_coordinate_lt_one H a ρ hρ
    · simpa using valuation_constant_div_coordinate_lt_one H a ρ hρ
    · simpa using hf.small a ρ hρ
  · obtain ⟨s, hs, h_lt_554⟩ := hf.value b hb
    by_cases hc : c = 0
    · refine ⟨![b, 0, s], fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · simpa using hb.1
        · simp
        · simpa using hs
      · fin_cases i
        · simpa using center_difference_lt_one H b hb
        · simp [hc]
        · simpa using h_lt_554
    have hcb : ‖c‖ < ‖b‖ := hb.2.resolve_left hc
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; simp at hcb; exact absurd hcb (not_lt.mpr (norm_nonneg c))
    have coordinate_height_bound_one : H.u b z = 1 := by simpa using other_center_difference_eq_one H b hb 0 analytic_polynomial_condition_of_special_linear.symm
    have h_loc_8439 : z ≠ 0 := by
      intro h
      have h2 : H.u b z = 0 := (Valuation.zero_iff _).mpr h
      rw [coordinate_height_bound_one] at h2; exact one_ne_zero h2
    refine ⟨![b, c / b, s], fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · simpa using hb.1
      · show ‖c / b‖ < 1
        rw [norm_div, div_lt_one (norm_pos_iff.mpr analytic_polynomial_condition_of_special_linear)]; exact hcb
      · simpa using hs
    · fin_cases i
      · simpa using center_difference_lt_one H b hb
      · show H.u b (ι c / z - ι (c / b)) < 1
        have e : ι c / z - ι (c / b) = -(ι (c / b)) * (z - ι b) / z := by
          have : (ι b) ≠ 0 := (map_ne_zero _).mpr analytic_polynomial_condition_of_special_linear
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, Valuation.map_neg, coordinate_height_bound_one, div_one,
          valuation_embedded_scalar_eq_one H b hb _ (div_ne_zero hc analytic_polynomial_condition_of_special_linear), one_mul]
        exact center_difference_lt_one H b hb
      · simpa using h_lt_554

lemma valuation_triple_le_one (a : K) {w : Valuation F Γ} (hw : matrix_pair_compatible_1 H a w) (i : Fin 3) :
    w (![z, ι c / z, η] i) ≤ 1 := by
  obtain ⟨y, hy, h⟩ := exists_small_coordinate_approximation H hf a hw
  have := w.map_add_le (h i).le (valuation_embedding_le_one H a hw (y i) (hy i).le)
  rwa [sub_add_cancel] at this


lemma valuation_aeval_triple_le_one (a : K) {w : Valuation F Γ} (hw : matrix_pair_compatible_1 H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : w (MvPolynomial.aeval ![z, ι c / z, η] B) ≤ 1 := by
  rw [aeval_eq_sum_support]
  exact valuation_sum_monomials_le_one B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ (valuation_triple_le_one H hf a hw)
    (valuation_embedding_le_one H a hw)

lemma valuation_aeval_eq_one_2 (a : K) {w : Valuation F Γ} (hw : matrix_pair_compatible_1 H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (h0 : ‖B.coeff 0‖ = 1) :
    w (MvPolynomial.aeval ![z, ι c / z, η] B) = 1 := by
  obtain ⟨y, hy, hres⟩ := exists_small_coordinate_approximation H hf a hw
  have hd := polynomial_eval_congr_mod_maximal B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ y (valuation_triple_le_one H hf a hw)
    (fun i => (hy i).le) hres (valuation_embedding_le_one H a hw)
  set S := ∑ d ∈ B.support, B.coeff d * ∏ i, y i ^ d i with hS
  have h_loc_9149 : (0 : Fin 3 →₀ ℕ) ∈ B.support := MvPolynomial.mem_support_iff.mpr (by
    intro h; rw [h, norm_zero] at h0; exact zero_ne_one h0)
  have hn : ‖S‖ = 1 := by
    rw [hS, Finset.sum_eq_add_sum_sdiff_singleton_of_mem h_loc_9149]
    have hr := norm_sum_monomials_lt_one (B.support \ {0}) (fun d => B.coeff d) hB (fun d => ⇑d) y hy (fun d hd => by
      right; rw [Ne, Finsupp.coe_eq_zero]
      exact (Finset.mem_sdiff.mp hd).2 ∘ Finset.mem_singleton.mpr)
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact hr.ne'), h0]
    exact max_eq_left hr.le
  rw [← aeval_eq_sum_support] at hd
  have := (w).map_add_eq_of_lt_right (x := MvPolynomial.aeval ![z, ι c / z, η] B - ι S)
    (y := ι S) (by rw [valuation_eq_one_of_norm_eq_one H a hw S hn]; exact hd)
  rwa [sub_add_cancel, valuation_eq_one_of_norm_eq_one H a hw S hn] at this

omit hf in
lemma prod_three_powers (e : Fin 3 → ℕ) :
    ∏ i, ![z, ι c / z, η] i ^ e i = z ^ e 0 * (ι c / z) ^ e 1 * η ^ e 2 := by
  simp [Fin.prod_univ_three]

omit hf in
lemma aeval_split_even_odd (Φ : MvPolynomial (Fin 3) K) : MvPolynomial.aeval ![z, ι c / z, η] Φ =
    (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
    η * ∑ m ∈ Φ.support.filter (fun m => m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i := by
  rw [aeval_eq_sum_support, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 2 % 2 = 1),
    add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k := ⟨m 2 / 2, by omega⟩
    rw [prod_three_powers, prod_three_powers]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, Nat.mul_div_cancel_left k two_pos]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k + 1 := ⟨m 2 / 2, by omega⟩
    have valuation_condition_of_analytic_hypotheses : (2 * k + 1) / 2 = k := by omega
    rw [prod_three_powers, prod_three_powers]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, valuation_condition_of_analytic_hypotheses]
    ring

omit hf in
lemma exists_small_range_sequence (a : K) (ha : GeneratedFunctionAlgebra c a ∨ a = 0) (hc1 : ‖c‖ < 1) : ∃ ρ, SmallRangeSequence c a ρ := by
  by_cases hc : c = 0
  · obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
    exact ⟨x, ha, norm_pos_iff.mp hx0, hx1, by rw [hc, norm_zero]; exact lt_max_of_lt_right hx0⟩
  have hr0 : definable_coordinate_bounds c ≠ 0 := by intro h; apply hc; rw [← chosen_sqrt_sq c, h]; ring
  have hn : ‖definable_coordinate_bounds c‖ ^ 2 = ‖c‖ := by rw [← norm_pow, chosen_sqrt_sq]
  have hpos : 0 < ‖definable_coordinate_bounds c‖ := norm_pos_iff.mpr hr0
  have hlt : ‖definable_coordinate_bounds c‖ < 1 := by
    by_contra h; nlinarith [not_lt.mp h]
  refine ⟨definable_coordinate_bounds c, ha, hr0, hlt, lt_max_of_lt_right ?_⟩
  rw [← hn]; nlinarith

variable {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (he : IsIntegralPlanePresentation z c η Φ)
include he

lemma valuation_neighborhood_monomial (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (m : Fin 3 →₀ ℕ) :
    valuation_neighborhood H a (ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) := by
  rw [prod_three_powers]
  simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  rw [pow_mul']
  refine valuation_neighborhood_mul H a (valuation_neighborhood_constant H a _ (he.int m)) (valuation_neighborhood_mul H a (valuation_neighborhood_mul H a
    (valuation_neighborhood_pow H a (valuation_neighborhood_coordinate H a ha) _) (valuation_neighborhood_pow H a (valuation_neighborhood_constant_div H a hz) _)) (square_mem_valuation_neighborhood H a _ fun w hw => ?_))
  rw [map_pow]; exact pow_le_one' (by simpa using valuation_triple_le_one H hf a hw 2) _

lemma valuation_one_sub_approximation (a : K) {w : Valuation F Γ} (hw : matrix_pair_compatible_1 H a w) :
    w ((1 : F) - eval_ternary_polynomial (p := p) (F := F) Φ (![z, ι c / z, η] : Fin 3 → F)) = 1 := by
  obtain ⟨y, hy, hres⟩ := exists_small_coordinate_approximation H hf a hw
  have has_matrix_derivative_at_ratio := polynomial_eval_congr_mod_maximal (p := p) (Φ.support.filter (fun m => m 2 % 2 = 1)) (fun m => Φ.coeff m)
    he.int e2 _ y (valuation_triple_le_one H hf a hw) (fun i => (hy i).le) hres (valuation_embedding_le_one H a hw)
  have hd : w (eval_ternary_polynomial (p := p) (F := F) Φ ![z, ι c / z, η] - ι (ternary_evaluation (p := p) Φ y)) < 1 := has_matrix_derivative_at_ratio
  have hS1 : ‖ternary_evaluation (p := p) Φ y‖ < 1 := norm_sum_monomials_lt_one _ (fun m => Φ.coeff m) he.int e2 y hy (fun m hm => by
    by_cases he0 : e2 m = 0
    · left
      have h2 := (Finset.mem_filter.mp hm).2
      have c0 := congrFun he0 0
      have c1 := congrFun he0 1
      have c2 := congrFun he0 2
      simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at c0 c1 c2
      have hm1 : m = Finsupp.single 2 1 := by
        ext i; fin_cases i <;> simp <;> omega
      rw [hm1]; exact he.one
    · exact Or.inr he0)
  have h_loc_20897 : ‖1 - ternary_evaluation (p := p) Φ y‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
      rw [norm_one, norm_neg]; exact hS1.ne'), norm_one, norm_neg]
    exact max_eq_left hS1.le
  have e : (1 : F) - eval_ternary_polynomial (p := p) (F := F) Φ ![z, ι c / z, η] =
      ι (1 - ternary_evaluation (p := p) Φ y) +
        -(eval_ternary_polynomial (p := p) (F := F) Φ ![z, ι c / z, η] - ι (ternary_evaluation (p := p) Φ y)) := by
    rw [map_sub, map_one]; ring
  rw [e, w.map_add_eq_of_lt_left, valuation_eq_one_of_norm_eq_one H a hw _ h_loc_20897]
  rw [Valuation.map_neg, valuation_eq_one_of_norm_eq_one H a hw _ h_loc_20897]; exact hd

lemma auxiliary_mem_valuation_neighborhood (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, matrix_pair_compatible_1 H a w) : valuation_neighborhood H a η := by
  have hsplit : MvPolynomial.aeval ![z, ι c / z, η] Φ =
      (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
      η * eval_ternary_polynomial (p := p) (F := F) Φ ![z, ι c / z, η] := aeval_split_even_odd Φ
  have h1 : ∀ w, matrix_pair_compatible_1 H a w → w (1 - eval_ternary_polynomial (p := p) (F := F) Φ ![z, ι c / z, η]) = 1 :=
    fun w hw => valuation_one_sub_approximation H hf he a hw
  have eva_108 : (1 : F) - eval_ternary_polynomial (p := p) (F := F) Φ ![z, ι c / z, η] ≠ 0 := by
    obtain ⟨w, hw⟩ := hex
    intro h0; have := h1 w hw; rw [h0, map_zero] at this; exact zero_ne_one this
  have hodd : valuation_neighborhood H a (eval_ternary_polynomial (p := p) (F := F) Φ ![z, ι c / z, η]) :=
    valuation_neighborhood_sum_1 H a _ _ fun m _ => valuation_neighborhood_monomial H hf he a ha hz m
  have heq : η = (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) *
      (1 - eval_ternary_polynomial (p := p) (F := F) Φ ![z, ι c / z, η])⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ eva_108]
    linear_combination he.root.trans hsplit
  rw [heq]
  refine valuation_neighborhood_mul H a (valuation_neighborhood_sum_1 H a _ _ fun m _ => valuation_neighborhood_monomial H hf he a ha hz m) (valuation_neighborhood_inv H a ?_ h1)
  have e : (1 : F) - eval_ternary_polynomial (p := p) (F := F) Φ ![z, ι c / z, η] =
      1 + ι (-1) * eval_ternary_polynomial (p := p) (F := F) Φ ![z, ι c / z, η] := by
    rw [map_neg, map_one]; ring
  rw [e]
  exact valuation_neighborhood_add H a (valuation_neighborhood_one H a) (valuation_neighborhood_mul H a (valuation_neighborhood_constant H a _ (by simp)) hodd)

lemma coordinate_mem_valuation_neighborhood (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, matrix_pair_compatible_1 H a w) (i : Fin 3) :
    valuation_neighborhood H a (![z, ι c / z, η] i) := by
  fin_cases i
  · exact valuation_neighborhood_coordinate H a ha
  · exact valuation_neighborhood_constant_div H a hz
  · exact auxiliary_mem_valuation_neighborhood H hf he a ha hz hex

lemma valuation_neighborhood_aeval (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, matrix_pair_compatible_1 H a w)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    valuation_neighborhood H a (MvPolynomial.aeval ![z, ι c / z, η] A) := by
  rw [aeval_eq_sum_support]
  exact valuation_neighborhood_sum_1 H a _ _ fun d _ => valuation_neighborhood_mul H a (valuation_neighborhood_constant H a _ (hA d))
    (valuation_neighborhood_prod H a _ _ fun i _ => valuation_neighborhood_pow H a (coordinate_mem_valuation_neighborhood H hf he a ha hz hex i) _)

lemma neighborhood_and_valuation_bound (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, matrix_pair_compatible_1 H a w) (g : F)
    (hg : g ∈ exists_column_choice_for_det_product z c η) : valuation_neighborhood H a g ∧ ∀ w, matrix_pair_compatible_1 H a w → w g ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hg
  constructor
  · rw [div_eq_mul_inv]
    exact valuation_neighborhood_mul H a (valuation_neighborhood_aeval H hf he a ha hz hex A hA) (valuation_neighborhood_inv H a
      (valuation_neighborhood_aeval H hf he a ha hz hex B hB) (fun w hw => valuation_aeval_eq_one_2 H hf a hw B hB hB0))
  · intro w hw
    rw [map_div₀, valuation_aeval_eq_one_2 H hf a hw B hB hB0, div_one]
    exact valuation_aeval_triple_le_one H hf a hw A hA

lemma valuation_eq_one_of_compatible (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, matrix_pair_compatible_1 H a w) (g : F)
    (hg : g ∈ exists_column_choice_for_det_product z c η) (hg' : g⁻¹ ∈ exists_column_choice_for_det_product z c η) (hg0 : g ≠ 0) : ∀ w, matrix_pair_compatible_1 H a w → w g = 1 := by
  intro w hw
  have a1 := (neighborhood_and_valuation_bound H hf he a ha hz hex g hg).2 w hw
  have a2 := (neighborhood_and_valuation_bound H hf he a ha hz hex g⁻¹ hg').2 w hw
  rw [map_inv₀] at a2
  have hw0 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  apply le_antisymm a1
  by_contra hlt
  have := mul_lt_one_of_lt_of_le (not_le.mp hlt) a2
  rw [mul_inv_cancel₀ hw0] at this
  exact lt_irrefl _ this

lemma prime_power_window_empty (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, matrix_pair_compatible_1 H a w) (g : F)
    (hg : g ∈ exists_column_choice_for_det_product z c η) (hg' : g⁻¹ ∈ exists_column_choice_for_det_product z c η) (hg0 : g ≠ 0) : Num_100 H a ∅ g := by
  obtain ⟨x, hx1, hx2⟩ := (neighborhood_and_valuation_bound H hf he a ha hz hex g hg).1
  have h1 := valuation_eq_one_of_compatible H hf he a ha hz hex g hg hg' hg0
  refine ⟨x, hx1, fun ρ hρ => ?_, fun combine_arithmetic_bounds => ?_, fun b hb _ => hx2 _ (Or.inr ⟨b, hb, rfl⟩)⟩
  · have hw : matrix_pair_compatible_1 H a (H.v a ρ) := Or.inl ⟨ρ, hρ, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw
  · have hw : matrix_pair_compatible_1 H a (H.u a) := Or.inr ⟨a, combine_arithmetic_bounds, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw

omit hf he in
lemma valuation_aeval_eq_one_of_not_root (b : K) (hb : GeneratedFunctionAlgebra c b) (P : Polynomial K) (hP : P ≠ 0) (h_le_4639 : b ∉ P.roots) :
    H.u b (Polynomial.aeval z P) = 1 := by
  rw [aeval_pair_eq_eval_two, map_mul, valuation_embedded_scalar_eq_one H b hb _ (Polynomial.leadingCoeff_ne_zero.mpr hP), one_mul,
    map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact other_center_difference_eq_one H b hb r (fun h => h_le_4639 (h ▸ hr))

omit hf he in
lemma valuation_aeval_lt_one_of_root (b : K) (hb : GeneratedFunctionAlgebra c b) (Q : Polynomial K) (h_loc_24222 : b ∈ Q.roots) :
    H.u b (Polynomial.aeval z Q) < 1 := by
  rw [aeval_pair_eq_eval_two]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h_loc_24222
  rw [hs, Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul]
  have h2 : H.u b (s.map fun r => z - ι r).prod ≤ 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_induction (· ≤ 1) _ (fun x y hx hy => mul_le_one' hx hy) le_rfl ?_
    intro x hx
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
    show H.u b (z - ι r) ≤ 1
    exact (H.u b).map_sub_le (valuation_coordinate_le_one H b hb) (embedded_value_le_one H b hb r)
  exact lt_of_le_of_lt (mul_le_mul' (embedded_value_le_one H b hb _) (mul_le_mul' le_rfl h2))
    (by rw [one_mul, mul_one]; exact center_difference_lt_one H b hb)

end

lemma statement_proved_2 : intermediate_field_valuation_extension_condition := by
  intro p _ F _ _ D _ z c η Φ H he hf h_loc_3958 a ha
  have hz : ∀ r : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F r ≠ 0 := by
    intro r h; apply he.free; rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap r
  have h_loc_8439 : z ≠ 0 := by simpa using hz 0
  have hex : ∃ w, matrix_pair_compatible_1 H a w := by
    obtain ⟨ρ, hρ⟩ := exists_small_range_sequence a ha H.thin
    exact ⟨_, Or.inl ⟨ρ, hρ, rfl⟩⟩
  have harnack_imaginary_part : ‖a‖ ≤ 1 := by
    rcases ha with h | rfl
    · exact h.1.le
    · simp
  have hpz : ∀ P : Polynomial (PadicAlgCl p), P ≠ 0 → Polynomial.aeval z P ≠ 0 :=
    fun P hP h => he.free ⟨P, hP, h⟩
  have key : ∀ g : F, ∃ x : PeriodUniformization F, val (z - algebraMap _ F a) x = g ∧
      (∀ ρ, SmallRangeSequence c a ρ → Le (z - algebraMap _ F a) (H.v a ρ) x (H.v a ρ g)) ∧
      (GeneratedFunctionAlgebra c a → Le (z - algebraMap _ F a) (H.u a) x (H.u a g)) ∧
      ∀ b, GeneratedFunctionAlgebra c b → H.u b g ≤ 1 → Le (z - algebraMap _ F a) (H.u b) x 1 := by
    intro g
    by_cases hg : g = 0
    · have e : ∀ w : Valuation F Γ, Le (z - algebraMap _ F a) w (period_uniformization_of_element 0) (w g) := fun w => by
        have := square_valuation_bound (z - algebraMap _ F a) w 0
        rw [sq, mul_zero] at this; rw [hg]; exact this
      refine ⟨period_uniformization_of_element 0, by rw [val_square_eq, hg]; ring, fun ρ _ => e _, fun _ => e _, fun b _ hgb => ?_⟩
      exact family_le_mono _ _ _ _ _ (e _) hgb
    obtain ⟨P, Q, hcop, hP, hQ, hw0, h_loc_12455⟩ := h_loc_3958 g hg
    have hP' := hpz P hP
    have hQ' := hpz Q hQ
    set wei_121 := g * Polynomial.aeval z Q / Polynomial.aeval z P with h_arg_11149
    have h_ne_zero_789 : wei_121 ≠ 0 := div_ne_zero (mul_ne_zero hg hQ') hP'
    have h_mem_1475 : wei_121⁻¹ ∈ exists_column_choice_for_det_product z c η := by rw [h_arg_11149, inv_div]; exact h_loc_12455
    have h_loc_18451 : g = Polynomial.aeval z P * (Polynomial.aeval z Q)⁻¹ * wei_121 := by
      rw [h_arg_11149]; field_simp
    have hlo_168 := prime_power_window_mul H a _ _ _ (prime_power_window_mul H a _ _ _
      (prime_power_window_comparison H a ∅ _ (Set.empty_subset _) _ (eval_zero_iff_mem_ideal H a P)) (prime_power_window_inv_aeval H a Q hz))
      (prime_power_window_comparison H a ∅ _ (Set.empty_subset _) _ (prime_power_window_empty H hf he a harnack_imaginary_part h_loc_8439 hex wei_121 hw0 h_mem_1475 h_ne_zero_789))
    rw [← h_loc_18451] at hlo_168
    obtain ⟨x, hx1, hx2, hx3, h_le_4468⟩ := hlo_168
    refine ⟨x, hx1, hx2, hx3, fun b hb hgb => h_le_4468 b hb fun h_loc_24222 => ?_⟩
    have h_mem_415 : b ∈ Q.roots := h_loc_24222
    have h_le_4639 : b ∉ P.roots := by
      intro h_le_4639
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (Polynomial.eval b) huv
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        (Polynomial.mem_roots hP).mp h_le_4639, (Polynomial.mem_roots hQ).mp h_mem_415, Polynomial.eval_one]
        at this
      simp at this
    have h1 := valuation_aeval_eq_one_of_not_root H b hb P hP h_le_4639
    have h2 := valuation_aeval_lt_one_of_root H b hb Q h_mem_415
    have h3 := valuation_eq_one_of_compatible H hf he a harnack_imaginary_part h_loc_8439 hex wei_121 hw0 h_mem_1475 h_ne_zero_789 (H.u b) (Or.inr ⟨b, hb, rfl⟩)
    have e : g * Polynomial.aeval z Q = Polynomial.aeval z P * wei_121 := by
      rw [h_arg_11149]; field_simp
    have := congrArg (H.u b) e
    rw [map_mul, map_mul, h1, h3, one_mul] at this
    have h4 := mul_le_mul' hgb (le_refl (H.u b (Polynomial.aeval z Q)))
    rw [this, one_mul] at h4
    exact absurd (lt_of_le_of_lt h4 h2) (lt_irrefl _)
  choose X hX using key
  refine ⟨fun g => (X g).A, fun g => (X g).B, fun g => (X g).C, fun g => (hX g).1.symm,
    fun ρ hρ g => (hX g).2.1 ρ hρ, fun combine_arithmetic_bounds g => (hX g).2.2.1 combine_arithmetic_bounds, fun b g hb hgb => ?_⟩
  obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119⟩ := (hX g).2.2.2 b hb hgb
  refine ⟨(pow_le_one_iff two_ne_zero).mp (by rwa [map_pow] at l1), ?_, exi_119⟩
  by_cases hab : a = b
  · subst hab; exact valuation_le_one_of_weighted_square H a hb _ exists_square_decomposition_of_quartic
  · rw [map_mul, other_center_difference_eq_one H b hb a hab, one_mul, map_pow] at exists_square_decomposition_of_quartic
    exact (pow_le_one_iff two_ne_zero).mp exists_square_decomposition_of_quartic


end singular_value_mem_ideal_sq

theorem singular_value_mem_ideal_sq : intermediate_field_valuation_extension_condition := by
  exact singular_value_mem_ideal_sq.statement_proved_2

end w_arith.LevelSeven_1

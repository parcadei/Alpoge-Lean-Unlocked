import P.Frames_M01939

section

noncomputable section
namespace ExplicitBounds_1.height_bound_with_error
open _root_.NumberField Height Module AbcStatement_1 MvPolynomial

namespace FieldValuedPoint
variable {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)

theorem val_eq_hom_of_mem {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [w_arith.V.FieldValuedPoint.val, hx]

theorem place_val_zero : z.val 0 = 0 :=
  (val_eq_hom_of_mem z z.A.zero_mem).trans (map_zero z.φ)

theorem val_100 : z.val 1 = 1 :=
  (val_eq_hom_of_mem z z.A.one_mem).trans (map_one z.φ)

theorem has_value_at_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y :=
    by
  rw [val_eq_hom_of_mem z (add_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, ← map_add]
  rfl

theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y :=
    by
  rw [val_eq_hom_of_mem z (mul_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, ← map_mul]
  rfl

theorem map_inv_of_mem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [place_val_zero]
  · refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← residue_congr_mul z hx hx', mul_inv_cancel₀ h0, val_100]

theorem specialization_bound_of_alg_size {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 := by
  intro h
  have := residue_congr_mul z hy hy'
  rw [mul_inv_cancel₀ h0, val_100, h, zero_mul] at this
  exact one_ne_zero this

theorem val_nat_cast (n : ℕ) : z.val (n : K) = n :=
  (val_eq_hom_of_mem z (natCast_mem z.A n)).trans (map_natCast z.φ n)

theorem val_int_cast (a : ℤ) : z.val (a : K) = a :=
  (val_eq_hom_of_mem z (intCast_mem z.A a)).trans (map_intCast z.φ a)

theorem rat_cast_mem_and_val [CharZero K] [CharZero F] (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
  have h := residue_congr_mul z hr (natCast_mem z.A r.den)
  rw [e, val_int_cast, val_nat_cast] at h
  rw [show (r : F) = r.num / r.den from Rat.cast_def r, eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz),
    ← h]

theorem place_aeval {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, val_int_cast z a⟩
  | add p q hp hq => simpa using ⟨add_mem hp.1 hq.1, by rw [has_value_at_add z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp => simpa using ⟨mul_mem hp.1 (he i), by rw [residue_congr_mul z hp.1 (he i), hp.2]⟩

end FieldValuedPoint

section Height
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg_of_number_field (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem height_zero : ht (0 : F) = 0 := by
  rw [ht, logHeight₁_zero, zero_div]

theorem height_singleton_le : ht (1 : F) = 0 := by
  rw [ht, logHeight₁_one, zero_div]

theorem ht_add_le (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [← mul_div_cancel_left₀ (Real.log 2) hd.ne', ← add_div, ← add_div]
  gcongr

theorem height_mul_le_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem height_axioms_inv (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, logHeight₁_inv]

theorem height_neg (x : F) : ht (-x) = ht x := by
  rw [ht, ht, logHeight₁_neg]

theorem ht_nat_cast_le_log (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp [height_zero]
  | succ n ih =>
    have h := ht_add_le (n : F) 1
    rw [height_singleton_le] at h
    push_cast
    linarith

theorem height_int_cast_le_log (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩ <;> simpa [height_neg] using ht_nat_cast_le_log n

theorem height_rat_cast_le (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  have h := height_mul_le_2 (r.num : F) (r.den : F)⁻¹
  rw [height_axioms_inv, ← div_eq_mul_inv, ← Rat.cast_def] at h
  have := height_int_cast_le_log (F := F) r.num
  have := ht_nat_cast_le_log (F := F) r.den
  linarith

theorem log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem point_height_nonneg (P : Pair) (z : w_arith.V.FieldValuedPoint P.K F) : 0 ≤ point_height P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

end Height

end ExplicitBounds_1.height_bound_with_error

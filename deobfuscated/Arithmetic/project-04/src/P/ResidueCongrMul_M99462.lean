import P.ExistsRightInverseMinorBound_M05259

noncomputable section

open Set

namespace w_arith.HeightTransfer_1

open PolynomialLinearAlgebra_1 PolynomialLinearAlgebra_1.Cone PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (exists_bounded_radical_certificate Dominates_1)

theorem hyperbolic_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun _ _ => by positivity

theorem norm_sq_coordinate_le {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ exists_bounded_radical_certificate v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem radical_certificate_le_card_cube {ι : Type} [Fintype ι] (v : ι → ℂ) {b : ℝ} (h : ∀ i, ‖v i‖ ^ 2 ≤ b) : exists_bounded_radical_certificate v ≤ Fintype.card ι * b :=
  (Finset.sum_le_card_nsmul _ _ b fun i _ => h i).trans_eq (by simp)

theorem exists_coordinate_norm_sq_bound {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) : ∃ i, exists_bounded_radical_certificate v ≤ Fintype.card ι * ‖v i‖ ^ 2 :=
  (Finite.exists_max fun i => ‖v i‖ ^ 2).imp fun _ h => radical_certificate_le_card_cube v h

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K} {n : ℕ}

theorem residue_congr_mul (φ : TorusCoordinateRealization R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [TorusCoordinateRealization.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

theorem valuation_bound_of_curve_expansion (φ : TorusCoordinateRealization R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [TorusCoordinateRealization.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

theorem val_100 (φ : TorusCoordinateRealization R) : φ.val (1 : K) = 1 := by
  simp only [TorusCoordinateRealization.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

theorem specialization_bound_of_alg_size (φ : TorusCoordinateRealization R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h₀ : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul (by rw [← residue_congr_mul φ hs hs', mul_inv_cancel₀ h₀, val_100]; exact one_ne_zero)

theorem radical_bound_pos_of_unit {ι : Type} [Fintype ι] (φ : TorusCoordinateRealization R) {w : ι → K} (i : ι) (hs : w i ∈ R) (hs' : (w i)⁻¹ ∈ R)
    (h₀ : w i ≠ 0) : 0 < exists_bounded_radical_certificate (φ.exi_110 w) :=
  (pow_pos (norm_pos_iff.2 (specialization_bound_of_alg_size φ hs hs' h₀)) 2).trans_le (norm_sq_coordinate_le (φ.exi_110 w) i)

theorem integral_derivation_coordinates (A : Int_103 k K n) (P : weighted_sum_condition K) (a : Fin A.N → Fin n → ℕ) {U : BoundaryClosedFlags (TorusCoordinateRealization R) n}
    (c M s r : ℕ) (real : ClopenCoordinateChart U A.coordinate_derivation A.D) (hA : ∀ i, A.w i ∈ R) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (hω : ∀ b, A.σ b ^ c * integral_polynomial_coefficient A a b ∈ R) (b₀ : Fin A.N) (inv : (A.σ b₀ ^ c * integral_polynomial_coefficient A a b₀)⁻¹ ∈ R)
    (h_loc_16306 : A.σ b₀ ^ c * integral_polynomial_coefficient A a b₀ ≠ 0) {l₀ : Fin P.len} (w₀ : P.w 0 l₀ ≠ 0) (one : P.w 1 l₀ = 1) {q : K}
    (hq : q ∈ R) (hq' : q⁻¹ ∈ R) (q₀ : q ≠ 0)
    (dom : ∀ z : Fin P.len × Fin (n + 1), Dominates_1 k (fun y : Fin A.N × Fin P.len =>
      (A.σ y.1 ^ c * integral_polynomial_coefficient A a y.1) ^ M * P.w 4 y.2 ^ r) (P.w 0 z.1 ^ s * q * A.w (A.o z.2) ^ (c * M))) :
    ∃ h ∈ U.derivation_coordinate_valuation (target A P a U c M s 0 r), h ≠ 0 := by
  classical
  choose B hB using fun z : Fin P.len × Fin (n + 1) => real.absolute_value_extension_estimate _ _ _
    (fun y => by exact R.mul_mem (R.pow_mem (hω y.1) M) (R.pow_mem (hw 4 y.2).1 r))
    (by exact R.mul_mem (R.mul_mem (R.pow_mem (hw 0 z.1).1 s) hq) (R.pow_mem (hA _) _)) (dom z)
  refine ⟨U.Ω.indicator (TorusCoordinateRealization.val q), ⟨fun O σ hσ => ((real.germ_control_of_bounded_norm q hq).1 O σ hσ).congr fun ζ hζ => by
    simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1], fun x hx => indicator_of_notMem hx _,
    (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((∑ z, |B z|) * (A.N * P.len)), fun φ hφ => ?_⟩, fun h => ?_⟩
  swap
  · obtain ⟨x, hx⟩ := real.matrix_bound_of_analytic_bound.2.nonempty
    exact specialization_bound_of_alg_size x hq hq' q₀ ((indicator_of_mem hx _).symm.trans (congrFun h x))
  have : Nonempty (Fin P.len) := ⟨l₀⟩
  have N₀ := radical_bound_pos_of_unit φ l₀ (hw 0 l₀).1 (hw 0 l₀).2 w₀
  have N₁ : 1 ≤ exists_bounded_radical_certificate (φ.exi_110 (P.w 1)) := by simpa [TorusCoordinateRealization.exi_110, one, val_100] using norm_sq_coordinate_le (φ.exi_110 (P.w 1)) l₀
  have h_loc_21595 := radical_bound_pos_of_unit φ (w := fun b => A.σ b ^ c * integral_polynomial_coefficient A a b) b₀ (hω b₀) inv h_loc_16306
  have N₄ := hyperbolic_bound_nonneg (φ.exi_110 (P.w 4))
  have h_loc_18555 := hyperbolic_bound_nonneg (φ.exi_110 A.coordinate_derivation)
  have sum : exists_bounded_radical_certificate (φ.exi_110 (A.w ∘ A.o)) = 1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation) := by
    simp only [exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110, Fin.sum_univ_succ, Function.comp, A.one, val_100, norm_one, one_pow]
    rfl
  obtain ⟨l, hl⟩ := exists_coordinate_norm_sq_bound (φ.exi_110 (P.w 0))
  obtain ⟨i, hi⟩ := exists_coordinate_norm_sq_bound (φ.exi_110 (A.w ∘ A.o))
  rw [sum] at hi
  have pro_100 := radical_certificate_le_card_cube (φ.exi_110 fun y : Fin A.N × Fin P.len => (A.σ y.1 ^ c * integral_polynomial_coefficient A a y.1) ^ M * P.w 4 y.2 ^ r)
    (b := exists_bounded_radical_certificate (φ.exi_110 fun b => A.σ b ^ c * integral_polynomial_coefficient A a b) ^ M * (1 + exists_bounded_radical_certificate (φ.exi_110 (P.w 4))) ^ r) fun y => by
      rw [TorusCoordinateRealization.exi_110, residue_congr_mul φ (R.pow_mem (hω _) _) (R.pow_mem (hw 4 _).1 _), valuation_bound_of_curve_expansion φ (hω _), valuation_bound_of_curve_expansion φ (hw 4 _).1,
        norm_mul, norm_pow, norm_pow, mul_pow, pow_right_comm _ M, pow_right_comm _ r]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (norm_sq_coordinate_le (φ.exi_110 fun b => A.σ b ^ c * integral_polynomial_coefficient A a b) y.1) M)
        (pow_le_pow_left₀ (by positivity) ((norm_sq_coordinate_le (φ.exi_110 (P.w 4)) y.2).trans (by linarith)) r) (by positivity)
        (by positivity)
  have key := (hB (l, i) φ).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun z => |B z|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _))) pro_100 (hyperbolic_bound_nonneg _) (by positivity))
  rw [residue_congr_mul φ (R.mul_mem (R.pow_mem (hw 0 _).1 _) hq) (R.pow_mem (hA _) _), residue_congr_mul φ (R.pow_mem (hw 0 _).1 _) hq,
    valuation_bound_of_curve_expansion φ (hw 0 _).1, valuation_bound_of_curve_expansion φ (hA _), norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow,
    pow_right_comm _ s, pow_right_comm _ (c * M)] at key
  have value : Real.exp (target A P a U c M s 0 r φ) = exists_bounded_radical_certificate (φ.exi_110 fun b => A.σ b ^ c * integral_polynomial_coefficient A a b) ^ M *
      (1 + exists_bounded_radical_certificate (φ.exi_110 (P.w 4))) ^ r * exists_bounded_radical_certificate (φ.exi_110 (P.w 1)) ^ s /
        (exists_bounded_radical_certificate (φ.exi_110 (P.w 0)) ^ s * (1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation)) ^ (c * M)) := by
    refine (congrArg Real.exp ?_).trans (Real.exp_log (by positivity))
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, target, transcendental_reciprocal_coprime, weighted_sum_condition.exists_embedding_transcendental_image, weighted_sum_condition.exi_138, BoundaryClosedFlags.α, real.proj, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [indicator_of_mem hφ, value, mul_div_assoc', le_div_iff₀ (by positivity)]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at key hl hi
  calc _ ≤ ‖φ.val q‖ ^ 2 * ((P.len * ‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ((n + 1) * ‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ N₀.le hl s) (pow_le_pow_left₀ (by positivity) hi _)
          (by positivity) (by positivity)) (by positivity)
    _ = (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ‖φ.val q‖ ^ 2 *
          (‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) * 1 := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left key (by positivity)) (one_le_pow₀ (n := s) N₁) zero_le_one
          (by positivity)).trans_eq (by ring)

end w_arith.HeightTransfer_1

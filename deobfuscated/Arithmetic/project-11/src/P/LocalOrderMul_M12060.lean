import P.AbsoluteValueOfGaloisModel_M25305

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
open Polynomial NumberField IsDedekindDomain NumberFieldPolynomials_7.dedekind_domain_field_condition_2

namespace dedekind_estimate_reduction

theorem extended_substitution_sum_smul {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) :
    extended_substitution t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * extended_substitution t (v b) f := by
  simp only [extended_substitution, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem padic_norm_le_one {q : ℕ} [Fact q.Prime] {r : ℚ} (h : 0 ≤ padicValRat q r) :
    padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_le) (by omega)

theorem number_field_matrix_coordinate_bound {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} {q : ℕ} [Fact q.Prime]
    {C : Matrix (Fin s) (Fin s) ℚ} (hG : rational_matrix_approximation d s e x₀ v x V) (a : Fin s)
    (hC : finite_place_vector_condition q x ((C * V) a)) :
    ∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      padicNorm q (extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) ((((q : ℚ) • C) * v) a) f) ≤ 1 := by
  intro f hf
  have height_bihomogeneous_le : (((q : ℚ) • C) * v) a = fun l' => ∑ b, ((q : ℚ) * C a b) * v b l' := by
    funext l'
    simp [Matrix.mul_apply, Matrix.smul_apply]
  rw [height_bihomogeneous_le, extended_substitution_sum_smul]
  by_cases h0 : MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f = 0
  · simp [extended_substitution, h0]
  obtain ⟨l, -, hV⟩ := hG.2.2.2.2.2 f hf h0
  obtain ⟨c, hc, hl⟩ := hC
  have key : ∑ b, (q : ℚ) * C a b * extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (v b) f =
      q * ((C * V) a l / x l - c * padicValRat q (x l)) + (q * c) * padicValRat q (x l) := by
    simp only [← hV, Matrix.mul_apply, Finset.sum_div]
    rw [mul_sub, Finset.mul_sum]
    ring_nf
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
  · have h1 := (padicNorm.padicNorm_p_lt_one_of_prime (p := q)).le
    have h2 := padic_norm_le_one (hl l)
    nlinarith [padicNorm.nonneg (p := q) ((C * V) a l / x l - c * padicValRat q (x l))]
  · have h1 := padic_norm_le_one hc
    have h2 := padicNorm.of_int (p := q) (padicValRat q (x l))
    nlinarith [padicNorm.nonneg (p := q) (q * c)]

theorem local_order_mul {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) {y z : L}
    (hy : y ≠ 0)
    (hz : z ≠ 0) : IntegralPolynomialModel.local_valuation_weight w q (y * z) = IntegralPolynomialModel.local_valuation_weight w q y +
        IntegralPolynomialModel.local_valuation_weight w q z := by
  unfold IntegralPolynomialModel.local_valuation_weight IntegralPolynomialModel.submodule_exponent
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  push_cast
  ring

theorem submodule_exponent_ne_zero {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) :
    IntegralPolynomialModel.submodule_exponent w (q : L) ≠ 0 := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have eva_108 : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have h := (WithZero.log_lt_log eva_108 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold IntegralPolynomialModel.submodule_exponent
  omega

theorem local_weight_of_prime_power {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) (s : ℕ) :
    IntegralPolynomialModel.local_valuation_weight w q ((q : L) ^ s) = s := by
  have h : (IntegralPolynomialModel.submodule_exponent w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (submodule_exponent_ne_zero hw)
  have hp : IntegralPolynomialModel.submodule_exponent w ((q : L) ^ s) = s * IntegralPolynomialModel.submodule_exponent w (q : L) := by
    unfold IntegralPolynomialModel.submodule_exponent
    rw [map_pow, WithZero.log_pow]
    ring
  unfold IntegralPolynomialModel.local_valuation_weight
  rw [hp]
  push_cast
  field_simp

end dedekind_estimate_reduction

open dedekind_estimate_reduction in
theorem dedekind_estimate : dedekind_estimate_reduction := by
  intro _ h_loc_10984 h_loc_14536 derivation_mem_2 F L ι _ _ _ _ d s e x₀ v x V ψ w q C hG hw first_period_eq hC h_loc_3002
  have : Fact q.Prime := ⟨hw.1⟩
  set K : ℝ := d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))
  set C' : Matrix (Fin s) (Fin s) ℚ := (q : ℚ) • C with hC'
  set N := embedding_evaluation_matrix x₀ ψ (C' * v) with hN
  obtain ⟨hd, hx0, hx1, -, h_exists_154, -⟩ := id hG
  have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hD0 : (embedding_evaluation_matrix x₀ ψ (C * v)).det ≠ 0 := by
    rw [h_loc_10984]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) first_period_eq
  have dif_105 : N.det = (q : L) ^ s * (embedding_evaluation_matrix x₀ ψ (C * v)).det := by
    rw [hN, h_loc_10984, h_loc_10984, hC', Matrix.det_smul, Fintype.card_fin]
    push_cast
    ring
  have hentry : ∀ a a', N a a' ≠ 0 →
      IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight w q) (ψ a' x₀) - K - 0 ≤
          IntegralPolynomialModel.local_valuation_weight w q (N a a') := by
    intro a a' eva_108
    have h_le_7000 : dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ ((C' * v) a) ≠ 0 := fun h0 => eva_108 (by simp [hN, embedding_evaluation_matrix, h0])
    have height_bihomogeneous_le : (C' * v) a = fun l => ∑ b, C' a b * v b l := by
      funext l
      simp [Matrix.mul_apply]
    obtain ⟨γ, hγ⟩ := h_exists_154 (C' a)
    rw [← height_bihomogeneous_le] at hγ
    have hb := (h_loc_14536 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ h_le_7000
      (number_field_matrix_coordinate_bound hG a (h_loc_3002 a))).1
    simpa [hN, embedding_evaluation_matrix] using hb
  have h_loc_3471 := derivation_mem_2 L w q s N
      (fun a' => IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight w q) (ψ a' x₀) - K)
          (fun _ _ => 0) hw
    (fun _ _ => le_refl 0) hentry (by rw [dif_105]; exact mul_ne_zero (pow_ne_zero _ hq) hD0)
  rw [dif_105, local_order_mul w q (pow_ne_zero _ hq) hD0, dedekind_estimate_reduction.local_weight_of_prime_power hw] at h_loc_3471
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_loc_3471
  linarith

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests

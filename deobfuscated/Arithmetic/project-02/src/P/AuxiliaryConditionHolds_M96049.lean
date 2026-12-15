import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837

open NumberField Module
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets

private theorem sum_padic_orders_mul_log_two_le_log_abs (s : Finset Nat.Primes) {D : ℤ} (hD : D ≠ 0) :
    ((∑ P ∈ s, padicValInt P D : ℕ) : ℝ) * Real.log 2 ≤ Real.log |(D : ℝ)| := by
  have hdvd : (∏ P ∈ s, ((P : ℕ) : ℤ) ^ padicValInt P D) ∣ D := by
    refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) fun P _ => ?_
    · refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes P.2 Q.2).2 fun h => hPQ (Subtype.ext h)
    · have := Fact.mk P.2
      exact padicValInt_dvd D
  have hle : (2 : ℤ) ^ (∑ P ∈ s, padicValInt P D) ≤ |D| := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_).trans
      (Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd))
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.2.two_le) _
  have hle' : (2 : ℝ) ^ (∑ P ∈ s, padicValInt P D) ≤ |(D : ℝ)| := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hle'

theorem auxiliary_condition_holds_2 : arithmetic_prime_condition_of_splitting := by
  intro h_arg_2270 A n S₀ ξ exists_bihomogeneous_coordinates hκ cont
  obtain ⟨-, h_loc_18314, -⟩ := h_arg_2270 A.F
  choose s hs using h_loc_18314
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      exists_bihomogeneous_coordinates := exists_bihomogeneous_coordinates
      W := S₀.W.sigma s
      pmin := S₀.pmin
      residue_polynomial_1 := S₀.residue_polynomial_1
      hP := fun P hP => S₀.hP P.1 (mem P hP)
      lam := S₀.lam
      κ := S₀.κ'
      parameter_nonneg_4 := hκ
      ζ := S₀.ζ'
      ξ := ξ
      cont := fun P hP => cont P.1 (mem P hP)
      ThetaAdditionLaw := S₀.ThetaAdditionLaw
      auxiliary_matrix_minor := S₀.auxiliary_matrix_minor
      η := S₀.η
      one_le := S₀.one_le
      inv_sq_pos := S₀.inv_sq_pos },
    { mem := mem
      card := ?_
      eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      zeta := rfl }⟩
  have hD := discr_ne_zero A.F
  have hsum : S₀.W.card * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ∑ P ∈ S₀.W, padicValInt P (discr A.F) :=
    calc S₀.W.card * finrank ℚ A.F = ∑ _P ∈ S₀.W, finrank ℚ A.F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S₀.W, ((s P).card + 2 * padicValInt P (discr A.F)) :=
          Finset.sum_le_sum fun P _ => hs P
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_sigma]
  have hsum' : (S₀.W.card : ℝ) * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have wed_100 := sum_padic_orders_mul_log_two_le_log_abs S₀.W hD
  have hL : 0 ≤ Real.log |(discr A.F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hD)
  have exc_100 := Real.log_two_gt_d9
  have hd : (0 : ℝ) < finrank ℚ A.F := Nat.cast_pos.2 finrank_pos
  have height_cons_one_le_sum : (0 : ℝ) ≤ ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [SubobjectIntervalQuotient.card, MaskedCoefficientBounds.dim, log_discriminant]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

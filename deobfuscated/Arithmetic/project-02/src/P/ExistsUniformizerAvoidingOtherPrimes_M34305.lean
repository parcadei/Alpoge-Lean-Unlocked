import P.ValuationChartOfTranscendental_M99901

noncomputable section
namespace w_arith.UniformTestBounds.IntegralFieldExtensions_5
open has_bounded_polynomial_representation.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L] {m : ℕ}

omit [IsAlgClosed K] [CharZero K] [Mie_100 K L] in
theorem exists_differential_decomposition (c : AnalyticLocalSection K L m) (d : Derivation K L L) (H : K[X][Y]) :
    ∃ α ∈ c.ring ⊤, d (c.val H) = α * d c.φ + c.val (derivative H) * d c.z := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨α, hα, e⟩ := hp
    obtain ⟨β, hβ, e'⟩ := hq
    refine ⟨α + β, add_mem hα hβ, ?_⟩
    simp only [AnalyticLocalSection.val, map_add] at e e' ⊢
    rw [e, e']
    ring
  | monomial n a =>
    have wed_100 : ∀ (k : ℕ) (b : K[X]), c.val (monomial k b) = aeval c.φ b * c.z ^ k := fun k b => by
      simp [transfer_of_surjective_reindexing]
    refine ⟨aeval c.φ (derivative a) * c.z ^ n, mul_mem (adjoin_root_elim_eq (by simp) fun _ => trivial)
      (pow_mem (coordinate_mem_generated_field (by simp)) _), ?_⟩
    rw [derivative_monomial, wed_100, wed_100, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [IsAlgClosed K] [CharZero K] [Mie_100 K L] in
theorem derivative_ratio_mem_ring (c : AnalyticLocalSection K L m) (d : Derivation K L L) (hφ : d c.φ ≠ 0) (hG : c.val c.G = 0)
    (hne_106 : c.val (derivative c.G) ≠ 0) (h_loc_3456 : (c.val (derivative c.G))⁻¹ ∈ c.ring ⊤) :
    ∀ y ∈ c.ring ⊤, d y / d c.φ ∈ c.ring ⊤ := by
  have hz : d c.z / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := exists_differential_decomposition c d c.G
    rw [hG, map_zero] at e
    have : d c.z / d c.φ = -(α * (c.val (derivative c.G))⁻¹) := by
      field_simp
      linear_combination -e
    rw [this]
    exact neg_mem (mul_mem hα h_loc_3456)
  have wed_100 : d (c.val c.h) / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := exists_differential_decomposition c d c.h
    rw [e, add_div, mul_div_cancel_right₀ _ hφ, mul_div_assoc]
    exact add_mem hα (mul_mem (aeval_aeval_mem_subring c fun _ _ => trivial) hz)
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, -, rfl⟩ | rfl | rfl | rfl
    · rw [Derivation.map_algebraMap, zero_div]
      exact zero_mem _
    · rw [div_self hφ]
      exact one_mem _
    · exact hz
    · rw [Derivation.leibniz_inv, smul_eq_mul, mul_div_assoc]
      exact mul_mem (neg_mem (pow_mem (coordinate_mem_generated_field (by simp)) _)) wed_100
  | zero => rw [map_zero, zero_div]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero, zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, add_div]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg, neg_div]; exact neg_mem hx
  | mul x y homogeneous_relation_matrix my hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc]
    exact add_mem (mul_mem homogeneous_relation_matrix hy) (mul_mem my hx)

theorem exists_uniformizer_avoiding_other_primes (h : AffineRatioCoverBounds) {f : L} (hf : Transcendental K f) (P : PadicComplexValuation K L) (hP : P.1 f ≤ 1) :
    ∃ w ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f, P.valuation_pow_degree_le_of_total_degree_le w = 1 := by
  classical
  have pair_eq_code_of_equality : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨R, hR⟩ := specialization_comparison (k := K) (t := f⁻¹) (fun e => hf (IsAlgebraic.inv_iff.1 e)) 0
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 pair_eq_code_of_equality))] at hR
  have eva_108 : ∀ Q : PadicComplexValuation K L, Q.1 f ≤ 1 → Q ≠ R := fun Q hQ e => hR.not_ge (e ▸ hQ)
  let D : ℤ → Isr_100 K L := fun n => Finsupp.single R (2 * (prime_matrix_condition_of_siegel_geometry K L : ℤ) + 2) + Finsupp.single P (-n)
  have exists_weighted_homogeneous_monic_relation : ∀ n, (D n).degree = 2 * (prime_matrix_condition_of_siegel_geometry K L : ℤ) + 2 - n := fun n => by
    simp only [D, map_add, Finsupp.degree_single]
    ring
  have hP' : ∀ n, D n P = -n := fun n => by simp [D, (eva_108 P hP).symm]
  have hQ' : ∀ n Q, Q ≠ P → D n Q = D 1 Q := fun n Q hQ => by simp [D, Finsupp.single_apply, hQ.symm]
  have h_ne_zero_368 : ∀ Q, Q ≠ R → D 1 Q ≤ 0 := fun Q hQ => by
    simp only [D, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hQ.symm]
    split_ifs <;> simp
  have h1 := (h.exists_nonsingular_derivative_matrix K L).1 (D 1) (by rw [exists_weighted_homogeneous_monic_relation]; omega)
  have h2 := (h.exists_nonsingular_derivative_matrix K L).1 (D 2) (by rw [exists_weighted_homogeneous_monic_relation]; omega)
  rw [exists_weighted_homogeneous_monic_relation] at h1 h2
  have hle : galois_double_theta_translate (D 2) ≤ galois_double_theta_translate (D 1) := theta_translate_mono fun Q => by
    by_cases e : Q = P
    · rw [e, hP', hP']; norm_num
    · rw [hQ' 2 Q e]
  have hlt : galois_double_theta_translate (D 2) < galois_double_theta_translate (D 1) := lt_of_le_of_ne hle fun e => by
    have : lie_residual_commutes (D 2) = lie_residual_commutes (D 1) := by rw [lie_residual_commutes, lie_residual_commutes, e]
    omega
  obtain ⟨w, hw, hw'⟩ := SetLike.exists_of_lt hlt
  have wei_121 : w ≠ 0 := fun e => hw' (e ▸ zero_mem _)
  rw [mem_divisor_space_iff_2 wei_121] at hw hw'
  refine ⟨w, ((h.closure K L ⊤ (fun _ => trivial) f hf).2.2.2.1 w).2 fun Q hQ => ?_, ?_⟩
  · have := hw Q
    have := h_ne_zero_368 Q (eva_108 Q hQ)
    exact (Q.valuation_exponent_nonneg w).1 (by omega)
  · have a := hw P
    rw [hP'] at a
    by_contra c
    refine hw' fun Q => ?_
    by_cases e : Q = P
    · rw [e, hP']; omega
    · rw [hQ' 2 Q e]; exact hw Q

end w_arith.UniformTestBounds.IntegralFieldExtensions_5

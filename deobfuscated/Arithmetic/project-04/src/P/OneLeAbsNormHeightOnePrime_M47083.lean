import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.BoundedCoefficientFamily_M44476
import P.NumberFieldLocalConditionHolds_M68368
import P.AbelianRange_M74505

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.G.WeierstrassArithmetic_2

open residue_matrix_condition_6 residue_matrix_condition_6.G NumberField IsDedekindDomain IntermediateField

theorem one_le_abs_norm_height_one_prime {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le

theorem height_one_prime_estimate_9 : G.dedekind_field_condition_51 := by
  intro F _ _ t h0 h1
  classical
  have h_loc_21736 : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have finite_log_norm_support : ∀ x : F, x ≠ 0 → {w : HeightOneSpectrum (𝓞 F) | w.valuation F x ≠ 1}.Finite := by
    intro x hx
    have h2 : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
    refine (h2.image FinitePlace.maximalIdeal).subset ?_
    intro w hw
    refine ⟨FinitePlace.mk w, ?_, FinitePlace.maximalIdeal_mk w⟩
    simp only [Function.mem_mulSupport, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    intro h
    exact hw ((finite_abs_eq_one_iff w x).1 h)
  have hfin : {w : HeightOneSpectrum (𝓞 F) | w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1}.Finite :=
    (finite_log_norm_support t h0).union (finite_log_norm_support _ h_loc_21736)
  have hS : ∀ w, w ∈ hfin.toFinset ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1) := fun w => by simp
  have h_loc_1568 : weierstrass_height F t = ∏ w ∈ hfin.toFinset, (Ideal.absNorm w.asIdeal : ℝ) := by
    unfold weierstrass_height
    rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset)]
    · apply Finset.prod_congr rfl
      intro w hw
      rw [if_pos ((hS w).1 hw)]
    · intro w hw
      by_contra hn
      apply (Function.mem_mulSupport.1 hw)
      rw [if_neg (fun h => hn (Finset.mem_coe.2 ((hS w).2 h)))]
  have exh_100 : Real.log (weierstrass_height F t) = ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [h_loc_1568, Real.log_prod]
    intro w _
    have := one_le_abs_norm_height_one_prime w
    linarith
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  refine ⟨?_, hfin.toFinset, hS, ?_⟩
  · unfold number_field_height_1
    rw [exh_100]
    exact div_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg (one_le_abs_norm_height_one_prime w)) hd.le
  · unfold number_field_height_1
    rw [exh_100]

theorem height_one_norm_estimate : G.dedekind_field_condition_32 := by
  intro F _ _ m hm S hS
  classical
  have hdvd : ∏ w ∈ S, w.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    have := Finset.prod_primes_dvd (s := S.image (fun w => w.asIdeal)) (Ideal.span {(m : 𝓞 F)})
      (by
        intro a ha
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha
        exact w.prime)
      (by
        intro a ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
        exact Ideal.dvd_span_singleton.2 (hS w hw))
    rwa [Finset.prod_image (fun a _ b _ h => HeightOneSpectrum.ext h)] at this
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h2
  have h3 : ∏ w ∈ S, Ideal.absNorm w.asIdeal ≤ m ^ Module.finrank ℚ F := Nat.le_of_dvd (by positivity) h2
  have h4 : ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ≤ (m : ℝ) ^ Module.finrank ℚ F := by exact_mod_cast h3
  have h5 : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) :=
    Finset.prod_pos fun w _ => lt_of_lt_of_le one_pos (one_le_abs_norm_height_one_prime w)
  calc ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) = Real.log (∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ)) := by
        rw [Real.log_prod]
        intro w _
        have := one_le_abs_norm_height_one_prime w
        linarith
    _ ≤ Real.log ((m : ℝ) ^ Module.finrank ℚ F) := Real.log_le_log h5 h4
    _ = (Module.finrank ℚ F : ℝ) * Real.log m := by rw [Real.log_pow]


theorem height_one_place_estimate_1 : G.local_taylor_congruence_descent := by
  intro E F _ _ _ _ φ w wei_121 c hc hφ y q T ⟨hy, hq, ht, hT⟩
  have hc0 : c ≠ 0 := hc.ne'
  have diagonal_exponent_le_add_one : ∀ x : E, Core.finite_place_absolute_value w (φ x) ≤ 1 → Core.finite_place_absolute_value wei_121 x ≤ 1 := by
    intro x hx
    rw [hφ] at hx
    exact (pow_le_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hc0).1 hx
  refine ⟨fun i => (abelian_range _ _).1 (diagonal_exponent_le_add_one _ ((abelian_range _ _).2 (hy i))),
    fun i => (abelian_range _ _).1 (diagonal_exponent_le_add_one _ ((abelian_range _ _).2 (hq i))), ?_, ?_⟩
  · have : Core.finite_place_absolute_value w (φ (q 0 - y 0)) < 1 := by simpa using ht
    rw [hφ] at this
    exact (pow_lt_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hc0).1 this
  · intro i hi
    have h := hT i hi
    have e1 : ∀ P : MvPolynomial (Fin 5) ℤ, MvPolynomial.aeval (fun i => φ (y i)) P =
        φ (MvPolynomial.aeval y P) := by
      intro P
      have := MvPolynomial.map_aeval (R := ℤ) y φ P
      rw [this, MvPolynomial.aeval_def]
      congr 1
      exact Subsingleton.elim _ _
    have e2 : ((T.factorial : F) * (φ (q i) - ∑ j ∈ Finset.range T,
          MvPolynomial.aeval (fun i => φ (y i)) ((D ℤ)^[j] (MvPolynomial.X i)) * (φ (q 0) - φ (y 0)) ^ j / (j.factorial : F))) =
        φ ((T.factorial : E) * (q i - ∑ j ∈ Finset.range T,
          MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) * (q 0 - y 0) ^ j / (j.factorial : E))) := by
      simp only [e1, map_mul, map_sub, map_sum, map_div₀, map_pow, map_natCast]
    rw [e2, ← map_sub, hφ, hφ, ← pow_mul, mul_comm c T, pow_mul] at h
    exact (pow_le_pow_iff_left₀ (AbsoluteValue.nonneg _ _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc0).1 h

theorem number_field_extension_bound_4 : G.finite_embedding_condition := by
  intro E F _ _ _ _ φ y M
  have e1 : ∀ P : MvPolynomial (Fin 5) ℤ, MvPolynomial.aeval (fun i => φ (y i)) P =
      φ (MvPolynomial.aeval y P) := by
    intro P
    have := MvPolynomial.map_aeval (R := ℤ) y φ P
    rw [this, MvPolynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  have e2 : ∀ P : MvPolynomial (Fin 5) ℚ, MvPolynomial.aeval (fun i => φ (y i)) P =
      φ (MvPolynomial.aeval y P) := by
    intro P
    have := MvPolynomial.map_aeval (R := ℚ) y φ P
    rw [this, MvPolynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  constructor
  · unfold Num_100
    rw [e1, e1, map_eq_zero, map_ne_zero]
  · unfold Core.IntegralMatrixWitness
    simp only [e2, map_eq_zero]



end residue_matrix_condition_6.G.WeierstrassArithmetic_2

namespace residue_matrix_condition_6.G

theorem height_one_field_condition : dedekind_field_condition_51 := WeierstrassArithmetic_2.height_one_prime_estimate_9

theorem number_field_height_one_condition : dedekind_field_condition_32 := WeierstrassArithmetic_2.height_one_norm_estimate

theorem number_field_height_one_property_1 : local_taylor_congruence_descent := WeierstrassArithmetic_2.height_one_place_estimate_1

theorem number_field_structure_bound : finite_embedding_condition := WeierstrassArithmetic_2.number_field_extension_bound_4

end residue_matrix_condition_6.G

import P.LogResidueNorm_M68960
import P.HouseLeOfForallInfinitePlace_M34463
import P.AbsDiscriminantLeHousePow_M62845
import P.ModularSizeMulLe_M64882
import P.ExistsUniformValuationBoundOfIsAlgebra_M95527
import P.VanishingOfOppositeLinearForms_M23309
import P.EtaleSolutionCombinedBound_M98778
import P.AffineRelationSystem_M56484
import P.ExistsBoundedIntEvalNeZero_M71008
import P.MatrixListProdBound_M52671
import P.DisjointAverageNormDistBounds_M58801
import P.ExistsNonzeroHomogeneousAuxiliary_M29992
import P.ExistsMultipleOfEigenvalueMem_M48689
import P.EtaleSolution_M71087
import P.RadicalBoundCondition_M07174
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem house_int_mul_pow_le (m : ℤ) (y : F) (k : ℕ) :
    house ((m : F) * y ^ k) ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs, house_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg y) (le_max_right _ _) k)
    (abs_nonneg _)

private theorem abs_norm_span_le_house (c : 𝓞 F) :
    ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ max 1 (house (c : F)) ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
    ← NumberFieldNorm_2.prod_embedding_norms_eq_abs_norm,
    ← NumberFieldNorm_2.card_embeddings_eq_finrank, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ =>
    (norm_embedding_le_house _ σ.toRingHom).trans (le_max_right _ _)

private theorem exists_bounded_remainder (θ : 𝓞 F) (pb : PowerBasis ℚ F) (hpb : pb.gen = θ)
    (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (x : 𝓞 F) (ν : ℤ) (hν : 0 < ν) :
    ∃ s w : 𝓞 F, (n : 𝓞 F) * x = s + (ν : 𝓞 F) * w ∧
      house (s : F) ≤ finrank ℚ F * ((ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F) := by
  have hθ : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) (hpb ▸ hθ) x.isIntegral_coe
  rw [hpb, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have h_monic_17 : (minpoly ℤ (θ : F)).Monic := minpoly.monic hθ
  set q := p %ₘ minpoly ℤ (θ : F)
  have exists_weighted_homogeneous_monic_relation : q.natDegree < finrank ℚ F := by
    refine (Polynomial.natDegree_modByMonic_lt p h_monic_17 (minpoly.ne_one ℤ _)).trans_le ?_
    rw [← h_monic_17.natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ]
    exact minpoly.natDegree_le _
  have hq : Polynomial.aeval θ q = (n : 𝓞 F) * x := by
    apply RingOfIntegers.ext
    have h : ((Polynomial.aeval θ q : 𝓞 F) : F) = Polynomial.aeval (θ : F) q :=
      (Polynomial.aeval_algebraMap_apply F θ q).symm
    have hp' : Polynomial.aeval (θ : F) p = Algebra.discr ℚ pb.basis • (x : F) := hp
    rw [h, Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ _), hp', ← hn]
    simp [Algebra.smul_def]
  refine ⟨∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i,
    ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i / ν : ℤ) : 𝓞 F) * θ ^ i, ?_, ?_⟩
  · rw [← hq, Polynomial.aeval_eq_sum_range' exists_weighted_homogeneous_monic_relation, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Int.mul_ediv_add_emod (q.coeff i) ν]
    ring
  · push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    calc _ ≤ ∑ _i ∈ Finset.range (finrank ℚ F), (ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F :=
          Finset.sum_le_sum fun i hi => (house_int_mul_pow_le _ _ _).trans <| by
            have h0 : 0 ≤ q.coeff i % ν := Int.emod_nonneg _ hν.ne'
            gcongr
            · rw [abs_of_nonneg (by exact_mod_cast h0)]
              exact_mod_cast (Int.emod_lt_of_pos _ hν).le
            · exact le_max_left _ _
            · exact (Finset.mem_range.1 hi).le
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem log_max_one_le_field_bound {x : ℝ}
    (hx : x ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2) :
    Real.log (max 1 x) ≤ (finrank ℚ F + 3) * w_arith.translated_modular_norm.number_field_log_bound F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hsq : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hD
  have h2 : (1 : ℝ) ≤ 2 ^ finrank ℚ F := one_le_pow₀ one_le_two
  have hle : max 1 x ≤ 2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)| := by
    rw [pow_add]
    exact max_le (by nlinarith) (by nlinarith)
  have exh_100 : Real.log (2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)|) =
      (finrank ℚ F + 2) * Real.log 2 + Real.log |(discr F : ℝ)| / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (abs_nonneg _)]
    push_cast
    ring
  have h := (Real.log_le_log (by positivity) hle).trans_eq exh_100
  have h_loc_5194 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_le_6487 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  unfold w_arith.translated_modular_norm.number_field_log_bound
  nlinarith [mul_le_mul_of_nonneg_left h_loc_5194 (by positivity : (0 : ℝ) ≤ finrank ℚ F + 2),
    mul_nonneg hd h_le_6487]

theorem exists_resultant_bezout_coeffs {F : Type} [Field F] [NumberField F] (a c : 𝓞 F) (hc : c ≠ 0) :
    ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
      Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) +
        integral_degree_bound_5 (finrank ℚ F) * w_arith.translated_modular_norm.number_field_log_bound F ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator s ≤ finrank ℚ F * w_arith.translated_modular_norm.lie_hom_of_commutator c + integral_degree_bound_5 (finrank ℚ F) * w_arith.translated_modular_norm.number_field_log_bound F := by
  obtain ⟨θ, hθ, h_loc_5006⟩ := NumberFieldNorm_2.exists_integral_generator_with_bounded_house F
  obtain ⟨pb, hpb⟩ := NumberFieldNorm_2.exists_power_basis_of_adjoin_eq_top (θ : F) hθ
  obtain ⟨n, hn⟩ := NumberFieldNorm_2.exists_int_discr_power_basis pb (hpb ▸ θ.isIntegral_coe)
  set d := finrank ℚ F
  set H := max 1 (house (θ : F))
  have hle_101 : 1 ≤ H := le_max_left _ _
  have hnle : |(n : ℝ)| ≤ (2 * H) ^ (2 * (d * d)) := by
    simpa [← pb.finrank] using
      NumberFieldNorm_2.abs_discriminant_le_house_pow pb n hn H hle_101 (hpb ▸ le_max_right _ _)
  have form_nonneg_of_mem : n ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [← hn, Int.cast_zero])
  have lie_103 : Ideal.absNorm (Ideal.span {a, c}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact fun h => hc (by simpa [h] using (Ideal.subset_span (by simp) : c ∈ Ideal.span {a, c}))
  have h_loc_5653 : Ideal.absNorm (Ideal.span {c}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨s₀, t₀, hst⟩ := Ideal.mem_span_pair.1 (Ideal.absNorm_mem (Ideal.span {a, c}))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {c}))
  obtain ⟨s, w, hlo_119, hs⟩ := exists_bounded_remainder θ pb hpb n hn s₀
    (Ideal.absNorm (Ideal.span {c}) : ℤ) (by exact_mod_cast Nat.pos_of_ne_zero h_loc_5653)
  push_cast at hlo_119 hs
  have h_le_6254 : Real.log H ≤ (d + 3) * w_arith.translated_modular_norm.number_field_log_bound F := log_max_one_le_field_bound h_loc_5006
  have coefficient_norm_4 : 1 ≤ w_arith.translated_modular_norm.number_field_log_bound F := by
    unfold w_arith.translated_modular_norm.number_field_log_bound
    linarith [Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F) :
      (1 : ℝ) ≤ |(discr F : ℝ)|)]
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos
  have h_loc_5194 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hB : (integral_degree_bound_5 d : ℝ) = 100 * ((d : ℝ) + 1) ^ 3 := by
    simp [integral_degree_bound_5]
  refine ⟨s, n * t₀ + g * w * a, n * Ideal.absNorm (Ideal.span {a, c}), ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero form_nonneg_of_mem (by exact_mod_cast lie_103)
  · push_cast
    linear_combination (n : 𝓞 F) * hst - a * hlo_119 + w * a * hg
  · have hnpos : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast form_nonneg_of_mem)
    have h_le_4945 : Real.log |(n : ℝ)| ≤ 2 * (d * d) * (Real.log 2 + Real.log H) := by
      have := Real.log_le_log hnpos hnle
      rwa [Real.log_pow, Real.log_mul two_ne_zero (by positivity), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat] at this
    have hA : (0 : ℝ) ≤ 2 * (d * d) := by positivity
    have exists_mvpolynomial_of_bivariate : 2 * ((d : ℝ) * d) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio has_matrix_derivative_at_ratio) has_matrix_derivative_at_ratio, mul_nonneg has_matrix_derivative_at_ratio has_matrix_derivative_at_ratio]
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Real.log_mul hnpos.ne' (by positivity),
      Nat.abs_cast, hB]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h_loc_5194 h_le_6254) hA,
      mul_le_mul_of_nonneg_left coefficient_norm_4 hA, mul_le_mul_of_nonneg_right exists_mvpolynomial_of_bivariate
          (by linarith : 0 ≤ w_arith.translated_modular_norm.number_field_log_bound F)]
  · have h_loc_14326 : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span {c}) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h_loc_5653
    have hX1 : 1 ≤ (d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d) :=
      one_le_mul_of_one_le_of_one_le exists_normalized_moment_derivative (one_le_mul_of_one_le_of_one_le h_loc_14326 (one_le_pow₀ hle_101))
    have h_loc_19546 : Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤ d * w_arith.translated_modular_norm.lie_hom_of_commutator c := by
      rw [w_arith.translated_modular_norm.lie_hom_of_commutator, ← Real.log_pow]
      exact Real.log_le_log (by linarith) (abs_norm_span_le_house c)
    have h_le_6383 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    have exists_mvpolynomial_of_bivariate : (d : ℝ) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio has_matrix_derivative_at_ratio) has_matrix_derivative_at_ratio, mul_nonneg has_matrix_derivative_at_ratio has_matrix_derivative_at_ratio]
    rw [w_arith.translated_modular_norm.lie_hom_of_commutator, hB]
    calc Real.log (max 1 (house (s : F)))
        ≤ Real.log ((d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d)) :=
          Real.log_le_log (by positivity) (max_le hX1 hs)
      _ = Real.log d + Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) + d * Real.log H := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
          ring
      _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_left h_le_6254 has_matrix_derivative_at_ratio, mul_le_mul_of_nonneg_left coefficient_norm_4 has_matrix_derivative_at_ratio,
            mul_le_mul_of_nonneg_right exists_mvpolynomial_of_bivariate (by linarith : 0 ≤ w_arith.translated_modular_norm.number_field_log_bound F)]

end ExplicitBounds_1.NumberFieldIdeals_2

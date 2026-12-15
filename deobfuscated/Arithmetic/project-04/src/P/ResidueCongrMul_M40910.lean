import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

noncomputable section

open Set Metric

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate Dominates_1)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private lemma val_eq_hom_of_mem (φ : TorusCoordinateRealization R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [TorusCoordinateRealization.val, h]

private lemma residue_congr_mul (φ : TorusCoordinateRealization R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_eq_hom_of_mem φ hs, val_eq_hom_of_mem φ ht, val_eq_hom_of_mem φ (mul_mem hs ht), ← map_mul]
  rfl

private lemma val_100 (φ : TorusCoordinateRealization R) : φ.val (1 : K) = 1 := by
  rw [val_eq_hom_of_mem φ (one_mem R), ← map_one (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma place_val_zero (φ : TorusCoordinateRealization R) : φ.val (0 : K) = 0 := by
  rw [val_eq_hom_of_mem φ (zero_mem R), ← map_zero (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma valuation_bound_of_curve_expansion (φ : TorusCoordinateRealization R) {s : K} (hs : s ∈ R) (e : ℕ) : φ.val (s ^ e) = φ.val s ^ e := by
  induction e with
  | zero => simp [val_100]
  | succ e ih => rw [pow_succ, residue_congr_mul φ (pow_mem hs e) hs, ih, pow_succ]

private lemma has_value_at_prod (φ : TorusCoordinateRealization R) {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, f i ∈ R) :
    φ.val (∏ i ∈ t, f i) = ∏ i ∈ t, φ.val (f i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp [val_100]
  · intro j t hj ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, residue_congr_mul φ (h j) (prod_mem fun i _ => h i), ih]

private lemma val_mul_inv_eq_one (φ : TorusCoordinateRealization R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) :
    φ.val s * φ.val s⁻¹ = 1 := by
  rw [← residue_congr_mul φ hs hs', mul_inv_cancel₀ h0, val_100]

private lemma specialization_bound_of_alg_size (φ : TorusCoordinateRealization R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (val_mul_inv_eq_one φ hs hs' h0)

private lemma map_inv_of_mem (φ : TorusCoordinateRealization R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) : φ.val s⁻¹ = (φ.val s)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [place_val_zero]
  · exact (inv_eq_of_mul_eq_one_right (val_mul_inv_eq_one φ hs hs' h0)).symm

private lemma continuous_coordinate_eval (s : K) : Continuous fun φ : TorusCoordinateRealization R => φ.val s :=
  show Continuous ((fun f : K → ℂ => f s) ∘ fun φ : TorusCoordinateRealization R => fun s => φ.val s) from
    (continuous_apply s).comp continuous_induced_dom

private lemma hyperbolic_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma continuous_reduction_certificate {ι : Type} [Fintype ι] (w : ι → K) :
    Continuous fun φ : TorusCoordinateRealization R => exists_bounded_radical_certificate (φ.exi_110 w) :=
  continuous_finsetSum _ fun i _ => ((continuous_coordinate_eval (w i)).norm.pow 2)

private lemma radical_certificate_pos (φ : TorusCoordinateRealization R) {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : 0 < exists_bounded_radical_certificate (φ.exi_110 w) := by
  obtain ⟨j, h1, h2, h3⟩ := hw
  have hj : 0 < ‖φ.val (w j)‖ ^ 2 := pow_pos (norm_pos_iff.2 (specialization_bound_of_alg_size φ h1 h2 h3)) 2
  exact hj.trans_le (Finset.single_le_sum (f := fun i => ‖φ.val (w i)‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private lemma log_radical_sum_bound {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : Continuous fun φ : TorusCoordinateRealization R => Real.log (exists_bounded_radical_certificate (φ.exi_110 w)) :=
  (continuous_reduction_certificate w).log fun φ => (radical_certificate_pos φ hw).ne'

private lemma differentiable_reduction_certificate {n : ℕ} {U : BoundaryClosedFlags (TorusCoordinateRealization R) n} (orbit_height : ∀ s ∈ R, U.is_differentiable_function (TorusCoordinateRealization.val s)) {r : ℕ}
    {w : Fin r → K} (hw : ∀ j, w j ∈ R) (h : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) :
    U.SeparatedBasisData fun φ => Real.log (exists_bounded_radical_certificate (φ.exi_110 w)) :=
  ⟨r, fun j => TorusCoordinateRealization.val (w j), fun j => orbit_height _ (hw j), fun x _ => ⟨radical_certificate_pos x h, rfl⟩⟩

omit [Algebra k ℂ] in
private lemma inv_prod_mem {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, (f i)⁻¹ ∈ R) :
    (∏ i ∈ t, f i)⁻¹ ∈ R := by
  rw [← Finset.prod_inv_distrib]
  exact prod_mem fun i _ => h i

section Disc
variable {X : Type} {n : ℕ}

private lemma blowup_compatible_of_bounded_log_difference {T : PowerSeriesFrobeniusLift X n} {φ : X → ℝ} {l l' : Space_1 n → ℂ} (h : T.isomorphic_blowup_sequences φ l)
    (h' : ∃ C, ∀ ζ ∈ T.prime_quotient_substitution_relations, l' ζ ≠ 0 ∧ |Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2)| ≤ C) : T.isomorphic_blowup_sequences φ l' := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun ζ hζ => ⟨(hC' ζ hζ).1, ?_⟩⟩
  have h1 := (hC ζ hζ).2
  have h2 := (hC' ζ hζ).2
  calc |φ (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + (Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ C + C' := (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma blowup_sequence_compatible_of_substitution {T : PowerSeriesFrobeniusLift X n} {φ : X → ℝ} {l l' : Space_1 n → ℂ} (h : T.isomorphic_blowup_sequences φ l)
    (h' : EqOn l l' T.prime_quotient_substitution_relations) : T.isomorphic_blowup_sequences φ l' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun ζ hζ => by rw [← h' hζ]; exact hC ζ hζ⟩

private lemma le_smul [TopologicalSpace X] {U : BoundaryClosedFlags X n} {f g : X → ℝ} (h : U.Le f g) {t : ℝ} (ht : 0 ≤ t) :
    U.Le (t • f) (t • g) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨t * C, fun x hx => by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hC x hx]⟩

end Disc

section Atlas
variable {n d : ℕ} {y : Fin d → K} (A : PolynomialReconstructionConditions k y n)

omit [Algebra k ℂ] in
private lemma coordinate_mem_chart_ring (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b := ((A.exists_chart_for_parameter_fiber b).2.mem i).1

omit [Algebra k ℂ] in
private lemma coordinate_ne_zero_1 (b : Fin A.N) (i : Fin n) : A.z b i ≠ 0 := ((A.exists_chart_for_parameter_fiber b).2.mem i).2

omit [Algebra k ℂ] in
private lemma ring_le_of_generators_mem (hA : A.AuxiliarySizeBounds R) (b : Fin A.N) : A.ring b ≤ R := by
  show Algebra.adjoin k _ ≤ R
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, div_eq_mul_inv]
  exact mul_mem (hA.1 i) (hA.2.2 b).1

omit [Algebra k ℂ] in
private lemma coordinate_mem_of_irreducible_chart (hA : A.AuxiliarySizeBounds R) (b : Fin A.N) (i : Fin n) : A.z b i ∈ R := ring_le_of_generators_mem A hA b (coordinate_mem_chart_ring A b i)

omit [Algebra k ℂ] in
private lemma inv_coordinate_mem (hA : A.AuxiliarySizeBounds R) (b : Fin A.N) (i : Fin n) : (A.z b i)⁻¹ ∈ R := (hA.2.2 b).2.2.2 i

variable {U : BoundaryClosedFlags (TorusCoordinateRealization R) n} {b : Fin A.N} {T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n}

private lemma evaluation_coordinate_eq (hT : A.local_series_growth b T) (h_mem_1067 : T.FiniteLeftContinuousFiltration U) {ζ : Space_1 n} (hζ : ζ ∈ T.prime_quotient_substitution_relations) (i : Fin n) :
    (T.ι ζ).val (A.z b i) = ζ i := by
  have h1 := h_mem_1067.2.2.2.2 ζ hζ
  have h2 := (hT.1 _ h1.1).1
  rw [h1.2] at h2
  exact (congrFun h2 i).symm

private lemma valuation_map_monomial (hA : A.AuxiliarySizeBounds R) (hT : A.local_series_growth b T) (h_mem_1067 : T.FiniteLeftContinuousFiltration U) {ζ : Space_1 n} (hζ : ζ ∈ T.prime_quotient_substitution_relations)
    (e : Fin n → ℕ) : (T.ι ζ).val (exists_mul_representative e (A.z b)) = exists_mul_representative e ζ := by
  unfold exists_mul_representative
  rw [has_value_at_prod _ _ _ (coordinate_mem_of_irreducible_chart A hA b)]
  exact Finset.prod_congr rfl fun i _ => evaluation_coordinate_eq A hT h_mem_1067 hζ i

private lemma evaluation_monomial (hA : A.AuxiliarySizeBounds R) (hT : A.local_series_growth b T) (h_mem_1067 : T.FiniteLeftContinuousFiltration U) {ζ : Space_1 n} (hζ : ζ ∈ T.prime_quotient_substitution_relations)
    (e : Fin n → ℕ) : (T.ι ζ).val (∏ i, A.z b i ^ e i) = ∏ i, ζ i ^ e i := by
  rw [has_value_at_prod _ _ _ fun i => pow_mem (coordinate_mem_of_irreducible_chart A hA b i) _]
  exact Finset.prod_congr rfl fun i _ => by rw [valuation_bound_of_curve_expansion _ (coordinate_mem_of_irreducible_chart A hA b i), evaluation_coordinate_eq A hT h_mem_1067 hζ i]

private lemma exists_unit_bounded_logs (hT : A.local_series_growth b T) {u u' : K} (hu : u ∈ A.ring b) (hu' : u' ∈ A.ring b)
    (h : u * u' = 1) : ∃ C, ∀ ζ ∈ T.prime_quotient_substitution_relations, (T.ι ζ).val u' ≠ 0 ∧ |Real.log (‖(T.ι ζ).val u'‖ ^ 2)| ≤ C := by
  obtain ⟨Φ, hΦ, -, hι⟩ := hT.2
  have hK : IsCompact (closedBall T.c (2 * T.r)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((continuous_coordinate_eval u').comp_continuousOn hΦ)
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn ((continuous_coordinate_eval u).comp_continuousOn hΦ)
  refine ⟨2 * (|Real.log M| + |Real.log M'|), fun ζ hζ => ?_⟩
  have hb : ζ ∈ closedBall T.c (2 * T.r) := ball_subset_closedBall hζ.1
  have height_bound_prod : (Φ ζ).val u * (Φ ζ).val u' = 1 := by
    rw [← residue_congr_mul (Φ ζ) hu hu', h, val_100]
  rw [hι ζ hζ u' hu']
  have hx : (Φ ζ).val u' ≠ 0 := right_ne_zero_of_mul_eq_one height_bound_prod
  have hy : (Φ ζ).val u ≠ 0 := left_ne_zero_of_mul_eq_one height_bound_prod
  refine ⟨hx, ?_⟩
  have h_loc_19113 : ‖(Φ ζ).val u'‖ ≤ M := hM ζ hb
  have h_mem_436 : ‖(Φ ζ).val u‖ ≤ M' := hM' ζ hb
  have hxy : ‖(Φ ζ).val u‖ * ‖(Φ ζ).val u'‖ = 1 := by rw [← norm_mul, height_bound_prod, norm_one]
  have hx0 : 0 < ‖(Φ ζ).val u'‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖(Φ ζ).val u‖ := norm_pos_iff.2 hy
  have h1 : Real.log ‖(Φ ζ).val u'‖ ≤ |Real.log M| := (Real.log_le_log hx0 h_loc_19113).trans (le_abs_self _)
  have hs : Real.log ‖(Φ ζ).val u‖ + Real.log ‖(Φ ζ).val u'‖ = 0 := by
    rw [← Real.log_mul hy0.ne' hx0.ne', hxy, Real.log_one]
  have h2 : Real.log ‖(Φ ζ).val u‖ ≤ |Real.log M'| := (Real.log_le_log hy0 h_mem_436).trans (le_abs_self _)
  rw [Real.log_pow, abs_le]
  push_cast
  constructor <;> linarith [abs_nonneg (Real.log M), abs_nonneg (Real.log M')]

end Atlas


theorem valuation_differential_estimate : weighted_principal_parts_condition := by
  intro G ValuationDegreeRules h_le_4989 k K _ _ _ _ n c P A a l R U h_loc_15316 h_loc_1676 exh_100 hlead h_loc_8030 hR h_loc_17422 hm
  have hy : Function.Injective (![0, 1] : Fin (0 + 2) → K) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨N, b, T, hcov, hdisc⟩ := G.valuation_cover_family k K n 0 c ![0, 1] A R U hy rfl (by simp) h_loc_1676 h_loc_8030 h_loc_17422
  obtain ⟨h_loc_16461, h_loc_18644⟩ := G.finite_coordinate_condition_14 k K n 0 c ![0, 1] A R U hy rfl (by simp) h_loc_1676 h_loc_8030 h_loc_17422
  have hat := h_loc_18644 N b T hcov hdisc
  obtain ⟨h_loc_20504, h_loc_24226⟩ := h_le_4989 k K n c A R U h_loc_1676 h_loc_8030 h_loc_17422
  have hw : ∀ i j, P.w i j ∈ R := fun i j => (hR i j).1
  have hwi : ∀ i j, (P.w i j)⁻¹ ∈ R := fun i j => (hR i j).2
  obtain ⟨b₀, -⟩ := h_loc_1676.1 ⊤ fun _ => ValuationSubring.mem_top _
  have eva_108 : ∀ i, ∃ j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R ∧ P.w i j ≠ 0 :=
    fun i => ⟨l b₀ i, hw _ _, hwi _ _, ((h_loc_15316 b₀).1 i).1⟩
  have hme_109 : ∀ i, U.SeparatedBasisData (P.exists_embedding_transcendental_image i) := fun i => differentiable_reduction_certificate h_loc_17422.germ_control_of_bounded_norm (hw i) (eva_108 i)
  have hcons : ∀ j, (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K) j ∈ R := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simpa using hw 4 j
  have h_loc_16112 : (P.exi_138 : TorusCoordinateRealization R → ℝ) =
      fun φ => Real.log (exists_bounded_radical_certificate (φ.exi_110 (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K))) := by
    funext φ
    simp only [weighted_sum_condition.exi_138, exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, val_100, norm_one,
      one_pow]
  have h_loc_16276 : U.SeparatedBasisData P.exi_138 := by
    rw [h_loc_16112]
    exact differentiable_reduction_certificate h_loc_17422.germ_control_of_bounded_norm hcons ⟨0, by simp, by simp, by simp⟩
  set ω : Fin A.N → K := fun b => P.w 0 (l b 0) / P.w 1 (l b 1) with hω
  have h_mem_1307 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R := fun b =>
    ⟨by simpa only [hω, div_eq_mul_inv] using mul_mem (hw 0 (l b 0)) (hwi 1 (l b 1)),
      by
        show (P.w 0 (l b 0) / P.w 1 (l b 1))⁻¹ ∈ R
        rw [inv_div, div_eq_mul_inv]
        exact mul_mem (hw 1 (l b 1)) (hwi 0 (l b 0))⟩
  have h_mem_2067 : ∀ b, Cone.integral_polynomial_coefficient A a b ∈ R ∧ (Cone.integral_polynomial_coefficient A a b)⁻¹ ∈ R := fun b => by
    have wed_100 := (h_loc_8030.2.2 b).2.1
    have h_loc_18471 := (h_loc_8030.2.2 b).2.2.1
    have hwl : exists_mul_representative (a b) (A.z b) ∈ R := by
      unfold exists_mul_representative
      exact prod_mem fun i _ => coordinate_mem_of_irreducible_chart A h_loc_8030 b i
    have h_mem_1637 : (exists_mul_representative (a b) (A.z b))⁻¹ ∈ R := by
      unfold exists_mul_representative
      exact inv_prod_mem _ _ fun i => inv_coordinate_mem A h_loc_8030 b i
    simp only [Cone.integral_polynomial_coefficient, div_eq_mul_inv, mul_inv, inv_inv]
    exact ⟨mul_mem wed_100 h_mem_1637, mul_mem h_loc_18471 hwl⟩
  obtain ⟨h_arg_13816, h_loc_18924⟩ := h_loc_20504 ω hlead h_mem_1307
  obtain ⟨h_arg_12077, h_loc_11797⟩ := h_loc_20504 _ exh_100 h_mem_2067
  have h_mem_1067 : ∀ γ, (T γ).FiniteLeftContinuousFiltration U := hcov.1
  have hdiff : ∀ γ, ∀ s ∈ R, DifferentiableOn ℂ (TorusCoordinateRealization.val s ∘ (T γ).ι) (T γ).prime_quotient_substitution_relations :=
    fun γ => (h_loc_24226 (b γ) (T γ) (hdisc γ) (h_mem_1067 γ)).1
  have extended_function_family : ∀ γ (i : Fin 5), (T γ).isomorphic_blowup_sequences (P.exists_embedding_transcendental_image i) (TorusCoordinateRealization.val (P.w i (l (b γ) i)) ∘ (T γ).ι) := fun γ i =>
    (h_loc_24226 (b γ) (T γ) (hdisc γ) (h_mem_1067 γ)).2 _ (P.w i) _ ((h_loc_15316 (b γ)).1 i).1 (hw _ _) (hwi _ _)
      ((h_loc_15316 (b γ)).1 i).2
      ⟨l (b γ) i, by rw [div_self ((h_loc_15316 (b γ)).1 i).1]; exact one_mem _, ((h_loc_15316 (b γ)).1 i).1⟩
  have h_loc_8435 : ∀ γ, (T γ).isomorphic_blowup_sequences (P.exists_embedding_transcendental_image 0 - P.exists_embedding_transcendental_image 1) (TorusCoordinateRealization.val (ω (b γ)) ∘ (T γ).ι) := fun γ => by
    have hei_103 := (ValuationDegreeRules n (TorusCoordinateRealization R) U (P.exists_embedding_transcendental_image 0) (P.exists_embedding_transcendental_image 1)).1 (T γ) _ _ (-1) (extended_function_family γ 0) (extended_function_family γ 1)
    have he : (P.exists_embedding_transcendental_image 0 - P.exists_embedding_transcendental_image 1 : TorusCoordinateRealization R → ℝ) = P.exists_embedding_transcendental_image 0 + ((-1 : ℤ) : ℝ) • P.exists_embedding_transcendental_image 1 := by
      funext φ
      simp [sub_eq_add_neg]
    rw [he]
    refine blowup_sequence_compatible_of_substitution hei_103 fun ζ _ => ?_
    simp only [Function.comp_apply, zpow_neg_one, hω]
    rw [div_eq_mul_inv, residue_congr_mul _ (hw _ _) (hwi _ _), map_inv_of_mem _ (hw _ _) (hwi _ _)]
  have hκ : ∀ γ, (T γ).isomorphic_blowup_sequences (transcendental_reciprocal_coprime A U c (Cone.integral_polynomial_coefficient A a))
      fun ζ => (T γ).J ((T γ).ι ζ) / exists_mul_representative (a (b γ)) ζ := fun γ => by
    refine blowup_sequence_compatible_of_substitution (h_loc_11797 (b γ) (T γ) (hdisc γ) (h_mem_1067 γ)) fun ζ hζ => ?_
    have h_exists_69 := (h_mem_1067 γ).2.2.2.2 ζ hζ
    have wed_100 := (h_loc_8030.2.2 (b γ)).2.1
    have hwl : exists_mul_representative (a (b γ)) (A.z (b γ)) ∈ R := by
      unfold exists_mul_representative
      exact prod_mem fun i _ => coordinate_mem_of_irreducible_chart A h_loc_8030 (b γ) i
    have h_mem_1637 : (exists_mul_representative (a (b γ)) (A.z (b γ)))⁻¹ ∈ R := by
      unfold exists_mul_representative
      exact inv_prod_mem _ _ fun i => inv_coordinate_mem A h_loc_8030 (b γ) i
    simp only [Function.comp_apply, Cone.integral_polynomial_coefficient]
    rw [((hdisc γ).1 _ h_exists_69.1).2, div_eq_mul_inv, residue_congr_mul _ wed_100 h_mem_1637, map_inv_of_mem _ hwl h_mem_1637,
      valuation_map_monomial A h_loc_8030 (hdisc γ) (h_mem_1067 γ) hζ, div_eq_mul_inv]
  have hθ : ∀ γ, (T γ).isomorphic_blowup_sequences P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹ := fun γ => by
    have F := h_loc_15316 (b γ)
    have h23 := (ValuationDegreeRules n (TorusCoordinateRealization R) U (P.exists_embedding_transcendental_image 2) (P.exists_embedding_transcendental_image 3)).1 (T γ) _ _ (-1) (extended_function_family γ 2) (extended_function_family γ 3)
    have he : (P.θ : TorusCoordinateRealization R → ℝ) = P.exists_embedding_transcendental_image 2 + ((-1 : ℤ) : ℝ) • P.exists_embedding_transcendental_image 3 := by
      funext φ
      simp [weighted_sum_condition.θ, sub_eq_add_neg]
    rw [he]
    refine blowup_compatible_of_bounded_log_difference h23 ?_
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp0 : ∏ i, A.z (b γ) i ^ a (b γ) i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (coordinate_ne_zero_1 A (b γ) i)
    have tan_101 : P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2) ≠ 0 := div_ne_zero hx3 hx2
    obtain ⟨C, hC⟩ := exists_unit_bounded_logs A (hdisc γ) F.2.2.1 F.2.2.2 (by
      rw [div_mul_div_comm, mul_comm (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2)), div_self (mul_ne_zero hp0 tan_101)])
    refine ⟨C, fun ζ hζ => ?_⟩
    obtain ⟨hne', h_arg_12554⟩ := hC ζ hζ
    have h_loc_18163 : ∏ i, A.z (b γ) i ^ a (b γ) i ∈ R := prod_mem fun i _ => pow_mem (coordinate_mem_of_irreducible_chart A h_loc_8030 (b γ) i) _
    have hmono := evaluation_monomial A h_loc_8030 (hdisc γ) (h_mem_1067 γ) hζ (a (b γ))
    have hpz : ∏ i, ζ i ^ a (b γ) i ≠ 0 := by
      rw [← hmono]
      refine specialization_bound_of_alg_size _ h_loc_18163 ?_ hp0
      rw [← Finset.prod_inv_distrib]
      exact prod_mem fun i _ => by rw [← inv_pow]; exact pow_mem (inv_coordinate_mem A h_loc_8030 (b γ) i) _
    have com_102 : ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) /
        (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) = (∏ i, ζ i ^ a (b γ) i) *
          (((T γ).ι ζ).val (P.w 2 (l (b γ) 2)) * (((T γ).ι ζ).val (P.w 3 (l (b γ) 3)))⁻¹) := by
      rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, residue_congr_mul _ h_loc_18163 (mul_mem (hw _ _) (hwi _ _)),
        residue_congr_mul _ (hw _ _) (hwi _ _), map_inv_of_mem _ (hw _ _) (hwi _ _), hmono]
    have hl : (TorusCoordinateRealization.val (P.w 2 (l (b γ) 2)) ∘ (T γ).ι) ζ * (TorusCoordinateRealization.val (P.w 3 (l (b γ) 3)) ∘ (T γ).ι) ζ ^ (-1 : ℤ) =
        ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) / (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) *
          (∏ i, ζ i ^ a (b γ) i)⁻¹ := by
      rw [com_102, zpow_neg_one]
      simp only [Function.comp_apply]
      field_simp
    refine ⟨inv_ne_zero hpz, ?_⟩
    rw [hl, norm_mul, mul_pow, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hne'))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero hpz))), add_sub_cancel_right]
    exact h_arg_12554
  have hα : Continuous U.α := by
    have he : (U.α : TorusCoordinateRealization R → ℝ) = fun φ => Real.log (1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation)) := by
      funext φ
      simp only [BoundaryClosedFlags.α, h_loc_17422.proj]
    rw [he]
    exact (continuous_const.add (continuous_reduction_certificate _)).log fun φ =>
      (add_pos_of_pos_of_nonneg one_pos (hyperbolic_bound_nonneg _)).ne'
  have h_cont_61 : Continuous (transcendental_reciprocal_coprime A U c ω) := by
    have hs : ∃ β, A.σ β ^ c * ω β ∈ R ∧ (A.σ β ^ c * ω β)⁻¹ ∈ R ∧ A.σ β ^ c * ω β ≠ 0 :=
      ⟨b₀, mul_mem (pow_mem (h_loc_8030.1 _) c) (h_mem_1307 b₀).1,
        by rw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem (h_loc_8030.2.2 b₀).1 c) (h_mem_1307 b₀).2,
        mul_ne_zero (pow_ne_zero _ (A.ne b₀)) (hlead b₀).1⟩
    exact (log_radical_sum_bound hs).sub (continuous_const.mul hα)
  have h_cont_103 : Continuous (P.exists_embedding_transcendental_image 0 - P.exists_embedding_transcendental_image 1 : TorusCoordinateRealization R → ℝ) :=
    (log_radical_sum_bound (eva_108 0)).sub (log_radical_sum_bound (eva_108 1))
  have h_le_3549 : U.Le (transcendental_reciprocal_coprime A U c ω) (P.exists_embedding_transcendental_image 0 - P.exists_embedding_transcendental_image 1) :=
    (ValuationDegreeRules n (TorusCoordinateRealization R) U _ _).2.2.1 N T h_loc_17422.matrix_bound_of_analytic_bound hcov h_cont_61.continuousOn h_cont_103.continuousOn
      fun γ => ⟨_, h_loc_18924 (b γ) (T γ) (hdisc γ) (h_mem_1067 γ), h_loc_8435 γ⟩
  have h_loc_10168 : U.Le (P.exists_embedding_transcendental_image 0 - P.exists_embedding_transcendental_image 1) (transcendental_reciprocal_coprime A U c ω) :=
    (ValuationDegreeRules n (TorusCoordinateRealization R) U _ _).2.2.1 N T h_loc_17422.matrix_bound_of_analytic_bound hcov h_cont_103.continuousOn h_cont_61.continuousOn
      fun γ => ⟨_, h_loc_8435 γ, h_loc_18924 (b γ) (T γ) (hdisc γ) (h_mem_1067 γ)⟩
  have h_loc_14175 : (P.m : ℝ) • ((P.m : ℝ)⁻¹ • transcendental_reciprocal_coprime A U c ω) = transcendental_reciprocal_coprime A U c ω := by
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]
  have hdom : ∀ j, Dominates_1 k (P.w 2) (P.w 3 j) := fun j O hO => by
    obtain ⟨β, hβ⟩ := h_loc_1676.1 O hO
    have F := h_loc_15316 β
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp : ∏ i, A.z β i ^ a β i ∈ A.ring β := prod_mem fun i _ => pow_mem (coordinate_mem_chart_ring A β i) _
    have hp0 : ∏ i, A.z β i ^ a β i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (coordinate_ne_zero_1 A β i)
    have hq : P.w 3 (l β 3) / P.w 2 (l β 2) ∈ A.ring β := by
      have h := mul_mem F.2.2.1 hp
      rwa [div_mul_cancel₀ _ hp0] at h
    have hj : P.w 3 j / P.w 2 (l β 2) ∈ O := by
      apply hβ
      have h := mul_mem ((F.1 3).2 j) hq
      have he : P.w 3 j / P.w 3 (l β 3) * (P.w 3 (l β 3) / P.w 2 (l β 2)) = P.w 3 j / P.w 2 (l β 2) := by
        field_simp
      rwa [he] at h
    refine ⟨l β 2, ?_⟩
    calc O.valuation (P.w 3 j) = O.valuation (P.w 3 j / P.w 2 (l β 2)) * O.valuation (P.w 2 (l β 2)) := by
          rw [← map_mul, div_mul_cancel₀ _ hx2]
      _ ≤ 1 * O.valuation (P.w 2 (l β 2)) := mul_le_mul_left ((O.valuation_le_one_iff _).2 hj) _
      _ = O.valuation (P.w 2 (l β 2)) := one_mul _
  have h_ne_zero_1249 : U.Le 0 P.θ := by
    choose B hB using fun j => h_loc_17422.absolute_value_extension_estimate (Fin P.len) (P.w 2) (P.w 3 j) (hw 2) (hw 3 j) (hdom j)
    refine ⟨|Real.log (∑ j, B j)|, fun φ _ => ?_⟩
    have h2 := radical_certificate_pos φ (eva_108 2)
    have h3 := radical_certificate_pos φ (eva_108 3)
    have hle : exists_bounded_radical_certificate (φ.exi_110 (P.w 3)) ≤ (∑ j, B j) * exists_bounded_radical_certificate (φ.exi_110 (P.w 2)) :=
      calc exists_bounded_radical_certificate (φ.exi_110 (P.w 3)) = ∑ j, ‖φ.val (P.w 3 j)‖ ^ 2 := rfl
        _ ≤ ∑ j, B j * exists_bounded_radical_certificate (φ.exi_110 (P.w 2)) := Finset.sum_le_sum fun j _ => hB j φ
        _ = (∑ j, B j) * exists_bounded_radical_certificate (φ.exi_110 (P.w 2)) := (Finset.sum_mul _ _ _).symm
    have hS : 0 < ∑ j, B j := by
      by_contra hS
      nlinarith [not_lt.1 hS]
    have exh_100 : Real.log (exists_bounded_radical_certificate (φ.exi_110 (P.w 3))) ≤ Real.log (∑ j, B j) + Real.log (exists_bounded_radical_certificate (φ.exi_110 (P.w 2))) := by
      rw [← Real.log_mul hS.ne' h2.ne']
      exact Real.log_le_log h3 hle
    simp only [Pi.zero_apply, weighted_sum_condition.θ, Pi.sub_apply, weighted_sum_condition.exists_embedding_transcendental_image]
    linarith [le_abs_self (Real.log (∑ j, B j))]
  have h_loc_10546 : ∀ γ, (T γ).ideal_character_condition P.exi_138 := fun γ => by
    rw [h_loc_16112]
    have hx := (h_loc_15316 (b γ)).1 4
    have hd := (h_loc_24226 (b γ) (T γ) (hdisc γ) (h_mem_1067 γ)).2 (P.len + 1) (Fin.cons 1 (P.w 4))
    rcases (h_loc_15316 (b γ)).2.1 with h | h
    · refine ⟨_, hdiff γ 1 (one_mem R), hd 1 one_ne_zero (one_mem R) (by simp) ?_ ⟨0, by simp, by simp⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp only [Fin.cons_succ, div_one]
        have h' := mul_mem (hx.2 j) h
        rwa [div_mul_cancel₀ _ hx.1] at h'
    · refine ⟨_, hdiff γ _ (hw 4 (l (b γ) 4)), hd _ hx.1 (hw _ _) (hwi _ _) ?_
        ⟨(l (b γ) 4).succ, by simp [div_self hx.1], by simpa using hx.1⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa [one_div] using h
      · simpa using hx.2 j
  refine ⟨hme_109, h_loc_16276, N, b, T, A.weighted_norm_mul_le U c, (P.m : ℝ)⁻¹ • transcendental_reciprocal_coprime A U c ω, fun γ => TorusCoordinateRealization.val (A.σ (b γ)),
    A.a ∘ b, h_loc_16461, hat, le_smul h_le_3549 (by positivity), le_smul h_loc_10168 (by positivity), h_ne_zero_1249, by rw [h_loc_14175]; exact h_arg_13816,
    h_arg_12077, fun γ => ⟨hθ γ, hκ γ, ⟨_, hdiff γ _ (h_loc_8030.1 _), hat.associated_cartier_divisor γ⟩, ?_,
      ⟨_, hdiff γ _ (h_mem_2067 _).1, h_loc_11797 (b γ) (T γ) (hdisc γ) (h_mem_1067 γ)⟩, h_loc_10546 γ,
      fun i => ⟨_, hdiff γ _ (hw _ _), extended_function_family γ i⟩⟩⟩
  rw [h_loc_14175]
  exact ⟨_, hdiff γ _ (h_mem_1307 _).1, h_loc_18924 (b γ) (T γ) (hdisc γ) (h_mem_1067 γ)⟩

end w_arith.PolynomialLinearAlgebra_1.Cone

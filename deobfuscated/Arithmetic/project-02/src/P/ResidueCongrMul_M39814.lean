import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

noncomputable section

open Metric Set

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open DenseRationalPlaceSystem
open Hyperbolic_1 (exists_bounded_radical_certificate)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

section Algebra
variable {y : Fin d → K} (A : PolynomialReconstructionConditions k y n) {R : Subalgebra k K}

private lemma coordinate_ratio_mem_ring (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma ring_le_of_generators_mem (hR : A.AuxiliarySizeBounds R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma positive_dimension_of_compatible {c : ℕ} (hc : A.extension_values_compatible c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end Algebra

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma val_eq_hom_of_mem {s : K} (hs : s ∈ R) (φ : TorusCoordinateRealization R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [TorusCoordinateRealization.val, hs, dite_true]

private lemma val_100 (φ : TorusCoordinateRealization R) : φ.val (1 : K) = 1 := by
  rw [val_eq_hom_of_mem R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma residue_congr_mul {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : TorusCoordinateRealization R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_eq_hom_of_mem (R.mul_mem hs ht), val_eq_hom_of_mem hs, val_eq_hom_of_mem ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma valuation_bound_of_curve_expansion {s : K} (hs : s ∈ R) (m : ℕ) (φ : TorusCoordinateRealization R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [val_eq_hom_of_mem (R.pow_mem hs m), val_eq_hom_of_mem hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma specialization_bound_of_alg_size {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : TorusCoordinateRealization R) : φ.val s ≠ 0 := by
  intro h
  have := residue_congr_mul hs hs' φ
  rw [mul_inv_cancel₀ h0, val_100, h, zero_mul] at this
  exact one_ne_zero this

private lemma continuous_coordinate_eval (s : K) : Continuous fun φ : TorusCoordinateRealization R => φ.val s := by
  have : Continuous fun φ : TorusCoordinateRealization R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

section DirectedValuationComplex
variable {y : Fin d → K} (A : PolynomialReconstructionConditions k y n) {R : Subalgebra k K} {U : BoundaryClosedFlags (TorusCoordinateRealization R) n}

private lemma exists_uniform_section_norm_bound {b : Fin A.N} {T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n} (hT : A.local_series_growth b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.prime_quotient_substitution_relations, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, h_arg_9972⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((continuous_coordinate_eval (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (h_arg_9972 ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

private lemma derivation_bound_eq_one_add (φ : TorusCoordinateRealization R) : exists_bounded_radical_certificate (φ.exi_110 (A.w ∘ A.o)) = 1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation) := by
  simp only [exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110, Function.comp_apply, Fin.sum_univ_succ, A.one, val_100, norm_one, one_pow, PolynomialReconstructionConditions.coordinate_derivation]

private lemma coordinate_derivation_energy_bound (hR : A.AuxiliarySizeBounds R) (hB : MultiplicativeMajorantFamily R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : TorusCoordinateRealization R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [derivation_bound_eq_one_add A φ])⟩

private lemma blowup_compatible_of_series_growth (hR : A.AuxiliarySizeBounds R) (hU : ClopenCoordinateChart U A.coordinate_derivation A.D) {b : Fin A.N} {T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n}
    (hT : A.local_series_growth b T) : T.isomorphic_blowup_sequences U.α (TorusCoordinateRealization.val (A.σ b) ∘ T.ι) := by
  have h_loc_7330 : A.σ b ∈ R := hR.1 (A.s b)
  have h_le_6533 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => exists_uniform_section_norm_bound A hT (coordinate_ratio_mem_ring A b (A.o i))
  obtain ⟨B, hB⟩ := coordinate_derivation_energy_bound A hR hU.absolute_value_extension_estimate b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have wed_100 : x.val (A.σ b) ≠ 0 := specialization_bound_of_alg_size h_loc_7330 (hR.2.2 b).1 h_le_6533 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + exists_bounded_radical_certificate (x.exi_110 A.coordinate_derivation) := by unfold exists_bounded_radical_certificate; positivity
  have height_linear_forms_le : 1 + exists_bounded_radical_certificate (x.exi_110 A.coordinate_derivation) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← derivation_bound_eq_one_add A x]
    calc ∑ i, ‖x.exi_110 (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.exi_110 (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← residue_congr_mul h_loc_7330 (ring_le_of_generators_mem A hR b (coordinate_ratio_mem_ring A b (A.o i))), mul_div_cancel₀ _ h_le_6533]; rfl
          rw [he, norm_mul, mul_pow]
          gcongr
          exact hC i ζ hζ
      _ ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]; gcongr; linarith
  have h_loc_3218 : ‖x.val (A.σ b)‖ ^ 2 ≤ max B 1 * (1 + exists_bounded_radical_certificate (x.exi_110 A.coordinate_derivation)) :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  have hα : U.α x = Real.log (1 + exists_bounded_radical_certificate (x.exi_110 A.coordinate_derivation)) := by simp only [BoundaryClosedFlags.α, hU.proj]
  refine ⟨wed_100, ?_⟩
  rw [Function.comp_apply, hα, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log ht height_linear_forms_le
    rw [Real.log_mul hM.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]
  · have h := Real.log_le_log hs h_loc_3218
    rw [Real.log_mul hB'.ne' ht.ne'] at h
    linarith [le_max_right (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]

private lemma differentiable_on_torus_coordinate {ξ : Fin n → K} {D : Fin n → Derivation k K K} (hU : ClopenCoordinateChart U ξ D)
    {T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n} (hon : T.FiniteLeftContinuousFiltration U) {s : K} (hs : s ∈ R) :
    DifferentiableOn ℂ (TorusCoordinateRealization.val s ∘ T.ι) T.prime_quotient_substitution_relations :=
  (hon.1.2.2.2.1 _ (hU.germ_control_of_bounded_norm s hs)).1 T.prime_quotient_substitution_relations T.ι hon.2.2

private lemma local_coordinate_ratio_bound (hR : A.AuxiliarySizeBounds R) {b : Fin A.N} {T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n} (hT : A.local_series_growth b T)
    {r : ℕ} (w : Fin r → K) {s : K} (hs0 : s ≠ 0) (h_lt_54 : s ∈ R) (h_arg_10791 : s⁻¹ ∈ R) (hw : ∀ j, w j / s ∈ A.ring b)
    {j : Fin r} (hj : s / w j ∈ A.ring b) (hj0 : w j ≠ 0) :
    T.isomorphic_blowup_sequences (fun φ => Real.log (exists_bounded_radical_certificate (φ.exi_110 w))) (TorusCoordinateRealization.val s ∘ T.ι) := by
  choose M hM using fun i => exists_uniform_section_norm_bound A hT (hw i)
  obtain ⟨M₀, h_loc_3537⟩ := exists_uniform_section_norm_bound A hT hj
  have h_mem_364 : ∀ i, w i / s ∈ R := fun i => ring_le_of_generators_mem A hR b (hw i)
  have h_loc_11357 : ∀ i, w i ∈ R := fun i => by
    simpa only [div_mul_cancel₀ _ hs0] using R.mul_mem (h_mem_364 i) h_lt_54
  have hM1 : 0 < ∑ i, M i ^ 2 + 1 := by positivity
  have hM2 : 0 < max M₀ 1 ^ 2 := by positivity
  refine ⟨max (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have wed_100 : x.val s ≠ 0 := specialization_bound_of_alg_size h_lt_54 h_arg_10791 hs0 x
  have hs : 0 < ‖x.val s‖ ^ 2 := by positivity
  have he : ∀ i, x.val (w i) = x.val (w i / s) * x.val s := fun i => by
    rw [← residue_congr_mul (h_mem_364 i) h_lt_54, div_mul_cancel₀ _ hs0]
  have height_linear_forms_le : exists_bounded_radical_certificate (x.exi_110 w) ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
    calc exists_bounded_radical_certificate (x.exi_110 w) = ∑ i, ‖x.val (w i / s)‖ ^ 2 * ‖x.val s‖ ^ 2 := by
          simp only [exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110, he, norm_mul, mul_pow]
      _ ≤ ∑ i, M i ^ 2 * ‖x.val s‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by gcongr; exact hM i ζ hζ
      _ ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
          rw [← Finset.sum_mul]; gcongr; linarith
  have h_loc_3218 : ‖x.val s‖ ^ 2 ≤ max M₀ 1 ^ 2 * exists_bounded_radical_certificate (x.exi_110 w) := by
    have hsj : x.val s = x.val (s / w j) * x.val (w j) := by
      rw [← residue_congr_mul (ring_le_of_generators_mem A hR b hj) (h_loc_11357 j), div_mul_cancel₀ _ hj0]
    have hle : ‖x.val (w j)‖ ^ 2 ≤ exists_bounded_radical_certificate (x.exi_110 w) :=
      Finset.single_le_sum (f := fun i => ‖x.exi_110 w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
    rw [hsj, norm_mul, mul_pow]
    gcongr
    exact (h_loc_3537 ζ hζ).trans (le_max_left _ _)
  have hn : 0 < exists_bounded_radical_certificate (x.exi_110 w) := by
    by_contra h
    nlinarith [not_lt.mp h]
  refine ⟨wed_100, ?_⟩
  rw [Function.comp_apply, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log hn height_linear_forms_le
    rw [Real.log_mul hM1.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]
  · have h := Real.log_le_log hs h_loc_3218
    rw [Real.log_mul hM2.ne' hn.ne'] at h
    linarith [le_max_right (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]

end DirectedValuationComplex

section local_differential_bound
variable (A : Int_103 k K n) {R : Subalgebra k K} {U : BoundaryClosedFlags (TorusCoordinateRealization R) n}

private lemma separated_basis_of_extension_values {c : ℕ} (hc : A.extension_values_compatible c) (hR : A.AuxiliarySizeBounds R) (hU : ClopenCoordinateChart U A.coordinate_derivation A.D)
    {ω : Fin A.N → K} (hω : kernel_continuity_condition A c ω) (h_mem_1307 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) :
    U.SeparatedBasisData (transcendental_reciprocal_coprime A U c ω + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (h_mem_1307 b).1
  refine ⟨A.N, fun b => TorusCoordinateRealization.val (A.σ b ^ c * ω b), fun b => hU.germ_control_of_bounded_norm _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have eva_108 : ∀ b, x.val (A.σ b ^ c * ω b) ≠ 0 := fun b => by
      refine specialization_bound_of_alg_size (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (hω b).1) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (h_mem_1307 b).2
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * ω b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, positive_dimension_of_compatible A hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (eva_108 _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, transcendental_reciprocal_coprime, sub_add_cancel]
    rfl

private lemma blowup_compatible_of_local_growth {c : ℕ} (hR : A.AuxiliarySizeBounds R) (hU : ClopenCoordinateChart U A.coordinate_derivation A.D) {ω : Fin A.N → K}
    (hω : kernel_continuity_condition A c ω) (h_mem_1307 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) {b : Fin A.N} {T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n}
    (hT : A.local_series_growth b T) : T.isomorphic_blowup_sequences (transcendental_reciprocal_coprime A U c ω) (TorusCoordinateRealization.val (ω b) ∘ T.ι) := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (h_mem_1307 b).1
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (ω b' / ω b) ∈ A.ring b := fun b' => (hω b').2 b
  choose M hM using fun b' => exists_uniform_section_norm_bound A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := blowup_compatible_of_series_growth A hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨h_le_6533, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at h_le_6533 hα ⊢
  set x := T.ι ζ
  have h_lt_325 : x.val (ω b) ≠ 0 := specialization_bound_of_alg_size (h_mem_1307 b).1 (h_mem_1307 b).2 (hω b).1 x
  refine ⟨h_lt_325, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * ω b')‖ ^ 2 with ht
  have hS : exists_bounded_radical_certificate (x.exi_110 fun b' => A.σ b' ^ c * ω b') = ∑ b', t b' := rfl
  have denominator_mul_height_le_prod : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (ω b)‖ ^ 2 := by
    simp only [ht, residue_congr_mul (R.pow_mem (hσ b) c) (h_mem_1307 b).1, valuation_bound_of_curve_expansion (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have h_le_2731 : 0 < t b := by rw [denominator_mul_height_le_prod]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * ω b' = ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * (A.σ b ^ c * ω b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 : ω b ≠ 0 := (hω b).1
      rw [div_pow]; field_simp
    have wed_100 : x.val (A.σ b' ^ c * ω b') =
        x.val ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * x.val (A.σ b ^ c * ω b) := by
      rw [hK, residue_congr_mul (ring_le_of_generators_mem A hR b (hg b')) (hF b)]
    simp only [ht, wed_100, norm_mul, mul_pow]
    gcongr
    exact hM b' ζ hζ
  have h_le_7875 : ∑ b', t b' ≤ (∑ b', M b' ^ 2) * t b := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun b' _ => hle b'
  have h_le_1985 : t b ≤ ∑ b', t b' := Finset.single_le_sum (fun b' _ => by positivity) (Finset.mem_univ b)
  have first_period_eq : 0 < ∑ b', M b' ^ 2 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have h_loc_12726 : Real.log (t b) ≤ Real.log (∑ b', t b') := Real.log_le_log h_le_2731 h_le_1985
  have h_loc_5194 : Real.log (∑ b', t b') ≤ Real.log (∑ b', M b' ^ 2) + Real.log (t b) := by
    rw [← Real.log_mul first_period_eq.ne' h_le_2731.ne']; exact Real.log_le_log (h_le_2731.trans_le h_le_1985) h_le_7875
  have h_loc_6864 : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (ω b)‖ ^ 2) := by
    rw [denominator_mul_height_le_prod, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold transcendental_reciprocal_coprime
  rw [hS, abs_le]
  constructor <;> nlinarith

end local_differential_bound

theorem valuation_derivative_of_continuity : weight_condition := by
  intro _ k K _ _ _ _ n c A R U hc hR hU
  refine ⟨fun ω hω h_mem_1307 => ⟨separated_basis_of_extension_values A hc hR hU hω h_mem_1307,
    fun b T hT _ => blowup_compatible_of_local_growth A hR hU hω h_mem_1307 hT⟩, fun b T hT hon => ⟨fun s hs =>
    differentiable_on_torus_coordinate hU hon hs, fun r w s hs0 h_lt_54 h_arg_10791 hw ⟨j, hj, hj0⟩ =>
    local_coordinate_ratio_bound A hR hT w hs0 h_lt_54 h_arg_10791 hw hj hj0⟩⟩

end w_arith.PolynomialLinearAlgebra_1.Cone

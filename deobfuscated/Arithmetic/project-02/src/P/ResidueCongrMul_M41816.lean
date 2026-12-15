import P.Algebraic_M91589

noncomputable section

open Metric Set

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate Dominates_1)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

namespace PolynomialReconstructionConditions
variable {y : Fin d → K} (A : PolynomialReconstructionConditions k y n) {R : Subalgebra k K}

private lemma coordinate_ratio_mem_ring (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma ring_le_of_generators_mem (hR : A.AuxiliarySizeBounds R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma coordinate_mem_chart_ring (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b :=
  ((A.exists_chart_for_parameter_fiber b).2.mem i).1

private lemma representative_mem_ring (b : Fin A.N) : exists_mul_representative (A.a b) (A.z b) ∈ A.ring b := Subalgebra.prod_mem _ fun i _ => A.coordinate_mem_chart_ring b i

private lemma representative_ne_zero (b : Fin A.N) : exists_mul_representative (A.a b) (A.z b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ((A.exists_chart_for_parameter_fiber b).2.mem i).2

private lemma integral_coefficient_mem (hR : A.AuxiliarySizeBounds R) (b : Fin A.N) : A.integral_polynomial_coefficient b ∈ R := by
  have : (exists_mul_representative (A.a b) (A.z b))⁻¹ ∈ R := by
    rw [exists_mul_representative, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (hR.2.2 b).2.2.2 i
  simpa only [integral_polynomial_coefficient, div_eq_mul_inv] using R.mul_mem (hR.2.2 b).2.1 this

private lemma inv_integral_coefficient_mem (hR : A.AuxiliarySizeBounds R) (b : Fin A.N) : (A.integral_polynomial_coefficient b)⁻¹ ∈ R := by
  rw [integral_polynomial_coefficient, inv_div]
  simpa only [div_eq_mul_inv] using R.mul_mem (A.ring_le_of_generators_mem hR b (A.representative_mem_ring b)) (hR.2.2 b).2.2.1

private lemma integral_coeff_ne_zero_of_compatible {c : ℕ} (hc : A.extension_values_compatible c) (b : Fin A.N) : A.integral_polynomial_coefficient b ≠ 0 := div_ne_zero (hc.2 b).1 (A.representative_ne_zero b)

private lemma positive_dimension_of_compatible {c : ℕ} (hc : A.extension_values_compatible c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end PolynomialReconstructionConditions

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma val_eq_hom_of_mem {s : K} (hs : s ∈ R) (φ : TorusCoordinateRealization R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [TorusCoordinateRealization.val, hs, dite_true]

private lemma val_100 (φ : TorusCoordinateRealization R) : φ.val (1 : K) = 1 := by
  rw [val_eq_hom_of_mem R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma place_val_zero (φ : TorusCoordinateRealization R) : φ.val (0 : K) = 0 := by
  rw [val_eq_hom_of_mem R.zero_mem]; exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma residue_congr_mul {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : TorusCoordinateRealization R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_eq_hom_of_mem (R.mul_mem hs ht), val_eq_hom_of_mem hs, val_eq_hom_of_mem ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma val_sub_1 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : TorusCoordinateRealization R) : φ.val (s - t) = φ.val s - φ.val t := by
  rw [val_eq_hom_of_mem (R.sub_mem hs ht), val_eq_hom_of_mem hs, val_eq_hom_of_mem ht]
  exact map_sub (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma valuation_bound_of_curve_expansion {s : K} (hs : s ∈ R) (m : ℕ) (φ : TorusCoordinateRealization R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [val_eq_hom_of_mem (R.pow_mem hs m), val_eq_hom_of_mem hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma has_value_at_prod {ι : Type} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, f i ∈ R) (φ : TorusCoordinateRealization R) :
    φ.val (∏ i ∈ S, f i) = ∏ i ∈ S, φ.val (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [val_100]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      residue_congr_mul (hf i (Finset.mem_insert_self i S)) (R.prod_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma specialization_bound_of_alg_size {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : TorusCoordinateRealization R) : φ.val s ≠ 0 := by
  intro h
  have := residue_congr_mul hs hs' φ
  rw [mul_inv_cancel₀ h0, val_100, h, zero_mul] at this
  exact one_ne_zero this

private lemma continuous_coordinate_eval (s : K) : Continuous fun φ : TorusCoordinateRealization R => φ.val s := by
  have : Continuous fun φ : TorusCoordinateRealization R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

namespace PolynomialReconstructionConditions
variable {y : Fin d → K} (A : PolynomialReconstructionConditions k y n) {R : Subalgebra k K}

private lemma derivation_bound_eq_one_add (φ : TorusCoordinateRealization R) : exists_bounded_radical_certificate (φ.exi_110 (A.w ∘ A.o)) = 1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation) := by
  simp only [exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110, Function.comp_apply, Fin.sum_univ_succ, A.one, val_100, norm_one, one_pow, PolynomialReconstructionConditions.coordinate_derivation]

private lemma coordinate_derivation_energy_bound (hR : A.AuxiliarySizeBounds R) (hB : MultiplicativeMajorantFamily R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : TorusCoordinateRealization R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [A.derivation_bound_eq_one_add φ])⟩

omit [Algebra k ℂ] in
private lemma dominates_of_chart_membership {c : ℕ} (hc : A.extension_values_compatible c) (b : Fin A.N) (t : K)
    (ht : ∀ b', (A.σ b / A.σ b') ^ c * t ∈ A.ring b') : Dominates_1 k (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * t) := by
  intro O hO
  obtain ⟨b', hb'⟩ := hc.1 O hO
  obtain ⟨j, hj⟩ := (A.dom (A.s b')).1 O hO
  refine ⟨j, ?_⟩
  have eva_108 : A.σ b' ≠ 0 := A.ne b'
  have e : A.σ b ^ c * t = (A.σ b / A.σ b') ^ c * t * A.σ b' ^ c := by
    rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero c eva_108)]
  rw [e, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_of_le ((O.valuation_le_one_iff _).mpr (hb' _ (ht b')))
    (pow_le_pow_left₀ zero_le hj c)

private lemma log_norm_coordinate_bound {c : ℕ} (hc : A.extension_values_compatible c) (hR : A.AuxiliarySizeBounds R) (hB : MultiplicativeMajorantFamily R) (b : Fin A.N) :
    ∃ C : ℝ, ∀ φ : TorusCoordinateRealization R, ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + exists_bounded_radical_certificate (φ.exi_110 (A.z b))) ≤ C * (1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation)) ^ c := by
  have hσ : A.σ b ∈ R := hR.1 _
  have hg : ∀ j, A.w (A.o j) ^ c ∈ R := fun j => pow_mem (hR.1 _) c
  have hz : ∀ i, A.z b i ∈ R := fun i => A.ring_le_of_generators_mem hR b (A.coordinate_mem_chart_ring b i)
  obtain ⟨B₀, hB₀⟩ := hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c) hg (pow_mem hσ c) (by
    simpa using A.dominates_of_chart_membership hc b 1 fun b' => by
      rw [mul_one]; exact pow_mem (A.coordinate_ratio_mem_ring b' (A.s b)) c)
  choose B hB' using fun i => hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * A.z b i) hg
    (mul_mem (pow_mem hσ c) (hz i)) (A.dominates_of_chart_membership hc b _ fun b' => ((hc.2 b).2.2.2 b').1 i)
  have hG : ∀ φ : TorusCoordinateRealization R, exists_bounded_radical_certificate (φ.exi_110 fun j => A.w (A.o j) ^ c) ≤ (n + 1) * (1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation)) ^ c := by
    intro φ
    rw [← A.derivation_bound_eq_one_add φ]
    have h1 : ∀ j, ‖φ.exi_110 (fun j => A.w (A.o j) ^ c) j‖ ^ 2 ≤ exists_bounded_radical_certificate (φ.exi_110 (A.w ∘ A.o)) ^ c := fun j => by
      have := Finset.single_le_sum (f := fun i => ‖φ.exi_110 (A.w ∘ A.o) i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
      simp only [TorusCoordinateRealization.exi_110, Function.comp_apply] at this ⊢
      rw [valuation_bound_of_curve_expansion (hR.1 _), norm_pow, ← pow_mul, mul_comm c 2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) this c
    calc exists_bounded_radical_certificate _ ≤ ∑ _j : Fin (n + 1), exists_bounded_radical_certificate (φ.exi_110 (A.w ∘ A.o)) ^ c := Finset.sum_le_sum fun j _ => h1 j
      _ = _ := by simp
  refine ⟨(|B₀| + ∑ i, |B i|) * (n + 1), fun φ => ?_⟩
  have hne_106 : 0 ≤ exists_bounded_radical_certificate (φ.exi_110 fun j => A.w (A.o j) ^ c) := Finset.sum_nonneg fun _ _ => by positivity
  have e0 : ‖φ.val (A.σ b)‖ ^ (2 * c) = ‖φ.val (A.σ b ^ c)‖ ^ 2 := by
    rw [valuation_bound_of_curve_expansion hσ, norm_pow, ← pow_mul, mul_comm]
  have e1 : ∀ i, ‖φ.val (A.σ b)‖ ^ (2 * c) * ‖φ.exi_110 (A.z b) i‖ ^ 2 = ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
    intro i
    rw [residue_congr_mul (pow_mem hσ c) (hz i), valuation_bound_of_curve_expansion hσ, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    rfl
  calc ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + exists_bounded_radical_certificate (φ.exi_110 (A.z b)))
      = ‖φ.val (A.σ b ^ c)‖ ^ 2 + ∑ i, ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
        rw [mul_add, mul_one, exists_bounded_radical_certificate, Finset.mul_sum]; simp only [e1]; rw [e0]
    _ ≤ B₀ * exists_bounded_radical_certificate (φ.exi_110 fun j => A.w (A.o j) ^ c) + ∑ i, B i * exists_bounded_radical_certificate (φ.exi_110 fun j => A.w (A.o j) ^ c) :=
        add_le_add (hB₀ φ) (Finset.sum_le_sum fun i _ => hB' i φ)
    _ ≤ (|B₀| + ∑ i, |B i|) * exists_bounded_radical_certificate (φ.exi_110 fun j => A.w (A.o j) ^ c) := by
        rw [add_mul, Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hne_106)
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) hne_106)
    _ ≤ (|B₀| + ∑ i, |B i|) * ((n + 1) * (1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation)) ^ c) :=
        mul_le_mul_of_nonneg_left (hG φ) (by positivity)
    _ = _ := by ring

private lemma local_series_growth.exists_uniform_eval_bound {b : Fin A.N} {T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n}
    (hT : A.local_series_growth b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.prime_quotient_substitution_relations, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, h_arg_9972⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((continuous_coordinate_eval (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (h_arg_9972 ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

variable {U : BoundaryClosedFlags (TorusCoordinateRealization R) n}

private lemma separated_basis_of_coordinate_chart {c : ℕ} (hc : A.extension_values_compatible c) (hR : A.AuxiliarySizeBounds R) (hU : ClopenCoordinateChart U A.coordinate_derivation A.D) :
    U.SeparatedBasisData (A.weighted_norm_mul_le U c + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * A.integral_polynomial_coefficient b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (A.integral_coefficient_mem hR b)
  refine ⟨A.N, fun b => TorusCoordinateRealization.val (A.σ b ^ c * A.integral_polynomial_coefficient b), fun b => hU.germ_control_of_bounded_norm _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have eva_108 : ∀ b, x.val (A.σ b ^ c * A.integral_polynomial_coefficient b) ≠ 0 := fun b => by
      refine specialization_bound_of_alg_size (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (A.integral_coeff_ne_zero_of_compatible hc b)) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (A.inv_integral_coefficient_mem hR b)
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * A.integral_polynomial_coefficient b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, A.positive_dimension_of_compatible hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (eva_108 _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PolynomialReconstructionConditions.weighted_norm_mul_le, sub_add_cancel]
    rfl

private lemma blowup_compatible_of_series_growth (hR : A.AuxiliarySizeBounds R) (hU : ClopenCoordinateChart U A.coordinate_derivation A.D) {b : Fin A.N} {T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n}
    (hT : A.local_series_growth b T) : T.isomorphic_blowup_sequences U.α (TorusCoordinateRealization.val (A.σ b) ∘ T.ι) := by
  have h_loc_7330 : A.σ b ∈ R := hR.1 (A.s b)
  have h_le_6533 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => local_series_growth.exists_uniform_eval_bound A hT (A.coordinate_ratio_mem_ring b (A.o i))
  obtain ⟨B, hB⟩ := A.coordinate_derivation_energy_bound hR hU.absolute_value_extension_estimate b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have wed_100 : x.val (A.σ b) ≠ 0 := specialization_bound_of_alg_size h_loc_7330 (hR.2.2 b).1 h_le_6533 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + exists_bounded_radical_certificate (x.exi_110 A.coordinate_derivation) := by unfold exists_bounded_radical_certificate; positivity
  have height_linear_forms_le : 1 + exists_bounded_radical_certificate (x.exi_110 A.coordinate_derivation) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← A.derivation_bound_eq_one_add x]
    calc ∑ i, ‖x.exi_110 (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.exi_110 (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← residue_congr_mul h_loc_7330 (A.ring_le_of_generators_mem hR b (A.coordinate_ratio_mem_ring b (A.o i))), mul_div_cancel₀ _ h_le_6533]; rfl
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

private lemma torus_coordinate_monomial_eq (hy : Function.Injective y) (hR : A.AuxiliarySizeBounds R) {b : Fin A.N} {T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n} (hT : A.local_series_growth b T) :
    T.WeightedCoordinateMonomial (TorusCoordinateRealization.exi_110 y) (A.a b) := by
  obtain ⟨Φ, hΦ, h_loc_665, h_arg_9972⟩ := hT.2
  obtain ⟨l, hl, hq, hg, hg'⟩ := (A.exists_chart_for_parameter_fiber b).2.monomial
  set q : Fin d → K := fun j => y j / y l
  set m : K := ∏ i, A.z b i ^ A.a b i
  have h_monic_15 : ∀ j, q j ∈ A.ring b := hq
  have hgm : field_tower_derivation_property_of_uniformity q / m ∈ A.ring b := hg
  have h_le_2360 : m / field_tower_derivation_property_of_uniformity q ∈ A.ring b := hg'
  have h_loc_23855 : m ∈ A.ring b := prod_mem fun i _ => pow_mem (A.coordinate_mem_chart_ring b i) _
  have h_loc_23712 : field_tower_derivation_property_of_uniformity q ∈ A.ring b := prod_mem fun i _ => prod_mem fun j _ => sub_mem (h_monic_15 i) (h_monic_15 j)
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ((A.exists_chart_for_parameter_fiber b).2.mem i).2
  have hg0 : field_tower_derivation_property_of_uniformity q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hy ((div_left_inj' hl).mp h)).symm
  have hK := isCompact_closedBall T.c (2 * T.r)
  have hcont : ∀ s : K, ContinuousOn (fun ζ => (Φ ζ).val s) (closedBall T.c (2 * T.r)) :=
    fun s => (continuous_coordinate_eval s).comp_continuousOn hΦ
  have hY : ContinuousOn (fun ζ => (Φ ζ).exi_110 q) (closedBall T.c (2 * T.r)) :=
    continuousOn_pi.mpr fun j => hcont (q j)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hY
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (hcont (field_tower_derivation_property_of_uniformity q / m))
  obtain ⟨C₃, h_loc_13037⟩ := hK.exists_bound_of_continuousOn (hcont (m / field_tower_derivation_property_of_uniformity q))
  refine ⟨l, fun ζ => (Φ ζ).exi_110 q, max C₁ (max C₂ C₃), hY.mono ball_subset_closedBall, fun ζ hζ => ?_,
    fun ζ hζ => ?_⟩
  · funext j
    rw [Pi.smul_apply, smul_eq_mul]
    show (T.ι ζ).val (y j) = (T.ι ζ).val (y l) * (Φ ζ).val (q j)
    rw [← h_arg_9972 ζ hζ (q j) (h_monic_15 j), ← residue_congr_mul (hR.2.1 l).1 (A.ring_le_of_generators_mem hR b (h_monic_15 j)), mul_div_cancel₀ _ hl]
  have hζ' := ball_subset_closedBall hζ
  have hm : ∏ i, ζ i ^ A.a b i = (Φ ζ).val m := by
    rw [has_value_at_prod _ _ fun i _ => pow_mem (A.coordinate_mem_chart_ring b i) _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [valuation_bound_of_curve_expansion (A.coordinate_mem_chart_ring b i), ← congrFun (h_loc_665 ζ hζ') i]; rfl
  have weight_difference_bound : field_tower_derivation_property_of_uniformity ((Φ ζ).exi_110 q) = (Φ ζ).val (field_tower_derivation_property_of_uniformity q) := by
    unfold field_tower_derivation_property_of_uniformity
    rw [has_value_at_prod _ _ fun i _ => prod_mem fun j _ => sub_mem (h_monic_15 i) (h_monic_15 j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [has_value_at_prod _ _ fun j _ => sub_mem (h_monic_15 i) (h_monic_15 j)]
    exact Finset.prod_congr rfl fun j _ => (val_sub_1 (h_monic_15 i) (h_monic_15 j) _).symm
  have e₁ : (Φ ζ).val (field_tower_derivation_property_of_uniformity q) = (Φ ζ).val (field_tower_derivation_property_of_uniformity q / m) * (Φ ζ).val m := by
    rw [← residue_congr_mul hgm h_loc_23855, div_mul_cancel₀ _ hm0]
  have e₂ : (Φ ζ).val m = (Φ ζ).val (m / field_tower_derivation_property_of_uniformity q) * (Φ ζ).val (field_tower_derivation_property_of_uniformity q) := by
    rw [← residue_congr_mul h_le_2360 h_loc_23712, div_mul_cancel₀ _ hg0]
  refine ⟨(hC₁ ζ hζ').trans (le_max_left _ _), ?_, ?_⟩
  · rw [hm, weight_difference_bound, e₂, norm_mul]
    exact mul_le_mul_of_nonneg_right ((h_loc_13037 ζ hζ').trans ((le_max_right _ _).trans (le_max_right _ _)))
      (norm_nonneg _)
  · rw [hm, weight_difference_bound, e₁, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC₂ ζ hζ').trans ((le_max_left _ _).trans (le_max_right _ _)))
      (norm_nonneg _)

private lemma blowup_compatible_jacobian_ratio {c : ℕ} (hc : A.extension_values_compatible c) (hR : A.AuxiliarySizeBounds R) (hU : ClopenCoordinateChart U A.coordinate_derivation A.D) {b : Fin A.N}
    {T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n} (hT : A.local_series_growth b T) (hon : T.FiniteLeftContinuousFiltration U) :
    T.isomorphic_blowup_sequences (A.weighted_norm_mul_le U c) fun ζ => T.J (T.ι ζ) / exists_mul_representative (A.a b) ζ := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * A.integral_polynomial_coefficient b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (A.integral_coefficient_mem hR b)
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (A.integral_polynomial_coefficient b' / A.integral_polynomial_coefficient b) ∈ A.ring b := fun b' => ((hc.2 b').2.2.2 b).2.2
  choose M hM using fun b' => local_series_growth.exists_uniform_eval_bound A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := A.blowup_compatible_of_series_growth hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨h_mem_1366, hpx⟩ := hon.2.2.2.2 ζ hζ
  obtain ⟨h_le_6533, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at h_le_6533 hα ⊢
  set x := T.ι ζ
  obtain ⟨hp, blo_104⟩ := hT.1 x h_mem_1366
  have h_loc_3489 : exists_mul_representative (A.a b) ζ = x.val (exists_mul_representative (A.a b) (A.z b)) := by
    rw [← hpx, hp]; unfold exists_mul_representative
    rw [has_value_at_prod _ _ fun i _ => A.ring_le_of_generators_mem hR b (A.coordinate_mem_chart_ring b i)]; rfl
  have hvol : x.val (A.compact_chart_density_gluing b) = x.val (A.integral_polynomial_coefficient b) * x.val (exists_mul_representative (A.a b) (A.z b)) := by
    rw [← residue_congr_mul (A.integral_coefficient_mem hR b) (A.ring_le_of_generators_mem hR b (A.representative_mem_ring b))]
    congr 1; unfold integral_polynomial_coefficient; field_simp [A.representative_ne_zero b]
  have h_ne_zero_41 : x.val (A.compact_chart_density_gluing b) ≠ 0 := specialization_bound_of_alg_size (hR.2.2 b).2.1 (hR.2.2 b).2.2.1 (hc.2 b).1 x
  have h_lt_325 : x.val (A.integral_polynomial_coefficient b) ≠ 0 :=
    specialization_bound_of_alg_size (A.integral_coefficient_mem hR b) (A.inv_integral_coefficient_mem hR b) (A.integral_coeff_ne_zero_of_compatible hc b) x
  have hw0 : x.val (exists_mul_representative (A.a b) (A.z b)) ≠ 0 := right_ne_zero_of_mul (hvol ▸ h_ne_zero_41)
  have hq : T.J x / exists_mul_representative (A.a b) ζ = x.val (A.integral_polynomial_coefficient b) := by
    rw [blo_104, h_loc_3489, hvol, mul_div_assoc, div_self hw0, mul_one]
  rw [hq]
  refine ⟨h_lt_325, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * A.integral_polynomial_coefficient b')‖ ^ 2 with ht
  have hS : exists_bounded_radical_certificate (x.exi_110 fun b' => A.σ b' ^ c * A.integral_polynomial_coefficient b') = ∑ b', t b' := rfl
  have denominator_mul_height_le_prod : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (A.integral_polynomial_coefficient b)‖ ^ 2 := by
    simp only [ht, residue_congr_mul (R.pow_mem (hσ b) c) (A.integral_coefficient_mem hR b), valuation_bound_of_curve_expansion (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have h_le_2731 : 0 < t b := by rw [denominator_mul_height_le_prod]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * A.integral_polynomial_coefficient b' = ((A.σ b' / A.σ b) ^ c * (A.integral_polynomial_coefficient b' / A.integral_polynomial_coefficient b)) * (A.σ b ^ c * A.integral_polynomial_coefficient b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 := A.integral_coeff_ne_zero_of_compatible hc b
      rw [div_pow]; field_simp
    have wed_100 : x.val (A.σ b' ^ c * A.integral_polynomial_coefficient b') =
        x.val ((A.σ b' / A.σ b) ^ c * (A.integral_polynomial_coefficient b' / A.integral_polynomial_coefficient b)) * x.val (A.σ b ^ c * A.integral_polynomial_coefficient b) := by
      rw [hK, residue_congr_mul (A.ring_le_of_generators_mem hR b (hg b')) (hF b)]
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
  have h_loc_6864 : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (A.integral_polynomial_coefficient b)‖ ^ 2) := by
    rw [denominator_mul_height_le_prod, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold PolynomialReconstructionConditions.weighted_norm_mul_le
  rw [hS]
  rw [abs_le]; constructor <;> nlinarith

private lemma hyperbolic_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma radical_certificate_bound {U : BoundaryClosedFlags (TorusCoordinateRealization R) n} (hU : ClopenCoordinateChart U A.coordinate_derivation A.D) (c : ℕ) (x : TorusCoordinateRealization R) :
    Real.exp (c * U.α x) = (1 + exists_bounded_radical_certificate (x.exi_110 A.coordinate_derivation)) ^ c := by
  rw [Real.exp_nat_mul, BoundaryClosedFlags.α, hU.proj, Real.exp_log (by linarith [hyperbolic_bound_nonneg (x.exi_110 A.coordinate_derivation)])]

private lemma uniform_weighted_section_bound {c : ℕ} (hc : A.extension_values_compatible c) (hR : A.AuxiliarySizeBounds R) (hU : ClopenCoordinateChart U A.coordinate_derivation A.D) {b : Fin A.N}
    {T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n} (hT : A.local_series_growth b T) : ∃ C : ℝ, ∀ x ∈ T.V.Ω,
      ‖x.val (A.σ b)‖ ^ (2 * c) * (1 + exists_bounded_radical_certificate (T.V.p x)) ≤ C * Real.exp (c * U.α x) := by
  obtain ⟨C, hC⟩ := A.log_norm_coordinate_bound hc hR hU.absolute_value_extension_estimate b
  refine ⟨C, fun x hx => ?_⟩
  rw [(hT.1 x hx).1, A.radical_certificate_bound hU]
  exact hC x

private lemma uniform_transition_bound {c : ℕ} (hc : A.extension_values_compatible c) (hR : A.AuxiliarySizeBounds R) (hU : ClopenCoordinateChart U A.coordinate_derivation A.D) {b b' : Fin A.N}
    {T T' : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n} (hT : A.local_series_growth b T) (hT' : A.local_series_growth b' T') (h_loc_11025 : T'.FiniteLeftContinuousFiltration U) :
    ∃ C : ℝ, ∀ ζ ∈ T'.prime_quotient_substitution_relations, ∀ x ∈ T.V.Ω, x = T'.ι ζ →
      ‖x.val (A.σ b)‖ ^ (2 * c) * ‖T'.J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖T.J x‖ ^ 2 := by
  have hmem := ((hc.2 b).2.2.2 b').2.1
  obtain ⟨C, hC⟩ := local_series_growth.exists_uniform_eval_bound A hT' hmem
  obtain ⟨B, hB⟩ := A.coordinate_derivation_energy_bound hR hU.absolute_value_extension_estimate b'
  refine ⟨C ^ 2 * B ^ c, fun ζ hζ x hx h_loc_21660 => ?_⟩
  have hx' : x ∈ T'.V.Ω := by rw [h_loc_21660]; exact (h_loc_11025.2.2.2.2 ζ hζ).1
  rw [(hT.1 x hx).2, (hT'.1 x hx').2, A.radical_certificate_bound hU]
  set g := (A.σ b / A.σ b') ^ c * (A.compact_chart_density_gluing b' / A.compact_chart_density_gluing b)
  have hg : g ∈ R := A.ring_le_of_generators_mem hR b' hmem
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have wed_100 : ∀ b, A.compact_chart_density_gluing b ∈ R := fun b => (hR.2.2 b).2.1
  have hK : A.σ b ^ c * A.compact_chart_density_gluing b' = g * A.σ b' ^ c * A.compact_chart_density_gluing b := by
    have h1 : A.σ b' ≠ 0 := A.ne _
    have h2 : A.compact_chart_density_gluing b ≠ 0 := (hc.2 b).1
    simp only [g, div_pow]; field_simp
  have com_102 : x.val (A.σ b) ^ c * x.val (A.compact_chart_density_gluing b') = x.val g * x.val (A.σ b') ^ c * x.val (A.compact_chart_density_gluing b) := by
    rw [← valuation_bound_of_curve_expansion (hσ b), ← residue_congr_mul (R.pow_mem (hσ b) c) (wed_100 b'), hK,
      residue_congr_mul (R.mul_mem hg (R.pow_mem (hσ b') c)) (wed_100 b), residue_congr_mul hg (R.pow_mem (hσ b') c), valuation_bound_of_curve_expansion (hσ b')]
  have h_loc_20745 : ‖x.val g‖ ≤ C := by rw [h_loc_21660]; exact hC ζ hζ
  have hn := congrArg (fun z => ‖z‖ ^ 2) com_102
  simp only [norm_mul, norm_pow, mul_pow] at hn
  have hB' := hB x
  have hB0 : 0 ≤ B := by
    by_contra h
    have : B * (1 + exists_bounded_radical_certificate (x.exi_110 A.coordinate_derivation)) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by linarith [hyperbolic_bound_nonneg (x.exi_110 A.coordinate_derivation)])
    linarith [sq_nonneg ‖x.val (A.σ b')‖]
  calc ‖x.val (A.σ b)‖ ^ (2 * c) * ‖x.val (A.compact_chart_density_gluing b')‖ ^ 2
      = ‖x.val g‖ ^ 2 * (‖x.val (A.σ b')‖ ^ 2) ^ c * ‖x.val (A.compact_chart_density_gluing b)‖ ^ 2 := by
        have e1 : ‖x.val (A.σ b)‖ ^ (2 * c) = (‖x.val (A.σ b)‖ ^ c) ^ 2 := by rw [← pow_mul, mul_comm]
        have e2 : (‖x.val (A.σ b')‖ ^ 2) ^ c = (‖x.val (A.σ b')‖ ^ c) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [e1, e2]; exact hn
    _ ≤ C ^ 2 * (B * (1 + exists_bounded_radical_certificate (x.exi_110 A.coordinate_derivation))) ^ c * ‖x.val (A.compact_chart_density_gluing b)‖ ^ 2 := by
        gcongr
    _ = C ^ 2 * B ^ c * (1 + exists_bounded_radical_certificate (x.exi_110 A.coordinate_derivation)) ^ c * ‖x.val (A.compact_chart_density_gluing b)‖ ^ 2 := by rw [mul_pow]; ring

end PolynomialReconstructionConditions

private lemma boundary_flag_compatible_of_chart {y : Fin (d + 2) → K} (A : PolynomialReconstructionConditions k y n) {R : Subalgebra k K} {U : BoundaryClosedFlags (TorusCoordinateRealization R) n}
    (hy : Function.Injective y) (h0 : y 0 = 0) (h1 : y 1 = 1) (hR : A.AuxiliarySizeBounds R) (hU : ClopenCoordinateChart U A.coordinate_derivation A.D) :
    U.boundary_flag_compatible (TorusCoordinateRealization.exi_110 y) := by
  refine ⟨continuous_pi fun i => continuous_coordinate_eval (y i), fun φ => ⟨fun i j hij => ?_, ?_, ?_⟩,
    fun i => hU.germ_control_of_bounded_norm _ (hR.2.1 i).1⟩
  · by_contra h
    refine specialization_bound_of_alg_size (R.sub_mem (hR.2.1 i).1 (hR.2.1 j).1) ((hR.2.1 i).2 j) (sub_ne_zero.2 (hy.ne h)) φ ?_
    rw [val_sub_1 (hR.2.1 i).1 (hR.2.1 j).1]
    exact sub_eq_zero.2 hij
  · show φ.val (y 0) = 0
    rw [h0, place_val_zero]
  · show φ.val (y 1) = 1
    rw [h1, val_100]

theorem finite_continuity_estimate : smooth_atlas_of_local_series_growth := by
  intro k K _ _ _ _ n d c y A R U hy h0 h1 hc hR hU
  refine ⟨boundary_flag_compatible_of_chart A hy h0 h1 hR hU, fun N b T hcov hT => ⟨hcov, A.separated_basis_of_coordinate_chart hc hR hU,
    fun γ => (hU.germ_control_of_bounded_norm _ (hR.1 (A.s (b γ)))).1, fun γ => A.blowup_compatible_of_series_growth hR hU (hT γ),
    fun γ => A.torus_coordinate_monomial_eq hy hR (hT γ), fun γ => A.blowup_compatible_jacobian_ratio hc hR hU (hT γ) (hcov.1 γ),
    fun γ => A.uniform_weighted_section_bound hc hR hU (hT γ), fun γ γ' => A.uniform_transition_bound hc hR hU (hT γ) (hT γ') (hcov.1 γ')⟩⟩

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

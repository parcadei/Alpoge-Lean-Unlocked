import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply FilteredValuationUnit)

namespace finite_prime_condition_6

theorem linear_independent_of_coordinates {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : FilteredValuationUnit top bot) (t : B → K) {v : σ → V}
    (wed_100 : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at wed_100 ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, _root_.smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, _root_.zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := wed_100 g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have eva_108 : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', eva_108] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem weighted_incidence_neg_left_inverse {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : FilteredValuationUnit top bot) (c : B → R) (w : σ → 𝒜 → R) :
    weighted_incidence_operator top bot (-c) (weighted_incidence_operator top bot c w) = w := by
  funext α l
  have hb : ∀ β, weighted_incidence_operator top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [weighted_incidence_operator, hsep.2 _ β]
  simp only [weighted_incidence_operator] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem weighted_incidence_preserves_condition {A : MaskedCoefficientBounds} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.IntegralFieldRealization)
    {top bot : B → σ} (hsep : FilteredValuationUnit top bot) (c : B → A.Pol_101) {w : σ → 𝒜 → A.Pol_101} (h : projective_direction_relation P w) :
    projective_direction_relation P (weighted_incidence_operator top bot c w) := by
  unfold projective_direction_relation IntegralDifferentialBasis at h ⊢
  convert linear_independent_of_coordinates hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, weighted_incidence_operator, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem direction_relation_incidence_iff {A : MaskedCoefficientBounds} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.IntegralFieldRealization) {top bot : B → σ} (hsep : FilteredValuationUnit top bot) (c : B → A.Pol_101) (w : σ → 𝒜 → A.Pol_101) :
    projective_direction_relation P (weighted_incidence_operator top bot c w) ↔ projective_direction_relation P w := by
  refine ⟨fun h => ?_, weighted_incidence_preserves_condition P hsep c⟩
  simpa [weighted_incidence_neg_left_inverse hsep c w] using weighted_incidence_preserves_condition P hsep (-c) h

theorem configuration_permutation_compatibility {𝒜 : Type} {Z : 𝒜 → augmented_index_sum} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : configuration_permutation_subgroup} {π : ℝ}
    (hoff : uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : uniform_polynomial_criterion (permute_configuration g⁻¹ Z) (cont_diff_at_complex_linear_apply ψ Z) π := by
  let e : characteristic_locus ≃ᵐ characteristic_locus :=
    { toEquiv := g.1, measurable_toFun := measurable_configuration_permutation g, measurable_invFun := measurable_configuration_permutation g⁻¹ }
  have hP : IntegralFieldRealization.map e = IntegralFieldRealization := realization_map_perm g
  unfold uniform_polynomial_criterion PrimeLocalAnalysis.thi_100 at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, permute_configuration g Z α ω ≠ cont_diff_at_complex_linear_apply φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have wed_100 : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [permute_configuration, cont_diff_at_complex_linear_apply, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [wed_100, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem weighted_realization_mono {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.IntegralFieldRealization} {Z : 𝒜 → augmented_index_sum} {w : σ → 𝒜 → A.Pol_101} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.weighted_realization_estimate P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.weighted_realization_estimate P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem weighted_estimate_zero_1 {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.IntegralFieldRealization} (hP : P ∈ S.W) (Z : 𝒜 → augmented_index_sum) {w : σ → 𝒜 → A.Pol_101} (hw : projective_direction_relation P w)
    (p : ℝ) : S.weighted_realization_estimate P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).exists_nonsingular_derivative_matrix.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := MaskedCoefficientBounds.map_to_residue_field_smul_2 P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [MetricCone.zero_smul'] at hr hξ
  have exists_ad_nilpotent_eigenvector_of_row_pairings : S.field_range_le_of_ratios_generate w 0 P E = 0 := hξ
  rw [hr, exists_ad_nilpotent_eigenvector_of_row_pairings, dist_self]

end finite_prime_condition_6

open finite_prime_condition_6 in
theorem measure_linear_independence : disjoint_blocks_core_compatibility_condition := by
  intro field_condition_of_adjoint_spectrum transfer point move rescaled_level_condition sequence_level_and_generated_sublattice A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := sequence_level_and_generated_sublattice K hN
  have hM := field_condition_of_adjoint_spectrum K.S
  have hπ : 0 < K.π := hN.analytic_component_size.1
  have h_le_2407 : K.S.prime_density_constant ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.hundred_le_Q] : 1 ≤ K.Q))
    nlinarith [hN.prime_density_constant.1, hN.prime_density_constant.2.1]
  have hμ : 0 ≤ K.μ := hN.prime_density_constant.1.trans h_le_2407
  have trace_bound_of_entry_bounds : K.S.trdeg_of_independent_coordinate_polynomials ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.hundred_le_Q] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, dist_segment_le_max := ?_, zero := ?_,
      finite_polynomial_system_estimate := ?_, rescaled_level_condition := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => weighted_realization_mono K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff positive_matrix_family_data h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff positive_matrix_family_data
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ positive_matrix_family_data h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (configuration_permutation_compatibility hoff hψ) positive_matrix_family_data
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have h_le_2297 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.hundred_le_Q]) (by norm_num)
    have hlo : K.S.wit_100 y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans h_le_2297))
    have h_loc_22453 : K.S.wit_100 y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans h_le_2297))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo h_loc_22453).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact weighted_realization_mono K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.dist_segment_le_max y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.weighted_realization_estimate P Z w 0 0 0 (i * K.π))
      fun P hP => weighted_estimate_zero_1 K.S hP Z (hw P) _
    simpa [SubobjectIntervalQuotient.PeriodicSubmodule] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : projective_direction_relation P w := (direction_relation_incidence_iff P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).finite_polynomial_system_estimate top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨weighted_incidence_preserves_condition P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).finite_polynomial_system_estimate top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (rescaled_level_condition K.S Z).rep w a y e _ _ h.2

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace prime_ideal_condition_33

private theorem smooth_pullback_at_zero {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → augmented_index_sum) (p : ℝ) :
    uniform_polynomial_criterion (permute_configuration 1 (Z ∘ Prod.map f id)) (cont_diff_at_complex_linear_apply (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, permute_configuration 1 (Z ∘ Prod.map f id) x ω ≠ cont_diff_at_complex_linear_apply (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [permute_configuration, cont_diff_at_complex_linear_apply, PrimeLocalAnalysis.reindex_eq_self_iff_mem_stabilizer.mpr (one_mem _)]
    rfl
  simp only [uniform_polynomial_criterion, Nat.cast_zero, zero_mul]
  exact (PrimeLocalAnalysis.FiniteMeasureModels.measure_eq_zero_of_forall_not h).le

end prime_ideal_condition_33

theorem core_estimate : core_finiteness_1 := by
  intro arithmetic_bound_condition_2 scale_compatibility measure_independence_eq finite_family_eq_1 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c int_109 hf hint hab
    house_zero_2 hrep
  have hrows := (finite_family_eq_1 K).1 σ
  have hsub : K.LieRepresentationData Z (K.exists_complementary_rank_minor σ ∘ f) b y e i c := by
    have h := (measure_independence_eq K hK (Z ∘ Prod.map f id) (K.exists_complementary_rank_minor τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.exists_complementary_rank_minor σ ∘ f) 1 b y e i 0 c (fun _ => int_109 _) (prime_ideal_condition_33.smooth_pullback_at_zero f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (arithmetic_bound_condition_2 K.S).mono hsub.2 le_rfl fun P hP h_loc_4793 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((scale_compatibility K.S P (K.exists_complementary_rank_minor σ) E hP (hrows.frame P) hE.1).sub f a b hf hab house_zero_2).2]
  exact h_loc_4793.2 E hE

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E.RationalUltrascale (FilteredValuationUnit)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem normalized_coordinate_split {ι : Type} {dep : ι → ℕ} :
    FilteredValuationUnit (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem weight_norm_mono {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : FilteredNilpotentGenerators dep → ℝ≥0)
    (ξ : ℝ≥0) (β : FilteredNilpotentGenerators dep) (hst : s β ≤ t β) (l : ℕ) :
    norm_kronecker_eq_mul (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      norm_kronecker_eq_mul (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold norm_kronecker_eq_mul
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem core_condition_holds_2 : disjoint_index_blocks_core_condition := by
  intro h_le_4187 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : normalized_weight_polynomial K dep z' = weighted_incidence_operator (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) - K.val (z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)))
      (normalized_weight_polynomial K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [normalized_weight_polynomial, G.exists_fraction_of_adjoin_eq, weighted_incidence_operator]
      simp
      ring
    · simp [normalized_weight_polynomial, G.exists_fraction_of_adjoin_eq, weighted_incidence_operator]
  rw [hfr]
  refine ((h_le_4187 K hK F (normalized_weight_polynomial K dep z)).finite_polynomial_system_estimate (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep))
    (fun β => (β, true)) _ _ y e i m normalized_coordinate_split fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (weight_norm_mono s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply FilteredValuationUnit)

namespace separated_scale_invariance_and_permutation

variable {A : MaskedCoefficientBounds} {n : ℕ}

theorem invariant_siegel_family_mono_2 {S : SubobjectIntervalQuotient A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → augmented_index_sum}
    {p p' : ℝ} (h : S.Inv_100 Z p) (hp : p ≤ p') : S.Inv_100 Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem subset_parameter_nonneg {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ subset_parameter x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold subset_parameter
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem subset_parameter_empty {r : ℕ} (x : ℝ) : subset_parameter x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [subset_parameter]

theorem card_product_matrix_coordinates (K : BlockMatrixModel A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem exponential_error_le_quarter {K : BlockMatrixModel A n} (h : K.ScaleSeparationBounds_1) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.residue_polynomial_1 - K.prime_parameter_2)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.mul_pow_le_of_mul_le (i := 60) (j := 80) (by norm_num), h.prime_pow_pos 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) * 4 = 8 * c * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := by ring
    _ ≤ K.π := h.analytic_component_size.2

theorem exp_prime_error_le {K : BlockMatrixModel A n} (h : K.ScaleSeparationBounds_1) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.prime_parameter_2) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.residue_polynomial_1 := mul_nonneg (Nat.cast_nonneg n) h.bounded_complexity_polynomial_locus.2.1
  have he : Real.exp (-K.prime_parameter_2) ≤ Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.prime_parameter_2)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.mul_pow_le_of_mul_le (i := 35) (j := 80) (by norm_num), h.prime_pow_pos 35]
  rw [le_div_iff₀ (h.prime_pow_pos 20)]
  calc 2 * c * Real.exp (-K.prime_parameter_2) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) * (K.Q : ℝ) ^ 20 := by
          have := h.prime_pow_pos 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := by ring
    _ ≤ K.π := h.analytic_component_size.2

theorem power_error_le_quarter {K : BlockMatrixModel A n} (h : K.ScaleSeparationBounds_1) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.analytic_component_size.1.le (by norm_num)
    (by linarith [h.mul_pow_le_of_mul_le (i := 0) (j := 20) (by norm_num)])

end separated_scale_invariance_and_permutation

open separated_scale_invariance_and_permutation in
theorem core_condition_holds : prime_distribution_of_number_field_condition := by
  intro hB A n K hK
  have extended_function_family : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → augmented_index_sum) (z : 𝒜 → ℝ) (i : ℕ),
      CharZeroCoordinateData Z z 0 → (∀ α, K.prime_parameter_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.Inv_100 Z (i * K.π) ∧ K.S.Inv_100 Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i int_109 hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := invariant_siegel_family_mono_2 ((hB Z z K.prime_parameter_2 int_109).1 K.S hz) (exponential_error_le_quarter hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨invariant_siegel_family_mono_2 h4 ?_, h4⟩
    nlinarith [hK.analytic_component_size.1]
  refine ⟨extended_function_family, ?_⟩
  intro σ _ _ Z z int_109 hσ
  have hx := hK.bounded_complexity_polynomial_locus.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_product_matrix_coordinates]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (extended_function_family Z (K.image_kernel_factorizations z) i int_109 (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (subset_parameter_nonneg hx l.2))
  · rw [card_product_matrix_coordinates]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.hundred_le_Q]) (by norm_num)))
  · intro α γ u hαγ hu
    have h_linIndep_45 : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have house_zero_2 : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have noe_100 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.image_kernel_factorizations z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.image_kernel_factorizations z l - K.prime_parameter_2) := by
      intro v wed_100 l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := wed_100 (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.image_kernel_factorizations z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.prime_parameter_2) * Real.exp (subset_parameter K.x l.2 - K.prime_parameter_2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [BlockMatrixModel.image_kernel_factorizations]; ring
          _ ≤ Real.exp (z α) * Real.exp (subset_parameter K.x l.2 - K.prime_parameter_2) := by gcongr
          _ = Real.exp (K.image_kernel_factorizations z l - K.prime_parameter_2) := by
              rw [← Real.exp_add]; congr 1; simp only [BlockMatrixModel.image_kernel_factorizations, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.image_kernel_factorizations z) K.prime_parameter_2 int_109).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) h_linIndep_45 house_zero_2 noe_100
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        theta_addition_condition_of_plane_curve (transfer_exponent α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [theta_addition_condition_of_plane_curve, transfer_exponent]
      · simp [theta_addition_condition_of_plane_curve, transfer_exponent, hl]
    rw [he] at hg
    exact hg.trans (exp_prime_error_le hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have h_linIndep_45 : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have noe_100 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.image_kernel_factorizations z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.image_kernel_factorizations z l - K.prime_parameter_2) := by
      intro v wed_100 l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := wed_100 (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : subset_parameter K.x (∅ : K.C) ≤ 2 * K.x * K.r + subset_parameter K.x l.2 := by
          rw [subset_parameter_empty]; linarith [subset_parameter_nonneg hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.image_kernel_factorizations z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.prime_parameter_2 +
                (subset_parameter K.x l.2 - K.prime_parameter_2)) := by
              gcongr; simp only [BlockMatrixModel.image_kernel_factorizations]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.prime_parameter_2) *
                Real.exp (subset_parameter K.x l.2 - K.prime_parameter_2) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (subset_parameter K.x l.2 - K.prime_parameter_2) := by gcongr
          _ = Real.exp (K.image_kernel_factorizations z l - K.prime_parameter_2) := by
              rw [← Real.exp_add]; congr 1; simp only [BlockMatrixModel.image_kernel_factorizations, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.image_kernel_factorizations z) K.prime_parameter_2 int_109).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) h_linIndep_45
      (fun v l hl => hnone v l hl) noe_100
    exact ⟨g, hg.trans ((exp_prime_error_le hK hcard).trans (power_error_le_quarter hK))⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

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

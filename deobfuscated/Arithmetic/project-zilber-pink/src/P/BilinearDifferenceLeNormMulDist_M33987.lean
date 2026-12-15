module
public import P.AuxiliarySizeBounds_M63914
public import P.FinsetSumMemCone_M52545
import P.NormKroneckerEqMul_M07387
import P.DistNormalizeLeOfZero_M88122
import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace PrimeBoundParameters

theorem bilinear_difference_le_norm_mul_dist {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) (y : Mri_100 𝔏) {n n' : v.T.toCommensurableSublatticeFamily.X}
    (hn : v.compact_chart_density_gluing n = 0) (hn' : v.compact_chart_density_gluing n' = 0) : |v.b y n - v.b y n'| ≤ isi_100 y.exists_maximal_ideal_of_valuation * dist n n' := by
  have h0 : ∀ m, v.b 0 m = 0 := by
    intro m
    have := v.bound_smul 0 0 y m
    simpa [MetricCone.nnreal_zero_smul] using this
  have h := (v.filtration_projection_properties y 0).2.2.2.2 n n' hn hn'
  simpa [h0, Mri_100.valuation_zero_2, MetricCone.isi_100] using h

theorem valuation_distance_product_bound {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) (y y' : Mri_100 𝔏) {n : v.T.toCommensurableSublatticeFamily.X}
    (hn : v.compact_chart_density_gluing n = 0) : |v.b y n - v.b y' n| ≤ dist y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation * dist n ProjectiveKobayashiChain.o := by
  have h := (v.filtration_projection_properties y y').2.2.2.2 n ProjectiveKobayashiChain.o hn v.map_origin_eq_zero
  simpa [v.base_value_eq_zero] using h

theorem entropy_le_log_two_add_log_card {Γ : Type} [Fintype Γ] [Nonempty Γ] {Z : characteristic_locus → Γ} (int_109 : Loc Z) :
    H Z ≤ Real.log 2 + Real.log (Fintype.card Γ) := by
  obtain ⟨c₀⟩ := ‹Nonempty Γ›
  have h := entropy_le_bin_entropy_add_mul_log int_109 c₀
  have hp0 : 0 ≤ thi_100 (fun ω => Z ω ≠ c₀) := by unfold thi_100; positivity
  have hp1 := FiniteMeasureModels.event_weight_le_one (fun ω => Z ω ≠ c₀)
  have hb := Real.binEntropy_le_log_two (p := thi_100 fun ω => Z ω ≠ c₀)
  have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  nlinarith

end PrimeBoundParameters

theorem galois_disagreement_estimate (w : FlatUltrafilterModel) (ℓ : Nat.Primes) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : characteristic_locus → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : residue_coordinate_space) (pB elimination_ideal J₀ : w.A.M.F) (β : ℝ≥0) {T τ h_arg_5939 h_loc_8015 K : ℝ}
    (hτ : thi_100 (fun ω => prime_power_lift_condition_reindex γ V ω ≠ Y' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (blo_104 : (β : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) J₀ - K ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) (β • pB))
    (h_loc_15676 : dist ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • pB)) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ≤ h_arg_5939)
    (hshift : dist ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ≤ h_loc_8015) :
    (β : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) J₀ - (K + √T * (h_arg_5939 + h_loc_8015) + 2 * exists_uniform_approximation_exponent τ T * (β * isi_100 elimination_ideal)) ≤
      (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Y') ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have h_loc_5194 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_loc_21451 : ∀ {Z : characteristic_locus → Γ}, Loc Z → (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun int_109 => (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local int_109)).1
  have h_loc_6445 : ∀ {Z : characteristic_locus → Γ}, Loc Z → isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z).exists_maximal_ideal_of_valuation ≤ √T := by
    intro Z int_109
    have h1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z).exists_maximal_ideal_of_valuation ^ 2 = H Z := by rw [Mri_100.centered_norm_sq hm, h_loc_21451 int_109, local_value_sq_eq int_109]; ring
    have h2 := PrimeBoundParameters.entropy_le_log_two_add_log_card int_109
    have h3 : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [← Real.sqrt_sq (matrix_norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hB : 0 ≤ h_arg_5939 := le_trans dist_nonneg h_loc_15676
  have hS : 0 ≤ h_loc_8015 := le_trans dist_nonneg hshift
  have hv1 : (w.A.pl ℓ).compact_chart_density_gluing ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • pB)) = 0 := ((w.A.pl ℓ).filtration_projection_properties (β • pB) 0).2.1
  have polynomial_span_condition_holds : (w.A.pl ℓ).compact_chart_density_gluing ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) = 0 := ((w.A.pl ℓ).filtration_projection_properties (β • elimination_ideal) 0).2.1
  have h_le_6051 : (w.A.pl ℓ).compact_chart_density_gluing ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) = 0 := ((w.A.pl ℓ).filtration_projection_properties (β • (γ • elimination_ideal)) 0).2.1
  have s2 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) (β • pB) ≤ (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • pB)) := by
    have h := ((w.A.pl ℓ).pairing_le_and_dist_sq_le (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) (β • pB)).1
    rw [Mri_100.bilinear_form_centered hm, h_loc_21451 hV, zero_mul, sub_zero] at h
    exact h
  have mul_vec_eq_zero_of_det_ne_zero : (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • pB)) ≤ (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) + √T * h_arg_5939 := by
    have h := PrimeBoundParameters.bilinear_difference_le_norm_mul_dist (w.A.pl ℓ) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) hv1 polynomial_span_condition_holds
    have h' : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V).exists_maximal_ideal_of_valuation * dist ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • pB)) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ≤ √T * h_arg_5939 :=
      mul_le_mul (h_loc_6445 hV) h_loc_15676 dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • pB)) - (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)))]
  have determinant_product_equations_of_pos : (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) = (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V)) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) := by
    have e1 := (w.A.action_equivariant_and_weight_invariant ℓ γ (β • elimination_ideal) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal))).2
    have e2 : w.A.toNormalizedMeasureAction.aeval_preserves_congruence γ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V) := by rw [← w.A.toNormalizedMeasureAction.smul_eq_left_mul_matrix]; exact smul_local_observable γ hV
    have spe_100 : γ • ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) = (w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal)) := by
      rw [← (w.A.action_equivariant_and_weight_invariant ℓ γ (β • elimination_ideal) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal))).1, w.A.toNormalizedMeasureAction.permutation_smul, ← w.A.toNormalizedMeasureAction.smul_eq_left_mul_matrix]
    rw [← e1, e2, spe_100]
  have det_102 : (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V)) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) ≤ (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V)) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) + √T * h_loc_8015 := by
    have h := PrimeBoundParameters.bilinear_difference_le_norm_mul_dist (w.A.pl ℓ) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V)) h_le_6051 polynomial_span_condition_holds
    have h' : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V)).exists_maximal_ideal_of_valuation * dist ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ≤ √T * h_loc_8015 :=
      mul_le_mul (h_loc_6445 (hV.prime_power_lift_condition_reindex γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V)) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) - (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V)) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)))]
  have dominates_ackermann_of_graded_generators : (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V)) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ≤ (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Y') ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) + 2 * exists_uniform_approximation_exponent τ T * (β * isi_100 elimination_ideal) := by
    have h := PrimeBoundParameters.valuation_distance_product_bound (w.A.pl ℓ) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Y') polynomial_span_condition_holds
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V)).exists_maximal_ideal_of_valuation (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Y').exists_maximal_ideal_of_valuation ≤ 2 * exists_uniform_approximation_exponent τ T :=
      le_trans (Mri_100.dist_normalize_le_of_zero hm _ _) (dist_le_of_rare_disagreement_1 w.A.toNormalizedMeasureAction (hV.prime_power_lift_condition_reindex γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ProjectiveKobayashiChain.o ≤ β * isi_100 elimination_ideal := by
      rw [(w.A.pl ℓ).dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul]
      have h1 := Mri_100.centered_norm_sq hm elimination_ideal
      have h2 : isi_100 elimination_ideal.exists_maximal_ideal_of_valuation ≤ isi_100 elimination_ideal :=
        (sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by rw [h1]; nlinarith [sq_nonneg elimination_ideal.mul_volume_ball_le_lintegral_of_circle_average])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * exists_uniform_approximation_exponent τ T := by unfold exists_uniform_approximation_exponent; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (prime_power_lift_condition_reindex γ V)) ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) - (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Y') ((w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)))]
  linarith

namespace PrimeBoundParameters

theorem parameter_coefficient_pair_uniform (L : PrimeBoundParameters) (form_nonneg_of_mem : 0 < L.n) (j : ℕ) :
    observable_relation (L.recursive_residue_lift_1 j) fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω,
      fun i : Fin L.N => (L.admissible_parameter_pair i ω, L.hypersurface_coefficient_family i ω)) := by
  intro ω ω' h
  have hX : ∀ k (hk : k < L.n), L.X k ω = L.X k ω' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have int_109 : L.Z ω = L.Z ω' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [recursive_residue_lift_1, exists_uniform_adjoint_residual_bound, int_109]
  | succ j ih => simp only [recursive_residue_lift_1, exists_uniform_adjoint_residual_bound, hX (L.n - (j + 1)) (by omega), ih]

theorem initial_minor_bounds (L : PrimeBoundParameters) (form_nonneg_of_mem : 0 < L.n) (x : characteristic_locus) : 0 ≤ L.exi_138 0 x ∧ L.exi_138 0 x < L.M 0 := by
  obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
  have hM : L.M (L.n - (m + 1)) = L.M 0 := by rw [show L.n - (m + 1) = 0 by omega]
  have e : L.exi_138 0 x = ((((exists_uniform_adjoint_residual_bound (L.X (L.n - (m + 1))) x + (L.s : ℤ) * L.recursive_residue_lift_1 m x : ℤ) :
      ZMod (L.M (L.n - (m + 1)))).val : ℕ) : ℤ) := by
    show L.recursive_residue_lift_1 (L.n - 0) x = _
    rw [show L.n - 0 = m + 1 by omega]
    rfl
  refine ⟨by rw [e]; exact Nat.cast_nonneg _, ?_⟩
  rw [e, ← hM]
  exact_mod_cast ZMod.val_lt _

theorem initial_minor_cast_val (L : PrimeBoundParameters) (form_nonneg_of_mem : 0 < L.n) (x : characteristic_locus) :
    ((derivation_residue_set (L.M 0) (L.exi_138 0) x).val : ℤ) = L.exi_138 0 x := by
  obtain ⟨h0, h1⟩ := L.initial_minor_bounds form_nonneg_of_mem x
  unfold derivation_residue_set
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

end PrimeBoundParameters

namespace PrimeBoundParameters

theorem projective_chain_step_estimate (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) {Lp : ℕ} (t : Tow_100 g Lp) (L : PrimeBoundParameters)
    {G₀ e₀ ε₀ : ℝ} (ExtendedLieSubalgebraData : ∀ r k, w.EquivariantApproximation sc.ω (L.MonotoneOrbitBounds k) sc.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (coordinate_relation_set : ∀ r k, w.EquivariantApproximation sc.ω (L.M k) sc.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀) {n' : ℕ} (hn : L.n ≤ n')
    (hk : n' ≤ 2 * L.b * L.n + L.b₀) (form_nonneg_of_mem : 0 < L.n) (gc : ℕ → residue_coordinate_space)
    (distinguished_element : ℕ → characteristic_locus → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)))
    (h_exists_169 : ∀ j < L.N, thi_100 (fun ω => prime_power_lift_condition_reindex (gc j) (fun ω => L.exi_138 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ exists_uniform_adjoint_residual_bound (distinguished_element j) ω) ≤
      ((L.n : ℝ) + 2) / L.u)
    (h_arg_9753 : ∀ j < L.N, Loc (distinguished_element j))
    {h_arg_5939 h_loc_8015 κ : ℝ} (hκ : 0 ≤ κ)
    (h_loc_15676 : dist ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.galois_approximation_vector w (fun r => (t.trunc r).concatenate_intervals) coordinate_relation_set))
      ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)) ≤ h_arg_5939)
    (hshift : ∀ j < L.N,
      dist ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • (gc j • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)))
        ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)) ≤ h_loc_8015)
    (hpos : ∀ k, 0 < k → k < L.n → -κ ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω =>
      (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((coordinate_relation_set (L.n - k) k).Y (derivation_residue_set (L.M k) (L.exi_138 k))))
    (hT : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T)
    (hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2) :
    ∀ j < L.N,
      g.β * matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω =>
          (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
          ((coordinate_relation_set L.n 0).Y (derivation_residue_set (L.M 0) (L.exi_138 0))) -
        (g.β * (L.n * κ) + √sc.T * (h_arg_5939 + h_loc_8015) +
          2 * exists_uniform_approximation_exponent (((L.n : ℝ) + 2) / L.u) sc.T * g.β * isi_100 (L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)) ≤
      (w.A.pl L.q₀).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω =>
          (((distinguished_element j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.beta_condition.le
  have tan_101 : 2 ≤ (L.q₀ : ℕ) := L.q₀.2.two_le
  have hloc : Loc (L.exi_138 0) := Loc.smooth_curve_pair_function L.eventually_norm_sub_fderiv_le_second_variable.1 (L.parameter_coefficient_pair_uniform form_nonneg_of_mem (L.n - 0))
  have hV : Loc (fun ω => (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    hloc.comp (fun z : ℤ => ((((z : ZMod (L.M 0))).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hY : Loc (fun ω => (((distinguished_element j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    (h_arg_9753 j hj).comp (fun y => (((y.val / (L.q₀ : ℕ) ^ (n' - L.n)) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hτ : thi_100 (fun ω => prime_power_lift_condition_reindex (gc j) (fun ω => (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ω ≠
      (((distinguished_element j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      ((L.n : ℝ) + 2) / L.u := by
    refine le_trans (ResidueSums.event_functional_mono ?_) (h_exists_169 j hj)
    intro ω eva_108 heq
    apply eva_108
    simp only [prime_power_lift_condition_reindex, Function.comp, exists_uniform_adjoint_residual_bound] at heq ⊢
    have ha := L.initial_minor_cast_val form_nonneg_of_mem ((gc j).1.symm ω)
    rw [← ha] at heq
    have h1 : (derivation_residue_set (L.M 0) (L.exi_138 0) ((gc j).1.symm ω)).val / (L.q₀ : ℕ) ^ L.n = (distinguished_element j ω).val := by
      exact_mod_cast heq
    congr 1
    rw [← Nat.add_sub_cancel' hn, pow_add, ← Nat.div_div_eq_div_mul, h1, Nat.add_sub_cancel' hn]
  have h_le_7598 : Real.log 2 + Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      sc.T := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    rw [Real.log_pow] at hT
    have hlq : Real.log 2 ≤ Real.log ((L.q₀ : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast tan_101)
    have h_lt_1202 : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := le_trans (Real.log_nonneg (by norm_num)) hlq
    have he : ((2 * L.b * L.n + L.b₀ - n' : ℕ) : ℝ) + 1 ≤ ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) := by
      have : 2 * L.b * L.n + L.b₀ - n' + 1 ≤ 2 * L.b * L.n + L.b₀ := by omega
      exact_mod_cast this
    nlinarith
  have blo_104 : ((g.β.toNNReal : ℝ≥0) : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω =>
      (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((coordinate_relation_set L.n 0).Y (derivation_residue_set (L.M 0) (L.exi_138 0))) - g.β * (L.n * κ) ≤
      matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω =>
      (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (g.β.toNNReal • L.galois_approximation_vector w (fun r => (t.trunc r).concatenate_intervals) coordinate_relation_set) := by
    rw [MetricCone.matrix_family_bilinear_form_smul_right, hβ]
    have hsum := sum_bilinear_form_le (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω =>
      (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (Finset.range L.n) (fun k => (coordinate_relation_set (L.n - k) k).Y (derivation_residue_set (L.M k) (L.exi_138 k)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 form_nonneg_of_mem)] at hsum
    have hc := Finset.card_nsmul_le_sum ((Finset.range L.n).erase 0)
      (fun k => matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω =>
        (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((coordinate_relation_set (L.n - k) k).Y (derivation_residue_set (L.M k) (L.exi_138 k)))) (-κ) (fun k hk => by
        obtain ⟨matrix_comparison_of_local_data, analytic_bound_of_normalizer_reduction⟩ := Finset.mem_erase.1 hk
        exact hpos k (Nat.pos_of_ne_zero matrix_comparison_of_local_data) (Finset.mem_range.1 analytic_bound_of_normalizer_reduction))
    have hcard : (((Finset.range L.n).erase 0).card : ℝ) ≤ L.n := by
      exact_mod_cast (Finset.card_erase_le).trans (Finset.card_range _).le
    rw [nsmul_eq_mul] at hc
    have h_mem_588 : -((L.n : ℝ) * κ) ≤ ((Finset.range L.n).erase 0).card * -κ := by nlinarith
    have h_loc_3471 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω =>
        (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((coordinate_relation_set L.n 0).Y (derivation_residue_set (L.M 0) (L.exi_138 0))) - L.n * κ ≤
        matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω =>
        (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        (L.galois_approximation_vector w (fun r => (t.trunc r).concatenate_intervals) coordinate_relation_set) := by
      have := hsum
      simp only [Nat.sub_zero] at this
      exact le_trans (by linarith) this
    have := mul_le_mul_of_nonneg_left h_loc_3471 g.beta_condition.le
    linarith
  have key := galois_disagreement_estimate w L.q₀ hV hY (gc j) (L.galois_approximation_vector w (fun r => (t.trunc r).concatenate_intervals) coordinate_relation_set)
    (L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData) ((coordinate_relation_set L.n 0).Y (derivation_residue_set (L.M 0) (L.exi_138 0))) g.β.toNNReal hτ hu
    h_le_7598 blo_104 h_loc_15676 (hshift j hj)
  rw [hβ] at key
  linarith

end PrimeBoundParameters
end com_125

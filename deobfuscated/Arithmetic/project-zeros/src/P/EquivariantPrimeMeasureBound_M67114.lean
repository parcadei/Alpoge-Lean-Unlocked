module

public import P.PairedIntegralsEqDiagonal_M44762
public import P.DistLeOfObservableFamilyClose_M80661
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789
import P.PowMulMemOfSpanMulLe_M99325
import P.BilinearDistanceEstimate_M47231
import P.MatrixFamilyPairingComm_M10674
import P.BinarySumComm_M19347
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.MatrixBoundsOfEntrywiseApprox_M14974
import P.FinsetSumCharacterCongr_M50030
import P.BoundedParameterSetOfLoc_M68071
import P.ExistsColumnChoiceForDetProduct_M70893
import P.PrimePowerLiftConditionReindex_M74183
import P.AdjointRelationOfTraceSqEq_M88747
import P.DisjointAverageNormDistBounds_M28661
import P.MulEqMapInvOfInvEq_M38668
import P.ExistsRescaledParameterBounds_M04764
import P.UniformizationAddLeft_M71135

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem equivariant_prime_measure_bound (hW : com_125.pri_102) {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, com_125.nonnegative_function_family_bound n (a α))
    (hb : ∀ α, com_125.nonnegative_function_family_bound n (b α)) (hab : ∀ α i, ∀ μ ∈ ima_100 p, a α i μ ≤ b α i μ)
    {h : (characteristic_locus → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ e : ℝ} (hδ : 0 ≤ δ)
    (h_loc_13043 : observable_family_close δ h (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b))
    (he : ∀ E : characteristic_locus → σ → ZMod (p ^ n), siegel_uniformization_1 E →
      matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b E) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a E) - matrix_family_bilinear_form (h E) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a E) ≤ e) :
    observable_family_close (√(2 * e + 4 * δ * √(∑ α, com_125.Cone.sum_100 p n (a α) (a α)))) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a) h := by
  classical
  set P := com_125.Cone.homogeneous_mem_span_of_degree_gt S n a
  set M := com_125.Cone.homogeneous_mem_span_of_degree_gt S n b
  set N := √(∑ α, com_125.Cone.sum_100 p n (a α) (a α)) with h_loc_22791
  have prime_measure_cutoff : EquivariantFiltrationAssignment P := com_125.Cone.equivariant_of_nonnegative_bounds S ha
  have valuation_prime_pow_mul_le : EquivariantFiltrationAssignment M := com_125.Cone.equivariant_of_nonnegative_bounds S hb
  have h_loc_18133 : Le P P := com_125.Cone.tower_pow_le S ha ha fun _ _ _ _ => le_rfl
  have h_loc_14038 : Le P M := com_125.Cone.tower_pow_le S ha hb hab
  have lie_103 : 0 ≤ N := Real.sqrt_nonneg _
  have exists_norm_form : ∀ F : characteristic_locus → σ → ZMod (p ^ n), siegel_uniformization_1 F → isi_100 (P F) = N := by
    intro F hF
    have h2 : isi_100 (P F) ^ 2 = ∑ α, com_125.Cone.sum_100 p n (a α) (a α) := by
      rw [← MetricCone.pairing_self_eq_norm_sq]; exact com_125.Cone.bilinear_form_eq_sum S ha ha hF
    rw [h_loc_22791, ← h2, Real.sqrt_sq (MetricCone.matrix_norm_nonneg _)]
  have hba : ∀ α, com_125.nonnegative_function_family_bound n ((b + a) α) := fun α => by
    obtain ⟨m1, ⟨vector_submodule_of_matrix, h1⟩, d1, map_zeta_ratio_inv_action⟩ := hb α
    obtain ⟨dot_product_singleton_words, ⟨differential_field_condition_11, h2⟩, d2, determinant_product_equations_of_fintype⟩ := ha α
    refine ⟨fun m => (m1 m).add (dot_product_singleton_words m), ⟨vector_submodule_of_matrix + differential_field_condition_11, fun m μ => add_le_add (h1 m μ) (h2 m μ)⟩,
      fun m μ => add_le_add (d1 m μ) (d2 m μ), fun m hm => ?_⟩
    simp only [Pi.add_apply, map_zeta_ratio_inv_action m hm, determinant_product_equations_of_fintype m hm, add_zero]
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ α, ∀ μ ∈ ima_100 p, a α 0 μ ≤ K := by
    choose c hc using fun α => (ha α).2.1
    exact ⟨∑ α, c α, fun α μ _ =>
      (hc α 0 μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  have h_loc_22416 : Le P fun F => K • witt_lift_matrix_condition W F := com_125.Cone.family_le_scaled_matrix S ha hK
  have h_loc_20774 : EquivariantFiltrationAssignment fun F : characteristic_locus → σ → ZMod (p ^ n) => K • witt_lift_matrix_condition W F := Ari_102.Pri_101.PrimeWeights.equivariant_filtration_smul_1 equivariant_valuation_assignment K
  have h_loc_24125 : ∀ {Γ₁ : Type} (Z : characteristic_locus → Γ₁), PrimeLocalAnalysis.bou_100 Z (0 : W.M.F) := by
    intro Γ₁ Z g _
    calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.nnreal_zero_smul]
      _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
      _ = 0 := by rw [MetricCone.nnreal_zero_smul]
  have h_loc_22403 : PrimeLocalAnalysis.mem_polar_cone_1 (0 : W.M.F) := by
    intro q _
    exact (MetricCone.bilinear_form_zero_left q).le
  have definable_of_prime_presentations : ∀ {Γ₁ Γ₂ : Type} (X : characteristic_locus → Γ₁) (f : Γ₁ → Γ₂), observable_relation (fun ω => f (X ω)) X := by
    intro Γ₁ Γ₂ X f ω ω' hω
    exact congrArg f hω
  have weierstrass_invariants_and_torsion_mem : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : characteristic_locus → Γ₁} {Z' : characteristic_locus → Γ₂}, Indep Z Z' →
      ∀ {x x' y : W.M.F}, PrimeLocalAnalysis.mem_polar_cone_1 x → PrimeLocalAnalysis.mem_polar_cone_1 x' → PrimeLocalAnalysis.mem_polar_cone_1 (x ⊞₂ x') →
      PrimeLocalAnalysis.bou_100 Z x → PrimeLocalAnalysis.bou_100 Z x' → PrimeLocalAnalysis.bou_100 Z' y → (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x x' y hx hx' hxx fx fx' exists_map_of_commuting_action
    have := (polar_cone_of_indep hi hx hx' hxx fx fx' exists_map_of_commuting_action (h_loc_24125 Z')).2.2
    simpa only [MetricCone.box_zero_eq_top] using this
  have h_loc_4836 : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : characteristic_locus → Γ₁} {Z' : characteristic_locus → Γ₂}, Indep Z Z' →
      ∀ {x y y' : W.M.F}, PrimeLocalAnalysis.mem_polar_cone_1 x → PrimeLocalAnalysis.bou_100 Z x → PrimeLocalAnalysis.bou_100 Z' y →
      PrimeLocalAnalysis.bou_100 Z' y' → (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x y y' hx fx exists_map_of_commuting_action h_loc_5030
    have hx0 : PrimeLocalAnalysis.mem_polar_cone_1 (x ⊞₂ 0) := by rwa [MetricCone.box_zero_eq_top x]
    have := (polar_cone_of_indep hi hx h_loc_22403 hx0 fx (h_loc_24125 Z) exists_map_of_commuting_action h_loc_5030).2.2
    simpa only [MetricCone.box_zero_eq_top, MetricCone.zero_box_add_1] using this
  rw [comparison_iff_forall_uniformizations]
  intro T hT
  obtain ⟨G, hG, h_loc_5913⟩ := exists_independent_subset_rank_bound ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) hT.1
  have is_adjoint_weight_basis : siegel_uniformization_1 (exi_114 G T) := uniform_pair_iff.mpr ⟨hG, hT, h_loc_5913⟩
  have mk : ∀ {Δ : Type} [Fintype Δ] [AddCommGroup Δ]
      (f : ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) × (σ → ZMod (p ^ n)) → Δ),
      (∀ x y, f (x + y) = f x + f y) → Function.Surjective f → siegel_uniformization_1 fun ω => f (G ω, T ω) :=
    fun f hf hs => Ari_102.number_field_zeta_condition.PrimeSet.uniform_of_surjective_additive is_adjoint_weight_basis f hf hs
  set B : characteristic_locus → σ → ZMod (p ^ n) := fun ω => (G ω).1
  set R : characteristic_locus → σ → ZMod (p ^ n) := fun ω => (G ω).2
  set B₀ : characteristic_locus → σ → ZMod (p ^ n) := fun ω => B ω - R ω
  set T₀ : characteristic_locus → σ → ZMod (p ^ n) := fun ω => R ω + T ω
  set B' : characteristic_locus → σ → ZMod (p ^ n) := fun ω => B ω + T ω
  have h_loc_24117 : siegel_uniformization_1 (exi_114 B T) := mk (fun q => (q.1.1, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have h_loc_17133 : siegel_uniformization_1 (exi_114 T R) := mk (fun q => (q.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.2), y.1), by ext <;> simp⟩
  have h_loc_17692 : siegel_uniformization_1 (exi_114 R T) := mk (fun q => (q.1.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1), y.2), by ext <;> simp⟩
  have h_loc_1564 : siegel_uniformization_1 (exi_114 T₀ T) := mk (fun q => (q.1.2 + q.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1 - y.2), y.2), by ext <;> simp⟩
  have h_loc_4208 : siegel_uniformization_1 (exi_114 B₀ R) := mk (fun q => (q.1.1 - q.1.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1 + y.2, y.2), 0), by ext <;> simp⟩
  have h_loc_20380 : siegel_uniformization_1 (exi_114 B₀ T₀) := mk (fun q => (q.1.1 - q.1.2, q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have h_loc_18378 : siegel_uniformization_1 (exi_114 R (exi_114 B₀ T₀)) := mk (fun q => (q.1.2, (q.1.1 - q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1 + y.1, y.1), y.2.2 - y.1), by ext <;> simp⟩
  have h_loc_12556 : siegel_uniformization_1 (exi_114 (exi_114 B₀ R) T₀) := mk (fun q => ((q.1.1 - q.1.2, q.1.2), q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1 + y.1.2, y.1.2), y.2 - y.1.2), by ext <;> simp⟩
  have h_loc_14767 : siegel_uniformization_1 (exi_114 B (exi_114 R T₀)) := mk (fun q => (q.1.1, (q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2 - y.2.1), by ext <;> simp⟩
  have h_loc_11487 : siegel_uniformization_1 (exi_114 B (exi_114 R T)) := mk (fun q => (q.1.1, (q.1.2, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2), by ext <;> simp⟩
  have h_loc_5583 : siegel_uniformization_1 (exi_114 (exi_114 T R) B') := mk (fun q => ((q.2, q.1.2), q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1.1, y.1.2), y.1.1), by ext <;> simp⟩
  have h_loc_23262 : siegel_uniformization_1 (exi_114 T B') := mk (fun q => (q.2, q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1, 0), y.1), by ext <;> simp⟩
  have h_loc_22102 : siegel_uniformization_1 (exi_114 R (exi_114 B T)) := mk (fun q => (q.1.2, (q.1.1, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1, y.1), y.2.2), by ext <;> simp⟩
  have h_loc_14155 : siegel_uniformization_1 (exi_114 (exi_114 B T) R) := mk (fun q => ((q.1.1, q.2), q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1, y.2), y.1.2), by ext <;> simp⟩
  have h_loc_23478 : siegel_uniformization_1 (exi_114 (exi_114 B R) T) := is_adjoint_weight_basis
  have hB : siegel_uniformization_1 B := (uniform_pair_iff.mp h_loc_24117).1
  have h_loc_15416 : Indep B T := (uniform_pair_iff.mp h_loc_24117).2.2
  have hR : siegel_uniformization_1 R := (uniform_pair_iff.mp h_loc_17692).1
  have h_loc_23026 : Indep R T := (uniform_pair_iff.mp h_loc_17692).2.2
  have hB₀ : siegel_uniformization_1 B₀ := (uniform_pair_iff.mp h_loc_4208).1
  have hT₀ : siegel_uniformization_1 T₀ := (uniform_pair_iff.mp h_loc_1564).1
  have hB' : siegel_uniformization_1 B' := (uniform_pair_iff.mp h_loc_23262).2.1
  have h_loc_782 : Indep T B' := (uniform_pair_iff.mp h_loc_23262).2.2
  have h_loc_15504 := (uniform_pair_iff.mp h_loc_20380).2.2
  have h_loc_17513 := (uniform_pair_iff.mp h_loc_18378).2.2
  have h_loc_2230 := (uniform_pair_iff.mp h_loc_12556).2.2
  have h_loc_10479 := (uniform_pair_iff.mp h_loc_14767).2.2
  have h_loc_8532 := (uniform_pair_iff.mp h_loc_11487).2.2
  have h_loc_19653 := (uniform_pair_iff.mp h_loc_23478).2.2
  have h_loc_3571 := (uniform_pair_iff.mp h_loc_5583).2.2
  have h_loc_19923 := (uniform_pair_iff.mp h_loc_22102).2.2
  have h_loc_2210 := (uniform_pair_iff.mp h_loc_14155).2.2
  have semiring_polynomial : ∀ F : characteristic_locus → σ → ZMod (p ^ n), siegel_uniformization_1 F → PrimeLocalAnalysis.bou_100 F (P F) := fun F hF => prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line hF
  have weighted_polynomial_value : ∀ F : characteristic_locus → σ → ZMod (p ^ n), siegel_uniformization_1 F → PrimeLocalAnalysis.bou_100 F (M F) := fun F hF => valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line hF
  have arithmetic_parameter_bound_3 : ∀ F : characteristic_locus → σ → ZMod (p ^ n), siegel_uniformization_1 F → PrimeLocalAnalysis.bou_100 F (K • witt_lift_matrix_condition W F) :=
    fun F hF => h_loc_20774.eqv.exists_base_coordinates_of_galois_stable_line hF
  have h_loc_9411 : ∀ F : characteristic_locus → σ → ZMod (p ^ n), siegel_uniformization_1 F → PrimeLocalAnalysis.mem_polar_cone_1 (P F) := fun F hF => prime_measure_cutoff.preserved_under_nonneg_shift F hF
  have iM : ∀ F : characteristic_locus → σ → ZMod (p ^ n), siegel_uniformization_1 F → PrimeLocalAnalysis.mem_polar_cone_1 (M F) := fun F hF => valuation_prime_pow_mul_le.preserved_under_nonneg_shift F hF
  have h_loc_19442 : ∀ F : characteristic_locus → σ → ZMod (p ^ n), siegel_uniformization_1 F → PrimeLocalAnalysis.mem_polar_cone_1 (K • witt_lift_matrix_condition W F) :=
    fun F hF => h_loc_20774.preserved_under_nonneg_shift F hF
  have bounded_degree_functions : PrimeLocalAnalysis.bou_100 T (h T) := hh.exists_base_coordinates_of_galois_stable_line hT
  have h_loc_20029 : PrimeLocalAnalysis.bou_100 T₀ (h T₀) := hh.exists_base_coordinates_of_galois_stable_line hT₀
  have hA : N ^ 2 + ∑ α, com_125.Cone.sum_100 p n (b α) (a α) - e ≤
      matrix_family_bilinear_form ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) := by
    have h_loc_13916 : PrimeLocalAnalysis.bou_100 (exi_114 B₀ T₀) (P B₀) := (semiring_polynomial B₀ hB₀).mono (definable_of_prime_presentations (exi_114 B₀ T₀) Prod.fst)
    have h_loc_10829 : PrimeLocalAnalysis.bou_100 (exi_114 B₀ T₀) (P T₀) := (semiring_polynomial T₀ hT₀).mono (definable_of_prime_presentations (exi_114 B₀ T₀) Prod.snd)
    have h_loc_7674 : PrimeLocalAnalysis.bou_100 (exi_114 B₀ T₀) (h T₀) := h_loc_20029.mono (definable_of_prime_presentations (exi_114 B₀ T₀) Prod.snd)
    have e1 : matrix_family_bilinear_form ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) = matrix_family_bilinear_form (P B₀ ⊞₂ h T₀) (P B₀ ⊞₂ P T₀) := by
      rw [MetricCone.binary_sum_comm (P B₀ ⊞₂ h T₀) (M R)]
      exact PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_17513 (iM R hR) (weighted_polynomial_value R hR) (ModularMeasures.exists_uniform_witt_bound_1 h_loc_13916 h_loc_7674)
        (ModularMeasures.exists_uniform_witt_bound_1 h_loc_13916 h_loc_10829)
    have e2 : matrix_family_bilinear_form (P B₀) (h T₀) = 0 := by
      have := PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_15504 (h_loc_9411 B₀ hB₀) (semiring_polynomial B₀ hB₀) (h_loc_24125 T₀) h_loc_20029
      rwa [MetricCone.box_zero_eq_top (P B₀), MetricCone.bilinear_form_zero_left] at this
    have spe_100 : matrix_family_bilinear_form (P B₀ ⊞₂ h T₀) (P B₀) = N ^ 2 := by
      rw [MetricCone.matrix_family_pairing_comm, MetricCone.ContinuousWeights.pairing_add_self, e2, exists_norm_form B₀ hB₀, add_zero]
    have finite_prime_condition_of_max_valuation_diff : matrix_family_bilinear_form (P B₀ ⊞₂ h T₀) (P T₀) = matrix_family_bilinear_form (h T₀) (P T₀) :=
      PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_15504 (h_loc_9411 B₀ hB₀) (semiring_polynomial B₀ hB₀) h_loc_20029 (semiring_polynomial T₀ hT₀)
    have integral_polynomial_hypothesis_of_aux_conditions := he T₀ hT₀
    have eval_zero_combination_eq_sq : matrix_family_bilinear_form (M T₀) (P T₀) = ∑ α, com_125.Cone.sum_100 p n (b α) (a α) := com_125.Cone.bilinear_form_eq_sum S hb ha hT₀
    have h_loc_14860 := MetricCone.pairing_box_add_of_opposite (P B₀ ⊞₂ h T₀) (P B₀) (P T₀)
    linarith
  have h_le_3460 : dist ((P B₀ ⊞₂ h T₀) ⊞₂ M R) ((P B ⊞₂ h T) ⊞₂ M R) ≤ δ := by
    have eB : (fun ω => B₀ ω + R ω) = B :=
      funext fun ω => show B ω - R ω + R ω = B ω from sub_add_cancel _ _
    have eT : (fun ω => T ω + R ω) = T₀ :=
      funext fun ω => show T ω + R ω = R ω + T ω from add_comm _ _
    have hle : P B ⊞₂ M R = P B₀ ⊞₂ M R := by rw [← eB]; exact h_loc_14038 B₀ R h_loc_4208
    have h_cont_63 : dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) ≤ δ := by rw [← eT]; exact h_loc_13043 T R h_loc_17133
    have r1 : (P B₀ ⊞₂ h T₀) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T₀) := by
      rw [weierstrass_invariants_and_torsion_mem h_loc_2230 (h_loc_9411 B₀ hB₀) (iM R hR) (Ari_102.Pri_101.PrimeWeights.sum_mem_polar_cone_1 prime_measure_cutoff valuation_prime_pow_mul_le h_loc_4208)
        ((semiring_polynomial B₀ hB₀).mono (definable_of_prime_presentations (exi_114 B₀ R) Prod.fst)) ((weighted_polynomial_value R hR).mono (definable_of_prime_presentations (exi_114 B₀ R) Prod.snd)) h_loc_20029, ← hle]
      exact h_loc_4836 h_loc_10479 (h_loc_9411 B hB) (semiring_polynomial B hB) ((weighted_polynomial_value R hR).mono (definable_of_prime_presentations (exi_114 R T₀) Prod.fst))
        (h_loc_20029.mono (definable_of_prime_presentations (exi_114 R T₀) Prod.snd))
    have r2 : (P B ⊞₂ h T) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T) := by
      rw [weierstrass_invariants_and_torsion_mem h_loc_19653 (h_loc_9411 B hB) (iM R hR) (Ari_102.Pri_101.PrimeWeights.sum_mem_polar_cone_1 prime_measure_cutoff valuation_prime_pow_mul_le (uniform_pair_iff.mp h_loc_23478).1)
        ((semiring_polynomial B hB).mono (definable_of_prime_presentations (exi_114 B R) Prod.fst)) ((weighted_polynomial_value R hR).mono (definable_of_prime_presentations (exi_114 B R) Prod.snd)) bounded_degree_functions]
      exact h_loc_4836 h_loc_8532 (h_loc_9411 B hB) (semiring_polynomial B hB) ((weighted_polynomial_value R hR).mono (definable_of_prime_presentations (exi_114 R T) Prod.fst))
        (bounded_degree_functions.mono (definable_of_prime_presentations (exi_114 R T) Prod.snd))
    rw [r1, r2]
    calc dist (P B ⊞₂ (M R ⊞₂ h T₀)) (P B ⊞₂ (M R ⊞₂ h T))
        ≤ dist (P B) (P B) + dist (M R ⊞₂ h T₀) (M R ⊞₂ h T) := MetricCone.dist_translate_scaled_sum _ _ _ _
      _ = dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) := by
          rw [dist_self, zero_add, MetricCone.binary_sum_comm (M R) (h T₀), MetricCone.binary_sum_comm (M R) (h T)]
      _ ≤ δ := h_cont_63
  have h_loc_8418 : P B₀ ⊞₂ P T₀ = P T₀ ⊞₂ P B' := by
    have h_loc_19239 : (fun ω => B₀ ω + T₀ ω) = B' :=
      funext fun ω => show B ω - R ω + (R ω + T ω) = B ω + T ω by abel
    rw [MetricCone.binary_sum_comm (P T₀) (P B'), ← h_loc_19239]
    exact (h_loc_18133 B₀ T₀ h_loc_20380).symm
  have h_loc_2468 : (P T₀ ⊞₂ P B') ⊞₂ K • witt_lift_matrix_condition W (exi_114 B T) = (P R ⊞₂ P B') ⊞₂ K • witt_lift_matrix_condition W (exi_114 B T) := by
    have exists_det_difference_representation : Setoid.ker (exi_114 B T) = Setoid.ker (exi_114 T B') := by
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def]
      constructor
      · intro h1
        have h2 : B ω = B ω' ∧ T ω = T ω' := Prod.mk.inj h1
        show (T ω, B ω + T ω) = (T ω', B ω' + T ω')
        rw [h2.1, h2.2]
      · intro h1
        have h2 : T ω = T ω' ∧ B ω + T ω = B ω' + T ω' := Prod.mk.inj h1
        have h3 := h2.2
        rw [← h2.1] at h3
        show (B ω, T ω) = (B ω', T ω')
        rw [add_right_cancel h3, h2.1]
    have hF : witt_lift_matrix_condition W (exi_114 B T) = witt_lift_matrix_condition W (exi_114 T B') := by unfold witt_lift_matrix_condition; rw [exists_det_difference_representation]
    have h_loc_17884 : witt_lift_matrix_condition W (exi_114 T B') = witt_lift_matrix_condition W T ⊞₂ witt_lift_matrix_condition W B' := (independent_sum_and_orthogonality h_loc_782).1
    have finite_count_bound_1 : PrimeLocalAnalysis.bou_100 (exi_114 T R) (K • witt_lift_matrix_condition W T) := (arithmetic_parameter_bound_3 T hT).mono (definable_of_prime_presentations (exi_114 T R) Prod.fst)
    have n1 := polar_cone_of_indep h_loc_3571 (h_loc_9411 T₀ hT₀) (h_loc_19442 T hT) (Ari_102.Pri_101.PrimeWeights.sum_mem_polar_cone_1 prime_measure_cutoff h_loc_20774 h_loc_1564)
      ((semiring_polynomial T₀ hT₀).mono (definable_of_prime_presentations (exi_114 T R) fun q => q.2 + q.1)) finite_count_bound_1 (semiring_polynomial B' hB') (arithmetic_parameter_bound_3 B' hB')
    have power_growth_estimate_of_le_pow := polar_cone_of_indep h_loc_3571 (h_loc_9411 R hR) (h_loc_19442 T hT) (Ari_102.Pri_101.PrimeWeights.sum_mem_polar_cone_1 prime_measure_cutoff h_loc_20774 h_loc_17692)
      ((semiring_polynomial R hR).mono (definable_of_prime_presentations (exi_114 T R) Prod.snd)) finite_count_bound_1 (semiring_polynomial B' hB') (arithmetic_parameter_bound_3 B' hB')
    have h_loc_20222 : P T₀ ⊞₂ K • witt_lift_matrix_condition W T = P R ⊞₂ K • witt_lift_matrix_condition W T := independent_shift_identity prime_measure_cutoff.eqv h_loc_22416 hR h_loc_23026 id
    rw [hF, h_loc_17884, MetricCone.smul_metric_cone_box, n1.2.2, power_growth_estimate_of_le_pow.2.2, h_loc_20222]
  obtain ⟨matrix_reindex_condition, h_le_3745, residue_pair_value_1⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_loc_24117 h_loc_2210
  have h_loc_4242 : Loc (exi_114 B T) := h_loc_24117.1
  have h_loc_18274 := bilinear_distance_estimate_1 h_le_3745 h_loc_4242
    (bilinear_distance_estimate_1 h_le_3745 h_loc_4242 (homogeneous_estimate_of_bounded h_le_3745 ((semiring_polynomial B hB).mono (definable_of_prime_presentations (exi_114 B T) Prod.fst)))
      (homogeneous_estimate_of_bounded h_le_3745 (bounded_degree_functions.mono (definable_of_prime_presentations (exi_114 B T) Prod.snd))))
    (homogeneous_elimination_projection h_le_3745 ((weighted_polynomial_value R hR).exists_common_exceptional_integer residue_pair_value_1))
  have h_loc_9736 := bilinear_distance_estimate_1 h_le_3745 h_loc_4242 (homogeneous_elimination_projection h_le_3745 ((semiring_polynomial R hR).exists_common_exceptional_integer residue_pair_value_1))
    (homogeneous_estimate_of_bounded h_le_3745 ((semiring_polynomial B' hB').mono (definable_of_prime_presentations (exi_114 B T) fun q => q.1 + q.2)))
  have h_loc_7245 := pairing_box_add_smul h_le_3745 h_loc_4242 h_loc_18274 h_loc_9736 K
  have hβ : matrix_family_bilinear_form ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') ≤ matrix_family_bilinear_form ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') := by
    have ist_101 := MetricCone.pairing_box_add_of_opposite ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') (K • witt_lift_matrix_condition W (exi_114 B T))
    rw [h_loc_2468, h_loc_7245, MetricCone.matrix_family_bilinear_form_smul_right] at ist_101
    linarith
  have h_loc_667 : matrix_family_bilinear_form ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') =
      matrix_family_bilinear_form (P B ⊞₂ h T) (P B') + ∑ α, com_125.Cone.sum_100 p n (b α) (a α) := by
    have h_loc_4539 : PrimeLocalAnalysis.mem_polar_cone_1 (M R ⊞₂ P R) := by
      have := (com_125.Cone.equivariant_of_nonnegative_bounds S hba).preserved_under_nonneg_shift R hR
      rwa [com_125.Cone.weighted_construction_add S hb ha hR] at this
    have polynomial_bound_by_sixth_power := polar_cone_of_indep h_loc_19923 (iM R hR) (h_loc_9411 R hR) h_loc_4539 (weighted_polynomial_value R hR) (semiring_polynomial R hR)
      (ModularMeasures.exists_uniform_witt_bound_1 ((semiring_polynomial B hB).mono (definable_of_prime_presentations (exi_114 B T) Prod.fst)) (bounded_degree_functions.mono (definable_of_prime_presentations (exi_114 B T) Prod.snd)))
      ((semiring_polynomial B' hB').mono (definable_of_prime_presentations (exi_114 B T) fun q => q.1 + q.2))
    have eval_zero_combination_eq_sq : matrix_family_bilinear_form (M R) (P R) = ∑ α, com_125.Cone.sum_100 p n (b α) (a α) := com_125.Cone.bilinear_form_eq_sum S hb ha hR
    rw [MetricCone.binary_sum_comm (P B ⊞₂ h T) (M R), polynomial_bound_by_sixth_power.2.1, eval_zero_combination_eq_sq]
    ring
  have map_zeta_ratio_inv_action : matrix_family_bilinear_form (P B) (h T) = 0 := by
    have := PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_15416 (h_loc_9411 B hB) (semiring_polynomial B hB) (h_loc_24125 T) bounded_degree_functions
    rwa [MetricCone.box_zero_eq_top (P B), MetricCone.bilinear_form_zero_left] at this
  have determinant_product_equations_of_fintype : matrix_family_bilinear_form (P B') (h T) = 0 := by
    have := PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_782.symm (h_loc_9411 B' hB') (semiring_polynomial B' hB') (h_loc_24125 T) bounded_degree_functions
    rwa [MetricCone.box_zero_eq_top (P B'), MetricCone.bilinear_form_zero_left] at this
  have h_le_4025 : matrix_family_bilinear_form (P B ⊞₂ h T) (h T) = isi_100 (h T) ^ 2 := by
    rw [PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_15416 (h_loc_9411 B hB) (semiring_polynomial B hB) bounded_degree_functions bounded_degree_functions, MetricCone.pairing_self_eq_norm_sq]
  have log_growth_bound_1 : isi_100 (P B ⊞₂ h T) ^ 2 = N ^ 2 + isi_100 (h T) ^ 2 := by
    rw [MetricCone.norm_add_sq_1, map_zeta_ratio_inv_action, exists_norm_form B hB]; ring
  have h_loc_16005 : isi_100 (P B' ⊞₂ h T) ^ 2 = N ^ 2 + isi_100 (h T) ^ 2 := by
    rw [MetricCone.norm_add_sq_1, determinant_product_equations_of_fintype, exists_norm_form B' hB']; ring
  have hS0 : isi_100 (P B₀ ⊞₂ P T₀) ≤ 2 * N := by
    have h0 := MetricCone.dist_translate_scaled_sum (P B₀) (P T₀) 0 0
    rw [MetricCone.box_zero_eq_top (0 : W.M.F)] at h0
    have e1 : dist (P B₀) 0 = N := exists_norm_form B₀ hB₀
    have e2 : dist (P T₀) 0 = N := exists_norm_form T₀ hT₀
    have spe_100 : isi_100 (P B₀ ⊞₂ P T₀) = dist (P B₀ ⊞₂ P T₀) 0 := rfl
    linarith
  have hCS : matrix_family_bilinear_form (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R) - matrix_family_bilinear_form (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) ≤
      2 * N * δ :=
    (MetricCone.pairing_sub_le_dist_mul_norm _ _ _).trans (mul_le_mul hS0 h_le_3460 dist_nonneg (by linarith))
  have c1 := MetricCone.matrix_family_pairing_comm (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R)
  have c2 : matrix_family_bilinear_form (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) = matrix_family_bilinear_form ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') := by
    rw [MetricCone.matrix_family_pairing_comm, h_loc_8418]
  have h_loc_7458 := MetricCone.pairing_box_add_of_opposite (P B ⊞₂ h T) (P B') (h T)
  have hd : dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2 ≤ 2 * e + 4 * δ * N := by
    rw [MetricCone.dist_sq_eq_symm_integral, log_growth_bound_1, h_loc_16005, MetricCone.matrix_family_pairing_comm]
    linarith
  refine dist_of_independent_shift prime_measure_cutoff.eqv bounded_degree_functions hB h_loc_15416 ?_
  show dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ≤ √(2 * e + 4 * δ * N)
  calc dist (P B' ⊞₂ h T) (P B ⊞₂ h T) = √(dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(2 * e + 4 * δ * N) := Real.sqrt_le_sqrt hd

end ExtendedRiemannHypothesis_1.IsSaturated_1

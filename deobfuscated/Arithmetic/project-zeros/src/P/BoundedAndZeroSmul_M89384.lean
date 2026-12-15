module

public import P.PairedIntegralsEqDiagonal_M44762
public import P.DistLeOfObservableFamilyClose_M80661
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789
import P.PowMulMemOfSpanMulLe_M99325
import P.BilinearDistanceEstimate_M47231
import P.FinsetSumCharacterCongr_M81169
import P.EventuallyNormSubFderivLeSecondVariabl_M94378
import P.BoundedParameterSetOfLoc_M68071
import P.ExistsColumnChoiceForDetProduct_M70893
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsDisjointReindexing_M63296
import P.AdjointRelationOfTraceSqEq_M88747
import P.DisjointAverageNormDistBounds_M28661
import P.MatrixFamilyPairingComm_M10674
import P.BinarySumComm_M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1.PolynomialQuotientPresentation
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

private theorem norm_sq_eq_bilinear_self (x : X) : isi_100 x ^ 2 = matrix_family_bilinear_form x x := by
  unfold matrix_family_bilinear_form; rw [dist_self]; ring

private theorem matrix_bilinear_form_comm (x y : X) : matrix_family_bilinear_form x y = matrix_family_bilinear_form y x := by
  unfold matrix_family_bilinear_form; rw [dist_comm]; ring

private theorem dist_box_add_right_le (u v w : X) : dist (u ⊞₂ w) (v ⊞₂ w) ≤ dist u v := by
  have := dist_translate_scaled_sum u w v w; rw [dist_self] at this; linarith

private theorem dist_add_left_le (u v w : X) : dist (w ⊞₂ u) (w ⊞₂ v) ≤ dist u v := by
  have := dist_translate_scaled_sum w u w v; rw [dist_self] at this; linarith

private theorem norm_sq_smul (a : ℝ≥0) (x : X) : isi_100 (a • x) ^ 2 = (a : ℝ) ^ 2 * isi_100 x ^ 2 := by
  rw [norm_sq_eq_bilinear_self, norm_sq_eq_bilinear_self, bilinear_form_smul_invariant]; ring

private theorem gauge_smul_le (a : ℝ≥0) (x : X) : isi_100 (a • x) ≤ a * isi_100 x := by
  have h := norm_sq_smul a x
  have h1 := matrix_norm_nonneg (a • x)
  have h2 : 0 ≤ (a : ℝ) * isi_100 x := mul_nonneg a.2 (matrix_norm_nonneg x)
  nlinarith [sq_nonneg (isi_100 (a • x) - a * isi_100 x), sq_nonneg (isi_100 (a • x) + a * isi_100 x)]

private theorem dist_le_gauge_add (x y : X) : dist x y ≤ isi_100 x + isi_100 y := by
  unfold isi_100; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
    _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]

end Cone

section indexed_configuration
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ : Type}

private theorem elimination_add {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} {α β : W.M.F} (hα : MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W Z) (B.exi_106 W) α)
    (hβ : MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W Z) (B.exi_106 W) β) (hαβ : MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W Z) (B.exi_106 W) (α ⊞₂ β)) :
    matrix_family_bilinear_form (α ⊞₂ β) (witt_lift_matrix_condition W Z) = matrix_family_bilinear_form α (witt_lift_matrix_condition W Z) + matrix_family_bilinear_form β (witt_lift_matrix_condition W Z) := by
  have h1 := pairing_box_add_of_opposite (witt_lift_matrix_condition W Z) α β
  have h2 := pairing_box_add_of_opposite (B.exi_106 W) α β
  unfold MetricCone.HomogeneousEliminationData at hα hβ hαβ
  rw [matrix_bilinear_form_comm (witt_lift_matrix_condition W Z) α, matrix_bilinear_form_comm (witt_lift_matrix_condition W Z) β, matrix_bilinear_form_comm (witt_lift_matrix_condition W Z) (α ⊞₂ β)] at h1
  rw [matrix_bilinear_form_comm (B.exi_106 W) α, matrix_bilinear_form_comm (B.exi_106 W) β, matrix_bilinear_form_comm (B.exi_106 W) (α ⊞₂ β)] at h2
  linarith

private theorem bounded_and_zero_smul {Z : characteristic_locus → Γ} {y : W.M.F} (hy : bou_100 Z y) (t : ℝ≥0) : bou_100 Z (t • y) :=
  fun g hg => by rw [smul_comm, hy g hg]

private theorem valuation_smul_add_bound {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (hB : B.Is Z) (int_109 : Loc Z) {α β : W.M.F}
    (hα : MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W Z) (B.exi_106 W) α) (hβ : MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W Z) (B.exi_106 W) β) (t : ℝ≥0) :
    (α ⊞₂ β) ⊞₂ t • witt_lift_matrix_condition W Z = α ⊞₂ (β ⊞₂ t • witt_lift_matrix_condition W Z) := by
  set F := witt_lift_matrix_condition W Z
  have hF : MetricCone.HomogeneousEliminationData F (B.exi_106 W) F := IsSaturated_1.homogeneous_estimate_of_bounded hB (bounded_parameter_set_of_loc int_109)
  have hαβ := IsSaturated_1.bilinear_distance_estimate_1 hB int_109 hα hβ
  have h_loc_847 : MetricCone.HomogeneousEliminationData F (B.exi_106 W) (β ⊞₂ t • F) := IsSaturated_1.bilinear_distance_estimate_1 hB int_109 hβ (IsSaturated_1.homogeneous_estimate_of_bounded hB (bounded_and_zero_smul (bounded_parameter_set_of_loc int_109) t))
  have e1 := elimination_add hα hβ hαβ
  have padic_prime_ideal : isi_100 ((α ⊞₂ β) ⊞₂ t • F) ^ 2 = isi_100 α ^ 2 + isi_100 β ^ 2 + 2 * matrix_family_bilinear_form α β + (t : ℝ) ^ 2 * isi_100 F ^ 2 +
      2 * t * (matrix_family_bilinear_form α F + matrix_family_bilinear_form β F) := by
    rw [norm_add_sq_1, norm_add_sq_1, norm_sq_smul, matrix_family_bilinear_form_smul_right, e1]; ring
  have nR : isi_100 (α ⊞₂ (β ⊞₂ t • F)) ^ 2 = isi_100 α ^ 2 + isi_100 β ^ 2 + 2 * matrix_family_bilinear_form α β + (t : ℝ) ^ 2 * isi_100 F ^ 2 +
      2 * t * (matrix_family_bilinear_form α F + matrix_family_bilinear_form β F) := by
    rw [norm_add_sq_1, norm_add_sq_1, norm_sq_smul, matrix_family_bilinear_form_smul_right, IsSaturated_1.pairing_box_add_smul hB int_109 hα hβ t]; ring
  have p1 : matrix_family_bilinear_form ((α ⊞₂ β) ⊞₂ t • F) α = isi_100 α ^ 2 + matrix_family_bilinear_form α β + t * matrix_family_bilinear_form α F := by
    rw [matrix_bilinear_form_comm, IsSaturated_1.pairing_box_add_smul hB int_109 hα hαβ t, ContinuousWeights.pairing_add_self]
  have p2 : matrix_family_bilinear_form ((α ⊞₂ β) ⊞₂ t • F) (β ⊞₂ t • F) =
      isi_100 β ^ 2 + matrix_family_bilinear_form α β + t * (matrix_family_bilinear_form α F + matrix_family_bilinear_form β F) + t * (matrix_family_bilinear_form β F + t * isi_100 F ^ 2) := by
    have le_one_sub_inv_mul : matrix_family_bilinear_form (α ⊞₂ β) β = isi_100 β ^ 2 + matrix_family_bilinear_form α β := by
      rw [matrix_bilinear_form_comm, binary_sum_comm, ContinuousWeights.pairing_add_self, matrix_bilinear_form_comm β α]
    rw [matrix_bilinear_form_comm, IsSaturated_1.pairing_box_add_smul hB int_109 h_loc_847 hαβ t, matrix_bilinear_form_comm (β ⊞₂ t • F) (α ⊞₂ β), IsSaturated_1.pairing_box_add_smul hB int_109 hαβ hβ t,
      le_one_sub_inv_mul, e1, matrix_bilinear_form_comm (β ⊞₂ t • F) F, IsSaturated_1.pairing_box_add_smul hB int_109 hF hβ t, matrix_bilinear_form_comm F β, ← norm_sq_eq_bilinear_self F]
  exact ContinuousWeights.eq_sum_of_pairing_inequality (le_of_eq (by rw [padic_prime_ideal, nR])) (le_of_eq (by rw [nR, p1, p2]; ring))

end indexed_configuration

section Vars

private theorem uniform_of_surjective_additive {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (f : Γ → Δ) (g : Δ → Γ)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : siegel_uniformization_1 fun ω => f (E ω) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h ⟨f, g, hgf, hfg⟩

end Vars

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem invariant_smul (g : residue_coordinate_space) (x : W.M.F) : isi_100 (g • x) = isi_100 x := by
  unfold isi_100
  calc dist (g • x) 0 = dist (g • x) (g • (0 : W.M.F)) := by rw [pri_109]
    _ = dist x 0 := _root_.dist_smul g x 0

theorem equivariant_prime_weight_comparison (hW : com_125.pri_102) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, com_125.nonnegative_function_family_bound n (b α))
    {K : ℝ≥0} (h_le_7069 : ∀ α i, ∀ μ ∈ ima_100 p, b α i μ ≤ K) {h : (characteristic_locus → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : observable_family_close δ (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b) h) (hl₂ : observable_family_close δ h fun E => K • witt_lift_matrix_condition W E)
    (h₀ : ∀ E : characteristic_locus → σ → ZMod (p ^ n), siegel_uniformization_1 E → isi_100 (exi_148 (h E)) ≤ δ)
    {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    isi_100 (h E) ^ 2 - matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b E) (h E) ≤
      K * (matrix_family_bilinear_form (h E) (witt_lift_matrix_condition W E) - matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b E) (witt_lift_matrix_condition W E)) +
        9 * δ * (K * isi_100 (witt_lift_matrix_condition W E) + isi_100 (h E) + isi_100 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b E) + δ) := by
  set q := com_125.Cone.homogeneous_mem_span_of_degree_gt S n b
  have hq : EquivariantFiltrationAssignment q := com_125.Cone.equivariant_of_nonnegative_bounds S hb
  obtain ⟨Z, -, -, int_109, -⟩ := finsupp_dual_coordinate_relation ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) ∅
  set A : characteristic_locus → σ → ZMod (p ^ n) := fun ω => (Z ω).1
  set X : characteristic_locus → σ → ZMod (p ^ n) := fun ω => (Z ω).2
  set L : characteristic_locus → σ → ZMod (p ^ n) := fun ω => A ω + X ω
  set A' : characteristic_locus → σ → ZMod (p ^ n) := fun ω => -A ω with h_arg_7708
  have h_le_5470 : siegel_uniformization_1 (exi_114 A X) := int_109
  have h_loc_12507 : siegel_uniformization_1 (exi_114 X A) :=
    uniform_of_surjective_additive h_le_5470 (fun c => (c.2, c.1)) (fun c => (c.2, c.1)) (fun _ => rfl) (fun _ => rfl)
  have h_le_7995 : siegel_uniformization_1 (exi_114 L X) :=
    uniform_of_surjective_additive h_le_5470 (fun c => (c.1 + c.2, c.2)) (fun c => (c.1 - c.2, c.2)) (fun c => by simp) (fun c => by simp)
  have h_loc_12678 : siegel_uniformization_1 (exi_114 A' L) :=
    uniform_of_surjective_additive h_le_5470 (fun c => (-c.1, c.1 + c.2)) (fun c => (-c.1, c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have h_loc_18930 : siegel_uniformization_1 (exi_114 A L) :=
    uniform_of_surjective_additive h_le_5470 (fun c => (c.1, c.1 + c.2)) (fun c => (c.1, -c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have eval_det_mul_det_mem : siegel_uniformization_1 A := (uniform_pair_iff.mp h_le_5470).1
  have h_loc_6993 : siegel_uniformization_1 X := (uniform_pair_iff.mp h_le_5470).2.1
  have h_loc_24651 : siegel_uniformization_1 L := (uniform_pair_iff.mp h_le_7995).1
  have h_loc_8035 : siegel_uniformization_1 A' := (uniform_pair_iff.mp h_loc_12678).1
  have h_loc_14721 : Indep L X := (uniform_pair_iff.mp h_le_7995).2.2
  have h_loc_10513 : Indep L A' := (uniform_pair_iff.mp h_loc_12678).2.2.symm
  have h_loc_563 : Indep A L := (uniform_pair_iff.mp h_loc_18930).2.2
  have h_loc_258 : observable_relation A' A := fun ω ω' e => by simp only [h_arg_7708, e]
  have h_loc_25107 : observable_relation A A' := fun ω ω' e => by simpa [h_arg_7708] using e
  have h_ne_zero_1014 : witt_lift_matrix_condition W A = witt_lift_matrix_condition W A' := valuation_matrix_eq_of_same_fibers h_loc_25107 h_loc_258
  have h_loc_11543 : bou_100 L (q L) := hq.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651
  have h_loc_13530 : mem_polar_cone_1 (q L) := hq.preserved_under_nonneg_shift L h_loc_24651
  have h_loc_25234 : bou_100 L (h L) := hh.exists_base_coordinates_of_galois_stable_line h_loc_24651
  have h_loc_17986 : bou_100 X (h X) := hh.exists_base_coordinates_of_galois_stable_line h_loc_6993
  have h_loc_18801 : bou_100 A' (h A') := hh.exists_base_coordinates_of_galois_stable_line h_loc_8035
  have h_loc_2564 : bou_100 A' (K • witt_lift_matrix_condition W A) := bounded_and_zero_smul (h_ne_zero_1014 ▸ bounded_parameter_set_of_loc h_loc_8035.1) K
  obtain ⟨eventually_eq_chart_transition, hgA⟩ := PrimeIndexedMeasures.exists_disjoint_reindexing hE eval_det_mul_det_mem
  obtain ⟨growth_coordinate_locus, h_mem_2490⟩ := PrimeIndexedMeasures.exists_disjoint_reindexing hE h_loc_24651
  obtain ⟨h_loc_7146, h_loc_24490⟩ := PrimeIndexedMeasures.exists_disjoint_reindexing hE h_loc_8035
  have exists_homogeneous_polynomial_over_algebra : ∀ (g : residue_coordinate_space) (E' : characteristic_locus → σ → ZMod (p ^ n)), prime_power_lift_condition_reindex g E = E' → q E' = g • q E :=
    fun g E' e => by rw [← e]; exact (hq.eqv g E hE).symm
  have eval_correspondence : ∀ (g : residue_coordinate_space) (E' : characteristic_locus → σ → ZMod (p ^ n)), prime_power_lift_condition_reindex g E = E' → h E' = g • h E :=
    fun g E' e => by rw [← e]; exact (hh g E hE).symm
  have weighted_residue_average : ∀ (g : residue_coordinate_space) (E' : characteristic_locus → σ → ZMod (p ^ n)), prime_power_lift_condition_reindex g E = E' → witt_lift_matrix_condition W E' = g • witt_lift_matrix_condition W E :=
    fun g E' e => by rw [← e]; exact (smul_local_observable g hE.1).symm
  set DomainScaleBound := dist (q E) (K • witt_lift_matrix_condition W E) with h_le_2598
  have hD : dist (q A) (K • witt_lift_matrix_condition W A) = DomainScaleBound := by
    rw [exists_homogeneous_polynomial_over_algebra eventually_eq_chart_transition A hgA, weighted_residue_average eventually_eq_chart_transition A hgA, ← smul_comm, _root_.dist_smul]
  obtain ⟨B₁, hB₁, h_arg_6214⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_loc_24651 h_loc_14721
  obtain ⟨B₂, hB₂, h_arg_2199⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_loc_24651 h_loc_10513
  obtain ⟨B₃, h_loc_708, h_arg_9039⟩ := siegel_uniformization_1.periodic_relation_of_coefficients eval_det_mul_det_mem h_loc_563
  have h_loc_8565 := IsSaturated_1.homogeneous_estimate_of_bounded hB₁ h_loc_11543
  have h_loc_7709 := IsSaturated_1.homogeneous_elimination_projection hB₁ (bou_100.exists_common_exceptional_integer h_loc_17986 h_arg_6214)
  have h_loc_16635 := IsSaturated_1.homogeneous_estimate_of_bounded hB₂ h_loc_11543
  have h_loc_20080 := IsSaturated_1.homogeneous_elimination_projection hB₂ (bou_100.exists_common_exceptional_integer h_loc_18801 h_arg_2199)
  have h_loc_15282 := IsSaturated_1.homogeneous_estimate_of_bounded hB₂ h_loc_25234
  have h_loc_17025 := IsSaturated_1.homogeneous_elimination_projection hB₂ (bou_100.exists_common_exceptional_integer h_loc_2564 h_arg_2199)
  have h_loc_2314 := IsSaturated_1.bilinear_distance_estimate_1 hB₂ h_loc_24651.1 h_loc_16635 h_loc_20080
  have h_loc_14927 := IsSaturated_1.bilinear_distance_estimate_1 hB₂ h_loc_24651.1 h_loc_15282 h_loc_17025
  have h_loc_4794 := IsSaturated_1.homogeneous_elimination_projection h_loc_708 (bou_100.exists_common_exceptional_integer h_loc_11543 h_arg_9039)
  have h_loc_19581 := IsSaturated_1.homogeneous_estimate_of_bounded h_loc_708 (h_loc_18801.mono h_loc_258)
  have h_loc_16486 := IsSaturated_1.homogeneous_elimination_projection h_loc_708 (bou_100.exists_common_exceptional_integer h_loc_25234 h_arg_9039)
  have h_loc_21861 := IsSaturated_1.bilinear_distance_estimate_1 h_loc_708 eval_det_mul_det_mem.1 h_loc_4794 h_loc_19581
  have a1 : (q L ⊞₂ h X) ⊞₂ K • witt_lift_matrix_condition W L = q L ⊞₂ (h X ⊞₂ K • witt_lift_matrix_condition W L) := valuation_smul_add_bound hB₁ h_loc_24651.1 h_loc_8565 h_loc_7709 K
  have a2 : (q L ⊞₂ h A') ⊞₂ K • witt_lift_matrix_condition W L = q L ⊞₂ (h A' ⊞₂ K • witt_lift_matrix_condition W L) := valuation_smul_add_bound hB₂ h_loc_24651.1 h_loc_16635 h_loc_20080 K
  have t1 : dist (h A' ⊞₂ K • witt_lift_matrix_condition W L) (h X ⊞₂ K • witt_lift_matrix_condition W L) ≤ δ := by
    have e : (fun ω => A' ω + L ω) = X := funext fun ω => neg_add_cancel_left _ _
    have := hl₂ A' L h_loc_12678
    rw [e] at this
    rw [dist_comm]; exact this
  have t2 : dist (q L ⊞₂ h X) (q A ⊞₂ h X) ≤ δ := hl₁ A X h_le_5470
  have integral_base_of_positive_level : dist (h X ⊞₂ K • witt_lift_matrix_condition W A) (h L ⊞₂ K • witt_lift_matrix_condition W A) ≤ δ := by
    have e : (fun ω => X ω + A ω) = L := funext fun ω => add_comm _ _
    have := hl₂ X A h_loc_12507
    rw [e] at this
    rw [dist_comm]; exact this
  set x := q L ⊞₂ h A' with hx
  set x' := h L ⊞₂ K • witt_lift_matrix_condition W A with hx'
  have hxx' : dist x x' ≤ DomainScaleBound + 3 * δ := by
    rw [← IsSaturated_1.dist_common_scaled_add hB₂ h_loc_24651.1 h_loc_2314 h_loc_14927 K]
    have s1 : dist (x ⊞₂ K • witt_lift_matrix_condition W L) ((q L ⊞₂ h X) ⊞₂ K • witt_lift_matrix_condition W L) ≤ δ := by
      rw [hx, a2, a1]; exact (dist_add_left_le _ _ _).trans t1
    have s2 : dist ((q L ⊞₂ h X) ⊞₂ K • witt_lift_matrix_condition W L) ((q A ⊞₂ h X) ⊞₂ K • witt_lift_matrix_condition W L) ≤ δ :=
      (dist_box_add_right_le _ _ _).trans t2
    have mul_vec_eq_zero_of_det_ne_zero : dist ((q A ⊞₂ h X) ⊞₂ K • witt_lift_matrix_condition W L) ((K • witt_lift_matrix_condition W A ⊞₂ h X) ⊞₂ K • witt_lift_matrix_condition W L) ≤ DomainScaleBound :=
      (dist_box_add_right_le _ _ _).trans ((dist_box_add_right_le _ _ _).trans hD.le)
    have determinant_product_equations_of_pos : dist ((K • witt_lift_matrix_condition W A ⊞₂ h X) ⊞₂ K • witt_lift_matrix_condition W L) (x' ⊞₂ K • witt_lift_matrix_condition W L) ≤ δ := by
      rw [binary_sum_comm (K • witt_lift_matrix_condition W A) (h X)]; exact (dist_box_add_right_le _ _ _).trans integral_base_of_positive_level
    linarith [dist_triangle4 (x ⊞₂ K • witt_lift_matrix_condition W L) ((q L ⊞₂ h X) ⊞₂ K • witt_lift_matrix_condition W L)
      ((q A ⊞₂ h X) ⊞₂ K • witt_lift_matrix_condition W L) ((K • witt_lift_matrix_condition W A ⊞₂ h X) ⊞₂ K • witt_lift_matrix_condition W L),
      dist_triangle (x ⊞₂ K • witt_lift_matrix_condition W L) ((K • witt_lift_matrix_condition W A ⊞₂ h X) ⊞₂ K • witt_lift_matrix_condition W L) (x' ⊞₂ K • witt_lift_matrix_condition W L)]
  have mem_succ_of_bounded_iteration : isi_100 x ^ 2 = isi_100 (q E) ^ 2 + isi_100 (h E) ^ 2 := by
    have := (PrimeAverages.orthogonal_dist_sq_add h_loc_10513 h_loc_13530 h_loc_11543 h_loc_18801 h_loc_18801 1 1).1
    rw [one_smul] at this
    rw [norm_sq_eq_bilinear_self, this, ← norm_sq_eq_bilinear_self (h A'), exists_homogeneous_polynomial_over_algebra growth_coordinate_locus L h_mem_2490, eval_correspondence h_loc_7146 A' h_loc_24490, invariant_smul, invariant_smul]; push_cast; ring
  have h_loc_22008 : isi_100 x' ^ 2 = isi_100 (h E) ^ 2 + (K : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition W E) ^ 2 := by
    have z : matrix_family_bilinear_form (h L) (witt_lift_matrix_condition W A) = 0 := (bilinear_pair_of_indep h_loc_563.symm h_loc_25234).2
    rw [hx', norm_add_sq_1, norm_sq_smul, matrix_family_bilinear_form_smul_right, z, eval_correspondence growth_coordinate_locus L h_mem_2490, weighted_residue_average eventually_eq_chart_transition A hgA, invariant_smul, invariant_smul]; ring
  have homogeneous_relation_matrix : matrix_family_bilinear_form x (witt_lift_matrix_condition W A) = matrix_family_bilinear_form (h E) (witt_lift_matrix_condition W E) := by
    rw [hx, PrimeAverages.pairing_add_of_indep h_loc_10513 h_loc_13530 h_loc_11543 h_loc_18801 (h_ne_zero_1014 ▸ bounded_parameter_set_of_loc h_loc_8035.1), eval_correspondence h_loc_7146 A' h_loc_24490, h_ne_zero_1014,
      weighted_residue_average h_loc_7146 A' h_loc_24490, bilinear_form_smul_invariant_1]
  have h_loc_12988 : matrix_family_bilinear_form x x' = matrix_family_bilinear_form x (h L) + K * matrix_family_bilinear_form (h E) (witt_lift_matrix_condition W E) := by
    rw [hx', IsSaturated_1.pairing_box_add_smul h_loc_708 eval_det_mul_det_mem.1 h_loc_21861 h_loc_16486 K, homogeneous_relation_matrix]
  have pr : matrix_family_bilinear_form x (h L) ≤ matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map L x) (h L) :=
    (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) L).1 (box_cone_and_is_closed_of_bounded_parameters L).2 x).2.2.1 (h L) h_loc_25234
  have exists_padic_projection_decomposition : filtration_level_condition_bounded_filtration_map L x = q L ⊞₂ exi_148 (h A') := by
    rw [filtration_map_eq_of_mutual_observability (Z' := exi_114 L (fun _ : characteristic_locus => ())) (FiniteMeasureModels.observable_relation_prime_power_zero_one L _)
      (fun ω ω' e => by show (L ω, ()) = (L ω', ()); rw [e]),
      hx, filtration_map_independent_sum h_loc_10513 (fun _ _ _ => rfl) h_loc_13530 h_loc_11543 h_loc_18801, bounded_filtration_map_const]
  have hp0 : isi_100 (exi_148 (h A')) ≤ δ := h₀ A' h_loc_8035
  have h_le_2306 : matrix_family_bilinear_form x (h L) ≤ matrix_family_bilinear_form (q E) (h E) + δ * isi_100 (h E) := by
    have s := pairing_sub_le_dist_mul_norm (h L) (q L ⊞₂ exi_148 (h A')) (q L)
    rw [dist_comm, dist_add_right_1] at s
    rw [exists_padic_projection_decomposition] at pr
    have e1 : matrix_family_bilinear_form (q L) (h L) = matrix_family_bilinear_form (q E) (h E) := by
      rw [exists_homogeneous_polynomial_over_algebra growth_coordinate_locus L h_mem_2490, eval_correspondence growth_coordinate_locus L h_mem_2490, bilinear_form_smul_invariant_1]
    have e2 : isi_100 (h L) = isi_100 (h E) := by rw [eval_correspondence growth_coordinate_locus L h_mem_2490, invariant_smul]
    rw [matrix_bilinear_form_comm (h L), matrix_bilinear_form_comm (h L), e1, e2] at s
    nlinarith [matrix_norm_nonneg (h E)]
  have analytic_norm_bound_eq : DomainScaleBound ^ 2 = isi_100 (q E) ^ 2 + (K : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition W E) ^ 2 - 2 * (K * matrix_family_bilinear_form (q E) (witt_lift_matrix_condition W E)) := by
    rw [h_le_2598, dist_sq_eq_symm_integral, norm_sq_smul, matrix_family_bilinear_form_smul_right]
  have h_le_3096 : DomainScaleBound ≤ isi_100 (q E) + K * isi_100 (witt_lift_matrix_condition W E) :=
    (dist_le_gauge_add _ _).trans (by linarith [gauge_smul_le K (witt_lift_matrix_condition W E)])
  have hD0 : 0 ≤ DomainScaleBound := dist_nonneg
  have h_diff_20 : dist x x' ^ 2 = isi_100 x ^ 2 + isi_100 x' ^ 2 - 2 * matrix_family_bilinear_form x x' := dist_sq_eq_symm_integral x x'
  have hsq : dist x x' ^ 2 ≤ (DomainScaleBound + 3 * δ) ^ 2 := pow_le_pow_left₀ dist_nonneg hxx' 2
  have h1 := matrix_norm_nonneg (q E)
  have h2 := matrix_norm_nonneg (h E)
  have h3 := matrix_norm_nonneg (witt_lift_matrix_condition W E)
  have hK : (0 : ℝ) ≤ K := K.2
  have h_le_2837 : δ * DomainScaleBound ≤ δ * (isi_100 (q E) + K * isi_100 (witt_lift_matrix_condition W E)) := mul_le_mul_of_nonneg_left h_le_3096 hδ
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end ExtendedRiemannHypothesis_1.IsSaturated_1.PolynomialQuotientPresentation

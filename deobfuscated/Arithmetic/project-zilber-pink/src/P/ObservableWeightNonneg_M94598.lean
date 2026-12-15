module
public import P.ProjectiveLineMapCondition_M33943
public import P.ContinuousDepthEstimate_M50351
public import P.IndepCoordRestrict_M26134

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (η : scalar_extension_condition_1 p W.M) (s : OnePoint (padic_matrix_set_transform p))

theorem single_depth_estimate_invariant_1 {g : residue_coordinate_space} (hg : ∀ s', g • η.exi_113 s' = η.exi_113 s') (z : W.M.F) :
    TranscendentalParameter.estimate_of_single_depth_weight s (g • z) η = TranscendentalParameter.estimate_of_single_depth_weight s z η :=
  single_depth_estimate_smul η s hg z

theorem observable_weight_nonneg {Δ Γ : Type} [Fintype Γ] [AddCommGroup Γ] {T : characteristic_locus → Δ} (hT : Loc T) (hη : ∀ s', bou_100 T (η.exi_113 s'))
    {R : (characteristic_locus → Γ) → W.M.F} (hR : EquivariantFiltrationAssignment R) (h_loc_4634 : Le R R) {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) :
    0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (R E)) η := by
  haveI : Infinite (OnePoint (padic_matrix_set_transform p)) :=
    Infinite.of_injective (fun x : padic_matrix_set_transform p => (x : OnePoint (padic_matrix_set_transform p))) OnePoint.coe_injective
  refine ge_of_tendsto (TranscendentalParameter.tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (R E)) η) (Filter.Eventually.of_forall fun s' => ?_)
  rw [TranscendentalParameter.recover_lattice_coordinate]
  exact bilinear_form_nonneg_of_equivariant hR h_loc_4634 hE ((hη s').parameter_condition_of_local hT)

theorem single_depth_estimate_le_map {Δ : Type} {T : characteristic_locus → Δ} (hT : Loc T) (hη : ∀ s', bou_100 T (η.exi_113 s')) {u : W.M.F} (hu : admissible_parameter u) :
    TranscendentalParameter.estimate_of_single_depth_weight s u η ≤ TranscendentalParameter.estimate_of_single_depth_weight s (filtration_level_condition_bounded_filtration_map T u) η := by
  obtain ⟨I₁, hI₁⟩ := hT
  obtain ⟨I₂, hI₂⟩ := hu
  have h_linIndep_45 : DependsOn (exi_114 T (fin_110 I₂)) ((I₁ ∪ I₂ : Finset prime_measure_index) : Set prime_measure_index) := by
    intro x y hxy
    show (T x, fin_110 I₂ x) = (T y, fin_110 I₂ y)
    refine Prod.ext (hI₁ fun i hi => hxy i ?_) (funext fun i => hxy i ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ i.2)
  have h_loc_9472 : supported_on_variables (I₁ ∪ I₂) u := (hI₂.mono fun ω ω' h => congrArg Prod.snd h).supported_on_of_depends_on h_linIndep_45
  have h_loc_11710 : DependsOn T ((I₁ ∪ I₂ : Finset prime_measure_index) : Set prime_measure_index) :=
    hI₁.mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  exact invariant_depth_estimate η s h_loc_11710 h_loc_9472 fun g hg => single_depth_estimate_invariant_1 η s (fun s' => hη s' g hg) u

theorem indep_observable_transfer {Δ Γ Θ : Type} [Fintype Γ] [AddCommGroup Γ] {T : characteristic_locus → Δ} (hT : Loc T) (hη : ∀ s', bou_100 T (η.exi_113 s'))
    {L : characteristic_locus → Γ} {Y : characteristic_locus → Θ} (hL : siegel_uniformization_1 L) (h_loc_10063 : Indep L Y) (h_ne_zero_522 : observable_relation L T) (h_loc_12477 : observable_relation Y T)
    {x R : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (hR : EquivariantFiltrationAssignment R) (hxR : EquivariantFiltrationAssignment fun E => x E ⊞₂ R E) (hle : Le x R)
    (h_loc_4634 : Le R R) {z' : W.M.F} (hz' : mem_polar_cone_1 z') (h_arg_1306 : bou_100 Y z') :
    TranscendentalParameter.estimate_of_single_depth_weight s (x L ⊞₂ z') η ≤ TranscendentalParameter.estimate_of_single_depth_weight s (R L ⊞₂ z') η := by
  have hfix : ∀ {scale_eq_1 : Type} {Z : characteristic_locus → scale_eq_1} {u v : W.M.F}, bou_100 Z u → bou_100 Z v → bou_100 Z (u ⊞₂ v) :=
    fun hu wed_100 => (box_cone_and_is_closed_of_bounded_parameters _).1.box _ hu _ wed_100
  obtain ⟨A, hA, h_le_675⟩ := exists_independent_subset_rank_bound Γ hT
  have h_loc_2705 : observable_relation (exi_114 L Y) T := fun ω ω' h => Prod.ext (h_ne_zero_522 ω ω' h) (h_loc_12477 ω ω' h)
  have h_loc_18930 : Indep A L := h_le_675.mono (fun _ _ h => h) h_ne_zero_522
  have h_le_924 : Indep (exi_114 A L) Y := ((h_le_675.mono (fun _ _ h => h) h_loc_2705).indep_pair_reassoc h_loc_10063).1
  have h_loc_4949 : siegel_uniformization_1 (exi_114 (fun ω => L ω + -A ω) A) := (uniform_pair_iff.2 ⟨hL, hA, h_loc_18930.symm⟩).siegel_uniformization_add_right_function fun a => -a
  have h_loc_14464 : siegel_uniformization_1 (fun ω => L ω + -A ω) := h_loc_4949.exists_level_three_translate
  have hV : ∀ {u : W.M.F}, bou_100 A u → bou_100 (exi_114 A L) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have h_subset_62 : ∀ {u : W.M.F}, bou_100 L u → bou_100 (exi_114 A L) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have h_loc_19811 : ∀ {u : W.M.F}, bou_100 (fun ω => L ω + -A ω) u → bou_100 (exi_114 A L) u := fun h => h.mono fun ω ω' h => by
    have h1 : A ω = A ω' := congrArg Prod.fst h
    have h2 : L ω = L ω' := congrArg Prod.snd h
    show L ω + -A ω = L ω' + -A ω'
    rw [h1, h2]
  have h_loc_10516 : ∀ {scale_eq_1 : Type} {Z : characteristic_locus → scale_eq_1} {u : W.M.F}, observable_relation Z T → bou_100 Z u → bou_100 T u := fun int_109 h => h.mono int_109
  have trace_mul_nilpotent_eq_zero := hR.eqv.exists_base_coordinates_of_galois_stable_line h_loc_14464
  have not_countable_image_ball := hR.preserved_under_nonneg_shift _ h_loc_14464
  have exists_extension_matrix_data := hR.preserved_under_nonneg_shift _ hL
  have e1 : x L ⊞₂ R (fun ω => L ω + -A ω) = x A ⊞₂ R (fun ω => L ω + -A ω) := by
    have h := hle A (fun ω => L ω + -A ω) h_loc_4949.swap
    have hsum : (fun ω => A ω + (L ω + -A ω)) = L := funext fun ω => by abel
    rwa [hsum] at h
  have e2 : R L ⊞₂ R A = R (fun ω => L ω + -A ω) ⊞₂ R A := by
    have h := h_loc_4634 (fun ω => L ω + -A ω) A h_loc_4949
    have hsum : (fun ω => L ω + -A ω + A ω) = L := funext fun ω => by abel
    rwa [hsum] at h
  have s1 := TranscendentalParameter.estimate_add_limit_le_translate η s (x L ⊞₂ z') (R fun ω => L ω + -A ω)
  have p1 := observable_weight_nonneg η hT hη hR h_loc_4634 h_loc_14464
  have r1 : (x L ⊞₂ z') ⊞₂ R (fun ω => L ω + -A ω) = z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω) := by
    rw [binary_sum_comm (x L) z', ← (indep_dist_and_assoc h_le_924.symm hz' h_arg_1306 (h_subset_62 (hx.eqv.exists_base_coordinates_of_galois_stable_line hL)) (h_loc_19811 trace_mul_nilpotent_eq_zero)).2, e1]
  have s2 := TranscendentalParameter.estimate_add_limit_le_translate η s (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) (R A)
  have p2 := observable_weight_nonneg η hT hη hR h_loc_4634 hA
  have r2 : (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) ⊞₂ R A = (x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L) := by
    rw [← (indep_dist_and_assoc h_le_924.symm hz' h_arg_1306 (hfix (hV (hx.eqv.exists_base_coordinates_of_galois_stable_line hA)) (h_loc_19811 trace_mul_nilpotent_eq_zero)) (hV (hR.eqv.exists_base_coordinates_of_galois_stable_line hA))).2,
      binary_sum_comm (x A), ← (indep_dist_and_assoc h_loc_4949.alg_100 not_countable_image_ball trace_mul_nilpotent_eq_zero (hx.eqv.exists_base_coordinates_of_galois_stable_line hA) (hR.eqv.exists_base_coordinates_of_galois_stable_line hA)).2,
      binary_sum_comm (x A) (R A), (indep_dist_and_assoc h_loc_4949.alg_100 not_countable_image_ball trace_mul_nilpotent_eq_zero (hR.eqv.exists_base_coordinates_of_galois_stable_line hA) (hx.eqv.exists_base_coordinates_of_galois_stable_line hA)).2, ← e2,
      ← (indep_dist_and_assoc h_loc_18930.symm exists_extension_matrix_data (hR.eqv.exists_base_coordinates_of_galois_stable_line hL) (hR.eqv.exists_base_coordinates_of_galois_stable_line hA) (hx.eqv.exists_base_coordinates_of_galois_stable_line hA)).2,
      (indep_dist_and_assoc h_le_924.symm hz' h_arg_1306 (h_subset_62 (hR.eqv.exists_base_coordinates_of_galois_stable_line hL)) (hV (hfix (hR.eqv.exists_base_coordinates_of_galois_stable_line hA) (hx.eqv.exists_base_coordinates_of_galois_stable_line hA)))).2,
      binary_sum_comm (z' ⊞₂ R L), binary_sum_comm (R A) (x A)]
  have hu : bou_100 T (z' ⊞₂ R L) := hfix (h_loc_10516 h_loc_12477 h_arg_1306) (h_loc_10516 h_ne_zero_522 (hR.eqv.exists_base_coordinates_of_galois_stable_line hL))
  have h_loc_1264 : Loc (exi_114 A T) := by
    obtain ⟨I₁, h₁⟩ := hA.1
    obtain ⟨I₂, h₂⟩ := hT
    refine ⟨I₁ ∪ I₂, fun ω ω' h => Prod.ext (h₁ fun i hi => h i ?_) (h₂ fun i hi => h i ?_)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi))
  have hfst : ∀ {u : W.M.F}, bou_100 A u → bou_100 (exi_114 A T) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have hsnd : ∀ {u : W.M.F}, bou_100 T u → bou_100 (exi_114 A T) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have h_loc_6181 : admissible_parameter ((x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L)) := (hfix (hfst (hxR.eqv.exists_base_coordinates_of_galois_stable_line hA)) (hsnd hu)).parameter_condition_of_local h_loc_1264
  have mul_vec_eq_zero_of_det_ne_zero := single_depth_estimate_le_map η s hT hη h_loc_6181
  rw [filtration_add_independent h_le_675 (fun _ _ h => h) (hxR.preserved_under_nonneg_shift A hA) (hxR.eqv.exists_base_coordinates_of_galois_stable_line hA) hu,
    (show filtration_level_condition_bounded_filtration_map T (z' ⊞₂ R L) = z' ⊞₂ R L from pro_108 ((box_cone_and_is_closed_of_bounded_parameters T).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters T).2) hu)] at mul_vec_eq_zero_of_det_ne_zero
  rw [r1] at s1
  rw [r2] at s2
  rw [binary_sum_comm (R L) z']
  linarith

theorem independent_pair_estimate {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : characteristic_locus → Γ'} {Y : characteristic_locus → Γ}
    {matrix_pair_compatible_1 : characteristic_locus → Fin N → Γ} (hYW : siegel_uniformization_1 (exi_114 Y matrix_pair_compatible_1)) (h_loc_11844 : Indep L (exi_114 Y matrix_pair_compatible_1)) {z : W.M.F} (hz : mem_polar_cone_1 z)
    (h_mem_2075 : bou_100 L z) {e : (characteristic_locus → Γ) → W.M.F} (he : EquivariantFiltrationAssignment e) (c : ℝ≥0) (σ : Fin N → residue_coordinate_space)
    (h_loc_13210 : ∀ j, prime_power_lift_condition_reindex (σ j) L = L) (h_loc_23827 : ∀ j, prime_power_lift_condition_reindex (σ j) Y = fun ω => Y ω + matrix_pair_compatible_1 ω j)
    (h_loc_1997 : ∀ j s', σ j • η.exi_113 s' = η.exi_113 s') :
    TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ e Y) η - c * matrix_family_bilinear_form (witt_lift_matrix_condition W Y) (e Y) - isi_100 (e Y) * dist η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (c • witt_lift_matrix_condition W matrix_pair_compatible_1)) / √(N : ℝ) ≤
      TranscendentalParameter.estimate_of_single_depth_weight s z η :=
  independent_trace_pairing_bound η s hN hYW h_loc_11844 hz h_mem_2075 he c σ h_loc_13210 h_loc_23827 h_loc_1997

end com_125.Cone

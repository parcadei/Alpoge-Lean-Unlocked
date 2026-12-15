module

public import P.ExistsUniformTraceBound_M97165
public import P.TransferPairSumEqCardSmul_M37220

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime]

section NormalizedActionData
theorem linear_independent_pair_of_kernel {d d' : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have e' := congrArg φ e
  simp [h, h'] at e'
  subst e'
  simp_all
theorem coordinate_projection_condition_2 (a : ℕ) : etale_chart_condition p (Finsupp.lapply a) := PrimeLinearIndependence_1.coordinate_projection_condition_2 a
variable {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
  (hγ' : measurable_bounded_on_fundamental_interval p γ') {d d' : finite_coordinate_space p} {φ φ' : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hφ' : etale_chart_condition p φ')
include hγ hγ' hφ hφ'
theorem filtration_estimate_of_indep (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.independence_condition k)
    (hk' : B.independence_condition k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by rw [e, map_zero])
  have o := B.adj_100 hγ' hφ' h₂
  have K := (weighted_matrix_closed_cone B.weight_integral_eq_double_sum o).cone
  have fintype_matrix_fiber : Mri_100.weighted_witt_matrix_condition (B.F γ' d') (B.H γ' φ') (B.F γ d) := (o.filtration_split_iff _).2 (by
    rw [B.bilinear_eq_zero_of_linear_independent hγ hγ' (linear_independent_pair_of_kernel hd h₃ h₂), B.pairing_zero_of_chart_vanishes hγ hγ' hφ' hd h₃, add_zero])
  have transfer_of_algebraic_independent_images := (hk.frame_vanishing_and_independence hγ').2.2 d' φ' hφ' h₂
  have h_loc_11404 := (hk'.frame_vanishing_and_independence hγ').2.2 d' φ' hφ' h₂
  rw [← o.independent_sum_assoc (K.box _ transfer_of_algebraic_independent_images _ fintype_matrix_fiber) h_loc_11404, binary_sum_comm (k ⊞₂ _) k', ← (B.adj_100 hγ hφ h₁).independent_sum_assoc
    ((hk'.frame_vanishing_and_independence hγ).2.2 d φ hφ h₁) ((hk.frame_vanishing_and_independence hγ).2.2 d φ hφ h₁), binary_sum_comm k' k,
    o.independent_sum_assoc (K.box _ transfer_of_algebraic_independent_images _ h_loc_11404) fintype_matrix_fiber]
theorem integral_sq_le_pairing (hδ : measurable_bounded_on_fundamental_interval p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0)
    (h₃ : φ' d = 0) (h₄ : φ' d' = 1) :
    ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ matrix_family_bilinear_form (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have ha := hγ.fg_adjoin_and_is_transcendence_basis hδ.1
  have hb := hγ'.fg_adjoin_and_is_transcendence_basis hδ.1
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have li := linear_independent_pair_of_kernel hd h₃ (show φ' d' ≠ 0 by simp [h₄])
  have h_loc_8641 := linear_independent_pair_of_kernel (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : ∀ α, etale_chart_condition p (![φ, φ' - φ] α) := fun α => by
    fin_cases α
    · exact hφ
    · refine ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d', ?_⟩
      filter_upwards [hφ.2, hφ'.2] with n e e'
      simp [e, e']
  obtain ⟨𝒦, flat, mem, -⟩ := B.exists_pairing_cone_of_dual_family ![d + d', d'] ![φ, φ' - φ] hψ fun α β => by
    fin_cases α <;> fin_cases β <;> simp [h₁, h₂, h₃, h₄]
  have m₀ : ∀ ε, measurable_bounded_on_fundamental_interval p ε → B.F ε (d + d') ∈ 𝒦 := fun ε hε => (mem ε 0 hε).1
  have m₁ : ∀ ε, measurable_bounded_on_fundamental_interval p ε → B.F ε d' ∈ 𝒦 := fun ε hε => (mem ε 1 hε).1
  have s : ∀ ε, δ ≤ ε → ε = δ + (ε - δ) := fun ε le => (add_tsub_cancel_of_le le).symm
  rw [s γ le, s γ' le']
  rw [B.configuration_add_eq_union hδ ha (show d' ≠ 0 from li.ne_zero 1),
    B.configuration_add_eq_union hδ hb (show d + d' ≠ 0 from h_loc_8641.ne_zero 1),
    FiniteAverages.partial_add_interchange flat (m₁ δ hδ) (m₁ _ ha) (m₀ δ hδ) (m₀ _ hb), binary_sum_comm (B.F δ d'),
    B.add_independent_shear_invariant hδ li]
  refine le_trans ?_ ((add_le_add (pairing_box_add_of_opposite _ _ _) (pairing_box_add_of_opposite _ _ _)).trans (pairing_box_add_of_opposite _ _ _))
  rw [B.bilinear_form_eq_integral_mul hδ hδ hd, B.bilinear_eq_zero_of_linear_independent hδ hδ li, B.bilinear_eq_zero_of_linear_independent hδ ha li, B.bilinear_eq_zero_of_linear_independent hδ hb h_loc_8641]
  simp
end NormalizedActionData

variable {W : prime_measure_space_2 p} {j : ℕ}
theorem reduce_lie_equation (m : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single m 1 := PrimeLinearIndependence_1.reduce_lie_equation m
theorem reduce_finsupp_mod_prime_add (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (a + b) = reduce_finsupp_mod_prime a + reduce_finsupp_mod_prime b := PrimeLinearIndependence_1.reduce_finsupp_mod_prime_add a b
theorem reduce_lie_equations_ne_zero (m : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j) ≠ 0 := PrimeMeasureIndependence.reduce_lie_equations_ne_zero m
theorem sequence_locus_even_coordinate_form : sequence_locus_condition fun m => even_coordinate_form (lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j) := fun _ _ _ i => uniformization_even_coordinates 1 i
theorem lie_equations_split_at_zero {m : ℕ} (hm : m ≠ 0) :
    ∃ g : fib_100 p j, exists_fraction_of_adjoin_eq g 0 = lie_preservation_equations 0 + lie_preservation_equations m ∧ exists_fraction_of_adjoin_eq g m = lie_preservation_equations m := by
  have e : (fun i => reduce_finsupp_mod_prime (![lie_preservation_equations 0 + lie_preservation_equations m, lie_preservation_equations m] i : weighted_polynomial_submodule_of_lattice_pairs p j)) =
      ![Finsupp.single 0 1 + Finsupp.single m 1, Finsupp.single m 1] := by
    funext i
    fin_cases i <;> simp [reduce_finsupp_mod_prime_add, reduce_lie_equation]
  obtain ⟨g, hg⟩ := linear_independent_of_local_matrix ![lie_preservation_equations 0 + lie_preservation_equations m, lie_preservation_equations m]
    (e ▸ linear_independent_pair_of_kernel (φ := Finsupp.lapply m - Finsupp.lapply 0)
      (fun h => by simpa [hm, hm.symm] using DFunLike.congr_fun h 0) (by simp [hm, hm.symm])
      (by simp [hm, hm.symm]))
    ⟨![0, m], fun a b e => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  exact ⟨g, hg 0, hg 1⟩
private theorem span_two_residue_generators (g : fib_100 p j) {m : ℕ} (g₀ : exists_fraction_of_adjoin_eq g 0 = lie_preservation_equations 0 + lie_preservation_equations m) (exists_congruent_lift_of_small_coordinates : exists_fraction_of_adjoin_eq g m = lie_preservation_equations m) :
    Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' ({0, m} : Finset ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq 1 '' ({0, m} : Finset ℕ)) := by
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton, g₀,
    exists_congruent_lift_of_small_coordinates, PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  refine Submodule.span_eq_span ?_ ?_ <;> rintro v (rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 1, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, -1, by simp⟩, ⟨0, 1, by simp⟩]
theorem reindexed_weighted_element_two_single (g : fib_100 p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    reindexed_weighted_element W even_embedding g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) ⊞₂ t • witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g b)) := by
  rw [reindexed_weighted_element, PrimeMeasureIndependence.sum_character_eq_pair hab, (even_embedding_coordinate_form g a).top, (even_embedding_coordinate_form g b).top]
  · simp [PrimeMeasureIndependence.radial_map_eq_smul, Finsupp.single_apply, hab, hab.symm]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (PrimeMeasureIndependence.radial_map_eq_smul _ _ 0).trans (MetricCone.nnreal_zero_smul _)
private theorem add_smul_eq_of_scale_le {K : Type} [Field K] {M : Fin_101.{0} K} {w a b : M.F} {c ϱ : ℝ≥0}
    (le : c ≤ ϱ) (e : c • w ⊞₂ c • a = c • w ⊞₂ c • b) : ϱ • w ⊞₂ c • a = ϱ • w ⊞₂ c • b := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le le
  have k : ∀ v, (c + δ) • w ⊞₂ c • v = (c • w ⊞₂ c • v) ⊞₂ δ • w := fun v => by
    rw [binary_sum_comm ((c + δ) • w), ← PrimeLocalAnalysis.add_smul_add_smul_same, binary_sum_comm (c • v)]
  rw [k, k, e]
variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j} {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l)
  (hG : Num_100 D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : ReductionCompatible W (j + 1)} (hx : O.Lift ϱ β x)
  {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem eqv_smul_valuation (c : ℝ≥0) : Eqv fun E : characteristic_locus → ZMod (p ^ (j + 1)) => c • witt_lift_matrix_condition W E :=
  valuation_assignment_equivariant.smul c
include h hG
theorem even_coordinate_valuation_condition (g : fib_100 p j) (i : ℕ) (c : ℝ≥0) :
    fiber_weight_condition_1 G g (Finsupp.single i c) (c • witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) :=
  ((PrimeLinearModel.even_coordinate_valuation_condition h hG g i).smul h hG c).congr h hG (congrArg _ (by simp))
include hx hm
theorem even_coordinate_average (hc : c ≠ 0) (le : c ≤ ϱ) :
    fiber_weight_condition_1 G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ))
      (local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations m))) := by
  obtain ⟨g, g₀, exists_congruent_lift_of_small_coordinates⟩ := lie_equations_split_at_zero (p := p) (j := j) hm
  have hu := (hx.lift_single_coordinate_1 h hG g m).box h hG (even_coordinate_valuation_condition h hG g 0 c)
  rw [exists_congruent_lift_of_small_coordinates, g₀, show even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j) = _ from form_add_period even_embedding _ _] at hu
  refine hu.congr h hG ?_
  have hb : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single m (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, m} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = m <;> simp_all [Finsupp.single_apply, eq_comm]
  have h_loc_1054 : ϱ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hc) le).ne'
  have key := fiber_weight_of_span_eq h hG g 1 _ _ (span_two_residue_generators g g₀ exists_congruent_lift_of_small_coordinates) c _ _ hb hb
  rw [reindexed_weighted_element_two_single g (Ne.symm hm) hc hc, reindexed_weighted_element_two_single 1 (Ne.symm hm) hc hc, g₀, exists_congruent_lift_of_small_coordinates, PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation,
    PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation] at key
  rw [reindexed_weighted_element_two_single g hm h_loc_1054 hc, reindexed_weighted_element_two_single 1 hm h_loc_1054 hc, g₀, exists_congruent_lift_of_small_coordinates, PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation, PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  exact add_smul_eq_of_scale_le le ((binary_sum_comm _ _).trans (key.trans (binary_sum_comm _ _)))
theorem coordinate_measure_sum_relation (le : c ≤ ϱ) : O.transfer_invariant_valuation_predicate (local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations m))) =
    ((ϱ • O.G' (lie_preservation_equations m) ⊞₂ c • O.G' (lie_preservation_equations 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.transfer_invariant_valuation_predicate (c • val_166 D η l j (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m))) := by
  obtain ⟨g, g₀, exists_congruent_lift_of_small_coordinates⟩ := lie_equations_split_at_zero (p := p) (j := j) hm
  have b₀ : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [g₀, reduce_finsupp_mod_prime_add, reduce_lie_equation, reduce_lie_equation]
  rw [← g₀, show local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations m)) = x (even_coordinate_form (lie_preservation_equations m)) ⊞₂ c • witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) by
    rw [local_differential_average, g₀, show even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j) = _ from form_add_period even_embedding _ _]]
  have hp := (show sequence_locus_condition fun l => even_coordinate_form (exists_fraction_of_adjoin_eq g l) from fun _ _ _ i => uniformization_even_coordinates g i).exi_114
    (a := 0) (b := m) hm.symm
  simp only [exists_congruent_lift_of_small_coordinates] at hp
  have h_loc_7679 : siegel_uniformization_1 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) := siegel_uniformization_fst_of_prod_1 hp
  have n₀ := PrimeLinearIndependence_1.reduce_fiber_coordinate_ne_zero g 0
  have fix := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0))).1
  have coefficient_hom := hx.lift_single_coordinate_1 h hG g m
  have i₁ := PrimeLinearModel.single_weight_up h hG g m
  rw [exists_congruent_lift_of_small_coordinates] at coefficient_hom i₁
  have h_loc_19442 : fiber_weight_condition_1 G g (Finsupp.single 0 (c : ℝ)) (c • reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g 0))) :=
    (((O.unit_lift h hG).lift_single_coordinate_1 h hG g 0).smul h hG c).congr h hG (congrArg _ (by simp))
  have A := (polar_cone_of_indep (indep_of_joint_uniformization hp) (((hG.filtration_assignment_equivariant h).preserved_under_nonneg_shift _ h_loc_7679).smul c)
    (((hG.invariant_valuation_filtration h).preserved_under_nonneg_shift _ h_loc_7679).smul c)
    (by rw [← smul_metric_cone_box, hG.measure_decomposition h h_loc_7679]; exact (mem_polar_cone_of_local h_loc_7679.1).smul c)
    (fix.smul c _ ((hG.filtration_assignment_equivariant h).eqv.exists_base_coordinates_of_galois_stable_line h_loc_7679)) (fix.smul c _ ((hG.invariant_valuation_filtration h).eqv.exists_base_coordinates_of_galois_stable_line h_loc_7679))
    (hx.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (uniformization_right hp)) (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) _).1.zero).2.2
  rw [box_zero_eq_top, box_zero_eq_top, ← smul_metric_cone_box, hG.measure_decomposition h h_loc_7679, binary_sum_comm (c • reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g 0))),
    binary_sum_comm (c • witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)))] at A
  have hV := fiber_reduction_congr h hG g 1 {0, m} {0, m} (span_two_residue_generators g g₀ exists_congruent_lift_of_small_coordinates)
  simp only [fiber_reduction_term, FiniteAverages.sum_pair_eq_binary_sum (Ne.symm hm), exists_congruent_lift_of_small_coordinates, PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation] at hV
  have h_loc_20987 := (O.transfer_add_1 h hG coefficient_hom.pow_mul_mem_of_span_mul_le h_loc_19442.pow_mul_mem_of_span_mul_le).trans (by
    rw [hx.transfer_even_coordinate_form h hG (reduce_lie_equations_ne_zero m), reduce_lie_equation,
      ((O.unit_lift h hG).smul h hG c).transfer_even_coordinate_form h hG n₀, mul_one,
      show c • (1 : ℝ → ℝ≥0) = fun _ => c from funext fun _ => by simp, b₀])
  have cone := O.Z.admissible_locus_structure.cone
  refine (congrArg O.transfer_invariant_valuation_predicate A.symm).trans ((O.T.transfer_dist_and_add_of_eventually_additive ?_).2.trans ?_)
  · filter_upwards [coefficient_hom.box h hG (even_coordinate_valuation_condition h hG g 0 c), coefficient_hom.box h hG h_loc_19442, PrimeLinearIndependence_1.even_coordinate_vanishes h hG g 0]
      with n e₁ e₂ e₃
    rw [A, e₁.2, ← e₂.2, matrix_family_bilinear_form_smul_right, e₃, mul_zero, add_zero]
  show O.transfer_invariant_valuation_predicate _ ⊞₂ O.transfer_invariant_valuation_predicate _ = _
  exact congrArg (· ⊞₂ _) (h_loc_20987.trans ((filtration_estimate_of_indep O.Z hx.frame_vanishing_and_independence (measurable_bounded_on_fundamental_interval.const c) (coordinate_projection_condition_2 m)
    (coordinate_projection_condition_2 0) (d := Finsupp.single m 1) (d' := Finsupp.single 0 1 + Finsupp.single m 1)
    (by simp) (by simp [hm]) (by simp [hm]) (cone.smul ϱ _ (O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero m)))
    (cone.smul c _ (O.image_condition_of_nonzero_reduction h hG n₀))).trans (congrArg (· ⊞₂ _)
    (add_smul_eq_of_scale_le (w := O.G' (lie_preservation_equations m)) (a := O.G' (exists_fraction_of_adjoin_eq g 0)) (b := O.G' (lie_preservation_equations 0))
      le ((smul_metric_cone_box c _ _).symm.trans ((congrArg (c • ·)
      ((O.transfer_add_1 h hG i₁.pow_mul_mem_of_span_mul_le (PrimeLinearModel.single_weight_up h hG g 0).pow_mul_mem_of_span_mul_le).symm.trans ((congrArg O.transfer_invariant_valuation_predicate
        ((binary_sum_comm _ _).trans (hV.trans (binary_sum_comm _ _)))).trans
        (O.transfer_add_1 h hG (PrimeLinearModel.single_weight_up h hG 1 m).pow_mul_mem_of_span_mul_le (PrimeLinearModel.single_weight_up h hG 1 0).pow_mul_mem_of_span_mul_le)))).trans
      (smul_metric_cone_box c _ _)))))))
omit hx hm in
theorem generator_size_sq (m : ℕ) : isi_100 (O.G' (lie_preservation_equations m)) ^ 2 = j * det_scaled_evaluations_eq_smul η := by
  rw [← pairing_self_eq_norm_sq]
  exact O.invariant_coordinate_pairing h hG 1 m
theorem eventually_plane_integral_estimate (le : c ≤ ϱ) :
    c * c * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
      matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations m))))
        (c • O.G' (lie_preservation_equations 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ := (measurable_bounded_on_fundamental_interval.const (p := p) c).min hx.frame_vanishing_and_independence.1
  have residue_constant_3 := (sequence_locus_even_coordinate_form (p := p) (j := j)).exi_114 hm.symm
  have h_loc_3728 : siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 (even_coordinate_form (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) (even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j))) := by
    rw [show even_coordinate_form (lie_preservation_equations 0 + lie_preservation_equations m : weighted_polynomial_submodule_of_lattice_pairs p j) = _ from form_add_period even_embedding _ _]
    exact uniformization_add_left residue_constant_3
  have h_le_391 := (O.exists_successor_lift h hG).equivariant_filtration_assignment_of_approx
  have definable_polynomial_system := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) _).1.smul c _ ((hG.invariant_valuation_filtration h).eqv.exists_base_coordinates_of_galois_stable_line (uniformization_right h_loc_3728))
  have k₀ := O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero 0)
  have cone := O.Z.admissible_locus_structure.cone
  have h_loc_19474 := pairing_box_add_of_opposite (O.G' (lie_preservation_equations 0)) (ϱ • O.G' (lie_preservation_equations m)) (c • O.G' (lie_preservation_equations 0))
  rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, generator_size_sq h hG] at h_loc_19474
  have coordinate_directional_data := pairing_box_add_of_opposite (O.G' (lie_preservation_equations 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [(k₀.frame_vanishing_and_independence hx.frame_vanishing_and_independence).1 _ (by simp), (k₀.frame_vanishing_and_independence (measurable_bounded_on_fundamental_interval.const c)).1 _ fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0] at coordinate_directional_data
  have inv_mem_and_exists_lift := mul_nonneg ϱ.coe_nonneg ((bilinear_form_eq_zero_of_indep (indep_of_joint_uniformization residue_constant_3) (h_le_391.preserved_under_nonneg_shift _ (siegel_uniformization_fst_of_prod_1 residue_constant_3))
    (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line (siegel_uniformization_fst_of_prod_1 residue_constant_3)) (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line (uniformization_right residue_constant_3))).ge.trans (O.bilinear_form_le_transfer_1 _ _))
  have scaled_degree_difference_correction := (bilinear_form_eq_zero_of_indep (indep_of_joint_uniformization h_loc_3728) (h_le_391.preserved_under_nonneg_shift _ (siegel_uniformization_fst_of_prod_1 h_loc_3728)) (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line (siegel_uniformization_fst_of_prod_1 h_loc_3728))
    definable_polynomial_system).ge.trans (O.bilinear_form_le_transfer_1 _ _)
  have h_mem_446 := ((cone.box _ (cone.smul ϱ _ (O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero m))) _
    (cone.smul c _ k₀)).frame_vanishing_and_independence hδ).1 (Finsupp.single 0 1) (by simp)
  rw [matrix_family_pairing_comm] at h_mem_446
  have hermitian_lie_basis_element := integral_sq_le_pairing O.Z hx.frame_vanishing_and_independence (measurable_bounded_on_fundamental_interval.const c) (coordinate_projection_condition_2 0) (coordinate_projection_condition_2 m) hδ
    inf_le_right inf_le_left (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp)
    (by simp [hm.symm]) (by simp [hm]) (by simp)
  have not_mem_of_residue_relations := O.localized_indicator_weight_sub_eq h hG hδ (definable_polynomial_system.mono (Z' := fin_110 (prime_measure_indices _ even_embedding _)) fun _ _ e =>
    depends_on_of_support_subset_range even_embedding (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩)
    (by simp : (Finsupp.single 0 1 : finite_coordinate_space p) ≠ 0)
  rw [coordinate_measure_sum_relation h hG hx hm le]
  refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
  rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ (O.G' _), matrix_family_pairing_comm _ (O.Z.F _ _), mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2) ?_ <;>
    refine le_trans ?_ ((add_le_add (pairing_box_add_of_opposite _ _ _) le_rfl).trans (pairing_box_add_of_opposite _ _ _)) <;> linarith
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages

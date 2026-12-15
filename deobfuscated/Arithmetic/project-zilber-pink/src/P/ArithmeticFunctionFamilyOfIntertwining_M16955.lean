module

public import P.ExistsBaseCoordinatesOfGaloisStableLin_M73559
import P.ExistsAuxiliaryOfOrbitApproximation_M04207
import P.PrimeSubmoduleFg_M06831
import P.MixedMonomialReconstruction_M43550
import P.MapPreservesBilinearForm_M69934
import P.InfStepLeSumStep_M77897

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}

private theorem step_cell_compatible {Ω L : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] (C : Fin_102 Ω L)
    {x x' : Mri_100 L} (o : Mri_100.compatible_ring_filtrations x x') (h : ∀ F, MeasurableSet F → Mri_100.filtration_pair_compatible_1 x x' (C.cell F))
    (c : ℝ) : C.filtration_pair_compatible_1 (x.step c) := by
  have k : ∀ f : Lp ℝ 2 C.ν, matrix_family_bilinear_form x (C.norm_kronecker_eq_mul f) + matrix_family_bilinear_form x' (C.norm_kronecker_eq_mul f) = 0 := fun f => by
    rw [matrix_family_pairing_comm x, matrix_family_pairing_comm x']
    exact (o.filtration_split_iff _).1 fun a =>
      h _ ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici)
  refine (C.com_101 _).2 fun f => ((C.compatible_pair_neg f).filtration_split_iff x).2 ?_ c
  linarith [k f, k (-f), (C.compatible_pair_neg f).bilinear_le_adjoint_transform x, (C.compatible_pair_neg f).bilinear_le_adjoint_transform x']
namespace ModularDivisibilityData
open PrimePowerMeasureBounds
variable (d : ModularDivisibilityData ζ κ j E)

private theorem zeta_mixed_monomial_false (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) i)) = ζ E (mixed_monomial_reconstruction n (β, false) i) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [mixed_monomial_zero, zeta_zero h d.eventually_norm_sub_fderiv_le_second_variable, homogeneous_gluing_base_change, Nat.sub_zero, ← Nat.cast_pow, ZMod.natCast_self, zero_smul,
      Submodule.span_zero_singleton, (d.b.X β).exists_bihomogeneous_coordinates.bot]
    exact Fin_101.cone_map_zero _ _
  · have := d.b.residue_index_condition β 0 ⟨i, (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)⟩
      (Nat.le_of_succ_le_succ hi)
    simp only [dist_le_of_rare_residue_error, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at this
    exact this.trans (zeta_mixed_monomial_succ h d.eventually_norm_sub_fderiv_le_second_variable (β, false) ⟨i, _⟩).symm
private theorem zeta_mixed_monomial_succ_1 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 1) (i + 1))) = ζ E (mixed_monomial_reconstruction n (β, true) (i + 1)) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  exact (d.b.rational_field_element β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (zeta_mixed_monomial_succ h d.eventually_norm_sub_fderiv_le_second_variable (β, true) ⟨i, _⟩).symm
private theorem ranked_value_apply (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.ranked_value_space_of_polynomial_relations β z).up = induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 0 + z • lie_preservation_equations 1) (j β + 1))) :=
  congrArg (induced_element_map (d.b.eta_100 β)) ((d.b.X β).base_change_linear_combination z)
private theorem ranked_value_zero (β : σ) :
    (d.ranked_value_space_of_polynomial_relations β 0).up = induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (j β + 1))) := by
  rw [ranked_value_apply, zero_smul, add_zero]
private def arithmetic_function_family_of_intertwining : σ × Bool → Sig_100 W.M
  | (β, false) => d.ranked_value_space_of_polynomial_relations β 0
  | (β, true) => d.exists_conjugate_stabilizer β

private def ChainMatrixConditions : Fin_102 (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.exi_108 (flat σ) (flat σ).measurable

private theorem exists_ltwo_coordinate : ∃ f : σ × Bool → Lp ℝ 2 d.ChainMatrixConditions.ν,
    (∀ q, f q =ᵐ[d.ChainMatrixConditions.ν] fun x => x q) ∧ ∀ q, d.ChainMatrixConditions.norm_kronecker_eq_mul (f q) = ζ E (mixed_monomial_reconstruction n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.ChainMatrixConditions.cell {x | a ≤ x q} = (ζ E (mixed_monomial_reconstruction n q (j q.1 + 1))).step a := by
    rintro ⟨β, _ | _⟩ a
    · rw [← d.zeta_mixed_monomial_false β le_rfl, ← d.ranked_value_zero]
      exact d.cone_condition.tail_cell_eq_step β a
    · rw [← d.zeta_mixed_monomial_succ_1 β le_rfl]
      exact d.cone_condition.cell_upper_tail_eq_step β a
  have mem : ∀ q, MemLp (fun x : σ × Bool → ℝ => x q) 2 d.ChainMatrixConditions.ν := fun q =>
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply q).aemeasurable).1
      ((Mri_100.mee_100 _ fun a =>
        (map_measureReal_apply (measurable_pi_apply q) measurableSet_Ici).trans
        ((d.ChainMatrixConditions.val_cell _ (measurable_pi_apply q measurableSet_Ici)).symm.trans
          (congrArg val (cells q a)))) ▸ Mri_100.mem_lp_two_id _)
  exact ⟨fun q => (mem q).toLp _, fun q => (mem q).coeFn_toLp, fun q => Mri_100.ext (funext fun a =>
    (d.ChainMatrixConditions.coordinate_relation_bound _ (measurable_pi_apply q) (mem q).coeFn_toLp a).trans (cells q a))⟩
include d in
private theorem weighted_zeta_sum (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    RelatedMatrixImages (b • ζ E w ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun q => a q • ζ E (mixed_monomial_reconstruction n q (j q.1 + 1))) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  simpa [h.add _ _ _ d.eventually_norm_sub_fderiv_le_second_variable, h.smul _ _ _ d.eventually_norm_sub_fderiv_le_second_variable, zeta_finset_sum h d.eventually_norm_sub_fderiv_le_second_variable] using
    d.ex.normal E (b • w + ∑ q, a q • mixed_monomial_reconstruction n q (j q.1 + 1)) d.eventually_norm_sub_fderiv_le_second_variable
include d in
private theorem mixed_monomial_pairing_diagonal (q q' : σ × Bool) :
    matrix_family_bilinear_form (ζ E (mixed_monomial_reconstruction n q (j q.1 + 1))) (ζ E (mixed_monomial_reconstruction n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [mixed_monomial_pairing h d.eventually_norm_sub_fderiv_le_second_variable q q' (d.lt q.1) (d.lt q'.1)]
  split_ifs with e <;> simp [e]
private theorem chain_measure_eq_pi_gaussian :
    d.ChainMatrixConditions.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, hx⟩ := d.exists_ltwo_coordinate
  rw [related_images_weighted_sum d.ChainMatrixConditions hf hx (fun a => by simpa using d.weighted_zeta_sum 0 a 0)
    fun q q' e => by rw [d.mixed_monomial_pairing_diagonal, if_neg e]]
  simp only [← pairing_self_eq_norm_sq, d.mixed_monomial_pairing_diagonal, if_true]
theorem exists_computable_theta_level : d.C.ν = admissible_polynomial_family_estimate j κ := by
  rw [← (flat σ).map_symm_map (μ := admissible_polynomial_family_estimate j κ), map_flat_eq_gaussian_product, ← d.chain_measure_eq_pi_gaussian]
  exact (flat σ).map_symm_map.symm
theorem step_split_measurable_cell (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (analytic_relation_fraction ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (analytic_relation_fraction ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (elliptic_quotient_parameter ⁻¹' F) ⊔
        (analytic_relation_fraction ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (elliptic_quotient_parameter ⁻¹' F)ᶜ := by
  rw [d.fraction_single_eval]
  exact step_cell_compatible (d.C.exi_108 elliptic_quotient_parameter measurable_quotient_parameter) (d.ranked_value_space_of_polynomial_relations β _).adj_100
    (fun _ => d.filtration_compatible_cell β _) c F hF
def germ_hom (β : σ) : W.M.F :=
  induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (j β)) ⊞₂ (d.b.X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 1) 1))
private theorem coordinate_zeta_eq (β : σ) : d.germ_hom β = induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ (residue_weight_bounds p (j β))) := by
  rw [germ_hom, residue_weight_fixed (d.b.X β).exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses]
theorem scaled_det_eq_of_mem_span (β : σ) : (d.ranked_value_space_of_polynomial_relations β 0).up ⊞₂ (d.ranked_value_space_of_polynomial_relations β (p ^ j β)).up = d.germ_hom β ⊞₂ (d.ranked_value_space_of_polynomial_relations β 0).up := by
  rw [ranked_value_zero, ranked_value_apply, coordinate_zeta_eq, ← Fin_101.map_binary_sum, ← Fin_101.map_binary_sum, residue_weight_sup_formula (d.b.X β).exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses]
private theorem coordinate_zeta_pairing (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    Mri_100.weighted_witt_matrix_condition (induced_element_map (d.b.eta_100 β') ((d.b.X β').ζ (homogeneous_gluing_base_change (lie_preservation_equations l) (j β' + 1))))
      (induced_element_map (d.b.eta_100 β') ((d.b.X β').ζ (hyp 1 l))) (d.germ_hom β) := by
  have exists_bihomogeneous_coordinates := (d.b.X β').exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses
  have o : Mri_100.compatible_ring_filtrations ((d.b.X β').ζ (homogeneous_gluing_base_change (lie_preservation_equations l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    gluing_at_succ (p := p) (lie_preservation_equations l) ▸ (exists_bihomogeneous_coordinates.zeta_hyperplane_family 1).adj_100 l
  rw [coordinate_zeta_eq]
  rcases eq_or_ne β β' with rfl | ne
  · exact Fin_101.map_weighted_matrix_condition _ _ o (residue_weight_hyp_comparison exists_bihomogeneous_coordinates hl)
  · refine ((Fin_101.compatible_pair_map_iff _ _ o).filtration_split_iff _).2 ?_
    rw [d.b.ske_100 β β' _ _ ne (.inl prime_submodule_fg) (.inl (homogeneous_base_change_fg _ _)),
      d.b.ske_100 β β' _ _ ne (.inl prime_submodule_fg) (.inr (hyp_satisfies_condition _ _)), add_zero]
theorem filtration_pair_step (β : σ) (a : ℝ) : d.C.filtration_pair_compatible_1 ((d.germ_hom β).step a) :=
  d.cone_condition.the_104 _ fun β' =>
    ⟨by rw [Sig_100.filtration_pair_compatible_1, ranked_value_zero]; exact d.coordinate_zeta_pairing β β' (.inl rfl) a,
      d.coordinate_zeta_pairing β β' (.inr rfl) a⟩
private def paired_coordinate_weight_sum (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  mixed_monomial_reconstruction n (β, false) (j β) + mixed_monomial_reconstruction n (β, true) 1 + mixed_monomial_reconstruction n (β, false) (j β + 1)

private theorem prime_sum_eq_zeta (β : σ) : d.germ_hom β ⊞₂ (d.ranked_value_space_of_polynomial_relations β 0).up = ζ E (paired_coordinate_weight_sum n j β) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [paired_coordinate_weight_sum, h.add _ _ _ d.eventually_norm_sub_fderiv_le_second_variable, h.add _ _ _ d.eventually_norm_sub_fderiv_le_second_variable, ← d.zeta_mixed_monomial_false β (Nat.le_succ _),
    ← d.zeta_mixed_monomial_false β le_rfl, ← d.zeta_mixed_monomial_succ_1 β (Nat.zero_le _), germ_hom, d.ranked_value_zero]
  exact congrArg (· ⊞₂ _) (Fin_101.map_binary_sum _ _ _ _)
private theorem weighted_matrix_condition_add_2 (β : σ) (a : ℝ) : d.ChainMatrixConditions.filtration_pair_compatible_1 ((ζ E (paired_coordinate_weight_sum n j β)).step a) :=
    fun F hF => by
  refine ((d.C.com_101 _).2 fun f => ?_) _ ((flat σ).measurable hF)
  rw [← d.prime_sum_eq_zeta]
  refine (d.C.compatible_pair_neg f).weighted_matrix_condition_add_2 (fun b => (d.C.com_101 _).1 (d.filtration_pair_step β b) f)
    (fun b => ?_) a
  rw [← d.cone_condition.tail_cell_eq_step]
  exact (d.C.com_101 _).1
    (d.C.cell_compatible_of_measurable (measurableSet_le measurable_const (by fun_prop))) f
private def signed_coordinate_weight (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem weighted_pair_sum_1 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, signed_coordinate_weight j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp [signed_coordinate_weight, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  field_simp
  ring
include d in
private theorem relation_weight_formula (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    matrix_family_bilinear_form (ζ E (mixed_monomial_reconstruction n q i)) (ζ E (paired_coordinate_weight_sum n j β)) = (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
      (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [paired_coordinate_weight_sum, matrix_pairing_add_right h d.eventually_norm_sub_fderiv_le_second_variable, matrix_pairing_add_right h d.eventually_norm_sub_fderiv_le_second_variable, mixed_monomial_pairing h d.eventually_norm_sub_fderiv_le_second_variable _ _ hi this.le,
    mixed_monomial_pairing h d.eventually_norm_sub_fderiv_le_second_variable _ _ hi (by omega), mixed_monomial_pairing h d.eventually_norm_sub_fderiv_le_second_variable _ _ hi this]
include d in
private theorem zeta_coordinate_pairing (β : σ) (q : σ × Bool) :
    matrix_family_bilinear_form (ζ E (mixed_monomial_reconstruction n q (j q.1 + 1))) (ζ E (paired_coordinate_weight_sum n j β)) = signed_coordinate_weight j β q * ((j q.1 + 1) * κ) := by
  rw [d.relation_weight_formula β q (d.lt q.1)]
  rcases q with ⟨β', _ | _⟩ <;> by_cases e : β' = β
  all_goals first | (subst e; simp [signed_coordinate_weight] <;> field_simp <;> ring) | simp [signed_coordinate_weight, e, Pi.single_apply]
include d in
private theorem zeta_norm_sq (β : σ) : isi_100 (ζ E (paired_coordinate_weight_sum n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [← pairing_self_eq_norm_sq]
  nth_rw 2 [paired_coordinate_weight_sum]
  rw [matrix_pairing_add_right h d.eventually_norm_sub_fderiv_le_second_variable, matrix_pairing_add_right h d.eventually_norm_sub_fderiv_le_second_variable, matrix_family_pairing_comm, d.relation_weight_formula β _ this.le, matrix_family_pairing_comm,
    d.relation_weight_formula β _ (by omega), matrix_family_pairing_comm, d.relation_weight_formula β _ this]
  simp
  ring
private theorem sum_sq_weight_mul_depth (β : σ) :
    ∑ q, signed_coordinate_weight j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  rw [Fintype.sum_eq_add (β, false) (β, true) (by simp) fun q hq => by
    simp [signed_coordinate_weight, Pi.single_apply, hq.1, hq.2]]
  simp [signed_coordinate_weight]
  field_simp
  ring
theorem bounded_multiplier_of_cell_bounds (β : σ) (A : Set (Ari_100 σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    eta_100 (d.C.cell A ⊓ (analytic_relation_fraction ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  have hκ := d.ex.pos
  have hj : (j β : ℝ) / (j β + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  obtain ⟨f, hf, hx⟩ := d.exists_ltwo_coordinate
  obtain ⟨μ, _, fst, h_measurable_19, law⟩ := coordinate_filtration_compatibility d.ChainMatrixConditions hf hx (d.weighted_matrix_condition_add_2 β) (d.weighted_zeta_sum _)
  have hA' := (flat σ).symm.measurable hA
  have pre : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have key := linear_combination_measure_bound μ (v := fun q => (j q.1 + 1) * κ) (r := signed_coordinate_weight j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [sum_sq_weight_mul_depth]; exact sub_le_self _ (by positivity)) (by positivity)
    (by rw [sum_sq_weight_mul_depth]; nlinarith [mul_le_mul_of_nonneg_left hj hκ.le]) (fun c b => by
      rw [law, d.zeta_norm_sq]
      congr 2
      simp [d.mixed_monomial_pairing_diagonal, d.zeta_coordinate_pairing, mul_ite, _root_.sq]) hA' hs (a := a + a')
    fun q hq => by rw [weighted_pair_sum_1]; exact (h _ hq).2
  rw [← Fin_101.val_eq_ratio_multiplier]
  refine le_trans (Mri_100.val_mono (le_inf (inf_le_left.trans (congrArg d.C.cell pre).ge) ?_))
    ((h_measurable_19 _ _ hA').symm.le.trans (key.trans_eq ?_))
  · rw [d.fraction_single_eval, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, ← d.prime_sum_eq_zeta, ← d.scaled_det_eq_of_mem_span]
    refine le_trans (inf_le_inf_right _ ?_) (Mri_100.inf_step_le_sum_step_1 _ _ a a')
    rw [← d.cone_condition.tail_cell_eq_step]
    exact d.C.cell_mono_of_ae_le hA (measurableSet_le measurable_const (by fun_prop))
      (ae_of_all _ fun ω hω => (h ω hω).1)
  · rw [fst, show 2 * (2 * κ) = 4 * κ by ring]
    exact congrArg _ ((map_measureReal_apply (flat σ).measurable hA').trans (congrArg _ pre))
def exists_iterate_stable_prime_subset : TranslatedThresholdFamily p W.M j κ where
  C := d.C
  law := d.exists_computable_theta_level
  Y z s t := (analytic_relation_fraction ζ j E z s t).step
  value_zero_eq_one := d.step_eq_superlevel_cell
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.exists_base_coordinates_of_galois_stable_line z h)
  move := d.move
  step_split_measurable_cell := d.step_split_measurable_cell
  meet := d.bounded_multiplier_of_cell_bounds
end ModularDivisibilityData

end Ari_102.Pri_101.prime_power_bound_condition

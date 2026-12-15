import P.MeasureBoundOfPrimeDecomposition_M57609
import P.ArithmeticFunctionFamilyOfIntertwining_M16955
import P.ExistsAuxiliaryOfOrbitApproximation_M04207
import P.PrimeSubmoduleFg_M06831
import P.MixedMonomialReconstruction_M43550
import P.MapPreservesBilinearForm_M69934
import P.InfStepLeSumStep_M77897

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101 Ari_102.int_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis Ari_102.Pri_101
open Ari_102.Pri_101.prime_power_bound_condition
open Ari_102.Pri_101.prime_power_bound_condition.PrimePowerMeasureBounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}

section arithmetic_chart_valuation_condition
variable (d : ModularDivisibilityData ζ κ j E)

private theorem mixed_monomial_eval_false (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) i)) = ζ E (mixed_monomial_reconstruction n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [gluing_base_change_zero, (d.b.X β).exists_bihomogeneous_coordinates.bot, mixed_monomial_zero, zeta_zero h d.eventually_norm_sub_fderiv_le_second_variable, induced_element_map, Fin_101.cone_map_zero]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [zeta_mixed_monomial_succ h d.eventually_norm_sub_fderiv_le_second_variable _ ⟨i, lt⟩, dist_le_of_rare_residue_error] using
      d.b.residue_index_condition β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem zeta_reconstruction_true (β : σ) {i : ℕ} (hi : i ≤ j β) :
    induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 1) (i + 1))) = ζ E (mixed_monomial_reconstruction n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.rational_field_element β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (zeta_mixed_monomial_succ h d.eventually_norm_sub_fderiv_le_second_variable (β, true) ⟨i, _⟩).symm

private theorem ranked_residue_coordinate (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.ranked_value_space_of_polynomial_relations β z).up = induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 0 + z • lie_preservation_equations 1) (j β + 1))) :=
  congrArg (induced_element_map (d.b.eta_100 β)) ((d.b.X β).base_change_linear_combination z)

private theorem zeta_base_change_false (β : σ) :
    (d.ranked_value_space_of_polynomial_relations β 0).up = induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (j β + 1))) := by
  rw [ranked_residue_coordinate, _root_.zero_smul, add_zero]

private def signed_level_set_of_bool : σ × Bool → Ari_102.Pri_101.Sig_100 W.M
  | (β, false) => d.ranked_value_space_of_polynomial_relations β 0
  | (β, true) => d.exists_conjugate_stabilizer β

private theorem reconstruction_degree_bound : ∀ q, (signed_level_set_of_bool d q).up = ζ E (mixed_monomial_reconstruction n q (j q.1 + 1))
  | (β, false) => (zeta_base_change_false d β).trans (mixed_monomial_eval_false d β le_rfl)
  | (β, true) => zeta_reconstruction_true d β le_rfl

private def paired_cell_measure : Fin_102 (σ × Bool → ℝ) (W.M.Sub Unit) :=
  d.C.exi_108 (flat σ) (flat σ).measurable

private theorem zeta_reconstruction_pair : ∃ f : σ × Bool → Lp ℝ 2 (paired_cell_measure d).ν,
    (∀ q, f q =ᵐ[(paired_cell_measure d).ν] fun x => x q) ∧
      ∀ q, (paired_cell_measure d).norm_kronecker_eq_mul (f q) = ζ E (mixed_monomial_reconstruction n q (j q.1 + 1)) := by
  have cells : ∀ q a, (paired_cell_measure d).cell {x | a ≤ x q} = (signed_level_set_of_bool d q).up.step a ∧
      (paired_cell_measure d).cell {x | a ≤ -x q} = (signed_level_set_of_bool d q).exi_145.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.cone_condition.tail_cell_eq_step β a, d.cone_condition.cell_neg_ge_eq_step β a⟩
    · exact ⟨d.cone_condition.cell_upper_tail_eq_step β a, d.cone_condition.cell_neg_coord_eq_step β a⟩
  choose f hf norm_kronecker_eq_mul _ using Mri_100.exists_ltwo_coordinate (paired_cell_measure d) cells
  exact ⟨f, hf, fun q => (norm_kronecker_eq_mul q).trans (reconstruction_degree_bound d q)⟩

include d in
private theorem related_images_mixed_monomial_sum (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    RelatedMatrixImages (b • ζ E w ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun q => a q • ζ E (mixed_monomial_reconstruction n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.eventually_norm_sub_fderiv_le_second_variable, ← zeta_finset_sum h d.eventually_norm_sub_fderiv_le_second_variable, ← h.add E _ _ d.eventually_norm_sub_fderiv_le_second_variable]
  exact d.ex.normal E _ d.eventually_norm_sub_fderiv_le_second_variable

include d in
private theorem mixed_monomial_pairing_1 (q q' : σ × Bool) :
    matrix_family_bilinear_form (ζ E (mixed_monomial_reconstruction n q (j q.1 + 1))) (ζ E (mixed_monomial_reconstruction n q' (j q'.1 + 1))) =
      if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [mixed_monomial_pairing h d.eventually_norm_sub_fderiv_le_second_variable _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private def binary_coordinate_weight (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  mixed_monomial_reconstruction n (β, false) (j β) + mixed_monomial_reconstruction n (β, true) 1 + mixed_monomial_reconstruction n (β, false) (j β + 1)

private theorem prime_sum_eq_zeta (β : σ) : d.germ_hom β ⊞₂ (d.ranked_value_space_of_polynomial_relations β 0).up = ζ E (binary_coordinate_weight n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [ModularDivisibilityData.germ_hom, induced_element_map, Fin_101.map_binary_sum, binary_coordinate_weight, h.add E _ _ d.eventually_norm_sub_fderiv_le_second_variable, h.add E _ _ d.eventually_norm_sub_fderiv_le_second_variable,
    ← mixed_monomial_eval_false d β (j β).le_succ, ← zeta_reconstruction_true d β (Nat.zero_le _),
    ← mixed_monomial_eval_false d β le_rfl, zeta_base_change_false]

private theorem weighted_matrix_condition_add_2 (β : σ) (a : ℝ) :
    (paired_cell_measure d).filtration_pair_compatible_1 ((ζ E (binary_coordinate_weight n j β)).step a) := fun F hF => by
  obtain ⟨f, -, norm_kronecker_eq_mul⟩ := zeta_reconstruction_pair d
  rw [← prime_sum_eq_zeta d, show (d.ranked_value_space_of_polynomial_relations β 0).up = _ from reconstruction_degree_bound d (β, false), ← norm_kronecker_eq_mul]
  exact ((paired_cell_measure d).compatible_filtration_add (fun b G hG => d.filtration_pair_step β b _ ((flat σ).measurable hG)) _
    0).2 a F hF

private def signed_index_vector (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem weighted_pair_sum (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, signed_index_vector j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [signed_index_vector, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem mixed_monomial_pairing_formula (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    matrix_family_bilinear_form (ζ E (mixed_monomial_reconstruction n q i)) (ζ E (binary_coordinate_weight n j β)) =
      (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
        (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
        if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [binary_coordinate_weight, matrix_pairing_add_right h d.eventually_norm_sub_fderiv_le_second_variable, matrix_pairing_add_right h d.eventually_norm_sub_fderiv_le_second_variable, mixed_monomial_pairing h d.eventually_norm_sub_fderiv_le_second_variable _ _ hi (d.lt β).le,
    mixed_monomial_pairing h d.eventually_norm_sub_fderiv_le_second_variable _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), mixed_monomial_pairing h d.eventually_norm_sub_fderiv_le_second_variable _ _ hi (d.lt β)]

include d in
private theorem mixed_monomial_pairing_expansion (β : σ) (q : σ × Bool) :
    matrix_family_bilinear_form (ζ E (mixed_monomial_reconstruction n q (j q.1 + 1))) (ζ E (binary_coordinate_weight n j β)) =
      signed_index_vector j β q * ((j q.1 + 1) * κ) := by
  rw [mixed_monomial_pairing_formula d β q (d.lt _), signed_index_vector, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem mixed_vector_norm_sq (β : σ) : isi_100 (ζ E (binary_coordinate_weight n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← pairing_self_eq_norm_sq]
  nth_rw 2 [binary_coordinate_weight]
  rw [matrix_pairing_add_right h d.eventually_norm_sub_fderiv_le_second_variable, matrix_pairing_add_right h d.eventually_norm_sub_fderiv_le_second_variable]
  simp only [matrix_family_pairing_comm (ζ E (binary_coordinate_weight n j β))]
  rw [mixed_monomial_pairing_formula d β _ (d.lt β).le, mixed_monomial_pairing_formula d β _ ((Nat.zero_le _).trans_lt (d.lt β)),
    mixed_monomial_pairing_formula d β _ (d.lt β)]
  simp
  ring

private theorem weighted_pair_square_sum (β : σ) :
    ∑ q, signed_index_vector j β q ^ 2 * ((j q.1 + 1) * κ) =
      (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, weighted_pair_sum]
  simp [signed_index_vector]
  field_simp
  ring

private theorem compatible_on_indexed_subobject (β : σ) (c : ℝ) :
    d.C.filtration_pair_compatible_1 ((d.germ_hom β ⊞₂ (d.ranked_value_space_of_polynomial_relations β 0).up).step c) := fun F hF => by
  have h := weighted_matrix_condition_add_2 d β c ((flat σ).symm ⁻¹' F) ((flat σ).symm.measurable hF)
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' F) = F := by ext; simp
  change _ = _ ⊓ d.C.cell (flat σ ⁻¹' _) ⊔ _ ⊓ d.C.cell (flat σ ⁻¹' _ᶜ) at h
  rwa [Set.preimage_compl, back, ← prime_sum_eq_zeta d] at h

private theorem cell_inf_step_add (β : σ) (c c' : ℝ) :
    d.C.cell {ω | c ≤ (ω β).1} ⊓ (analytic_relation_fraction ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c' ≤
      (d.germ_hom β ⊞₂ (d.ranked_value_space_of_polynomial_relations β 0).up).step (c + c') := by
  rw [d.fraction_single_eval, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, d.cone_condition.tail_cell_eq_step, ← d.scaled_det_eq_of_mem_span]
  exact Mri_100.inf_step_le_sum_step_1 _ _ c c'

private theorem lintegral_weighted_measure_le (β : σ) (A : Set (Ari_100 σ)) (c s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) :
    eta_100 (d.C.cell A ⊓ (d.germ_hom β ⊞₂ (d.ranked_value_space_of_polynomial_relations β 0).up).step c) ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, norm_kronecker_eq_mul⟩ := zeta_reconstruction_pair d
  obtain ⟨μ, _, fst, h_measurable_19, law⟩ :=
    coordinate_filtration_compatibility (paired_cell_measure d) hf norm_kronecker_eq_mul (weighted_matrix_condition_add_2 d β) (related_images_mixed_monomial_sum d _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have exists_valuation_extension_adjoin : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have tail := linear_combination_measure_bound μ (v := fun q => (j q.1 + 1) * κ) (r := signed_index_vector j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [weighted_pair_square_sum]; nlinarith [exists_valuation_extension_adjoin.1]) (by positivity)
    (by rw [weighted_pair_square_sum]; nlinarith [exists_valuation_extension_adjoin.2])
    (fun c b => by simpa only [mixed_monomial_pairing_1 d, mixed_monomial_pairing_expansion d, mixed_vector_norm_sq d, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two] using law c b)
    hA' hs (a := c) fun x hx => by rw [weighted_pair_sum]; exact h _ hx
  rw [h_measurable_19 _ _ hA', fst, show (paired_cell_measure d).ν = d.C.ν.map (flat σ) from rfl,
    map_measureReal_apply (flat σ).measurable hA',
    show (paired_cell_measure d).cell _ = d.C.cell (flat σ ⁻¹' _) from rfl,
    back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [prime_sum_eq_zeta d]
  exact tail

end arithmetic_chart_valuation_condition

theorem exists_iterate_stable_prime_subset_1 : exists_compatible_threshold_extension := fun _ _ _ _ _ _ _ _ _ _ _ _ d =>
  ⟨{ d.exists_iterate_stable_prime_subset with
    Ξ := fun β c => (d.germ_hom β ⊞₂ (d.ranked_value_space_of_polynomial_relations β 0).up).step c
    the_104 := compatible_on_indexed_subobject d
    inf_le := cell_inf_step_add d
    tail := fun β A c s hA hs h => lintegral_weighted_measure_le d β A c s hA hs h }, rfl⟩

end w_arith.PrimeSumEstimates

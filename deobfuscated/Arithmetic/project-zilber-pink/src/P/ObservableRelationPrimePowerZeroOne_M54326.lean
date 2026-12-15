module
public import P.LocalMeanSquareBound_M94726
public import P.CompareLocalMeasureProfiles_M31024
public import P.FiniteCoordinateProjectionDependsOn_M61418
public import P.TwoPointTestFunction_M37203
public import P.InvariantFormMemBoundedCone_M35367

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeBilinearForms
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : characteristic_locus → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem nonnegative_family_bound_sub (ha : nonnegative_function_family_bound n a) (θ : ℝ≥0) : nonnegative_function_family_bound n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, house_zero_2⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hmono m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [house_zero_2 m hm']

omit [Fact p.Prime] in
theorem profile_transform_sub_const (γ : ℝ → ℝ≥0) (θ : ℝ≥0) :
    com_125.mat_100 p (fun μ => γ μ - θ) = fun μ => com_125.mat_100 p γ μ - θ := by
  funext μ
  by_cases h : μ ∈ ima_100 p <;> simp [com_125.mat_100, Set.indicator, h]

theorem measurable_bounded_of_family_bound (ha : nonnegative_function_family_bound n a) (i : ℕ) : measurable_bounded_on_fundamental_interval p (com_125.mat_100 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem exists_uniform_witt_bound_1 {Γ : Type} {Z : characteristic_locus → Γ} {x y : W.M.F} (hx : bou_100 Z x) (hy : bou_100 Z y) : bou_100 Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_box_add, hx g hg, hy g hg]

omit [W.IsDense] in
theorem bilinear_form_zero_left (x : W.M.F) : matrix_family_bilinear_form (0 : W.M.F) x = 0 := by
  simp [matrix_family_bilinear_form, isi_100, dist_comm]


theorem observable_relation_prime_power_zero_one {j : ℕ} : observable_relation (PrimeIndexedMeasures.prime_power_residue_family p j 0) (PrimeIndexedMeasures.relation_term_family p j 0 1) := fun _ _ h => congrArg Prod.fst h

theorem coordinate_pair_relation {j : ℕ} : observable_relation (PrimeIndexedMeasures.prime_power_residue_family p j 1) (PrimeIndexedMeasures.relation_term_family p j 0 1) := fun _ _ h => congrArg Prod.snd h

theorem residue_filtration_step {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound (j + 1) a) (hc : nonnegative_function_family_bound (j + 1) c) :
    PrimeLocalAnalysis.SquareCornerBounds (PrimeIndexedMeasures.prime_coordinate W j)
      (sum_filtration_increments S (j + 1) a (PrimeIndexedMeasures.prime_power_residue_family p j 0) ⊞₂ sum_filtration_increments S (j + 1) c (PrimeIndexedMeasures.prime_power_residue_family p j 1))
      (residue_profile_mem D (j + 1) (fun i => com_125.mat_100 p (a i)) (PrimeIndexedMeasures.prime_power_residue_family p j 0) ⊞₂
        residue_profile_mem D (j + 1) (fun i => com_125.mat_100 p (c i)) (PrimeIndexedMeasures.prime_power_residue_family p j 1)) := by
  have symmetric_shear_conjugation := PrimeIndexedMeasures.prime_power_residues_general_position (p := p) (j := j) 0
  have g1 := PrimeIndexedMeasures.prime_power_residues_general_position (p := p) (j := j) 1
  have ad_mul_vec_mem : PrimeIndexedMeasures.GeneralPosition_1 (PrimeIndexedMeasures.prime_index_block p j 0 1) (PrimeIndexedMeasures.relation_term_family p j 0 1) := PrimeIndexedMeasures.general_position_of_ne_1 (by norm_num)
  have hd : Disjoint ({PrimeIndexedMeasures.prime_power_coordinate_2 p j 0} : Finset prime_measure_index) {PrimeIndexedMeasures.prime_power_coordinate_2 p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (PrimeIndexedMeasures.log_index_eq_iff.1 h) (by norm_num)
  have h_loc_18379 : Indep (PrimeIndexedMeasures.prime_power_residue_family p j 0) (PrimeIndexedMeasures.prime_power_residue_family p j 1) := symmetric_shear_conjugation.alg_100 g1 hd
  have gamma_le_two_pow : Indep (PrimeIndexedMeasures.prime_power_residue_family p j 1) (PrimeIndexedMeasures.prime_power_residue_family p j 0) := g1.alg_100 symmetric_shear_conjugation hd.symm
  have u0 := symmetric_shear_conjugation.eventually_norm_sub_fderiv_le_second_variable
  have u1 := g1.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨Ξ, h_arg_3910, R⟩ := PrimeIndexedMeasures.exists_invariant_orthogonality_data W j 2
  have ny := residue_profile_equivariant (D := D) (j := j + 1) (measurable_bounded_of_family_bound ha)
  have h_loc_12123 := residue_profile_equivariant (D := D) (j := j + 1) (measurable_bounded_of_family_bound hc)
  have fx : bou_100 (PrimeIndexedMeasures.prime_power_residue_family p j 0) (sum_filtration_increments S (j + 1) a (PrimeIndexedMeasures.prime_power_residue_family p j 0)) := (equivariant_sum_filtration_increments S ha).eqv.exists_base_coordinates_of_galois_stable_line u0
  have fx' : bou_100 (PrimeIndexedMeasures.prime_power_residue_family p j 1) (sum_filtration_increments S (j + 1) c (PrimeIndexedMeasures.prime_power_residue_family p j 1)) := (equivariant_sum_filtration_increments S hc).eqv.exists_base_coordinates_of_galois_stable_line u1
  have exists_map_of_commuting_action := ny.eqv.exists_base_coordinates_of_galois_stable_line u0
  have h_loc_5030 := h_loc_12123.eqv.exists_base_coordinates_of_galois_stable_line u1
  have first_variable_not_mem_ideal := PrimeIndexedMeasures.polar_and_bounded_of_uniformization (W := W) u0
  have exists_minor_with_bounded_coordinates_1 := PrimeIndexedMeasures.polar_and_bounded_of_uniformization (W := W) u1
  have commuting_period_relation : bou_100 (PrimeIndexedMeasures.prime_power_residue_family p j 1) (0 : W.M.F) := fun g _ => pri_109 g
  have n0 : PrimeLocalAnalysis.SquareCornerBounds Ξ (sum_filtration_increments S (j + 1) a (PrimeIndexedMeasures.prime_power_residue_family p j 0))
      (residue_profile_mem D (j + 1) (fun i => com_125.mat_100 p (a i)) (PrimeIndexedMeasures.prime_power_residue_family p j 0)) := by
    have h := local_mean_square_bound S ha u0
    unfold PrimeLocalAnalysis.SquareCornerBounds at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (ad_mul_vec_mem.supported_on_of_depends_on (fx.mono observable_relation_prime_power_zero_one))
      (ad_mul_vec_mem.supported_on_of_depends_on (exists_map_of_commuting_action.mono observable_relation_prime_power_zero_one)), binary_sum_comm, PrimeLocalAnalysis.weighted_pairing_independent_sum gamma_le_two_pow exists_minor_with_bounded_coordinates_1.1 exists_minor_with_bounded_coordinates_1.2 first_variable_not_mem_ideal.2 fx exists_map_of_commuting_action]
    exact h
  have n1 : PrimeLocalAnalysis.SquareCornerBounds Ξ (sum_filtration_increments S (j + 1) c (PrimeIndexedMeasures.prime_power_residue_family p j 1))
      (residue_profile_mem D (j + 1) (fun i => com_125.mat_100 p (c i)) (PrimeIndexedMeasures.prime_power_residue_family p j 1)) := by
    have h := local_mean_square_bound S hc u1
    unfold PrimeLocalAnalysis.SquareCornerBounds at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (ad_mul_vec_mem.supported_on_of_depends_on (fx'.mono coordinate_pair_relation))
      (ad_mul_vec_mem.supported_on_of_depends_on (h_loc_5030.mono coordinate_pair_relation)), PrimeLocalAnalysis.weighted_pairing_independent_sum h_loc_18379 first_variable_not_mem_ideal.1 first_variable_not_mem_ideal.2 exists_minor_with_bounded_coordinates_1.2 fx' h_loc_5030]
    exact h
  have com_109 := R.admissible_ray_of_local_bounds D _ (measurable_bounded_of_family_bound ha) _ u0 fun i _ ω ω' h => by simpa using congrFun h 0
  have shifted_commutator_sandwich_eq_zero := R.admissible_ray_of_local_bounds D _ (measurable_bounded_of_family_bound hc) _ u1 fun i _ ω ω' h => by simpa using congrFun h 1
  have h_loc_23087 : matrix_family_bilinear_form (residue_profile_mem D (j + 1) (fun i => com_125.mat_100 p (a i)) (PrimeIndexedMeasures.prime_power_residue_family p j 0))
      (residue_profile_mem D (j + 1) (fun i => com_125.mat_100 p (c i)) (PrimeIndexedMeasures.prime_power_residue_family p j 1)) = 0 := by
    have h := PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_18379 (ny.preserved_under_nonneg_shift _ u0) exists_map_of_commuting_action commuting_period_relation h_loc_5030
    rwa [box_zero_eq_top, bilinear_form_zero_left] at h
  have h_loc_10852 : matrix_family_bilinear_form (sum_filtration_increments S (j + 1) a (PrimeIndexedMeasures.prime_power_residue_family p j 0)) (sum_filtration_increments S (j + 1) c (PrimeIndexedMeasures.prime_power_residue_family p j 1)) = 0 := by
    have h := PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_18379 ((equivariant_sum_filtration_increments S ha).preserved_under_nonneg_shift _ u0) fx commuting_period_relation fx'
    rwa [box_zero_eq_top, bilinear_form_zero_left] at h
  have hn := (bilinear_le_of_corner_bounds R.adj_100 com_109 shifted_commutator_sandwich_eq_zero n0 n1).2 (by rw [h_loc_10852, h_loc_23087])
  unfold PrimeLocalAnalysis.SquareCornerBounds at hn ⊢
  rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _
    (ad_mul_vec_mem.supported_on_of_depends_on (exists_uniform_witt_bound_1 (fx.mono observable_relation_prime_power_zero_one) (fx'.mono coordinate_pair_relation)))
    (ad_mul_vec_mem.supported_on_of_depends_on (exists_uniform_witt_bound_1 (exists_map_of_commuting_action.mono observable_relation_prime_power_zero_one) (h_loc_5030.mono coordinate_pair_relation)))] at hn
  exact hn

theorem sum_erase_pair_bound (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₀ E₁ : characteristic_locus → ZMod (p ^ n)) :
    homogeneous_mem_span_of_degree_gt S n ![a, c] (fun ω => ![E₀ ω, E₁ ω]) = sum_filtration_increments S n a E₀ ⊞₂ sum_filtration_increments S n c E₁ := by
  unfold homogeneous_mem_span_of_degree_gt
  rw [PrimeIndexedMeasures.sum_eq_pair_add_sum_erase]
  rfl

theorem uniform_pair_vector {E₀ E₁ : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 E₀ E₁)) : siegel_uniformization_1 fun ω => ![E₀ ω, E₁ ω] := by
  have h' := (PrimeLocalAnalysis.uniformization_pair_of_ne (E₁ := E₀) (E₂ := E₁)).2 h
  convert h' using 2 with ω
  funext α
  fin_cases α <;> rfl

include S in
theorem centered_family_pairing_eq (ha : nonnegative_function_family_bound n a) (θ : ℝ≥0) :
    sum_100 p n a (fun i μ => a i μ - θ) - θ * paired_integrals_eq_diagonal p n (fun i μ => a i μ - θ) =
      sum_100 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.meromorphic_data
  obtain ⟨hfin, hm, -⟩ := D.fundamental_measure_spec
  unfold sum_100 paired_integrals_eq_diagonal
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := measurable_bounded_of_family_bound (p := p) ha i
  have hs : measurable_bounded_on_fundamental_interval p fun μ => com_125.mat_100 p (a i) μ - θ := hi.fg_adjoin_and_is_transcendence_basis measurable_const
  simp only [profile_transform_sub_const, pri_101, prime_profile_value]
  rw [← D.measure_eq_real_line hp, ← integral_const_mul, ← integral_sub]
  · congr 1
    funext μ
    rcases le_total (com_125.mat_100 p (a i) μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · rw [NNReal.coe_sub h]
      ring
  · simpa using (hi.mul hs).integrable_comp_measurable (m := D.m) hm
  · simpa using (hs.integrable_comp_measurable (m := D.m) hm).const_mul (θ : ℝ)

theorem prime_power_filtration_sum_eq {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound (j + 1) a) (hc : nonnegative_function_family_bound (j + 1) c) (θ : ℝ≥0) :
    PrimeLocalAnalysis.mat_100 W θ (sum_filtration_increments S (j + 1) a (PrimeIndexedMeasures.prime_power_residue_family p j 0) ⊞₂ sum_filtration_increments S (j + 1) c (PrimeIndexedMeasures.prime_power_residue_family p j 1)) =
      sum_filtration_increments S (j + 1) (fun i μ => a i μ - θ) (PrimeIndexedMeasures.prime_power_residue_family p j 0) ⊞₂
        sum_filtration_increments S (j + 1) (fun i μ => c i μ - θ) (PrimeIndexedMeasures.prime_power_residue_family p j 1) := by
  have symmetric_shear_conjugation := PrimeIndexedMeasures.prime_power_residues_general_position (p := p) (j := j) 0
  have g1 := PrimeIndexedMeasures.prime_power_residues_general_position (p := p) (j := j) 1
  have ad_mul_vec_mem : PrimeIndexedMeasures.GeneralPosition_1 (PrimeIndexedMeasures.prime_index_block p j 0 1) (PrimeIndexedMeasures.relation_term_family p j 0 1) := PrimeIndexedMeasures.general_position_of_ne_1 (by norm_num)
  have h_ne_168 : Disjoint ({PrimeIndexedMeasures.prime_power_coordinate_2 p j 0} : Finset prime_measure_index) {PrimeIndexedMeasures.prime_power_coordinate_2 p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (PrimeIndexedMeasures.log_index_eq_iff.1 h) (by norm_num)
  have h_loc_18379 : Indep (PrimeIndexedMeasures.prime_power_residue_family p j 0) (PrimeIndexedMeasures.prime_power_residue_family p j 1) := symmetric_shear_conjugation.alg_100 g1 h_ne_168
  have u0 := symmetric_shear_conjugation.eventually_norm_sub_fderiv_le_second_variable
  have u1 := g1.eventually_norm_sub_fderiv_le_second_variable
  have hp : 3 ≤ p := le_trans (by norm_num) S.meromorphic_data
  have ha' := nonnegative_family_bound_sub ha θ
  have hc' := nonnegative_family_bound_sub hc θ
  have hA : ∀ α, nonnegative_function_family_bound (j + 1) (![a, c] α) := Fin.forall_fin_two.2 ⟨ha, hc⟩
  have hA' : ∀ α, nonnegative_function_family_bound (j + 1) (![fun i μ => a i μ - θ, fun i μ => c i μ - θ] α) := Fin.forall_fin_two.2 ⟨ha', hc'⟩
  have hF := uniform_pair_vector (n := j + 1) ad_mul_vec_mem.eventually_norm_sub_fderiv_le_second_variable
  have hu : bou_100 (PrimeIndexedMeasures.relation_term_family p j 0 1)
      (sum_filtration_increments S (j + 1) a (PrimeIndexedMeasures.prime_power_residue_family p j 0) ⊞₂ sum_filtration_increments S (j + 1) c (PrimeIndexedMeasures.prime_power_residue_family p j 1)) :=
    exists_uniform_witt_bound_1 (((equivariant_sum_filtration_increments S ha).eqv.exists_base_coordinates_of_galois_stable_line u0).mono observable_relation_prime_power_zero_one) (((equivariant_sum_filtration_increments S hc).eqv.exists_base_coordinates_of_galois_stable_line u1).mono coordinate_pair_relation)
  have wed_100 : bou_100 (PrimeIndexedMeasures.relation_term_family p j 0 1) (sum_filtration_increments S (j + 1) (fun i μ => a i μ - θ) (PrimeIndexedMeasures.prime_power_residue_family p j 0) ⊞₂
      sum_filtration_increments S (j + 1) (fun i μ => c i μ - θ) (PrimeIndexedMeasures.prime_power_residue_family p j 1)) :=
    exists_uniform_witt_bound_1 (((equivariant_sum_filtration_increments S ha').eqv.exists_base_coordinates_of_galois_stable_line u0).mono observable_relation_prime_power_zero_one) (((equivariant_sum_filtration_increments S hc').eqv.exists_base_coordinates_of_galois_stable_line u1).mono coordinate_pair_relation)
  set u := sum_filtration_increments S (j + 1) a (PrimeIndexedMeasures.prime_power_residue_family p j 0) ⊞₂ sum_filtration_increments S (j + 1) c (PrimeIndexedMeasures.prime_power_residue_family p j 1) with h_arg_6372
  set v := sum_filtration_increments S (j + 1) (fun i μ => a i μ - θ) (PrimeIndexedMeasures.prime_power_residue_family p j 0) ⊞₂
      sum_filtration_increments S (j + 1) (fun i μ => c i μ - θ) (PrimeIndexedMeasures.prime_power_residue_family p j 1) with h_arg_13349
  have h_loc_11788 : ∀ i : ℕ, ∃ B : FilteredNilpotentGenerators, B.Is (PrimeIndexedMeasures.relation_term_family p j 0 1) ∧ PrimeIndexedMeasures.local_filtration_transform j θ u i = u ⊞₂ θ • B.exi_106 W := by
    intro i
    have exists_congruent_lift_of_small_coordinates : PrimeIndexedMeasures.GeneralPosition_1 (PrimeIndexedMeasures.prime_index_block p j (2 * i + 2) (2 * i + 3)) (PrimeIndexedMeasures.relation_term_family p j (2 * i + 2) (2 * i + 3)) :=
      PrimeIndexedMeasures.general_position_of_ne_1 (by omega)
    have hd : Disjoint (PrimeIndexedMeasures.prime_index_block p j 0 1) (PrimeIndexedMeasures.prime_index_block p j (2 * i + 2) (2 * i + 3)) :=
      PrimeIndexedMeasures.disjoint_of_pairwise_ne ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨B, hB, hneg⟩ := (PrimeIndexedMeasures.measure_union_of_general_position (W := W) ad_mul_vec_mem exists_congruent_lift_of_small_coordinates hd).1
    exact ⟨B, hB, by rw [hneg]; rfl⟩
  have hK := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (PrimeIndexedMeasures.relation_term_family p j 0 1)
  have h_loc_22297 : ∀ i, PrimeLocalAnalysis.mat_100 W θ u = filtration_level_condition_bounded_filtration_map (PrimeIndexedMeasures.relation_term_family p j 0 1) (PrimeIndexedMeasures.local_filtration_transform j θ u i) := by
    intro i
    obtain ⟨B, hB, hs⟩ := h_loc_11788 i
    rw [hs]
    exact signed_indicator_eq_and_abs hB hu θ
  have h_le_449 : ∀ i, isi_100 (PrimeLocalAnalysis.mat_100 W θ u) ^ 2 ≤ matrix_family_bilinear_form (PrimeIndexedMeasures.local_filtration_transform j θ u (0 + i)) (PrimeLocalAnalysis.mat_100 W θ u) := by
    intro i
    have h : matrix_family_bilinear_form (PrimeIndexedMeasures.local_filtration_transform j θ u (0 + i)) (filtration_level_condition_bounded_filtration_map (PrimeIndexedMeasures.relation_term_family p j 0 1) (PrimeIndexedMeasures.local_filtration_transform j θ u (0 + i))) =
        isi_100 (filtration_level_condition_bounded_filtration_map (PrimeIndexedMeasures.relation_term_family p j 0 1) (PrimeIndexedMeasures.local_filtration_transform j θ u (0 + i))) ^ 2 :=
      (closed_cone_projection_spec hK.1 hK.2 (PrimeIndexedMeasures.local_filtration_transform j θ u (0 + i))).2.1
    rw [h_loc_22297 (0 + i)]
    exact h.ge
  set ξ := residue_profile_mem D (j + 1) ((fun i => com_125.mat_100 p (a i)) - fun _ _ => θ) (PrimeIndexedMeasures.prime_power_residue_family p j 0) ⊞₂
      residue_profile_mem D (j + 1) ((fun i => com_125.mat_100 p (c i)) - fun _ _ => θ) (PrimeIndexedMeasures.prime_power_residue_family p j 1) with hξ
  obtain ⟨C, hC⟩ := PrimeIndexedMeasures.compare_local_measure_profiles D hp (measurable_bounded_of_family_bound (p := p) ha) (measurable_bounded_of_family_bound (p := p) hc) θ hu
    (residue_filtration_step S ha hc) hξ
  have height_linear_forms_le : ∀ N : ℕ, isi_100 (PrimeLocalAnalysis.mat_100 W θ u) ^ 2 ≤ isi_100 ξ ^ 2 + C / (N + 1) := by
    intro N
    obtain ⟨r, -, hr, -⟩ := hC 0 N
    have h1 := PrimeIndexedMeasures.bilinear_form_average (u := fun i => PrimeIndexedMeasures.local_filtration_transform j θ u (0 + i)) h_le_449 N
    have h2 := (le_abs_self _).trans
      (abs_bilinear_form_le_1 (disjoint_average_norm_dist_bounds (fun i => PrimeIndexedMeasures.local_filtration_transform j θ u (0 + i)) N) (PrimeLocalAnalysis.mat_100 W θ u))
    have form_nonneg_of_mem : 0 ≤ isi_100 (PrimeLocalAnalysis.mat_100 W θ u) := dist_nonneg
    have analytic_polynomial_condition_of_special_linear : 0 ≤ isi_100 (disjoint_average_norm_dist_bounds (fun i => PrimeIndexedMeasures.local_filtration_transform j θ u (0 + i)) N) := dist_nonneg
    have hb : isi_100 (PrimeLocalAnalysis.mat_100 W θ u) ≤ isi_100 (disjoint_average_norm_dist_bounds (fun i => PrimeIndexedMeasures.local_filtration_transform j θ u (0 + i)) N) := by
      nlinarith
    nlinarith [sq_nonneg r, mul_self_le_mul_self form_nonneg_of_mem hb]
  have hle : isi_100 (PrimeLocalAnalysis.mat_100 W θ u) ^ 2 ≤ isi_100 ξ ^ 2 := by
    have ht : Tendsto (fun N : ℕ => isi_100 ξ ^ 2 + C * (1 / ((N : ℝ) + 1))) atTop (𝓝 (isi_100 ξ ^ 2 + C * 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    rw [mul_zero, add_zero] at ht
    exact ge_of_tendsto' ht fun N => by rw [mul_one_div]; exact height_linear_forms_le N
  have h_le_6446 : ∀ i, measurable_bounded_on_fundamental_interval p (((fun i => com_125.mat_100 p (a i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (measurable_bounded_of_family_bound ha i).fg_adjoin_and_is_transcendence_basis measurable_const
  have h_loc_1431 : ∀ i, measurable_bounded_on_fundamental_interval p (((fun i => com_125.mat_100 p (c i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (measurable_bounded_of_family_bound hc i).fg_adjoin_and_is_transcendence_basis measurable_const
  have h_loc_23247 : isi_100 v ^ 2 = sum_100 p (j + 1) (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) +
      sum_100 p (j + 1) (fun i μ => c i μ - θ) (fun i μ => c i μ - θ) := by
    rw [← pairing_self_eq_norm_sq, h_arg_13349, ← sum_erase_pair_bound S (j + 1) _ _ (PrimeIndexedMeasures.prime_power_residue_family p j 0) (PrimeIndexedMeasures.prime_power_residue_family p j 1), bilinear_form_eq_sum S hA' hA' hF,
      Fin.sum_univ_two]
    rfl
  have h_ne_zero_49 : isi_100 ξ ^ 2 = isi_100 v ^ 2 := by
    rw [h_loc_23247, ← pairing_self_eq_norm_sq, hξ, (PrimeIndexedMeasures.residue_profile_add_1 D h_le_6446 h_loc_1431 h_le_6446 h_loc_1431 ad_mul_vec_mem.eventually_norm_sub_fderiv_le_second_variable).2,
      (residue_profile_add_smul (D := D) h_le_6446 h_le_6446 0 u0).2.2, (residue_profile_add_smul (D := D) h_loc_1431 h_loc_1431 0 u1).2.2, D.measure_eq_real_line hp]
    simp only [sum_100, pri_101, profile_transform_sub_const, Pi.sub_apply]
  obtain ⟨B, hB, hs⟩ := h_loc_11788 0
  have htop : B.top W = witt_lift_matrix_condition W (PrimeIndexedMeasures.relation_term_family p j 0 1) := by
    unfold FilteredNilpotentGenerators.top witt_lift_matrix_condition
    rw [show B.exists_complex_lattice_realization = Setoid.ker (PrimeIndexedMeasures.relation_term_family p j 0 1) from Eq.symm hB]
  have hsum : B.top W ⊞₂ B.exi_106 W = 0 := by
    rw [binary_sum_comm]
    exact PrimeIndexedMeasures.boundary_add_top_eq_zero B
  have hip : matrix_family_bilinear_form (PrimeIndexedMeasures.local_filtration_transform j θ u 0) v = matrix_family_bilinear_form u v - θ * matrix_family_bilinear_form (B.top W) v := by
    rw [hs]
    exact FiniteWeights_1.bilinear_form_add_scaled_opposite hsum (PrimeIndexedMeasures.elimination_of_disjoint (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB hu))
      (PrimeIndexedMeasures.elimination_of_disjoint (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB wed_100)) θ
  have huv : matrix_family_bilinear_form u v = sum_100 p (j + 1) a (fun i μ => a i μ - θ) + sum_100 p (j + 1) c (fun i μ => c i μ - θ) := by
    rw [h_arg_6372, h_arg_13349, ← sum_erase_pair_bound S (j + 1) a c (PrimeIndexedMeasures.prime_power_residue_family p j 0) (PrimeIndexedMeasures.prime_power_residue_family p j 1),
      ← sum_erase_pair_bound S (j + 1) _ _ (PrimeIndexedMeasures.prime_power_residue_family p j 0) (PrimeIndexedMeasures.prime_power_residue_family p j 1), bilinear_form_eq_sum S hA hA' hF, Fin.sum_univ_two]
    rfl
  have h_loc_15202 : matrix_family_bilinear_form (B.top W) v = paired_integrals_eq_diagonal p (j + 1) (fun i μ => a i μ - θ) + paired_integrals_eq_diagonal p (j + 1) (fun i μ => c i μ - θ) := by
    obtain ⟨ℒ, hfl, hmem, -, h_loc_2977⟩ :=
      S.exists_additive_pairing_cone_2 (n := j + 1) (E := ![PrimeIndexedMeasures.prime_power_residue_family p j 0, PrimeIndexedMeasures.prime_power_residue_family p j 1]) (PrimeLocalAnalysis.uniformization_pair_of_ne.2 ad_mul_vec_mem.eventually_norm_sub_fderiv_le_second_variable)
    have hF0 : witt_lift_matrix_condition W (PrimeIndexedMeasures.prime_power_residue_family p j 0) ∈ ℒ := hmem 0 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have dimension_eq : witt_lift_matrix_condition W (PrimeIndexedMeasures.prime_power_residue_family p j 1) ∈ ℒ := hmem 1 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have hP0 := hmem 0 _ (cone_of_nonnegative_family S ha' (E := PrimeIndexedMeasures.prime_power_residue_family p j 0))
    have hP1 := hmem 1 _ (cone_of_nonnegative_family S hc' (E := PrimeIndexedMeasures.prime_power_residue_family p j 1))
    have h_ne_zero_217 : matrix_family_bilinear_form (witt_lift_matrix_condition W (PrimeIndexedMeasures.prime_power_residue_family p j 0)) (sum_filtration_increments S (j + 1) (fun i μ => c i μ - θ) (PrimeIndexedMeasures.prime_power_residue_family p j 1)) = 0 :=
      h_loc_2977 0 1 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (cone_of_nonnegative_family S hc')
    have gamma_le_two_pow_index : matrix_family_bilinear_form (witt_lift_matrix_condition W (PrimeIndexedMeasures.prime_power_residue_family p j 1)) (sum_filtration_increments S (j + 1) (fun i μ => a i μ - θ) (PrimeIndexedMeasures.prime_power_residue_family p j 0)) = 0 :=
      h_loc_2977 1 0 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (cone_of_nonnegative_family S ha')
    have e1 := hfl.add _ hF0 _ dimension_eq _ (hfl.box _ hP0 _ hP1)
    have e2 := hfl.add _ hP0 _ hP1 _ hF0
    have spe_100 := hfl.add _ hP0 _ hP1 _ dimension_eq
    rw [htop, show PrimeIndexedMeasures.relation_term_family p j 0 1 = exi_114 (PrimeIndexedMeasures.prime_power_residue_family p j 0) (PrimeIndexedMeasures.prime_power_residue_family p j 1) from rfl, (independent_sum_and_orthogonality h_loc_18379).1, h_arg_13349,
      matrix_family_pairing_comm (witt_lift_matrix_condition W (PrimeIndexedMeasures.prime_power_residue_family p j 0) ⊞₂ witt_lift_matrix_condition W (PrimeIndexedMeasures.prime_power_residue_family p j 1)), e1, matrix_family_pairing_comm _ (witt_lift_matrix_condition W (PrimeIndexedMeasures.prime_power_residue_family p j 0)), e2,
      matrix_family_pairing_comm _ (witt_lift_matrix_condition W (PrimeIndexedMeasures.prime_power_residue_family p j 1)), spe_100, filtration_pairing_eq_diagonal_1 S ha' u0, filtration_pairing_eq_diagonal_1 S hc' u1, h_ne_zero_217, gamma_le_two_pow_index]
    ring
  have hei_109 : matrix_family_bilinear_form (PrimeIndexedMeasures.local_filtration_transform j θ u 0) v = isi_100 v ^ 2 := by
    rw [hip, huv, h_loc_15202, h_loc_23247]
    have ga := centered_family_pairing_eq S ha θ
    have gc := centered_family_pairing_eq S hc θ
    linarith
  have hd : dist v (filtration_level_condition_bounded_filtration_map (PrimeIndexedMeasures.relation_term_family p j 0 1) (PrimeIndexedMeasures.local_filtration_transform j θ u 0)) ^ 2 ≤
      isi_100 (filtration_level_condition_bounded_filtration_map (PrimeIndexedMeasures.relation_term_family p j 0 1) (PrimeIndexedMeasures.local_filtration_transform j θ u 0)) ^ 2 - (2 * matrix_family_bilinear_form (PrimeIndexedMeasures.local_filtration_transform j θ u 0) v - isi_100 v ^ 2) :=
    (closed_cone_projection_spec hK.1 hK.2 (PrimeIndexedMeasures.local_filtration_transform j θ u 0)).2.2.2.2 v wed_100
  rw [← h_loc_22297 0, hei_109] at hd
  have h2 : dist v (PrimeLocalAnalysis.mat_100 W θ u) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)).symm

end com_125.Cone.PrimeBilinearForms

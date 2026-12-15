module
public import P.SignedLevelBlockLift_M87529
public import P.FieldRangeLeOfRatiosGenerate_M29038
public import P.BoxGluingCoordinate_M27275
public import P.SumNormDbarSqEqZeroOfNotMemTsupport_M33825
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
public import P.ExistsValuationComparisonFamily_M93186
public import P.ExistsReindexDisjointDependencies_M76533
public import P.AffineRelationSystem_M23717
public import P.ExistsBoundAfterMatrixMap_M75375
public import P.FieldRangeLeOfRatiosGenerate_M50433
public import P.MatrixBoundsOfEntrywiseApprox_M44548
public import P.SquareCornerBounds_M94311
public import P.PolynomialExpressionBoundMapOfMonomial_M92575

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeDensity_5.PrimeDensity_7
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

theorem finset_sum_character_congr {K : Type} [Field K] {M : Fin_101.{0} K} {σ : Type} {s : Finset σ} {u v : σ → M.F}
    (h : ∀ i ∈ s, u i = v i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [List.map_congr_left (fun i hi => h i (Finset.mem_toList.1 hi))]

theorem map_finset_sum_character {K : Type} [Field K] {M M' : Fin_101.{0} K} {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ)
    {σ : Type} (s : Finset σ) (u : σ → M.F) : induced_element_map h (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => induced_element_map h (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => exact Fin_101.cone_map_zero _ _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (Fin_101.map_binary_sum _ _ _ _).trans (congrArg (induced_element_map h (u i) ⊞₂ ·) ih)

variable {p : ℕ} [Fact p.Prime]

theorem weighted_matrix_condition_zero {Ω : Fin_101.{0} (padic_matrix_set_transform p)} (N : Sig_100 Ω) : N.weighted_witt_matrix_condition 0 := (N.adj_100.filtration_split_iff 0).2 (by simp)

theorem local_approximation_smul {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.local_approximation_bound p D c y) (hc : 0 ≤ c)
    (a : ℝ≥0) : N.local_approximation_bound p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using Sig_100.local_approximation_bound.prime_condition_of_weighted_matrix (N := N) (p := p) (D := D) (weighted_matrix_condition_zero N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [Mri_100.smul_step_bounds ha, Mri_100.smul_step_bounds ha, e]
    exact h1

theorem signed_level_smul_1 {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 Ω} {y : Ω.F} (h : signed_level_condition N p fun _ (_ : Unit) => y) (a : ℝ≥0) :
    signed_level_condition N p fun _ (_ : Unit) => a • y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => local_approximation_smul ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem signed_level_finset_sum {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 Ω} {σ : Type} (s : Finset σ) {u : σ → Ω.F}
    (h : ∀ i, signed_level_condition N p fun _ (_ : Unit) => u i) : signed_level_condition N p fun _ (_ : Unit) => prime_power_fiber_scaling_finset_sum s u := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => exact signed_level_condition.prime_condition_of_weighted_matrix fun _ _ => weighted_matrix_condition_zero _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (h i).box ih

theorem signed_level_map_const {M M' : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 M} {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) {y : M.F}
    (hy : signed_level_condition N p fun _ (_ : Unit) => y) : signed_level_condition (N.map h) p fun _ (_ : Unit) => induced_element_map h y := by
  obtain ⟨c, hc⟩ := hy
  exact ⟨c, hc.mono fun D hD i => (Sig_100.local_approximation_bound.local_approximation_map_iff h).2 (hD i)⟩

def weighted_basis_element {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : weighted_polynomial_submodule_of_lattice_pairs p m :=
  ∑ l : Fin (r + 1), (((l : ℕ).choose (i : ℕ) : ℕ) : ZMod (p ^ (m + 1))) • (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)

theorem weighted_basis_apply {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : (weighted_basis_element (p := p) (m := m) r i) i = 1 := by
  simp [weighted_basis_element, Finsupp.finset_sum_apply, Finsupp.single_apply, Fin.val_inj]

theorem series_lift_one {m : ℕ} (ι : ℕ ↪ ℕ) (r : ℕ) (i : Fin (r + 1)) :
    (fun ω => exists_unique_power_series_lift ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => derivation_minor_term (p := p) (m := m) ι r β ω) i) =
      exists_valuation_comparison_family ι (weighted_basis_element (p := p) (m := m) r i) := by
  funext ω
  rw [weighted_basis_element, exists_valuation_comparison_family, PrimeMeasureTheory_1.transpose_mul_block_diagonal]
  simp [exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct, derivation_minor_term, Ari_102.PrimeLocalAnalysis.polynomial_expression_bound_map_of_monomials]

theorem recursive_weight_smul_bound {U : Set ℝ} (hUI : U ⊆ ima_100 p) {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (i : Fin (r + 1)) (k : ℕ) :
    com_125.mat_100 p (eq_zero_of_forall_lie_eq_zero c U i k - eq_zero_of_forall_lie_eq_zero c U i (k + 1)) = (c i k - c i (k + 1)) • Ari_102.Pri_101.recursive_weight_bound U := by
  funext μ
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ, eq_zero_of_forall_lie_eq_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have hU : μ ∉ U := fun h => hμ (hUI h)
    simp [com_125.mat_100, hμ, Ari_102.Pri_101.recursive_weight_bound, hU]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeDensity_5.PrimeDensity_7

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeDensity_5
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem signed_level_realization_spec (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c) :
    signed_level_condition (indexed_signed_level_realization hφ (X := X) r) p fun _ (_ : Unit) => theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term ι r α ω) 1 := by
  classical
  have hcell : ∀ α : Fin (r + 1), ∀ k ∈ Finset.range (m + 1),
      S.G (com_125.mat_100 p (eq_zero_of_forall_lie_eq_zero c U α k - eq_zero_of_forall_lie_eq_zero c U α (k + 1))) (m + 1) (k + 1)
          (fun ω => exists_unique_power_series_lift ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => derivation_minor_term ι r β ω) α) =
        induced_element_map hφ ((c α k - c α (k + 1)) • X.ζ (homogeneous_gluing_base_change (PrimeDensity_7.weighted_basis_element (p := p) (m := m) r α) (k + 1))) := by
    intro α k hk
    have hk' : k + 1 ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
    have hu : matrix_absolute_value_condition_1 (PrimeDensity_7.weighted_basis_element (p := p) (m := m) r α) := primitive_of_coordinate_one (PrimeDensity_7.weighted_basis_apply r α)
    have hfg : (homogeneous_gluing_base_change (PrimeDensity_7.weighted_basis_element (p := p) (m := m) r α) (k + 1)).FG := Submodule.fg_span_singleton _
    rw [PrimeDensity_7.recursive_weight_smul_bound hUI, PrimeDensity_7.series_lift_one]
    show _ = Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) _
    rw [Fin_101.map_cone_smul, hX _ (Or.inl hfg), S.submodule_constructions_eq_of_fg hfg, S.gluing_component_eq_comparison ok.pf hu hk',
      S.eisenstein_series_scale ok.pf _ hk' (uniformization_of_residue_condition (ι := ι) hu)]
  have key : theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term ι r α ω) 1 =
      induced_element_map hφ (prime_power_fiber_scaling_finset_sum Finset.univ fun α : Fin (r + 1) => prime_power_fiber_scaling_finset_sum (Finset.range (m + 1)) fun k =>
        (c α k - c α (k + 1)) • X.ζ (homogeneous_gluing_base_change (PrimeDensity_7.weighted_basis_element (p := p) (m := m) r α) (k + 1))) := by
    rw [PrimeDensity_7.map_finset_sum_character, theta_signed_value, com_125.Cone.homogeneous_mem_span_of_degree_gt]
    refine PrimeDensity_7.finset_sum_character_congr fun α _ => ?_
    rw [PrimeDensity_7.map_finset_sum_character, com_125.sum_filtration_increments]
    exact PrimeDensity_7.finset_sum_character_congr (hcell α)
  rw [key]
  exact PrimeDensity_7.signed_level_map_const (N := X.sq_box_card_le_pow (-finite_integer_weights r)) hφ
    (PrimeDensity_7.signed_level_finset_sum _ fun α => PrimeDensity_7.signed_level_finset_sum _ fun k => PrimeDensity_7.signed_level_smul_1 (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.box_gluing_coordinate X _ _ _) _)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeDensity_5

end

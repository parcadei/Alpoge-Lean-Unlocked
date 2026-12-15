module

public import P.ScalarFiberConditions_M61046
public import P.GluingAtSucc_M14801
public import P.ThetaSignedCompatiblePair_M18713
public import P.WeightedIntegerAdmissible_M37931
public import P.RestrictionConditionOfMeasurable_M42304
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11.PrimeMeasure_8.ResidueClasses
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration

namespace LocalPrimeMeasure_1

section ObservableFiltrationHypotheses

variable {p : ℕ} [Fact p.Prime]

private theorem weighted_mem_finset_sum {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Sig_100 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.weighted_witt_matrix_condition (u α)) : N.weighted_witt_matrix_condition (prime_power_fiber_scaling_finset_sum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.weighted_witt_matrix_condition (u α)) → N.weighted_witt_matrix_condition ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.adj_100.weighted_matrix_condition_smul_2 N.adj_100.weighted_matrix_condition_self 0
    | cons a l ih =>
      intro hl
      exact N.adj_100.weighted_matrix_condition_add_2 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem map_finset_sum_4 {Ω M : Fin_101.{0} (padic_matrix_set_transform p)} {φ : Ω.toint_102.Hom M.toint_102} (hφ : Fin_101.is_measure_preserving φ)
    {σ : Type} (s : Finset σ) (u : σ → Ω.F) :
    Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => simp [Fin_101.cone_map_zero]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, Fin_101.map_binary_sum, ih]

private theorem gram_form_sum_smul {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : characteristic_locus) :
    PrimeLocalAnalysis.gram_form_eq_quadratic_of_sum q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * PrimeLocalAnalysis.gram_form_eq_quadratic_of_sum q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PrimeLocalAnalysis.gram_form_eq_quadratic_of_sum]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PrimeLocalAnalysis.form_add_period, PrimeLocalAnalysis.gram_form_smul]
    simp only [ih]

private def translated_basis_vector (p r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) : weighted_polynomial_submodule_of_lattice_pairs p m :=
  ∑ l : Fin (r + 1), scalar_step_matrix r s α l • (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m)

private theorem residue_basis_apply_self (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    translated_basis_vector p r m s α (α : ℕ) = 1 := by
  unfold translated_basis_vector
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [scalar_step_matrix, lie_preservation_equations]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [lie_preservation_equations, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem residue_basis_matrix_bound (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    matrix_absolute_value_condition_1 (translated_basis_vector p r m s α) := by
  rw [primitive_iff_reduction_ne_zero]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduce_finsupp_mod_prime, Finsupp.mapRange_apply, residue_basis_apply_self, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [admissible_ray_of_local_bounds] at h1

private theorem residue_basis_valuation_comparison (ι : ℕ ↪ ℕ) (r m : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => exists_unique_power_series_lift ((v : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) α) =
      exists_valuation_comparison_family ι (translated_basis_vector p r m (v : ZMod (p ^ (m + 1))) α) := by
  funext ω
  simp only [exists_valuation_comparison_family, translated_basis_vector, gram_form_sum_smul, exists_unique_power_series_lift, Matrix.mulVec, dotProduct]

private theorem recursive_weight_successive_sub {r : ℕ} {U : Set ℝ} (hUI : U ⊆ ima_100 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    com_125.mat_100 p (eq_zero_of_forall_lie_eq_zero c U α j - eq_zero_of_forall_lie_eq_zero c U α (j + 1)) = (c α j - c α (j + 1)) • recursive_weight_bound U := by
  funext μ
  simp only [com_125.mat_100, eq_zero_of_forall_lie_eq_zero, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [Ari_102.Pri_101.recursive_weight_bound, hμ]

private def signed_level_index (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem finsupp_weight_apply_fin (r : ℕ) (l : Fin (r + 1)) : signed_level_index r (l : ℕ) = r := by
  unfold signed_level_index
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem residue_basis_mem_weighted_bounds (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    translated_basis_vector p r m s α ∈ weighted_bounds_of_coefficients p m (signed_level_index r) (r : ℤ) := by
  unfold translated_basis_vector weighted_bounds_of_coefficients
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (finsupp_weight_apply_fin r l)

private theorem residue_basis_gluing_bound (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) (i : ℕ) :
    finsupp_integer_weight_compatibility (signed_level_index r) (homogeneous_gluing_base_change (translated_basis_vector p r m s α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => homogeneous_gluing_base_change (translated_basis_vector p r m s α) i ⊓ weighted_bounds_of_coefficients p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (residue_basis_mem_weighted_bounds r m s α)))

theorem matrix_factor_zero {R : Type*} [CommRing R] (r : ℕ) : scalar_step_matrix r (0 : R) = 1 := by
  ext i l
  simp only [scalar_step_matrix, Matrix.one_apply]
  by_cases h : i = l
  · subst h
    simp
  · rw [if_neg h]
    have eva_108 : (i : ℕ) ≠ l := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne eva_108 with hl | hl
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hl), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt hl]
      simp

theorem theta_cone_zero {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ} (a : SignOrderData r)
    (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) : theta_signed_value S n a Z 0 = com_125.Cone.homogeneous_mem_span_of_degree_gt S n a Z := by
  simp only [theta_signed_value, exists_unique_power_series_lift, Int.cast_zero, matrix_factor_zero, Matrix.one_mulVec]

theorem signed_value_rev_weights {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0)
    (U : Set ℝ) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) :
    signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z = theta_signed_value S n (eq_zero_of_forall_lie_eq_zero (fun i => y (Fin.rev i)) U) Z 0 := by
  rw [theta_cone_zero]
  rfl

end ObservableFiltrationHypotheses

theorem recursive_weight_projection_eq {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • com_125.Cone.pri_103 n (recursive_weight_bound U)) =
      eq_zero_of_forall_lie_eq_zero (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [eq_zero_of_forall_lie_eq_zero, com_125.Cone.pri_103, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem coefficient_level_truncation {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) :
    coefficient_level_condition n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem coefficient_level_add {r n : ℕ} {c d : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition n c) (hd : coefficient_level_condition n d) :
    coefficient_level_condition n (c + d) :=
  ⟨fun i => (hc.1 i).add (hd.1 i), fun i j hj => by simp [hc.2 i j hj, hd.2 i j hj]⟩

theorem coefficient_expansion_add {r : ℕ} (c d : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : eq_zero_of_forall_lie_eq_zero (c + d) U = eq_zero_of_forall_lie_eq_zero c U + eq_zero_of_forall_lie_eq_zero d U := by
  funext i j
  simp [eq_zero_of_forall_lie_eq_zero, add_smul]

theorem coefficient_expansion_truncated_weights {r : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    eq_zero_of_forall_lie_eq_zero (fun i j => if j < n then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U +
             (eq_zero_of_forall_lie_eq_zero y U + eq_zero_of_forall_lie_eq_zero (fun i j => if j < n then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) =
      eq_zero_of_forall_lie_eq_zero y U + eq_zero_of_forall_lie_eq_zero (fun _ j => if j < n then ((r : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have hri : (((r - (i : ℕ) : ℕ)) : ℝ≥0) + ((i : ℕ) : ℝ≥0) = (r : ℝ≥0) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  simp only [eq_zero_of_forall_lie_eq_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← hri]
    ring
  · simp

end LocalPrimeMeasure_1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ)

namespace LocalPrimeMeasure_1

theorem siegel_uniformization_minor : siegel_uniformization_1 (fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω) := by
  have h := uniformization_of_basis_images (p := p) (m := m) (ι := ι) (1 : fib_100 p m) (r + 1)
  simpa [derivation_minor_term, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq] using h

theorem exists_box_weight_lift (hU : IsOpen U) (hUI : U ⊆ ima_100 p)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    ∃ y : Ω.F, (X.sq_box_card_le_pow ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).weighted_witt_matrix_condition y ∧
      induced_element_map hφ y = theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) v := by
  classical
  have hγ : InseparableResidueComparison p (recursive_weight_bound U) := residue_comparison_of_measurable_subset hU.measurableSet hUI
  refine ⟨prime_power_fiber_scaling_finset_sum Finset.univ fun α : Fin (r + 1) => prime_power_fiber_scaling_finset_sum (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (homogeneous_gluing_base_change (translated_basis_vector p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)), ?_, ?_⟩
  · exact weighted_mem_finset_sum _ _ _ fun α _ => weighted_mem_finset_sum _ _ _ fun j _ =>
      (X.sq_box_card_le_pow _).adj_100.weighted_matrix_condition_smul_2 (X.weighted_matrix_condition_of_integer_weight (.inl (homogeneous_base_change_fg _ _)) (residue_basis_gluing_bound r m _ α (j + 1))) _
  · show Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) _ = _
    rw [map_finset_sum_4]
    unfold theta_signed_value com_125.Cone.homogeneous_mem_span_of_degree_gt
    congr 1
    funext α
    rw [map_finset_sum_4]
    unfold com_125.sum_filtration_increments prime_power_fiber_scaling_finset_sum
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (homogeneous_gluing_base_change (translated_basis_vector p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : matrix_absolute_value_condition_1 (translated_basis_vector p r m (v : ZMod (p ^ (m + 1))) α) := residue_basis_matrix_bound r m _ α
    have hE := residue_basis_valuation_comparison (p := p) ι r m v α
    rw [Fin_101.map_cone_smul, hX (homogeneous_gluing_base_change (translated_basis_vector p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)) (Or.inl hN), S.submodule_constructions_eq_of_fg hN,
      S.gluing_component_eq_comparison hγ hu hj', recursive_weight_successive_sub hUI, ← S.eisenstein_series_scale hγ _ hj' (uniformization_of_residue_condition (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

theorem affine_weighted_matrix_condition (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    Mri_100.weighted_witt_matrix_condition (theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0)
      (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-((r : ℤ) • integer_weight_vector r))).up)
      (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term (m := m) ι r α ω) v) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have h_mem_1980 : theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 =
      Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact PrimeDistribution_8.theta_signed_value_succ S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-((r : ℤ) • integer_weight_vector r))).up =
      Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).exi_145 := by
    rw [integer_weight_vector, X.character_neg]
    rfl
  obtain ⟨y, hy, hyΦ⟩ := exists_box_weight_lift S ι hφ (c := c) hU hUI hX v
  have exists_ad_nilpotent_eigenvector_of_row_pairings : theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term (m := m) ι r α ω) v = induced_element_map hφ y := hyΦ.symm
  rw [h_mem_1980, hneg, exists_ad_nilpotent_eigenvector_of_row_pairings]
  exact (PrimeLocalAnalysis.map_weighted_matrix_condition φ (hφ Unit)).2 hy

end LocalPrimeMeasure_1

theorem coefficient_level_successor_bound (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : coefficient_level_condition (m + 1) y) (hfy : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U)) :
    signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) =
        (indexed_signed_level_realization hφ (X := X) r).exi_145 ⊞₂
          ((signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) ⊞₂
              theta_signed_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0) ⊞₂
            (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-((r : ℤ) • integer_weight_vector r))).up)) ∧
      (indexed_signed_level_realization hφ (X := X) r).weighted_witt_matrix_condition
        ((signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) ⊞₂
            theta_signed_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0) ⊞₂
          (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-((r : ℤ) • integer_weight_vector r))).up)) := by
  classical
  have int_109 : siegel_uniformization_1 (fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω) := LocalPrimeMeasure_1.siegel_uniformization_minor ι
  have h_loc_6669 : MeasurableSet U := hU.measurableSet
  have hyr : coefficient_level_condition (m + 1) (fun i => y (Fin.rev i)) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have hu := LocalPrimeMeasure_1.coefficient_level_truncation (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1)
  have hd := LocalPrimeMeasure_1.coefficient_level_truncation (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have wed_100 := LocalPrimeMeasure_1.coefficient_level_truncation (fun _ : Fin (r + 1) => r) (m + 1)
  have hUT : sign_order_data r (m + 1) (recursive_weight_bound U) =
      eq_zero_of_forall_lie_eq_zero (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U :=
    LocalPrimeMeasure_1.recursive_weight_projection_eq (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) U
  have h_mem_1980 : bounded_evaluation_span r (m + 1) (recursive_weight_bound U) = eq_zero_of_forall_lie_eq_zero (fun _ j => if j < m + 1 then ((r : ℕ) : ℝ≥0) else 0) U :=
    LocalPrimeMeasure_1.recursive_weight_projection_eq (fun _ : Fin (r + 1) => r) (m + 1) U
  have h_loc_10976 : (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) =
      eq_zero_of_forall_lie_eq_zero (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U :=
    LocalPrimeMeasure_1.recursive_weight_projection_eq (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hdn : (indexed_signed_level_realization hφ (X := X) r).exi_145 =
      theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 := by
    rw [(signed_level_block_lift S ι hφ hU hUI ok hX).1, h_loc_10976]
  have h_loc_17663 := DensePrimeLocus.theta_signed_compatible_pair S ι hφ (r := r) hU hUI ok hX
  have directional_valuation := LocalPrimeMeasure_1.affine_weighted_matrix_condition S ι hφ (r := r) (c := fun i => y (Fin.rev i)) hU hUI ok hX 0
  have h_loc_10033 := LocalPrimeMeasure_1.affine_weighted_matrix_condition S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) hU hUI ok hX 0
  have fueter_polya_count := LocalPrimeMeasure_1.affine_weighted_matrix_condition S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) hU hUI ok hX 0
  have rin_100 := ArithmeticMatrixMeasure.restriction_condition_of_measurable hyr h_loc_6669 hUI
  have h_mem_1071 := ArithmeticMatrixMeasure.restriction_condition_of_measurable hu h_loc_6669 hUI
  have packing_degree_bound_1 := ArithmeticMatrixMeasure.restriction_condition_of_measurable hd h_loc_6669 hUI
  have tV := ArithmeticMatrixMeasure.restriction_condition_of_measurable wed_100 h_loc_6669 hUI
  have h_loc_3219 : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero (fun i => y (Fin.rev i)) U +
      eq_zero_of_forall_lie_eq_zero (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) := by
    rw [← LocalPrimeMeasure_1.coefficient_expansion_add]
    exact ArithmeticMatrixMeasure.restriction_condition_of_measurable (LocalPrimeMeasure_1.coefficient_level_add hyr hu) h_loc_6669 hUI
  have a1 := optional_residue_weight_add_1 S rin_100 h_mem_1071 int_109 (some 0)
  have a2 := optional_residue_weight_add_1 S packing_degree_bound_1 h_loc_3219 int_109 (some 0)
  have a3 := optional_residue_weight_add_1 S rin_100 tV int_109 (some 0)
  simp only [optional_residue_weight] at a1 a2 a3
  have e1 : theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 ⊞₂
        (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero (fun i => y (Fin.rev i)) U) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 ⊞₂
          theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U)
            (fun ω α => derivation_minor_term (m := m) ι r α ω) 0) =
      theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero (fun i => y (Fin.rev i)) U) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 ⊞₂
        theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 := by
    rw [← a1, ← a2, LocalPrimeMeasure_1.coefficient_expansion_truncated_weights, h_mem_1980, a3]
  have kY := ModularMatrixSupport.affine_coefficient_level_step S ι hφ hU hUI ok hX hyr
  have h_loc_11046 := ModularMatrixSupport.affine_coefficient_level_step S ι hφ hU hUI ok hX hu
  have eventually_weighted_matrix_condition : Mri_100.weighted_witt_matrix_condition (indexed_signed_level_realization hφ (X := X) r).up (indexed_signed_level_realization hφ (X := X) r).exi_145
      (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-((r : ℤ) • integer_weight_vector r))).up) :=
    (PrimeLocalAnalysis.map_weighted_matrix_condition φ (hφ Unit)).2 (X.weighted_matrix_conditions _ _).1
  rw [LocalPrimeMeasure_1.signed_value_rev_weights, hUT, hdn]
  refine ⟨?_, (indexed_signed_level_realization hφ (X := X) r).adj_100.weighted_matrix_condition_add_2 ((indexed_signed_level_realization hφ (X := X) r).adj_100.weighted_matrix_condition_add_2 kY h_loc_11046) eventually_weighted_matrix_condition⟩
  calc _ = theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero (fun i => y (Fin.rev i)) U) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 ⊞₂
          theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 ⊞₂
          Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-((r : ℤ) • integer_weight_vector r))).up := (h_loc_17663.double_translate_eq_self directional_valuation).symm
    _ = _ := by rw [← e1]
    _ = _ := h_loc_17663.symm.independent_sum_assoc fueter_polya_count.symm (h_loc_17663.weighted_matrix_condition_add_2 directional_valuation h_loc_10033).symm

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11.PrimeMeasure_8.ResidueClasses

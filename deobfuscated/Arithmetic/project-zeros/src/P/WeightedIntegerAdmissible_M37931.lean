module
public import P.SignedLevelBlockLift_M87529

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ModularMatrixSupport
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

section ParameterFamilyControl

variable {p : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)}

private theorem scalar_step_matrix_zero {R : Type*} [CommRing R] (r : ℕ) : scalar_step_matrix r (0 : R) = 1 := by
  ext i l
  simp only [scalar_step_matrix, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp
  · rcases lt_or_gt_of_ne (fun e : (l : ℕ) = i => h (Fin.ext e.symm)) with hl | hl
    · simp [Nat.choose_eq_zero_of_lt hl]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]

private theorem power_series_lift_zero_eq_self {n r : ℕ} (x : Fin (r + 1) → ZMod (p ^ n)) :
    exists_unique_power_series_lift ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [exists_unique_power_series_lift, scalar_step_matrix_zero]

private theorem index_finsupp_apply_coe (r : ℕ) (l : Fin (r + 1)) : finite_integer_weights r (l : ℕ) = l := by
  unfold finite_integer_weights
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem neg_index_weight_bound (r m : ℕ) (α : Fin (r + 1)) :
    (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ weighted_bounds_of_coefficients p m (-finite_integer_weights r) (-(α : ℤ)) := by
  unfold weighted_bounds_of_coefficients
  simp only [lie_preservation_equations]
  refine Finsupp.single_mem_supported _ _ ?_
  show (-finite_integer_weights r) (α : ℕ) = -(α : ℤ)
  rw [Finsupp.neg_apply, index_finsupp_apply_coe]

private theorem weighted_equation_coordinate (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    finsupp_integer_weight_compatibility (-finite_integer_weights r) (homogeneous_gluing_base_change (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => homogeneous_gluing_base_change (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) i ⊓ weighted_bounds_of_coefficients p m _ d)
    (-(α : ℤ)))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (neg_index_weight_bound r m α)))

private theorem weighted_integer_admissible (m : ℕ) (a : ℕ) : matrix_absolute_value_condition_1 (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m) := by
  rw [primitive_iff_reduction_ne_zero]
  intro h
  have h1 := congrArg (fun b => b a) h
  simp [reduce_finsupp_mod_prime, lie_preservation_equations, admissible_ray_of_local_bounds] at h1

private theorem weighted_condition_sum {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Sig_100 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.weighted_witt_matrix_condition (u α)) : N.weighted_witt_matrix_condition (prime_power_fiber_scaling_finset_sum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.weighted_witt_matrix_condition (u α)) → N.weighted_witt_matrix_condition ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.adj_100.weighted_matrix_condition_smul_2 N.adj_100.weighted_matrix_condition_self 0
    | cons a l ih =>
      intro hl
      exact N.adj_100.weighted_matrix_condition_add_2 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem cone_map_sum {M : Fin_101.{0} (padic_matrix_set_transform p)} {φ : Ω.toint_102.Hom M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => simp [Fin_101.cone_map_zero]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, Fin_101.map_binary_sum, ih]

private theorem adjacent_weight_sub {r : ℕ} {U : Set ℝ} (hUI : U ⊆ ima_100 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    com_125.mat_100 p (eq_zero_of_forall_lie_eq_zero c U α j - eq_zero_of_forall_lie_eq_zero c U α (j + 1)) = (c α j - c α (j + 1)) • recursive_weight_bound U := by
  funext μ
  simp only [com_125.mat_100, eq_zero_of_forall_lie_eq_zero, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [Ari_102.Pri_101.recursive_weight_bound, hμ]

end ParameterFamilyControl

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ)

theorem affine_coefficient_level_step (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : coefficient_level_condition (m + 1) y) :
    Mri_100.weighted_witt_matrix_condition (indexed_signed_level_realization hφ (X := X) r).up (indexed_signed_level_realization hφ (X := X) r).exi_145
      (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term ι r α ω) 0) := by
  classical
  have hγ : InseparableResidueComparison p (recursive_weight_bound U) := residue_comparison_of_measurable_subset hU.measurableSet hUI
  have h_le_267 : (X.sq_box_card_le_pow (-finite_integer_weights r)).weighted_witt_matrix_condition (prime_power_fiber_scaling_finset_sum Finset.univ fun α : Fin (r + 1) =>
      prime_power_fiber_scaling_finset_sum (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (homogeneous_gluing_base_change (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) (j + 1))) :=
    weighted_condition_sum _ _ _ fun α _ => weighted_condition_sum _ _ _ fun j _ =>
      (X.sq_box_card_le_pow _).adj_100.weighted_matrix_condition_smul_2 (X.weighted_matrix_condition_of_integer_weight (.inl (homogeneous_base_change_fg _ _)) (weighted_equation_coordinate r m α (j + 1))) _
  have h_loc_2541 : Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (prime_power_fiber_scaling_finset_sum Finset.univ fun α : Fin (r + 1) =>
      prime_power_fiber_scaling_finset_sum (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (homogeneous_gluing_base_change (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) (j + 1))) =
      theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term ι r α ω) 0 := by
    rw [cone_map_sum]
    unfold theta_signed_value com_125.Cone.homogeneous_mem_span_of_degree_gt
    congr 1
    funext α
    rw [cone_map_sum]
    unfold com_125.sum_filtration_increments prime_power_fiber_scaling_finset_sum
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (homogeneous_gluing_base_change (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : matrix_absolute_value_condition_1 (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) := weighted_integer_admissible m _
    have hE : (fun ω => exists_unique_power_series_lift ((0 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => derivation_minor_term ι r l ω) α) =
        exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) := by
      funext ω
      rw [power_series_lift_zero_eq_self]
      rfl
    rw [Fin_101.map_cone_smul, hX (homogeneous_gluing_base_change (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) (j + 1)) (Or.inl hN), S.submodule_constructions_eq_of_fg hN, S.gluing_component_eq_comparison hγ hu hj',
      adjacent_weight_sub hUI, ← S.eisenstein_series_scale hγ _ hj' (uniformization_of_residue_condition (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm
  rw [← h_loc_2541]
  exact (PrimeLocalAnalysis.map_weighted_matrix_condition φ (hφ Unit)).2 h_le_267

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ModularMatrixSupport

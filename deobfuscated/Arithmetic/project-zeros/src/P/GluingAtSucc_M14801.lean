module
public import P.BoxGluingCoordinate_M27275
public import P.PairingResidueWeights_M05742
public import P.SubmodulePreorder_M44948
public import P.MapFieldElement_M13273
public import P.FinsetSumCharacterCongr_M94857
public import P.ReduceLieEquation_M12329
public import P.ExistsBoundAfterMatrixMap_M75375
public import P.MatrixFamilyPairingComm_M10674
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
public import P.SumNormDbarSqEqZeroOfNotMemTsupport_M33825
public import P.ExistsComplementOfEquivariant_M81277
public import P.CompareLocalMeasureProfiles_M75316

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeCountingMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p m : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem gluing_at_succ (v : weighted_polynomial_submodule_of_lattice_pairs p m) : Ari_102.Pri_101.homogeneous_gluing_base_change v (m + 1) = map_aeval_eq_zero_of_ker_le v := by
  unfold Ari_102.Pri_101.homogeneous_gluing_base_change
  simp

omit [Fact p.Prime] in
theorem gluing_base_change_zero (v : weighted_polynomial_submodule_of_lattice_pairs p m) : Ari_102.Pri_101.homogeneous_gluing_base_change v 0 = ⊥ := by
  unfold Ari_102.Pri_101.homogeneous_gluing_base_change
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

omit [Fact p.Prime] in
theorem lie_equations_mem_linearized_chart (l : ℕ) : MatrixSplittingConditions (1 : fib_100 p m) (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold exists_rational_shift_diagonal
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation, gluing_at_succ]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation, gluing_at_succ]
    · simp [h, gluing_base_change_zero]

theorem power_series_lift_zero {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : exists_unique_power_series_lift (0 : R) Z = Z := by
  funext i
  simp only [exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem bilinear_form_zero_right_2 {X : Type*} [MetricSpace X] [MetricCone X] (z : X) : matrix_family_bilinear_form z (0 : X) = 0 := by
  simp [matrix_family_bilinear_form, isi_100]

theorem sum_single_apply_1 {r : ℕ} (b : Fin (r + 1) → ℕ) (l : ℕ) :
    (∑ i : Fin (r + 1), Finsupp.single (i : ℕ) (b i : ℤ)) l =
      ∑ i : Fin (r + 1), if (i : ℕ) = l then (b i : ℤ) else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem map_finset_sum_character_1 {R : Type} [CommRing R] {M N : Fin_101.{0} R} (φ : M.toint_102.Hom N.toint_102)
    (h : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) {σ : Type} (s : Finset σ)
    (u : σ → M.F) : Fin_101.map_mem_cone_of_maps_generators φ h (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun l => Fin_101.map_mem_cone_of_maps_generators φ h (u l) := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => simp [Fin_101.cone_map_zero]
  | cons l L ih => simp [Fin_101.map_binary_sum, ih]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeCountingMeasure_2

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ)

theorem theta_signed_value_succ (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (b : Fin (r + 1) → ℕ) :
    theta_signed_value S (m + 1) (fun i => b i • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) (fun ω α => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) 0 =
      Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ))).up := by
  classical
  have hpf : InseparableResidueComparison p (recursive_weight_bound U) := ok.pf
  have h_loc_5357 := S.additive_pairing_cone_of_witt_image ok (ι := ι) (1 : fib_100 p m)
  have hmem : ∀ (c : ℝ≥0) (l : ℕ), c • S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) ∈
      {y | Cone (S.blo_106 (recursive_weight_bound U) lam ι '' {N | MatrixSplittingConditions (1 : fib_100 p m) N}) y} := fun c l =>
    Cone.smul c (Cone.gen ⟨_, PrimeCountingMeasure_2.lie_equations_mem_linearized_chart l, rfl⟩)
  have h_loc_3813 : ∀ α : Fin (r + 1), com_125.sum_filtration_increments S (m + 1) (b α • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))
      (fun ω => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) = ((b α : ℕ) : ℝ≥0) • S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
    intro α
    have hE : siegel_uniformization_1 (fun ω => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) := lie_equations_uniformization
    have htop : S.G (com_125.mat_100 p ((b α • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) m -
        (b α • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) (m + 1))) (m + 1) (m + 1) (fun ω => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) =
        ((b α : ℕ) : ℝ≥0) • S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
      have e1 : com_125.mat_100 p ((b α • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) m -
          (b α • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) (m + 1)) = ((b α : ℕ) : ℝ≥0) • recursive_weight_bound U := by
        funext μ
        by_cases hμ : μ ∈ U
        · simp [com_125.mat_100, com_125.Cone.pri_103, Set.indicator_of_mem (hUI hμ), nsmul_eq_mul]
        · have h0 : recursive_weight_bound U μ = 0 := Set.indicator_of_notMem hμ _
          simp [com_125.mat_100, com_125.Cone.pri_103, Set.indicator_apply, h0]
      rw [e1, S.eisenstein_series_scale hpf _ le_rfl hE, ← S.gluing_component_eq_comparison hpf weighted_integer_admissible le_rfl, PrimeCountingMeasure_2.gluing_at_succ,
        S.submodule_constructions_eq_of_fg (Submodule.fg_span_singleton _)]
    unfold com_125.sum_filtration_increments
    rw [h_loc_5357.sum_character_eq_single (a := m) (Finset.self_mem_range_succ m) (by rw [htop]; exact hmem _ _)
      (fun j hj hjm => ?_)]
    · exact htop
    · have hj' : j < m := by
        have := Finset.mem_range.1 hj
        omega
      have e0 : com_125.mat_100 p ((b α • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) j -
          (b α • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) (j + 1)) = (0 : ℝ≥0) • recursive_weight_bound U := by
        funext μ
        simp [com_125.mat_100, com_125.Cone.pri_103, hj', hj'.le, show j + 1 < m + 1 by omega]
      rw [e0, S.eisenstein_series_scale hpf _ (by omega) hE, MetricCone.zero_smul']
  have hL : theta_signed_value S (m + 1) (fun i => b i • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))
      (fun ω α => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) 0 =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α : Fin (r + 1) => ((b α : ℕ) : ℝ≥0) • S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
    unfold theta_signed_value com_125.Cone.homogeneous_mem_span_of_degree_gt
    simp only [Int.cast_zero, PrimeCountingMeasure_2.power_series_lift_zero]
    exact congrArg _ (funext h_loc_3813)
  set k : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ) with h_arg_1200
  have hk : ∀ l, 0 ≤ k l := by
    intro l
    rw [h_arg_1200, PrimeCountingMeasure_2.sum_single_apply_1]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hR : Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow k).up =
      prime_power_fiber_scaling_finset_sum k.support fun l => ((k l).toNat : ℝ≥0) • S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
    rw [lie_equations_linearized_chart X hk, PrimeCountingMeasure_2.map_finset_sum_character_1]
    refine finset_sum_character_congr_1 fun l _ => ?_
    rw [Fin_101.map_cone_smul, hX _ (Or.inl (Submodule.fg_span_singleton _))]
  rw [hL, hR]
  refine h_loc_5357.ext (h_loc_5357.finset_sum_mem_cone fun α _ => hmem _ _) (h_loc_5357.finset_sum_mem_cone fun l _ => hmem _ _) fun z hz => ?_
  rw [h_loc_5357.sum_bilinear_form_le hz fun α _ => hmem _ _, h_loc_5357.sum_bilinear_form_le hz fun l _ => hmem _ _]
  have hkv : ∀ l, k l = if h : l < r + 1 then (b ⟨l, h⟩ : ℤ) else 0 := by
    intro l
    rw [h_arg_1200, PrimeCountingMeasure_2.sum_single_apply_1]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨l, h⟩]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro e
        exact hi (Fin.ext e)
      · simp
    · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have hsub : k.support ⊆ Finset.range (r + 1) := by
    intro l hl
    rw [Finsupp.mem_support_iff, hkv] at hl
    rw [Finset.mem_range]
    by_contra h
    exact hl (dif_neg h)
  rw [Finset.sum_subset hsub ?_, Finset.sum_range]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [hkv, dif_pos α.isLt]
    simp
  · intro l _ hl
    rw [Finsupp.notMem_support_iff.1 hl]
    simp [MetricCone.zero_smul', PrimeCountingMeasure_2.bilinear_form_zero_right_2]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8

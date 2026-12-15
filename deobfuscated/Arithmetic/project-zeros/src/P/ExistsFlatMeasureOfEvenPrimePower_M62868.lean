module

public import P.PairingResidueWeights_M05742
public import P.SubmodulePreorder_M44948
public import P.DistLeOfObservableFamilyClose_M80661
public import P.LargeParameterBoundAdd_M25209
public import P.ConstantRadiusFamilyEstimate_M39815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeSumMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ} {ζ : Ari_102.number_field_zeta_condition.IndependentSum W n} {ξ : local_measure_index W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

section DisjointPrimeBlocks

theorem exists_flat_measure_of_even_prime_power {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) :
    ∃ (g : ℕ → residue_coordinate_space) (I : ℕ → Finset prime_measure_index), Pairwise (fun i j => Disjoint (I i) (I j)) ∧
      ∀ i, DependsOn (prime_power_lift_condition_reindex (g i) Z) (I i : Set prime_measure_index) := by
  choose f J blo_104 h_linIndep_45 using fun K : Finset prime_measure_index => FiniteMeasureModels.exists_disjoint_dependency_set int_109 K
  let acc : ℕ → Finset prime_measure_index := fun k => Nat.rec ∅ (fun _ A => A ∪ J A) k
  refine ⟨fun i => f (acc i), fun i => J (acc i), ?_, fun i => h_linIndep_45 _⟩
  have hsub : ∀ i j, i < j → J (acc i) ⊆ acc j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      show J (acc i) ⊆ acc j ∪ J (acc j)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact (ih h).trans Finset.subset_union_left
      · subst h
        exact Finset.subset_union_right
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (blo_104 (acc j)).mono_left (hsub i j h)
  · exact ((blo_104 (acc i)).mono_left (hsub j i h)).symm

theorem exists_matching_parameter_prefix {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ k < N, u k = v k) :
    ∀ K ≤ N, PrimeLocalAnalysis.large_parameter_bound_add u K = PrimeLocalAnalysis.large_parameter_bound_add v K := by
  intro K hK
  induction K with
  | zero => rfl
  | succ K ih =>
    show PrimeLocalAnalysis.large_parameter_bound_add u K ⊞₂ u K = PrimeLocalAnalysis.large_parameter_bound_add v K ⊞₂ v K
    rw [ih (by omega), h K (by omega)]

end DisjointPrimeBlocks

theorem integer_submatrix_factorization {ρ : Type} [Fintype ρ] [DecidableEq ρ] (hξ : SumPullbackCompatibility ζ ξ κ) {w : Matrix ι ι (witt_vector_ring p)}
    (hw : IntegralDifferentialBasis w) {M : Matrix ρ ρ (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) (e : ι ↪ ρ) (L : Matrix ι ρ ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → witt_vector_ring p))
    (Z : ρ → characteristic_locus → ZMod (p ^ n)) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (Y : ι → characteristic_locus → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (h_mem_1021 : siegel_uniformization_1 fun ω α => Y α ω)
    (b : ρ × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (analytic_polynomial_condition_of_special_linear : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have h_mem_505 : siegel_uniformization_1 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact h_mem_1021
  have positive_matrix_family_data := hξ.pull Z L w a int_109 h_mem_505 hw
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at positive_matrix_family_data
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b int_109 hM analytic_polynomial_condition_of_special_linear, hML, hb, positive_matrix_family_data]

theorem xi_mem_polar_cone (hξ : SumPullbackCompatibility ζ ξ κ) {w : Matrix ι ι (witt_vector_ring p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0)
    {E : characteristic_locus → ι → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : mem_polar_cone_1 (ξ (fun α ω => E ω α) w a) := by
  have h_loc_15996 : IntegralDifferentialBasis w := ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det hw
  obtain ⟨g, I, hdisj, h_linIndep_45⟩ := exists_flat_measure_of_even_prime_power hE.1
  have h_mem_832 : ∀ i, g i • ξ (fun α ω => E ω α) w a = ξ (fun α ω => prime_power_lift_condition_reindex (g i) E ω α) w a := fun i =>
    hξ.modular_action_equivariance (fun α ω => E ω α) w a (g i) hE h_loc_15996
  refine mem_polar_cone_of_orthogonal_sums g fun N => ?_
  let NaturalMatrixEmbedding : Fin (N + 1) → characteristic_locus → ι → ZMod (p ^ n) := fun i => prime_power_lift_condition_reindex (g i) E
  have h_loc_3752 : siegel_uniformization_1 fun ω (i : Fin (N + 1)) => NaturalMatrixEmbedding i ω :=
    joint_iff_marginals_and_independence.2 ⟨fun i => siegel_uniformization_1.prime_power_lift_condition_reindex hE _, FiniteMeasureModels.independent_of_disjoint_dependencies (I := fun i : Fin (N + 1) => I i)
      (fun i => h_linIndep_45 i) fun i j hij => hdisj (Fin.val_injective.ne hij)⟩
  let Y : ι × Fin (N + 1) → characteristic_locus → ZMod (p ^ n) := fun q ω => NaturalMatrixEmbedding q.2 ω q.1
  have hY : siegel_uniformization_1 fun ω q => Y q ω :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3752
      ⟨fun F q => F q.2 q.1, fun G i α => G (α, i), fun F => rfl, fun G => rfl⟩
  let OrbitChartFamily : Matrix (ι × Fin (N + 1)) (ι × Fin (N + 1)) (witt_vector_ring p) := Matrix.blockDiagonal fun _ => w
  have h_le_6269 : IntegralDifferentialBasis OrbitChartFamily := ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det
    (by rw [Matrix.det_blockDiagonal, Finset.prod_const]; exact hw.pow _)
  let bilinear_operation_bound : ℕ → (ι × Fin (N + 1)) × Fin n → ℝ≥0 := fun k q => if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0
  have exi_115 : ∀ k (hk : k < N + 1), ξ Y OrbitChartFamily (bilinear_operation_bound k) = g k • ξ (fun α ω => E ω α) w a := by
    intro k hk
    rw [h_mem_832 k]
    set t : Fin (N + 1) := ⟨k, hk⟩
    refine integer_submatrix_factorization hξ h_loc_15996 h_le_6269 (Function.Embedding.sectL ι t)
      (Matrix.of fun α q => if q = (α, t) then 1 else 0) ?_ Y hY _ ?_ (siegel_uniformization_1.prime_power_lift_condition_reindex hE (g k)) (bilinear_operation_bound k) a ?_
      fun q => if_pos rfl
    · refine Matrix.ext fun α q => ?_
      obtain ⟨β, j⟩ := q
      by_cases h : t = j
      · subst h
        simp [OrbitChartFamily, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
      · simp [OrbitChartFamily, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, h, Ne.symm h]
    · intro α ω
      simp [Y, NaturalMatrixEmbedding, t, Matrix.of_apply]
    · rintro ⟨⟨β, j⟩, l⟩ h
      show (if (j : ℕ) = k then a (β, l) else 0) = 0
      rw [if_neg]
      intro hj
      exact h ⟨β, Prod.ext rfl (Fin.ext hj.symm)⟩
  have house_zero_2 : ξ Y OrbitChartFamily 0 = 0 := by
    have h0 := hξ.smul Y OrbitChartFamily 0 0 hY h_le_6269
    rw [zero_smul, MetricCone.zero_smul'] at h0
    exact h0
  have hsum : ∀ K, ξ Y OrbitChartFamily (∑ k ∈ Finset.range K, bilinear_operation_bound k) = PrimeLocalAnalysis.large_parameter_bound_add (fun k => ξ Y OrbitChartFamily (bilinear_operation_bound k)) K := by
    intro K
    induction K with
    | zero => rw [Finset.sum_range_zero, house_zero_2]; rfl
    | succ K ih =>
      rw [Finset.sum_range_succ, hξ.add Y OrbitChartFamily _ _ hY h_le_6269, ih]
      rfl
  have h_loc_2977 : matrix_family_bilinear_form (ξ Y OrbitChartFamily (∑ k ∈ Finset.range N, bilinear_operation_bound k)) (ξ Y OrbitChartFamily (bilinear_operation_bound N)) = 0 := by
    rw [hξ.gram Y OrbitChartFamily _ _ hY h_le_6269]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => ?_
    simp only [number_field_zeta_condition.sum_100]
    split_ifs with h
    · by_cases hN : (q'.1.2 : ℕ) = N
      · have h0 : (∑ k ∈ Finset.range N, bilinear_operation_bound k) q = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun k hk => ?_
          show (if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0) = 0
          rw [if_neg]
          rw [h, hN]
          exact (Finset.mem_range.1 hk).ne'
        rw [h0]
        simp
      · have h0 : bilinear_operation_bound N q' = 0 := if_neg hN
        rw [h0]
        simp
    · simp
  have hL : PrimeLocalAnalysis.large_parameter_bound_add (fun i => g i • ξ (fun α ω => E ω α) w a) N =
      ξ Y OrbitChartFamily (∑ k ∈ Finset.range N, bilinear_operation_bound k) := by
    rw [hsum N]
    exact exists_matching_parameter_prefix (N := N) (fun k hk => (exi_115 k (by omega)).symm) N le_rfl
  rw [hL, ← exi_115 N (Nat.lt_succ_self N)]
  exact h_loc_2977

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeSumMeasure

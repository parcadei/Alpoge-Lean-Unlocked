module
public import P.ResidueDigitFamily_M61790
public import P.FinsetSumMemCone_M67075
public import P.PairingResidueWeights_M05742
public import P.MatrixFactorZero_M50049
public import P.LocalMeanSquareBound_M94726
public import P.MeasurableBoundedOfFamilyBound_M74270
public import P.ExistsChartForParameterFiber_M82390
public import P.DistLeOfRareResidueError_M99724
public import P.SquareCornerFamilyBound_M25964
public import P.MeasurableBoundedOne_M83477
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.SquareCornerBounds_M41576
public import P.FinsetSumCharacterCongr_M50030
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.SumCharacterMap_M52599
public import P.FinsetSumCharacterCongr_M94857
public import P.RealPlaceFactorCongr_M90316

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ResidueAverages
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {r n : ℕ}

variable (S : DerivationEmbeddingInvariance D)

omit [W.IsDense] in
private theorem character_sum_condition {Ξ h_arg_3910 : W.M.F} (h : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (u i)) : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have hl : ∀ i ∈ s.toList, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.weighted_condition_const 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.weighted_matrix_condition_add_2 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem diagonal_square_corner_bounds (Ξ x : W.M.F) : PrimeLocalAnalysis.SquareCornerBounds Ξ x x :=
  le_antisymm ((projected_distance_le_dist Ξ x x).trans (by simp)) (matrix_weight_nonneg Ξ x x)

private theorem uniformization_row_sum {R σ : Type} [CommRing R] [Fintype R] [Fintype σ] [DecidableEq σ]
    {X : characteristic_locus → σ → R} (hX : siegel_uniformization_1 X) (g : Matrix σ σ R) (k : σ) (hk : g k k = 1) :
    siegel_uniformization_1 fun ω => ∑ l, g k l * X ω l := by
  let f : (σ → R) →+ R :=
    { toFun := fun x => ∑ l, g k l * x l
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := by
    intro t
    refine ⟨Pi.single k t, ?_⟩
    simp [f, Pi.single_apply, hk]
  exact hX.comp (prime_condition_of_surjective f hf)

private theorem residue_zero_eq_cast {m : ℕ} (x : ZMod (p ^ (m + 1))) :
    admissible_ray_of_local_bounds p 0 x = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold admissible_ray_of_local_bounds
  rw [pow_zero, Nat.div_one]

omit [Fact p.Prime] in
private theorem measurable_coordinate_profile {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound m a) (i : ℕ) : measurable_bounded_on_fundamental_interval p (a i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm i, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB i μ⟩⟩

omit [Fact p.Prime] in
private theorem measurable_bounded_zero_1 : measurable_bounded_on_fundamental_interval p (0 : ℝ → ℝ≥0) :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

omit [Fact p.Prime] in
private theorem local_mean_zero : com_125.mat_100 p (0 : ℝ → ℝ≥0) = 0 := by
  funext μ; unfold com_125.mat_100; simp

theorem sign_order_family_estimate {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {Δ : Type} {Z' : characteristic_locus → Δ}
    (h_loc_13163 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (T : OnePoint (ZMod p) → SignOrderData r)
    (hT : ∀ v, sign_order_condition_1 n (T v)) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z' (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => optional_residue_weight S n (T v) Z (ℓ v) ⊞₂ y v) s) ≤
      isi_100 (real_place_factor p N (fun v => prime_power_fiber_scaling_finset_sum (Finset.range n) (fun j => marked_fiber_transform D (fun i => T v i j) (residue_digit_family_1 Z j) (ℓ v)) ⊞₂
        y v) s) := by
  classical
  rcases n with _ | m
  · have h0 : ∀ v, optional_residue_weight S 0 (T v) Z (ℓ v) ⊞₂ y v =
        prime_power_fiber_scaling_finset_sum (Finset.range 0) (fun j => marked_fiber_transform D (fun i => T v i j) (residue_digit_family_1 Z j) (ℓ v)) ⊞₂ y v := by
      intro v
      have hc : ∀ (a : ℕ → ℝ → ℝ≥0) (X : characteristic_locus → ZMod (p ^ 0)), com_125.sum_filtration_increments S 0 a X = 0 := by
        intro a X
        simp [com_125.sum_filtration_increments, prime_power_fiber_scaling_finset_sum]
      have hz : ∀ (a : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (X : characteristic_locus → Fin (r + 1) → ZMod (p ^ 0)),
          com_125.Cone.homogeneous_mem_span_of_degree_gt S 0 a X = 0 := by
        intro a X
        exact PrimeIndexedMeasures.finset_sum_character_zero fun α _ => hc _ _
      have ht : optional_residue_weight S 0 (T v) Z (ℓ v) = 0 := by
        rcases ℓ v with _ | u
        · exact hz _ _
        · exact hz _ _
      have hb : (prime_power_fiber_scaling_finset_sum (Finset.range 0) fun j => marked_fiber_transform D (fun i => T v i j) (residue_digit_family_1 Z j) (ℓ v)) = 0 :=
        PrimeIndexedMeasures.finset_sum_character_zero (by simp)
      rw [ht, hb]
    exact le_of_eq (congrArg isi_100 (real_place_factor_congr_1 (fun v _ => h0 v) s))
  · have hp : 3 ≤ p := le_trans (by norm_num) S.meromorphic_data
    set E : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1)) := fun α ω => Z ω α with hE
    have h_loc_24243 : siegel_uniformization_1 fun ω α => E α ω := int_109
    obtain ⟨B, hB, h_mem_481⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_loc_24243 h_loc_13163
    obtain ⟨h_arg_3910, h_loc_8599, -, -, hoff, h_loc_10909⟩ := observable_family_polar_bounds (W := W) h_loc_24243 hB
    have hud : ∀ j < m + 1, siegel_uniformization_1 (residue_digit_family_1 Z j) := by
      intro j hj
      have h := PrimeResidueMeasures.siegel_uniformization_digits h_loc_24243
      let f : (Fin (r + 1) × Fin (m + 1) → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
        { toFun := fun x α => x (α, ⟨j, hj⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun z => ⟨fun q => z q.1, rfl⟩
      exact h.comp (prime_condition_of_surjective f hf)
    have h_loc_1352 : ∀ v i j, measurable_bounded_on_fundamental_interval p (T v i j) := fun v i j => measurable_coordinate_profile (hT v i) j
    have h_loc_13964 : ∀ v (w : marked_geometric_fiber), ∀ j < m + 1, mem_polar_cone_1 (marked_fiber_transform D (fun i => T v i j) (residue_digit_family_1 Z j) w) ∧
        bou_100 (residue_digit_family_1 Z j) (marked_fiber_transform D (fun i => T v i j) (residue_digit_family_1 Z j) w) :=
      fun v w j hj => marked_fiber_transform_bounded (hud j hj) (fun i => h_loc_1352 v i j) w
    have h_loc_21193 : ∀ v (w : marked_geometric_fiber), Mri_100.weighted_witt_matrix_condition (observable_family_value W (m + 1) E) h_arg_3910
        (prime_power_fiber_scaling_finset_sum (Finset.range (m + 1)) fun j => marked_fiber_transform D (fun i => T v i j) (residue_digit_family_1 Z j) w) := fun v w =>
      character_sum_condition h_loc_8599 _ _ fun j hj => h_loc_10909 j (Finset.mem_range.mp hj) _ (h_loc_13964 v w j (Finset.mem_range.mp hj)).2
    have h_loc_21568 : ∀ v (w : marked_geometric_fiber), mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum (Finset.range (m + 1)) fun j => marked_fiber_transform D (fun i => T v i j) (residue_digit_family_1 Z j) w) ∧
        bou_100 Z (prime_power_fiber_scaling_finset_sum (Finset.range (m + 1)) fun j => marked_fiber_transform D (fun i => T v i j) (residue_digit_family_1 Z j) w) := by
      intro v w
      obtain ⟨𝒦, h_loc_5357, hmem, h_loc_758⟩ := exists_marked_fiber_set (D := D) int_109 w
      exact h_loc_758 _ (h_loc_5357.finset_sum_mem_cone fun j hj => hmem _ (fun i => h_loc_1352 v i j) j (Finset.mem_range.mp hj))
    have h_loc_3471 : ∀ v (w : marked_geometric_fiber), PrimeLocalAnalysis.SquareCornerBounds (observable_family_value W (m + 1) E) (optional_residue_weight S (m + 1) (T v) Z w)
        (prime_power_fiber_scaling_finset_sum (Finset.range (m + 1)) fun j => marked_fiber_transform D (fun i => T v i j) (residue_digit_family_1 Z j) w) := by
      intro v w
      cases w with
      | none =>
        obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_marked_fiber_set (D := D) int_109 none
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := 1
        have coefficient_linear_map_3 : ∀ α, polynomial_expression_bound_map_of_monomials (g α) E = fun ω => Z ω α := by
          intro α
          funext ω
          simp [g, polynomial_expression_bound_map_of_monomials, Matrix.one_apply, hE]
        have hunif : ∀ α, siegel_uniformization_1 (polynomial_expression_bound_map_of_monomials (g α) E) := by
          intro α
          rw [coefficient_linear_map_3 α]
          exact int_109.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ (m + 1))) α)
            (fun t => ⟨fun _ => t, rfl⟩))
        have hut : ∀ i < m + 1, ∀ k, siegel_uniformization_1 fun ω => residue_digit_family_1 Z i ω k := fun i hi k =>
          (hud i hi).comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ => ZMod p) k) (fun t => ⟨fun _ => t, rfl⟩))
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => com_125.mat_100 p (T v (Fin.rev α) i)
        let x : Fin (r + 1) → W.M.F := fun α => com_125.sum_filtration_increments S (m + 1) (T v (Fin.rev α)) (polynomial_expression_bound_map_of_monomials (g α) E)
        have key := exists_chart_for_parameter_fiber h_loc_24243 g isUnit_one γ
          (fun α i => com_125.Cone.ResidueMeasure_2.measurable_bounded_of_family_bound (hT v (Fin.rev α)) i) x
          (fun α => com_125.Cone.ResidueMeasure_2.bounded_sum_filtration_increments_1 S (hT v (Fin.rev α)) (hunif α))
          (fun α => com_125.Cone.local_mean_square_bound S (hT v (Fin.rev α)) (hunif α)) hp
        have hx : prime_power_fiber_scaling_finset_sum Finset.univ x = optional_residue_weight S (m + 1) (T v) Z none := by
          simp only [x, coefficient_linear_map_3]
          rfl
        have hdl : ∀ α i, linear_combination_digit i (g α) E = fun ω => residue_digit_family_1 Z i ω α := by
          intro α i
          funext ω
          simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, residue_zero_eq_cast, g, Matrix.one_apply, apply_ite, residue_digit_family_1, hE]
        have hb : ∀ α, ∀ i < m + 1, D.indicator_transform_at_six (γ α i) (linear_combination_digit i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (fun k => by
            by_cases hk : k = Fin.rev α
            · subst hk
              simpa using h_loc_1352 v (Fin.rev α) i
            · simpa [Pi.single_eq_of_ne hk] using (measurable_bounded_zero_1 (p := p))) i hi
          have hs : marked_fiber_transform D (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (residue_digit_family_1 Z i) none =
              D.indicator_transform_at_six (γ α i) (linear_combination_digit i (g α) E) := by
            rw [hdl]
            simp only [marked_fiber_transform]
            rw [PrimeIndexedMeasures.sum_character_eq_single (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne (fun h => hk (Fin.rev_injective h)), local_mean_zero]
              exact D.exists_bounded_local_ideal_expansion (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := h_loc_5357.character_sum_comm (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.indicator_transform_at_six (γ α i) (linear_combination_digit i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [marked_fiber_transform, γ, hdl]
      | some u =>
        obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_marked_fiber_set (D := D) int_109 (some u)
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := scalar_step_matrix r (u : ZMod (p ^ (m + 1)))
        have hgU : IsUnit g := by
          rw [Matrix.isUnit_iff_isUnit_det]
          simp only [g, det_elementary_matrix_1]
          exact isUnit_one
        have coefficient_linear_map_3 : ∀ α, polynomial_expression_bound_map_of_monomials (g α) E = fun ω => exists_unique_power_series_lift (u : ZMod (p ^ (m + 1))) (Z ω) α := by
          intro α
          funext ω
          simp [g, polynomial_expression_bound_map_of_monomials, exists_unique_power_series_lift, Matrix.mulVec, dotProduct, hE]
        have hunif : ∀ α, siegel_uniformization_1 (polynomial_expression_bound_map_of_monomials (g α) E) := fun α =>
          uniformization_row_sum int_109 g α ((step_matrix_unitriangular (r := r) _).2 α)
        have hut : ∀ i < m + 1, ∀ k, siegel_uniformization_1 fun ω => exists_unique_power_series_lift (u : ZMod p) (residue_digit_family_1 Z i ω) k := by
          intro i hi k
          simpa [exists_unique_power_series_lift, Matrix.mulVec, dotProduct] using
            uniformization_row_sum (hud i hi) (scalar_step_matrix r (u : ZMod p)) k ((step_matrix_unitriangular (r := r) _).2 k)
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => com_125.mat_100 p (T v α i)
        let x : Fin (r + 1) → W.M.F := fun α => com_125.sum_filtration_increments S (m + 1) (T v α) (polynomial_expression_bound_map_of_monomials (g α) E)
        have key := exists_chart_for_parameter_fiber h_loc_24243 g hgU γ (fun α i => com_125.Cone.ResidueMeasure_2.measurable_bounded_of_family_bound (hT v α) i) x
          (fun α => com_125.Cone.ResidueMeasure_2.bounded_sum_filtration_increments_1 S (hT v α) (hunif α))
          (fun α => com_125.Cone.local_mean_square_bound S (hT v α) (hunif α)) hp
        have hx : prime_power_fiber_scaling_finset_sum Finset.univ x = optional_residue_weight S (m + 1) (T v) Z (some u) := by
          simp only [x, coefficient_linear_map_3]
          rfl
        have hdl : ∀ α i, linear_combination_digit i (g α) E = fun ω => exists_unique_power_series_lift (u : ZMod p) (residue_digit_family_1 Z i ω) α := by
          intro α i
          funext ω
          simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, residue_zero_eq_cast, g, scalar_step_matrix, exists_unique_power_series_lift, Matrix.mulVec, dotProduct, residue_digit_family_1, hE]
        have hb : ∀ α, ∀ i < m + 1, D.indicator_transform_at_six (γ α i) (linear_combination_digit i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single α (T v α i)) (fun k => by
            by_cases hk : k = α
            · subst hk
              simpa using h_loc_1352 v k i
            · simpa [Pi.single_eq_of_ne hk] using (measurable_bounded_zero_1 (p := p))) i hi
          have hs : marked_fiber_transform D (Pi.single α (T v α i)) (residue_digit_family_1 Z i) (some u) =
              D.indicator_transform_at_six (γ α i) (linear_combination_digit i (g α) E) := by
            rw [hdl]
            simp only [marked_fiber_transform]
            rw [PrimeIndexedMeasures.sum_character_eq_single (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne hk, local_mean_zero]
              exact D.exists_bounded_local_ideal_expansion (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := h_loc_5357.character_sum_comm (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.indicator_transform_at_six (γ α i) (linear_combination_digit i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [marked_fiber_transform, γ, hdl]
    have h_loc_19040 : ∀ v ∈ N, PrimeLocalAnalysis.SquareCornerBounds (observable_family_value W (m + 1) E) (optional_residue_weight S (m + 1) (T v) Z (ℓ v) ⊞₂ y v)
        ((prime_power_fiber_scaling_finset_sum (Finset.range (m + 1)) fun j => marked_fiber_transform D (fun i => T v i j) (residue_digit_family_1 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v wed_100
      refine (bilinear_le_of_corner_bounds h_loc_8599 (h_loc_21193 v (ℓ v)) (hoff _ ((hy v wed_100).exists_common_exceptional_integer h_mem_481)) (h_loc_3471 v (ℓ v))
        (diagonal_square_corner_bounds _ _)).2 ?_
      rw [bilinear_form_eq_zero_of_indep h_loc_13163 (h_loc_21568 v (ℓ v)).1 (h_loc_21568 v (ℓ v)).2 (hy v wed_100),
        bilinear_form_eq_zero_of_indep h_loc_13163 (residue_weight_mem_polar_cone S (hT v) int_109 (ℓ v)) (bounded_optional_residue_weight S (hT v) int_109 (ℓ v)) (hy v wed_100)]
    have h_le_267 : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition (observable_family_value W (m + 1) E) h_arg_3910
        ((prime_power_fiber_scaling_finset_sum (Finset.range (m + 1)) fun j => marked_fiber_transform D (fun i => T v i j) (residue_digit_family_1 Z j) (ℓ v)) ⊞₂ y v) :=
      fun v wed_100 => h_loc_8599.weighted_matrix_condition_add_2 (h_loc_21193 v (ℓ v)) (hoff _ ((hy v wed_100).exists_common_exceptional_integer h_mem_481))
    exact (square_corner_family_bound h_loc_8599 N h_le_267 h_loc_19040 s).1

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ResidueAverages

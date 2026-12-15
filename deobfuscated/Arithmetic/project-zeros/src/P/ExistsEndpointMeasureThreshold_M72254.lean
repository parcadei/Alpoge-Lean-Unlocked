module
public import P.EvalSumElimEqAlgebraMapMul_M24630

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularBlockMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12

variable {w : com_125.FlatUltrafilterModel}

theorem exists_endpoint_measure_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FiniteIndexData.lattice_point_condition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ X : characteristic_locus → Box Q, siegel_uniformization_1 X →
      isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y X) ≤
        √(∑ π, isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v =>
              siegel_family_product variable_change_equiv (fun i => (J (pair_coordinate e π i)).toEquivariantApproximation.toInv_100) (ν v)).Y
              (fun o i => X o (pair_coordinate e π i))) ^ 2 +
          ∑ i, isi_100 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
  refine ⟨c₁ + 4, ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi h_loc_12016 J k ν hν hk h_mem_1543
    h_arg_2908 σ' hσ1 h_loc_18522 h_loc_7430 hΛ R hR1 h_le_389 s hs h_le_8393 X hX
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have h_loc_6344 : sc.e ≤ (sc.T ^ c)⁻¹ := h_le_8075.1.1
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_6533 : (0 : ℝ) < σ' := by linarith
  have h_lt_439 : (0 : ℝ≥0) < σ' := by exact_mod_cast h_le_6533
  have matrix_comparison_of_local_data : 0 < k := by omega
  have h_le_7361 : Fintype.card (Pl ⊕ h_arg_11590) ≤ Fintype.card σ := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have h_loc_8922 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_loc_16607 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans h_loc_8922
  set M := max 1 (Fintype.card (Pl ⊕ h_arg_11590)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have h_loc_5358 : (M : ℝ) ≤ sc.G := by
    have : (M : ℝ) ≤ max 1 (Fintype.card σ : ℝ) := by
      rw [hM, Nat.cast_max, Nat.cast_one]
      exact max_le_max le_rfl (by exact_mod_cast h_le_7361)
    exact this.trans (max_le (by linarith) (by linarith))
  set R' := R / M with hR'
  have h_loc_4634 : Fintype.card (Pl ⊕ h_arg_11590) * R' ≤ R :=
    (Nat.mul_le_mul_right _ (le_max_right _ _)).trans (by rw [mul_comm]; exact Nat.div_mul_le_self R M)
  have h_le_5007 : R' ≤ R := Nat.div_le_self R M
  have h_le_1857 : 2 * sc.G ≤ (R' : ℝ) / σ' := by
    rw [le_div_iff₀ h_le_6533]
    have h_le_50 : 100 ≤ sc.G := by linarith
    have hlt : (R : ℝ) < R' * M + M := by exact_mod_cast Nat.lt_div_mul_add (by omega : 0 < M)
    have h1 : (R' : ℝ) * M ≤ R' * sc.G := mul_le_mul_of_nonneg_left h_loc_5358 (by positivity)
    have h2 : (σ' * sc.G ^ 4 - 1) * sc.G < (R' : ℝ) * sc.G := by nlinarith
    have h3 : (σ' : ℝ) * sc.G ^ 4 - 1 < R' := lt_of_mul_lt_mul_right h2 (by linarith)
    have differential_eq : 100 * sc.G ≤ sc.G ^ 2 := by nlinarith
    have integral_extension_eq : 2 * sc.G + 1 ≤ sc.G ^ 4 := by
      have : sc.G ^ 2 ≤ sc.G ^ 4 := by
        rw [show sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 by ring]
        nlinarith
      linarith
    have h4 : (σ' : ℝ) * (2 * sc.G + 1) ≤ σ' * sc.G ^ 4 := mul_le_mul_of_nonneg_left integral_extension_eq h_le_6533.le
    nlinarith
  set lift_period_matrix : ∀ α, Inv_100 w (ZMod (Q α)) := fun α => (J α).toEquivariantApproximation.toInv_100 with h_ne_zero_1153
  set X' : characteristic_locus → ∀ x, residue_block_type e Q x := fun o => filtration_estimate_of_indep e Q (X o) with h_arg_9343
  have hX' : siegel_uniformization_1 X' := uniform_box_image e hX
  have hUx : ∀ x, siegel_uniformization_1 (fun o => X' o x) := fun x => (joint_iff_marginals_and_independence.mp hX').1 x
  set z : Fin k → ∀ x, Inv_100 w (residue_block_type e Q x) := fun v => reindex_pair_coordinates e lift_period_matrix (ν v) with hz
  set o : ℝ := 2 * sc.e with ho
  have h_loc_1031 : ∀ v x, FiniteIndexData.wit_102 (z v x) ((R' : ℝ) / σ') o := by
    intro v x
    rcases x with π | j
    · exact siegel_product_stability (fun i => J (pair_coordinate e π i)) (ν v) h_le_1857
    · exact witt_complexity_div_scale (J (e (.inr j))) (by linarith [h_le_1857, hle_120, hT])
  have hA : (FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e lift_period_matrix (ν v)).Y X =
      (FiniteIndexData.has_100 hν (s, 1) σ' R fun v => Inv_100.wei_100 (z v)).Y X' := uniform_box_endpoint_bound e lift_period_matrix hν (s, 1) σ' R X hX
  have hB := FiniteIndexData.invariant_family_product_bound hν hs matrix_comparison_of_local_data h_lt_439 h_loc_4634 z h_loc_1031 X' hX'
  let F' : ∀ x, Inv_100 w (residue_block_type e Q x) := fun x => match x with
    | .inl π => FiniteIndexData.has_100 hν (s, 1) σ' R fun v => z v (.inl π)
    | .inr j => lift_period_matrix (e (.inr j))
  have h_loc_11613 : ∀ x, dist ((FiniteIndexData.has_100 hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
      ((F' x).Y (fun o => X' o x)) ≤ 4 * o + 22 / σ' := by
    intro x
    have h4 : 4 / (σ' : ℝ) ≤ 22 / σ' := div_le_div_of_nonneg_right (by norm_num) h_le_6533.le
    have h_le_1001 : 0 ≤ o := by positivity
    rcases x with π | j
    · have := FiniteIndexData.invariant_family_complexity hν hs matrix_comparison_of_local_data h_lt_439 h_le_5007 (fun v => z v (.inl π))
        (fun v => h_loc_1031 v (.inl π)) _ (hUx (.inl π))
      exact this.trans (by linarith)
    · have := FiniteIndexData.constant_square_corner_bounds hν hs matrix_comparison_of_local_data h_lt_439 (y := lift_period_matrix (e (.inr j))) (h_loc_1031 ⟨0, matrix_comparison_of_local_data⟩ (.inr j)) _
        (hUx (.inr j))
      exact this.trans (by linarith)
  have hBC : dist ((Inv_100.wei_100 fun x => FiniteIndexData.has_100 hν (s, 1) σ' R' fun v => z v x).Y X') ((Inv_100.wei_100 F').Y X') ≤
      Fintype.card (Pl ⊕ h_arg_11590) * (4 * o + 22 / σ') := by
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
    calc ∑ x ∈ Finset.univ, dist ((FiniteIndexData.has_100 hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
          ((F' x).Y (fun o => X' o x)) ≤ ∑ _x ∈ (Finset.univ : Finset (Pl ⊕ h_arg_11590)), (4 * o + 22 / σ') :=
          Finset.sum_le_sum fun x _ => h_loc_11613 x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_6028 : isi_100 ((Inv_100.wei_100 F').Y X') ^ 2 = ∑ x, isi_100 ((F' x).Y (fun o => X' o x)) ^ 2 := by
    rw [show (Inv_100.wei_100 F').Y X' = pointwise_sum_mem (Finset.univ : Finset (Pl ⊕ h_arg_11590)).toList
      (fun x => (F' x).Y (fun o => X' o x)) from rfl,
      bounded_list_of_coordinates hX' _ (fun x => (F' x).mean _ (hUx x)) (fun x => (F' x).fix _ (hUx x)) _
        (Finset.nodup_toList _), Finset.sum_map_toList]
  have hsum : ∑ x, isi_100 ((F' x).Y (fun o => X' o x)) ^ 2 =
      ∑ π, isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v =>
              siegel_family_product variable_change_equiv (fun i => (J (pair_coordinate e π i)).toEquivariantApproximation.toInv_100) (ν v)).Y
              (fun o i => X o (pair_coordinate e π i))) ^ 2 +
          ∑ i, isi_100 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 :=
    Fintype.sum_sum_type _
  have h_loc_20057 : isi_100 ((Inv_100.wei_100 F').Y X') = √(∑ π, isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v =>
                 siegel_family_product variable_change_equiv (fun i => (J (pair_coordinate e π i)).toEquivariantApproximation.toInv_100) (ν v)).Y
                 (fun o i => X o (pair_coordinate e π i))) ^ 2 +
          ∑ i, isi_100 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) := by
    rw [← hsum, ← h_loc_6028]
    exact (Real.sqrt_sq dist_nonneg).symm
  have hAB := hB
  have h_loc_16003 : isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e lift_period_matrix (ν v)).Y X) ≤
      isi_100 ((Inv_100.wei_100 F').Y X') + dist ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => Inv_100.wei_100 (z v)).Y X')
        ((Inv_100.wei_100 fun x => FiniteIndexData.has_100 hν (s, 1) σ' R' fun v => z v x).Y X') +
      dist ((Inv_100.wei_100 fun x => FiniteIndexData.has_100 hν (s, 1) σ' R' fun v => z v x).Y X') ((Inv_100.wei_100 F').Y X') := by
    rw [hA]
    show dist _ 0 ≤ dist _ 0 + _ + _
    linarith [dist_triangle ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => Inv_100.wei_100 (z v)).Y X')
      ((Inv_100.wei_100 fun x => FiniteIndexData.has_100 hν (s, 1) σ' R' fun v => z v x).Y X') 0,
      dist_triangle ((Inv_100.wei_100 fun x => FiniteIndexData.has_100 hν (s, 1) σ' R' fun v => z v x).Y X') ((Inv_100.wei_100 F').Y X') 0]
  have adj_101 : 0 < sc.T := by linarith
  have hfin : 12 * sc.T * (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := mul_inv_pow_le_inv_pow sc.T hT hc
  have h_mem_738 : (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h_le_7361
  have h_loc_67 : (0 : ℝ) ≤ Fintype.card (Pl ⊕ h_arg_11590) := by positivity
  have hlo_101 : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_arg_11590)) + Fintype.card (Pl ⊕ h_arg_11590) * (4 * o + 22 / σ') ≤
      (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
    have e1 : (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) * sc.e ≤ sc.T * (sc.T ^ c)⁻¹ :=
      mul_le_mul (h_mem_738.trans h_loc_16607) h_loc_6344 he0.le adj_101.le
    have e2 : 44 * (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) / σ' ≤ 60 * Fintype.card σ / σ' :=
      div_le_div_of_nonneg_right (by linarith) h_le_6533.le
    have spe_100 : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_arg_11590)) + Fintype.card (Pl ⊕ h_arg_11590) * (4 * o + 22 / σ') =
        12 * (Fintype.card (Pl ⊕ h_arg_11590) * sc.e) + 44 * Fintype.card (Pl ⊕ h_arg_11590) / σ' := by
      rw [ho]
      field_simp
      ring
    rw [spe_100]
    linarith
  calc isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e lift_period_matrix (ν v)).Y X)
      ≤ isi_100 ((Inv_100.wei_100 F').Y X') + ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_arg_11590)) +
          Fintype.card (Pl ⊕ h_arg_11590) * (4 * o + 22 / σ') := by linarith [h_loc_16003, hAB, hBC]
    _ ≤ _ := by rw [h_loc_20057]; linarith [hlo_101]

end ExtendedRiemannHypothesis_1.ModularBlockMeasures


module

public import P.PolynomialLocusNormSumBound_M98809
public import P.NonnegativeFamilyComparison_M72348
public import P.TraceLogCardBound_M29235
public import P.PrimeFamilyScaleEstimate_M43869
public import P.JointTraceResidueBound_M21828
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.ExistsUniformTraceBound_M30734

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ResiduePermutation

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {Dg : CommonMeasureFamily W}

theorem prime_modulus_trace_estimate (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance Dg) {n r : ℕ} [NeZero (p ^ n)] {ν Θ Λ D : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] [Fintype Λ] [DecidableEq Λ] [Fintype D] [DecidableEq D] {S : ℝ}
    (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁] (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × Λ) : ℝ) ≤ S) (X : Fin (r + 1) × ν → characteristic_locus → D → ZMod q₁)
    {T : characteristic_locus → Θ} (hU : siegel_uniformization_1 (exi_114 (fun o x => X x o) T)) (hH : H (exi_114 (fun o x => X x o) T) ≤ S ^ 2)
    (B : Fin (r + 1) → FilteredNilpotentGenerators)
    (hB : ∀ l, (B l).Is (exi_114 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).filtered_generator_condition fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o)
    (F₀ : Fin (r + 1) × ν → characteristic_locus → D → ZMod (p ^ n)) (Q : Fin (r + 1) × ν → characteristic_locus → D → Fin (q₁ / p ^ n))
    (h_loc_3372 : siegel_uniformization_1 (exi_114 (exi_114 (fun o x => F₀ x o) fun o x => Q x o) T))
    (hX : ∀ x j, thi_100 (fun o => (((X x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ ((p ^ n : ℕ) : ℝ) / q₁)
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (A : (Fin (r + 1) × ν) × Λ → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i, com_125.nonnegative_function_family_bound n (A i)) (ϱ : ℝ≥0) (h_le_309 : (ϱ : ℝ) ≤ S) (h_loc_1054 : ∀ i, ∀ μ ∈ ima_100 p, A i 0 μ ≤ ϱ)
    (u : (Fin (r + 1) × ν) × Λ → (ZMod (p ^ n))ˣ)
    (φ : (Fin (r + 1) × ν) × Λ → Θ → ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) →
      (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ i t (Y Y' : (Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) (derivation_order_submodule h_arg_9 : Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)),
      (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → derivation_order_submodule x = h_arg_9 x) → φ i t Y derivation_order_submodule = φ i t Y' h_arg_9) :
    dist (filtered_field_element W B ϱ (com_125.Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A fun o i =>
        (u i : ZMod (p ^ n)) * R (F₀ i.1 o) i.2 + φ i (T o) (fun j => R (F₀ j.1 o) j.2) fun x => Q x o))
      (com_125.Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A fun o i => R (F₀ i.1 o) i.2) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have exh_100 := log_card_equivariant_maps_le X hU hH
  have h_loc_4622 : ((p ^ n : ℕ) : ℝ) ≤ q₁ := by
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    push_cast
    nlinarith
  have hpq : p ^ n ≤ q₁ := by exact_mod_cast h_loc_4622
  have hpos : 0 < q₁ / p ^ n := Nat.div_pos hpq (Nat.pos_of_ne_zero (NeZero.ne _))
  have hpr := uniform_trace_entropy_bound hS hq₁ X hU hH F₀ Q h_loc_3372 hX
  have h_le_6254 := uniform_trace_entropy_refinement hpq X hU hH R
  have h_loc_12704 : S ^ (-78 : ℝ) ≤ S ^ (-77 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  set ThetaLevelHypotheses : Fin (r + 1) × ν → characteristic_locus → D → ZMod (p ^ n) := fun x o j => (((X x o j).val : ℕ) : ZMod (p ^ n))
    with h_ne_zero_818
  set h_loc_10924 : Fin (r + 1) × ν → characteristic_locus → D → Fin (q₁ / p ^ n) :=
    fun x o j => ⟨(X x o j).val / p ^ n % (q₁ / p ^ n), Nat.mod_lt _ hpos⟩ with hQx
  have h_mem_1440 : ∀ o, (∀ x j, X x o j = exists_approx_of_decomposition_invariant (p ^ n) q₁ (F₀ x o j) (Q x o j)) → ∀ x, ThetaLevelHypotheses x o = F₀ x o ∧ h_loc_10924 x o = Q x o := by
    intro o h x
    have hlt : ∀ j, (F₀ x o j).val + p ^ n * (Q x o j : ℕ) < q₁ := by
      intro j
      have h1 : (F₀ x o j).val < p ^ n := ZMod.val_lt _
      have h2 : (Q x o j : ℕ) + 1 ≤ q₁ / p ^ n := (Q x o j).isLt
      have h3 : p ^ n * (q₁ / p ^ n) ≤ q₁ := Nat.mul_div_le q₁ (p ^ n)
      nlinarith
    have com_102 : ∀ j, (X x o j).val = (F₀ x o j).val + p ^ n * (Q x o j : ℕ) := by
      intro j
      rw [h x j, exists_approx_of_decomposition_invariant, ZMod.val_natCast_of_lt (hlt j)]
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · show (((X x o j).val : ℕ) : ZMod (p ^ n)) = F₀ x o j
      rw [com_102 j, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · apply Fin.ext
      simp only [hQx, com_102 j]
      have hp : 0 < p ^ n := Nat.pos_of_ne_zero (NeZero.ne _)
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
        Nat.mod_eq_of_lt (Q x o j).isLt]
  have key := ResiduePermutation.nonnegative_family_comparison_1 (W := W) OrthogonalMatrixSplitting (rk := fun i : (Fin (r + 1) × ν) × Λ => i.1.1)
    hA h_loc_1054 B (fun l => exi_114 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) hB
    (fun l => exi_114 T (exi_114 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))
    (fun _ => S ^ (-14 : ℝ)) (fun _ => S ^ (-13 : ℝ))
    (fun l => trace_log_card_bound hS hq₁ X hU exh_100 F₀ Q h_loc_3372 hpr l)
    (V := fun o => (T o, fun x j => Q x o j)) (E := fun o i => R (F₀ i.1 o) i.2)
    (joint_trace_residue_bound_1 F₀ Q h_loc_3372 R)
    (fun l o o' h => by
      funext x
      have h2 := congrFun (congrArg (fun z => z.2.1) h) ⟨x.1.1, x.2⟩
      simp only at h2
      simp only [h2])
    (fun l => joint_trace_residue_comparison F₀ Q h_loc_3372 R l) u (fun i exists_uniform_fixed_space_bounds Y => φ i exists_uniform_fixed_space_bounds.1 Y exists_uniform_fixed_space_bounds.2)
    (fun x t Y Y' h => hφ x t.1 Y Y' t.2 t.2 h fun _ _ => rfl)
    (fun l x hx o o' h => by
      have hT : T o = T o' := congrArg Prod.fst h
      have hF : ∀ y : {y : Fin (r + 1) × ν // y.1 < l}, F₀ y o = F₀ y o' := fun y =>
        congrFun (congrArg (fun z => z.2.1) h) y
      have hQ : ∀ y : {y : Fin (r + 1) × ν // y.1 < l}, Q y o = Q y o' := fun y =>
        congrFun (congrArg (fun z => z.2.2) h) y
      simp only
      rw [hT]
      apply hφ
      · intro j hj
        simp only [hF ⟨j.1, lt_of_lt_of_le hj hx⟩]
      · intro y hy
        exact hQ ⟨y, lt_of_lt_of_le hy hx⟩)
    (fun l => by
      obtain ⟨y₀, hfix, hd⟩ := prime_family_scale_estimate (W := W) OrthogonalMatrixSplitting (σ := {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l})
        (fun α => hA α) (fun α => h_loc_1054 α) hS h_le_309 (joint_trace_residue_bound F₀ Q h_loc_3372 R u φ hφ l)
        (V := exi_114 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)
        (f := fun o (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
          (u i : ZMod (p ^ n)) * R (ThetaLevelHypotheses i.1.1 o) i.1.2 +
            φ i (T o) (fun j => if j.1.1 < l then R (ThetaLevelHypotheses j.1 o) j.2 else 0)
              fun x => if x.1 < l then h_loc_10924 x o else fun _ => ⟨0, hpos⟩)
        (hU.1.comp fun z => (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
        (by
          intro o o' h
          have hT : T o = T o' := congrArg Prod.fst h
          have hX' : ∀ y : Fin (r + 1) × ν, y.1 < l → X y o = X y o' := fun y hy =>
            congrFun (congrArg Prod.snd h) ⟨y, hy⟩
          have e1 : ∀ y : Fin (r + 1) × ν, y.1 < l → ThetaLevelHypotheses y o = ThetaLevelHypotheses y o' := fun y hy => by
            simp only [h_ne_zero_818, hX' y hy]
          have e2 : ∀ y : Fin (r + 1) × ν, y.1 < l → h_loc_10924 y o = h_loc_10924 y o' := fun y hy => by
            simp only [hQx, hX' y hy]
          have hY : (fun j : (Fin (r + 1) × ν) × Λ => if j.1.1 < l then R (ThetaLevelHypotheses j.1 o) j.2 else 0) =
              fun j => if j.1.1 < l then R (ThetaLevelHypotheses j.1 o') j.2 else 0 := by
            funext j
            split_ifs with hj
            · rw [e1 j.1 hj]
            · rfl
          have hQ' : (fun x : Fin (r + 1) × ν => if x.1 < l then h_loc_10924 x o else fun _ => (⟨0, hpos⟩ : Fin (q₁ / p ^ n))) =
              fun x => if x.1 < l then h_loc_10924 x o' else fun _ => ⟨0, hpos⟩ := by
            funext x
            split_ifs with hx
            · rw [e2 x hx]
            · rfl
          funext i
          simp only [hT, e1 i.1.1 i.2, hY, hQ'])
        ((Real.log_le_log (by exact_mod_cast Fintype.card_pos)
          (by
            rw [Fintype.card_fun, Fintype.card_fun]
            exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos (Fintype.card_subtype_le _))).trans h_le_6254)
        (le_trans (ModularMeasure_3.event_functional_mono fun o ho => by
          by_contra hc
          push_neg at hc
          apply ho
          funext i
          have hr := fun x => h_mem_1440 o hc x
          simp only [(hr i.1.1).1]
          congr 1
          apply hφ
          · intro j hj
            simp only [if_pos (lt_trans hj i.2), (hr j.1).1]
          · intro x hx
            simp only [if_pos (lt_trans hx i.2), (hr x).2]) (hpr.trans h_loc_12704))
      exact ⟨y₀, PrimeIndexedMeasures.evaluation_of_bounded_parameters (hB l) hfix, hd⟩)
    (fun l => by
      obtain ⟨z₀, hfix, hd⟩ := prime_family_scale_estimate (W := W) OrthogonalMatrixSplitting (σ := {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1})
        (fun α => hA α) (fun α => h_loc_1054 α) hS h_le_309 (siegel_uniformization_1.exists_level_three_translate (joint_trace_residue_comparison F₀ Q h_loc_3372 R l))
        (V := fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o)
        (f := fun o (i : {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1}) => R (ThetaLevelHypotheses i.1.1 o) i.1.2)
        (hU.1.comp fun z (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => z.1 x.1)
        (by
          intro o o' h
          funext i
          have hX' := congrFun h ⟨i.1.1, i.2⟩
          simp only at hX'
          simp only [h_ne_zero_818, hX'])
        ((Real.log_le_log (by exact_mod_cast Fintype.card_pos)
          (by
            rw [Fintype.card_fun, Fintype.card_fun]
            exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos (Fintype.card_subtype_le _))).trans h_le_6254)
        (le_trans (ModularMeasure_3.event_functional_mono fun o ho => by
          by_contra hc
          push_neg at hc
          apply ho
          funext i
          simp only [(h_mem_1440 o hc i.1.1).1]) (hpr.trans h_loc_12704))
      exact ⟨z₀, bou_100.exists_common_exceptional_integer hfix (hoff l), hd⟩)
  refine key.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_le_3817 : (ϱ : ℝ) * S ^ (-14 : ℝ) ≤ S ^ (-13 : ℝ) := by
    have : S ^ (-13 : ℝ) = S * S ^ (-14 : ℝ) := by
      rw [show (-13 : ℝ) = 1 + (-14) by norm_num, Real.rpow_add hS0, Real.rpow_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right h_le_309 (by positivity)
  push_cast
  nlinarith [Real.rpow_nonneg hS0.le (-13 : ℝ)]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds

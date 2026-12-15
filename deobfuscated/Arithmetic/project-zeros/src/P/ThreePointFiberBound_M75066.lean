module
public import P.SignOrderSmulEq_M28128
public import P.SignOrderSmulOfBounds_M65160
public import P.SquareCornerBounds_M08298
public import P.UniformizationReindex_M81307
public import P.IndepConstOfLoc_M06101
public import P.PairingResidueWeights_M05742
public import P.PolynomialExpressionBoundMapOfMonomial_M47207

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}

theorem three_point_fiber_bound (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] (L : 𝔅 → Non_100 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v)
    (hhi : ∀ b j μ, μ ∉ real_parameter_region (L b).a → (L b).b j μ = 0 ∧ (L b).c j μ = 0)
    {E : characteristic_locus → 𝔅 × Fin (r + 1) → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (s : marked_geometric_fiber) :
    dist (real_place_factor p N (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun b =>
        optional_residue_weight S n ((L b).a • sign_order_of_bounds r (L b).b (L b).c) (fun o l => E o (b, l)) (ℓ v)) (s.exists_multiple_of_eigenvalue_mem p))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun b => optional_residue_weight S n (sign_order_data_of_two_families r (L b).a (L b).b (L b).c) (fun o l => E o (b, l)) s) ≤
      (Fintype.card 𝔅 : ℝ) * Real.sqrt (prime_measure_bound_2 p r n) := by
  classical
  have hX : ∀ b, sign_order_condition_1 n ((L b).a • sign_order_of_bounds r (L b).b (L b).c) := fun b => by
    have hb : com_125.nonnegative_function_family_bound n (L b).b := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).nonnegative_family_bound_at_b
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).generation_degree_le.trans hm')⟩
    have hc : com_125.nonnegative_function_family_bound n (L b).c := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).nonnegative_family_bound_at_c
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).generation_degree_le.trans hm')⟩
    exact ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModulus_1.sign_order_smul_of_bounds (L b).a hb hc
  have h_le_452 : ∀ b, siegel_uniformization_1 (fun o (i : Fin (r + 1)) => E o (b, i)) := fun b => by
    let φ : (𝔅 × Fin (r + 1) → ZMod (p ^ n)) →+ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x i => x (b, i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hφ : Function.Surjective φ := fun y => ⟨fun x => if x.1 = b then y x.2 else 0, by
      funext i
      simp [φ]⟩
    exact ExtendedRiemannHypothesis_1.FiniteIndexData.uniformization_comp_1 (ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12.padic_condition_of_surjective φ hφ) E hE
  have h_loc_24041 := ((joint_iff_marginals_and_independence (E := fun x o => E o x)).1 hE).2
  have key : ∀ l : List 𝔅, l.Nodup →
      dist (real_place_factor p N (fun v => (l.map fun b =>
          optional_residue_weight S n ((L b).a • sign_order_of_bounds r (L b).b (L b).c) (fun o i => E o (b, i)) (ℓ v)).foldr (· ⊞₂ ·) 0) (s.exists_multiple_of_eigenvalue_mem p))
        ((l.map fun b => optional_residue_weight S n (sign_order_data_of_two_families r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s).foldr (· ⊞₂ ·) 0) ≤
        (l.length : ℝ) * Real.sqrt (prime_measure_bound_2 p r n) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
      rw [Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.finite_point_modification_zero_1, dist_self]
    | cons b l ih =>
      intro hl
      have hbl : b ∉ l := (List.nodup_cons.1 hl).1
      have ih' := ih (List.nodup_cons.1 hl).2
      set Z' : characteristic_locus → 𝔅 × Fin (r + 1) → ZMod (p ^ n) := fun o x => if x.1 = b then 0 else E o x with hZ'
      have h_loc_4722 : ∀ β ∈ l, ∀ v, bou_100 Z' (optional_residue_weight S n ((L β).a • sign_order_of_bounds r (L β).b (L β).c) (fun o i => E o (β, i)) v) := by
        intro β hβ v
        have eva_108 : β ≠ b := fun h => hbl (h ▸ hβ)
        refine bou_100.mono (bounded_optional_residue_weight S (hX β) (h_le_452 β) v) fun o o' h => ?_
        funext i
        have := congrFun h (β, i)
        simpa [hZ', eva_108] using this
      have h_loc_10758 : ∀ (l' : List 𝔅) (g : 𝔅 → W.M.F), (∀ β ∈ l', bou_100 Z' (g β)) →
          bou_100 Z' ((l'.map g).foldr (· ⊞₂ ·) 0) := by
        intro l' g
        induction l' with
        | nil => intro _; exact fun g' _ => pri_109 g'
        | cons β l' ih2 =>
          intro hg
          have h1 := hg β (List.mem_cons_self ..)
          have h2 := ih2 fun γ hγ => hg γ (List.mem_cons_of_mem _ hγ)
          exact fun g' hg' => by
            show g' • (g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0) = g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0
            rw [smul_box_add, h1 g' hg', h2 g' hg']
      set y : OnePoint (ZMod p) → W.M.F := fun v => (l.map fun β =>
        optional_residue_weight S n ((L β).a • sign_order_of_bounds r (L β).b (L β).c) (fun o i => E o (β, i)) (ℓ v)).foldr (· ⊞₂ ·) 0 with hy
      have h_loc_1101 : ∀ v ∈ N, bou_100 Z' (y v) := fun v _ => h_loc_10758 l _ fun β hβ => h_loc_4722 β hβ (ℓ v)
      have hind : Indep (fun o (i : Fin (r + 1)) => E o (b, i)) Z' := by
        have hT := com_125.indep_pi_of_coordinatewise_1 h_loc_24041
          (A := fun x o => if x.1 = b then E o x else (0 : ZMod (p ^ n)))
          (B := fun x o => if x.1 = b then (0 : ZMod (p ^ n)) else E o x)
          (fun x o o' h => by simp only [h])
          (fun x o o' h => by simp only [h])
          (fun x => by
            by_cases hx : x.1 = b
            · simp only [hx, if_true]
              exact (com_125.indep_const_of_loc 0 (h_loc_24041.1 x)).symm
            · simp only [hx, if_false]
              exact com_125.indep_const_of_loc 0 (h_loc_24041.1 x))
        refine hT.mono ?_ ?_
        · intro o o' h
          funext i
          have := congrFun h (b, i)
          simpa using this
        · intro o o' h
          exact h
      have hH := residue_section_weight_bound S hW hn hp hrp (L b) hN ℓ hℓ h_loc_1101 (h_le_452 b) hind (hhi b) s
      have exists_normalized_moment_derivative : dist (marked_projective_value S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (optional_residue_weight S n (sign_order_data_of_two_families r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) ≤
          Real.sqrt (prime_measure_bound_2 p r n) := by
        have := Real.abs_le_sqrt hH
        rwa [abs_of_nonneg dist_nonneg] at this
      have has_deriv_at_linear_mul_difference : dist (optional_residue_weight S n (sign_order_data_of_two_families r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p))
          (optional_residue_weight S n (sign_order_data_of_two_families r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => optional_residue_weight S n (sign_order_data_of_two_families r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          (l.length : ℝ) * Real.sqrt (prime_measure_bound_2 p r n) := by
        refine (dist_translate_scaled_sum _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact ih'
      show dist (marked_projective_value S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (optional_residue_weight S n (sign_order_data_of_two_families r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => optional_residue_weight S n (sign_order_data_of_two_families r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          ((b :: l).length : ℝ) * Real.sqrt (prime_measure_bound_2 p r n)
      calc _ ≤ Real.sqrt (prime_measure_bound_2 p r n) + (l.length : ℝ) * Real.sqrt (prime_measure_bound_2 p r n) :=
            (dist_triangle _ _ _).trans (add_le_add exists_normalized_moment_derivative has_deriv_at_linear_mul_difference)
        _ = ((b :: l).length : ℝ) * Real.sqrt (prime_measure_bound_2 p r n) := by
            rw [List.length_cons, Nat.cast_succ]
            ring
  have h := key (Finset.univ : Finset 𝔅).toList (Finset.nodup_toList _)
  rw [Finset.length_toList, Finset.card_univ] at h
  exact h

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4

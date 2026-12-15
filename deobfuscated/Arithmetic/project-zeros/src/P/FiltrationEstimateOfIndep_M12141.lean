module

public import P.RationalUltrascale_M24752
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.FinsetSumCharacterCongr_M81169
public import P.BoundedParameterSetOfLoc_M68071
public import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.ModularIndices

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def four_block_equiv (N s : ℕ) [NeZero N] [NeZero s] : ZMod (N * s) ≃ ZMod s × ZMod N where
  toFun x := (((x.val / N : ℕ) : ZMod s), ((x.val % N : ℕ) : ZMod N))
  invFun p := ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s))
  left_inv x := by
    have hN : 0 < N := NeZero.pos N
    have hx : x.val < N * s := ZMod.val_lt x
    show ((N * ((x.val / N : ℕ) : ZMod s).val + ((x.val % N : ℕ) : ZMod N).val : ℕ) : ZMod (N * s)) = x
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hx), ZMod.val_natCast_of_lt (Nat.mod_lt _ hN),
      Nat.div_add_mod, ZMod.natCast_zmod_val]
  right_inv p := by
    have hN : 0 < N := NeZero.pos N
    have h1 : p.1.val < s := ZMod.val_lt p.1
    have h2 : p.2.val < N := ZMod.val_lt p.2
    have hlt : N * p.1.val + p.2.val < N * s :=
      calc N * p.1.val + p.2.val < N * p.1.val + N := Nat.add_lt_add_left h2 _
        _ = N * (p.1.val + 1) := by ring
        _ ≤ N * s := Nat.mul_le_mul_left _ h1
    have wed_100 : ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val = N * p.1.val + p.2.val :=
      ZMod.val_natCast_of_lt hlt
    have hd : (N * p.1.val + p.2.val) / N = p.1.val := by
      rw [Nat.mul_add_div hN, Nat.div_eq_of_lt h2, add_zero]
    have hm : (N * p.1.val + p.2.val) % N = p.2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    show (((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val / N : ℕ) : ZMod s),
      ((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val % N : ℕ) : ZMod N)) = p
    rw [wed_100, hd, hm, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem split_fst_val_eq_div (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (four_block_equiv N s x).1.val = x.val / N :=
  ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt x))

theorem split_snd_val_eq_mod (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (four_block_equiv N s x).2.val = x.val % N :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos N))

def filtration_estimate_of_indep (N s Q Q₂ : ℕ) [NeZero N] [NeZero s] :
    (ZMod Q × ZMod (N * s)) × ZMod Q₂ ≃ (ZMod Q × ZMod s) × (ZMod Q₂ × ZMod N) where
  toFun p := ((p.1.1, (four_block_equiv N s p.1.2).1), (p.2, (four_block_equiv N s p.1.2).2))
  invFun q := ((q.1.1, (four_block_equiv N s).symm (q.1.2, q.2.2)), q.2.1)
  left_inv p := by simp
  right_inv q := by simp

theorem cast_add_carry_identity {R : Type} [CommRing R] (Q b a r : ℕ) (hb : b < Q) (hx : a + r < Q) :
    ((((b + (a + r)) % Q : ℕ)) : R) - (r : R) +
        (bif decide (b + a < Q ∧ Q ≤ b + a + r) then (Q : R) else 0) =
      ((b + a : ℕ) : R) - bif decide (Q ≤ b + a) then (Q : R) else 0 := by
  by_cases h1 : Q ≤ b + a
  · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
    rw [h2, decide_eq_false h3, decide_eq_true h1, cond_false, cond_true, Nat.cast_sub (by omega)]
    push_cast; ring
  · by_cases h3 : Q ≤ b + a + r
    · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h4 : b + a < Q ∧ Q ≤ b + a + r := ⟨by omega, h3⟩
      rw [h2, decide_eq_true h4, decide_eq_false h1, cond_false, cond_true, Nat.cast_sub (by omega)]
      push_cast; ring
    · have h4 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
      rw [Nat.mod_eq_of_lt (by omega), decide_eq_false h4, decide_eq_false h1, cond_false]
      push_cast; ring

theorem residue_carry_probability_le (N : ℕ) [NeZero N] {Q s : ℕ} [NeZero Q] [NeZero s] {B : characteristic_locus → ZMod Q}
    {X : characteristic_locus → ZMod (N * s)} (h : siegel_uniformization_1 (exi_114 B X)) :
    thi_100 (fun ω => (B ω).val + N * ((X ω).val / N) < Q ∧ Q ≤ (B ω).val + (X ω).val) ≤ (N : ℝ) / Q := by
  classical
  refine (FiniteMeasureModels.uniform_event_pullback_eq h (fun z : ZMod Q × ZMod (N * s) =>
    z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val)).trans_le ?_
  rw [complex_function_condition_2.thi_100, Fintype.card_prod, ZMod.card, ZMod.card]
  have hN : 0 < N := NeZero.pos N
  have hcard : ∀ inst : DecidablePred (fun z : ZMod Q × ZMod (N * s) =>
      z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val),
      (@Finset.filter _ _ inst Finset.univ).card ≤ (N * s) * N := by
    intro inst
    calc _ ≤ ((Finset.univ : Finset (ZMod (N * s))) ×ˢ Finset.range N).card := by
          refine Finset.card_le_card_of_injOn (fun z => (z.2, z.1.val + z.2.val - Q)) ?_ ?_
          · intro z hz
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz
            have hd := Nat.div_add_mod z.2.val N
            have hr := Nat.mod_lt z.2.val hN
            simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod, Set.mem_univ,
              Set.mem_Iio, true_and]
            omega
          · intro z hz z' hz' h_loc_20426
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz hz'
            simp only [Prod.mk.injEq] at h_loc_20426
            obtain ⟨h2, h1⟩ := h_loc_20426
            rw [h2] at h1 hz
            have : z.1.val = z'.1.val := by omega
            exact Prod.ext (ZMod.val_injective _ this) h2
      _ = (N * s) * N := by simp [Finset.card_product]
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hpos : (0 : ℝ) < ((Q * (N * s) : ℕ) : ℝ) := by
    have : 0 < Q * (N * s) := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_div_iff₀ hpos hQ]
  calc _ ≤ ((N * s * N : ℕ) : ℝ) * Q := by gcongr; exact hcard _
    _ = _ := by push_cast; ring

theorem entropy_bool_eq_bin_entropy {e : characteristic_locus → Bool} (he : Loc e) : H e = Real.binEntropy (thi_100 fun ω => e ω = true) := by
  have hs := FiniteMeasureModels.sum_fiber_measures_eq_one he (s := Finset.univ) (fun _ => Finset.mem_univ _)
  rw [Fintype.sum_bool] at hs
  rw [H, finsum_eq_sum_of_fintype, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← hs, add_sub_cancel_left]

theorem joint_value_add_function {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ Δ : Type} [AddGroup Δ] (P : characteristic_locus → Γ)
    (B₂ : characteristic_locus → Δ) (g : Γ → Δ) : witt_lift_matrix_condition W (exi_114 P B₂) = witt_lift_matrix_condition W (exi_114 P fun o => B₂ o + g (P o)) := by
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω + g (P ω) = B₂ ω' + g (P ω') := congrArg Prod.snd h
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω = B₂ ω' := congrArg Prod.snd h
    exact Prod.ext h1 (show B₂ ω + g (P ω) = B₂ ω' + g (P ω') by rw [h1, h2])

theorem dist_bound_of_local_translation {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ Δ Θ : Type} [AddGroup Δ]
    {P : characteristic_locus → Γ} {M M' : characteristic_locus → Δ} {e : characteristic_locus → Θ} (hP : Loc P) (hM : Loc M) (he : Loc e) (c : Θ → Δ)
    (h : ∀ o, M' o = M o + c (e o)) :
    dist (witt_lift_matrix_condition W (exi_114 P M')) (witt_lift_matrix_condition W (exi_114 P M)) ≤ 2 * √(H e) := by
  have hM' : Loc M' := (hM.exi_114 he).smooth_curve_pair_function fun ω ω' h' => by
    have h1 : M ω = M ω' := congrArg Prod.fst h'
    have h2 : e ω = e ω' := congrArg Prod.snd h'
    rw [h ω, h ω', h1, h2]
  have hA : Loc (exi_114 P M') := hP.exi_114 hM'
  have hA' : Loc (exi_114 P M) := hP.exi_114 hM
  have f1 : observable_relation (exi_114 (exi_114 P M') (exi_114 P M)) (exi_114 (exi_114 P M) e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M ω = M ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h ω, h ω', h1, h2, h3]
  have f2 : observable_relation (exi_114 (exi_114 P M') (exi_114 P M)) (exi_114 (exi_114 P M') e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M' ω = M' ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    have h4 : M ω = M ω' := by
      rw [eq_sub_of_add_eq (h ω).symm, eq_sub_of_add_eq (h ω').symm, h2, h3]
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h1, h2, h4]
  have e1 : H (exi_114 (exi_114 P M') (exi_114 P M)) - H (exi_114 P M) ≤ H e := by
    have := entropy_le_of_observable (hA'.exi_114 he) f1
    have := joint_entropy_le_add hA' he
    linarith
  have e2 : H (exi_114 (exi_114 P M') (exi_114 P M)) - H (exi_114 P M') ≤ H e := by
    have := entropy_le_of_observable (hA.exi_114 he) f2
    have := joint_entropy_le_add hA he
    linarith
  calc dist (witt_lift_matrix_condition W (exi_114 P M')) (witt_lift_matrix_condition W (exi_114 P M))
      ≤ √(H (exi_114 (exi_114 P M') (exi_114 P M)) - H (exi_114 P M)) +
          √(H (exi_114 (exi_114 P M') (exi_114 P M)) - H (exi_114 P M')) := prime_power_shift_estimate hA hA'
    _ ≤ √(H e) + √(H e) := add_le_add (Real.sqrt_le_sqrt e1) (Real.sqrt_le_sqrt e2)
    _ = 2 * √(H e) := by ring

theorem flat_residue_comparison_of_modulus_bounds (w : com_125.FlatUltrafilterModel) {q₀ m s Q Q₂ : ℕ} [NeZero q₀] [NeZero s] [NeZero Q] [NeZero Q₂]
    (h_loc_1783 : q₀ ^ m * s ≤ Q) (h2 : 2 * q₀ ^ m ≤ Q)
    {B : characteristic_locus → ZMod Q} {X : characteristic_locus → ZMod (q₀ ^ m * s)} {B₂ : characteristic_locus → ZMod Q₂}
    (hu : siegel_uniformization_1 (exi_114 (exi_114 B X) B₂)) (U : characteristic_locus → ZMod s) (hU : ∀ o, (U o).val = (X o).val / q₀ ^ m)
    (X₀ : characteristic_locus → ZMod (q₀ ^ m)) (h_le_5730 : ∀ o, (X₀ o).val = (X o).val % q₀ ^ m) :
    ∃ M : characteristic_locus → ZMod Q₂, siegel_uniformization_1 (exi_114 M X₀) ∧
      (∀ o, B₂ o + ((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val : ZMod Q₂) = M o + ((X₀ o).val : ZMod Q₂)) ∧
      ∀ y : w.A.M.F, bou_100 (fun o => B₂ o + ((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val : ZMod Q₂)) y →
        matrix_family_bilinear_form y (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (exi_114 B U) B₂)) ≤
          matrix_family_bilinear_form y (witt_lift_matrix_condition w.A.toNormalizedMeasureAction M) + 2 * isi_100 y * Real.sqrt (Real.binEntropy ((q₀ ^ m : ℕ) / (Q : ℝ))) := by
  classical
  obtain ⟨hBX, hB₂, hi⟩ := uniform_pair_iff.mp hu
  set L : characteristic_locus → ZMod Q₂ := fun o => B₂ o + ((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val : ZMod Q₂) with h_loc_21268
  have hL : siegel_uniformization_1 L ∧ Indep L (exi_114 B X) :=
    Indep.finite_polynomial_system_estimate hB₂ hi.symm fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight (((z.1 + (((z.2.val : ℤ)) : ZMod Q)).val : ZMod Q₂))
  have hUX : ∀ o, four_block_equiv (q₀ ^ m) s (X o) = (U o, X₀ o) := fun o =>
    Prod.ext (ZMod.val_injective _ ((split_fst_val_eq_div _ _ _).trans (hU o).symm))
      (ZMod.val_injective _ ((split_snd_val_eq_mod _ _ _).trans (h_le_5730 o).symm))
  have hsplit : siegel_uniformization_1 (exi_114 (exi_114 B U) (exi_114 L X₀)) := by
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv (uniform_pair_iff.mpr ⟨hBX, hL.1, hL.2.symm⟩)
      (filtration_estimate_of_indep (q₀ ^ m) s Q Q₂)
    have he : (fun ω => filtration_estimate_of_indep (q₀ ^ m) s Q Q₂ (exi_114 (exi_114 B X) L ω)) = exi_114 (exi_114 B U) (exi_114 L X₀) := by
      funext o
      show ((B o, (four_block_equiv (q₀ ^ m) s (X o)).1), (L o, (four_block_equiv (q₀ ^ m) s (X o)).2)) = _
      rw [hUX o]
    rw [he] at h
    exact h
  obtain ⟨h_subset_127, h_le_7995, hind⟩ := uniform_pair_iff.mp hsplit
  obtain ⟨h_loc_4062, h_arg_12495, h_arg_4140⟩ := uniform_pair_iff.mp h_le_7995
  set M : characteristic_locus → ZMod Q₂ := fun o => L o - ((X₀ o).val : ZMod Q₂) with h_arg_5284
  have h_loc_22059 : siegel_uniformization_1 M ∧ Indep M X₀ :=
    Indep.finite_polynomial_system_estimate h_loc_4062 h_arg_4140 fun r : ZMod (q₀ ^ m) => Equiv.subRight ((r.val : ℕ) : ZMod Q₂)
  have h_loc_10176 : observable_relation M (exi_114 L X₀) :=
    FiniteMeasureModels.observable_relation_comp_1 (exi_114 L X₀) fun z => z.1 - ((z.2.val : ℕ) : ZMod Q₂)
  refine ⟨M, uniform_pair_iff.mpr ⟨h_loc_22059.1, h_arg_12495, h_loc_22059.2⟩, fun o => (sub_add_cancel (L o) _).symm, ?_⟩
  intro y hy
  set g : ZMod Q × ZMod s → ZMod Q₂ := fun p =>
    ((p.1.val + q₀ ^ m * p.2.val : ℕ) : ZMod Q₂) -
      bif decide (Q ≤ p.1.val + q₀ ^ m * p.2.val) then (Q : ZMod Q₂) else 0 with h_arg_11927
  set c : Bool → ZMod Q₂ := fun b => bif b then (Q : ZMod Q₂) else 0 with h_arg_12545
  set e : characteristic_locus → Bool := fun o => decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
    Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) with h_arg_11472
  have hx : ∀ o, q₀ ^ m * (U o).val + (X₀ o).val = (X o).val := fun o => by
    rw [hU o, h_le_5730 o]; exact Nat.div_add_mod _ _
  have h_loc_10984 : ∀ o, (fun o => B₂ o + g (exi_114 B U o)) o = M o + c (e o) := by
    intro o
    have h_lt_943 : (X o).val < Q := lt_of_lt_of_le (ZMod.val_lt _) h_loc_1783
    have hs : (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val = ((B o).val + (q₀ ^ m * (U o).val + (X₀ o).val)) % Q := by
      rw [hx o]
      show (B o + (((X o).val : ℤ) : ZMod Q)).val = _
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_lt_943]
    have key := cast_add_carry_identity (R := ZMod Q₂) Q (B o).val (q₀ ^ m * (U o).val) (X₀ o).val (ZMod.val_lt _)
      (by rw [hx o]; exact h_lt_943)
    show B₂ o + ((((B o).val + q₀ ^ m * (U o).val : ℕ) : ZMod Q₂) -
        bif decide (Q ≤ (B o).val + q₀ ^ m * (U o).val) then (Q : ZMod Q₂) else 0) =
      B₂ o + (((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val : ℕ) : ZMod Q₂) - ((X₀ o).val : ZMod Q₂) +
        bif decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
          Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) then (Q : ZMod Q₂) else 0
    rw [hs]
    linear_combination (-1 : ZMod Q₂) * key
  have h_loc_16417 : Loc e := (h_subset_127.1.exi_114 h_arg_12495.1).smooth_curve_pair_function (FiniteMeasureModels.observable_relation_comp_1 (exi_114 (exi_114 B U) X₀)
    fun z => decide (z.1.1.val + q₀ ^ m * z.1.2.val < Q ∧ Q ≤ z.1.1.val + q₀ ^ m * z.1.2.val + z.2.val))
  have hdist := dist_bound_of_local_translation w.A.toNormalizedMeasureAction (M' := fun o => B₂ o + g (exi_114 B U o)) h_subset_127.1 h_loc_22059.1.1
    h_loc_16417 c h_loc_10984
  have hpr : thi_100 (fun ω => e ω = true) ≤ ((q₀ ^ m : ℕ) : ℝ) / Q := by
    refine le_of_eq_of_le ?_ (residue_carry_probability_le (q₀ ^ m) hBX)
    refine FiniteMeasureModels.frame_matrix_congr fun ω => ?_
    simp only [h_arg_11472, decide_eq_true_eq]
    rw [← hU ω, ← hx ω]
    constructor <;> intro h <;> omega
  have h_loc_1709 : ((q₀ ^ m : ℕ) : ℝ) / Q ≤ 2⁻¹ := by
    have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
    rw [div_le_iff₀ hQ]
    have : ((2 * q₀ ^ m : ℕ) : ℝ) ≤ Q := by exact_mod_cast h2
    push_cast at this ⊢
    linarith
  have hp0 : 0 ≤ thi_100 (fun ω => e ω = true) := FiniteMeasureModels.frame_weight_nonneg _
  have hH : H e ≤ Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q) := by
    rw [entropy_bool_eq_bin_entropy h_loc_16417]
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hpr.trans h_loc_1709⟩ ⟨hp0.trans hpr, h_loc_1709⟩ hpr
  have h_inj_21 : Indep (exi_114 B U) M := hind.mono (FiniteMeasureModels.random_variable_relation_refl _) h_loc_10176
  have height_bound_scaled_monomial : matrix_family_bilinear_form y (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (exi_114 B U) M)) = matrix_family_bilinear_form y (witt_lift_matrix_condition w.A.toNormalizedMeasureAction M) := by
    rw [(independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) h_inj_21).1, matrix_family_pairing_comm,
      PrimeAverages.pairing_add_of_indep hind (mem_polar_cone_of_local h_subset_127.1) (bounded_parameter_set_of_loc h_subset_127.1) ((bounded_parameter_set_of_loc h_loc_22059.1.1).mono h_loc_10176)
        (hy.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one L X₀)), matrix_family_pairing_comm]
  have habs := pairing_sub_profile_bound y (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (exi_114 B U) fun o => B₂ o + g (exi_114 B U o)))
    (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (exi_114 B U) M))
  have hsq : √(H e) ≤ √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) := Real.sqrt_le_sqrt hH
  have hn := matrix_norm_nonneg y
  have h3 : isi_100 y * dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (exi_114 B U) fun o => B₂ o + g (exi_114 B U o)))
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (exi_114 B U) M)) ≤
      2 * isi_100 y * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) :=
    calc _ ≤ isi_100 y * (2 * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q))) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hn
      _ = _ := by ring
  rw [joint_value_add_function w.A.toNormalizedMeasureAction (exi_114 B U) B₂ g]
  have h1 := (abs_le.mp habs).2
  linarith

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.ModularIndices

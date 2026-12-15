module

public import P.SiegelScaleBounds_M04396
public import P.Core_M63696
public import P.SquareCornerBounds_M08298
public import P.ExistsUniformPairApproximationBound_M60352
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.CombineResidueCoordinatesBijective_M33401
public import P.SiegelUniformizationFstOfProd_M63204
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData


private theorem card_carry_le_1 (q p : ℕ) [NeZero q] [NeZero p] :
    (Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val).card ≤ p * p := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val)
    (t := Finset.range p ×ˢ Finset.range p)
    (fun x : ZMod q × ZMod p => (x.2.val, x.1.val + x.2.val - q)) (by
      intro x hx
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have h1 := ZMod.val_lt x.1
      have h2 := ZMod.val_lt x.2
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      omega) (by
      intro x hx y hy hxy
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have hy' : q ≤ y.1.val + y.2.val := (Finset.mem_filter.1 hy).2
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h3 : x.1.val = y.1.val := by omega
      exact Prod.ext (ZMod.val_injective _ h3) (ZMod.val_injective _ h1))
  simpa [Finset.card_product] using h

private theorem card_coordinate_carry_le {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] (α : σ) :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) ≤
      (p α : ℝ) / q α *
        (Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) : ℝ) := by
  classical
  let f : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) →+ ZMod (q α) × ZMod (p α) :=
    ((Pi.evalAddMonoidHom (fun β => ZMod (q β)) α).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))).prod
      ((Pi.evalAddMonoidHom (fun β => ZMod (p β)) α).comp
        ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
  have hf : ∀ t, f t = (t.2.1 α, t.2.2 α) := fun t => rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨(0, Pi.single α x, Pi.single α y), by simp [hf]⟩
  set k := (Finset.univ.filter fun t => f t = 0).card with hk
  have hlo_133 : ∀ h, (Finset.univ.filter fun t => f t = h).card = k := fun h =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj h) (hsurj 0)
  have hG : Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) =
      q α * p α * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [hlo_133, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, smul_eq_mul]
  have hS : (Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card =
      (Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f)
      (t := Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val) (by
        intro t ht
        simpa [hf] using ht)]
    rw [Finset.sum_const_nat]
    intro h hh
    rw [← hlo_133 h, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t _
    constructor
    · exact fun h' => h'.2
    · intro h'
      refine ⟨?_, h'⟩
      have := (Finset.mem_filter.1 hh).2
      rw [hf] at h'
      subst h'
      exact this
  have hB := card_carry_le_1 (q α) (p α)
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [hS, hG]
  push_cast
  have hB' : ((Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card : ℝ)
      ≤ p α * p α := by exact_mod_cast hB
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc _ ≤ (p α * p α : ℝ) * k := mul_le_mul_of_nonneg_right hB' matrix_comparison_of_local_data
    _ = _ := by field_simp

private theorem card_combination_exception_le {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        combine_residue_families_1 (combine_residue_families_1 t.1 t.2.2) t.2.1 ≠ combine_residue_families_1 t.1 (combine_residue_families_1 t.2.1 t.2.2)).card : ℝ) ≤
      (∑ α, (p α : ℝ) / q α) * (Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
        Fintype.card (∀ α, ZMod (p α))) := by
  classical
  set G := (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))
  have hsub : (Finset.univ.filter fun t : G =>
        combine_residue_families_1 (combine_residue_families_1 t.1 t.2.2) t.2.1 ≠ combine_residue_families_1 t.1 (combine_residue_families_1 t.2.1 t.2.2)) ⊆
      Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_biUnion]
    by_contra hno
    push Not at hno
    apply ht.2
    funext α
    have hlt : (t.2.1 α).val + (t.2.2 α).val < q α := by
      have := hno α (Finset.mem_univ _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
      exact this
    have hc : (t.2.2 α).val < q α := by omega
    simp only [combine_residue_families_1]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have hcard : Fintype.card G = Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
      Fintype.card (∀ α, ZMod (p α)) := by
    simp only [G, Fintype.card_prod, mul_assoc]
  calc ((Finset.univ.filter fun t : G =>
        combine_residue_families_1 (combine_residue_families_1 t.1 t.2.2) t.2.1 ≠ combine_residue_families_1 t.1 (combine_residue_families_1 t.2.1 t.2.2)).card : ℝ)
      ≤ ((Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
          q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((Finset.univ.filter fun t : G => q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ α, (p α : ℝ) / q α * (Fintype.card G : ℝ) :=
        Finset.sum_le_sum fun α _ => card_coordinate_carry_le α
    _ = _ := by
        rw [← Finset.sum_mul, hcard]
        push_cast
        ring


variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem six_mul_error_le_residue_scale (hT : modular_divisibility_data_condition_1 sc) : 6 * neg_mul_error_bound sc 1 ≤ rational_ultrascale_residue_scale sc := by
  have integral_base_eq : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) integral_base_eq
  have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) integral_base_eq
  have e1 : neg_mul_error_bound sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold neg_mul_error_bound; norm_num
  have spe_100 : rational_ultrascale_residue_scale sc = sc.T ^ (8 / 27 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
    unfold rational_ultrascale_residue_scale neg_mul_error_bound
    rw [← Real.rpow_add adj_101]
    norm_num
  have abv_100 : (6 : ℝ) ≤ sc.T ^ (8 / 27 : ℝ) := by
    have ten_101 : (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) = sc.T ^ (32 / 27 : ℝ) := by
      rw [← Real.rpow_mul_natCast adj_101.le]
      norm_num
    have has_independent_restrictions : (6 : ℝ) ^ (4 : ℕ) ≤ (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) := by
      rw [ten_101]
      calc (6 : ℝ) ^ (4 : ℕ) ≤ sc.T := le_trans (by norm_num) integral_base_eq
        _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (32 / 27 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).1 has_independent_restrictions
  rw [e1, spe_100]
  exact mul_le_mul_of_nonneg_right abv_100 (by positivity)

private theorem eight_pairing_le (hT : modular_divisibility_data_condition_1 sc) {M τ S : ℝ} (hM : M = 0 ∨ 1 ≤ M) (h_le_4907 : 0 ≤ τ)
    (hτ : τ ≤ M * (sc.T ^ 10)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    8 * int_to_lex_product τ S ≤ neg_mul_error_bound sc 1 * √M := by
  have integral_base_eq : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) integral_base_eq
  have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) integral_base_eq
  have he0 : 0 ≤ neg_mul_error_bound sc 1 := by unfold neg_mul_error_bound; positivity
  have first_period_eq : 0 ≤ M := by rcases hM with h | h <;> linarith
  have hinner : 64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ neg_mul_error_bound sc 1 ^ 2 * M := by
    rcases hM with h0 | h1
    · have : τ = 0 := le_antisymm (by rw [h0] at hτ; simpa using hτ) h_le_4907
      rw [this, h0, Real.zero_rpow (by norm_num)]
      simp
    · have hinv : (sc.T ^ 10)⁻¹ = sc.T ^ (-10 : ℝ) := by
        rw [Real.rpow_neg adj_101.le]
        norm_cast
      have h_loc_13475 : τ ^ ((3 : ℝ) / 4) ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ ^ ((3 : ℝ) / 4) ≤ (M * sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow h_le_4907 (by rw [← hinv]; exact hτ) (by norm_num)
          _ = M ^ ((3 : ℝ) / 4) * (sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.mul_rpow first_period_eq (by positivity)
          _ = M ^ ((3 : ℝ) / 4) * sc.T ^ (-15 / 2 : ℝ) := by
              rw [← Real.rpow_mul adj_101.le]
              norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc M ^ ((3 : ℝ) / 4) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
                _ = M := Real.rpow_one M
      have htS : τ * S ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ * S ≤ (M * sc.T ^ (-10 : ℝ)) * sc.T :=
              mul_le_mul (by rw [← hinv]; exact hτ) hS hS0 (by positivity)
          _ = M * sc.T ^ (-9 : ℝ) := by
              rw [mul_assoc]
              congr 1
              calc sc.T ^ (-10 : ℝ) * sc.T = sc.T ^ (-10 : ℝ) * sc.T ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = sc.T ^ (-9 : ℝ) := by rw [← Real.rpow_add adj_101]; norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)) first_period_eq
      have intertwine_transformed_operator : neg_mul_error_bound sc 1 ^ 2 = sc.T ^ (41 / 6 : ℝ) * sc.T ^ (-15 / 2 : ℝ) := by
        unfold neg_mul_error_bound
        rw [← Real.rpow_mul_natCast adj_101.le, ← Real.rpow_add adj_101]
        norm_num
      have h_loc_15676 : (256 : ℝ) ≤ sc.T ^ (41 / 6 : ℝ) := by
        calc (256 : ℝ) ≤ sc.T := le_trans (by norm_num) integral_base_eq
          _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (41 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      have hp : 0 ≤ sc.T ^ (-15 / 2 : ℝ) := by positivity
      rw [intertwine_transformed_operator]
      have hMp : 0 ≤ M * sc.T ^ (-15 / 2 : ℝ) := mul_nonneg first_period_eq hp
      nlinarith [mul_le_mul_of_nonneg_right h_loc_15676 hMp]
  unfold int_to_lex_product
  have h_le_83 : (8 : ℝ) = √64 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h_le_83, ← Real.sqrt_mul (by norm_num)]
  calc √(64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) ≤ √(neg_mul_error_bound sc 1 ^ 2 * M) := Real.sqrt_le_sqrt hinner
    _ = neg_mul_error_bound sc 1 * √M := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq he0]

theorem invariant_family_expansion_estimate (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} (hp : ∀ α m μ, p' α m μ ≤ p α m μ)
    (hU : U ≤ sc.T ^ (1 / 1000 : ℝ)) (y : Inv_100 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)) ∧ Nonempty (w.InvariantPairApproximation sc (Q α) (p' α)))
    (h : siegel_scale_bounds sc p y lo U δ) : siegel_scale_bounds sc p' y lo (U - 5 * Real.log sc.T) (2 * δ + rational_ultrascale_residue_scale sc) := by

  classical
  intro Q _ hQq h_loc_16921 J'
  set T := sc.T with h_arg_14208
  have integral_base_eq : (10 : ℝ) ^ 4 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have adj_101 : 0 < T := lt_of_lt_of_le (by norm_num) integral_base_eq
  have pol_110 : 1 ≤ T := le_trans (by norm_num) integral_base_eq
  have h_loc_3903 : 0 ≤ Real.log T := Real.log_nonneg pol_110
  have h_loc_5194 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have h_loc_21473 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one T
  have h_lt_421 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm1 : ∀ α, 1 ≤ (Q α : ℝ) * T ^ 4 := fun α =>
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      (one_le_pow₀ pol_110)
  let Q₀ : σ → ℕ := fun α => ⌈(Q α : ℝ) * T ^ 4⌉₊
  have h_loc_15397 : ∀ α, (Q α : ℝ) * T ^ 4 ≤ Q₀ α := fun α => Nat.le_ceil _
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨by
    have : (0 : ℝ) < Q₀ α := lt_of_lt_of_le (by linarith [hm1 α]) (h_loc_15397 α)
    exact_mod_cast this.ne'⟩
  have h_loc_1267 : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (h_lt_421 α).le (one_le_pow₀ pol_110)) (h_loc_15397 α)
  have h_le_8665 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have height_linear_forms_le : (Q₀ α : ℝ) ≤ 2 * ((Q α : ℝ) * T ^ 4) := by
      have := (Nat.ceil_lt_add_one (by linarith [hm1 α] : (0 : ℝ) ≤ (Q α : ℝ) * T ^ 4)).le
      linarith [hm1 α]
    calc Real.log (Q₀ α) ≤ Real.log (2 * ((Q α : ℝ) * T ^ 4)) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) height_linear_forms_le
      _ = Real.log 2 + (Real.log (Q α) + 4 * Real.log T) := by
          rw [Real.log_mul (by norm_num) (mul_pos (h_lt_421 α) (pow_pos adj_101 4)).ne',
            Real.log_mul (h_lt_421 α).ne' (pow_pos adj_101 4).ne',
            Real.log_pow]
          push_cast
          ring
      _ ≤ U := by linarith [(h_loc_16921 α).2]
  have h_le_6869 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_loc_16921 α).1.trans (Real.log_le_log (h_lt_421 α) (h_loc_1267 α))
  have h_loc_16113 : ∀ α, (q α : ℝ) * T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (h_loc_1267 α)
  have h_le_32 : ∀ α, Real.log (Q₀ α) ≤ T ^ (1 / 1000 : ℝ) := fun α => (h_le_8665 α).trans hU
  have h_loc_3196 : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [(h_loc_16921 α).2]
  have J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (p' α) := fun α =>
    Classical.choice (hex Q₀ h_loc_16113 (fun α => ⟨h_le_6869 α, h_le_8665 α⟩) α).2
  have LieBracketRetractConditions : ∀ α, w.InvariantPairApproximation sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQq (fun α => ⟨(h_loc_16921 α).1, h_loc_3196 α⟩) α).1
  have h₂ := h Q hQq (fun α => ⟨(h_loc_16921 α).1, h_loc_3196 α⟩) LieBracketRetractConditions
  have h₁ : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) (Inv_100.wei_100 fun α => (LieBracketRetractConditions α).toEquivariantApproximation.toInv_100)
      (Real.sqrt (∑ _α : σ, neg_mul_error_bound sc 1 ^ 2)) :=
    ExtendedRiemannHypothesis_1.FiniteIndexData.weighted_product_estimate_1 fun α => residue_shift_bound (hp α) (J₀ α) (LieBracketRetractConditions α) (h_loc_15397 α) hT (h_le_32 α)
  set M : ℝ := (Fintype.card σ : ℝ) with h_arg_5284
  set S : ℝ := ∑ α, Real.log (Q₀ α) with h_loc_17124
  set τ : ℝ := ∑ α, (q α : ℝ) / Q α with h_arg_5288
  have first_period_eq : 0 ≤ M := Nat.cast_nonneg _
  have h_loc_11725 : M ≤ T := hσ.trans h_loc_21473
  have h_loc_1783 : ∀ α, (q α : ℝ) / Q α ≤ (T ^ 10)⁻¹ := fun α => by
    rw [div_le_iff₀ (h_lt_421 α), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQq α
  have h_le_4907 : 0 ≤ τ := Finset.sum_nonneg fun α _ => by positivity
  have h_loc_15601 : τ ≤ M * (T ^ 10)⁻¹ := by
    calc τ ≤ ∑ _α : σ, (T ^ 10)⁻¹ := Finset.sum_le_sum fun α _ => h_loc_1783 α
      _ = M * (T ^ 10)⁻¹ := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : τ ≤ 1 := by
    refine h_loc_15601.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc M ≤ T := h_loc_11725
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
  have hST : S ≤ T := by
    calc S ≤ ∑ _α : σ, T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_le_32 α
      _ = M * T ^ (1 / 1000 : ℝ) := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg adj_101.le _)
      _ = T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add adj_101]; norm_num
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one T
  have orbit_height := scale_estimate_of_card_and_log_bounds hT hσ h_le_32 J₀ (S := S) le_rfl
  have h_loc_18314 := card_combination_exception_le (Q := Q₀) (q := Q) (p := q)
  have hc := ExtendedRiemannHypothesis_1.FiniteIndexData.shift_box_relation_comp (act := combine_residue_families_1) (shift_box_pair := combine_residue_families_1) (h_arg_9646 := combine_residue_families_1) h₁ h₂
    (fun d => (Equiv.addRight (fun α => (((d α).val : ℕ) : ZMod (Q₀ α)))).bijective) h_le_4907 hτ1
    (by
      convert h_loc_18314 using 3
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) orbit_height
  have hq4 : ∀ α, (q α : ℝ) * T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (by positivity)) (hQq α)
  have h_loc_12930 : M = 0 ∨ 1 ≤ M := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · left; simp [M, h0]
    · right
      show (1 : ℝ) ≤ (Fintype.card σ : ℝ)
      exact_mod_cast h0
  have hk := eight_pairing_le hT h_loc_12930 h_le_4907 h_loc_15601 hS0 hST
  have he0 : 0 ≤ neg_mul_error_bound sc 1 := by unfold neg_mul_error_bound; positivity
  have hsq : Real.sqrt (∑ _α : σ, neg_mul_error_bound sc 1 ^ 2) = neg_mul_error_bound sc 1 * √M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul first_period_eq, Real.sqrt_sq he0,
      mul_comm]
  have h₀ : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) y
      ((2 * δ + 4 * neg_mul_error_bound sc 1) * √M) := by
    refine ExtendedRiemannHypothesis_1.FiniteIndexData.family_le_mono hc ?_
    rw [hsq]
    nlinarith [hk]
  have hd := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.comparison_of_bijective_action hT hσ y h_le_32 J₀ h₀ hq4 h_loc_15397 J'
  refine ExtendedRiemannHypothesis_1.FiniteIndexData.family_le_mono hd ?_
  have abv_100 := six_mul_error_le_residue_scale hT
  have h_mem_1607 : 0 ≤ √M := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right abv_100 h_mem_1607]

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

module

public import P.SiegelScaleBounds_M04396
public import P.Core_M63696
public import P.SquareCornerBounds_M08298
public import P.FiltrationEstimateOfIndep_M18884
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.UniformUpperTailLe_M31719
public import P.ScaleEstimateOfCardAndLogBounds_M24298
public import P.ApproximationExponentLe_M83637

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularAverage

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

private theorem card_filter_coordinate {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → Type} [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] (α : ι) (P : Z α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun b : (∀ i, Z i) => P (b α)).card * Fintype.card (Z α) =
      (Finset.univ.filter P).card * Fintype.card (∀ i, Z i) := by
  have h_loc_4613 : (Finset.univ.filter fun b : (∀ i, Z i) => P (b α)) =
      Fintype.piFinset (Function.update (fun i => (Finset.univ : Finset (Z i))) α (Finset.univ.filter P)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i = α
      · subst hi; simpa using h
      · simp [Function.update_of_ne hi]
    · intro h
      simpa using h α
  rw [h_loc_4613, Fintype.card_piFinset, Fintype.card_pi,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ α),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ α) (fun i => Fintype.card (Z i))]
  simp only [Function.update_self]
  rw [Finset.prod_congr rfl (g := fun i => Fintype.card (Z i)) (fun i hi => by
    rw [Function.update_of_ne (by simpa using hi)]; rfl)]
  ring

private theorem coordinate_extension_card_le {Q m : ℕ} [NeZero Q] :
    (Finset.univ.filter fun x : ZMod Q => Q < x.val + m).card ≤ m := by
  have hinj : Set.InjOn (fun x : ZMod Q => x.val + m - Q)
      (Finset.univ.filter fun x : ZMod Q => Q < x.val + m : Set (ZMod Q)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    apply ZMod.val_injective
    simp only at hxy
    omega
  calc _ ≤ (Finset.range m).card := Finset.card_le_card_of_injOn _ (fun x hx => by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_coe,
            Finset.mem_range] at hx ⊢
          have := ZMod.val_lt x
          omega) hinj
    _ = m := Finset.card_range m

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem combine_residue_coordinates_bijective {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun b : (∀ α, ZMod (Q α)) => combine_residue_families_1 b d :=
  (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q α))).bijective

private theorem small_scale_rounding_bound (hT : modular_divisibility_data_condition_1 sc) {M S c : ℝ} (hM1 : M = 0 ∨ 1 ≤ M) (hM : M ≤ 2 * sc.T ^ (1 / 1000 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ M * sc.T ^ (1 / 1000 : ℝ)) (hc0 : 0 ≤ c) (hc : c ≤ 25 / sc.T) :
    2 * (M * c) + 8 * int_to_lex_product (M * sc.T ^ (-4 : ℝ)) S ≤ neg_mul_error_bound sc 1 * √M := by
  have hlo_156 : (1 : ℝ) ≤ (10 : ℝ) ^ 5000 := one_le_pow₀ (by norm_num)
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans hlo_156 hT.1
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  rcases hM1 with h0 | h1
  · subst h0
    simp [int_to_lex_product, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)]
  have first_period_eq : (0 : ℝ) ≤ M := le_trans zero_le_one h1
  have h_loc_6446 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have h_loc_11725 : M ≤ sc.T := by
    have := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NonnegativeLogarithms.ten_mul_rpow_le_scale hT
    have := Real.rpow_nonneg adj_101.le (1 / 1000 : ℝ)
    linarith
  set τ := M * sc.T ^ (-4 : ℝ) with h_arg_5288
  have h_le_4907 : 0 ≤ τ := mul_nonneg first_period_eq (Real.rpow_nonneg adj_101.le _)
  have h_loc_9253 : τ ≤ sc.T ^ (-3 : ℝ) := by
    have spe_100 : sc.T * sc.T ^ (-4 : ℝ) = sc.T ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = 1 + -4 by norm_num, Real.rpow_add adj_101, Real.rpow_one]
    rw [← spe_100]
    exact mul_le_mul_of_nonneg_right h_loc_11725 (Real.rpow_nonneg adj_101.le _)
  have ten_101 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-1 : ℝ) := by
    have h := Real.rpow_le_rpow h_le_4907 h_loc_9253 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul adj_101.le] at h
    refine h.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have h_mem_1138 : τ * S ≤ sc.T ^ (-1 : ℝ) := by
    have hS2 : S ≤ sc.T * sc.T := hS.trans (mul_le_mul h_loc_11725 h_loc_6446 (Real.rpow_nonneg adj_101.le _) adj_101.le)
    have e1 : sc.T ^ (-3 : ℝ) * (sc.T * sc.T) = sc.T ^ (-1 : ℝ) := by
      rw [show (-1 : ℝ) = -3 + 1 + 1 by norm_num, Real.rpow_add adj_101, Real.rpow_add adj_101, Real.rpow_one]
      ring
    rw [← e1]
    exact mul_le_mul h_loc_9253 hS2 hS0 (Real.rpow_nonneg adj_101.le _)
  have h_loc_2946 : (sc.T ^ (-(1 / 2) : ℝ)) ^ 2 = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have hk : int_to_lex_product τ S ≤ 2 * sc.T ^ (-(1 / 2) : ℝ) := by
    unfold int_to_lex_product
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, h_loc_2946]
    have h4 : (0 : ℝ) ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg adj_101.le _
    nlinarith
  have h_mem_1342 : M * c ≤ 50 * sc.T ^ (-(1 / 2) : ℝ) := by
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T⁻¹ ≤ sc.T ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add adj_101]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    calc M * c ≤ (2 * sc.T ^ (1 / 1000 : ℝ)) * (25 / sc.T) :=
          mul_le_mul hM hc hc0 (mul_nonneg (by norm_num) (Real.rpow_nonneg adj_101.le _))
      _ = 50 * (sc.T ^ (1 / 1000 : ℝ) * sc.T⁻¹) := by ring
      _ ≤ 50 * sc.T ^ (-(1 / 2) : ℝ) := by linarith
  have abv_100 : (1000 : ℝ) ≤ sc.T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (1000 : ℝ) ^ (6 : ℕ))
      (le_trans (by rw [show (1000 : ℝ) ^ (6 : ℕ) = 10 ^ 18 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1 : (1000 : ℝ) ^ (6 : ℕ) ≤ sc.T) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hsplit : sc.T ^ (-(1 / 2) : ℝ) = sc.T ^ (-(1 / 3) : ℝ) * (sc.T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg adj_101.le, ← Real.rpow_add adj_101]; norm_num
  have hlo_101 : neg_mul_error_bound sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by unfold neg_mul_error_bound; norm_num
  have hsq : 1 ≤ √M := Real.one_le_sqrt.mpr h1
  have h_loc_1940 : 0 ≤ sc.T ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg adj_101.le _
  have hinv : (sc.T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; exact abv_100
  have h_loc_3471 : 116 * sc.T ^ (-(1 / 2) : ℝ) ≤ sc.T ^ (-(1 / 3) : ℝ) := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hinv h_loc_1940
    nlinarith
  rw [hlo_101]
  calc 2 * (M * c) + 8 * int_to_lex_product τ S ≤ 116 * sc.T ^ (-(1 / 2) : ℝ) := by
        have := Real.rpow_nonneg adj_101.le (-(1 / 2) : ℝ); linarith
    _ ≤ sc.T ^ (-(1 / 3) : ℝ) := h_loc_3471
    _ ≤ sc.T ^ (-(1 / 3) : ℝ) * √M := le_mul_of_one_le_right h_loc_1940 hsq

private theorem combine_coordinates_condition (hT : modular_divisibility_data_condition_1 sc) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (hq : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
        combine_residue_families_1 (combine_residue_families_1 p.1 p.2.1) p.2.2 ≠ combine_residue_families_1 p.1 (combine_residue_families_1 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * sc.T ^ (-4 : ℝ)) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := by
  classical
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set A : σ → Finset ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) := fun α =>
    Finset.univ ×ˢ ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α) ×ˢ Finset.univ)
    with h_arg_14139
  have hsub : (Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
      combine_residue_families_1 (combine_residue_families_1 p.1 p.2.1) p.2.2 ≠ combine_residue_families_1 p.1 (combine_residue_families_1 p.2.1 p.2.2)) ⊆ Finset.univ.biUnion A := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, h_arg_14139, Finset.mem_product, Finset.mem_filter]
    by_contra hcon
    have szp_100 : ∀ α, (p.2.1 α).val + q α ≤ Q α := fun α => not_lt.mp fun h => hcon ⟨α, by simp [h]⟩
    apply hp
    funext α
    have hlt : (p.2.1 α).val + (p.2.2 α).val < Q α := by
      have h1 := szp_100 α
      have h2 := ZMod.val_lt (p.2.2 α)
      omega
    have hd : (((p.2.2 α).val : ℕ) : ZMod (Q α)).val = (p.2.2 α).val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have h1 : (p.2.1 α + (((p.2.2 α).val : ℕ) : ZMod (Q α))).val = (p.2.1 α).val + (p.2.2 α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    simp only [combine_residue_families_1]
    rw [h1]
    push_cast
    ring
  have hA : ∀ α, ((A α).card : ℝ) ≤ sc.T ^ (-4 : ℝ) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := by
    intro α
    have hc := card_filter_coordinate (Z := fun α => ZMod (Q α)) α (fun x : ZMod (Q α) => Q α < x.val + q α)
    have ht := coordinate_extension_card_le (Q := Q α) (m := q α)
    rw [ZMod.card] at hc
    have hc' : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) * Q α ≤
        q α * Fintype.card (∀ α, ZMod (Q α)) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hc
      simp only [Nat.cast_mul] at this
      rw [this]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    have h_lt_421 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_loc_17165 : (q α : ℝ) ≤ Q α * sc.T ^ (-4 : ℝ) := by
      rw [Real.rpow_neg adj_101.le, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [le_mul_inv_iff₀ (by positivity)]
      exact hq α
    have hfb : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) ≤
        sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α)) := by
      have h3 : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) * Q α ≤
          (sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α))) * Q α := by
        calc _ ≤ _ := hc'
          _ ≤ (Q α * sc.T ^ (-4 : ℝ)) * Fintype.card (∀ α, ZMod (Q α)) :=
            mul_le_mul_of_nonneg_right h_loc_17165 (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 h_lt_421
    simp only [h_arg_14139, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    have h0 : (0 : ℝ) ≤ Fintype.card (∀ α, ZMod (Q₀ α)) := by positivity
    have h4 : (0 : ℝ) ≤ Fintype.card (∀ α, ZMod (q α)) := by positivity
    calc (Fintype.card (∀ α, ZMod (Q₀ α)) : ℝ) *
          (((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) *
            Fintype.card (∀ α, ZMod (q α)))
        ≤ (Fintype.card (∀ α, ZMod (Q₀ α)) : ℝ) *
          ((sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α))) * Fintype.card (∀ α, ZMod (q α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfb h4) h0
      _ = _ := by ring
  calc _ ≤ ((Finset.univ.biUnion A).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((A α).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _α : σ, sc.T ^ (-4 : ℝ) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := Finset.sum_le_sum fun α _ => hA α
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem log_modulus_scale_bound (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) (y : Inv_100 w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (h_le_32 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (p α))
    (h₀ : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) y (δ * √(Fintype.card σ)))
    (hq : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (p α)) :
    Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) y ((δ + 2 * neg_mul_error_bound sc 1) * √(Fintype.card σ)) := by
  classical
  have hj := ExtendedRiemannHypothesis_1.ModularDensity_1.combine_residues_padic_condition (Q₀ := Q₀) (Q := Q)
  have hMod := ModularSizeEstimate.scale_estimate_of_card_and_log_bounds hT hσ h_le_32 J₀ (le_refl (∑ α, Real.log (Q₀ α)))
  have hn := ExtendedRiemannHypothesis_1.ModularDensity_1.invariant_family_modulus_comparison hT hQ h_le_32 J₀ J
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_loc_6163 : (0 : ℝ) ≤ Fintype.card σ * sc.T ^ (-4 : ℝ) := by positivity
  have hτ₁ : (Fintype.card σ : ℝ) * sc.T ^ (-4 : ℝ) ≤ 1 := by
    have h_loc_8855 : (0 : ℝ) < sc.T := by linarith
    have h_le_8449 : 2 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      have := NonnegativeLogarithms.ten_mul_rpow_le_scale hT
      have := Real.rpow_nonneg h_loc_8855.le (1 / 1000 : ℝ)
      linarith
    calc (Fintype.card σ : ℝ) * sc.T ^ (-4 : ℝ) ≤ sc.T * sc.T ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right (hσ.trans h_le_8449) (by positivity)
      _ = sc.T ^ (1 + -4 : ℝ) := by rw [Real.rpow_add h_loc_8855, Real.rpow_one]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have hτ : ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
        combine_residue_families_1 (combine_residue_families_1 p.1 p.2.1) p.2.2 ≠ combine_residue_families_1 p.1 (combine_residue_families_1 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * sc.T ^ (-4 : ℝ)) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) :=
    combine_coordinates_condition hT hq
  have key := FiniteIndexData.comparison_of_bijective_action (DifferentialHeightData := ∀ α, ZMod (Q₀ α)) (Γ := ∀ α, ZMod (Q₀ α)) (Γ' := ∀ α, ZMod (Q α))
    (Δ := ∀ α, ZMod (q α)) (act := fun b d => combine_residue_families_1 b d) (act' := fun b d => combine_residue_families_1 b d)
    (j := fun a => combine_residue_families_1 a.1 a.2) (ξ := Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)
    (coordinate_values := Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (y := y)
    (fun d => combine_residue_coordinates_bijective d) hj 1 hn hMod h_loc_6163 hτ₁ (by convert hτ) h₀
  refine family_le_mono key ?_
  have hM1 : (Fintype.card σ : ℝ) = 0 ∨ 1 ≤ (Fintype.card σ : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have hS0 : (0 : ℝ) ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_le_32 α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  set v := sc.T⁻¹ with wed_100
  have height_cons_one_le_sum : 0 < v := inv_pos.mpr adj_101
  have h_loc_17048 : v * sc.T = 1 := inv_mul_cancel₀ adj_101.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [wed_100, one_div]; exact inv_anti₀ (by norm_num) sc.hundred_le_thirtieth_power
  have integral_base_eq : (sc.T ^ 4)⁻¹ = v ^ 4 := by rw [wed_100, inv_pow]
  have h_loc_12933 : sc.τ ≤ v ^ 4 := by
    have h2 : sc.e / sc.T ≤ v := by
      rw [div_eq_mul_inv, ← wed_100]
      have := sc.linear_count_le_log_cube
      calc sc.e * v ≤ 1 * v := mul_le_mul_of_nonneg_right (this.trans (by
            rw [one_div]; exact inv_le_one_of_one_le₀ pol_110)) height_cons_one_le_sum.le
        _ = v := one_mul v
    exact sc.tau_eq_1.trans (pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) h2 4)
  have hf : exists_uniform_approximation_exponent (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T ≤ 3 * (2 * v) := by
    rw [integral_base_eq]
    have hx0 : 0 ≤ 2 * v ^ 4 + sc.τ := by have := sc.tau_pos; positivity
    have hx3 : 2 * v ^ 4 + sc.τ ≤ 3 * v ^ 4 := by linarith
    have h_le_755 : v ^ 4 ≤ v ^ 2 * (1 / 100) ^ 2 := by
      rw [show v ^ 4 = v ^ 2 * v ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ height_cons_one_le_sum.le hv1 2) (by positivity)
    apply approximation_exponent_le hx0 (by positivity)
    · nlinarith
    · nlinarith
    · have hs : √(2 * v ^ 4 + sc.τ) * sc.T ≤ 1 := by
        have hle : 2 * v ^ 4 + sc.τ ≤ v ^ 2 := by nlinarith
        have h1 : √(2 * v ^ 4 + sc.τ) ≤ v := by
          calc √(2 * v ^ 4 + sc.τ) ≤ √(v ^ 2) := Real.sqrt_le_sqrt hle
            _ = v := Real.sqrt_sq height_cons_one_le_sum.le
        calc √(2 * v ^ 4 + sc.τ) * sc.T ≤ v * sc.T := mul_le_mul_of_nonneg_right h1 adj_101.le
          _ = 1 := h_loc_17048
      calc (2 * v ^ 4 + sc.τ) * sc.T = √(2 * v ^ 4 + sc.τ) * (√(2 * v ^ 4 + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √(2 * v ^ 4 + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √(2 * v ^ 4 + sc.τ) := mul_one _
  have he : 50 * sc.e ≤ v := by
    have h_le_6587 : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h2 : sc.T ^ (-2 : ℝ) = v ^ 2 := by
      rw [Real.rpow_neg adj_101.le, wed_100, inv_pow]; norm_cast
    have : v ^ 2 ≤ v * (1 / 100) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hv1 height_cons_one_le_sum.le
    linarith [hT.2.2]
  have hc0 : (0 : ℝ) ≤ 50 * sc.e + 4 * exists_uniform_approximation_exponent (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := by
    have := sc.ramification_index_pos; unfold exists_uniform_approximation_exponent; positivity
  have hc : 50 * sc.e + 4 * exists_uniform_approximation_exponent (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T ≤ 25 / sc.T := by
    rw [div_eq_mul_inv, ← wed_100]; linarith
  have hb := small_scale_rounding_bound hT hM1 hσ hS0 hS hc0 hc
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (δ + 2 * neg_mul_error_bound sc 1) * √(Fintype.card σ : ℝ) =
      δ * √(Fintype.card σ : ℝ) + neg_mul_error_bound sc 1 * √(Fintype.card σ : ℝ) + neg_mul_error_bound sc 1 * √(Fintype.card σ : ℝ) := by ring
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  linarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularAverage

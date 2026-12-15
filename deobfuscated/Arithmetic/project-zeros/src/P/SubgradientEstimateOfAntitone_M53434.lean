module

public import P.SiegelScaleBounds_M04396
public import P.Core_M63696
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SiegelUniformizationFstOfProd_M63204
public import P.FiltrationEstimateOfIndep_M18884
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.CombineResidueCoordinatesBijective_M33401
public import P.BoundedFamilyComparison_M48861
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SiegelUniformizationCompEquiv_M37323
public import P.RationalUltrascale_M24752
public import P.IndependentPairApproximation_M17583
public import P.EntropyLeLogCardOfLoc_M03106
public import P.IndexedPresentationEstimate_M10356

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularMeasure_11

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

private theorem combine_residue_coordinates_uniform (q' : σ → ℕ) [∀ α, NeZero (q' α)] :
    padic_coefficient_condition (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => combine_residue_families_1 d.2 d.1) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // combine_residue_families_1 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun X => ⟨(X, fun α => c α - ((X α).val : ZMod (q α))), by
        funext α; simp [combine_residue_families_1]⟩
      left_inv := by
        rintro ⟨⟨X, A⟩, h⟩
        subst h
        ext α <;> simp [combine_residue_families_1]
      right_inv := fun X => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem unit_height_estimate (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : Inv_100 w (∀ α, ZMod (q α))) :
    product_siegel_family_1 1 q' y = Inv_100.combine_siegel_families (exi_108 _ (combine_residue_coordinates_uniform q') y)
      (exi_108 Prod.snd snd_projection_condition (Inv_100.differential_height_data_of_coordinates_2 1)) := by
  unfold product_siegel_family_1 Inv_100.combine_siegel_families exi_108 Inv_100.exi_108 Inv_100.differential_height_data_of_coordinates_2
  congr

private theorem paired_coordinate_projection {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] (q' : σ → ℕ) [∀ α, NeZero (q' α)] :
    padic_coefficient_condition (fun z : (∀ α, ZMod (Q₀ α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
      fun α => (z.1 α, z.2.2 α)) := by
  intro c
  have e : {z : (∀ α, ZMod (Q₀ α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) //
      (fun α => (z.1 α, z.2.2 α)) = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun z => z.1.2.1
      invFun := fun X => ⟨(fun α => (c α).1, (X, fun α => (c α).2)), by funext α; rfl⟩
      left_inv := by
        rintro ⟨⟨a, X, A⟩, h⟩
        subst h
        rfl
      right_inv := fun X => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_mul_distrib]
  ring

private theorem residue_difference_map (M m : ℕ) [NeZero M] [NeZero m] :
    padic_coefficient_condition (fun z : ZMod M × ZMod m => z.1 - ((z.2.val : ℕ) : ZMod M)) := by
  intro c
  have e : {z : ZMod M × ZMod m // z.1 - ((z.2.val : ℕ) : ZMod M) = c} ≃ ZMod m :=
    { toFun := fun z => z.1.2
      invFun := fun d => ⟨(c + ((d.val : ℕ) : ZMod M), d), by simp⟩
      left_inv := by
        rintro ⟨⟨x, d⟩, h⟩
        subst h
        simp
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private theorem residue_approximation_of_small_ratio {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0} (q' : σ → ℕ)
    [∀ α, NeZero (q' α)] (J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (a α)) {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4) (h_le_5775 : 0 ≤ τ₀)
    (h_loc_1783 : ∀ α, (q α : ℝ) ≤ τ₀ * Q₀ α) (h_loc_17165 : ∀ α, Real.log (q α) ≤ sc.T) :
    Le (fun (B : ∀ α, ZMod (Q₀ α)) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        fun α => B α - (((d.2 α).val : ℕ) : ZMod (Q₀ α)))
      (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) (exi_108 Prod.snd snd_projection_condition (Inv_100.differential_height_data_of_coordinates_2 1))
      (Fintype.card σ * (70 * sc.e + 40 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T)) := by
  refine ⟨fun d => ?_, ?_⟩
  · exact (Equiv.subRight (fun α => (((d.2 α).val : ℕ) : ZMod (Q₀ α)))).bijective
  intro A V h_loc_752
  have one : ∀ x : w.A.M.F, (1 : ℝ≥0) • x = x := fun x => by simp
  have hU : siegel_uniformization_1 fun ω α => (A ω α, (V ω).2 α) := siegel_uniformization_1.comp h_loc_752 (paired_coordinate_projection (Q₀ := Q₀) (q := q) q')
  obtain ⟨hV1, -⟩ := joint_iff_marginals_and_independence.1 hU
  have hX' : ∀ α, siegel_uniformization_1 fun ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α)) := fun α =>
    siegel_uniformization_1.comp (hV1 α) (residue_difference_map (Q₀ α) (q α))
  have hΔ : ∀ α, Real.log (Fintype.card (ZMod (q α))) ≤ sc.T := fun α => by
    rw [ZMod.card]; exact h_loc_17165 α
  have hκ : ∀ α (d : ZMod (q α)), |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| ≤ τ₀ * Q₀ α := fun α d => by
    have hd : (d.val : ℝ) ≤ q α := by exact_mod_cast (ZMod.val_lt d).le
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact hd.trans (h_loc_1783 α)
  have hpr : ∀ α, thi_100 (fun ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α)) ≠
      valuation_of_directional_difference (fun ω => A ω α) (fun ω => -((((V ω).2 α).val : ℕ) : ℤ)) ω) ≤ τ₀ :=
    fun α => (ResidueSums.measure_eq_zero_of_forall_not_1 fun ω h => h (by simp [valuation_of_directional_difference, sub_eq_add_neg])).trans_le h_le_5775
  have key := w.indexed_filtration_entropy_estimate J₀ (fun α ω => A ω α) (fun α ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α)))
    (fun α ω => (V ω).2 α) hΔ hU hX' (fun α d => -((d.val : ℕ) : ℤ)) h_loc_6163 hκ hpr
  rw [dist_comm]
  change dist (w.invariant_approximation_element J₀ (fun α ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => (V ω).2 α))
    (w.invariant_approximation_element J₀ (fun α ω => A ω α) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => (V ω).2 α)) ≤ _
  rw [one]
  exact key

private theorem add_comm' {Γ : Type} [Fintype Γ] (y p : Inv_100 w Γ) : add y p = add p y := by
  unfold add Inv_100.combine_siegel_families
  congr 1
  funext X
  exact MetricCone.binary_sum_comm _ _

theorem coordinate_product_comparison {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0} (q' : σ → ℕ)
    [∀ α, NeZero (q' α)] (J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (a α)) (y : Inv_100 w (∀ α, ZMod (q α))) {δ₁ τ₀ : ℝ}
    (blo_104 : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) y δ₁) (h_loc_6163 : τ₀ ≤ 1 / 4) (h_le_5775 : 0 ≤ τ₀)
    (h_loc_1783 : ∀ α, (q α : ℝ) ≤ τ₀ * Q₀ α) (h_loc_17165 : ∀ α, Real.log (q α) ≤ sc.T) :
    Le (fun (B : ∀ α, ZMod (Q₀ α)) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        fun α => combine_residue_families_1 B (combine_residue_families_1 d.2 d.1) α - (((d.2 α).val : ℕ) : ZMod (Q₀ α)))
      (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) (product_siegel_family_1 1 q' y)
      (δ₁ + Fintype.card σ * (70 * sc.e + 40 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T)) := by
  have h1 := le_add_right_1 (action_le_reindex blo_104 (combine_residue_coordinates_uniform q'))
    (exi_108 Prod.snd snd_projection_condition (Inv_100.differential_height_data_of_coordinates_2 1))
  have h2 := le_add_right_1 (residue_approximation_of_small_ratio q' J₀ h_loc_6163 h_le_5775 h_loc_1783 h_loc_17165)
    (exi_108 _ (combine_residue_coordinates_uniform q') y)
  rw [add_comm'] at h2
  rw [unit_height_estimate]
  exact le_comp_add h1 h2

open Classical in
private theorem card_filter_uniform_map {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : padic_coefficient_condition f)
    (P : Θ → Prop) :
    (Finset.univ.filter fun x => P (f x)).card * Fintype.card Θ =
      (Finset.univ.filter P).card * Fintype.card Γ := by
  have h1 : (Finset.univ.filter fun x => P (f x)).card =
      ∑ c ∈ Finset.univ.filter P, (Finset.univ.filter fun x => f x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    · intro x hx
      simpa using hx
  have h2 : ∀ c, (Finset.univ.filter fun x => f x = c).card * Fintype.card Θ = Fintype.card Γ := by
    intro c
    have := hf c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, smul_eq_mul]

private theorem padic_coeff_comp {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : padic_coefficient_condition f) (hg : padic_coefficient_condition g) : padic_coefficient_condition (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := card_filter_uniform_map hf (fun d => g d = c)
  have a2 := hg c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at a2
  rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | hpos
  · have : IsEmpty Δ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Γ := ⟨fun x => isEmptyElim (f x)⟩
    simp [Fintype.card_eq_zero]
  · apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Finset.univ.filter fun x => (g ∘ f) x = c).card * Fintype.card Θ * Fintype.card Δ
        = (Finset.univ.filter fun x => g (f x) = c).card * Fintype.card Δ * Fintype.card Θ := by
          simp only [Function.comp]; ring
      _ = (Finset.univ.filter fun d => g d = c).card * Fintype.card Θ * Fintype.card Γ := by
          rw [a1]; ring
      _ = Fintype.card Γ * Fintype.card Δ := by rw [a2]; ring

private theorem padic_coefficient_prod_map {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Γ'} {g : Δ → Δ'} (hf : padic_coefficient_condition f) (hg : padic_coefficient_condition g) : padic_coefficient_condition (Prod.map f g) := by
  intro c
  have e : {x : Γ × Δ // Prod.map f g x = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), by ext <;> simp [y.1.2, y.2.2]⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod]
  have := hf c.1; have := hg c.2
  calc Nat.card {a // f a = c.1} * Nat.card {b // g b = c.2} * (Fintype.card Γ' * Fintype.card Δ')
      = (Nat.card {a // f a = c.1} * Fintype.card Γ') * (Nat.card {b // g b = c.2} * Fintype.card Δ') := by ring
    _ = _ := by rw [hf c.1, hg c.2]

private theorem coordinate_projection_condition_1 {Γ : σ → Type} [∀ α, Fintype (Γ α)] (α : σ) :
    padic_coefficient_condition (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

open Classical in
private theorem card_carry_pairs_le (n m : ℕ) [NeZero n] [NeZero m] (hnm : n ≤ m) :
    (Finset.univ.filter fun z : ZMod n × ZMod m => m ≤ z.2.val + z.1.val).card ≤ n * n := by
  have hsub : (Finset.univ.filter fun z : ZMod n × ZMod m => m ≤ z.2.val + z.1.val) ⊆
      (Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ.filter fun a : ZMod m => m - n ≤ a.val) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
    have := ZMod.val_lt z.1
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_univ, ZMod.card]
  refine Nat.mul_le_mul_left _ ?_
  have hinj : Set.InjOn (fun a : ZMod m => a.val - (m - n))
      (Finset.univ.filter fun a : ZMod m => m - n ≤ a.val : Finset (ZMod m)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    exact ZMod.val_injective m (by omega)
  have := Finset.card_le_card_of_injOn (fun a : ZMod m => a.val - (m - n)) (t := Finset.range n)
    (fun a ha => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_range, Set.mem_Iio]
      have := ZMod.val_lt a
      omega) hinj
  simpa using this

private theorem subgradient_estimate_of_antitone {c s n m N : ℝ} (hn : 0 < n) (hm : 0 < m) (h : c * (n * m) = s * N)
    (hs : s ≤ n * n) (hN : 0 ≤ N) : c ≤ n / m * N := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  have : n * (c * m) ≤ n * (n * N) := by nlinarith
  exact le_of_mul_le_mul_left this hn

omit [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] in
private theorem residue_add_without_wrap {Q₀ Q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (q' α)]
    (W : ∀ α, ZMod (Q₀ α)) (b : ∀ α, ZMod (Q α)) (X : ∀ α, ZMod (q' α)) (A : ∀ α, ZMod (q α)) (α : σ)
    (h1 : (A α).val + (X α).val < q α) (h2 : (b α).val + (X α).val < Q α) :
    combine_residue_families_1 (combine_residue_families_1 W b) (combine_residue_families_1 A X) α - (((A α).val : ℕ) : ZMod (Q₀ α)) = combine_residue_families_1 W (combine_residue_families_1 b X) α := by
  have hX1 : (X α).val < q α := by omega
  have hX2 : (X α).val < Q α := by omega
  have e1 : (A α + (((X α).val : ℕ) : ZMod (q α))).val = (A α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX1]; exact h1
  have e2 : (b α + (((X α).val : ℕ) : ZMod (Q α))).val = (b α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX2]; exact h2
  simp only [combine_residue_families_1, e1, e2]
  push_cast
  ring

open Classical in
theorem exists_injective_residue_lift {Q₀ Q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (q' α)]
    {T : ℝ} (hT : 1 ≤ T) (hq : ∀ α, (q' α : ℝ) * T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) ×
        ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (fun α => combine_residue_families_1 (combine_residue_families_1 p.1 p.2.1) (combine_residue_families_1 p.2.2.2 p.2.2.1) α -
          (((p.2.2.2 α).val : ℕ) : ZMod (Q₀ α))) ≠ combine_residue_families_1 p.1 (combine_residue_families_1 p.2.1 p.2.2.1)).card : ℝ) ≤
      2 * Fintype.card σ * (T ^ 4)⁻¹ * (Fintype.card (∀ α, ZMod (Q₀ α)) * Fintype.card (∀ α, ZMod (Q α)) *
        Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))) := by
  set h_loc_6507 := (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
  set N : ℝ := Fintype.card (∀ α, ZMod (Q₀ α)) * Fintype.card (∀ α, ZMod (Q α)) *
    Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
  have hN : (Fintype.card h_loc_6507 : ℝ) = N := by
    simp only [h_loc_6507, N, Fintype.card_prod]; push_cast; ring
  let tez_100 : σ → Finset h_loc_6507 := fun α => Finset.univ.filter fun p => q α ≤ (p.2.2.2 α).val + (p.2.2.1 α).val
  let twm_100 : σ → Finset h_loc_6507 := fun α => Finset.univ.filter fun p => Q α ≤ (p.2.1 α).val + (p.2.2.1 α).val
  have hsub : (Finset.univ.filter fun p : h_loc_6507 =>
        (fun α => combine_residue_families_1 (combine_residue_families_1 p.1 p.2.1) (combine_residue_families_1 p.2.2.2 p.2.2.1) α -
          (((p.2.2.2 α).val : ℕ) : ZMod (Q₀ α))) ≠ combine_residue_families_1 p.1 (combine_residue_families_1 p.2.1 p.2.2.1)) ⊆
      Finset.univ.biUnion fun α => tez_100 α ∪ twm_100 α := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_contra hn
    apply hp
    funext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, tez_100, twm_100,
      Finset.mem_filter, not_exists, not_or, not_le] at hn
    exact residue_add_without_wrap p.1 p.2.1 p.2.2.1 p.2.2.2 α (hn α).1 (hn α).2
  have lie_103 : 0 ≤ N := by positivity
  have hlo_172 : ∀ α, q' α ≤ q α := fun α => by
    have h := hq α
    have : (q' α : ℝ) ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) h
    exact_mod_cast this
  have h_loc_1783 : ∀ α, q' α ≤ Q α := fun α => by
    have h := hQ α
    have : (q' α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) h
    exact_mod_cast this
  have hw1 : ∀ α, ((tez_100 α).card : ℝ) ≤ (q' α / q α) * N := by
    intro α
    have hb : padic_coefficient_condition (Prod.map (fun a : ∀ β, ZMod (q' β) => a α) (fun a : ∀ β, ZMod (q β) => a α) ∘
        (Prod.snd ∘ Prod.snd : h_loc_6507 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))) :=
      padic_coeff_comp (padic_coeff_comp snd_projection_condition snd_projection_condition)
        (padic_coefficient_prod_map (coordinate_projection_condition_1 α) (coordinate_projection_condition_1 α))
    have hc := card_filter_uniform_map hb (fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val)
    have hw := card_carry_pairs_le (q' α) (q α) (hlo_172 α)
    have nor_101 : ((tez_100 α).card : ℝ) * ((q' α : ℝ) * q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      simp only [Fintype.card_prod, ZMod.card] at this
      push_cast at this
      try simp only [Function.comp] at this
      convert this using 4 <;> (ext; simp [tez_100])
    exact subgradient_estimate_of_antitone (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) nor_101 (by exact_mod_cast hw) lie_103
  have exists_norm_reduction : ∀ α, ((twm_100 α).card : ℝ) ≤ (q' α / Q α) * N := by
    intro α
    have hb : padic_coefficient_condition (fun p : h_loc_6507 => (p.2.2.1 α, p.2.1 α)) := by
      have h1 : padic_coefficient_condition (Prod.map (id : (∀ β, ZMod (Q β)) → _) (Prod.fst :
          (∀ β, ZMod (q' β)) × (∀ β, ZMod (q β)) → _)) :=
        padic_coefficient_prod_map (FiniteIndexData.uniform_fibers_of_equiv (Equiv.refl _)) fst_satisfies_prime_condition
      have h2 := padic_coeff_comp (padic_coeff_comp (snd_projection_condition (Φ := ∀ β, ZMod (Q₀ β))) h1)
        (FiniteIndexData.uniform_fibers_of_equiv (Equiv.prodComm (∀ β, ZMod (Q β)) (∀ β, ZMod (q' β))))
      exact padic_coeff_comp h2 (padic_coefficient_prod_map (coordinate_projection_condition_1 (Γ := fun β => ZMod (q' β)) α)
        (coordinate_projection_condition_1 (Γ := fun β => ZMod (Q β)) α))
    have hc := card_filter_uniform_map hb (fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val)
    have hw := card_carry_pairs_le (q' α) (Q α) (h_loc_1783 α)
    have nor_101 : ((twm_100 α).card : ℝ) * ((q' α : ℝ) * Q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      simp only [Fintype.card_prod, ZMod.card] at this
      push_cast at this
      try simp only [Function.comp] at this
      convert this using 4
      ext; simp
    exact subgradient_estimate_of_antitone (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) nor_101 (by exact_mod_cast hw) lie_103
  have integral_base_eq : (0 : ℝ) < T ^ 4 := by positivity
  have hr : ∀ α, (q' α : ℝ) / q α + q' α / Q α ≤ 2 * (T ^ 4)⁻¹ := by
    intro α
    have h1 : (q' α : ℝ) / q α ≤ (T ^ 4)⁻¹ := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)), ← div_eq_inv_mul,
        le_div_iff₀ integral_base_eq]
      exact hq α
    have h2 : (q' α : ℝ) / Q α ≤ (T ^ 4)⁻¹ := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)), ← div_eq_inv_mul,
        le_div_iff₀ integral_base_eq]
      exact hQ α
    linarith
  calc _ ≤ ((Finset.univ.biUnion fun α => tez_100 α ∪ twm_100 α).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((tez_100 α).card + (twm_100 α).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun α _ => Finset.card_union_le _ _)
    _ ≤ ∑ α : σ, (2 * (T ^ 4)⁻¹ * N) := by
        refine Finset.sum_le_sum fun α _ => ?_
        have := hr α
        nlinarith [hw1 α, exists_norm_reduction α]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ExtendedRiemannHypothesis_1.ModularMeasure_11

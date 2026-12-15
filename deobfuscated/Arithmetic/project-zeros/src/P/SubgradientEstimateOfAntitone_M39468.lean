module

public import P.SiegelScaleBounds_M04396
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.FiltrationEstimateOfIndep_M18884
public import P.UltrascaleSqrtBound_M63919
public import P.UniformUpperTailLe_M62115
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueMeasure_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.ModularMeasure_11

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ]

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


omit [Fintype σ] [DecidableEq σ] in
private theorem zmod_coordinate_no_wrap {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (B : ∀ α, ZMod (Q₀ α)) (B' : ∀ α, ZMod (Q α)) (Z : ∀ α, ZMod (q α)) (X : ∀ α, ZMod (q' α)) (α : σ)
    (h1 : (Z α).val + (X α).val < q α) (h2 : (B' α).val + (X α).val < Q α) :
    combine_residue_families_1 (combine_residue_families_1 B B') (combine_residue_families_1 Z X) α = combine_residue_families_1 (combine_residue_families_1 B Z) (combine_residue_families_1 B' X) α := by
  have hX1 : (X α).val < q α := by omega
  have hX2 : (X α).val < Q α := by omega
  have e1 : (Z α + (((X α).val : ℕ) : ZMod (q α))).val = (Z α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX1]; exact h1
  have e2 : (B' α + (((X α).val : ℕ) : ZMod (Q α))).val = (B' α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX2]; exact h2
  simp only [combine_residue_families_1, e1, e2]
  push_cast
  ring

open Classical in
theorem filtered_residue_card_le {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {T : ℝ} (hT : 1 ≤ T) (hq : ∀ α, (q' α : ℝ) * T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) ×
        ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        combine_residue_families_1 (combine_residue_families_1 p.2.1.1 p.2.1.2) (combine_residue_families_1 p.2.2.1 p.2.2.2) ≠
          combine_residue_families_1 (combine_residue_families_1 p.2.1.1 p.2.2.1) (combine_residue_families_1 p.2.1.2 p.2.2.2)).card : ℝ) ≤
      2 * Fintype.card σ * (T ^ 4)⁻¹ * (Fintype.card Unit *
        Fintype.card ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) *
        Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) := by
  set Ω := Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) × ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
  set N : ℝ := Fintype.card Unit * Fintype.card ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) *
    Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
  have hN : (Fintype.card Ω : ℝ) = N := by
    simp only [Ω, N, Fintype.card_prod]; push_cast; ring
  let tez_100 : σ → Finset Ω := fun α => Finset.univ.filter fun p => q α ≤ (p.2.2.1 α).val + (p.2.2.2 α).val
  let twm_100 : σ → Finset Ω := fun α => Finset.univ.filter fun p => Q α ≤ (p.2.1.2 α).val + (p.2.2.2 α).val
  have hsub : (Finset.univ.filter fun p : Ω =>
        combine_residue_families_1 (combine_residue_families_1 p.2.1.1 p.2.1.2) (combine_residue_families_1 p.2.2.1 p.2.2.2) ≠
          combine_residue_families_1 (combine_residue_families_1 p.2.1.1 p.2.2.1) (combine_residue_families_1 p.2.1.2 p.2.2.2)) ⊆
      Finset.univ.biUnion fun α => tez_100 α ∪ twm_100 α := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_contra hn
    apply hp
    funext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, tez_100, twm_100,
      Finset.mem_filter, not_exists, not_or, not_le] at hn
    exact zmod_coordinate_no_wrap p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 α (hn α).1 (hn α).2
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
    let f : Ω → ZMod (q' α) × ZMod (q α) := fun p => (p.2.2.2 α, p.2.2.1 α)
    have hb : padic_coefficient_condition f :=
      padic_coeff_comp (padic_coeff_comp (padic_coeff_comp (snd_projection_condition (Φ := Unit)) snd_projection_condition)
        (FiniteIndexData.uniform_fibers_of_equiv (Equiv.prodComm (∀ β, ZMod (q β)) (∀ β, ZMod (q' β)))))
        (padic_coefficient_prod_map (coordinate_projection_condition_1 (Γ := fun β => ZMod (q' β)) α)
          (coordinate_projection_condition_1 (Γ := fun β => ZMod (q β)) α))
    have hc := card_filter_uniform_map hb (fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val)
    have hw := card_carry_pairs_le (q' α) (q α) (hlo_172 α)
    have nor_101 : ((tez_100 α).card : ℝ) * ((q' α : ℝ) * q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
      push_cast at this
      convert this using 4 <;> first | rfl | (ext p; simp [tez_100, f])
    exact subgradient_estimate_of_antitone (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) nor_101 (by exact_mod_cast hw) lie_103
  have exists_norm_reduction : ∀ α, ((twm_100 α).card : ℝ) ≤ (q' α / Q α) * N := by
    intro α
    let f : Ω → ZMod (q' α) × ZMod (Q α) := fun p => (p.2.2.2 α, p.2.1.2 α)
    have hb : padic_coefficient_condition f :=
      padic_coeff_comp (padic_coeff_comp (padic_coeff_comp (snd_projection_condition (Φ := Unit))
          (padic_coefficient_prod_map (snd_projection_condition (Φ := ∀ β, ZMod (Q₀ β))) (snd_projection_condition (Φ := ∀ β, ZMod (q β)))))
        (FiniteIndexData.uniform_fibers_of_equiv (Equiv.prodComm (∀ β, ZMod (Q β)) (∀ β, ZMod (q' β)))))
        (padic_coefficient_prod_map (coordinate_projection_condition_1 (Γ := fun β => ZMod (q' β)) α)
          (coordinate_projection_condition_1 (Γ := fun β => ZMod (Q β)) α))
    have hc := card_filter_uniform_map hb (fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val)
    have hw := card_carry_pairs_le (q' α) (Q α) (h_loc_1783 α)
    have nor_101 : ((twm_100 α).card : ℝ) * ((q' α : ℝ) * Q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
      push_cast at this
      convert this using 4 <;> first | rfl | (ext p; simp [twm_100, f])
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

private theorem comparison_congr {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ coordinate_values : Inv_100 w Γ} {y y' : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = coordinate_values.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act coordinate_values y' δ := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X h_le_5470

private theorem siegel_family_le_transform {Γ Δ Θ scale_eq_1 : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype scale_eq_1]
    {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → scale_eq_1) (b : scale_eq_1 → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (square_corner_bounds_map ρ φ ξ) (square_corner_bounds_map ρ ψ y) δ := by
  have h' := lintegral_le_of_exceptional_set h (injective_action_transport h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine comparison_congr h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [zero_box_add_1]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [zero_box_add_1]
    rfl

omit [Fintype σ] [DecidableEq σ] in
private theorem combine_residue_coordinates_injective {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => combine_residue_families_1 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [combine_residue_families_1] at h'
  exact add_right_cancel h'

omit [DecidableEq σ] in
private theorem combine_residue_coordinates_bijective {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : ∀ α, ZMod (Q α) => combine_residue_families_1 a d := by
  rw [← Finite.injective_iff_bijective]
  exact combine_residue_coordinates_injective d

omit [DecidableEq σ] in
private theorem combine_residue_coordinates_prod {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (combine_residue_families_1 p.1 d.1, combine_residue_families_1 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (combine_residue_coordinates_injective d.1 h.1) (combine_residue_coordinates_injective d.2 h.2)

theorem modular_family_log_bound_1 (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q Q₀ Q' q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    [∀ α, NeZero (q' α)] {a : σ → ℕ → ℝ → ℝ≥0} (h_loc_21966 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (a α)) (y : Inv_100 w (∀ α, ZMod (q α))) {δ₁ S : ℝ}
    (hS : ∑ α, Real.log (Q₀ α) ≤ S) (hτ1 : 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ ≤ 1)
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α) (θ : ℝ≥0)
    (blo_104 : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) y δ₁) :
    Le combine_residue_families_1 (square_corner_bounds_lift θ Q' (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)) (square_corner_bounds_lift θ q' y)
      (δ₁ + Fintype.card σ * sc.T ^ (-10 : ℝ) +
        100 * Fintype.card σ * √sc.T * int_to_lex_product (2 * Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h1 := action_le_reindex blo_104 (combine_residues_padic_condition (Q₀ := q) (Q := q'))
  have hj : padic_coefficient_condition (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => combine_residue_families_1 p.2.1 p.2.2) :=
    padic_coeff_comp (snd_projection_condition (Φ := Unit)) (combine_residues_padic_condition (Q₀ := Q₀) (Q := Q'))
  have hn : SquareCornerBounds (square_corner_bounds_map 1 Prod.fst (exi_108 _ hj (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)))
      (square_corner_bounds_map 1 Prod.fst (exi_108 Prod.snd snd_projection_condition
        (exi_108 _ (combine_residues_padic_condition (Q₀ := Q₀) (Q := Q')) (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := filtered_residue_card_le (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') pol_110 hq hQ
  have h2 := FiniteIndexData.comparison_of_bijective_action (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (combine_residue_families_1 p.1 d.1, combine_residue_families_1 p.2 d.2))
    combine_residue_coordinates_prod hj 1 hn (invariant_pair_scale_estimate hT hσ h_loc_21966 J₀ hS) (by positivity) hτ1
    (by convert hc using 4) h1
  have h3 := siegel_family_le_transform h2 θ Prod.snd Prod.snd (fun e x => combine_residue_families_1 x e) (fun e => combine_residue_coordinates_injective e)
    (fun _ _ => rfl)
  have h4 := siegel_family_le_transform h3 2 Prod.fst Prod.fst (fun e x => combine_residue_families_1 x e) (fun e => combine_residue_coordinates_injective e)
    (fun _ _ => rfl)
  have h5 := siegel_family_le_transform h4 2 Prod.snd Prod.snd (fun e x => combine_residue_families_1 x e) (fun e => combine_residue_coordinates_injective e)
    (fun _ _ => rfl)
  have abv_100 := projective_image_relation h5 2
  have h7 := uniform_action_fst (h_loc_16278 := combine_residue_families_1) (fun d => combine_residue_coordinates_bijective d) (fun _ _ => rfl) abv_100
  refine family_le_mono (comparison_congr h7 (fun A => rfl) (fun X => rfl)) (le_of_eq ?_)
  ring

end ExtendedRiemannHypothesis_1.ResidueMeasure_3

module

public import P.EquivariantBijectionTransfer_M27969
public import P.SiegelUniformizationFstOfProd_M63204
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SquareCornerBoundsMap_M16091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueEquivalences

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem invariant_siegel_family_ext_1 {Γ : Type} [Fintype Γ] {ξ coordinate_values : Inv_100 w Γ} (h : ∀ X, ξ.Y X = coordinate_values.Y X) : ξ = coordinate_values := by
  obtain ⟨Y, _, _, _⟩ := ξ
  obtain ⟨Y', _, _, _⟩ := coordinate_values
  obtain rfl : Y = Y' := funext h
  rfl

theorem add_square_corner_eq_self {Γ Θ : Type} [Fintype Γ] [Fintype Θ] (ρ : ℝ≥0) (φ : Γ → Θ) (ξ : Inv_100 w Γ) :
    square_corner_bounds_map ρ φ ξ = add ξ (square_corner_bounds_map ρ φ (exists_bounded_local_ideal_expansion : Inv_100 w Γ)) :=
  invariant_siegel_family_ext_1 fun X => by
    show ξ.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => φ (X o)) =
      ξ.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => φ (X o)))
    rw [MetricCone.zero_box_add_1]

theorem siegel_family_le_transform {Γ Δ Θ scale_eq_1 : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype scale_eq_1] {act : Γ → Δ → Γ}
    {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → scale_eq_1)
    (b : scale_eq_1 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (square_corner_bounds_map ρ φ ξ) (square_corner_bounds_map ρ ψ y) δ := by
  rw [add_square_corner_eq_self ρ φ ξ, add_square_corner_eq_self ρ ψ y]
  have h' := lintegral_le_of_exceptional_set h (injective_action_transport h.1 ρ φ ψ b hb hφ)
  rwa [add_zero] at h'

theorem bijective_combine_residues {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => combine_residue_families_1 a d := by
  have e : (fun a : (∀ α, ZMod (Q α)) => combine_residue_families_1 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := rfl
  rw [e]
  exact (Equiv.addRight fun α => ((d α).val : ZMod (Q α))).bijective

theorem bijective_prod_shear_right {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : α × β => (s p.1, p.2 + k p.1) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h1
    exact Prod.ext rfl (add_right_cancel h2)
  · rintro ⟨a, b⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(a₀, b - k a₀), by simp⟩

theorem bijective_prod_shear_left {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : β × α => (p.1 + k p.2, s p.2) := by
  constructor
  · rintro ⟨b, a⟩ ⟨b', a'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h2
    exact Prod.ext (add_right_cancel h1) rfl
  · rintro ⟨b, a⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(b - k a₀, a₀), by simp⟩

theorem val_add_nat_cast_of_lt {n : ℕ} [NeZero n] (x : ZMod n) (d : ℕ) (h : x.val + d < n) :
    (x + (d : ZMod n)).val = x.val + d := by
  have hd : d < n := by omega
  have wed_100 : ((d : ZMod n)).val = d := ZMod.val_cast_of_lt hd
  rw [ZMod.val_add_of_lt (by rw [wed_100]; exact h), wed_100]

theorem padic_coefficient_precomp_equiv {Γ' Γ Δ : Type} [Fintype Γ'] [Fintype Γ] [Fintype Δ] (e : Γ' ≃ Γ)
    {f : Γ → Δ} (hf : padic_coefficient_condition f) : padic_coefficient_condition fun a => f (e a) := by
  intro c
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem invariant_residue_comparison {σ Γ' Δ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ'] [Fintype Δ'] [DecidableEq Γ'] {q q₁ : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] {y : Inv_100 w (∀ α, ZMod (q α))} {η : Inv_100 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le combine_residue_families_1 y η δ) (orbit_height : dist_le_of_observable_family_close y S Λ e) {f : Γ' → ∀ α, ZMod (q α)} (hf : padic_coefficient_condition f)
    {g : Δ' → ∀ α, ZMod (q₁ α)} (hg : padic_coefficient_condition g) {act' h_arg_8513 : Γ' → Δ' → Γ'}
    (h' : ∀ d, Function.Bijective fun a => act' a d) (h'' : ∀ d, Function.Bijective fun a => h_arg_8513 a d)
    (hcomm : ∀ a d, f (act' a d) = combine_residue_families_1 (f a) (g d)) (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ' × Δ' => h_arg_8513 p.1 p.2 ≠ act' p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ' * Fintype.card Δ')) :
    Le h_arg_8513 (FiniteIndexData.exi_108 f hf y) (FiniteIndexData.exi_108 g hg η) (δ + e + Λ * int_to_lex_product τ S) := by
  have h1 := action_le_reindex h hg
  have h2 := FiniteModelMeasure.equivariant_bijection_transfer h1 hf h' hcomm
  exact filtered_pair_density_bound h2 h'' h_loc_6163 hτ₁ (by convert hτ) (analytic_matrix_bounds_map_1 hf orbit_height)

section arithmetic_scheme_data

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' q₁ q₁' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def combine_swapped_residue_digits (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((combine_residue_families_1 d.2 d.1 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((combine_residue_families_1 x d.1 α).val : ZMod (q α))

def combine_residue_pairs_rev (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) :
    (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (combine_residue_families_1 a.1 d.1, a.2 + combine_swapped_residue_digits d a.1)

def combine_residue_digits (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((combine_residue_families_1 d.1 d.2 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((combine_residue_families_1 x d.2 α).val : ZMod (q α))

def combine_residue_pairs (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) :
    (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (a.1 + combine_residue_digits d a.2, combine_residue_families_1 a.2 d.2)

theorem padic_condition_combine_swap :
    padic_coefficient_condition fun v : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => combine_residue_families_1 v.2 v.1 :=
  padic_coefficient_precomp_equiv (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))
    snd_projection_condition

theorem padic_condition_combine :
    padic_coefficient_condition fun v : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => combine_residue_families_1 v.1 v.2 :=
  padic_coefficient_precomp_equiv ((Equiv.prodComm _ _).trans
    (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))) snd_projection_condition

set_option maxHeartbeats 800000 in
theorem siegel_family_comparison_of_density {y : Inv_100 w (∀ α, ZMod (q α))} {η : Inv_100 w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le combine_residue_families_1 y η δ) (orbit_height : dist_le_of_observable_family_close y S Λ e) (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le (fun (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
        (combine_residue_families_1 a.1 d.1, combine_residue_families_1 a.2 d.2))
      (product_siegel_family_1 1 q' y) (product_siegel_family_1 1 q₁' η) (δ + e + Λ * int_to_lex_product τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => combine_residue_pairs_rev a d :=
    fun d => bijective_prod_shear_right (bijective_combine_residues d.1) (combine_swapped_residue_digits d)
  have h_loc_13971 : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => (combine_residue_families_1 a.1 d.1, combine_residue_families_1 a.2 d.2) :=
    fun d => (bijective_combine_residues d.1).prodMap (bijective_combine_residues d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))), combine_residue_families_1 (combine_residue_pairs_rev a d).2 (combine_residue_pairs_rev a d).1 = combine_residue_families_1 (combine_residue_families_1 a.2 a.1) (combine_residue_families_1 d.2 d.1) := by
    intro a d
    funext α
    simp only [combine_residue_pairs_rev, combine_swapped_residue_digits, combine_residue_families_1, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      (combine_residue_families_1 p.1.1 p.2.1, combine_residue_families_1 p.1.2 p.2.2) ≠ combine_residue_pairs_rev p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext rfl (funext fun α => ?_)
      simp only [combine_residue_pairs_rev, combine_swapped_residue_digits, combine_residue_families_1, Pi.add_apply]
      rw [val_add_nat_cast_of_lt _ _ (hno α).2, val_add_nat_cast_of_lt _ _ (hno α).1]
      push_cast
      ring)
  have hc := invariant_residue_comparison h orbit_height (padic_condition_combine_swap (q := q) (q' := q')) (padic_condition_combine_swap (q := q₁) (q' := q₁')) hb' h_loc_13971 hcomm
    h_loc_6163 hτ₁ hsub
  rw [show product_siegel_family_1 1 q' y = square_corner_bounds_map 1 Prod.snd (FiniteIndexData.exi_108 _ (padic_condition_combine_swap (q := q) (q' := q')) y) from
      invariant_siegel_family_ext_1 fun _ => rfl,
    show product_siegel_family_1 1 q₁' η = square_corner_bounds_map 1 Prod.snd (FiniteIndexData.exi_108 _ (padic_condition_combine_swap (q := q₁) (q' := q₁')) η) from
      invariant_siegel_family_ext_1 fun _ => rfl]
  exact siegel_family_le_transform hc 1 Prod.snd Prod.snd (fun e a => combine_residue_families_1 a e) (fun e => (bijective_combine_residues e).1) fun _ _ => rfl

theorem analytic_matrix_exception_bound {y : Inv_100 w (∀ α, ZMod (q α))} {η : Inv_100 w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le combine_residue_families_1 y η δ) (orbit_height : dist_le_of_observable_family_close y S Λ e) (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le combine_residue_families_1 (exists_algebraically_closed_lift 1 q' y) (exists_algebraically_closed_lift 1 q₁' η) (δ + e + Λ * int_to_lex_product τ S) :=
  uniform_action_fst (fun d => bijective_combine_residues d) (fun _ _ => rfl) (siegel_family_comparison_of_density h orbit_height h_loc_6163 hτ₁ hτ)

set_option maxHeartbeats 800000 in
theorem analytic_map_exceptional_bound (θ : ℝ≥0) {y : Inv_100 w (∀ α, ZMod (q α))} {η : Inv_100 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le combine_residue_families_1 y η δ) (orbit_height : dist_le_of_observable_family_close y S Λ e) (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (combine_residue_families_1 a.1 d.1, combine_residue_families_1 a.2 d.2))
      (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' y)) (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q₁' η))
      (δ + e + Λ * int_to_lex_product τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => combine_residue_pairs a d :=
    fun d => bijective_prod_shear_left (bijective_combine_residues d.2) (combine_residue_digits d)
  have h_loc_13971 : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (combine_residue_families_1 a.1 d.1, combine_residue_families_1 a.2 d.2) :=
    fun d => (bijective_combine_residues d.1).prodMap (bijective_combine_residues d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))), combine_residue_families_1 (combine_residue_pairs a d).1 (combine_residue_pairs a d).2 = combine_residue_families_1 (combine_residue_families_1 a.1 a.2) (combine_residue_families_1 d.1 d.2) := by
    intro a d
    funext α
    simp only [combine_residue_pairs, combine_residue_digits, combine_residue_families_1, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) × ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      (combine_residue_families_1 p.1.1 p.2.1, combine_residue_families_1 p.1.2 p.2.2) ≠ combine_residue_pairs p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) * Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext (funext fun α => ?_) rfl
      simp only [combine_residue_pairs, combine_residue_digits, combine_residue_families_1, Pi.add_apply]
      rw [val_add_nat_cast_of_lt _ _ (hno α).2, val_add_nat_cast_of_lt _ _ (hno α).1]
      push_cast
      ring)
  have hc := invariant_residue_comparison h orbit_height (padic_condition_combine (q := q) (q' := q')) (padic_condition_combine (q := q₁) (q' := q₁')) hb' h_loc_13971 hcomm
    h_loc_6163 hτ₁ hsub
  rw [show extend_product_family θ q' y = square_corner_bounds_map θ Prod.snd (FiniteIndexData.exi_108 _ (padic_condition_combine (q := q) (q' := q')) y) from
      invariant_siegel_family_ext_1 fun _ => rfl,
    show extend_product_family θ q₁' η = square_corner_bounds_map θ Prod.snd (FiniteIndexData.exi_108 _ (padic_condition_combine (q := q₁) (q' := q₁')) η) from
      invariant_siegel_family_ext_1 fun _ => rfl]
  have hb : ∀ {Q Q₁ : σ → ℕ} (e : ∀ α, ZMod (Q₁ α)), Function.Injective fun a : (∀ α, ZMod (Q α)) => combine_residue_families_1 a e :=
    fun e => (bijective_combine_residues e).1
  have h1 := siegel_family_le_transform hc θ Prod.snd Prod.snd (fun e a => combine_residue_families_1 a e) hb fun _ _ => rfl
  have h2 := siegel_family_le_transform h1 2 Prod.fst Prod.fst (fun e a => combine_residue_families_1 a e) hb fun _ _ => rfl
  have h3 := siegel_family_le_transform h2 2 Prod.snd Prod.snd (fun e a => combine_residue_families_1 a e) hb fun _ _ => rfl
  exact projective_image_relation h3 2

theorem scaled_family_exception_bound (θ : ℝ≥0) {y : Inv_100 w (∀ α, ZMod (q α))} {η : Inv_100 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le combine_residue_families_1 y η δ) (orbit_height : dist_le_of_observable_family_close y S Λ e) (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le combine_residue_families_1 (square_corner_bounds_lift θ q' y) (square_corner_bounds_lift θ q₁' η) (δ + e + Λ * int_to_lex_product τ S) :=
  uniform_action_fst (fun d => bijective_combine_residues d) (fun _ _ => rfl) (analytic_map_exceptional_bound θ h orbit_height h_loc_6163 hτ₁ hτ)

theorem scaled_matrix_exception_bound (θ : ℝ≥0) {y : Inv_100 w (∀ α, ZMod (q α))} {η : Inv_100 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le combine_residue_families_1 y η δ) (orbit_height : dist_le_of_observable_family_close y S Λ e) (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (combine_residue_families_1 a.1 d.1, combine_residue_families_1 a.2 d.2))
      (prime_power_residue_family_condition.square_corner_bounds_map_1 θ q' y) (prime_power_residue_family_condition.square_corner_bounds_map_1 θ q₁' η) (δ + e + Λ * int_to_lex_product τ S) :=
  projective_image_relation (siegel_family_le_transform (analytic_map_exceptional_bound θ h orbit_height h_loc_6163 hτ₁ hτ) θ Prod.fst Prod.fst (fun e a => combine_residue_families_1 a e)
    (fun e => (bijective_combine_residues e).1) fun _ _ => rfl) θ

end arithmetic_scheme_data

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueEquivalences

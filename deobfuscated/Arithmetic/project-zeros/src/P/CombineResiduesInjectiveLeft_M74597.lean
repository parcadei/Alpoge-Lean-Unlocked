module

public import P.SiegelScaleBounds_M04396
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.FiltrationEstimateOfIndep_M18884
public import P.UltrascaleSqrtBound_M63919
public import P.UniformUpperTailLe_M62115
public import P.SubgradientEstimateOfAntitone_M39468
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularAverages

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.ModularMeasure_11

variable {w : com_125.FlatUltrafilterModel}

open Classical in
private theorem card_preimage_mul_card {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : padic_coefficient_condition f)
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

private theorem balanced_comp {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : padic_coefficient_condition f) (hg : padic_coefficient_condition g) : padic_coefficient_condition (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := card_preimage_mul_card hf (fun d => g d = c)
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

private theorem siegel_le_congr_values {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ coordinate_values : Inv_100 w Γ} {y y' : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = coordinate_values.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act coordinate_values y' δ := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X h_le_5470

private theorem action_le_map {Γ Δ Θ scale_eq_1 : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype scale_eq_1]
    {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → scale_eq_1) (b : scale_eq_1 → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (square_corner_bounds_map ρ φ ξ) (square_corner_bounds_map ρ ψ y) δ := by
  have h' := lintegral_le_of_exceptional_set h (injective_action_transport h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine siegel_le_congr_values h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [zero_box_add_1]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [zero_box_add_1]
    rfl

private theorem combine_residues_injective_left {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => combine_residue_families_1 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [combine_residue_families_1] at h'
  exact add_right_cancel h'

private theorem bijective_residue_translation {σ : Type} [Fintype σ] {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (combine_residue_families_1 p.1 d.1, combine_residue_families_1 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (combine_residues_injective_left d.1 h.1) (combine_residues_injective_left d.2 h.2)

theorem residue_modulus_comparison {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] (hT : modular_divisibility_data_condition_1 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q q' Q₀ Q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (h_le_32 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (θ : ℝ≥0) (J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (a α)) (y : Inv_100 w (∀ α, ZMod (q α))) {δ₁ : ℝ}
    (h : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) y δ₁) :
    Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (combine_residue_families_1 b.1 d.1, combine_residue_families_1 b.2 d.2))
      (global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ Q' (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)))))
      (global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' y))))
      (δ₁ + neg_mul_error_bound sc 1 * √(Fintype.card σ)) := by
  classical
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have first_period_eq : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_le_4907 : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ pol_110 (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 adj_101.le
        _ = sc.T ^ 4 := by ring
    have h_loc_11725 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ h_loc_22993
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_le_32 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add adj_101 _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
          _ = sc.T := Real.rpow_one _
  have h1 := action_le_reindex h (combine_residues_padic_condition (Q₀ := q) (Q := q'))
  have hj : padic_coefficient_condition (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => combine_residue_families_1 p.2.1 p.2.2) :=
    balanced_comp (snd_projection_condition (Φ := Unit)) (combine_residues_padic_condition (Q₀ := Q₀) (Q := Q'))
  have hn : SquareCornerBounds (square_corner_bounds_map 1 Prod.fst (exi_108 _ hj (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)))
      (square_corner_bounds_map 1 Prod.fst (exi_108 Prod.snd snd_projection_condition
        (exi_108 _ (combine_residues_padic_condition (Q₀ := Q₀) (Q := Q')) (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := ResidueMeasure_3.filtered_residue_card_le (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') pol_110 hq hQ'
  have h2 := FiniteIndexData.comparison_of_bijective_action (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (combine_residue_families_1 p.1 d.1, combine_residue_families_1 p.2 d.2))
    bijective_residue_translation hj 1 hn (invariant_pair_scale_estimate hT hσ h_le_32 J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl) h_le_4907 hτ1
    (by convert hc using 4) h1
  have h3 := action_le_map h2 θ Prod.snd Prod.snd (fun e x => combine_residue_families_1 x e) (fun e => combine_residues_injective_left e)
    (fun _ _ => rfl)
  have h_loc_24669 : Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (combine_residue_families_1 b.1 d.1, combine_residue_families_1 b.2 d.2))
      (extend_product_family θ Q' (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)) (extend_product_family θ q' y) _ :=
    siegel_le_congr_values h3 (fun A => rfl) (fun X => rfl)
  have h4 := action_le_map h_loc_24669 2 Prod.fst Prod.fst (fun e x => combine_residue_families_1 x e) (fun e => combine_residues_injective_left e)
    (fun _ _ => rfl)
  have h5 := action_le_map h4 2 Prod.snd Prod.snd (fun e x => combine_residue_families_1 x e) (fun e => combine_residues_injective_left e)
    (fun _ _ => rfl)
  have abv_100 := projective_image_relation h5 2
  have h7 := action_le_map abv_100 θ Prod.fst Prod.fst (fun e x => combine_residue_families_1 x e) (fun e => combine_residues_injective_left e)
    (fun _ _ => rfl)
  have h_loc_9582 := projective_image_relation h7 θ
  refine family_le_mono h_loc_9582 ?_
  have hb := ultrascale_sqrt_bound hT first_period_eq hσ h_le_4907 le_rfl hS0 hS
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have hf1 : 0 ≤ exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hf2 : 0 ≤ exists_uniform_approximation_exponent (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := Real.sqrt_nonneg _
  have hx1 : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    positivity
  have hx2 : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * exists_uniform_approximation_exponent (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) := by
    positivity
  linarith

end ExtendedRiemannHypothesis_1.ModularAverages

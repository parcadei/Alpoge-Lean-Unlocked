import P.SharpMordellBound_M56630
import P.EventFunctionalMono_M43777

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ResidueIndices.InseparableResidueComparison.PrimeResidues_7
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.PrimeLocalAnalysis Ari_102.number_field_zeta_condition.PrimeResidues_4 Ari_102.number_field_zeta_condition.FinitePrimeMeasures
  w_arith.E.SubmoduleLimitModel w_arith.E.ResidueIndices

theorem siegel_uniformization_unit_shear {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) {α γ : σ} (eva_108 : α ≠ γ)
    {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (prime_condition_of_surjective (weighted_univariate_substitution α γ b c) (weighted_substitution_surjective eva_108 hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [weighted_univariate_substitution]
  · simp [weighted_univariate_substitution, hδ]

theorem sharp_mordell_estimate : sharp_mordell_bound_1 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn eva_108 hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n))
      ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [reduce_mod_prime_int_cast hn] using hN) isUnit
    (by rw [reduce_mod_prime_int_cast hn, reduce_mod_prime_int_cast hn, div_mul_cancel₀ _ hp])
  simp only [reduce_mod_prime_int_cast hn] at bound
  have hinj : Function.Injective fun v => residue_point_over_closure (((N v : ℤ) : ZMod p)) := injective_of_injective_mod.comp hN
  have h_loc_6472 : ∀ v, siegel_uniformization_1 fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using siegel_uniformization_unit_shear hE eva_108 isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := siegel_uniformization_unit_shear hE eva_108 isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have h_loc_18658 := metric_cone_of_uniformizations hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := residue_point_over_closure (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := perfect_field_interpolant (K := AlgebraicClosure (ZMod p)) p (fun v => residue_point_over_closure (((N v : ℤ) : ZMod p))) z s with hh
  have exists_eval_growth_lipschitz := interpolate_dist_and_size_le W.mass p hinj u z s
  have norm_le_of_local_bound := interpolate_dist_and_size_le W.mass p hinj z z s
  have h_loc_6109 : MetricCone.isi_100 h ≤ k * MetricCone.isi_100 (ζ E a) := norm_le_of_local_bound.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => metric_cone_of_uniformizations hζ (h_loc_6472 v) hE a, Finset.sum_const,
        Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have mab_100 : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (perfect_field_interpolant (K := AlgebraicClosure (ZMod p)) p
        (fun v => residue_point_over_closure (((N v : ℤ) : ZMod p))) u s) h
    linarith [exists_eval_growth_lipschitz.1]
  have matrix_family_bilinear_form : k * MetricCone.isi_100 (ζ E a) ^ 2 -
      (paired_integrals_eq_diagonal n κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n κ (fun j => a (γ, j)) + e) ≤
      MetricCone.matrix_family_bilinear_form h (ζ (Function.update E α fun ω =>
          ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have not_countable_image_ball := cone_distance_bound_of_pairing hk h_loc_6109 h_loc_18658 matrix_family_bilinear_form mab_100
  refine ⟨not_countable_image_ball.1, not_countable_image_ball.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : MetricCone.isi_100 h = dist h 0 := rfl
  linarith

end w_arith.E.ResidueIndices.InseparableResidueComparison.PrimeResidues_7

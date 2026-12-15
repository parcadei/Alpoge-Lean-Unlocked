import P.BoundedAdjointLattice_M93939
import P.EventFunctionalMono_M43777

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.FiniteWeights_6

open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExplicitBounds_1.meromorphic_valuation_condition_2

private theorem uniformization_update_add_mul {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) {α γ : σ}
    (eva_108 : α ≠ γ) {b : ZMod (p ^ n)} (hb : IsUnit b) (c : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  convert hE.comp (PrimeLocalAnalysis.prime_condition_of_surjective (FinitePrimeMeasures.weighted_univariate_substitution α γ b c)
    (FinitePrimeMeasures.weighted_substitution_surjective eva_108 hb c)) using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [FinitePrimeMeasures.weighted_univariate_substitution]
  · simp [FinitePrimeMeasures.weighted_univariate_substitution, hδ]

def prime_residue_bound_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → characteristic_locus → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    IndependentSumAdditivity ζ κ κ₁ l → independent_sum_pair_condition ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → siegel_uniformization_1 (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v)
        (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (perfect_field_interpolant (K := AlgebraicClosure (ZMod p)) p (fun v => residue_point_over_closure (N v : ZMod p)) u
        (residue_point_over_closure ((s₁ : ZMod p) / s₂))) ≤ b →
    let adjoin_complex_parameters := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := isi_100 (ζ E a)
    let δ := k * e₀ + b
    let μ := paired_integrals_eq_diagonal n κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ matrix_family_bilinear_form x (ζ adjoin_complex_parameters a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ adjoin_complex_parameters a) ≤ δ / k + √(2 * μ / k) ∧
      isi_100 x ≤ k * r + δ

theorem prime_residue_estimate_12 : prime_residue_bound_15 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn eva_108 hk hE hN hs₂ hu hx
  dsimp only
  have h_loc_20053 : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hunit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => (N v : ZMod (p ^ n))) (s₂ : ZMod (p ^ n)) (s₁ : ZMod (p ^ n))
    ((s₁ : ZMod p) / s₂) hE (by simpa only [PrimeResidues_4.reduce_mod_prime_int_cast hn] using hN) hunit
    (by rw [PrimeResidues_4.reduce_mod_prime_int_cast hn, PrimeResidues_4.reduce_mod_prime_int_cast hn, div_mul_cancel₀ _ h_loc_20053])
  simp only [PrimeResidues_4.reduce_mod_prime_int_cast hn] at bound
  have h_loc_6472 : ∀ v, siegel_uniformization_1 fun ω δ =>
      Function.update E α (fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using uniformization_update_add_mul hE eva_108 isUnit_one (N v : ZMod (p ^ n))
  have h_loc_6445 := PrimeResidues_4.metric_cone_of_uniformizations hζ (uniformization_update_add_mul hE eva_108 hunit (s₁ : ZMod (p ^ n))) hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a
  set s := residue_point_over_closure ((s₁ : ZMod p) / (s₂ : ZMod p))
  set h := perfect_field_interpolant (K := AlgebraicClosure (ZMod p)) p (fun v => residue_point_over_closure (N v : ZMod p)) z s
  have hinj : Function.Injective fun v => residue_point_over_closure (N v : ZMod p) :=
    PrimeResidues_4.injective_of_injective_mod.comp hN
  have h_le_7412 : isi_100 h ≤ k * isi_100 (ζ E a) := (interpolate_dist_and_size_le W.mass p hinj z z s).2.trans_eq <| by
    simp [z, PrimeResidues_4.metric_cone_of_uniformizations hζ (h_loc_6472 _) hE a]
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  have h_loc_19040 : dist x h ≤ k * e₀ + b := by
    linarith [(interpolate_dist_and_size_le W.mass p hinj u z s).1,
      dist_triangle x (perfect_field_interpolant (K := AlgebraicClosure (ZMod p)) p (fun v => residue_point_over_closure (N v : ZMod p)) u s) h]
  have hip : k * isi_100 (ζ E a) ^ 2 - (paired_integrals_eq_diagonal n κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n κ (fun j => a (γ, j)) + e)
      ≤ matrix_family_bilinear_form h (ζ (Function.update E α fun ω =>
        (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω) a) := by
    linarith
  have h_loc_11649 := PrimeResidues_4.cone_distance_bound_of_pairing hk h_le_7412 h_loc_6445 hip h_loc_19040
  refine ⟨h_loc_11649.1, h_loc_11649.2, ?_⟩
  have hx₀ : isi_100 x = dist x 0 := rfl
  have hh₀ : isi_100 h = dist h 0 := rfl
  linarith [dist_triangle x h 0]

end ExplicitBounds_1.FiniteWeights_6

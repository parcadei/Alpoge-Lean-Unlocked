module

public import P.TendstoCenteredValueLog_M64399

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.ResidueIntegration_1
open _root_.Ari_102 _root_.Ari_102.number_field_zeta_condition
open MetricCone PrimeLocalAnalysis Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section siegel_uniformization_1
variable {R : Type} [CommRing R] [Fintype R] {E : σ → characteristic_locus → R}

theorem siegel_uniformization_unit_shear (hE : siegel_uniformization_1 fun ω δ => E δ ω) (eva_108 : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    siegel_uniformization_1 fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  rcases hβ with ⟨u, rfl⟩
  have h_ne_170 : γ ≠ α := eva_108.symm
  let sh : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (↑u * x α + χ * x γ)
      invFun := fun y => update y α (↑u⁻¹ * (y α - χ * y γ))
      left_inv := fun x => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, h_ne_170]
      right_inv := fun y => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, h_ne_170] }
  convert hE.comp (uniform_fibers_of_equiv sh) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [sh, hδ]

theorem uniformization_pair_of_ne (hE : siegel_uniformization_1 fun ω δ => E δ ω) (eva_108 : α ≠ γ) : siegel_uniformization_1 fun ω => (E α ω, E γ ω) := by
  exact hE.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨fun δ => if δ = α then x.1 else x.2, Prod.ext (by simp) (by simp [eva_108.symm])⟩)
end siegel_uniformization_1

section arithmetic_scheme_data
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem exists_common_number_field {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * reduce_mod_prime β = reduce_mod_prime χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  unfold reduce_mod_prime at h
  have orbit_height : ((β.val * s.val : ℕ) : ZMod p) = ((χ.val : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val s, mul_comm]; exact h
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 orbit_height)
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  have hk' := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val] at hk'
  linear_combination hk'

theorem exists_residue_digit_decomposition_1 (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (reduce_mod_prime χ).val + p * χ' := by
  refine ⟨((χ.val / p : ℕ) : ZMod (p ^ n)), ?_⟩
  rw [reduce_mod_prime, ZMod.val_natCast, one_mul]
  conv_lhs => rw [← ZMod.natCast_zmod_val χ, ← Nat.mod_add_div χ.val p]
  push_cast; ring

theorem is_unit_sub_of_ne_mod_prime {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.1 Fact.out).irreducible
  have padic_norm_le_of_dvd : ¬ (p : ℤ) ∣ (t.val : ℤ) - s.val := fun d => h <| Eq.symm <| sub_eq_zero.1 <| by
    simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d
  have hcop : IsCoprime ((p : ℤ) ^ n) ((t.val : ℤ) - s.val) := ((Irreducible.coprime_iff_not_dvd hirr).2 padic_norm_le_of_dvd).pow_left
  simpa only [Int.cast_sub, Int.cast_natCast] using
    (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by rwa [Nat.cast_pow])
end arithmetic_scheme_data

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → characteristic_locus → ZMod (p ^ n)}

def top_differential_form (E : σ → characteristic_locus → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : characteristic_locus) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def exists_branched_fibers_and_pullback (E : σ → characteristic_locus → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → characteristic_locus → ZMod (p ^ n) :=
  update E α (top_differential_form E α γ s)
def product_expansion_of_local_factors (E : σ → characteristic_locus → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → characteristic_locus → ZMod (p ^ n) :=
  update (exists_branched_fibers_and_pullback E α γ s) γ (top_differential_form E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem shear_eq_update (s : ZMod p) : exists_branched_fibers_and_pullback E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  unfold exists_branched_fibers_and_pullback top_differential_form
  simp only [one_mul]

theorem branched_fibre_linear_combination (eva_108 : α ≠ γ) (s t : ZMod p) : product_expansion_of_local_factors E α γ s t = update (exists_branched_fibers_and_pullback E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * exists_branched_fibers_and_pullback E α γ s γ ω + 1 * exists_branched_fibers_and_pullback E α γ s α ω := by
  unfold product_expansion_of_local_factors; congr 1; ext ω
  simp only [exists_branched_fibers_and_pullback, top_differential_form, update_self, update_of_ne eva_108.symm]
  ring

theorem local_factor_swap (eva_108 : α ≠ γ) (s t : ZMod p) : product_expansion_of_local_factors E α γ t s ∘ Equiv.swap α γ = product_expansion_of_local_factors E α γ s t := by
  funext δ
  by_cases hα : δ = α
  · subst hα; simp [product_expansion_of_local_factors, exists_branched_fibers_and_pullback, update_of_ne eva_108]
  by_cases hγ : δ = γ
  · subst hγ; simp [product_expansion_of_local_factors, exists_branched_fibers_and_pullback, update_of_ne eva_108]
  simp [product_expansion_of_local_factors, exists_branched_fibers_and_pullback, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : siegel_uniformization_1 fun ω δ => E δ ω) (eva_108 : α ≠ γ)
include hE eva_108

omit [Fact p.Prime] in
theorem uniformization_projective_transform (s : ZMod p) : siegel_uniformization_1 fun ω δ => exists_branched_fibers_and_pullback E α γ s δ ω := by
  rw [shear_eq_update (E := E) s]; exact siegel_uniformization_unit_shear hE eva_108 isUnit_one _

theorem uniformization_pair_interchange {s t : ZMod p} (h : s ≠ t) : siegel_uniformization_1 fun ω δ => product_expansion_of_local_factors E α γ s t δ ω := by
  rw [branched_fibre_linear_combination (E := E) eva_108 s t]; exact siegel_uniformization_unit_shear (uniformization_projective_transform hE eva_108 s) eva_108.symm (is_unit_sub_of_ne_mod_prime h) _

variable {W : PrimeLocalAnalysis.prime_measure_space_2 p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem residue_update_comparison {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, norm_kronecker_eq_mul (fun j => w (α, l, j)) m ≤ norm_kronecker_eq_mul (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  rcases hβ with ⟨u, rfl⟩
  simpa using 𝒥.finite_polynomial_system_estimate E w α γ u χ 0 eva_108 hE h

theorem combination_update_unit {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, norm_kronecker_eq_mul (fun j => w (α, l, j)) (m + 1) ≤ norm_kronecker_eq_mul (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (exists_branched_fibers_and_pullback E α γ s) w := by
  rcases hβ with ⟨u, rfl⟩
  have key := 𝒥.finite_polynomial_system_estimate (exists_branched_fibers_and_pullback E α γ s) w α γ u χ' 1 eva_108 (uniformization_projective_transform hE eva_108 s) h
  rw [← key, exists_branched_fibers_and_pullback, update_idem]
  congr 2; ext ω
  rw [hs]; simp only [top_differential_form, update_self, update_of_ne eva_108.symm, Fin.val_one, pow_one]; ring

theorem comb_branch_eq (s : ZMod p) (h : ∀ l m, norm_kronecker_eq_mul (fun j => w (α, l, j)) m ≤ norm_kronecker_eq_mul (fun j => w (γ, l, j)) m) :
    𝒥.comb (exists_branched_fibers_and_pullback E α γ s) w = 𝒥.comb E w := by
  have := residue_update_comparison hE eva_108 𝒥 isUnit_one (s.val : ZMod (p ^ n)) h
  rwa [← shear_eq_update] at this

theorem local_factor_expansion_eq_combination {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, norm_kronecker_eq_mul (fun j => w (γ, l, j)) m ≤ norm_kronecker_eq_mul (fun j => w (α, l, j)) m) :
    𝒥.comb (exists_branched_fibers_and_pullback E α γ s) w = 𝒥.comb (product_expansion_of_local_factors E α γ s t) w := by
  rw [branched_fibre_linear_combination eva_108]; exact (residue_update_comparison (uniformization_projective_transform hE eva_108 s) eva_108.symm 𝒥 (is_unit_sub_of_ne_mod_prime hst) 1 h).symm

theorem comb_swap_factors {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, norm_kronecker_eq_mul (fun j => w (γ, l, j)) m ≤ norm_kronecker_eq_mul (fun j => w (α, l, j)) m) :
    𝒥.comb (exists_branched_fibers_and_pullback E α γ t) w = 𝒥.comb (product_expansion_of_local_factors E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  have hsub := 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (uniformization_pair_interchange hE eva_108 hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq
  rw [local_factor_expansion_eq_combination hE eva_108 𝒥 hst.symm h, hsub]; simp only [Equiv.coe_toEmbedding]; rw [local_factor_swap eva_108 s t]

end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.ResidueIntegration_1

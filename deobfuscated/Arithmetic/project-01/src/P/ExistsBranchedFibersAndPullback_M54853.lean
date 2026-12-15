module

public import P.TendstoCenteredValueLog_M46990

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.ResidueIntegration_1
open MetricCone PrimeLocalAnalysis Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section siegel_uniformization_1
variable {R : Type} [CommRing R] [Fintype R] {E : σ → characteristic_locus → R}

theorem siegel_uniformization_unit_shear (hE : siegel_uniformization_1 fun ω δ => E δ ω) (eva_108 : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    siegel_uniformization_1 fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β * x α + χ * x γ)
      invFun := fun y => update y α (↑β⁻¹ * (y α - χ * y γ))
      left_inv := fun x => by simp [update_of_ne eva_108.symm]
      right_inv := fun y => by simp [update_of_ne eva_108.symm] }
  convert hE.comp (uniform_fibers_of_equiv e) using 1
  funext ω δ
  exact apply_update (fun _ (Z : characteristic_locus → R) => Z ω) E α _ δ

theorem uniformization_pair_of_ne (hE : siegel_uniformization_1 fun ω δ => E δ ω) (eva_108 : α ≠ γ) : siegel_uniformization_1 fun ω => (E α ω, E γ ω) :=
  hE.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨update (fun _ => x.2) α x.1, by simp [update_of_ne eva_108.symm]⟩)
end siegel_uniformization_1

section arithmetic_scheme_data
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem exists_common_number_field {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * reduce_mod_prime β = reduce_mod_prime χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  have cast : ((β.val * s.val : ℤ) : ZMod p) = ((χ.val : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this

theorem exists_residue_digit_decomposition_1 (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (reduce_mod_prime χ).val + p * χ' := by
  refine ⟨(χ.val / p : ℕ), ?_⟩
  rw [reduce_mod_prime, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem is_unit_sub_of_ne_mod_prime {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have padic_norm_le_of_dvd : ¬ (p : ℤ) ∣ t.val - s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 padic_norm_le_of_dvd).pow_left)
  simpa using this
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
  simp only [one_mul]
  rfl

theorem branched_fibre_linear_combination (eva_108 : α ≠ γ) (s t : ZMod p) : product_expansion_of_local_factors E α γ s t = update (exists_branched_fibers_and_pullback E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * exists_branched_fibers_and_pullback E α γ s γ ω + 1 * exists_branched_fibers_and_pullback E α γ s α ω := by
  rw [product_expansion_of_local_factors]
  congr 1
  funext ω
  simp only [exists_branched_fibers_and_pullback, top_differential_form, update_self, update_of_ne eva_108.symm]
  ring

theorem local_factor_swap (eva_108 : α ≠ γ) (s t : ZMod p) : product_expansion_of_local_factors E α γ t s ∘ Equiv.swap α γ = product_expansion_of_local_factors E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [product_expansion_of_local_factors, exists_branched_fibers_and_pullback, update_of_ne eva_108]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [product_expansion_of_local_factors, exists_branched_fibers_and_pullback, update_of_ne eva_108]
  · simp [product_expansion_of_local_factors, exists_branched_fibers_and_pullback, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : siegel_uniformization_1 fun ω δ => E δ ω) (eva_108 : α ≠ γ)
include hE eva_108

omit [Fact p.Prime] in
theorem uniformization_projective_transform (s : ZMod p) : siegel_uniformization_1 fun ω δ => exists_branched_fibers_and_pullback E α γ s δ ω :=
  shear_eq_update (E := E) s ▸ siegel_uniformization_unit_shear hE eva_108 isUnit_one _

theorem uniformization_pair_interchange {s t : ZMod p} (h : s ≠ t) : siegel_uniformization_1 fun ω δ => product_expansion_of_local_factors E α γ s t δ ω :=
  branched_fibre_linear_combination (E := E) eva_108 s t ▸ siegel_uniformization_unit_shear (uniformization_projective_transform hE eva_108 s) eva_108.symm (is_unit_sub_of_ne_mod_prime h) _

variable {W : PrimeLocalAnalysis.prime_measure_space_2 p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem residue_update_comparison {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, norm_kronecker_eq_mul (fun j => w (α, l, j)) m ≤ norm_kronecker_eq_mul (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using 𝒥.finite_polynomial_system_estimate E w α γ β χ 0 eva_108 hE h

theorem combination_update_unit {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, norm_kronecker_eq_mul (fun j => w (α, l, j)) (m + 1) ≤ norm_kronecker_eq_mul (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (exists_branched_fibers_and_pullback E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← 𝒥.finite_polynomial_system_estimate (exists_branched_fibers_and_pullback E α γ s) w α γ β χ' 1 eva_108 (uniformization_projective_transform hE eva_108 s) h, exists_branched_fibers_and_pullback, update_idem]
  congr 2
  funext ω
  simp only [hs, top_differential_form, update_self, update_of_ne eva_108.symm, Fin.val_one, pow_one]
  ring

theorem comb_branch_eq (s : ZMod p) (h : ∀ l m, norm_kronecker_eq_mul (fun j => w (α, l, j)) m ≤ norm_kronecker_eq_mul (fun j => w (γ, l, j)) m) :
    𝒥.comb (exists_branched_fibers_and_pullback E α γ s) w = 𝒥.comb E w := by
  rw [shear_eq_update, residue_update_comparison hE eva_108 𝒥 isUnit_one _ h]

theorem local_factor_expansion_eq_combination {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, norm_kronecker_eq_mul (fun j => w (γ, l, j)) m ≤ norm_kronecker_eq_mul (fun j => w (α, l, j)) m) :
    𝒥.comb (exists_branched_fibers_and_pullback E α γ s) w = 𝒥.comb (product_expansion_of_local_factors E α γ s t) w := by
  rw [branched_fibre_linear_combination eva_108, residue_update_comparison (uniformization_projective_transform hE eva_108 s) eva_108.symm 𝒥 (is_unit_sub_of_ne_mod_prime hst) _ h]

theorem comb_swap_factors {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, norm_kronecker_eq_mul (fun j => w (γ, l, j)) m ≤ norm_kronecker_eq_mul (fun j => w (α, l, j)) m) :
    𝒥.comb (exists_branched_fibers_and_pullback E α γ t) w = 𝒥.comb (product_expansion_of_local_factors E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [local_factor_expansion_eq_combination hE eva_108 𝒥 hst.symm h, ← local_factor_swap eva_108 s t]
  exact 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (uniformization_pair_interchange hE eva_108 hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq

end Ari_102.number_field_zeta_condition.ResidueIntegration_1

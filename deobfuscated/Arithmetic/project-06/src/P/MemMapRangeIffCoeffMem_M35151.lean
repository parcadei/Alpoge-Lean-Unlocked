module
public import P.PrimePowerFiberScaling_M78551
public import P.ExistsFiniteTorsionPairWitness_M83815

@[expose] public section

namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private theorem has_series_congr {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hfg : ∀ τ, f τ = g τ) (h : has_modular_expansion p A f φ) : has_modular_expansion p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem has_modular_expansion_one (p : ℕ) : has_modular_expansion p 0 (fun _ => 1) 1 := fun τ => by
  convert hasSum_single (f := fun n => PowerSeries.coeff n (1 : PowerSeries ℂ) *
    Function.Periodic.qParam p τ ^ n) 0 (fun n hn => by simp [PowerSeries.coeff_one, hn]) using 1
  simp

private theorem has_modular_expansion_prod {p : ℕ} (hp : 0 < p) {ι : Type*} (t : Finset ι) (A : ι → ℕ)
    (f : ι → ℍ → ℂ) (φ : ι → PowerSeries ℂ) (h : ∀ i ∈ t, has_modular_expansion p (A i) (f i) (φ i)) :
    has_modular_expansion p (∑ i ∈ t, A i) (fun τ => ∏ i ∈ t, f i τ) (∏ i ∈ t, φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using has_modular_expansion_one p
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine has_series_congr (fun τ => ?_) ((h a (Finset.mem_insert_self _ _)).mul hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simp [Finset.prod_insert ha]

private theorem mem_map_range_iff_coeff_mem {R : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map R.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ R := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    simp [PowerSeries.coeff_map]
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨_, h n⟩, ?_⟩
    ext n
    simp [PowerSeries.coeff_map]

private theorem constant_mem_power_series_map_range {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) :
    PowerSeries.C c ∈ (PowerSeries.map R.subtype).range := by
  refine mem_map_range_iff_coeff_mem.2 fun n => ?_
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact R.zero_mem

private theorem variable_mem_power_series_map_range {R : Subring ℂ} :
    (PowerSeries.X : PowerSeries ℂ) ∈ (PowerSeries.map R.subtype).range :=
  ⟨PowerSeries.X, PowerSeries.map_X _⟩

private theorem residue_pair_product_divisibility (p E : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p)
    (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k M : ℕ) (c y : ℂ) (hs : (a, b) ∈ s)
    (hk : 0 < k) (hc : c ≠ 0) (hyR : y ∈ prime_complex_subring p) (h_mem_2362 : c * y = (p : ℂ) ^ M)
    (height_bound_prod : ∀ τ, (∏ x ∈ s, (p : ℂ) ^ E * residue_pair_modular_value p x.1 x.2 τ) ^ k = c)
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x ∈ s, ∃ β : PowerSeries ℂ, (∀ n, PowerSeries.coeff n β ∈ prime_complex_subring p) ∧
      has_modular_expansion p (2 * p) (fun τ => (p : ℂ) ^ E * residue_pair_modular_value p x.1 x.2 τ) β) :
    ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ prime_complex_subring p ∧ β' n ∈ prime_complex_subring p) ∧
      has_fourier_expansion_2 p A (fun τ => p ^ m * residue_pair_modular_value p a b τ) β ∧
      has_fourier_expansion_2 p A (fun τ => p ^ m / residue_pair_modular_value p a b τ) β' := by
  classical
  have hp : 0 < p := (prime_power_fiber_scaling_of_one_lt p).pos
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set R := prime_complex_subring p
  set S := (PowerSeries.map R.subtype).range
  set V : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x τ => (p : ℂ) ^ E * residue_pair_modular_value p x.1 x.2 τ with hV
  have h_le_873 : ∀ x, ∃ β : PowerSeries ℂ, x ∈ s → β ∈ S ∧ has_modular_expansion p (2 * p) (V x) β := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨β, h_mem_1689, hβ⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad x hx
      exact ⟨β, fun _ => ⟨mem_map_range_iff_coeff_mem.2 h_mem_1689, hβ⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose β hβ using h_le_873
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h₁ : has_modular_expansion p (2 * p) (fun τ => (p : ℂ) ^ (M + E) * residue_pair_modular_value p a b τ)
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b)) :=
    has_series_congr (fun τ => by simp only [hV]; ring) (((hβ _ hs).2).expansion_const_mul ((p : ℂ) ^ M))
  set A₂ := j * (2 * p) + ∑ x ∈ s.erase (a, b), (j + 1) * (2 * p)
  set φ₂ := PowerSeries.C ((p : ℂ) ^ (2 * E) * y) *
    (β (a, b) ^ j * ∏ x ∈ s.erase (a, b), β x ^ (j + 1))
  have hP : has_modular_expansion p (∑ x ∈ s.erase (a, b), (j + 1) * (2 * p))
      (fun τ => ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1)) (∏ x ∈ s.erase (a, b), β x ^ (j + 1)) :=
    has_modular_expansion_prod hp _ (fun _ => (j + 1) * (2 * p)) (fun x τ => V x τ ^ (j + 1)) _
      fun x hx => (hβ x (Finset.mem_of_mem_erase hx)).2.pow hp (j + 1)
  have h₂' : has_modular_expansion p A₂ (fun τ => (p : ℂ) ^ (2 * E) * y *
      (V (a, b) τ ^ j * ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1))) φ₂ :=
    (((hβ _ hs).2.pow hp j).mul hp hP).expansion_const_mul _
  have h₂ : has_modular_expansion p A₂ (fun τ => (p : ℂ) ^ (M + E) / residue_pair_modular_value p a b τ) φ₂ := by
    refine has_series_congr (fun τ => ?_) h₂'
    have hτ := height_bound_prod τ
    rw [← Finset.mul_prod_erase s _ hs] at hτ
    have h_loc_17346 : V (a, b) τ * ∏ x ∈ s.erase (a, b), V x τ ≠ 0 := by
      intro h0
      apply hc
      rw [← hτ]
      simp only [hV] at h0 ⊢
      rw [h0, zero_pow (Nat.succ_ne_zero j)]
    have hU : residue_pair_modular_value p a b τ ≠ 0 := by
      intro h0
      apply h_loc_17346
      simp [hV, h0]
    rw [eq_div_iff hU, Finset.prod_pow]
    apply mul_right_cancel₀ (pow_ne_zero E hp0)
    simp only [hV] at hτ ⊢
    linear_combination ((p : ℂ) ^ (2 * E) * y) * hτ + (p : ℂ) ^ (2 * E) * h_mem_2362
  refine ⟨M + E, 2 * p + A₂, fun n => PowerSeries.coeff n (PowerSeries.X ^ A₂ *
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b))),
    fun n => PowerSeries.coeff n (PowerSeries.X ^ (2 * p) * φ₂), fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine mem_map_range_iff_coeff_mem.1 (S.mul_mem (S.pow_mem variable_mem_power_series_map_range _)
      (S.mul_mem (constant_mem_power_series_map_range (R.pow_mem (natCast_mem R p) M)) (hβ _ hs).1)) n
  · refine mem_map_range_iff_coeff_mem.1 (S.mul_mem (S.pow_mem variable_mem_power_series_map_range _)
      (S.mul_mem (constant_mem_power_series_map_range (R.mul_mem (R.pow_mem (natCast_mem R p) _) hyR))
        (S.mul_mem (S.pow_mem (hβ _ hs).1 j)
          (S.prod_mem fun x hx => S.pow_mem (hβ x (Finset.mem_of_mem_erase hx)).1 _)))) n
  · have h := h₁.has_modular_expansion_shift A₂
    exact ⟨h.mdifferentiable_apply hp, h⟩
  · have h := h₂.has_modular_expansion_shift (2 * p)
    rw [add_comm] at h
    exact ⟨h.mdifferentiable_apply hp, h⟩

theorem modular_function_of_valuation (hS : valuation_condition) (blo_104 : modular_discriminant_surj_and_orbit_fibers) : torsion_separation_and_pair_fourier_expansions := by
  intro p _ a b ha hb hab hab'
  refine ⟨torsion_value_ne_of_ne_sign p a b ha hb hab hab', ?_⟩
  obtain ⟨s, k, M, c, y, hs, hk, hsx, hc, hyR, h_mem_2362, height_bound_prod⟩ :=
    exists_finite_torsion_pair_witness hS blo_104 p a b ha hb hab hab'
  refine residue_pair_product_divisibility p _ a b s k M c y hs hk hc hyR h_mem_2362 height_bound_prod fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hsx x hx
  obtain ⟨β, r, m, y', h_mem_1689, hβ, -⟩ := exists_integral_pair_expansion p x.1 x.2 h1 h2 h3 h4
  exact ⟨β, h_mem_1689, hβ⟩

end Corollaries_1.IterateUpperBound

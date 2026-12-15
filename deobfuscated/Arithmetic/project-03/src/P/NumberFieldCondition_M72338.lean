module
public import P.SequenceBound_M61491

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open Corollaries_1.DedekindExtensions_1

variable {K : Type} [Field K]

private lemma cross_ratio_sub {a b c z w : K} (hab : a ≠ b) (hz : z ≠ c) (hw : w ≠ c) :
    product_expansion_of_local_factors a b c z - product_expansion_of_local_factors a b c w =
      (a - c) * (b - c) / (a - b) * (z - w) / ((z - c) * (w - c)) := by
  have h₁ : a - b ≠ 0 := sub_ne_zero.2 hab
  have h₂ : z - c ≠ 0 := sub_ne_zero.2 hz
  have h₃ : w - c ≠ 0 := sub_ne_zero.2 hw
  unfold product_expansion_of_local_factors
  field_simp
  ring

private lemma fractional_linear_inj_on {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Set.InjOn (product_expansion_of_local_factors a b c) {c}ᶜ := by
  intro z hz w hw h
  rw [Set.mem_compl_singleton_iff] at hz hw
  have key := cross_ratio_sub hab hz hw
  rw [h, sub_self, eq_comm] at key
  simpa [sub_eq_zero, hab, hac, hbc, hz, hw] using key

private lemma map_fractional_linear {a b c a' b' c' z : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : a' ≠ c) (hb' : b' ≠ c) (hc' : c' ≠ c) (hz : z ≠ c) :
    product_expansion_of_local_factors (product_expansion_of_local_factors a b c a') (product_expansion_of_local_factors a b c b') (product_expansion_of_local_factors a b c c') (product_expansion_of_local_factors a b c z) =
      product_expansion_of_local_factors a' b' c' z := by
  rcases eq_or_ne a' b' with rfl | hab'
  · simp only [product_expansion_of_local_factors.eq_1 (product_expansion_of_local_factors a b c a'), product_expansion_of_local_factors.eq_1 a', sub_self, zero_mul, div_zero]
  rcases eq_or_ne z c' with rfl | h_ne_zero_473
  · simp only [product_expansion_of_local_factors.eq_1 (product_expansion_of_local_factors a b c a'), product_expansion_of_local_factors.eq_1 a', sub_self, mul_zero, div_zero]
  rw [product_expansion_of_local_factors.eq_1 (product_expansion_of_local_factors a b c a'), product_expansion_of_local_factors.eq_1 a', cross_ratio_sub hab ha' hc',
    cross_ratio_sub hab hz hb', cross_ratio_sub hab ha' hb', cross_ratio_sub hab hz hc']
  have := sub_ne_zero.2 hab
  have := sub_ne_zero.2 hac
  have := sub_ne_zero.2 hbc
  have := sub_ne_zero.2 ha'
  have := sub_ne_zero.2 hb'
  have := sub_ne_zero.2 hc'
  have := sub_ne_zero.2 hz
  have := sub_ne_zero.2 hab'
  have := sub_ne_zero.2 h_ne_zero_473
  field_simp

private lemma fractional_linear_image_invariant [NumberField K] (σ : K ≃ₐ[ℚ] K) {S : Set K} {a b c : K} (hab : a ≠ b)
    (hS : automorphism_set_condition_2 σ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    automorphism_set_condition_2 σ (product_expansion_of_local_factors a b c '' (S \ {c})) := by
  rintro _ ⟨z, ⟨h_mem_158, hz⟩, rfl⟩ _ ⟨w, ⟨h_loc_23872, hw⟩, rfl⟩
  obtain ⟨p, hp⟩ := hS a ha c hc
  obtain ⟨q, hq⟩ := hS b hb c hc
  obtain ⟨r, hr⟩ := hS a ha b hb
  obtain ⟨s, hs⟩ := hS z h_mem_158 w h_loc_23872
  obtain ⟨t, ht⟩ := hS z h_mem_158 c hc
  obtain ⟨u, hu⟩ := hS w h_loc_23872 c hc
  refine ⟨p * q * s / (r * t * u), ?_⟩
  rw [cross_ratio_sub hab hz hw]
  simp only [map_div₀, map_mul]
  calc _ = (a - c) * σ (a - c) * ((b - c) * σ (b - c)) * ((z - w) * σ (z - w)) /
        ((a - b) * σ (a - b) * ((z - c) * σ (z - c)) * ((w - c) * σ (w - c))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [hp, hq, hr, hs, ht, hu]; push_cast; ring

private lemma bilinear_fractional_identity {α α' b c b' c' z w x x' A B C D : K}
    (hx : x = α * (z - b) / (z - c)) (hx' : x' = α' * (w - b') / (w - c')) (hz : z ≠ c)
    (hw : w ≠ c') :
    (z - c) * (w - c') * (A * x * x' + B * x + C * x' + D) =
      (A * α * α' + B * α + C * α' + D) * z * w +
        -(A * α * α' * b' + B * α * c' + C * α' * b' + D * c') * z +
        -(A * α * α' * b + B * α * b + C * α' * c + D * c) * w +
        (A * α * α' * b * b' + B * α * b * c' + C * α' * c * b' + D * c * c') := by
  have := sub_ne_zero.2 hz
  have := sub_ne_zero.2 hw
  subst hx hx'
  field_simp
  ring

private lemma bilinear_coefficients_vanish {α α' b c b' c' A B C D : K} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hbc : b ≠ c) (hbc' : b' ≠ c') (h₁ : A * α * α' + B * α + C * α' + D = 0)
    (h₂ : A * α * α' * b' + B * α * c' + C * α' * b' + D * c' = 0)
    (h₃ : A * α * α' * b + B * α * b + C * α' * c + D * c = 0)
    (h₄ : A * α * α' * b * b' + B * α * b * c' + C * α' * c * b' + D * c * c' = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hcb := sub_ne_zero.2 hbc.symm
  have h_le_7033 := sub_ne_zero.2 hbc'.symm
  have hA : A * (α * α' * (c - b) * (c' - b')) = 0 := by
    linear_combination (c * c') * h₁ - c * h₂ - c' * h₃ + h₄
  have hB : B * (α * (c - b) * (b' - c')) = 0 := by
    linear_combination (c * b') * h₁ - c * h₂ - b' * h₃ + h₄
  have hC : C * (α' * (b - c) * (c' - b')) = 0 := by
    linear_combination (b * c') * h₁ - b * h₂ - c' * h₃ + h₄
  have hD : D * ((b - c) * (b' - c')) = 0 := by
    linear_combination (b * b') * h₁ - b * h₂ - b' * h₃ + h₄
  have h_loc_8610 := sub_ne_zero.2 hbc
  have h_loc_25233 := sub_ne_zero.2 hbc'
  refine ⟨(mul_eq_zero.1 hA).resolve_right ?_, (mul_eq_zero.1 hB).resolve_right ?_,
    (mul_eq_zero.1 hC).resolve_right ?_, (mul_eq_zero.1 hD).resolve_right ?_⟩ <;>
    simp [*]

private lemma fractional_linear_image_bound [NumberField K] (σ : K ≃ₐ[ℚ] K) {S : Set K} {a b c : K} {n : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hS : bounded_galois_orbit σ S n) :
    bounded_galois_orbit σ (product_expansion_of_local_factors a b c '' (S \ {c})) n := by
  intro A B C D eva_108
  obtain ⟨α, hα⟩ : ∃ α, α = (a - c) / (a - b) := ⟨_, rfl⟩
  have hα₀ : α ≠ 0 := hα ▸ div_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hab)
  have hφ (z : K) : product_expansion_of_local_factors a b c z = α * (z - b) / (z - c) := by
    rw [hα, product_expansion_of_local_factors, div_mul_eq_mul_div, div_div]
  have h_loc_7719 (z : K) : σ (product_expansion_of_local_factors a b c z) = σ α * (σ z - σ b) / (σ z - σ c) := by
    rw [hφ, map_div₀, map_mul, map_sub, map_sub]
  refine le_trans ?_ (hS (A * α * σ α + B * α + C * σ α + D)
    (-(A * α * σ α * σ b + B * α * σ c + C * σ α * σ b + D * σ c))
    (-(A * α * σ α * b + B * α * b + C * σ α * c + D * c))
    (A * α * σ α * b * σ b + B * α * b * σ c + C * σ α * c * σ b + D * c * σ c) ?_)
  · refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (product_expansion_of_local_factors a b c) _)
    rintro _ ⟨⟨z, ⟨h_mem_158, hz⟩, rfl⟩, hy⟩
    refine ⟨z, ⟨h_mem_158, ?_⟩, rfl⟩
    rw [← bilinear_fractional_identity (hφ z) (h_loc_7719 z) hz (σ.injective.ne hz), hy, mul_zero]
  · intro h₀
    simp only [Prod.mk.injEq, neg_eq_zero] at h₀
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h₀
    obtain ⟨rfl, rfl, rfl, rfl⟩ := bilinear_coefficients_vanish hα₀ ((map_ne_zero σ).2 hα₀) hbc
      (σ.injective.ne hbc) h₁ h₂ h₃ h₄
    exact eva_108 rfl

theorem number_field_condition_34 : cross_ratio_injectivity_and_orbit_preservation := by
  intro K _ _ σ S a b c hab hac hbc
  exact ⟨fractional_linear_inj_on hab hac hbc,
    fun _ _ _ _ ha' hb' hc' hz => map_fractional_linear hab hac hbc ha' hb' hc' hz,
    fun ha hb hc hS => fractional_linear_image_invariant σ hab hS ha hb hc,
    fun _ h => fractional_linear_image_bound σ hab hac hbc h⟩

end Corollaries_1.ArithmeticHeights_1

module
public import P.PrescribedLocalFactors_M01398
public import P.ModularTorsionCoordinate_M25666
public import P.ExistsShiftedFourierExpansion_M27308
public import P.ModularMatrixRelation_M40911
public import P.ExistsExtensionPrimeComplexSubring_M43658

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem det_map_int_cast_real {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem modular_family_fourier_relation (h_loc_8905 : valuation_condition) (h_le_8273 : polynomial_valuation_condition_10) (blo_104 : modular_discriminant_surj_and_orbit_fibers)
    {p : ℕ} [Fact p.Prime] {A r : ℕ} {b : Fin r → ℍ → ℂ} {ι : Type}
    [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (γ : ι → ℕ → prime_complex_subring p)
    (c : Fin r → ι) (hfc : ∀ i, f (c i) = b i) (hsurj : ∀ a, ∃ i, c i = a)
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ a, fourier_expansion_condition p A (f a) fun k => (γ a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : prime_complex_subring p ≃+* prime_complex_subring p) (u : Equiv.Perm (Fin r)) (l : ι ≃ ι)
    (hl : ∀ a k, σ (γ a k) = γ (l a) k)
    (hlc : ∀ i, l (c i) = c (u i)) (E : Subfield ℂ) (hE : ∀ x ∈ prime_complex_subring p, x ∈ E)
    (s : E →+* ℂ) (hs : ∀ x (hx : x ∈ prime_complex_subring p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ : ℍ) (hb : ∀ i, b i τ₀ ∈ E) (hj : modular_discriminant τ₀ ∈ E) :
    ∃ (τ' : ℍ) (g : SL(2, ℤ)), modular_discriminant τ' = s ⟨modular_discriminant τ₀, hj⟩ ∧
      ∀ i (h : b i (g⁻¹ • τ₀) ∈ E), s ⟨b i (g⁻¹ • τ₀), h⟩ = b (u i) τ' := by
  have := Fintype.ofFinite ι
  have wed_100 : ∀ a, f a τ₀ ∈ E := by
    intro a
    obtain ⟨i, rfl⟩ := hsurj a
    rw [hfc]
    exact hb i
  obtain ⟨τ', hτ'⟩ := blo_104.1 (s ⟨modular_discriminant τ₀, hj⟩)
  obtain ⟨g, hg⟩ :=
    fourier_expansion_of_invariance h_loc_8905 h_le_8273 f γ A parabolic_lie_automorphism_exp_of_nilpotent_ad hinv σ l hl E hE s hs τ₀ τ' wed_100 hj hτ'
  refine ⟨τ', g, hτ', fun i h => ?_⟩
  have e₁ : f (g • c i) τ₀ = b i (g⁻¹ • τ₀) := by
    rw [← hfc i, ← hinv g (c i) (g⁻¹ • τ₀), smul_inv_smul]
  rw [← hfc (u i), ← hlc, ← hg (c i)]
  exact congrArg s (Subtype.ext e₁.symm)

theorem CompatibleReductionLift.matrix_expansion_of_valuation_conditions (h_loc_8905 : valuation_condition) (h_le_8273 : polynomial_valuation_condition_10) (blo_104 : modular_discriminant_surj_and_orbit_fibers)
    {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hcyc : ∀ x ∈ prime_complex_subring p, x ∈ ι.fieldRange) (hL : CompatibleReductionLift t N A r b β n m R)
    (τ₁ τ₂ : ℍ) (hb : ∀ i, b i τ₁ ∈ ι.fieldRange ∧ b i τ₂ ∈ ι.fieldRange) (j₁ j₂ : L)
    (hj₁ : ι j₁ = modular_discriminant τ₁) (hj₂ : ι j₂ = modular_discriminant τ₂) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ τ₁ τ₂) (σ : L →+* ℂ) :
    ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁' τ₂' : ℍ), ψ'.det = t ∧ modular_discriminant τ₁' = σ j₁ ∧
      modular_discriminant τ₂' = σ j₂ ∧ σ ρ = R ψ' τ₁' τ₂' := by
  let s : ι.fieldRange →+* ℂ := σ.comp ι.rangeRestrictFieldEquiv.symm.toRingHom
  have h_le_5511 : ∀ (x : L) (h : ι x ∈ ι.fieldRange), s ⟨ι x, h⟩ = σ x := by
    intro x h
    change σ (ι.rangeRestrictFieldEquiv.symm ⟨ι x, h⟩) = σ x
    congr 1
    apply ι.injective
    exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply ι _
  have h_le_329 : ∀ (x : L) (z : ℂ) (hz : z ∈ ι.fieldRange), ι x = z → s ⟨z, hz⟩ = σ x := by
    rintro x z hz rfl
    exact h_le_5511 x hz
  obtain ⟨h_ne_zero_484, h_cont_80⟩ := exists_extension_prime_complex_subring ι.fieldRange hcyc s
  obtain ⟨u, hu, hlo_166⟩ := hL.twist h_ne_zero_484
  obtain ⟨ι', _, _, f, γ, c, hfc, -, hsurj, parabolic_lie_automorphism_exp_of_nilpotent_ad, hinv, hrel⟩ := hL.modular_matrix_relation_1
  obtain ⟨l, hl, hlc⟩ := hrel h_ne_zero_484 u hu
  have h_mem_1199 : modular_discriminant τ₁ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₁, hj₁⟩
  have h_mem_2155 : modular_discriminant τ₂ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₂, hj₂⟩
  obtain ⟨τ₁', g₁, h_arg_9466, hg₁⟩ := modular_family_fourier_relation h_loc_8905 h_le_8273 blo_104 f γ c hfc hsurj
    parabolic_lie_automorphism_exp_of_nilpotent_ad hinv h_ne_zero_484 u l hl hlc ι.fieldRange hcyc s h_cont_80 τ₁ (fun i => (hb i).1) h_mem_1199
  obtain ⟨τ₂', g₂, h_arg_6777, hg₂⟩ := modular_family_fourier_relation h_loc_8905 h_le_8273 blo_104 f γ c hfc hsurj
    parabolic_lie_automorphism_exp_of_nilpotent_ad hinv h_ne_zero_484 u l hl hlc ι.fieldRange hcyc s h_cont_80 τ₂ (fun i => (hb i).2) h_mem_2155
  have hψ₁ : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [det_mul, det_map_int_cast_real, hψ, mul_one]
  set h_loc_20190 := (g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) with h_arg_6793
  have hψs : h_loc_20190.det = t := by
    rw [h_arg_6793, det_mul, hψ₁, det_map_int_cast_real, one_mul]
  have hR : R ψ τ₁ τ₂ = R h_loc_20190 (g₁⁻¹ • τ₁) (g₂⁻¹ • τ₂) := by
    have e₁ := (hL.filtration_transport_of_isometry ψ g₁ 1 (g₁⁻¹ • τ₁) τ₂ hψ).2
    have e₂ := (hL.filtration_transport_of_isometry _ 1 g₂⁻¹ (g₁⁻¹ • τ₁) τ₂ hψ₁).1
    rw [smul_inv_smul] at e₁
    rw [e₁, ← e₂]
  obtain ⟨ψ', h_arg_5064, hψ'⟩ := hlo_166 h_loc_20190 hψs
  refine ⟨ψ', τ₁', τ₂', h_arg_5064, ?_, ?_, ?_⟩
  · rw [h_arg_9466]
    exact h_le_329 j₁ _ h_mem_1199 hj₁
  · rw [h_arg_6777]
    exact h_le_329 j₂ _ h_mem_2155 hj₂
  have hbx : ∀ (g : SL(2, ℤ)) (τ : ℍ), (∀ i, b i τ ∈ ι.fieldRange) →
      ∀ i, b i (g⁻¹ • τ) ∈ ι.fieldRange := by
    intro g τ h i
    obtain ⟨i', hi'⟩ := hL.modular_reindex g⁻¹ i
    rw [hi']
    exact h i'
  have h_loc_10612 := hbx g₁ τ₁ fun i => (hb i).1
  have h_loc_24698 := hbx g₂ τ₂ fun i => (hb i).2
  choose μ hμ using fun i i' => RingHom.mem_fieldRange.1 (hcyc _ (m h_loc_20190 i i').2)
  choose α₁ hα₁ using fun i => RingHom.mem_fieldRange.1 (h_loc_10612 i)
  choose α₂ hα₂ using fun i => RingHom.mem_fieldRange.1 (h_loc_24698 i)
  have key : (n : L) * ρ = ∑ i, ∑ i', μ i i' * α₁ i * α₂ i' := by
    apply ι.injective
    rw [map_mul, map_natCast, hρ, hR, hL.tensor h_loc_20190 _ _ hψs]
    simp only [map_sum, map_mul, hμ, hα₁, hα₂]
  have h_loc_24164 : ∀ i i', σ (μ i i') = h_ne_zero_484 (m h_loc_20190 i i') :=
    fun i i' => (h_le_329 _ _ (hcyc _ (m h_loc_20190 i i').2) (hμ i i')).symm.trans (h_cont_80 _ _)
  have h_loc_11379 : ∀ i, σ (α₁ i) = b (u i) τ₁' :=
    fun i => (h_le_329 _ _ (h_loc_10612 i) (hα₁ i)).symm.trans (hg₁ i _)
  have h_loc_8894 : ∀ i, σ (α₂ i) = b (u i) τ₂' :=
    fun i => (h_le_329 _ _ (h_loc_24698 i) (hα₂ i)).symm.trans (hg₂ i _)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
  apply mul_left_cancel₀ hn
  rw [hψ' τ₁' τ₂', ← map_natCast σ n, ← map_mul, key]
  simp only [map_sum, map_mul, h_loc_24164, h_loc_11379, h_loc_8894]

end Corollaries_1

module
public import P.ModularMatrix_M26446

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace weierstrass_meromorphicity_2

variable (Φ : ℍ → ℂ) (Γ : Subgroup SL(2, ℤ)) (Λ : Submodule ℤ ℂ)

noncomputable def period_quotient_hom
    (hconst : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, Φ (γ • τ) - Φ τ = Φ (γ • τ') - Φ τ') :
    Additive Γ →+ ℂ ⧸ Λ :=
  AddMonoidHom.mk' (fun g => Λ.mkQ (Φ (((Additive.toMul g : Γ) : SL(2, ℤ)) • I) - Φ I))
    (fun g h => by
      have key := hconst _ (Additive.toMul g).2 (((Additive.toMul h : Γ) : SL(2, ℤ)) • I) I
      rw [← map_add]
      congr 1
      simp only [toMul_add, Subgroup.coe_mul, mul_smul]
      linear_combination key)

theorem period_hom_apply
    (hconst : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, Φ (γ • τ) - Φ τ = Φ (γ • τ') - Φ τ') (g : Γ) :
    period_quotient_hom Φ Γ Λ hconst (Additive.ofMul g) = Λ.mkQ (Φ ((g : SL(2, ℤ)) • I) - Φ I) :=
  rfl

theorem exists_maximal_period_family
    (hconst : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, Φ (γ • τ) - Φ τ = Φ (γ • τ') - Φ τ') (B : ℝ)
    (h_loc_18314 : ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Γ) →
      (∀ i j, Φ (δ i • I) - Φ (δ j • I) ∈ Λ → i = j) → (t : ℝ) ≤ B) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ B ∧ ∀ γ ∈ Γ, ∀ τ : ℍ, (t : ℂ) * (Φ (γ • τ) - Φ τ) ∈ Λ := by
  set χ := period_quotient_hom Φ Γ Λ hconst
  set H := χ.range
  have hfin : ∀ s : Finset (ℂ ⧸ Λ), (s : Set (ℂ ⧸ Λ)) ⊆ (H : Set (ℂ ⧸ Λ)) → (s.card : ℝ) ≤ B := by
    intro s hs
    have hpre : ∀ x : s, ∃ g : Γ, χ (Additive.ofMul g) = x := by
      intro x
      obtain ⟨g, hg⟩ := hs x.2
      exact ⟨Additive.toMul g, hg⟩
    choose g hg using hpre
    refine h_loc_18314 s.card (fun i => (g (s.equivFin.symm i) : SL(2, ℤ))) (fun i => (g _).2) ?_
    intro i j hij
    have h0 : Λ.mkQ (Φ ((g (s.equivFin.symm i) : SL(2, ℤ)) • I) -
        Φ ((g (s.equivFin.symm j) : SL(2, ℤ)) • I)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hij
    have hsub : χ (Additive.ofMul (g (s.equivFin.symm i))) -
        χ (Additive.ofMul (g (s.equivFin.symm j))) = 0 := by
      rw [period_hom_apply, period_hom_apply, ← map_sub, ← h0]
      congr 1
      ring
    rw [hg, hg, sub_eq_zero] at hsub
    exact s.equivFin.symm.injective (Subtype.ext hsub)
  have h_loc_10473 : (H : Set (ℂ ⧸ Λ)).Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈B⌉₊ + 1)
    have h1 := hfin s hs
    rw [hcard] at h1
    push_cast at h1
    linarith [Nat.le_ceil B]
  have : Finite H := h_loc_10473.to_subtype
  refine ⟨Nat.card H, Nat.card_pos, ?_, ?_⟩
  · rw [show Nat.card H = Nat.card (H : Set (ℂ ⧸ Λ)) from rfl,
      Nat.card_eq_card_finite_toFinset h_loc_10473]
    exact hfin _ (by simp)
  · intro γ hγ τ
    rw [hconst γ hγ τ I, ← nsmul_eq_mul, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      map_nsmul]
    have hmem : χ (Additive.ofMul ⟨γ, hγ⟩) ∈ H := AddMonoidHom.mem_range.mpr ⟨_, rfl⟩
    have h_loc_5765 := congrArg Subtype.val (card_nsmul_eq_zero' (G := H) (x := ⟨_, hmem⟩))
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h_loc_5765
    exact h_loc_5765

end weierstrass_meromorphicity_2

theorem weierstrass_meromorphicity_holds : weierstrass_meromorphicity_2 := by
  intro h_arg_3654 h_arg_10499 h_arg_7671
  obtain ⟨C, hC⟩ := h_arg_3654
  refine ⟨60 * C, ?_⟩
  intro W L M f a hΔ hL hM h_mem_2554 h_loc_12962
  obtain ⟨m, hm1, h_le_1337, hm⟩ := h_arg_10499 W M f a hM h_mem_2554 h_loc_12962
  have hconst := (h_arg_7671 M f a hM h_loc_12962).2.2.1
  obtain ⟨t, mem_base_of_mem_dvr_localizations, h_loc_9423, ht⟩ := weierstrass_meromorphicity_2.exists_maximal_period_family (integral_fourier_series a) (Gamma1 M) L.lattice
    (fun γ hγ => hconst γ (Gamma1_in_Gamma0 M hγ)) (C * log (2 * M))
    (fun t δ hδ hinj => hC W L M M f a hΔ hL hM dvd_rfl h_mem_2554 h_loc_12962 t δ hδ hinj)
  refine ⟨m * t, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
  · have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast h_le_1337
    have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro γ hγ τ
    obtain ⟨γ', hγ', h⟩ := hm γ hγ
    have key := ht γ' hγ' τ
    rw [← h] at key
    push_cast
    convert key using 1
    ring

end Corollaries_1

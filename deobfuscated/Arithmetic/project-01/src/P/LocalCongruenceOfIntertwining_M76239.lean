import Mathlib
import P.CompatibleValuationFamily_M90262

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.H.RadixEncoding

open Finset

noncomputable abbrev local_congruence_of_intertwining : MonomialOrder (Fin 8) := MonomialOrder.lex

theorem monomial_weight_add (v : Fin 8 → ℤ) (a b : Fin 8 → ℕ) : pow_smul_mem_filtration v (a + b) = pow_smul_mem_filtration v a * pow_smul_mem_filtration v b := by
  simp only [pow_smul_mem_filtration, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem eval_int_eq_sum_monomials (G : MvPolynomial (Fin 8) ℂ) (v : Fin 8 → ℤ) :
    MvPolynomial.eval (fun j => (v j : ℂ)) G = ∑ d ∈ G.support, G.coeff d * pow_smul_mem_filtration v ⇑d := by
  rw [MvPolynomial.eval_eq']; rfl

theorem monomial_mem_span (Adj_101 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ)
    (hS : RationalShadowApproximation z δ (Adj_101 : Set ℂ) x) (β : Fin 8 → ℕ) (hβ : ∑ j, β j = D) :
    (fun u : Adj_101 => pow_smul_mem_filtration (x u) β) ∈ Submodule.span ℂ
      (((CompatibleValuationFamily z δ D).image (fun γ => fun u : Adj_101 => pow_smul_mem_filtration (x u) γ) : Finset (Adj_101 → ℂ)) :
        Set (Adj_101 → ℂ)) := by
  set V := Submodule.span ℂ
    (((CompatibleValuationFamily z δ D).image (fun γ => fun u : Adj_101 => pow_smul_mem_filtration (x u) γ) : Finset (Adj_101 → ℂ)) :
      Set (Adj_101 → ℂ)) with hV
  suffices main : ∀ s : local_congruence_of_intertwining.syn, ∀ b : Fin 8 →₀ ℕ, local_congruence_of_intertwining.toSyn b = s → ∑ j, b j = D →
      (fun u : Adj_101 => pow_smul_mem_filtration (x u) ⇑b) ∈ V by
    have := main _ (Finsupp.equivFunOnFinite.symm β) rfl (by simpa using hβ)
    simpa using this
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro b hbs hb
  by_cases hR : (⇑b) ∈ CompatibleValuationFamily z δ D
  · refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    exact ⟨_, hR, rfl⟩
  · have h_loc_15676 : z + 1 ≤ (univ.filter (fun j => δ ≤ b j)).card := by
      simp only [CompatibleValuationFamily, mem_filter, Finset.Nat.mem_antidiagonalTuple, not_and, not_le] at hR
      exact hR hb
    obtain ⟨J, h_subset_3, blo_104⟩ := Finset.exists_subset_card_eq h_loc_15676
    obtain ⟨G, hne_106, h_loc_23757, h_le_3485, h_loc_10308⟩ := hS J blo_104
    set γ := local_congruence_of_intertwining.degree G with h_arg_3359
    have hγ : γ ∈ G.support := (local_congruence_of_intertwining.degree_mem_support_iff G).mpr hne_106
    have exists_weighted_homogeneous_monic_relation : ∀ d ∈ G.support, ∑ j, d j = δ := by
      intro d hd
      have := h_loc_23757 (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    have hsupp : ∀ d ∈ G.support, ∀ j, j ∉ J → d j = 0 := by
      intro d hd j hj
      by_contra eva_108
      have : j ∈ G.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr
        ⟨d, hd, Finsupp.mem_support_iff.mpr eva_108⟩
      exact hj (MvPolynomial.mem_supported.mp h_le_3485 this)
    have h_le_3021 : γ ≤ b := by
      rw [Finsupp.le_def]
      intro j
      by_cases hj : j ∈ J
      · have h1 : γ j ≤ δ := exists_weighted_homogeneous_monic_relation γ hγ ▸
          Finset.single_le_sum (fun i _ => Nat.zero_le (γ i)) (mem_univ j)
        have h2 := h_subset_3 hj
        simp only [mem_filter, mem_univ, true_and] at h2
        omega
      · rw [hsupp γ hγ j hj]; exact Nat.zero_le _
    set b₁ := b - γ with h_arg_5928
    have hb₁ : b₁ + γ = b := tsub_add_cancel_of_le h_le_3021
    have h_loc_17797 : ∑ j, b₁ j + δ = D := by
      have := congrArg (fun c : Fin 8 →₀ ℕ => ∑ j, c j) hb₁
      simp only [Finsupp.add_apply, Finset.sum_add_distrib] at this
      rw [exists_weighted_homogeneous_monic_relation γ hγ] at this
      omega
    have h_mem_563 : ∀ d ∈ G.support.erase γ, (fun u : Adj_101 => pow_smul_mem_filtration (x u) ⇑(b₁ + d)) ∈ V := by
      intro d hd
      have h_ne_94 : d ≠ γ := ne_of_mem_erase hd
      have hd' := mem_of_mem_erase hd
      have hlt : local_congruence_of_intertwining.toSyn d < local_congruence_of_intertwining.toSyn γ :=
        lt_of_le_of_ne (local_congruence_of_intertwining.le_degree hd') (fun h => h_ne_94 (local_congruence_of_intertwining.toSyn.injective h))
      refine ih (local_congruence_of_intertwining.toSyn (b₁ + d)) ?_ (b₁ + d) rfl ?_
      · rw [← hbs, ← hb₁, map_add, map_add]; exact add_lt_add_of_le_of_lt le_rfl hlt
      · simp only [Finsupp.add_apply, Finset.sum_add_distrib]; rw [exists_weighted_homogeneous_monic_relation d hd']; omega
    have house_zero_2 : ∑ d ∈ G.support, G.coeff d • (fun u : Adj_101 => pow_smul_mem_filtration (x u) ⇑(b₁ + d)) = 0 := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finsupp.coe_add,
        monomial_weight_add]
      have := h_loc_10308 u u.2
      rw [eval_int_eq_sum_monomials] at this
      calc ∑ d ∈ G.support, G.coeff d * (pow_smul_mem_filtration (x u) ⇑b₁ * pow_smul_mem_filtration (x u) ⇑d)
          = pow_smul_mem_filtration (x u) ⇑b₁ * ∑ d ∈ G.support, G.coeff d * pow_smul_mem_filtration (x u) ⇑d := by
            rw [Finset.mul_sum]; exact sum_congr rfl (fun d _ => by ring)
        _ = 0 := by rw [this, mul_zero]
    rw [← Finset.add_sum_erase _ _ hγ, hb₁] at house_zero_2
    have hc : G.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    have key : G.coeff γ • (fun u : Adj_101 => pow_smul_mem_filtration (x u) ⇑b) ∈ V := by
      rw [eq_neg_of_add_eq_zero_left house_zero_2]
      exact neg_mem (sum_mem (fun d hd => Submodule.smul_mem _ _ (h_mem_563 d hd)))
    exact (Submodule.smul_mem_iff V hc).mp key

end EllipticFunctionArithmetic.H.RadixEncoding

namespace EllipticFunctionArithmetic.H

theorem elliptic_locally_admissible : is_locally_admissible := by
  intro n τ Adj_101 x z δ D _ hS
  have hle : evaluation_subspace τ Adj_101 x D 0 ∅ ≤ Submodule.span ℂ
      (((CompatibleValuationFamily z δ D).image (fun γ => fun u : Adj_101 => pow_smul_mem_filtration (x u) γ) : Finset (Adj_101 → ℂ)) :
        Set (Adj_101 → ℂ)) := by
    rw [evaluation_subspace, Submodule.span_le]
    rintro f ⟨β, hβ, a, _, ha, rfl⟩
    have ha0 : a = 0 := funext fun k => Nat.le_zero.mp (ha k)
    subst ha0
    have : (fun u : Adj_101 => mono τ x β 0 (u : ℂ)) = fun u : Adj_101 => pow_smul_mem_filtration (x u) β := by
      funext u; simp [mono]
    rw [this]
    exact RadixEncoding.monomial_mem_span Adj_101 x z δ D hS β (Finset.Nat.mem_antidiagonalTuple.mp hβ)
  calc Module.finrank ℂ (evaluation_subspace τ Adj_101 x D 0 ∅) ≤ _ := Submodule.finrank_mono hle
    _ ≤ ((CompatibleValuationFamily z δ D).image (fun γ => fun u : Adj_101 => pow_smul_mem_filtration (x u) γ)).card :=
        finrank_span_finset_le_card _
    _ ≤ (CompatibleValuationFamily z δ D).card := Finset.card_image_le

end EllipticFunctionArithmetic.H

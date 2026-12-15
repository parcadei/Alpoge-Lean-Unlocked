module

public import P.EvalSectionAtPoint_M88671

@[expose] public section

namespace Corollaries_1.ArithmeticHeights_1

open Module Polynomial IntermediateField
open Corollaries_1.Curves_1 Corollaries_1.DedekindExtensions_1

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma sum_basis_degrees (𝓑 : Med_100 k K) :
    ∑ l, 𝓑.d l = Fintype.card 𝓑.sta_100 + 𝓑.m := by
  have h : ∀ i : Fin 𝓑.m, 𝓑.d i.succ = (𝓑.d i.succ - 1) + 1 := fun i =>
    (Nat.sub_add_cancel (𝓑.d_pos _ (Fin.succ_ne_zero i))).symm
  rw [Fintype.card_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fintype.card_fin, 𝓑.d_zero]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  simp

private lemma integral_of_cleared_coefficients (t : K) (p : k[X]) :
    IsIntegral (Algebra.adjoin k {t}) (aeval t p) :=
  isIntegral_algebraMap (x := (⟨aeval t p, aeval_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))

theorem integral_extension_valuation_criterion : number_field_valuation_condition_147 := by
  classical
  intro hsmooth h_loc_17562 hdisc h_loc_1534 k K _ _ _ _ t A hK ht hA h_loc_2301
  obtain ⟨𝓑, rfl, h_arg_9960⟩ := hsmooth k K hK t ht
  obtain ⟨hω, Δ, hΔ, exists_weighted_homogeneous_monic_relation, hc⟩ := hdisc k K 𝓑
  have h_loc_17065 := (h_loc_17562 k K 𝓑).2.2.2.1 h_arg_9960
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have scaled_root_bound : ∀ c ∈ A, Δ.eval c = 0 := by
    intro c hc'
    obtain ⟨O, y, hO, hy, h_loc_18247⟩ := h_loc_2301 c hc'
    refine h_loc_1534 k K 𝓑.t Δ ht hfin (fun s hs => ?_) c O y hO hy h_loc_18247
    obtain ⟨c, hsum⟩ := hc s fun l => hs _ (hω l)
    rw [hsum]
    exact IsIntegral.sum _ fun l _ => (integral_of_cleared_coefficients _ _).mul (hω l)
  have hcard : A.card ≤ Δ.natDegree := by
    refine (Finset.card_le_card fun c hc' => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' Δ))
    exact Multiset.mem_toFinset.2 ((mem_roots hΔ).2 (scaled_root_bound c hc'))
  rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at hA
  have := sum_basis_degrees 𝓑
  omega

end Corollaries_1.ArithmeticHeights_1

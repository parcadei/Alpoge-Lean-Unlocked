import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem linear_independence_mod_prime_1 : modular_independent_subset_condition := by
  intro hE hT hF hR L Ω F _ _ _ _ _ _ t hb hg C b S M hm h_arg_5286 _ N' e u ζ γ G r q c ht h_loc_10644 hrep hq hc
  have hc0 : ∀ j, c j ≠ 0 := fun j h => hq.on.integral_extension_map.ne_zero j (by rw [h, zero_smul])
  have commuting_matrix_polynomial_relation : Submodule.span Ω (Set.range fun j => c j • q j) = C.X.R 2 0 := by
    rw [← hq.span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨j, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · exact (Submodule.smul_mem_iff _ (hc0 j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨wed_100, hli, hs⟩ := hR L Ω F t hb hg C.X b S M hm h_arg_5286 r _ commuting_matrix_polynomial_relation hq.on
  obtain ⟨f1, f2⟩ := hF L Ω F t hb hg C.X b S M hm
  have hn : ∀ j, ∃ n : ℕ, n < e ∧ eta_100 (b.1 (c j)) = n * eta_100 (b.1 u) := fun j => by
    obtain ⟨n, h⟩ := ht.int _ (hc j)
    obtain ⟨h1, h2⟩ := hq.size j
    rw [h] at h1 h2
    rw [← ht.size.2] at h2
    have h3 : (0 : ℝ) ≤ n := nonneg_of_mul_nonneg_left h1 ht.size.1
    have h4 : (n : ℝ) < e := lt_of_mul_lt_mul_right h2 ht.size.1.le
    lift n to ℕ using by exact_mod_cast h3
    exact ⟨n, by exact_mod_cast h4, by exact_mod_cast h⟩
  choose n eva_108 hn using hn
  have h_le_214 : ∀ j, G.T (M.cusp_norm_bounds C.X 2 (c j • q j)) = ζ ^ n j • M.cusp_norm_bounds C.X 2 (c j • q j) := fun j => by
    have h1 := (hT L Ω t hb C.N N' b).2 e u ζ γ ht 1 (n j) (c j) (hc0 j) (hn j)
    rw [pow_one, one_mul] at h1
    rw [← f1 (symplectic_similitude_product_transport C γ) G h_loc_10644 (C.fix γ) _ (wed_100 j), ← f2 _ _ _ (wed_100 j) h1]
    congr 1
    change C.ρ γ _ = _
    rw [smul_smul, div_mul_cancel₀ _ (hc0 j), Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible, hq.inv, Algebra.smul_def]
  obtain ⟨a1, a2⟩ := ((hE L _ e ζ _ _ hrep).2.2 _ _ n hli
    (fun j => hs ▸ Submodule.subset_span ⟨j, rfl⟩) h_le_214).2 hs
  have he : (e : ℝ) ≠ 0 := by exact_mod_cast ht.pos.ne'
  refine ⟨?_, ?_⟩
  · rw [ProductFieldAutomorphism.A, a1, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.mod_eq_of_lt (eva_108 j), hn, ← ht.size.2]
    field_simp
  · rw [a2]
    congr 2
    ext j
    simp [Nat.mod_eq_of_lt (eva_108 j), hn j, ht.size.1.ne']

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence

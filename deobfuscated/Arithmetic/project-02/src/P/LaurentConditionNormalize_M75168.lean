import P.FgAdjoinAndIsTranscendenceBasis_M69025

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

private theorem laurent_condition_normalize {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) {y : M} {m : ℕ}
    (hy : laurent_order_condition_2 m (ι y)) (hc : (ι y).coeff (-m) ≠ 0) : laurent_series_condition m (ι (((ι y).coeff (-m))⁻¹ • y)) := by
  rw [map_smul]
  exact ⟨by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc], hy.smul _⟩

theorem card_missing_laurent_orders {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) (N : Submodule ℂ M)
    (h0 : ∀ y, laurent_order_condition_2 (-1) (ι y) → y ∈ N) : Module.rank ℂ (M ⧸ N) =
      Cardinal.mk ↥({j : ℕ | ∃ y, laurent_series_condition j (ι y)} \ {j : ℕ | ∃ y ∈ N, laurent_series_condition j (ι y)}) := by
  classical
  set S := {j : ℕ | ∃ y, laurent_series_condition j (ι y)} \ {j : ℕ | ∃ y ∈ N, laurent_series_condition j (ι y)}
  choose v wed_100 using fun j : S => j.2.1
  have hli : LinearIndependent ℂ fun j => N.mkQ (v j) := by
    refine linearIndependent_iff'.2 fun s c hc => ?_
    by_contra eva_108
    push Not at eva_108
    obtain ⟨i, hi, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image Subtype.val
      (let ⟨i, h⟩ := eva_108; ⟨i, Finset.mem_filter.2 h⟩)
    obtain ⟨hi, hci⟩ := Finset.mem_filter.1 hi
    have htop : ∀ j ∈ s, i.1 < j.1 → c j = 0 := fun j hj hlt => by_contra fun h =>
      absurd (hmax j (Finset.mem_filter.2 ⟨hj, h⟩)) (not_le.2 hlt)
    have hz : ∑ j ∈ s, c j • v j ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa only [map_smul] using hc
    have hι : ι (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j • ι (v j) := by simp only [map_sum, map_smul]
    refine i.2.2 ⟨_, N.smul_mem _ hz, laurent_condition_normalize ι ?_ ?_⟩
    · rw [hι]
      exact laurent_order_bound_sum_smul (fun j _ => wed_100 j) fun j hj h => htop j hj (by exact_mod_cast h)
    · rwa [hι, coeff_sum_eq_of_max_weight Subtype.val_injective.injOn (fun j _ => wed_100 j) hi htop]
  have commuting_matrix_polynomial_relation : ∀ (m : ℕ) y, laurent_order_condition_2 (m - 1) (ι y) → N.mkQ y ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 (h0 y (by simpa using hy))]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro y hy
      replace hy : laurent_order_condition_2 m (ι y) := by simpa using hy
      by_cases hc : (ι y).coeff (-m) = 0
      · exact ih y (hy.derivation_place_of_computable_pred hc)
      obtain ⟨z, hz, hs⟩ : ∃ z, laurent_series_condition m (ι z) ∧ N.mkQ z ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
        by_cases hm : ∃ z ∈ N, laurent_series_condition m (ι z)
        · obtain ⟨z, h_le_7404, hz⟩ := hm
          exact ⟨z, hz, by
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 h_le_7404]; exact Submodule.zero_mem _⟩
        · exact ⟨v ⟨m, ⟨_, laurent_condition_normalize ι hy hc⟩, hm⟩, wed_100 _, Submodule.subset_span ⟨_, rfl⟩⟩
      have := ih (y - (ι y).coeff (-m) • z) (by rw [map_sub, map_smul]; exact hz.laurent_order_pred_of_cancel hy)
      rw [map_sub, map_smul] at this
      simpa using Submodule.add_mem _ this (Submodule.smul_mem _ ((ι y).coeff (-m)) hs)
  refine (Module.Basis.mk hli fun q _ => ?_).mk_eq_rank''.symm
  obtain ⟨y, rfl⟩ := N.mkQ_surjective q
  obtain ⟨m, hm⟩ := exists_laurent_order_bound (ι y)
  exact commuting_matrix_polynomial_relation (m + 1) y (by simpa using hm)

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts

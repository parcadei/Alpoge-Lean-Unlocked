import P.AdjointRelationOfComparison_M33215

noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem null_of_index_le {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

theorem exists_maximal_independent_subset {α : Type} (q p n : ℕ) (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q) (y : α → ℤ) (e : α → ℕ) :
    ∃ y' : α → ℤ, weighted_congruence_relation q ((p : ℤ) ^ n) y e y' := by
  have hpq' : ¬ p ∣ q := fun h => hpq (by exact_mod_cast h)
  have hc : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq')
  choose a b hab using fun l => (hc.symm.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

theorem polynomial_witness_of_evaluation_and_height : polynomial_witness_of_evaluation_and_height_1 := by
  intro hKc polynomial_height_condition_holds_8 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs integral_transform_congruence J z ρ u g τ γ q blo_104 hH p _ hpq h_loc_5765
  obtain ⟨z', hz'⟩ := exists_maximal_independent_subset q p n (Fact.out) hpq (y' n k q J z u) (e' n k q J τ z u)
  have key : ∀ j ≤ s, ∀ F ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
      (fun i => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)) τ γ
      (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) j,
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, h_loc_13536⟩ :=
        hKc ι κ φ n s k hn hι hκ hφ hnk hs integral_transform_congruence J z ρ u g τ γ blo_104 hH p j (by omega) b hb
      exact polynomial_height_condition_holds_8 ι φ n s k hn J z u τ q p hpq (IsRelativeDerivation_1 n k γ j) b hle z' hz'
        (h_loc_5765 z' hz' _ (null_of_index_le p _ n (trace_projected_ad_mul_ad k) _ _ _ _ (by omega : j + 1 ≤ s) h_loc_13536))
  exact key s le_rfl

end w_arith.E.finsupp_integer_weight_compatibility

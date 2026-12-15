import P.IntegerHeightMulLe_M14996
import P.AbsEvalLeOfCoeffBound_M65297
import P.AevalWeightedHomogenization_M21381
import P.OneMemWeightFiltration_M39741
import P.EvaluationCompSubstitution_M69435

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 w_arith w_arith.E Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem null_of_index_le {ι κ φ : Type} {n p : ℕ} [Fact p.Prime] {K : Type} [Field K] {k : ℕ}
    {r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Pol_101 K fun _ : ι => n} :
    Monotone (null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem exists_maximal_independent_subset {α : Type} {q p n : ℕ} (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q)
    (y : α → ℤ) (e : α → ℕ) : ∃ w : α → ℤ, weighted_congruence_relation q ((p : ℤ) ^ n) y e w := by
  have hc : IsCoprime (q : ℤ) p := (Nat.isCoprime_iff_coprime.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpq (by exact_mod_cast h))).symm
  choose a b hab using fun l => (hc.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem polynomial_family_evaluation_bound (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {integral_transform_congruence : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (blo_104 : 0 < J) (hC : ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (h_loc_5765 : ∀ z', weighted_congruence_relation q ((p : ℤ) ^ n) (tower_coordinates n k q J z u)
        (auxiliary_index_weight n k q J τ z u) z' →
      ConstantTuple_1.weighted_polynomial_family n s (polynomial_degree_bound_12 k) p z' (weighted_coordinate_polynomial n k τ ρ u)
        (fun j f => X (tower_generator_index s j f)) g (tower_coordinate_data n k τ u) (weighted_coefficient k γ)) :
    ConstantTuple_1.weighted_polynomial_family n s k p z ρ u g τ γ := by
  obtain ⟨z', hz'⟩ := exists_maximal_independent_subset (n := n) Fact.out hpq (tower_coordinates n k q J z u)
    (auxiliary_index_weight n k q J τ z u)
  suffices ∀ j ≤ s, ∀ P ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (indexed_padic_subspace p n ρ) τ γ
      (tower_polynomial_family p n u g) j, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P = 0
    from this s le_rfl
  intro j
  induction j with
  | zero => rintro - P hP; rw [(Submodule.mem_bot _).1 hP, map_zero]
  | succ j ih =>
    intro hj P hP
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hP
    rw [map_add, ih (by omega) a ha, zero_add]
    obtain ⟨hle, h_loc_13536⟩ := integral_transform_estimate hn hι hκ hφ hnk hs blo_104 hC p
      (by omega) hb
    exact specialize_option_vars_bound k hn J z u τ hpq _ hle hz'
      (h_loc_5765 z' hz' _ (null_of_index_le (by omega : j + 1 ≤ s) h_loc_13536))

end ExplicitBounds_1.polynomial_lifting_property

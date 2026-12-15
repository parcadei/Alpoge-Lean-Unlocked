import P.FiniteListCondition_M08194

noncomputable section
namespace w_arith.E.PrimeListAlgorithms.InseparableResidueComparison
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem cubic_splitting_lattice_bound (h_loc_24243 : list_membership_condition) (h_loc_22970 : list_selection_condition_1) (h_mem_2328 : finite_list_bound) {T : w_arith.FiniteVariableData} {s : RationalUltrascale} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : ValuedLatticeRealization T s m dp w ε) (hH : CubicSplittingHeightData T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} (ζ : number_field_zeta_condition.IndependentSum W T.n)
    (σ : ℝ) (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_loc_9872 : L.local_prime_weight_3 T (differential_membership_iff T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)) (h₁ : up T s b u ∈ differential_membership_iff T s)
    (h₂ : (up T s b u ⊓ up T s b' u') ∈ differential_membership_iff T s) :
    |Con_101.rel (L.ev T b u) (L.ev T b' u') - Con_101.rel (G.residue_weighted_subobject s ζ E σ y' u) (G.residue_weighted_subobject s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have projective_residue_value_3 := (h_loc_22970 T s m hH).1
  have log_height_le_of_size_bound : ∀ x ∈ differential_membership_iff T s, (matrix_list_prod_bound x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (projective_residue_value_3 x hx).2 hw) hε
  have e₁ := le_trans (h_loc_9872 _ h₁) (log_height_le_of_size_bound _ h₁)
  have e₂ := le_trans (h_loc_9872 _ h₂) (log_height_le_of_size_bound _ h₂)
  rw [h_loc_24243 T s p W ζ σ E y' hy b u, h_loc_24243 T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (h_mem_2328 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm

theorem list_enumeration_of_selection_and_bound : list_enumeration_of_selection_and_bound_1 := by
  intro h_loc_24243 h_loc_22970 h_mem_2328 T s m dp w ε L hH hε hw p _ _ W ζ σ E y' hy h_loc_9872 r hr
  have hmem := (h_loc_22970 T s m hH).2.2 r hr
  have key := cubic_splitting_lattice_bound h_loc_24243 h_loc_22970 h_mem_2328 L hH hε hw ζ σ E y' hy h_loc_9872
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end w_arith.E.PrimeListAlgorithms.InseparableResidueComparison

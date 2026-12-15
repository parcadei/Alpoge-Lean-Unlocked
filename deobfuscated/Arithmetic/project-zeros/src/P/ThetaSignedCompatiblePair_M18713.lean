module
public import P.SignedLevelBlockLift_M87529
public import P.GluingAtSucc_M14801

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11.DensePrimeLocus
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ)

theorem theta_signed_compatible_pair (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) :
    Mri_100.compatible_ring_filtrations (theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term ι r α ω) 0)
      (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-((r : ℤ) • integer_weight_vector r))).up) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have h_mem_1980 : theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (fun ω α => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) 0 =
      Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact PrimeDistribution_8.theta_signed_value_succ S ι hφ hU hUI ok hX (fun _ => r)
  show Mri_100.compatible_ring_filtrations (theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (fun ω α => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) 0)
    (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
  rw [h_mem_1980, X.character_neg]
  exact Fin_101.compatible_pair_map_iff _ _ (X.sq_box_card_le_pow _).adj_100

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11.DensePrimeLocus

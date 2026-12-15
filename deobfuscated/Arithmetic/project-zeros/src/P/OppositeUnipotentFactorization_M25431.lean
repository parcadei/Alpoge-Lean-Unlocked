module
public import P.AdjointInvariantProjector_M93831
public import P.InvariantSiegelFamily_M68732
import P.SumCharacterEqJointCondition_M70864
import P.CharacteristicFamilyPostcomp_M47067
import P.ResidueFamilyCompatibility_M57371

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegration_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' bounded_range_condition : σ → ℕ)

abbrev OppositeUnipotentFactorization : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (bounded_range_condition k.1.1)

abbrev reindexed_fiber_set : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def factorization_residue_coordinates (p : OppositeUnipotentFactorization N ch q bounded_range_condition × reindexed_fiber_set N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((bounded_range_condition k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]

abbrev DisjointConjugateSupports : Type := ∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (bounded_range_condition k.1.1) × ZMod (q' k.1.1)

def residue_triple_family (x : (OppositeUnipotentFactorization N ch q bounded_range_condition × reindexed_fiber_set N ch q q') × DisjointConjugateSupports N ch q' bounded_range_condition) :
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) := fun k =>
  if h : k.1 ∈ ch then ((x.1.1 ⟨k, h⟩).1, (x.1.1 ⟨k, h⟩).2, x.1.2.1 ⟨k, h⟩)
  else (x.1.2.2 ⟨k, h⟩, (x.2 ⟨k, h⟩).1, (x.2 ⟨k, h⟩).2)

def pair_coordinate_map_1 : (OppositeUnipotentFactorization N ch q bounded_range_condition × reindexed_fiber_set N ch q q') × DisjointConjugateSupports N ch q' bounded_range_condition ≃
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) where
  toFun := residue_triple_family N ch q q' bounded_range_condition
  invFun v := ((fun k => ((v k.1).1, (v k.1).2.1), (fun k => (v k.1).2.2, fun k => (v k.1).1)),
    fun k => ((v k.1).2.1, (v k.1).2.2))
  left_inv x := by
    obtain ⟨⟨c, z₁, z₂⟩, f⟩ := x
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> funext k <;> simp [residue_triple_family, k.2]
  right_inv v := by
    funext k
    by_cases h : k.1 ∈ ch <;> simp [residue_triple_family, h]

def pre {w : FlatUltrafilterModel} (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) (C : characteristic_locus → OppositeUnipotentFactorization N ch q bounded_range_condition)
    (Z : characteristic_locus → reindexed_fiber_set N ch q q') : w.A.M.F :=
  y.Y (fun o => factorization_residue_coordinates N ch q q' bounded_range_condition (C o, Z o)) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C

theorem trivial_reduction_bound (w : FlatUltrafilterModel) (C : characteristic_locus → OppositeUnipotentFactorization N ch q bounded_range_condition) (Z : characteristic_locus → reindexed_fiber_set N ch q q') (h : siegel_uniformization_1 (exi_114 C Z)) :
    ∃ (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1))
      (X' : ∀ k : σ × Fin N, characteristic_locus → ZMod (q' k.1)),
      siegel_uniformization_1 (fun ω k => (X₁ k ω, E k ω, X' k ω)) ∧
      (∀ k ω, factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k = residue_family_transform ch X₁ E X' k ω) ∧
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction C = w.residue_coordinate_family ch X₁ E ∧
      (∀ k (hk : k.1 ∈ ch) ω, X₁ k ω = (C ω ⟨k, hk⟩).1 ∧ E k ω = (C ω ⟨k, hk⟩).2 ∧ X' k ω = (Z ω).1 ⟨k, hk⟩) ∧
      ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩ := by
  haveI : Nonempty (DisjointConjugateSupports N ch q' bounded_range_condition) := ⟨fun _ => (0, 0)⟩
  obtain ⟨F, hF, hind⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (DisjointConjugateSupports N ch q' bounded_range_condition) h.1
  have hT : siegel_uniformization_1 fun ω => residue_triple_family N ch q q' bounded_range_condition ((C ω, Z ω), F ω) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv (uniform_pair_iff.2 ⟨h, hF, hind.symm⟩) (pair_coordinate_map_1 N ch q q' bounded_range_condition)
  set T : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) :=
    fun k ω => residue_triple_family N ch q q' bounded_range_condition ((C ω, Z ω), F ω) k with h_arg_14208
  have h_loc_10636 : joint_observable_condition T := (joint_iff_marginals_and_independence.1 hT).2
  let g : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (bounded_range_condition k.1) :=
    fun k x => if k.1 ∈ ch then (x.1, x.2.1) else (0, 0)
  have hV : joint_observable_condition fun k => g k ∘ T k := com_125.characteristic_family_postcomp h_loc_10636 g
  have hL : ∀ k, Loc (g k ∘ T k) := hV.1
  refine ⟨fun k ω => (T k ω).1, fun k ω => (T k ω).2.1, fun k ω => (T k ω).2.2, hT, ?_, ?_, ?_, ?_⟩
  · intro k ω
    by_cases hk : k.1 ∈ ch <;> simp [factorization_residue_coordinates, residue_family_transform, T, residue_triple_family, hk]
  · obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) hV
      (x := fun k => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (g k ∘ T k)) fun k => ⟨mem_polar_cone_of_local (hL k), bounded_parameter_set_of_loc (hL k)⟩
    have h_loc_7251 : ∀ k, k.1 ∈ ch → exi_114 (fun ω => (T k ω).1) (fun ω => (T k ω).2.1) = g k ∘ T k :=
      fun k hk => funext fun ω => by simp [g, hk]
    have h_loc_24996 : (fun k : σ × Fin N =>
        if k.1 ∈ ch then witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (fun ω => (T k ω).1) (fun ω => (T k ω).2.1)) else 0) =
        fun k => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (g k ∘ T k) := by
      funext k
      by_cases hk : k.1 ∈ ch
      · rw [if_pos hk, h_loc_7251 k hk]
      · rw [if_neg hk]
        have hc : g k ∘ T k = fun _ => ((0 : ZMod (q k.1)), (0 : ZMod (bounded_range_condition k.1))) :=
          funext fun ω => by simp [g, hk]
        rw [hc, valuation_matrix_const]
    unfold FlatUltrafilterModel.residue_coordinate_family
    rw [PrimeDensityBounds.sum_filter_eq_of_neutral h_loc_5357 (fun k : σ × Fin N => k.1 ∈ ch) fun k hk => by rw [h_loc_7251 k hk]; exact hmem k,
      h_loc_24996, com_125.sum_character_eq_joint_condition w.A hV hL]
    refine Ari_102.PrimeLocalAnalysis.valuation_matrix_eq_of_same_fibers ?_ ?_
    · intro ω ω' e
      funext k
      have hk := congrFun e k.1
      simpa [g, T, residue_triple_family, k.2] using hk
    · intro ω ω' e
      funext k
      by_cases hk : k.1 ∈ ch
      · simp [g, T, residue_triple_family, hk, e]
      · simp [g, hk]
  · intro k hk ω
    simp [T, residue_triple_family, hk]
  · intro k hk ω
    simp [T, residue_triple_family, hk]

end ExtendedRiemannHypothesis_1.ResidueIntegration_3

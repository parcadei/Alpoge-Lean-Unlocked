module

public import P.ProjectiveWeightedValue_M69870
public import P.UniformizationRowSum_M01645
public import P.ProjectiveFamilyPointBound_M48105
public import P.SpecialLinearIntertwining_M92491
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.LieRepresentationOfAdjointGeneration_M09290
public import P.BoundedParameterSetOfLoc_M68071
public import P.BinarySumComm_M19347

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.ResidueIntegration_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

def coordinate_triple_equiv {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]

theorem row_transvection_eq_coordinate_equiv {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → characteristic_locus → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : (fun ω α => row_transvection E i j s α ω) = fun ω => coordinate_triple_equiv i j hij s fun α => E α ω := by
  funext ω α
  by_cases hα : α = i
  · subst hα; simp [row_transvection, coordinate_triple_equiv, Function.update]
  · simp [row_transvection, coordinate_triple_equiv, Function.update, hα]

theorem siegel_uniformization_unit_shear {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → characteristic_locus → ZMod m}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (s : ZMod m) :
    siegel_uniformization_1 fun ω α => row_transvection E i j s α ω := by
  rw [row_transvection_eq_coordinate_equiv E hij s]
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hE (coordinate_triple_equiv i j hij s)

theorem row_transvection_observable {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → characteristic_locus → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : observable_relation (fun ω α => row_transvection E i j s α ω) (fun ω α => E α ω) := by
  rw [row_transvection_eq_coordinate_equiv E hij s]
  exact FiniteMeasureModels.observable_relation_comp_1 (fun ω α => E α ω) (coordinate_triple_equiv i j hij s)

theorem valuation_matrix_congr {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
    (h : observable_relation Z Z') (h' : observable_relation Z' Z) : witt_lift_matrix_condition W Z = witt_lift_matrix_condition W Z' := valuation_matrix_eq_of_same_fibers h h'

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)

open Classical in
theorem local_projective_observable_bound (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (wed_100 : v ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : characteristic_locus → Γ₁} {R : characteristic_locus → Γ} {Z₀ : characteristic_locus → Θ}
    (hT : Loc T) (h_loc_7275 : siegel_uniformization_1 R) (hi : Indep Z₀ R) (hfix : ∀ w ∈ N, bou_100 Z₀ (z w)) (h_le_5885 : observable_relation T Z₀) (t : ℝ≥0)
    (r : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p (insert v N) (Function.update z v (t • witt_lift_matrix_condition W (exi_114 T R))) r) ^ 2 =
      isi_100 (real_place_factor p (insert v N) (Function.update z v (t • witt_lift_matrix_condition W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R := by
  have hTR : Indep T R := hi.mono h_le_5885 (FiniteMeasureModels.random_variable_relation_refl R)
  have hF : t • witt_lift_matrix_condition W (exi_114 T R) = t • witt_lift_matrix_condition W T ⊞₂ t • witt_lift_matrix_condition W R := by
    rw [(independent_sum_and_orthogonality hTR).1, ContinuousWeights.smul_metric_cone_box]
  rw [hF]
  let ρ := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p
  have hlift : ∀ u : W.M.F, (fun w => Function.update (Function.extend ρ z 0) (ρ v) u (ρ w)) =
      Function.update z v u := by
    intro u; funext w
    by_cases hw : w = v
    · subst hw; simp
    · rw [Function.update_of_ne hw, Function.update_of_ne (fun h => hw (ρ.injective h)),
        ρ.injective.extend_apply]
  have hconv : ∀ u : W.M.F, real_place_factor p (insert v N) (Function.update z v u) r =
      finite_point_modification p (insert (ρ v) (Finset.map ρ N)) (Function.update (Function.extend ρ z 0) (ρ v) u) (ρ r) := by
    intro u
    rw [← Finset.map_insert, Pri_101.PrimeResidueArithmetic.real_place_factor_reindex_1, hlift u]
  rw [hconv, hconv]
  have hw : ρ v ∉ Finset.map ρ N := by
    rw [Finset.mem_map' ρ]; exact wed_100
  have h_loc_19603 : ∀ w ∈ Finset.map ρ N, bou_100 Z₀ (Function.extend ρ z 0 w) := by
    intro w hw'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw'
    rw [ρ.injective.extend_apply]
    exact hfix a ha
  exact projective_family_point_bound p (Finset.map ρ N) (Function.extend ρ z 0) hw hT h_loc_7275 hi h_loc_19603 h_le_5885 t (ρ r)

section AdmissibleSequenceBounds
variable {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)

theorem bounded_residue_pair_measure (hb : ∀ α, nonnegative_function_family_bound n (b α)) {E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (s : ℤ) :
    bou_100 (fun ω α => E α ω) (residue_pair_measure_1 S n b E none (some (.inr j)) s) := by
  have eva_108 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  exact (Cone.bounded_parameter_of_uniform S hb (siegel_uniformization_unit_shear hE eva_108 _)).mono (row_transvection_observable E eva_108 _)

theorem bounded_projective_parameter_of_observable (hb : ∀ α, nonnegative_function_family_bound n (b α)) {E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {Θ : Type} {Z₀ : characteristic_locus → Θ} (h_subset_72 : observable_relation (fun ω α => E α ω) Z₀)
    (w : OnePoint (ZMod p)) : bou_100 Z₀ (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j))) w) := by
  induction w using OnePoint.rec with
  | infty => simp only [projective_weighted_value]; rw [OnePoint.elim_infty]; exact ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z₀
  | coe a =>
    simp only [projective_weighted_value]
    exact (bounded_residue_pair_measure S j b hb hE _).mono h_subset_72

open Classical in
theorem local_projective_uniformization_bound (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (wed_100 : v ∉ N)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) {E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {Γ₁ Γ Θ : Type} [Fintype Γ] {T : characteristic_locus → Γ₁} {R : characteristic_locus → Γ} {Z₀ : characteristic_locus → Θ} (hT : Loc T) (h_loc_7275 : siegel_uniformization_1 R)
    (hi : Indep Z₀ R) (h_subset_72 : observable_relation (fun ω α => E α ω) Z₀) (h_le_5885 : observable_relation T Z₀) (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p (insert v N) (Function.update (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j)))) v
            (t • witt_lift_matrix_condition W (exi_114 T R))) r) ^ 2 =
      isi_100 (real_place_factor p (insert v N) (Function.update (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j)))) v
        (t • witt_lift_matrix_condition W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R :=
  local_projective_observable_bound N wed_100 _ hT h_loc_7275 hi (fun w _ => bounded_projective_parameter_of_observable S j b hb hE h_subset_72 w) h_le_5885 t r

end AdmissibleSequenceBounds

end com_125.ResidueIntegration_2

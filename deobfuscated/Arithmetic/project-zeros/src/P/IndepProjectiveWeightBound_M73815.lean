module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.MeasurableBoundedOfLe_M54684
public import P.ExistsQuarticDuplicationMatrix_M46786

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

def sign_order_of_weights_1 (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : SignOrderData r := fun i j => (r - (i : ℕ)) • ω j + c j

def projective_family_weight_1 (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in ima_100 p, ∑ i : Fin (r + 1), ((com_125.Cone.fin_112 N ω j μ : ℝ) * lie_representation_of_adjoint_generation r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂rea_101 p

theorem indep_projective_weight_bound (hW : com_125.pri_102) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ 1)} (int_109 : siegel_uniformization_1 Z)
    {Δ : Type} {Z' : characteristic_locus → Δ} (h_loc_13163 : Indep Z Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, measurable_bounded_on_fundamental_interval p (ω v)) (hc : ∀ v, measurable_bounded_on_fundamental_interval p (c v))
    (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z' (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => optional_residue_weight S 1 (sign_order_of_weights_1 r (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (c v))) Z (ℓ v)
            ⊞₂ y v) s) ^ 2 ≤
      projective_family_weight_1 p r N (fun v => com_125.Cone.pri_103 1 (ω v)) (fun v => com_125.Cone.pri_103 1 (c v)) 0 +
        isi_100 (real_place_factor p N y s) ^ 2 := by
  obtain ⟨ι, g, hg, hoff⟩ := PrimeIntegrals.prime_measure_initial_indices int_109 h_loc_13163
  have key := PrimeIntegrals.marked_projective_fiber_bound S hW N ω c hω hc ι ℓ hℓ hoff
    (y := fun v => g • y v) (fun v wed_100 => (hy v wed_100).smul g) s
  have hn : ∀ x : W.M.F, isi_100 (g • x) ^ 2 = isi_100 x ^ 2 := fun x => by
    rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, bilinear_form_smul_invariant_1]
  have e1 : g • real_place_factor p N (fun v => optional_residue_weight S 1 (sign_order_of_weights_1 r (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (c v))) Z (ℓ v) ⊞₂
      y v) s = real_place_factor p N (fun v => optional_residue_weight S 1 (PrimeIntegrals.sign_order_data_of_weights r (com_125.Cone.pri_103 1 (ω v))
        (com_125.Cone.pri_103 1 (c v))) (residue_sample_1 ι r) (ℓ v) ⊞₂ g • y v) s := by
    rw [smul_real_place_factor]
    congr 1
    funext v
    rw [smul_box_add, ← hg]
    exact congrArg (· ⊞₂ g • y v) (PrimeIntegrals.single_level_cone_projection S int_109 (hω v) (hc v) g (ℓ v))
  rw [← hn, e1, ← hn (real_place_factor p N y s), smul_real_place_factor]
  exact key

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory

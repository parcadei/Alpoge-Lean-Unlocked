module
public import P.NonnegativeBoundProfile_M19487
public import P.MeasurableSetBoundedAdjointIndices_M34132
public import P.PairingResidueWeights_M05742
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.PrimePowerLiftConditionReindex_M74183
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.GaloisPrimeMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
open com_125 com_125.Cone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Had_100 ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ResidueCones

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem bounded_parameter_list_sum {κ : Type} {Γ : Type} {V : characteristic_locus → Γ} (x : κ → W.M.F) (hx : ∀ k, bou_100 V (x k))
    (l : List κ) : bou_100 V ((l.map x).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (box_cone_and_is_closed_of_bounded_parameters V).1.zero
  | cons k l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact bounded_parameter_set_add (hx k) ih

theorem measure_disjoint_coordinate_cells (hW : com_125.pri_102) (hn : 1 ≤ n) {Z₁ : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (h_arg_13283 : siegel_uniformization_1 fun ω => (Z ω, Z₁ ω)) {κ : Type} (s : Finset κ) (I : κ → Set ℝ)
    (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I) (t m : κ → SignOrderData r)
    (ht : ∀ k, sign_order_condition_1 n (t k)) (hm : ∀ k, sign_order_condition_1 n (m k)) (h_mem_796 : ∀ k, sign_order_condition (I k) (t k))
    (h_ne_zero_553 : ∀ k, sign_order_condition (I k) (m k)) (u : κ → marked_geometric_fiber) :
    prime_power_fiber_scaling_finset_sum s (fun k => optional_residue_weight S n (t k) Z (u k)) ⊞₂ prime_power_fiber_scaling_finset_sum s (fun k => optional_residue_weight S n (m k) Z₁ (u k)) =
      prime_power_fiber_scaling_finset_sum s fun k => optional_residue_weight S n (t k) Z (u k) ⊞₂ optional_residue_weight S n (m k) Z₁ (u k) := by
  classical
  obtain ⟨int_109, h_loc_16244, hind⟩ := uniform_pair_iff.1 h_arg_13283
  have hoff : ∀ (l : List κ) (k : κ), k ∉ l → k ∈ s → (∀ j ∈ l, j ∈ s) → ∀ j ∈ l, sign_order_condition (I k)ᶜ (t j) := by
    intro l k exists_compatible_local_transform galois_compatibility_of_surjective_hom hs j hj i a μ hμ
    have hjk : j ≠ k := fun h => exists_compatible_local_transform (h ▸ hj)
    have hd : Disjoint (I j) (I k) := hdis (Finset.mem_coe.2 (hs j hj)) (Finset.mem_coe.2 galois_compatibility_of_surjective_hom) hjk
    exact h_mem_796 j i a μ fun h_loc_6509 => Set.disjoint_left.1 hd h_loc_6509 (by simpa using hμ)
  have hN : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      mem_polar_cone_1 ((l.map fun k => optional_residue_weight S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ _ q _; simp
    | cons k l ih =>
      intro hnd hs
      have h_loc_135 := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      simp only [List.map_cons, List.foldr_cons]
      exact polar_cone_mem_add S hW int_109 (hI k) ⟨t k, u k, ht k, h_mem_796 k, rfl⟩
        (fold_zero_or_box_sum S t ht u (I k)ᶜ l (hoff l k h_loc_135.1 (hs k (by simp)) hs')) (ih h_loc_135.2 hs')
  have h_loc_3471 : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      (l.map fun k => optional_residue_weight S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 ⊞₂
          (l.map fun k => optional_residue_weight S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 =
        (l.map fun k => optional_residue_weight S n (t k) Z (u k) ⊞₂ optional_residue_weight S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons k l ih =>
      intro hnd hs
      have h_loc_135 := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      have h_loc_15795 : mem_polar_cone_1 (((k :: l).map fun k => optional_residue_weight S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := hN _ hnd hs
      simp only [List.map_cons, List.foldr_cons] at h_loc_15795 ⊢
      rw [← ih h_loc_135.2 hs']
      exact (polar_cone_of_indep hind (residue_weight_mem_polar_cone S (ht k) int_109 (u k)) (hN l h_loc_135.2 hs') h_loc_15795 (bounded_optional_residue_weight S (ht k) int_109 (u k))
        (bounded_parameter_list_sum _ (fun j => bounded_optional_residue_weight S (ht j) int_109 (u j)) l) (bounded_optional_residue_weight S (hm k) h_loc_16244 (u k))
        (bounded_parameter_list_sum _ (fun j => bounded_optional_residue_weight S (hm j) h_loc_16244 (u j)) l)).2.2.symm
  simp only [prime_power_fiber_scaling_finset_sum]
  exact h_loc_3471 s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.GaloisPrimeMeasure

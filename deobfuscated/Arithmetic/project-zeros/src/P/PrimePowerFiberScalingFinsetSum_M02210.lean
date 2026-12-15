module

public import P.ExistsRootReflectionMatrix_M22305
public import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K}

inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
  | gen {x y} : S x y → Span S x y
  | zero : Span S 0 0
  | smul (c : ℝ≥0) {x y} : Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'} : Span S x y → Span S x' y' → Span S (x ⊞₂ x') (y ⊞₂ y')

structure CompatiblePairingCone (Ξ h_arg_3910 : M.F) (ℬ : Set M.F) (S : M.F → M.F → Prop) : Prop where
  adj_100 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910
  flat : AdditivePairingCone ℬ
  the_104 : ∀ y ∈ ℬ, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y
  mem : ∀ x y, S x y → y ∈ ℬ
  mab_100 : ∀ x y, S x y → SquareCornerBounds Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → matrix_family_bilinear_form y y' ≤ matrix_family_bilinear_form x x'

variable {Ξ h_arg_3910 : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.prime_power_fiber_scaling_finset_sum {σ : Type} {s : Finset σ} {u v : σ → M.F} (h : ∀ i ∈ s, Span S (u i) (v i)) :
    Span S (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) := by
  replace h : ∀ i ∈ s.toList, Span S (u i) (v i) := fun i hi => h i (Finset.mem_toList.1 hi)
  unfold PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum
  revert h
  induction s.toList with
  | nil => exact fun _ => .zero
  | cons a l ih => exact fun h => .box (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
theorem Span.polynomial_relations_of_system_labels {𝒦 : Set M.F} (h_loc_5357 : BoxCone 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) :
    x ∈ 𝒦 := by
  induction h with
  | gen hs => exact hS _ _ hs
  | zero => exact h_loc_5357.zero
  | smul c _ ih => exact h_loc_5357.smul c _ ih
  | box _ _ ih ih' => exact h_loc_5357.box _ ih _ ih'
namespace CompatiblePairingCone
variable (G : CompatiblePairingCone Ξ h_arg_3910 ℬ S)
include G

theorem matrix_image_mem (h : Span S x y) : y ∈ ℬ := by
  induction h with
  | gen hs => exact G.mem _ _ hs
  | zero => exact G.flat.zero
  | smul c _ ih => exact G.flat.smul c _ ih
  | box _ _ ih ih' => exact G.flat.box _ ih _ ih'
private theorem bilinear_le_of_span {u v : M.F} (wed_100 : v ∈ ℬ) (huv : ∀ x y, S x y → matrix_family_bilinear_form v y ≤ matrix_family_bilinear_form u x)
    (h : Span S x y) : matrix_family_bilinear_form v y ≤ matrix_family_bilinear_form u x := by
  induction h with
  | gen hs => exact huv _ _ hs
  | zero => simp
  | smul c _ ih =>
    rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right]
    gcongr
  | box ha hb ih ih' =>
    rw [G.flat.add _ (G.matrix_image_mem ha) _ (G.matrix_image_mem hb) _ wed_100]
    exact (add_le_add ih ih').trans (pairing_box_add_of_opposite _ _ _)
theorem bilinear_le_of_span_pair (h : Span S x y) (h' : Span S x' y') : matrix_family_bilinear_form y y' ≤ matrix_family_bilinear_form x x' := by
  refine G.bilinear_le_of_span (G.matrix_image_mem h) (fun a b hab => ?_) h'
  rw [matrix_family_pairing_comm y, matrix_family_pairing_comm x]
  exact G.bilinear_le_of_span (G.mem _ _ hab) (fun c d hcd => G.ge a b c d hab hcd) h
theorem corner_bounds_of_span (h : Span S x y) : SquareCornerBounds Ξ x y := by
  induction h with
  | gen hs => exact G.mab_100 _ _ hs
  | zero => exact SquareCornerBounds.exists_root_reflection_matrix _ _
  | smul c _ ih => exact ih.smul c
  | box ha hb ih ih' =>
    exact (bilinear_le_of_corner_bounds G.adj_100 (G.the_104 _ (G.matrix_image_mem ha)) (G.the_104 _ (G.matrix_image_mem hb)) ih ih').2
      (G.bilinear_le_of_span_pair ha hb)
theorem pairing_eq_of_span (h : Span S x y) (h' : Span S x' y') : matrix_family_bilinear_form x x' = matrix_family_bilinear_form y y' :=
  le_antisymm (bilinear_le_of_corner_bounds G.adj_100 (G.the_104 _ (G.matrix_image_mem h)) (G.the_104 _ (G.matrix_image_mem h'))
    (G.corner_bounds_of_span h) (G.corner_bounds_of_span h')).1 (G.bilinear_le_of_span_pair h h')
theorem span_left_unique (h : Span S x y) (h' : Span S x' y) : x = x' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, G.pairing_eq_of_span h h, G.pairing_eq_of_span h' h', G.pairing_eq_of_span h h']
  ring
theorem span_domain_additive_cone : AdditivePairingCone {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul c _ := fun ⟨_, h⟩ => ⟨_, h.smul c⟩
  box _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ => ⟨_, h.box h'⟩
  add _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ => by
    rw [G.pairing_eq_of_span hz (h.box h'), G.pairing_eq_of_span hz h, G.pairing_eq_of_span hz h',
      G.flat.add _ (G.matrix_image_mem h) _ (G.matrix_image_mem h') _ (G.matrix_image_mem hz)]
end CompatiblePairingCone

end Ari_102.PrimeLocalAnalysis

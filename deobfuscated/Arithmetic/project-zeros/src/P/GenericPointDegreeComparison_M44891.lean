module
public import P.SquareCornerBounds_M42219
public import P.ProjectiveGeneratorsTrdegBound_M88508
import P.NonnegOfInvariantApproximation_M55494

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section

lemma depends_on_one_coordinate_comp {ι κ : Type} {f : (ι → F) → F} {g : (κ → F) → ι → F} (hf : depends_on_one_coordinate f) (hg : ∀ i, depends_on_one_coordinate (g · i)) :
    depends_on_one_coordinate fun x => f (g x) := by
  obtain ⟨i, φ, hφ⟩ := hf
  obtain ⟨j, ψ, hψ⟩ := hg i
  exact ⟨j, φ ∘ ψ, fun x => (hφ _).trans (congrArg φ (hψ x))⟩

lemma differential_height_family_condition.finite_family_condition_transfer [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (modular_matrix_space T → ι → F) → DifferentialHeightData} (H : @differential_height_family_condition Val.aeval_zero_of_universal_vanishing _ _ _ s α Φ) :
    differential_height_family_condition s α Φ :=
  differential_height_family_condition.lift' (V := Val.aeval_zero_of_universal_vanishing) (fun t => Empty.elim t) H

lemma sum_le_double_exponential {D T m : ℕ} {A : Type} [Fintype A] {f : (modular_matrix_space T → A → F) → DifferentialHeightData}
    (hf : ∀ u, isi_100 D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, isi_100 D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  have hc : card (modular_matrix_space T → A → F) ≤ 2 ^ (card A * 2 ^ T) := by
    simp [ZMod.card, ← pow_mul]
  have := sum_size_le_pow_two hc hf
  rwa [← add_mul, add_comm] at this

def sum_domain_arrow_equiv_prod (X S S' : Type) : (X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a := (fun g s => a g (.inl s), fun g s => a g (.inr s))
  invFun p g := Sum.elim (p.1 g) (p.2 g)
  left_inv a := by ext g (s | s) <;> rfl
  right_inv _ := rfl

lemma sum_domain_equiv_snd_eq {X S S' : Type} (a b : X → S ⊕ S' → F) :
    (algebraic_independent_of_adjoin_eq_top (a = b) : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top ((sum_domain_arrow_equiv_prod X S S' a).1 = (sum_domain_arrow_equiv_prod X S S' b).1) *
      algebraic_independent_of_adjoin_eq_top ((sum_domain_arrow_equiv_prod X S S' a).2 = (sum_domain_arrow_equiv_prod X S S' b).2) := by
  rw [indicator_mul_indicator, ← Prod.ext_iff, Equiv.apply_eq_iff_eq]

lemma coordinate_equality_condition [Val] {T : ℕ} {κ S : Type} [Fintype S] (l r : S → κ) :
    differential_height_functional_condition (card S) 0 fun x : modular_matrix_space T → κ → F => algebraic_independent_of_adjoin_eq_top ((fun g s => x g (l s)) = fun g s => x g (r s)) := by
  have hp : joint_weight_filtration (card S * 1) fun y : κ → F => algebraic_independent_of_adjoin_eq_top (∀ s, y (l s) = y (r s)) :=
    joint_weight_filtration_forall fun s => joint_weight_filtration_ternary ⟨l s, id, fun _ => rfl⟩ ⟨r s, id, fun _ => rfl⟩ ⟨r s, id, fun _ => rfl⟩
      fun a b _ => a = b
  exact (differential_height_family_condition.exists_column_choice_for_det_product (T := T) (I := Unit) hp).mono (by simp) le_rfl fun _ x => by
    simp [prod_indicator_eq_indicator_forall, funext_iff]

namespace frame_kernel_comparison
variable {DifferentialGeneratingSystem : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → DifferentialHeightData}

lemma generic_point_degree_comparison (H : frame_kernel_comparison DifferentialGeneratingSystem h i k c Φ Φ') (T' : Type) [Fintype T'] :
    frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z (a b : T × T') => Φ z a.1 b.1 * algebraic_independent_of_adjoin_eq_top (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1 * algebraic_independent_of_adjoin_eq_top (a.2 = b.2) := by
  have H' := (frame_kernel_comparison.combine_projector_height_bounds (A := Unit) (m := 0) (T' := T') H (fun _ a b _ => algebraic_independent_of_adjoin_eq_top (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928) fun _ _ _ => by simpa using integral_bound_le_one _).generating_system_reindex (Equiv.prodComm T T')
  exact H'.congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]

lemma adjoint_compatibility_of_pos_def (H : frame_kernel_comparison DifferentialGeneratingSystem h i k c Φ Φ') (r : Z' → Z) {M : Z' → DifferentialHeightData} (hM : ∀ z, is_admissible_scalar (M z)) :
    frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z a b => Φ (r z) a b * M z) fun z a b => Φ' (r z) a b * M z := by
  have H' := (frame_kernel_comparison.combine_projector_height_bounds (A := Unit) (m := 0) (T' := Unit) H (fun z _ _ _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).f670928) fun z _ _ => by simpa using (hM z).exists_uniform_weight_power_bound).generating_system_reindex (Equiv.punitProd T).symm
  exact H'.congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end frame_kernel_comparison

end
end Ari_102.PolynomialEliminationData

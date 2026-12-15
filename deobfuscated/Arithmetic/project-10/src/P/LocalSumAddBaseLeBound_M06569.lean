module

public import P.TendstoOfFlatValuationTransfer_M55284

@[expose] public section

namespace Ari_102.PolynomialEliminationData.SiegelGeneratorStep
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section

lemma finite_family_count_comp {D i u m : ℕ} {p : MonomialParameters} {X X' A : Type} [Fintype A] {f : X → DifferentialHeightData} {f' : X → A → DifferentialHeightData}
    {n : X → A → Bool → ℕ} (h : finite_family_count_condition D i p u m f f' n) (r : X' → X) :
    finite_family_count_condition D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma polynomial_triple_condition_mono {p : MonomialParameters} {h u u' σ : ℕ} (H : p.AuxiliarySizeBounds h u σ) (e : u' ≤ u) : p.AuxiliarySizeBounds h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) H.2⟩

lemma card_function_space (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun (α := A) (β := B)

def local_sum_add_base_le_bound {complex_scalar_tuple_condition A : Type} [Fintype complex_scalar_tuple_condition] (n : A → Bool → ℕ) (σ : ℕ) (a : complex_scalar_tuple_condition → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma differential_height_composition_bound {DifferentialGeneratingSystem : Frame} {h i c u m m' σ : ℕ} {p : MonomialParameters} {Z ThetaTransformationLaw complex_scalar_tuple_condition X A₁ A₂ : Type} [Fintype Z] [Fintype ThetaTransformationLaw]
    [Fintype complex_scalar_tuple_condition] [Fintype A₁] [Fintype A₂] {f : X → DifferentialHeightData} {F₁ : X → A₁ → DifferentialHeightData} {G : X × A₁ → A₂ → DifferentialHeightData}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : finite_family_count_condition DifferentialGeneratingSystem.D i p u m f F₁ fun _ => n₁)
    (E₂ : finite_family_count_condition DifferentialGeneratingSystem.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : DifferentialGeneratingSystem.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card complex_scalar_tuple_condition * (m' + m + u * (p.m + 2)) + DifferentialGeneratingSystem.s ≤ h)
    (hp : p.AuxiliarySizeBounds h (card complex_scalar_tuple_condition * u) σ) (ρ : Z × ThetaTransformationLaw × ThetaTransformationLaw → complex_scalar_tuple_condition → X) :
    frame_kernel_comparison DifferentialGeneratingSystem h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : complex_scalar_tuple_condition → A₁, ∑ y₂ : complex_scalar_tuple_condition → A₂,
      algebraic_independent_of_adjoin_eq_top (local_sum_add_base_le_bound n₁ σ y₁ ∧ local_sum_add_base_le_bound n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hc' : c + (card complex_scalar_tuple_condition * m' + card complex_scalar_tuple_condition * m) + card complex_scalar_tuple_condition * u * (p.m + 2) + DifferentialGeneratingSystem.s ≤ h := by
    rw [mul_add, mul_add, ← mul_assoc] at hc; omega
  have constraint_indicator_product : DifferentialGeneratingSystem.Flat i (i + 1) h := hF.fg_adjoin_and_is_transcendence_basis le_rfl (by omega) (by omega)
  have joint_observable_filtration : DifferentialGeneratingSystem.Flat (i + 1) (i + 1 + 1) h := hF.fg_adjoin_and_is_transcendence_basis (by omega) (by omega) le_rfl
  have R₁ := (finite_family_count_condition.witt_filtration_finset_prod fun t : complex_scalar_tuple_condition => finite_family_count_comp E₁ fun x => ρ x t).rw (h := h) (c := c) constraint_indicator_product (by omega) hp
  have hn : ∀ _ : Z × ThetaTransformationLaw × ThetaTransformationLaw, ∑ y₁ : complex_scalar_tuple_condition → A₁, isi_100 DifferentialGeneratingSystem.D (algebraic_independent_of_adjoin_eq_top (local_sum_add_base_le_bound n₁ σ y₁)) ≤ 2 ^ (card complex_scalar_tuple_condition * m') := fun _ => by
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => integral_bound_le_one _).trans ?_
    rw [card_univ, card_function_space, nsmul_one, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA _
  have R₂ := ((finite_family_count_condition.witt_filtration_finset_prod fun t : complex_scalar_tuple_condition => finite_family_count_comp E₂ fun x : complex_scalar_tuple_condition → X × A₁ => x t).combine_projector_height_bounds
    (fun _ y₁ => algebraic_independent_of_adjoin_eq_top (local_sum_add_base_le_bound n₁ σ y₁)) (fun x y₁ t => (ρ x t, y₁ t)) (fun _ _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928) hn).rw
    (h := h) (c := c) joint_observable_filtration hc' hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  rw [← mul_assoc, indicator_mul_indicator, and_comm]
  rfl

end
end Ari_102.PolynomialEliminationData.SiegelGeneratorStep

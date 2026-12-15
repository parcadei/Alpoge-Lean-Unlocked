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
    finite_family_count_condition D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) :=
  fun x => h (r x)

lemma polynomial_triple_condition_mono {p : MonomialParameters} {h u u' σ : ℕ} (H : p.AuxiliarySizeBounds h u σ) (e : u' ≤ u) : p.AuxiliarySizeBounds h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (by gcongr) H.2⟩

lemma card_function_space (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun

def local_sum_add_base_le_bound {complex_scalar_tuple_condition A : Type} [Fintype complex_scalar_tuple_condition] (n : A → Bool → ℕ) (σ : ℕ) (a : complex_scalar_tuple_condition → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma differential_height_composition_bound {DifferentialGeneratingSystem : Frame} {h i c u m m' σ : ℕ} {p : MonomialParameters} {Z ThetaTransformationLaw complex_scalar_tuple_condition X A₁ A₂ : Type} [Fintype Z] [Fintype ThetaTransformationLaw]
    [Fintype complex_scalar_tuple_condition] [Fintype A₁] [Fintype A₂] {f : X → DifferentialHeightData} {F₁ : X → A₁ → DifferentialHeightData} {G : X × A₁ → A₂ → DifferentialHeightData}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : finite_family_count_condition DifferentialGeneratingSystem.D i p u m f F₁ fun _ => n₁)
    (E₂ : finite_family_count_condition DifferentialGeneratingSystem.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : DifferentialGeneratingSystem.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card complex_scalar_tuple_condition * (m' + m + u * (p.m + 2)) + DifferentialGeneratingSystem.s ≤ h)
    (hp : p.AuxiliarySizeBounds h (card complex_scalar_tuple_condition * u) σ) (ρ : Z × ThetaTransformationLaw × ThetaTransformationLaw → complex_scalar_tuple_condition → X) :
    frame_kernel_comparison DifferentialGeneratingSystem h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : complex_scalar_tuple_condition → A₁, ∑ y₂ : complex_scalar_tuple_condition → A₂,
      algebraic_independent_of_adjoin_eq_top (local_sum_add_base_le_bound n₁ σ y₁ ∧ local_sum_add_base_le_bound n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hF₁ := hF.fg_adjoin_and_is_transcendence_basis le_rfl (by omega) (by omega : i + 1 ≤ i + 2)
  have hF₂ := hF.fg_adjoin_and_is_transcendence_basis (by omega : i ≤ i + 1) (by omega) le_rfl
  have R₁ := (finite_family_count_condition.witt_filtration_finset_prod fun t => finite_family_count_comp E₁ fun q : Z × ThetaTransformationLaw × ThetaTransformationLaw => ρ q t).rw (h := h) (c := c) hF₁
    (by nlinarith [Nat.zero_le (card complex_scalar_tuple_condition * m')]) hp
  have hn : ∀ q : Z × ThetaTransformationLaw × ThetaTransformationLaw, ∑ y₁ : complex_scalar_tuple_condition → A₁, isi_100 DifferentialGeneratingSystem.D (algebraic_independent_of_adjoin_eq_top (local_sum_add_base_le_bound n₁ σ y₁) : DifferentialHeightData) ≤ 2 ^ (card complex_scalar_tuple_condition * m') := by
    intro q
    calc ∑ y₁ : complex_scalar_tuple_condition → A₁, isi_100 DifferentialGeneratingSystem.D (algebraic_independent_of_adjoin_eq_top (local_sum_add_base_le_bound n₁ σ y₁) : DifferentialHeightData) ≤ ∑ h_arg_14188 : complex_scalar_tuple_condition → A₁, (1 : ℝ) :=
          sum_le_sum fun y _ => integral_bound_le_one _
      _ = card (complex_scalar_tuple_condition → A₁) := by simp
      _ ≤ 2 ^ (card complex_scalar_tuple_condition * m') := by
          rw [card_function_space, mul_comm, pow_mul]; exact_mod_cast Nat.pow_le_pow_left hA _
  have E₂' := (finite_family_count_condition.witt_filtration_finset_prod fun t => finite_family_count_comp E₂ fun x : (Z × ThetaTransformationLaw × ThetaTransformationLaw) × (complex_scalar_tuple_condition → A₁) => (ρ x.1 t, x.2 t)).combine_projector_height_bounds
    (fun _ y₁ => algebraic_independent_of_adjoin_eq_top (local_sum_add_base_le_bound n₁ σ y₁)) (fun q y₁ => (q, y₁))
    (fun _ y₁ => by unfold algebraic_independent_of_adjoin_eq_top; split_ifs; exacts [by exact_mod_cast LieSupportProjector.power_series_condition_map (1 : ℤ), LieSupportProjector.exists_bounded_local_ideal_expansion]) hn
  have R₂ := E₂'.rw (h := h) (c := c) hF₂ (by nlinarith) hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  simp only [local_sum_add_base_le_bound, ← mul_assoc, indicator_mul_indicator, and_comm]

end
end Ari_102.PolynomialEliminationData.SiegelGeneratorStep

module

public import P.FlatTensorRepresentation_M30288
import P.AlgebraicIndependentOfAdjoinEqTop_M67777
import P.RenamingSymm_M08489

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.WeightedPrimeFamily
open ThetaRelationMatrices

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset indexed_three_by_three_matrix} {E : ι → Finset ℝ}

variable (U I E) in
structure CofinalNamesAndLevels : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace CofinalNamesAndLevels
variable (ex : CofinalNamesAndLevels U I E)
include ex

theorem differential_height_data_of_coordinates_2 {x : configuration_space indexed_three_by_three_matrix} (hx : x.ProjectiveKobayashiChain) : ∀ᶠ a in (U : Filter ι), Local_1 (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := exists_configuration_levels hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, coefficient_order_condition.finite_left_continuous_filtration_mono_1 hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain) :
    ∀ᶠ a in (U : Filter ι), s.theta_value_entry_nonvanishing (Local_1 (I a) (E a)) :=
  (eventually_all.2 fun i => ex.differential_height_data_of_coordinates_2 (hs.1 i)).mono fun _ h => ⟨h, hs.2⟩

theorem rename {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : admissible_permutation g) : ∀ᶠ a in (U : Filter ι), Renaming g (I a) :=
  hg.elim fun I₀ h => (ex.names I₀).mono fun _ => coefficient_order_condition.renaming_mono h

end CofinalNamesAndLevels

def ScaleStepHypotheses (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (f J : prime_measure_space_type indexed_three_by_three_matrix) (ℓ : ℕ) : Prop :=
  IntegralMatrixBounds I E f J ℓ ∧ normalized_gap_basis_additivity I E f ∧ tensor_representation_integral_matrix_condition I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {J : prime_measure_space_type indexed_three_by_three_matrix} {ℓ : ℕ}

namespace ScaleStepHypotheses
variable {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {f : prime_measure_space_type indexed_three_by_three_matrix} (h : ScaleStepHypotheses I E f J ℓ) {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
  (hs : s.theta_value_entry_nonvanishing (Local_1 I E))
include h hs

theorem bound_of_disjoint_prime_supports {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  have map_of_equiv_add_smul : ThetaRelationEmbedding (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun j => s.x (c j)) fun j => s.β (c j)) s (Equiv.refl ρ) c :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hc i j).symm, fun _ => rfl, fun _ => rfl⟩
  exact (h.2.2 _ _ fun j => hs.1 (c j)).ge.trans (map_of_equiv_add_smul.le h.1.mono (normalized_gap_basis_of_forall (fun _ => hs.1 _) _) hs)

theorem presentation_support_restriction {t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (ht : t.theta_value_entry_nonvanishing (Local_1 I E)) {c : ℝ} (e : f (t.pol_100 s) = f (s.pol_100 s) + c) :
    f t = f s + c := by
  have e₁ : f (t.pol_100 s) = f t + f s := h.2.1 t s ht hs
  have e₂ : f (s.pol_100 s) = f s + f s := h.2.1 s s hs hs
  linarith

end ScaleStepHypotheses

def ultrafilter_matrix_limit (U : Ultrafilter ι) (f : ι → prime_measure_space_type indexed_three_by_three_matrix) : prime_measure_space_type indexed_three_by_three_matrix := fun s => exists_pointwise_ultrafilter_limit U fun a => f a s

variable {f : ι → prime_measure_space_type indexed_three_by_three_matrix} (h : ∀ᶠ a in (U : Filter ι), ScaleStepHypotheses (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_local_matrix_entry {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : ∀ᶠ a in (U : Filter ι), s.theta_value_entry_nonvanishing (Local_1 (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (ultrafilter_matrix_limit U f s)) := by
  obtain ⟨_, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto_ultrafilter_of_bounded_1 U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha wed_100
  exact abs_le_max_abs_abs (ha.bound_of_disjoint_prime_supports wed_100 hc) (ha.1.le s wed_100)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem ultralimit_add_constant {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.theta_value_entry_nonvanishing (Local_1 (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : ultrafilter_matrix_limit U f t = ultrafilter_matrix_limit U f s + c :=
  filter_value_eq_of_corner_bounds (((tendsto_local_matrix_entry h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem eventual_gap_basis_comparison {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.theta_value_entry_nonvanishing (Local_1 (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.theta_value_entry_nonvanishing (Local_1 (I a) (E a))) (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) :
    ultrafilter_matrix_limit U f s ≤ ultrafilter_matrix_limit U f t :=
  le_of_tendsto_of_tendsto (tendsto_local_matrix_entry h hs) (tendsto_local_matrix_entry h ht) e

variable (ex : CofinalNamesAndLevels U I E)
include ex

theorem prime_matrix_radial_contraction : EquivariantRadialContraction configuration_space.ProjectiveKobayashiChain (ultrafilter_matrix_limit U f) where
  add s s' hs hs' := by
    refine filter_value_eq_of_corner_bounds (((tendsto_local_matrix_entry h (ex.valid hs)).add (tendsto_local_matrix_entry h (ex.valid hs'))).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha wed_100 hv'
    exact (ha.2.1 s s' wed_100 hv').symm
  diag x β hx := by
    refine filter_value_eq_of_corner_bounds (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, ex.valid (normalized_gap_basis_of_forall hx β)] with a ha wed_100
    exact (ha.2.2 x β wed_100.1).symm
  mono s s' p p' q hs hs' e e' wed_100 hq := by
    refine eventual_gap_basis_comparison h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ e e' wed_100 hq
  exi_200 s u s' hs hs' hu := by
    refine eventual_gap_basis_comparison h (ex.valid (normalized_gap_basis_sum_1 hs hs')) (ex.valid hu) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hu] with a ha h₁ h₂ h₃
    exact ha.1.exi_200 s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (ultralimit_add_constant h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha wed_100 exists_polynomial_lift_with_support
    exact ha.presentation_support_restriction (t := s.transform_theta_relations (configuration_space.move g)) wed_100 ⟨fun i => locality_of_renaming (wed_100.1 i) exists_polynomial_lift_with_support, wed_100.2⟩
      ((ha.1.move s s g wed_100 wed_100 exists_polynomial_lift_with_support).trans (add_zero _).symm)
  context s I₁ I₂ x' hs on hx' finset_condition_4 hd := by
    refine (ultralimit_add_constant h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.differential_height_data_of_coordinates_2 hx', ex.names I₁, ex.names I₂] with a ha wed_100 loc h₁ h₂
    exact ha.presentation_support_restriction (t := s.transform_theta_relations fun x => x.add x') wed_100 ⟨fun i => local_add (wed_100.1 i) loc, wed_100.2⟩
      ((ha.1.context s s I₁ I₂ x' wed_100 wed_100 on loc finset_condition_4 hd h₁ h₂).trans (add_zero _).symm)
  raise s c hs := by
    refine ultralimit_add_constant h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha wed_100
    exact ha.presentation_support_restriction (t := s.reweight_theta_relations fun i => s.β i + c) wed_100 wed_100 (ha.1.raise s s c wed_100 wed_100)

theorem prime_matrix_invariant [DecidableEq κ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {i : κ} (hs : s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain)
    (hi : (s.invariant_of_normalized_gap_basis i ℓ 1).theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain) : ultrafilter_matrix_limit U f (s.invariant_of_normalized_gap_basis i ℓ 1) = ultrafilter_matrix_limit U f s := by
  refine (ultralimit_add_constant h (ex.valid hs) ?_).trans (add_zero _)
  filter_upwards [h, ex.valid hs, ex.valid hi] with a ha h₁ h₂
  exact (ha.1.prime s i h₁ h₂).trans (add_zero _).symm

theorem prime_matrix_le_bound {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain) : ultrafilter_matrix_limit U f s ≤ J s := by
  refine le_of_tendsto (tendsto_local_matrix_entry h (ex.valid hs)) ?_
  filter_upwards [h, ex.valid hs] with a ha wed_100
  exact ha.1.le s wed_100

omit h in
theorem prime_scale_comparison_of_eventual_mem {P : ι → Finset ℕ} (finite_place_sum_bound : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → prime_measure_space_type indexed_three_by_three_matrix} (exp_bound_of_based_comparison : ∀ a, ∀ ℓ ∈ P a, ScaleStepHypotheses (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, prime_matrix_family_condition (I a) (E a) J (P a) (Δ a)) :
    PrimeFamilyCompatibility configuration_space.ProjectiveKobayashiChain J fun ℓ => ultrafilter_matrix_limit U fun a => Δ a ℓ :=
  have h : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ScaleStepHypotheses (I a) (E a) (Δ a ℓ) J ℓ :=
    fun hℓ => (finite_place_sum_bound _ hℓ).mono fun a => exp_bound_of_based_comparison a _
  { exists_bihomogeneous_coordinates := fun _ hℓ => prime_matrix_radial_contraction (h hℓ) ex
    prime := fun _ hℓ _ _ _ _ _ _ _ _ hs hi => prime_matrix_invariant (h hℓ) ex hs hi
    le := fun _ hℓ _ _ _ _ _ _ hs => prime_matrix_le_bound (h hℓ) ex hs
    star := fun s hs P₀ hP ε hε => by
      have lim : Tendsto (fun a => ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s)) U
          (𝓝 (∑ ℓ ∈ P₀, Real.log ℓ * (J s - ultrafilter_matrix_limit U (fun a => Δ a ℓ) s))) :=
        tendsto_finsetSum _ fun ℓ hℓ => ((tendsto_local_matrix_entry (h (hP ℓ hℓ)) (ex.valid hs)).const_sub _).const_mul _
      have sub : ∀ᶠ a in (U : Filter ι), ∀ ℓ ∈ P₀, ℓ ∈ P a :=
        (eventually_all_finset P₀).2 fun ℓ hℓ => finite_place_sum_bound ℓ (hP ℓ hℓ)
      obtain ⟨a, mab_100, wed_100, hsub⟩ :=
        ((lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and ((ex.valid hs).and sub)).exists
      obtain ⟨sh, w, share, exists_bounded_multiplicities, submodule_dimension_bound_of_span⟩ := star a s wed_100 (ε / 2) (half_pos hε)
      have more : ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s) ≤ ∑ ℓ ∈ P a, Real.log ℓ * (J s - Δ a ℓ s) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
          mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((exp_bound_of_based_comparison a ℓ hℓ).1.le s wed_100))
      exact ⟨sh, w, share, exists_bounded_multiplicities, by linarith⟩ }

end Ari_102.FiniteConfigurations.WeightedPrimeFamily

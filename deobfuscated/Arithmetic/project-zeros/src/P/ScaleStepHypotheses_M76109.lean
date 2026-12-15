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
    ∀ᶠ a in (U : Filter ι), s.theta_value_entry_nonvanishing (Local_1 (I a) (E a)) := by
  filter_upwards [eventually_all.2 fun i => ex.differential_height_data_of_coordinates_2 (hs.1 i)] with a ha using ⟨ha, hs.2⟩

theorem rename {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : admissible_permutation g) :
    ∀ᶠ a in (U : Filter ι), Renaming g (I a) := by
  obtain ⟨I₀, hI⟩ := hg
  filter_upwards [ex.names I₀] with a ha using coefficient_order_condition.renaming_mono hI ha

end CofinalNamesAndLevels

def ScaleStepHypotheses (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (f J : prime_measure_space_type indexed_three_by_three_matrix) (ℓ : ℕ) : Prop :=
  IntegralMatrixBounds I E f J ℓ ∧ normalized_gap_basis_additivity I E f ∧ tensor_representation_integral_matrix_condition I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {J : prime_measure_space_type indexed_three_by_three_matrix} {ℓ : ℕ}

namespace ScaleStepHypotheses
variable {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {f : prime_measure_space_type indexed_three_by_three_matrix} (h : ScaleStepHypotheses I E f J ℓ) {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
  (hs : s.theta_value_entry_nonvanishing (Local_1 I E))
include h hs

theorem bound_of_disjoint_prime_supports {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) :
    ∑ j, s.β (c j) ≤ f s := by
  have hd : ∀ j, Local_1 I E (s.x (c j)) := fun j => hs.1 (c j)
  rw [← h.2.2 (fun j => s.x (c j)) (fun j => s.β (c j)) hd]
  refine ThetaRelationEmbedding.le h.1.mono (normalized_gap_basis_of_forall hd _) hs (e := Equiv.refl ρ) ⟨fun j i => ?_, fun _ => rfl,
    fun _ => rfl⟩
  simp [DerivationEmbeddingInvariance.exists_rational_shift_diagonal, Matrix.one_apply, hc]

theorem presentation_support_restriction {t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (ht : t.theta_value_entry_nonvanishing (Local_1 I E)) {c : ℝ}
    (e : f (t.pol_100 s) = f (s.pol_100 s) + c) : f t = f s + c := by
  have h₁ := h.2.1 t s ht hs
  have h₂ := h.2.1 s s hs hs
  linarith

end ScaleStepHypotheses

def ultrafilter_matrix_limit (U : Ultrafilter ι) (f : ι → prime_measure_space_type indexed_three_by_three_matrix) : prime_measure_space_type indexed_three_by_three_matrix := fun s => exists_pointwise_ultrafilter_limit U fun a => f a s

variable {f : ι → prime_measure_space_type indexed_three_by_three_matrix} (h : ∀ᶠ a in (U : Filter ι), ScaleStepHypotheses (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_local_matrix_entry {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
    (hs : ∀ᶠ a in (U : Filter ι), s.theta_value_entry_nonvanishing (Local_1 (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (ultrafilter_matrix_limit U f s)) := by
  obtain ⟨a₀, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto_ultrafilter_of_bounded_1 U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hsa
  exact abs_le_max_abs_abs (ha.bound_of_disjoint_prime_supports hsa hc) (ha.1.le s hsa)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem ultralimit_add_constant {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.theta_value_entry_nonvanishing (Local_1 (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : ultrafilter_matrix_limit U f t = ultrafilter_matrix_limit U f s + c :=
  filter_value_eq_of_corner_bounds (((tendsto_local_matrix_entry h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem eventual_gap_basis_comparison {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.theta_value_entry_nonvanishing (Local_1 (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.theta_value_entry_nonvanishing (Local_1 (I a) (E a)))
    (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) : ultrafilter_matrix_limit U f s ≤ ultrafilter_matrix_limit U f t :=
  le_of_tendsto_of_tendsto (tendsto_local_matrix_entry h hs) (tendsto_local_matrix_entry h ht) e

variable (ex : CofinalNamesAndLevels U I E)
include ex

theorem prime_matrix_radial_contraction : EquivariantRadialContraction configuration_space.ProjectiveKobayashiChain (ultrafilter_matrix_limit U f) where
  add s s' hs hs' := by
    have v := ex.valid hs
    have v' := ex.valid hs'
    refine filter_value_eq_of_corner_bounds (((tendsto_local_matrix_entry h v).add (tendsto_local_matrix_entry h v')).congr' ?_)
    filter_upwards [h, v, v'] with a ha h₁ h₂ using (ha.2.1 s s' h₁ h₂).symm
  diag x β hx := by
    refine filter_value_eq_of_corner_bounds (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, eventually_all.2 fun j => ex.differential_height_data_of_coordinates_2 (hx j)] with a ha hl
    exact (ha.2.2 x β hl).symm
  mono s s' p p' q hs hs' hp hp' wed_100 hq := by
    refine eventual_gap_basis_comparison h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ hp hp' wed_100 hq
  exi_200 s u s' hs hs' hb := by
    refine eventual_gap_basis_comparison h (ex.valid (normalized_gap_basis_sum_1 hs hs')) (ex.valid hb) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hb] with a ha h₁ h₂ h₃
    exact ha.1.exi_200 s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (ultralimit_add_constant h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha h₁ hr
    refine ha.presentation_support_restriction h₁ (t := s.transform_theta_relations (configuration_space.move g)) ⟨fun i => locality_of_renaming (h₁.1 i) hr, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.move s s g h₁ h₁ hr
  context s I₁ I₂ x' hs hI hx' h_mem_1888 hd := by
    refine (ultralimit_add_constant h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.differential_height_data_of_coordinates_2 hx', ex.names I₁, ex.names I₂] with a ha h₁ hl e₁ e₂
    refine ha.presentation_support_restriction h₁ (t := s.transform_theta_relations fun x => x.add x')
      ⟨fun i => local_add (h₁.1 i) hl, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.context s s I₁ I₂ x' h₁ h₁ hI hl h_mem_1888 hd e₁ e₂
  raise s c hs := by
    refine ultralimit_add_constant h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha h₁
    exact ha.presentation_support_restriction h₁ (t := s.reweight_theta_relations fun i => s.β i + c) h₁ (ha.1.raise s s c h₁ h₁)

omit h in
theorem prime_scale_comparison_of_eventual_mem {P : ι → Finset ℕ}
    (finite_place_sum_bound : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → prime_measure_space_type indexed_three_by_three_matrix} (exp_bound_of_based_comparison : ∀ a, ∀ ℓ ∈ P a, ScaleStepHypotheses (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, prime_matrix_family_condition (I a) (E a) J (P a) (Δ a)) :
    PrimeFamilyCompatibility configuration_space.ProjectiveKobayashiChain J fun ℓ => ultrafilter_matrix_limit U fun a => Δ a ℓ := by
  have hst (ℓ : ℕ) (hℓ : ℓ.Prime) : ∀ᶠ a in (U : Filter ι), ScaleStepHypotheses (I a) (E a) (Δ a ℓ) J ℓ :=
    (finite_place_sum_bound ℓ hℓ).mono fun a ha => exp_bound_of_based_comparison a ℓ ha
  refine ⟨fun ℓ hℓ => prime_matrix_radial_contraction (hst ℓ hℓ) ex, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, ?_⟩
  · intro _ _ _ _ _ _ s i hs hs'
    refine (ultralimit_add_constant (hst ℓ hℓ) (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [hst ℓ hℓ, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    rw [add_zero]
    exact ha.1.prime s i h₁ h₂
  · intro _ _ _ _ _ s hs
    refine le_of_tendsto (tendsto_local_matrix_entry (hst ℓ hℓ) (ex.valid hs)) ?_
    filter_upwards [hst ℓ hℓ, ex.valid hs] with a ha h₁ using ha.1.le s h₁
  · intro _ _ _ _ _ s hs P₀ hP₀ ε hε
    beta_reduce
    have T := tendsto_finsetSum P₀ fun ℓ hℓ =>
      ((tendsto_local_matrix_entry (hst ℓ (hP₀ ℓ hℓ)) (ex.valid hs)).const_sub (J s)).const_mul (Real.log ℓ)
    obtain ⟨a, hlt, hsub, h₁⟩ := ((T.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and
      (((eventually_all_finset P₀).2 fun ℓ hℓ => finite_place_sum_bound ℓ (hP₀ ℓ hℓ)).and (ex.valid hs))).exists
    obtain ⟨sh, w, h_loc_20222, hw, hle⟩ := star a s h₁ (ε / 2) (half_pos hε)
    refine ⟨sh, w, h_loc_20222, hw, ?_⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((exp_bound_of_based_comparison a ℓ hℓ).1.le s h₁))
    linarith

end Ari_102.FiniteConfigurations.WeightedPrimeFamily

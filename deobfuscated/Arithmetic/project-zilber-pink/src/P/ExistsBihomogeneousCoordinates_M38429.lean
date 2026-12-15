module

public import P.ConfigurationMeasureData_M64361
import P.ExistsGroupFactorization_M00243

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.FiniteMatrixIndex
open configuration_space
set_option linter.unusedSectionVars false

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : DerivationEmbeddingInvariance N ρ κ) : DerivationEmbeddingInvariance N ρ κ := s.transform_theta_relations (lift ϱ I)

theorem balanced_indices_up (ϱ : ℝ) (s : DerivationEmbeddingInvariance N ρ κ) (u : Matrix ρ κ' ℤ) (s' : DerivationEmbeddingInvariance N ρ' κ') :
    up ϱ I (s.bal_100 u s') = (up ϱ I s).bal_100 u (up ϱ I s') := by
  exact congrArg (DerivationEmbeddingInvariance.mk _ · _) (funext fun i => by cases i <;> rfl)
theorem lift_preserves_trace_bound (ϱ : ℝ) (x x' : configuration_space N) (ϑ : ℝ) :
    up ϱ I (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = DerivationEmbeddingInvariance.exi_114 (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  exact congrArg (DerivationEmbeddingInvariance.mk _ · _) (funext fun b => by cases b <;> rfl)
theorem power_series_evaluation_condition_mono {s : DerivationEmbeddingInvariance N ρ κ} (h : s.power_series_evaluation_condition I) (le : I ⊆ I') : s.power_series_evaluation_condition I' :=
  fun i => (h i).finite_left_continuous_filtration_mono le
theorem evaluation_condition_balanced_indices {s : DerivationEmbeddingInvariance N ρ κ} {s' : DerivationEmbeddingInvariance N ρ' κ'} (h : s.power_series_evaluation_condition I) (h' : s'.power_series_evaluation_condition I)
    (u : Matrix ρ κ' ℤ) :
    (s.bal_100 u s').power_series_evaluation_condition I := by
  rintro (i | i)
  exacts [h i, h' i]
theorem kernel_evaluation_conditions {x x' : configuration_space N} (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) (ϑ : ℝ) :
    (DerivationEmbeddingInvariance.exi_114 x x' ϑ).power_series_evaluation_condition I := by
  rintro (_ | _)
  exacts [h, h']
theorem normalized_gap_basis_of_mem {Q : configuration_space N → Prop} {x x' : configuration_space N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (DerivationEmbeddingInvariance.exi_114 x x' ϑ).theta_value_entry_nonvanishing Q :=
  ⟨by rintro (_ | _); exacts [h, h'], fun _ => ⟨false, fun _ => rfl⟩⟩
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : DerivationEmbeddingInvariance N ρ κ} {s' : DerivationEmbeddingInvariance N ρ' κ'}

theorem polynomial_subalgebra_restriction (hs : s.theta_value_entry_nonvanishing EventualResidueModel) : ∃ I, s.power_series_evaluation_condition I :=
  configuration_space.exists_common_number_field_extension s.x hs.1
theorem exists_common_evaluation_domain (hs : s.theta_value_entry_nonvanishing EventualResidueModel) (hs' : s'.theta_value_entry_nonvanishing EventualResidueModel) : ∃ I, s.power_series_evaluation_condition I ∧ s'.power_series_evaluation_condition I := by
  obtain ⟨I, h⟩ := polynomial_subalgebra_restriction hs
  obtain ⟨J, h'⟩ := polynomial_subalgebra_restriction hs'
  exact ⟨I ∪ J, power_series_evaluation_condition_mono h Finset.subset_union_left, power_series_evaluation_condition_mono h' Finset.subset_union_right⟩
theorem eventually_linear_independent_fields (hs : s.theta_value_entry_nonvanishing EventualResidueModel) (on : s.power_series_evaluation_condition I) :
    ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain :=
  (Filter.eventually_all.2 fun i => (on i).eventually_lift_projective_chain).mono fun _ h => ⟨h, hs.2⟩
variable {f f' : prime_measure_space_type N}

theorem eventually_radial_contraction_eq (hf : EquivariantRadialContraction configuration_space.ProjectiveKobayashiChain f) (hs : s.theta_value_entry_nonvanishing EventualResidueModel) (on : s.power_series_evaluation_condition I)
    {x' : configuration_space N} (finset_condition_4 : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.transform_theta_relations fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [eventually_linear_independent_fields hs on, finset_condition_4.eventually_lift_projective_chain, eventually_ge_atTop 0]
    with ϱ wed_100 hc h_loc_1054
  exact (congrArg (fun x => f (DerivationEmbeddingInvariance.mk s.v x s.β)) (funext fun i => lift_add_union (on i) finset_condition_4 hd h_loc_1054)).trans
    (hf.context (up ϱ I s) I I' (x'.lift ϱ I') wed_100 (fun i => (on i).lift h_loc_1054) hc (finset_condition_4.lift h_loc_1054) hd)

private theorem eventually_up_union_eq (hf : EquivariantRadialContraction configuration_space.ProjectiveKobayashiChain f) (hs : s.theta_value_entry_nonvanishing EventualResidueModel) (on : s.power_series_evaluation_condition I)
    (J : Finset N) : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ J) s) = f (up ϱ I s) := by
  have h := eventually_radial_contraction_eq hf hs on (empty_configuration_filtration (I := J \ I)) Finset.disjoint_sdiff
  cases s
  simpa [DerivationEmbeddingInvariance.transform_theta_relations, add_zero_and_zero_add] using h
theorem eventually_up_eq (hf : EquivariantRadialContraction configuration_space.ProjectiveKobayashiChain f) (hs : s.theta_value_entry_nonvanishing EventualResidueModel) (on : s.power_series_evaluation_condition I)
    (finset_condition_4 : s.power_series_evaluation_condition I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  filter_upwards [eventually_up_union_eq hf hs on I', eventually_up_union_eq hf hs finset_condition_4 I] with ϱ h h'
  rw [Finset.union_comm] at h'
  exact h.symm.trans h'
structure ThetaResidueConvergence (l : Filter ℝ) (f f' : prime_measure_space_type N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : DerivationEmbeddingInvariance N ρ κ} {I : Finset N},
    s.theta_value_entry_nonvanishing EventualResidueModel → s.power_series_evaluation_condition I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def prime_filter_transform (l : Filter ℝ) (f : prime_measure_space_type N) : prime_measure_space_type N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.power_series_evaluation_condition) s)

variable {l : Filter ℝ}

theorem tendsto_power_series_lift (hl : l ≤ atTop) (hf : EquivariantRadialContraction configuration_space.ProjectiveKobayashiChain f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : DerivationEmbeddingInvariance N ρ κ} {I : Finset N},
      s.theta_value_entry_nonvanishing EventualResidueModel → s.power_series_evaluation_condition I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) :
    ThetaResidueConvergence l f (prime_filter_transform l f) := by
  refine ⟨fun hs on => ?_⟩
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hε := Classical.epsilon_spec ⟨_, on⟩
  obtain ⟨a, ha⟩ := conv hs hε
  unfold prime_filter_transform
  rw [ha.limUnder_eq]
  exact ha.congr' ((eventually_up_eq hf hs hε on).filter_mono hl)
namespace ThetaResidueConvergence
variable [l.NeBot] (lim : ThetaResidueConvergence l f f') (hl : l ≤ atTop)
include lim hl

private theorem limit_eq_of_eventually_eq (hs : s.theta_value_entry_nonvanishing EventualResidueModel) (on : s.power_series_evaluation_condition I) {g : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto g l (𝓝 a)) (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = g ϱ) : f' s = a :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (h.filter_mono hl)) hg

theorem eq (hs : s.theta_value_entry_nonvanishing EventualResidueModel) (hs' : s'.theta_value_entry_nonvanishing EventualResidueModel) (on : s.power_series_evaluation_condition I) (finset_condition_4 : s'.power_series_evaluation_condition I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  lim.limit_eq_of_eventually_eq hl hs on (lim.tendsto hs' finset_condition_4) h
theorem le (hs : s.theta_value_entry_nonvanishing EventualResidueModel) (hs' : s'.theta_value_entry_nonvanishing EventualResidueModel) (on : s.power_series_evaluation_condition I) (finset_condition_4 : s'.power_series_evaluation_condition I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' finset_condition_4) (h.filter_mono hl)
theorem move (hf : EquivariantRadialContraction configuration_space.ProjectiveKobayashiChain f) (s : DerivationEmbeddingInvariance N ρ κ) (g : Equiv.Perm (local_residue_space N))
    (hs : s.theta_value_entry_nonvanishing EventualResidueModel)
    (hg : admissible_permutation g) : f' (s.transform_theta_relations (configuration_space.move g)) = f' s := by
  obtain ⟨J, blo_104⟩ := hg
  obtain ⟨I, hI⟩ := polynomial_subalgebra_restriction hs
  have hK : Renaming g (I ∪ J) := blo_104.mono Finset.subset_union_right
  have on : s.power_series_evaluation_condition (I ∪ J) := power_series_evaluation_condition_mono hI Finset.subset_union_left
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨J, blo_104⟩, hs.2⟩ hs
    (fun i => (on i).move hK.move_prefix_image.1 hK.move_prefix_image.2) on ?_
  filter_upwards [eventually_linear_independent_fields hs on] with ϱ wed_100
  exact (congrArg (fun x => f (DerivationEmbeddingInvariance.mk s.v x s.β))
    (funext fun i => (lift_move_eq_move_lift hK ϱ (s.x i)).symm)).trans
    (hf.move _ g wed_100 ⟨_, hK⟩)
theorem exists_bihomogeneous_coordinates (hf : EquivariantRadialContraction configuration_space.ProjectiveKobayashiChain f) : EquivariantRadialContraction EventualResidueModel f' := by
  refine ⟨fun s s' hs hs' => ?_, fun x β hx => ?_, fun s s' p p' q hs hs' hpp hpp' wed_100 hq => ?_,
    fun s u s' hs hs' hb => ?_, fun s g hs hg => lim.move hl hf s g hs hg,
    fun s I I' x' hs on _ finset_condition_4 hd => ?_, fun s c hs => ?_⟩
  · obtain ⟨I, on, finset_condition_4⟩ := exists_common_evaluation_domain hs hs'
    refine lim.limit_eq_of_eventually_eq hl (hs.pol_100 hs') (evaluation_condition_balanced_indices on finset_condition_4 0)
      ((lim.tendsto hs on).add (lim.tendsto hs' finset_condition_4)) ?_
    filter_upwards [eventually_linear_independent_fields hs on, eventually_linear_independent_fields hs' finset_condition_4] with ϱ wed_100 hv'
    rw [DerivationEmbeddingInvariance.pol_100, balanced_indices_up]
    exact hf.add _ _ wed_100 hv'
  · have hs := DerivationEmbeddingInvariance.normalized_gap_basis_of_forall hx β
    obtain ⟨I, on⟩ := polynomial_subalgebra_restriction hs
    refine lim.limit_eq_of_eventually_eq hl hs on tendsto_const_nhds ?_
    filter_upwards [eventually_linear_independent_fields hs on] with ϱ wed_100
    exact hf.diag (fun j => (x j).lift ϱ I) β wed_100.1
  · obtain ⟨I, on, finset_condition_4⟩ := exists_common_evaluation_domain hs hs'
    refine lim.le hl hs' hs finset_condition_4 on ?_
    filter_upwards [eventually_linear_independent_fields hs on, eventually_linear_independent_fields hs' finset_condition_4] with ϱ h₁ h₂
    exact hf.mono _ _ p p' q h₁ h₂ hpp hpp' wed_100 fun i i' hi =>
      ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  · obtain ⟨I, on, finset_condition_4⟩ := exists_common_evaluation_domain hs hs'
    refine lim.le hl (hs.pol_100 hs') hb (evaluation_condition_balanced_indices on finset_condition_4 0) (evaluation_condition_balanced_indices on finset_condition_4 u) ?_
    filter_upwards [eventually_linear_independent_fields hs on, eventually_linear_independent_fields hs' finset_condition_4,
      eventually_linear_independent_fields hb (evaluation_condition_balanced_indices on finset_condition_4 u)] with ϱ h₁ h₂ h₃
    simp only [DerivationEmbeddingInvariance.pol_100, balanced_indices_up] at *
    exact hf.exi_200 _ u _ h₁ h₂ h₃
  · exact lim.eq hl ⟨fun i => ⟨_, (on i).add finset_condition_4 hd⟩, hs.2⟩ hs (fun i => (on i).add finset_condition_4 hd) on
      (eventually_radial_contraction_eq hf hs on finset_condition_4 hd)
  · obtain ⟨I, on⟩ := polynomial_subalgebra_restriction hs
    refine lim.limit_eq_of_eventually_eq hl (s := s.reweight_theta_relations fun i => s.β i + c) hs on
      ((lim.tendsto hs on).add_const _) ?_
    filter_upwards [eventually_linear_independent_fields hs on] with ϱ wed_100
    exact hf.raise _ c wed_100
theorem invariant_of_normalized_gap_basis [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : DerivationEmbeddingInvariance N ρ κ, s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain → (s.invariant_of_normalized_gap_basis i q c).theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain →
      f (s.invariant_of_normalized_gap_basis i q c) = f s)
    (hs : s.theta_value_entry_nonvanishing EventualResidueModel) (hs' : (s.invariant_of_normalized_gap_basis i q c).theta_value_entry_nonvanishing EventualResidueModel) : f' (s.invariant_of_normalized_gap_basis i q c) = f' s := by
  obtain ⟨I, on⟩ := polynomial_subalgebra_restriction hs
  refine lim.eq hl hs' hs on on ?_
  filter_upwards [eventually_linear_independent_fields hs on, eventually_linear_independent_fields hs' on] with ϱ wed_100 hv'
  exact hf _ wed_100 hv'
theorem prime_family_compatible_of_local {Δ Δ' : ℕ → prime_measure_space_type N} (h : PrimeFamilyCompatibility configuration_space.ProjectiveKobayashiChain f Δ)
    (h_loc_2482 : ∀ ℓ : ℕ, ℓ.Prime → ThetaResidueConvergence l (Δ ℓ) (Δ' ℓ)) : PrimeFamilyCompatibility EventualResidueModel f' Δ' := by
  refine ⟨fun ℓ hℓ => (h_loc_2482 ℓ hℓ).exists_bihomogeneous_coordinates hl (h.exists_bihomogeneous_coordinates ℓ hℓ), ?_, ?_, ?_⟩
  · intro ℓ hℓ ρ κ _ _ _ _ s i hs hs'
    exact (h_loc_2482 ℓ hℓ).invariant_of_normalized_gap_basis hl (fun s hs hs' => h.prime ℓ hℓ s i hs hs') hs hs'
  · intro ℓ hℓ ρ κ _ _ _ s hs
    obtain ⟨I, on⟩ := polynomial_subalgebra_restriction hs
    refine le_of_tendsto_of_tendsto ((h_loc_2482 ℓ hℓ).tendsto hs on) (lim.tendsto hs on) ?_
    exact ((eventually_linear_independent_fields hs on).mono fun ϱ wed_100 => h.le ℓ hℓ _ wed_100).filter_mono hl
  intro ρ κ _ _ _ s hs P hP ε hε
  obtain ⟨I, on⟩ := polynomial_subalgebra_restriction hs
  obtain ⟨sh, h_loc_20222⟩ := (((eventually_linear_independent_fields hs on).filter_mono hl).mono fun ϱ wed_100 =>
    h.star _ wed_100 P hP ε hε).choice
  obtain ⟨w, hw⟩ := h_loc_20222.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hw := hw.filter_mono hU
  have hp := hw.mono fun _ h => h.2.1
  obtain ⟨W, -, hW⟩ := (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (U.map w)
      (hw.mono fun _ h j _ i _ =>
      ⟨h.2.1.nonneg j i, (Finset.single_le_sum (fun k _ => h.2.1.nonneg j k)
        (Finset.mem_univ i)).trans_eq (h.2.1.row j)⟩)
  have e : ∀ j i, Tendsto (fun ϱ => w ϱ j i) U (𝓝 (W j i)) := fun j i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hW j) i
  have hc : Continuous fun w : ρ → κ → ℝ => int_real_matrix_pairing s.v w := by
    unfold int_real_matrix_pairing
    fun_prop
  refine ⟨fun i => ∑ j, W j i, W, fun β => ?_, ⟨fun j i => ge_of_tendsto (e j i)
      (hp.mono fun _ h => h.nonneg j i), fun j i wed_100 =>
      tendsto_nhds_unique_of_eventuallyEq (e j i) tendsto_const_nhds
        (hp.mono fun _ h => h.supp j i wed_100), fun j =>
      tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun i _ => e j i) tendsto_const_nhds
      (hp.mono fun _ h => h.row j), fun _ => rfl⟩,
    le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub
      ((h_loc_2482 ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _).mono_left hU)
      (((hc.tendsto W).comp hW).add_const ε) (hw.mono fun _ h => h.2.2)⟩
  exact le_of_tendsto_of_tendsto (((lim.tendsto hs on).mono_left hU).add
    (tendsto_finsetSum _ fun i _ => ((tendsto_finsetSum _ fun j _ => e j i).congr'
      (hp.mono fun _ h => h.col i)).mul_const _))
    ((lim.tendsto (s := s.reweight_theta_relations β) hs on).mono_left hU) (hw.mono fun _ h => h.1 β)
end ThetaResidueConvergence

end Ari_102.FiniteMatrixIndex

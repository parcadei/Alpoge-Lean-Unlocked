module

public import P.ExistsUniformTraceBound_M64137

@[expose] public section

open Filter Topology Set
noncomputable section
namespace Ari_102.GaussSumFactorizationData

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}

def mem_of_coordinate_extension (ρ κ : Type) : Set (ρ → κ → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1

omit [Fintype ρ] [Fintype κ] in
theorem is_compact_coordinate_extension : IsCompact (mem_of_coordinate_extension ρ κ) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem mem_integer_box_iff_1 (h : SupportedStochasticMatrix v sh w) : w ∈ mem_of_coordinate_extension ρ κ := fun j _ i _ =>
  ⟨h.nonneg j i, (Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)⟩

theorem continuous_matrix_pairing (v : Matrix ρ κ ℤ) : Continuous fun w : ρ → κ → ℝ => int_real_matrix_pairing v w := by
  unfold int_real_matrix_pairing
  fun_prop

theorem supported_stochastic_matrix_limit {I : Type*} {l : Filter I} [l.NeBot] {s : I → κ → ℝ} {u : I → ρ → κ → ℝ}
    (h : ∀ᶠ i in l, SupportedStochasticMatrix v (s i) (u i)) {w : ρ → κ → ℝ} (lim : Tendsto u l (𝓝 w)) :
    SupportedStochasticMatrix v (fun k => ∑ j, w j k) w ∧ ∀ k, Tendsto (fun i => s i k) l (𝓝 (∑ j, w j k)) := by
  have entry : ∀ j k, Tendsto (fun i => u i j k) l (𝓝 (w j k)) := fun j k =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim j) k
  refine ⟨⟨fun j k => ge_of_tendsto (entry j k) (h.mono fun i hi => hi.nonneg j k), fun j k wed_100 => ?_, fun j => ?_,
    fun _ => rfl⟩, fun k => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (entry j k) tendsto_const_nhds (h.mono fun i hi => hi.supp j k wed_100)
  · exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => entry j k) tendsto_const_nhds
      (h.mono fun i hi => hi.row j)
  · exact (tendsto_finsetSum _ fun j _ => entry j k).congr' (h.mono fun i hi => hi.col k)

theorem limit_comparison_of_error_tendsto_zero {I : Type*} {l : Filter I} [l.NeBot] {β₀ : κ → ℝ} {J : I → (κ → ℝ) → ℝ}
    {J' : (κ → ℝ) → ℝ} {d e : I → ℝ} {d' : ℝ} (blo_104 : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β)))
    (hd : Tendsto d l (𝓝 d')) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ SupportedStochasticMatrix v sh w ∧
      d i ≤ int_real_matrix_pairing v w + e i) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ SupportedStochasticMatrix v sh w ∧ d' ≤ int_real_matrix_pairing v w := by
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hu := hu.filter_mono hU
  obtain ⟨w, -, lim⟩ := is_compact_coordinate_extension.ultrafilter_le_nhds' (U.map u) (hu.mono fun i hi => mem_integer_box_iff_1 hi.2.1)
  obtain ⟨exists_bounded_multiplicities, share⟩ := supported_stochastic_matrix_limit (hu.mono fun i hi => hi.2.1) lim
  refine ⟨_, w, fun β => ?_, exists_bounded_multiplicities, ?_⟩
  · exact le_of_tendsto_of_tendsto
      (((blo_104 β₀).mono_left hU).add (tendsto_finsetSum _ fun k _ => (share k).mul_const _))
      ((blo_104 β).mono_left hU) (hu.mono fun i hi => hi.1 β)
  · have submodule_dimension_bound_of_span := (((continuous_matrix_pairing v).tendsto w).comp lim).add (he.mono_left hU)
    rw [add_zero] at submodule_dimension_bound_of_span
    exact le_of_tendsto_of_tendsto (hd.mono_left hU) submodule_dimension_bound_of_span (hu.mono fun i hi => hi.2.2)

end Ari_102.GaussSumFactorizationData

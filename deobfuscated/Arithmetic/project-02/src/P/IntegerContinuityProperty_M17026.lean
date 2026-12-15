import P.ModelLiftingPrinciples_M51216

open Set Topology unitInterval

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints

theorem integer_continuity_property : analytic_regularity_condition_1 := by
  intro P X Z _ _ _ π W τ hπ hW h_arg_4884 h_diff_7 h0
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨hw0, hw1, hpre, -⟩ := h_diff_7 p₀
  have h_loc_7408 : IsOpen {l : ℂ | (p₀, l) ∈ W} :=
    hW.preimage (continuous_const.prodMk continuous_id)
  have h_mem_1760 : IsPathConnected {l : ℂ | (p₀, l) ∈ W} :=
    h_loc_7408.isConnected_iff_isPathConnected.1 ⟨⟨0, hw0⟩, hpre⟩
  obtain ⟨γ, hγ⟩ := h_mem_1760.joinedIn 0 hw0 1 hw1
  obtain ⟨u, v, hu, -, h_arg_3408, h_loc_15973, huv⟩ := generalized_tube_lemma (s := {p₀}) isCompact_singleton
    (isCompact_range γ.continuous) hW (by
      rintro ⟨p, l⟩ ⟨hp, t, rfl⟩
      obtain rfl : p = p₀ := hp
      exact hγ t)
  have hmem : ∀ a : u, ∀ t : I, ((a : P), γ t) ∈ W := fun a t =>
    huv ⟨a.2, h_loc_15973 (mem_range_self t)⟩
  have hg : Continuous fun ta : I × u => ((ta.2 : P), γ ta.1) :=
    (continuous_subtype_val.comp continuous_snd).prodMk (γ.continuous.comp continuous_fst)
  let H : C(I × u, X) := ⟨fun ta => π (τ ((ta.2 : P), γ ta.1)),
    h_arg_4884.comp_continuous hg fun ta => hmem ta.2 ta.1⟩
  let f : C(u, Z) := ⟨fun a => τ ((a : P), 0), h0.comp continuous_subtype_val⟩
  have exists_common_kernel_vector : ∀ a, H (0, a) = π (f a) := fun a => by
    simp [H, f, γ.source]
  have hlift : (fun ta : I × u => τ ((ta.2 : P), γ ta.1)) = hπ.liftHomotopy H f exists_common_kernel_vector := by
    refine (hπ.eq_liftHomotopy_iff exists_common_kernel_vector _).2 ⟨fun a => ?_, rfl, fun a => by simp [f, γ.source]⟩
    exact (h_diff_7 a).2.2.2.comp_continuous γ.continuous fun t => hmem a t
  have hcont : Continuous fun a : u => τ ((a : P), 1) := by
    have := (hπ.liftHomotopy H f exists_common_kernel_vector).continuous.comp (continuous_const.prodMk continuous_id :
      Continuous fun a : u => ((1 : I), a))
    rw [← hlift] at this
    convert this using 1
    funext a
    simp [γ.target]
  exact (continuousOn_iff_continuous_domRestrict.2 hcont).continuousAt (hu.mem_nhds (h_arg_3408 rfl))

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints

import P.UniformHypersurfaceHypotheses_M11232
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154

set_option autoImplicit false
noncomputable section
open IntermediateField Set UniformBounds_1 MvPolynomial
open DynamicalSetting_1 (base_field)

namespace ProjectiveVarieties_1.K

theorem h_arg_7719.exists_prime_le_of_derivative_det_not_mem {F k E : Type} [Field F] [Field k] [Field E] [Algebra F k] [Algebra k E] [Algebra F E] [IsScalarTower F k E]
    (fg : extension_valuation_condition F k) {n : ℕ} {O : ValuationSubring E} {u : Fin n → E} {i : Fin n} (h : is_valuation_minimal k O u i) :
    ∃ (n' : ℕ) (u' : Fin n' → E) (i' : Fin n'), is_valuation_minimal F O u' i' := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  have tb := is_transcendence_basis_tower hs h.1
  let e := (Fintype.equivFin (s ⊕ Fin n)).symm
  refine ⟨_, _, e.symm (.inr i), tb.comp_equiv e, by simpa using h.2.1, fun P p0 v => ?_⟩
  let f : Fin (Fintype.card (s ⊕ Fin n)) → MvPolynomial (Fin n) k := fun j => (e j).elim (fun a => C a.1) X
  have ev : aeval (Sum.elim (algebraMap k E ∘ Subtype.val) u ∘ e) P = aeval u (bind₁ f (map (algebraMap F k) P)) := by
    rw [aeval_bind₁, aeval_map_algebraMap]
    refine congrArg (fun g => aeval g P) (_root_.funext fun j => ?_)
    simp only [f, Function.comp_apply]
    rcases e j with a | a <;> simp
  rw [ev]
  refine h.2.2 _ (fun z => p0 (algebraicIndependent_iff.1 (tb.comp_equiv e).1 P (by rw [ev, z, map_zero]))) fun m => v ?_
  obtain ⟨j, a, b⟩ := mem_vars_bind₁ _ _ m
  have : e j = .inr i := by
    simp only [f] at b
    revert b
    rcases e j with a | a <;> simp [eq_comm]
  rw [← this, Equiv.symm_apply_apply]
  exact vars_map _ _ a

theorem h_arg_7719.transcendence_under_algebraic_extension {F k : Type} [Field F] [Field k] [Algebra F k] (fg : extension_valuation_condition F k) :
    ∃ (d : ℕ) (t : Fin d → k), IsTranscendenceBasis F t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  exact ⟨_, _, hs.comp_equiv (Fintype.equivFin s).symm⟩

theorem field_valuation_of_elimination : UniformHypersurfaceHypotheses → repeated_integral_tuple_data_nonempty → point_family_bound → exists_lower_rank_derivation_estimates → NormalizedMomentBounds → Count_1 → absolute_value_valuation_compatibility_1 → absolute_value_valuation_compatibility → valuation_bound_condition → PolynomialEliminationData →
    absolute_value_extension_property_1 → subfield_valuation_condition_2 := by
  intro o chart_linear_comp_eq_transition zero_free_polydisc_iff_ring_bifiltration definable_of_prime_presentations map_mul_epsilon_eq co cs re bilinear_operation_bound differential_system_pairing matrix_reduction_of_auxiliary_bounds k E _ _ _ _ n
  induction n using Nat.strong_induction_on generalizing k with | _ n ih => ?_
  intro q z D y μ exists_valuation_comparison_family permuted_coordinate_valuation_gap _ l m x π fg al h_loc_21154 tm
  refine (chart_linear_comp_eq_transition k E n q z D y μ exists_valuation_comparison_family permuted_coordinate_valuation_gap l x al).elim id fun ⟨X, bu, h1, d0⟩ => False.elim ?_
  obtain ⟨r, η, c, ε, tendsto_inv_pow_at_top_zero, weighted_product_pos_and_bound, affine_lie_morphism_of_torsion_fixed⟩ := definable_of_prime_presentations k E n z D μ X exists_valuation_comparison_family bu d0 (zero_free_polydisc_iff_ring_bifiltration k E n z D μ X exists_valuation_comparison_family bu l m x π h_loc_21154 tm (h1 ▸ one_pos))
  obtain ⟨Ω, w, D', kl, h_loc_11233, ge, witt_linear_map⟩ := cs k E n r z D η exists_valuation_comparison_family affine_lie_morphism_of_torsion_fixed.ind affine_lie_morphism_of_torsion_fixed.closed
    (co k E n r z D η exists_valuation_comparison_family affine_lie_morphism_of_torsion_fixed.ind affine_lie_morphism_of_torsion_fixed.closed (map_mul_epsilon_eq k E n z D μ X exists_valuation_comparison_family bu r n η c ε z affine_lie_morphism_of_torsion_fixed))
  obtain ⟨m', π', p0, tm'⟩ := re k Ω E n r m z D w D' μ _ π exists_valuation_comparison_family witt_linear_map h_loc_21154 tm
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  let _ : Algebra base_field E := ((algebraMap k E).comp (algebraMap base_field k)).toAlgebra
  have : IsScalarTower base_field k E := .of_algebraMap_eq' rfl
  let _ : Algebra base_field Ω := ((algebraMap k Ω).comp (algebraMap base_field k)).toAlgebra
  have : IsScalarTower base_field k Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower base_field Ω E := .of_algebraMap_eq' rfl
  have le : ∀ S : Set E, adjoin k S ≤ (adjoin Ω S).restrictScalars k := fun S => adjoin_le_iff.2 (subset_adjoin Ω S)
  have h_loc_7335 : valuation_multiplicity_condition Ω y μ := ⟨top_unique fun a _ => le _ (permuted_coordinate_valuation_gap.1.ge trivial), permuted_coordinate_valuation_gap.2⟩
  have h_loc_18757 : Algebra.IsAlgebraic (adjoin Ω (range x)) E := ⟨fun a =>
    (al.isAlgebraic a).ringHom_of_comp_eq (IntermediateField.inclusion (le _)).toRingHom (RingHom.id E)
      (IntermediateField.inclusion_injective (le _)) rfl⟩
  have projective_realization_bound := extension_valuation_condition.trans fg h_loc_11233
  obtain ⟨s, t, hs⟩ := h_arg_7719.transcendence_under_algebraic_extension projective_realization_bound
  obtain ⟨M, M0, l', b, γ, hγ, H⟩ := differential_system_pairing Ω E _ r q _ w D' y μ projective_realization_bound hs witt_linear_map ge h_loc_7335
    (bilinear_operation_bound Ω E r q w D' y μ witt_linear_map h_loc_7335 l x h_loc_18757 (ih r weighted_product_pos_and_bound Ω q w D' y μ witt_linear_map h_loc_7335 l m' x π' projective_realization_bound h_loc_18757 p0 tm'))
  refine matrix_reduction_of_auxiliary_bounds k E n z D μ X exists_valuation_comparison_family bu r η c ε Ω w D' tendsto_inv_pow_at_top_zero affine_lie_morphism_of_torsion_fixed kl witt_linear_map ⟨M, M0, l', b, γ, hγ, fun s => (H s).imp fun G g =>
    ⟨g.1, g.2.1, fun O n u i hd => ?_⟩⟩
  obtain ⟨n', u', i', h⟩ := h_arg_7719.exists_prime_le_of_derivative_det_not_mem fg hd
  exact g.2.2 O n' u' i' h

end ProjectiveVarieties_1.K

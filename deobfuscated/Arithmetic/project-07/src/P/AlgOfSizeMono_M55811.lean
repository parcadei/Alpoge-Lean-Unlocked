module
public import P.RelationTermSubstitution_M51548

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality

private theorem alg_111 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  unfold Alg_102 Exceptional_1 at hx ⊢
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem number_field_extension_of_finite_generation (above : coordinate_condition_of_etale_substitution) (closure : number_field_extension_condition_137) (sizes : intermediate_field_degree_condition_27)
    (indep : arithmetic_extension_condition) (regular_level_log_bounds : section_values_algebraic_over_generators) (deriv : derivation_zero_on_generators_1) (h_arg_14123 : alg_of_size_map)
    (basis : intermediate_number_field_condition_4) (exists_chart_for_parameter_fiber : extension_tower_condition) (h_arg_13024 : Field.FieldWithFinitelyGeneratedSubfield.polynomial_system_condition_24) :
    intermediate_field_condition_of_lift := by
  intro dual lift etale G G' hL exists_bihomogeneous_coordinates X g τ _ ω S c hX hτ hS h_loc_14932
  obtain ⟨h_loc_14065, hT, a, ha⟩ := h_loc_14932
  have hp : ∀ k, X.y k ∈ X.z.A := by
    rintro (k | i)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  obtain ⟨K', _, _, x', z', hloc, com_102, hx', heq, hind, htop⟩ :=
    lift X.K ℚ (Fin X.m ⊕ Fin X.s) (S.γ ⊕ τ) X.z X.y (relation_term_substitution X S a) (extended_variable_polynomial_1 X S a) (Sum.elim c ω) hp
      (closure X g hX) (above X τ ω S c a h_loc_14065 hT ha)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap X.K K').injective
  have hs : X.s ≤ g := by
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨hU, szp_100⟩ := sizes etale G exists_bihomogeneous_coordinates.2.2.2.2.2.2.2.2.2.1 X g τ ω S c a K' x' z' (by omega) hS h_loc_14065 hT ha
    com_102 hx' heq
  have local_valuation_transfer_of_variable_family : ∀ b, 3 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hL.1.2 b
    nlinarith
  have height_linear_forms_le : ∀ m b, b ≤ G^[m] b := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (by have := local_valuation_transfer_of_variable_family (G^[m] b); omega)
  have hle : G (3 * g) ≤ G' g :=
    calc G (3 * g) ≤ G^[2] g := hL.1.1 (by have := local_valuation_transfer_of_variable_family g; simpa using this)
      _ ≤ G^[97] (G^[2] g) := height_linear_forms_le 97 _
      _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
      _ ≤ G' g := hL.2 g
  have h_loc_9582 : 8 * g ≤ G' g := by have := local_valuation_transfer_of_variable_family (3 * g); omega
  have hb := basis h_arg_13024 indep regular_level_log_bounds h_arg_14123 X g (G' g) τ S a K' x' hX hT (fun k => (ha k).1) heq hind htop
    (fun j => alg_111 hle (hU j)) (fun l => alg_111 hle (szp_100 l))
  exact exists_chart_for_parameter_fiber dual indep deriv h_arg_14123 X g (G' g) τ ω S c a K' x' z' hX hτ hS h_loc_9582 hT ha hloc com_102 hx' heq hind htop
    (fun l => alg_111 hle (szp_100 l)) hb

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2

import P.SmallRangeSequence_M90167
import P.ExistsAnalyticCoordinateData_M65882
import P.SpanPowLeSpanPowers_M50108

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem eval_sum_coordinates {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : WittCoordinateLift p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (sum_coordinate_data p K n (β := β) den) =
      (witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [sum_coordinate_data, map_pow]
  congr 1
  have key : ∀ W : WittVector p (AnalyticCoordinateData K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (AnalyticCoordinateData K n (α ⊕ β)))) (fun a => exists_universal_support_polynomial p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, exists_universal_support_polynomial, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem arithmetic_polynomial_system_holds : arithmetic_polynomial_system := by
  intro growth_duality_hypotheses_of_size_bounds witt_evaluation_submodule_laws tangent_finrank_eq_trdeg_of_adjoin_eq_top N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ h_arg_7232 x hx h_loc_5765
  by_cases h0 : sum_coordinate_data p (padic_matrix_set_transform p) n (β := β) den = 0
  · have h := congrArg (ev (padic_matrix_set_transform p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [eval_sum_coordinates hn, map_zero] at h
    have hw : witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, positive_matrix_family_data, bounded_field_representation_one, exists_weighted_homogeneous_monic_relation, h_mem_816⟩ :=
    (growth_duality_hypotheses_of_size_bounds p (padic_matrix_set_transform p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : arithmetic_polynomial_system.Data_1 p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, cast_index_pos := hn, deriv_variable_eq_neg_sum := hc, cube_le := hk',
      denominator_bound_1 := hden, num_le := hnum, total_degree_le := hρ, parameter_bounds := hτ, denominator_ne_zero_3 := h0, T := T,
      le_map_matrix_of_local_hom := positive_matrix_family_data, T_one := by rw [bounded_field_representation_one, mul_one],
      transcendental_inverse_valuation_criterion := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using exists_weighted_homogeneous_monic_relation ω t₀ δ A ht₀ hω hA,
      mem_associated_submodule := fun b A hb hA hV => by simpa [wronskian_bounds_of_group_data, associated_submodule_2] using h_mem_816 b A hb hA hV,
      cartier_image_condition_1 := (growth_duality_hypotheses_of_size_bounds p (padic_matrix_set_transform p) n).2.2.2.1, witt_evaluation_submodule_laws := witt_evaluation_submodule_laws, tangent_finrank_eq_trdeg_of_adjoin_eq_top := tangent_finrank_eq_trdeg_of_adjoin_eq_top }
  obtain ⟨𝒞, h𝒞⟩ := D.exists_valued_spanning_family h_arg_7232
  have h_le_549 : ∀ a ≤ D.len, D.submodule_growth_condition 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.submodule_growth_zero 𝒞 h𝒞
    | succ a ih => exact fun ha => D.submodule_growth_succ 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.growth_of_graph_equations 𝒞 h𝒞 (h_le_549 _ le_rfl) x hx h_loc_5765

end w_arith.FixedDegree_1

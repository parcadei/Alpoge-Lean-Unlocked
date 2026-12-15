import P.ExistsAnalyticInverseAdd_M40586
import P.PolynomialExpressionBoundMapOfMonomial_M32277
set_option autoImplicit false

namespace ProjectiveVarieties_1.centralizes_rational_vector
open Filter Topology Set MvPolynomial SmoothHypersurfaces_1 log_product_ratio_le_matrix_bound
open scoped ContDiff

theorem analytic_differential_condition_holds_4 : homogeneous_elimination_differential_condition := by
  intro n N k d a b J _ U G hf s hs x hx
  obtain ⟨ι, κ, m768693, ev⟩ := hf.smooth s hs x hx
  have hN : N - (n + 1) + (n + 1) = N := by
    obtain ⟨e, γ, -, h⟩ := hf.canonical
    obtain ⟨w, -, li, -⟩ := (h s hs).2 ℂ (RingHom.id ℂ) x hx.1 fun f m =>
      (Ideal.span_le (I := RingHom.ker (eval x))).2 (by rintro _ ⟨j, rfl⟩; exact hx.2 j) m
    have := li.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨l, L, T, lx, hT⟩ := polynomial_expression_bound_map_of_monomials hN (Matrix.of fun i j => eval x (pderiv j (G s (ι i)))) κ
    (by rw [row_100, RingHom.map_det] at m768693; exact m768693) hx.1 (funext fun i => residue_eval_of_small_pderiv (hf.form s hs _) (hx.2 _))
  let g : E N × E k → E (N - (n + 1)) × ℂ × E n := fun q => (fun i => eval q.1 (G q.2 (ι i)), has_line_deriv_at_pairing l q.1, L q.1)
  let f : E N × E k → E N × E k := fun q => (T.symm (g q), q.2)
  have integral_projection_criterion : ∀ q : E N × E k, q.2 ∈ U → AnalyticAt ℂ g q := fun q m =>
    (analyticAt_pi_iff.2 fun i => ana_103 hf.isOpen (hf.holo _) (fun y h => hf.form y h _) q m).prod
      ((((has_line_deriv_at_pairing l).analyticAt _).comp analyticAt_fst).prod ((L.analyticAt _).comp analyticAt_fst))
  have prepend_two_weights : ∀ q : E N × E k, q.2 ∈ U → AnalyticAt ℂ f q := fun q m =>
    ((T.symm.toContinuousLinearMap.analyticAt _).comp (integral_projection_criterion q m)).prod analyticAt_snd
  have transfer_definable_iff_from_distinguished_model : ∀ q : E N × E k, q.2 ∈ U → ∀ w, fderiv ℂ f q (w, 0) = (T.symm (fun i => bounded_relation_complexity_comp (G q.2) q.1 w (ι i), matrix_family_bilinear_form l w, L w), 0) := by
    intro q m w
    have h1 := HasFDerivAt.comp (f := fun z => (z, q.2)) q.1 (prepend_two_weights q m).differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_left q.1 q.2)
    have h2 := (T.symm.hasFDerivAt.comp q.1 ((hasFDerivAt_pi.2 fun i => (fderiv_polynomial_comp (G q.2 (ι i)) q.1).1.hasFDerivAt).prodMk
      ((has_line_deriv_at_pairing l).hasFDerivAt.prodMk L.hasFDerivAt))).prodMk (hasFDerivAt_const q.2 q.1)
    refine (DFunLike.congr_fun (h1.unique h2) w).trans (Prod.ext (congrArg T.symm (Prod.ext (funext fun i => ?_) rfl)) rfl)
    exact (fderiv_polynomial_comp _ _).2 w
  have log_104 : ∀ᶠ q : E N × E k in 𝓝 (x, s), q.2 ∈ U := (continuous_snd.tendsto _).eventually (hf.isOpen.mem_nhds hs)
  obtain ⟨weighted_polynomial_degree, e, lie_generators_eq_smul, eval_sum_smul_basis, cont_diff_at_smul_fderiv_apply⟩ := AnalyticFieldExtension.exi_104 (𝕜 := ℂ) (m := ω) le_top (f := f) (x := (x, s)) (log_104.mono fun q m => (prepend_two_weights q m).contDiffAt) (by
    refine (injective_iff_map_eq_zero _).2 fun ⟨w, v⟩ z => ?_
    have h1 := (hasFDerivAt_snd.comp (x, s) (prepend_two_weights (x, s) hs).differentiableAt.hasFDerivAt).unique hasFDerivAt_snd
    obtain rfl : v = 0 := (DFunLike.congr_fun h1 (w, v)).symm.trans (congrArg Prod.snd z)
    rw [transfer_definable_iff_from_distinguished_model _ hs] at z
    have : w = 0 := T.map_eq_zero_iff.1 ((hT w).trans (T.symm.map_eq_zero_iff.1 (congrArg Prod.fst z)))
    rw [this]; rfl)
  obtain ⟨W, h_loc_21430, h_loc_20377, mem_sup_multiples_iff, h_loc_24446, h_iff_61, sub⟩ := mem_nhds_prod_iff'.1 (Eventually.and (e.open_source.mem_nhds eval_sum_smul_basis)
    (log_104.and (weighted_polynomial_degree.and ((continuous_swap.tendsto (x, s)).eventually ev))))
  let j : E n × E k → E N × E k := fun q => (T.symm (0, 1, q.1), q.2)
  have eval_tensor_polynomial : ∀ q, AnalyticAt ℂ j q := fun q => ((T.symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_const.prod (analyticAt_const.prod analyticAt_fst))).prod analyticAt_snd
  have automorphy_factor_pow_ne_zero_and_continuous : ∀ t z, z ∈ con_100 (G t) → matrix_family_bilinear_form l z = 1 → f (z, t) = j (L z, t) := fun t z m h =>
    Prod.ext (congrArg T.symm (Prod.ext (funext fun i => m.2 _) (Prod.ext h rfl))) rfl
  have affine_row_derivative : Tendsto j (𝓝 (L x, s)) (𝓝 (f (x, s))) := automorphy_factor_pow_ne_zero_and_continuous s x hx lx ▸ (eval_tensor_polynomial _).continuousAt.tendsto
  have residue_approximation_of_discrete_norm : Tendsto e.symm (𝓝 (f (x, s))) (𝓝 (x, s)) := lie_generators_eq_smul ▸ e.tendsto_symm eval_sum_smul_basis
  obtain ⟨D, O, h_loc_16357, packing_count, h_arg_8922, h_arg_1121, sub'⟩ := mem_nhds_prod_iff'.1 (affine_row_derivative.eventually (cont_diff_at_smul_fderiv_apply.and (Eventually.and
    (e.open_target.mem_nhds (lie_generators_eq_smul ▸ e.map_source eval_sum_smul_basis)) (residue_approximation_of_discrete_norm.eventually ((h_loc_20377.prod h_loc_24446).mem_nhds (mk_mem_prod mem_sup_multiples_iff h_iff_61))))))
  let P : E n × E k → E N := fun q => (e.symm (j q)).1
  have relation_witness_weight : AnalyticOnNhd ℂ P (D ×ˢ O) := fun q m => analyticAt_fst.comp ((sub' m).1.analyticAt.comp (eval_tensor_polynomial q))
  have shifted_commutator_sandwich_eq_zero : ∀ y ∈ D, ∀ t ∈ O, (P (y, t), t) ∈ W ×ˢ h_loc_21430 ∧ P (y, t) ∈ con_100 (G t) ∧ matrix_family_bilinear_form l (P (y, t)) = 1 ∧ L (P (y, t)) = y := by
    intro y my t mt
    obtain ⟨-, h1, h2⟩ := sub' (mk_mem_prod my mt)
    have r := e.right_inv h1
    rw [lie_generators_eq_smul] at r
    have tendsto_inv_pow_at_top_zero := congrArg Prod.snd r
    have r2 : e.symm (j (y, t)) = (P (y, t), t) := Prod.ext rfl tendsto_inv_pow_at_top_zero
    rw [r2] at r
    have r1 : g (P (y, t), t) = (0, 1, y) := T.symm.injective (congrArg Prod.fst r)
    have h3 : (P (y, t), t) ∈ W ×ˢ h_loc_21430 := r2 ▸ h2
    have l1 : matrix_family_bilinear_form l (P (y, t)) = 1 := congrArg (·.2.1) r1
    refine ⟨h3, ⟨fun z => ?_, (sub h3).2.2.2 (congrFun (congrArg Prod.fst r1))⟩, l1, congrArg (·.2.2) r1⟩
    rw [z, matrix_family_bilinear_form, dotProduct_zero] at l1
    exact zero_ne_one l1
  have h_mem_485 : ∀ t ∈ O, t ∈ h_loc_21430 := fun t m => (shifted_commutator_sandwich_eq_zero _ packing_count t m).1.2
  refine ⟨W ∩ L ⁻¹' D, D, O, l, L, P, ⟨⟨h_loc_20377.inter (h_loc_16357.preimage L.continuous), h_loc_16357, h_arg_8922⟩, relation_witness_weight, fun y my t mt => ?_,
    fun t mt z m h => ⟨m.2.2, ?_⟩⟩, ⟨mem_sup_multiples_iff, packing_count⟩, h_arg_1121, fun t m => (sub (mk_mem_prod mem_sup_multiples_iff (h_mem_485 t m))).2.1, lx⟩
  · obtain ⟨h0, h1, h2, h3⟩ := shifted_commutator_sandwich_eq_zero y my t mt
    refine ⟨⟨h1, h0.1, by rw [mem_preimage, h3]; exact my⟩, h2, h3, fun w => ?_⟩
    have h_mem_1071 : t ∈ U := (sub h0).2.1
    have dp : DifferentiableAt ℂ (fun y' => P (y', t)) y :=
      DifferentiableAt.comp (g := P) (f := fun y' => (y', t)) y (relation_witness_weight _ (mk_mem_prod my mt)).differentiableAt (by fun_prop)
    have nb : ∀ᶠ y' in 𝓝 y, y' ∈ D := h_loc_16357.mem_nhds my
    set A := fderiv ℂ (fun y' => P (y', t)) y
    have a1 : ∀ u, has_line_deriv_at_pairing l (A u) = 0 := fun u => DFunLike.congr_fun (((has_line_deriv_at_pairing l).hasFDerivAt.comp y dp.hasFDerivAt).unique
      ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (nb.mono fun y' m => (shifted_commutator_sandwich_eq_zero y' m t mt).2.2.1))) u
    have a2 : ∀ u, L (A u) = u := fun u => DFunLike.congr_fun ((L.hasFDerivAt.comp y dp.hasFDerivAt).unique
      ((hasFDerivAt_id y).congr_of_eventuallyEq (nb.mono fun y' m => (shifted_commutator_sandwich_eq_zero y' m t mt).2.2.2))) u
    have a3 : ∀ (c : ℂ) u i, fderiv ℂ (fun z : E N => eval z (G t i)) (P (y, t)) (c • P (y, t) + A u) = 0 := fun c u i => by
      have z : fderiv ℂ (fun z : E N => eval z (G t i)) (P (y, t)) (A u) = 0 := DFunLike.congr_fun
        ((HasFDerivAt.comp (f := fun y' => P (y', t)) y (fderiv_polynomial_comp (G t i) _).1.hasFDerivAt dp.hasFDerivAt).unique
          ((hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq (nb.mono fun y' m => (shifted_commutator_sandwich_eq_zero y' m t mt).2.1.2 i))) u
      rw [map_add, map_smul, z, (fderiv_polynomial_comp _ _).2, residue_eval_of_small_pderiv (hf.form t h_mem_1071 i) (h1.2 i), smul_zero, add_zero]
    refine ⟨fun z => ⟨matrix_family_bilinear_form l w, L w - matrix_family_bilinear_form l w • y, sub_eq_zero.1 ?_⟩, ?_⟩
    · refine congrArg Prod.fst ((injective_iff_map_eq_zero _).1 (sub h0).2.2.1 (_, 0) ?_)
      rw [transfer_definable_iff_from_distinguished_model _ h_mem_1071]
      refine Prod.ext (T.symm.map_eq_zero_iff.2 (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_))) rfl
      · refine ((fderiv_polynomial_comp _ _).2 _).symm.trans ?_
        rw [map_sub, a3, (fderiv_polynomial_comp _ _).2, sub_zero]
        exact congrFun z _
      · change has_line_deriv_at_pairing l _ = 0
        rw [map_sub, map_add, map_smul, a1, show has_line_deriv_at_pairing l (P (y, t)) = 1 from h2, smul_eq_mul, mul_one, add_zero]
        exact sub_self _
      · change L _ = 0
        rw [map_sub, map_add, map_smul, a2, h3]
        abel
    · rintro ⟨c, u, rfl⟩
      exact funext fun i => ((fderiv_polynomial_comp _ _).2 _).symm.trans (a3 c u i)
  · have := e.left_inv (sub (mk_mem_prod m.2.1 (h_mem_485 t mt))).1
    rw [lie_generators_eq_smul, automorphy_factor_pow_ne_zero_and_continuous t z m.1 h] at this
    exact congrArg Prod.fst this

end ProjectiveVarieties_1.centralizes_rational_vector

import P.RelativeDifferentialAnnulusBound_M40868

namespace NumberFieldEmbeddings_1.polynomial_degree_condition

open ComplexArithmetic.K Matrix Eff_100 ind_102.val_166 IntermediateField

noncomputable def theta_table_of_lists (g k m : ℕ) (C : List ℕ) (W : List (List Alg_100)) (ν : List Alg_100) (V : List (List Alg_100))
    (O : List Alg_100) (F : List (List Alg_100)) : The_100 g k m where
  classes := {a | (relation_witness_equiv_fin g k a : ℕ) ∈ C}
  table l := relative_differential_annulus_bound (relation_witness_equiv_fin _ _) (W.getD (relation_witness_equiv_fin _ _ l) [])
  theta_coefficient := relative_differential_annulus_bound (relation_witness_equiv_fin g 8) ν
  value i := relative_differential_annulus_bound (relation_witness_equiv_fin _ _) (V.getD i [])
  origin i := O.getD i 0
  filtered_piece_le_homogeneous_image := F.map (relative_differential_annulus_bound finFunctionFinEquiv)

variable {α : Type} [Primcodable α] {g k m n r s d : α → ℕ}

theorem computable_polynomial_level_bound_1 (hg : Computable g) (hk : Computable k) :
    Computable fun a => polynomial_level_bound (g a) (16 * k a) :=
  (mul (add hg (const 1)) (pow (mul (add hg (const 1)) (pow (mul (const 16) hk) (const 2))) hg)).of_eq fun _ =>
    (polynomial_level_bound.eq_1 ..).symm

theorem computable_extension_degree_bound_1 (hg : Computable g) (hk : Computable k) : Computable fun a => extension_degree_bound (g a) (k a) :=
  (mul (mul (const 16) hk) (computable_polynomial_level_bound_1 hg hk)).of_eq fun _ => (extension_degree_bound.eq_1 ..).symm

theorem computable_lift_eq_smul {x y c : α → ℕ} (hg : Computable g) (hr : Computable r) (hs : Computable s)
    (hx : Computable x) (hy : Computable y) (hc : Computable c) :
    ComputablePred fun a => lift (g a) (r a) (x a) = c a • lift (g a) (s a) (y a) :=
  (computable_pred_lift_congruence hg hr hs hx hy hc (const 0)).of_eq fun _ => by simp only [zero_smul, add_zero, exists_const]

theorem computable_lift_eq_zero {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x) :
    ComputablePred fun a => lift (g a) (r a) (x a) = 0 :=
  (computable_lift_eq_smul hg hr hr hx hx (const 0)).of_eq fun _ => by rw [zero_smul]

variable [Primcodable Alg_100] [ComputableAlgebraicArithmetic] (D : DecidableAlgebraicTables) {C : α → List ℕ} {W V F : α → List (List Alg_100)} {ν O : α → List Alg_100}
  (hg : Computable g) (hk : Computable k) (hm : Computable m) (hn : Computable n) (hr : Computable r)
  (hs : Computable s) (hd : Computable d) (hC : Computable C) (hW : Computable W) (hV : Computable V)
  (hF : Computable F) (hν : Computable ν) (hO : Computable O)

omit [ComputableAlgebraicArithmetic] in
include D hs hW hV in
theorem mem_span_image_1 {ι : α → Type} (e : ∀ a, ι a ≃ Fin (s a)) : ComputablePred fun a =>
    Submodule.span Alg_100 (relative_differential_annulus_bound (e a) '' {u | u ∈ V a}) = Submodule.span Alg_100 (relative_differential_annulus_bound (e a) '' {u | u ∈ W a}) := by
  have k {V W : α → List (List Alg_100)} (hV : Computable V) (hW : Computable W) := computable_pred_forall_mem_list
    (r := fun a u => relative_differential_annulus_bound (e a) u ∈ Submodule.span Alg_100 (relative_differential_annulus_bound (e a) '' {u | u ∈ W a}))
    ((comp_pow_eq_pow_comp D.span (exi_114 (hs.comp .fst) (exi_114 .snd (hW.comp .fst)))).of_eq fun x => (exists_bounded_weight_representative (e x.1)).symm) hV
  exact (eventually_mono (k hV hW) (k hW hV)).of_eq fun a => by
    simp only [le_antisymm_iff, Submodule.span_le, Set.image_subset_iff]
    rfl

omit [ComputableAlgebraicArithmetic] in
include D hg hk hm hr hs hC hW hV in
theorem differential_list_get : ComputablePred fun a =>
    Submodule.span Alg_100 (Set.range fun i : Fin (m a) => relative_differential_annulus_bound (relation_witness_equiv_fin (g a) (s a)) ((V a).getD i [])) =
      Submodule.span Alg_100 ((fun b l => relative_differential_annulus_bound (relation_witness_equiv_fin (g a) (r a)) ((W a).getD (relation_witness_equiv_fin _ _ l) []) b) ''
        {b | ∀ z, (relation_witness_equiv_fin (g a) (k a) z : ℕ) ∈ C a →
          (k a : ℤ) ∣ (AdjointGeneratingTriple.up b).1 ⬝ᵥ (AdjointGeneratingTriple.up z).2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ (AdjointGeneratingTriple.up z).1}) := by
  classical
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := exists_level_three_translate .fst
  have p := computable_pred_forall_mem (computable_pred_imp (eval_pair_mem_of_variables_mem .snd (hC.comp π)) (computable_pred_dvd (natCast (hk.comp π))
    (symplectic_pairing_lift (hg.comp π) (hr.comp π) (hk.comp π) (snd .fst) .snd))) ((computable_power_square_range hg hk).comp .fst)
  have c := map ((computable_power_square_range hg hs).comp .fst) (h := fun (x : α × ℕ) l => ((W x.1).getD l []).getD x.2 0)
    (by fun_prop)
  refine (mem_span_image_1 D (mul (pow hs hg) (pow hs hg)) (computable_list_map_3 (computable_filter_of_computable_pred (computable_power_square_range hg hr) p) c)
    (computable_list_map_3 (exists_preimage_of_polynomial_relation hm) (computable_list_get_default (hV.comp .fst) .snd (const [])))
      fun a => relation_witness_equiv_fin (g a) (s a)).of_eq fun a => Eq.congr (congrArg _ ?_) (congrArg _ ?_)
  · simp [Set.ext_iff, Fin.exists_iff]
  · ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_filter, exists_exists_and_eq_and, and_assoc,
      decide_eq_true_eq, ← exists_fin_iff_mem_range (relation_witness_equiv_fin _ _), ← forall_equiv_range (relation_witness_equiv_fin _ _), ← polarized_period_transport,
      funext_iff, relative_differential_annulus_bound, get_default_map_range_1]

include D hg hm hs hd hV hF in
theorem mem_span_iff_vanishing : ComputablePred fun a => ∀ v : (Fin (d a) → Fin (m a)) → Alg_100,
    (∀ l, ∑ μ, v μ * ∏ j, relative_differential_annulus_bound (relation_witness_equiv_fin (g a) (s a)) ((V a).getD (μ j) []) l = 0) ↔
      v ∈ Submodule.span Alg_100 {Q | Q ∈ (F a).map (relative_differential_annulus_bound finFunctionFinEquiv)} := by
  have c : Computable fun x : (α × ℕ) × ℕ =>
    ((List.range (d x.1.1)).map fun j => ((V x.1.1).getD (filtered_sign_index (m x.1.1) x.2 j) []).getD x.1.2 0).prod := by fun_prop
  have L := computable_list_map_3 (computable_power_square_range hg hs) (computable_list_map_3 (exists_preimage_of_polynomial_relation ((pow hm hd).comp .fst)) c)
  refine (comp_pow_eq_pow_comp D.kernel (exi_114 (pow hm hd) (exi_114 L hF))).of_eq fun a => (orthogonal_iff_mem_span finFunctionFinEquiv).symm.trans
    (forall_congr' fun v => iff_congr ?_ (by simp only [List.mem_map]; rfl))
  have p : ∀ f : ℕ → Alg_100, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  simp only [List.forall_mem_map, ← forall_equiv_range (relation_witness_equiv_fin _ _), dotProduct, relative_differential_annulus_bound, get_default_map_range_1, p,
    decode_fin_function]

omit [ComputableAlgebraicArithmetic] in
include hg hk hm hr hs hW hV hν hO in
theorem differential_list_bound : ComputablePred fun a => ∀ l, AdjointGeneratingTriple.up l = 0 →
    (∀ i : Fin (m a), relative_differential_annulus_bound (relation_witness_equiv_fin (g a) (s a)) ((V a).getD i []) l = (O a).getD i 0) ∧
      ∀ b b', AdjointGeneratingTriple.up b' = k a • AdjointGeneratingTriple.up b → relative_differential_annulus_bound (relation_witness_equiv_fin (g a) (r a)) ((W a).getD (relation_witness_equiv_fin _ _ l) []) b' =
        relative_differential_annulus_bound (relation_witness_equiv_fin (g a) 8) (ν a) b := by
  have π : Computable fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.1 := exists_level_three_translate (exists_level_three_translate .fst)
  have p := computable_pred_imp (computable_lift_eq_smul (hg.comp π) (hr.comp π) (const 8) .snd (snd .fst) (hk.comp π))
    (computable_pred_eq (computable_list_get_default (computable_list_get_default (hW.comp π) (snd (exists_level_three_translate .fst)) (const [])) .snd (const 0)) (computable_list_get_default (hν.comp π) (snd .fst) (const 0)))
  have q := computable_pred_forall_mem_list (r := fun (x : α × ℕ) i => ((V x.1).getD i []).getD x.2 0 = (O x.1).getD i 0)
    (computable_pred_eq (by fun_prop) (by fun_prop)) (exists_preimage_of_polynomial_relation (hm.comp .fst))
  refine (computable_pred_forall_mem (computable_pred_imp (computable_lift_eq_zero (hg.comp .fst) (hs.comp .fst) .snd) (eventually_mono q
    (computable_pred_forall_mem (computable_pred_forall_mem p ((computable_power_square_range hg hr).comp (exists_level_three_translate .fst)))
      ((computable_power_square_range hg (const 8)).comp .fst)))) (computable_power_square_range hg hs)).of_eq fun a => ?_
  simp only [← forall_equiv_range (relation_witness_equiv_fin _ _), ← forall_equiv_range (Equiv.refl (Fin (m a))), ← polarized_period_transport,
    relative_differential_annulus_bound, Equiv.refl_apply]

omit [ComputableAlgebraicArithmetic] in
include D hg hn hν in
theorem differential_fixed_index : ComputablePred fun a => algebraic_label_condition_1 (n a) (relative_differential_annulus_bound (relation_witness_equiv_fin (g a) 8) (ν a)) := by
  classical
  have c := computable_power_square_range hg (const 8)
  have p := computable_pred_lift_congruence (hg.comp (exists_level_three_translate (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := computable_list_map_3 (computable_filter_of_computable_pred (c.comp .fst) p) (computable_list_get_default (hν.comp (exists_level_three_translate .fst)) .snd (const 0))
  have q := comp_pow_eq_pow_comp D.exists_center_of_affine_open
    (exi_114 (hn.comp (exists_level_three_translate .fst)) (exi_114 (computable_list_get_default (hν.comp (exists_level_three_translate .fst)) .snd (const 0)) (L.comp .fst)))
  refine (computable_pred_forall_mem (computable_pred_forall_mem q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← forall_equiv_range (relation_witness_equiv_fin _ _), ← exists_fin_iff_mem_range (relation_witness_equiv_fin _ _), ← polarized_period_transport, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

include D hg hk hm hn hr hs hC hV in
theorem place_relation_criterion : ComputablePred fun a => ∀ l z, (relation_witness_equiv_fin (g a) (k a) z : ℕ) ∈ C a →
    ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), AdjointGeneratingTriple.up l = r a • (AdjointGeneratingTriple.up z + k a • t) →
      ∀ i j : Fin (m a), place_action_condition (n a)
      (relative_differential_annulus_bound (relation_witness_equiv_fin (g a) (s a)) ((V a).getD i []) l / relative_differential_annulus_bound (relation_witness_equiv_fin (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := exists_level_three_translate .fst
  have u := comp_pow_eq_pow_comp D.aeval_unramified_of_derivations_eq_zero (g := fun x : ((α × ℕ) × ℕ) × ℕ => (n x.1.1.1,
    ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0)) (by fun_prop)
  have q := computable_pred_forall_mem (computable_pred_forall_mem u (exists_preimage_of_polynomial_relation (hm.comp π))) (exists_preimage_of_polynomial_relation (hm.comp .fst))
  refine (computable_pred_forall_mem (computable_pred_forall_mem (computable_pred_imp (eval_pair_mem_of_variables_mem .snd (hC.comp π)) (computable_pred_imp
    (computable_pred_lift_congruence (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (comp_pow_eq_pow_comp q .fst))) ((computable_power_square_range hg hk).comp .fst)) (computable_power_square_range hg hs)).of_eq fun a => ?_
  simp only [← forall_equiv_range (relation_witness_equiv_fin _ _), ← forall_equiv_range (Equiv.refl (Fin (m a))), ← polarized_period_transport,
    relative_differential_annulus_bound, Equiv.refl_apply, forall_exists_index]

include D hg hk hm hn hC hW hV hF hν hO in
theorem normalized_gap_basis_of_search {β : α → Alg_100} (hβ : Computable β) : ComputablePred fun a =>
    (theta_table_of_lists (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).theta_value_entry_nonvanishing ℚ⟮β a⟯ (n a) := by
  have N := mul (const 16) hk
  have T := mul N (computable_extension_degree_bound_1 hg hk)
  have μ {l : α × ℕ → Alg_100} (hl : Computable l) := comp_pow_eq_pow_comp D.exists_marked_curve_family (exi_114 (hβ.comp .fst) hl)
  have z := computable_pred_exists_mem_list (r := fun a z => z ∈ C a ∧ lift (g a) (k a) z = 0) (eventually_mono (eval_pair_mem_of_variables_mem .snd (hC.comp .fst))
    (computable_lift_eq_zero (hg.comp .fst) (hk.comp .fst) .snd)) (computable_power_square_range hg hk)
  have o := computable_pred_forall_mem (μ (computable_list_get_default (hO.comp .fst) .snd (const 0))) (exists_preimage_of_polynomial_relation hm)
  have f := computable_pred_forall_mem (computable_pred_forall_mem (comp_pow_eq_pow_comp D.exists_marked_curve_family (exi_114 (hβ.comp (exists_level_three_translate .fst))
    (computable_list_get_default (snd .fst) .snd (const 0)))) (exists_preimage_of_polynomial_relation ((pow hm (computable_polynomial_level_bound_1 hg hk)).comp .fst))) hF
  refine (eventually_mono (eventually_mono z (comp_pow_eq_pow_comp D.table (exi_114 (exi_114 hg (exi_114 N (computable_extension_degree_bound_1 hg hk))) hW))) (eventually_mono (eventually_mono
    (differential_list_get D hg hk hm N T hC hW hV) (mem_span_iff_vanishing D hg hm T (computable_polynomial_level_bound_1 hg hk) hV hF))
      (eventually_mono (eventually_mono o f) (eventually_mono (differential_list_bound hg (mul (const 2) hk) hm N T hW hV hν hO) (eventually_mono
        (differential_fixed_index D hg hn hν) (place_relation_criterion D hg hk hm hn
          (mul (const 4) (computable_extension_degree_bound_1 hg hk)) T hC hV)))))).of_eq fun a => ?_
  simp only [← exists_fin_iff_mem_range (relation_witness_equiv_fin _ _), ← forall_equiv_range finFunctionFinEquiv,
    ← forall_equiv_range (Equiv.refl (Fin (m a))), ← polarized_period_transport]
  exact ⟨fun ⟨⟨p₁, p₂, _, _, p₃⟩, ⟨p₄, p₅⟩, ⟨p₆, h_arg_71⟩, h_arg_5709, p⟩ => ⟨fun e => p₂ (by simp [extension_degree_bound, e]), p₁, p₃, p₄, p₅,
    ⟨p₆, List.forall_mem_map.2 h_arg_71⟩, h_arg_5709, p.1, p.2⟩, fun h => ⟨⟨h.zero_mem,
      by simp [extension_degree_bound, polynomial_level_bound, h.ne_zero], by omega, dvd_mul_right _ _, h.finite_relations_of_dvd_level⟩,
        ⟨h.integral_solution_of_inverse_matrices, h.kernel⟩, ⟨h.exists_bounded_rational_representation.1, List.forall_mem_map.1 h.exists_bounded_rational_representation.2⟩,
        h.zero, h.eventual_prime_sum_estimate, h.aeval_unramified_of_derivations_eq_zero⟩⟩

end NumberFieldEmbeddings_1.polynomial_degree_condition

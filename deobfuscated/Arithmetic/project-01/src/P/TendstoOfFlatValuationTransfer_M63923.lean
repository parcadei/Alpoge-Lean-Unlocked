import P.SharpConductorHypotheses_M17918
import P.ExistsComputableBound_M99442
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B ProjectiveVarieties_1.E.valuation_absolute_value_bound_2
open ProjectiveVarieties_1.E.PolynomialValuation_3 (exists_combined_theta_data map_combined_theta_data uniform_points_of_dehomogenization_2)
open Fintype (card)
namespace ProjectiveVarieties_1.C
theorem intermediate_field_relation_hypothesis.exists_map_of_cone_preserving {N c : ℕ} {A B J : Type} [CommRing A] [CommRing B] [Fintype J] (ψ : A →+* B) (G : J → is_polynomial_map N A) :
    (∀ q : _ → is_polynomial_map N A, map ψ (∑ j, q j * exists_combined_theta_data c G j) = ∑ j, map ψ (q j) * exists_combined_theta_data c (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) j) ∧ (∀ l (e : ℕ), map ψ (X l ^ e : is_polynomial_map N A) = X l ^ e) ∧ ∀ n e, exists_homogeneous_decomposition_2 (exists_combined_theta_data c (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)) n e = (exists_homogeneous_decomposition_2 (exists_combined_theta_data c G) n e).map ψ := by
  have e : ∀ j, exists_combined_theta_data c (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) j = map ψ (exists_combined_theta_data c G j) := fun j => (map_combined_theta_data ψ G j).symm
  exact ⟨fun q => by simp only [map_sum, map_mul, e], fun l e => by rw [map_pow, map_X], fun n k => Matrix.ext fun α p => by
    simp only [Matrix.map_apply, exists_homogeneous_decomposition_2, Matrix.of_apply, ← coeff_map, map_mul, map_monomial, map_one, e]⟩
theorem intermediate_field_relation_hypothesis.hom (o : SharpConductorHypotheses) {N c d q : ℕ} {A : Type} [CommRing A] {G : Fin q → is_polynomial_map N A} (h : ∀ j, (G j).IsHomogeneous d) (j) : (exists_combined_theta_data c G j).IsHomogeneous (analytic_comparison_of_trace c d j) := by
  obtain j | j := j
  · rw [exists_combined_theta_data, analytic_comparison_of_trace, Sum.elim_inl, Sum.elim_inl]
    exact h j
  · rw [exists_combined_theta_data, analytic_comparison_of_trace, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c h _ _
theorem intermediate_field_relation_hypothesis.exi_111 (o : SharpConductorHypotheses) {N c : ℕ} {A J : Type} [CommRing A] [Fintype J] {G : J → is_polynomial_map N A} : polynomial_map_family_condition c G ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, ¬ power_series_evaluation_condition (gen (exists_combined_theta_data c G)) φ x := by
  refine forall₄_congr fun k _ φ x => ?_
  rw [((o.gen N A _ _).1 k φ x).1, ((o.gen N A _ _).1 k φ x).1, Sum.forall, Prod.forall, ← and_assoc, not_and]
  simp only [exists_combined_theta_data, Sum.elim_inl, Sum.elim_inr, not_forall, ne_eq]
theorem intermediate_field_relation_hypothesis.tendsto_of_flat_valuation_transfer (o : SharpConductorHypotheses) (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → is_polynomial_map N K) :
    (∀ Z, polynomial_map_bound Z c e G → polynomial_map_bound (φ '' Z) c e (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O → polynomial_map_bound Z c e (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) → polynomial_family_valuation_bound_1 c O G := by
  have i : ∀ {Z} {f : is_polynomial_map N K}, GeneratedFunctionAlgebra Z e f → GeneratedFunctionAlgebra (φ '' Z) e (map φ f) := fun {_ f} a =>
    ⟨(Finset.sup_mono (support_map_subset φ f)).trans a.1, fun α => ⟨_, a.2 α, (coeff_map φ f α).symm⟩⟩
  refine ⟨fun Z h => ⟨fun j => i (h.1 j), fun l => (h.2 l).elim fun q a => ⟨fun j => map φ (q j), fun j => i (a.1 j), ?_⟩⟩, fun O Z exists_subst_hom_preserving_constant h => ?_⟩
  · exact ((exists_map_of_cone_preserving (c := c) φ G).2.1 l e).symm.trans ((congrArg (map φ) a.2).trans ((exists_map_of_cone_preserving φ G).1 q))
  let ψ : O →+* L := φ.comp O.subtype
  replace exists_subst_hom_preserving_constant : Z ⊆ Set.range ψ := fun x a => (exists_subst_hom_preserving_constant a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  choose G₀ e0 using fun j => uniform_points_of_dehomogenization_2 ψ fun α => exists_subst_hom_preserving_constant ((h.1 j).2 α)
  refine ⟨G₀, funext fun j => map_injective φ φ.injective ((map_map O.subtype φ (G₀ j)).trans (e0 j)), (exi_111 o).2 fun k _ χ x on => ?_⟩
  obtain ⟨l, xl⟩ := Function.ne_iff.1 on.1
  rw [← show eval_eq_zero_of_aeval_eq_zero_of_indep ψ G₀ = eval_eq_zero_of_aeval_eq_zero_of_indep φ G from funext e0] at h
  obtain ⟨q, a, b⟩ := h.2 l
  choose q₀ eq using fun j => uniform_points_of_dehomogenization_2 ψ fun α => exists_subst_hom_preserving_constant ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  have u : X l ^ e = ∑ j, q₀ j * exists_combined_theta_data c G₀ j := map_injective ψ (φ.injective.comp O.subtype_injective)
    (((exists_map_of_cone_preserving (c := c) ψ G₀).2.1 l e).trans (b.trans ((exists_map_of_cone_preserving ψ G₀).1 q₀).symm))
  have := on.2 _ (u.symm ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)) : X l ^ e ∈ gen (exists_combined_theta_data c G₀))
  rw [eval₂_pow, eval₂_X] at this
  exact pow_ne_zero e xl this
open intermediate_field_relation_hypothesis in
theorem valuation_bound_of_sharp_conductor : SharpConductorHypotheses → arithmetic_divisor_condition := by
  refine fun o => ⟨tendsto_of_flat_valuation_transfer o, ?_⟩
  obtain ⟨f, hf, exists_common_pullback_ring⟩ := o.finite_field_condition_11
  obtain ⟨g, hg, is_semisimple_ad_of_commuting⟩ := o.number_field_matrix_condition_14
  obtain ⟨C₀, hC, k⟩ := exists_computable_bound o.primitive_recursive hf hg
  refine ⟨C₀, hC, fun σ N c d q M K _ _ G sz M0 hG go => ?_⟩
  obtain ⟨e, u, p, m, he, -, hp, hm, hc⟩ := k σ
  generalize C₀ σ = C' at hc ⊢
  have integer_height_one_prime : ∀ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), analytic_comparison_of_trace c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul (by omega : c ≤ σ) (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have h_le_5573 : ∀ x ≤ e, card (MonomialPhaseOperator N x) ≤ p := fun x a => (scalar_tower_polynomial_comparison _ fun α h => monomial_exponent_le_degree ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have twm_100 : card (MonomialPhaseOperator N e) + card (Σ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), MonomialPhaseOperator N (e - analytic_comparison_of_trace c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((h_le_5573 e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h_le_5573 _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add (by omega) (Nat.mul_le_mul (v6 _ (by omega) _ (by omega)) (v6 _ (by omega) _ (by omega)))
  obtain ⟨H, hH⟩ := Finite.exists_le fun a : _ × _ => Real.exp (Height.logHeight₁ (exists_homogeneous_decomposition_2 (exists_combined_theta_data c G) (fun j => e - analytic_comparison_of_trace c d j) e a.1 a.2))
  obtain ⟨B, e2, r2⟩ := is_semisimple_ad_of_commuting m _ _ K (exists_homogeneous_decomposition_2 (exists_combined_theta_data c G) (fun j => e - analytic_comparison_of_trace c d j) e) M (max 1 H) twm_100 M0 (le_max_left _ _)
    (fun i j => adjoint_translation_formula.mono (o.logarithmic_height_condition_8 K _).1 ((hH (i, j)).trans (le_max_right _ _))) fun O h => by
    obtain ⟨G₀, rfl, rk⟩ := go O h
    rw [(exists_map_of_cone_preserving _ G₀).2.2]
    refine exists_common_exceptional_integer O _ ?_
    rw [← (exists_map_of_cone_preserving _ G₀).2.2]
    have hm := hom (c := c) o (G := eval_eq_zero_of_aeval_eq_zero_of_indep (IsLocalRing.residue O) G₀) fun j => (IsHomogeneous.of_map (φ := G₀ j) O.subtype_injective (hG j)).map _
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    exact exists_germ_transform _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (exists_common_pullback_ring _ N (by omega) _ _ _ _ (fun j => ⟨hm j, integer_height_one_prime j⟩) ((intermediate_field_relation_hypothesis.exi_111 o).1 rk) e (by omega) _
      (isHomogeneous_monomial _ (local_congruence_of_intertwining.1 α.2))) e (isHomogeneous_monomial _ (local_congruence_of_intertwining.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := smooth_exterior_expression (c := C') (Sum.elim (fun a : Fin q × MonomialPhaseOperator N d => (G a.1).coeff a.2.1) (Function.uncurry B)) (by
      have x1 := Nat.mul_le_mul (by omega : q ≤ m) ((h_le_5573 d (by omega)).trans (by omega : p ≤ m))
      have deformed_anticommutator := Nat.mul_le_mul (le_add_self.trans twm_100) (le_self_add.trans twm_100)
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin q]
      omega)
  refine ⟨e, by omega, y, ⟨fun j => ⟨(hG j).totalDegree_le.trans (by omega), fun α => or_iff_not_imp_left.2 fun n =>
    mixed_anticommutator_eq_scaled_delta (.inl (j, ⟨α, local_congruence_of_intertwining.2 (by_contra fun z => n ((hG j).coeff_eq_zero z))⟩))⟩, fun l => ⟨_, fun j => ⟨(exists_ring_realization_of_stabilizer _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (intermediate_field_of_polynomial_hypotheses _ γ).imp_right fun ⟨β, q⟩ => q ▸ mixed_anticommutator_eq_scaled_delta (.inr (⟨j, β⟩, _))⟩, X_pow_eq_monomial.trans (exists_local_modular_solution _ _ (fun j => ⟨hom o hG j,
        Nat.sub_add_cancel ((integer_height_one_prime j).trans (by omega))⟩) e2 ⟨.single l e, local_congruence_of_intertwining.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun O h i => ?_⟩
  obtain z | ⟨a | a, z⟩ := y2 i
  · exact z ▸ O.zero_mem
  · obtain ⟨G₀, rfl, -⟩ := go O h
    exact Set.mem_of_eq_of_mem (z.symm.trans (coeff_map O.subtype (G₀ a.1) _)) ((G₀ a.1).coeff a.2.1).2
  · exact Set.mem_of_eq_of_mem z.symm ((r2 _ _).2 O h)
end ProjectiveVarieties_1.C

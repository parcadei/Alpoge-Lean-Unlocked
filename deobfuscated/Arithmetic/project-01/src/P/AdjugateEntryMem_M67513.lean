import Mathlib
import P.DifferentialMemClosureOfUniformizer_M04783
import P.AdjoinRangeComparison_M27335
import P.IsIntegralOfPrimeLocalTests_M64909

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace analytic_valuation_criterion.FieldPolynomialRelations

open Filter Topology EllipticFunctionArithmetic residue_matrix_condition_6
open AnalyticFieldExtensions_1.Z (hyp)
open differentiable_map_condition_3 (total_degree_aeval_le_sq optional_place_transition sequence_adjoin_rank coefficient_bound_of_algebraic_independence perfect_field_interpolant)

noncomputable section

theorem adjoin_range_comparison {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((total_degree_aeval_le_sq C x : ℕ) : ℕ∞) = AnalyticFieldExtensions_1.exi_111 C (Set.range x) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _))

theorem degree_le_of_adjoin {C F ι κ : Type} [Field C] [Field F] [Algebra C F] [Finite ι] [Finite κ] (c : κ → F)
    (P : ι → F) (h : ∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range P)) (c l)) : total_degree_aeval_le_sq C c ≤ total_degree_aeval_le_sq C P := by
  have h1 := AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.intermediate_field_integer_property_2 C F (Set.range c) (Set.range P) (by rintro _ ⟨l, rfl⟩; exact h l)
  have h2 : ((total_degree_aeval_le_sq C c : ℕ) : ℕ∞) ≤ (total_degree_aeval_le_sq C P : ℕ) := by
    rw [adjoin_range_comparison, adjoin_range_comparison, ← h1]
    exact (AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_left
  exact_mod_cast h2

theorem is_algebraic_of_mem_intermediate_field {C F : Type} [Field C] [Field F] [Algebra C F] {K : IntermediateField C F} {u : F}
    (h : u ∈ K) : IsAlgebraic K u := isAlgebraic_algebraMap (⟨u, h⟩ : K)

theorem adjugate_entry_mem {C F ι : Type} [Field C] [Field F] [Algebra C F] (P : ι → F) (i : ι) :
    P i ∈ IntermediateField.adjoin C (Set.range P) := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

theorem compatible_valued_derivations_unique {F : Type} (f g : ℕ → F) :
    (Germ.ofFun f : AnalyticFieldExtensions_1.Z.DirectionalValuationData F) = Germ.ofFun g ↔ ∀ᶠ m in hyp, f m = g m := Germ.coe_eq

theorem germ_eq_zero_iff {F : Type} [Field F] (f : ℕ → F) :
    (Germ.ofFun f : AnalyticFieldExtensions_1.Z.DirectionalValuationData F) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := compatible_valued_derivations_unique f fun _ => 0

theorem aeval_germ {R F ι : Type} [CommRing R] [Field F] [Algebra R F] [Algebra R (AnalyticFieldExtensions_1.Z.DirectionalValuationData F)]
    [Subsingleton (R →+* AnalyticFieldExtensions_1.Z.DirectionalValuationData F)] (v : ℕ → ι → F) (G : MvPolynomial ι R) :
    MvPolynomial.aeval (optional_place_transition v) G = Germ.ofFun fun m => MvPolynomial.aeval (v m) G :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext' (f := (MvPolynomial.aeval (optional_place_transition v)).toRingHom)
    (g := (Germ.coeRingHom hyp).comp (Pi.ringHom fun m => (MvPolynomial.aeval (v m)).toRingHom))
    (Subsingleton.elim _ _) fun i => (MvPolynomial.aeval_X _ _).trans
      (congrArg Germ.ofFun (funext fun m => (MvPolynomial.aeval_X (v m) i).symm))) G

theorem transfer_eventual_polynomial_relations {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (h : ∀ G : MvPolynomial ι ℚ,
      (∀ᶠ m in hyp, MvPolynomial.aeval (v m) G = 0) → ∀ᶠ m in hyp, MvPolynomial.aeval (w m) G = 0) :
    total_degree_aeval_le_sq ℚ (optional_place_transition w) ≤ total_degree_aeval_le_sq ℚ (optional_place_transition v) :=
  differentiable_map_condition_3.finite_place_chordal_distance_properties.coordinate_norm_bound.1 ℚ _ _ ι _ _ fun G hG => by
    rw [aeval_germ, germ_eq_zero_iff] at hG ⊢
    exact h G hG

theorem place_transition_degree_eq {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (φ : ℕ → F →+* F') (h : ∀ᶠ m in hyp, ∀ i, w m i = φ m (v m i)) :
    total_degree_aeval_le_sq ℚ (optional_place_transition w) = total_degree_aeval_le_sq ℚ (optional_place_transition v) := by
  have h1 : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℚ,
      MvPolynomial.aeval (w m) G = φ m (MvPolynomial.aeval (v m) G) := h.mono fun m hm G => by
    rw [funext hm]; exact (MvPolynomial.comp_aeval_apply (f := v m) (φ m).toRatAlgHom G).symm
  exact le_antisymm (transfer_eventual_polynomial_relations v w fun G hG => (hG.and h1).mono fun m hm => by rw [hm.2, hm.1, map_zero])
    (transfer_eventual_polynomial_relations w v fun G hG => (hG.and h1).mono fun m hm => (map_eq_zero (φ m)).mp (hm.2 G ▸ hm.1))

theorem empty_coordinate_degree_eq_zero (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (p : Empty → F) : total_degree_aeval_le_sq C p = 0 := by
  simp [total_degree_aeval_le_sq, AnalyticFieldExtensions_1.exi_111, Set.range_eq_empty]

theorem algebraic_coordinate_condition_1 {C F ι κ : Type} [Field C] [Field F] [CharZero C] [CharZero F] [Algebra C F] [Fintype ι]
    [Fintype κ] (P : ι → F) (c : κ → F) (h1 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range P)) (c l))
    (h2 : ∀ l, ∃ u : C, algebraMap C F u = c l) : total_degree_aeval_le_sq C P + total_degree_aeval_le_sq ℚ c ≤ total_degree_aeval_le_sq ℚ P := by
  classical
  have h3 : differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic (fun l => Pi.single (Sum.inr l) 1) (Sum.elim P c) = c := funext fun l => by
    unfold differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic differentiable_map_condition_3.exi_136
    rw [Finset.prod_eq_single (Sum.inr l) (fun j _ h => by simp [h]) (by simp)]; simp
  have h4 := differentiable_map_condition_3.finite_place_chordal_distance_properties.coordinate_norm_bound.2.2.1 C F (ι ⊕ κ) κ Empty Empty.elim (Sum.elim P c)
    (fun l => Pi.single (Sum.inr l) 1) (fun l => by
      obtain ⟨u, hu⟩ := h2 l
      rw [h3, ← hu]; exact IntermediateField.algebraMap_mem _ _)
  have abv_100 : total_degree_aeval_le_sq ℚ (Sum.elim P c) ≤ total_degree_aeval_le_sq ℚ P := degree_le_of_adjoin _ _ (Sum.rec (fun i => is_algebraic_of_mem_intermediate_field (adjugate_entry_mem P i)) h1)
  have h7 : total_degree_aeval_le_sq C P ≤ total_degree_aeval_le_sq C (Sum.elim Empty.elim (Sum.elim P c)) := degree_le_of_adjoin _ _
    fun i => is_algebraic_of_mem_intermediate_field (adjugate_entry_mem (Sum.elim Empty.elim (Sum.elim P c)) (Sum.inr (Sum.inl i)))
  rw [h3, empty_coordinate_degree_eq_zero] at h4
  omega

variable {E : ScaledPeriodPair} {s : ℕ} {κ : Fin s → ℂ}

theorem dedekind_condition_dot_coordinate (ac : complex_tuple_arithmetic_condition E κ) (F : Subfield ℂ) (hF : ∀ i, κ i ∈ F) {ι : Type} [Fintype ι] (a : ι → arithmetic_compatibility_of_three_comparisons E)
    {P : ι → cross_ratios_in_subfield E} (hP : ∀ i, graded_family_bound F (P i)) : graded_family_bound F (dot_singleton_coordinate a P) :=
  Finset.sum_induction _ (graded_family_bound F) (fun u v hu wed_100 => ((ac.2.2.1 F hF u v 0).2.1 hu).2 wed_100)
    (ac.2.2.1 F hF 0 0 0).1 fun i _ => ((ac.2.2.1 F hF (P i) 0 (a i)).2.1 (hP i)).1

theorem period_hom_fixes_generator (σ : period_function_space κ) (i : Fin s) : σ.toAlgHom.toRingHom (κ i) = κ i :=
  σ.commutes ⟨κ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem coordinate_galois_action (ac : complex_tuple_arithmetic_condition E κ) (σ : period_function_space κ) {ι : Type} (P : ι → cross_ratios_in_subfield E) (i : ι ⊕ ι) :
    co (rep_apply_of_differential_action σ P) i = σ.toAlgHom.toRingHom (co P i) := by
  rcases i with i | i
  exacts [(ac.1 _ (period_hom_fixes_generator σ) (P i) 0 0).2.1, (ac.1 _ (period_hom_fixes_generator σ) (P i) 0 0).2.2.1]

theorem dot_single_one {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → cross_ratios_in_subfield E) (i : ι) :
    dot_singleton_coordinate (Pi.single i 1) P = P i := by
  unfold dot_singleton_coordinate
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

theorem quotient_linear_combination {ι : Type} [Fintype ι] (a : ι → arithmetic_compatibility_of_three_comparisons E) (z : ι → ℂ) :
    dot_singleton_coordinate a (fun i => (Submodule.Quotient.mk (z i) : cross_ratios_in_subfield E)) = Submodule.Quotient.mk (∑ i, (a i : ℂ) * z i) :=
  (map_sum (valuation_scalar_submodule E).mkQ (fun i => a i • z i) Finset.univ).symm

theorem submodule_dimension_mono {n : ℕ} {A B : Submodule (arithmetic_compatibility_of_three_comparisons E) (Fin n → arithmetic_compatibility_of_three_comparisons E)} (blm_100 : differential_field_condition_11 E) (h : A ≤ B) : submodule_dimension A ≤ submodule_dimension B :=
  (blm_100.1 (Fin n) B A).2.2.2.2.1 fun a ha => ⟨1, one_ne_zero, by rw [one_smul]; exact h ha⟩

theorem small_kernel_vector_of_lie_functionals : ∀ E {s} (κ : Fin s → ℂ), Base E κ → lie_word_functionals E κ → local_test_dedekind_height_condition E → exists_small_kernel_vector_3 E κ := by
  rintro E s κ bs dot_product_singleton_words wz n P0 analytic_polynomial_condition_of_special_linear ⟨σ, η, hG, hO⟩
  have hb := (dot_product_singleton_words.1 n P0 analytic_polynomial_condition_of_special_linear).1 σ
  have t1 : ratio_index η ≤ ratio_index fun m => rep_apply_of_differential_action (σ m) (P0 m) := (transfer_eventual_polynomial_relations _ _ hG).trans (place_transition_degree_eq (fun m => co (P0 m))
    (fun m => co (rep_apply_of_differential_action (σ m) (P0 m))) (fun m => (σ m).toAlgHom.toRingHom)
    (.of_forall fun m => coordinate_galois_action bs.act (σ m) (P0 m))).ge
  obtain ⟨P, hP⟩ : ∃ P, P = fun m => rep_apply_of_differential_action (σ m) (P0 m) := ⟨_, rfl⟩
  replace hO : ∀ᶠ m in hyp, algebraic_complex_pair_condition (P m) (η m) := by rw [hP]; exact hO
  rw [← hP] at hb t1
  obtain ⟨b, hi, hs, -⟩ := (bs.blm_100.1 (Fin n) (span_eventual_multiplicative_relations η) ⊥).2.1
  obtain ⟨-, h1, -, h2⟩ := (bs.act.2.2.2.1 (Fin n)).2 η
  have t2 : ratio_index (fun m => cross_ratio_family b (η m)) = ratio_index fun m => cross_ratio_family b (P m) :=
    place_transition_degree_eq _ _ (fun _ => RingHom.id ℂ) ((h2.and hO).mono fun m hm =>
      congrFun (congrArg co (funext fun l => hm.2.2.2 _ (hm.1 (hs l)))))
  have matrix_submodule_bound_combined : sequence_adjoin_rank Alg_100 (fun m => co (η m)) + ratio_index (fun m => cross_ratio_family b (η m)) ≤ ratio_index η := by
    let _ := differentiable_map_condition_3.directional_valuation_map Alg_100 ℂ
    refine algebraic_coordinate_condition_1 (C := AnalyticFieldExtensions_1.Z.DirectionalValuationData Alg_100) _ _ (fun l => ?_) fun l => ?_
    · obtain ⟨θ, hat, h3, h4⟩ := bs.hat
      let F := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (optional_place_transition fun m => co (η m))))
        (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ)).toSubfield.map θ.toRingHom
      have h5 : ∀ l, graded_family_bound F (hat fun m => dot_singleton_coordinate (b l) (η m)) := fun l => by
        have abv_100 := dedekind_condition_dot_coordinate bs.act F (fun i => ⟨AnalyticFieldExtensions_1.Z.complex_constant_hom (κ i), mem_algebraicClosure_iff.2
          (((bs.exists_integral_lift_of_integer.1 i).algHom AnalyticFieldExtensions_1.Z.complex_constant_hom.toRatAlgHom).tower_top _), h3 _ (bs.exists_integral_lift_of_integer.1 i)⟩) (b l)
          (P := fun i => hat fun m => η m i) fun i =>
          ⟨⟨_, mem_algebraicClosure_iff.2 (is_algebraic_of_mem_intermediate_field (adjugate_entry_mem _ (Sum.inl i))), (h4 _).2.1.symm⟩,
            ⟨_, mem_algebraicClosure_iff.2 (is_algebraic_of_mem_intermediate_field (adjugate_entry_mem _ (Sum.inr i))), (h4 _).2.2.symm⟩⟩
        simp only [dot_singleton_coordinate, ← map_smul, ← map_sum] at abv_100
        rwa [show (fun m => dot_singleton_coordinate (b l) (η m)) = ∑ i, b l i • fun m => η m i from
          funext fun m => by rw [Finset.sum_apply]; rfl]
      rcases l with l | l
      · obtain ⟨u, hu, e⟩ := (h5 l).1
        obtain rfl := θ.injective (e.trans (h4 _).2.1)
        exact mem_algebraicClosure_iff.1 hu
      · obtain ⟨u, hu, e⟩ := (h5 l).2
        obtain rfl := θ.injective (e.trans (h4 _).2.2)
        exact mem_algebraicClosure_iff.1 hu
    · have h3 : ∀ᶠ m in hyp, ∃ u : Alg_100, algebraMap Alg_100 ℂ u = co (cross_ratio_family b (η m)) l := by
        rcases l with l | l
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.1⟩, rfl⟩
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.2⟩, rfl⟩
      obtain ⟨u, hu⟩ := h3.choice
      exact ⟨Germ.ofFun u, (compatible_valued_derivations_unique _ _).mpr hu⟩
  have valuation_of_lie_reduction_1 : submodule_dimension (span_eventual_multiplicative_relations η) < n := (h2.and hO).exists.elim fun m hm => (submodule_dimension_mono bs.blm_100 hm.1).trans_lt hm.2.1
  obtain ⟨m, ⟨⟨e2, spe_100⟩, finite_prime_condition_of_max_valuation_diff⟩, integral_polynomial_hypothesis_of_aux_conditions⟩ := (((h2.and hO).and (wz _ η)).and (hb.2.2.2 _ b valuation_of_lie_reduction_1 hi)).exists
  have polynomial_criterion_of_valuation_reduction := (submodule_dimension_mono bs.blm_100 (sup_le_sup_right ((Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hs)).trans e2) (CompatibleLieEmbedding (P m)))).trans spe_100.2.1
  omega

end

end analytic_valuation_criterion.FieldPolynomialRelations

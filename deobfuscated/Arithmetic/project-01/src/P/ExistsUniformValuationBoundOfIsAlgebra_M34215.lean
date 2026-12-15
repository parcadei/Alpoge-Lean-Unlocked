import P.NormKroneckerEqMul_M86950
import P.IntermediateFieldLinearBound_M07179
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.ValuationRingExtension_1
open MvPolynomial IntermediateField ValuedFieldExtensions_6 ValuedFieldExtensions_6.lie_subspace_compatible E291425 ValuedFieldExtensions_3 ValuedFieldExtensions_3.DeterminantSemiInvariant ArithmeticPolynomials_5 Pointwise
open Fintype (card)
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
section
variable {k L ι ι' : Type} [Field k] [Field L] [Algebra k L] {x : ι → L}

theorem mem_span_iff_exists_homogeneous {n : ℕ} {a : L} :
    a ∈ Submodule.span k (Set.range x) ^ n ↔ ∃ P : MvPolynomial ι k, P.IsHomogeneous n ∧ aeval x P = a := by
  have : Submodule.span k (Set.range x) = (homogeneousSubmodule ι k 1).map (aeval x : MvPolynomial ι k →ₐ[k] L).toLinearMap := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
    congr 2
    ext i
    simp
  rw [this, ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  rfl
theorem elliptic_relation_descent [Fintype ι] [Fintype ι'] {n : ℕ} {A : ι' → MvPolynomial ι k} (h : ∀ j, (A j).IsHomogeneous n)
    (li : LinearIndependent k fun j => aeval x (A j)) : card ι' ≤ card ι ^ n := by
  classical
  refine (linearIndependent_le_span_aux' _ li ((Finset.univ.image x ^ n : Finset L) : Set L) ?_).trans ?_
  · rintro _ ⟨j, rfl⟩
    rw [Finset.coe_pow, ← Submodule.span_pow, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact mem_span_iff_exists_homogeneous.2 ⟨_, h j, rfl⟩
  · exact (Fintype.card_of_finset' _ fun _ => Iff.rfl).trans_le (Finset.card_pow_le.trans (Nat.pow_le_pow_left Finset.card_image_le n))
theorem top_iff_mem_minimal_primes : Top k x ↔ adjoin k (Set.range x) = ⊤ := by
  refine ⟨fun h => top_le_iff.1 fun b _ => ?_, fun h b => ?_⟩
  · obtain ⟨G, H, -, e⟩ := h b
    exact (mem_adjoin_range_iff k x b).2 ⟨G, H, e⟩
  · obtain ⟨G, H, e⟩ := (mem_adjoin_range_iff k x b).1 (h.ge mem_top)
    by_cases h0 : aeval x H = 0
    · exact ⟨0, 1, by simp, by simp [e, h0]⟩
    · exact ⟨G, H, h0, e⟩
theorem exi_138 (U : Submodule k L) (φ : L →ₗ[k] L) (δ : ℕ) : ∃ V ≤ U, V.map φ ≤ V ^ δ ∧ ∀ W ≤ U, W.map φ ≤ W ^ δ → W ≤ V :=
  ⟨sSup {W | W ≤ U ∧ W.map φ ≤ W ^ δ}, sSup_le fun _ h => h.1, Submodule.map_le_iff_le_comap.2 (sSup_le fun _ h =>
    Submodule.map_le_iff_le_comap.1 (h.2.trans (pow_le_pow_left' (le_sSup h) δ))), fun _ a b => le_sSup ⟨a, b⟩⟩
theorem valuation_comparison_of_linear_forms {Y : Set (ι → k)} (V : Submodule k L) [Module.Finite k V] (wed_100 : ∀ p ∈ Y, ∀ b ∈ V, ∃ c, (b, c) ∈ IntegralMatrixHypotheses x p)
    (hd : ∀ b ∈ V, b ≠ 0 → ∃ p ∈ Y, ∀ c, (b, c) ∈ IntegralMatrixHypotheses x p → c ≠ 0) : ∃ (n : ℕ) (w : Module.Basis (Fin n) k V) (p : Fin n → ι → k),
    ∀ i, p i ∈ Y ∧ ∀ b : V, ((b : L), w.repr b i) ∈ IntegralMatrixHypotheses x (p i) := by
  let S : Set (V →ₗ[k] k) := {f | ∃ p ∈ Y, ∀ b : V, ((b : L), f b) ∈ IntegralMatrixHypotheses x p}
  have h1 : Submodule.span k S = ⊤ := Submodule.span_eq_top_of_ne_zero fun b hb => by
    let β := Module.finBasis k V
    obtain ⟨p, hp, a2⟩ := hd b b.2 fun e => hb (Subtype.ext e)
    choose z a1 using fun j => wed_100 p hp _ (β j).2
    have a3 : ∀ b : V, ((b : L), β.constr k z b) ∈ IntegralMatrixHypotheses x p := fun b => by
      have : (⊤ : Submodule k V) ≤ (Subalgebra.toSubmodule (IntegralMatrixHypotheses x p)).comap (V.subtype.prod (β.constr k z)) := by
        rw [← β.span_eq, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        show ((β j : L), β.constr k z (β j)) ∈ IntegralMatrixHypotheses x p
        rw [β.constr_basis]; exact a1 j
      exact this (Submodule.mem_top (x := b))
    exact ⟨β.constr k z, ⟨p, hp, a3⟩, a2 _ (a3 b)⟩
  obtain ⟨f, a1, a2, a3⟩ := Submodule.exists_fun_fin_finrank_span_eq k S
  choose p hp hp' using a1
  let β := Module.Basis.mk a3 (a2.trans h1).ge
  refine ⟨_, β.dualBasis.map (Module.evalEquiv k V).symm, p, fun i => ⟨hp i, fun b => ?_⟩⟩
  convert hp' i b using 2
  simp [β]
theorem minor_rank_le_of_specialization [Fintype ι] {L' : Type} [Field L'] [Algebra k L'] {z : ι → L'} (h : eval_eq_zero_of_mapped_theta_vanishing k x ≤ eval_eq_zero_of_mapped_theta_vanishing k z) : AlgebraicCoordinates_1.K.exi_111 k z ≤ AlgebraicCoordinates_1.K.exi_111 k x := by
  obtain ⟨I, -, a, b⟩ := AlgebraicCoordinates_1.K.exists_filtered_section_pair (k := k) z (J := ∅) algebraicIndependent_empty_type
  have := AlgebraicCoordinates_1.K.algebraic_independent_aeval_transfer h (fun i : I => X i.1) (by simpa using a)
  exact (AlgebraicCoordinates_1.K.algebraic_of_affine_coordinates b).trans ((AlgebraicCoordinates_1.K.rank_le_card_of_minor _).trans ((AlgebraicCoordinates_1.K.algebraic_independent_iff_eval_matrix.1 this).trans (AlgebraicCoordinates_1.K.algebraic_of_affine_coordinates fun i => AlgebraicCoordinates_1.K.parametric_data_aeval _ _)))

variable [Fintype ι] [IsAlgClosed k] [CharZero k] (h : Top k x) (hh : Hom (eval_eq_zero_of_mapped_theta_vanishing k x)) {l : ι} (hl : x l ≠ 0)
include h hh hl
theorem relations_hom_of_bounded_generators {r : ℕ} {w : ι' → L} (hw : ∀ j, w j ∈ B k x (r + 1)) : Hom (eval_eq_zero_of_mapped_theta_vanishing k w) := fun P hP j => aeval_homogeneous_component_eq_zero_2 (fun c hc => by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
  replace hc : c ≠ 0 := fun h => hc (by simp [h])
  obtain ⟨s, hs⟩ := h.eval_weighted_homogeneous_scale hh hc
  rw [map_pow, ← funext fun j => h.map_homogeneous_eq_pow_mul hh hl s ((map_ne_zero _).2 hc) hs (hw j), ← comp_aeval_apply,
    show aeval w P = 0 from hP, map_zero]) j
theorem semilinear_degree_transfer {δ : ℕ} (φ : L →ₐ[k] L) (τ : k →+* k) (ψ : L →+* L) (def_100 : ∀ c, ψ (algebraMap k L c) = algebraMap k L (τ c))
    (par_102 : ∀ i, ψ (x i) = x i) (p1 : ∀ i, φ (x i) ∈ B k x δ) (p2 : ∀ i, x i ^ δ ∈ B k (fun j => φ (x j)) 1)
    (c2 : ∀ i j, ψ (φ (x i)) * φ (x j) = ψ (φ (x j)) * φ (x i)) : ∃ u : k, ∀ b ∈ B k x 1, φ (ψ b) = u • ψ (φ b) := by
  have hx : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  have c1 := (map_ne_zero φ).2 hl
  have c0 := (map_ne_zero ψ).2 c1
  have auxiliary_height_bound : ∀ a ∈ adjoin k (exists_intermediate_field_with_indep_generators x), ψ (φ a) = φ (ψ a) := app_eq_of_eq_on_unit (ψ.comp φ.toRingHom) (φ.toRingHom.comp ψ)
    (fun c => by show ψ (φ _) = φ (ψ _); rw [φ.commutes, def_100, φ.commutes]) fun i i' => by
      show ψ (φ _) = φ (ψ _)
      by_cases h0 : x i' = 0
      · simp [h0]
      have c1 := (map_ne_zero φ).2 h0
      rw [map_div₀, map_div₀, map_div₀, par_102, par_102, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1]
      exact (c2 i i').trans (mul_comm _ _)
  have ist_101 : IsIntegral (⊥ : Subalgebra k L) (φ (x l) / ψ (φ (x l))) := integral_of_all_valuation_overrings _ fun O hO _ => by
    obtain ⟨m, m0, m1⟩ := exists_nonzero_sup_valuation O (a := fun j => ψ (φ (x j))) (Function.ne_iff.2 ⟨l, c0⟩)
    obtain ⟨i, hi⟩ := sum_smul_div_pow_mem hx (p1 m) O hO
    have := map_mem_bounded_family_1 ψ (fun c => ⟨_, def_100 c⟩) (Function.ne_iff.2 ⟨l, c1⟩) (p2 i) O hO
    rw [map_pow ψ, par_102, pow_one, m1] at this
    rw [(div_eq_div_iff c0 m0).2 ((mul_comm _ _).trans ((c2 m l).trans (mul_comm _ _))), ← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hi.trans this) zero_le
  obtain ⟨u, hu⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k
    (minpoly.irreducible (isIntegral_trans (R := k) _ ist_101)))
  refine ⟨u, fun b hb => ?_⟩
  have := auxiliary_height_bound _ (h.div_mem_ratio_adjoin hh hl hb (span_range_le_first_level (Submodule.subset_span ⟨l, rfl⟩)))
  rw [map_div₀, map_div₀, map_div₀, map_div₀, par_102, div_eq_div_iff c0 c1] at this
  rw [Algebra.smul_def, hu, div_mul_eq_mul_div, eq_div_iff c0, ← this, mul_comm]
end

theorem theta_eq_iff_mem_orbit {a : base_field} : (∃ q : ℚ, a = q) ↔ ∀ τ : base_field ≃+* base_field, τ.toRingHom a = a := by
  refine ⟨fun ⟨q, e⟩ τ => by rw [e, map_ratCast], fun h => ?_⟩
  obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) a).2 fun t => h t.toRingEquiv
  exact ⟨q, e.symm.trans (eq_ratCast _ q)⟩
theorem exists_uniform_valuation_bound_of_is_algebraic {x c y : ℕ} (h : c ≤ Q.T 20 y) (h' : y ≤ 3 * x) : x ^ c ≤ T 6 x := flat_local_transfer_1 6 0 ((Le.measure_singleton_eq_zero (le_iterate _ _)).pow (.hei_100 h
  ((((Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (le_iterate _ _))).hei_100 h').add Le.exists_exponential_counting_parameters).pow ((Le.mul (a := 1024) (b := 1024) Le.exists_exponential_counting_parameters Le.exists_exponential_counting_parameters).hei_100 (by norm_num)))))
theorem coordinate_bound_of_growth {L ι κ : Type} [Field L] [Algebra base_field L] [Fintype ι] [Fintype κ] {x : ι → L} {S : Set (MvPolynomial ι base_field)} {R : ℕ}
    (two : 2 ≤ R) (d : AlgebraicCoordinates_1.K.PolynomialGrowthFiltration S R) (t : AlgebraicCoordinates_1.K.Top S x) {A : κ → MvPolynomial ι base_field} (hA : ∀ j, (A j).totalDegree ≤ R) (l : card ι ≤ R) (l' : card κ ≤ R) :
    ∃ I : Finset κ, valuation_tuple_relation base_field (T 6 R) (fun i : I => aeval x (A i)) fun j => aeval x (A j) := by
  obtain ⟨I, -, a, b⟩ := AlgebraicCoordinates_1.K.exists_filtered_section_pair (k := base_field) (fun j => aeval x (A j)) (J := ∅) algebraicIndependent_empty_type
  have n : card I ≤ R := (Fintype.card_subtype_le _).trans l'
  refine ⟨I, a, flat_local_transfer_1 1 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0))), fun j => ?_⟩
  obtain ⟨c, c1, g⟩ := AlgebraicCoordinates_1.K.uniform_lie_comparison.exists_degree_bounded_coordinate_relations ι (Option I)
  have e : (fun o : Option I => aeval x (o.elim (A j) fun i => A i)) = fun o => o.elim (aeval x (A j)) fun i => aeval x (A i) :=
    funext fun o => by cases o <;> rfl
  obtain ⟨χ, x1, deformed_anticommutator, cubic_parameter_bound⟩ := g R S L x (fun o => o.elim (A j) fun i => A i) two d t (fun o => by cases o <;> exact hA _) fun i =>
    (AlgebraicIndependent.option_iff.1 (e ▸ i)).2 (b j)
  exact ⟨χ, x1, deformed_anticommutator.trans (exists_uniform_valuation_bound_of_is_algebraic c1 (by rw [Fintype.card_option]; omega)), e ▸ cubic_parameter_bound⟩

variable {M κ δ k G : ℕ} {D : OrthogonalMatrixSplitting M κ δ} (ok : D.AffineRelationSystem k G)
include ok
theorem den {H : OrthogonalTripotentDecomposition M base_field} {e : ℕ} (h : H.IsHomogeneous e) (l : e ≤ G) (z : ∀ p ∈ D.P G, aeval p H = 0) : H ∈ D.I := by_contra fun n =>
  let ⟨p, a, b⟩ := ok.dense H ⟨n, e, l, h⟩; b (z p a)
theorem exists_independent_descent (l : k ≤ G) (τ : base_field ≃+* base_field) {P : OrthogonalTripotentDecomposition M base_field} (hP : P ∈ D.I) : MvPolynomial.map τ.toRingHom P ∈ D.I := by
  haveI := D.prime
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := base_field) D.I, mem_vanishingIdeal_iff]
  intro v wed_100
  have s := map_aeval_eq_aeval_map_of_compatible τ.toRingHom τ.toRingHom (fun _ => rfl) (x := fun i => τ.symm (v i)) (y := v) fun i => τ.apply_symm_apply _
  rw [← s, map_eq_zero]
  refine ok.cut _ (fun H m d => (map_eq_zero τ.toRingHom).1 ((s H).trans (wed_100 _ ?_))) hP
  rw [← sum_homogeneousComponent H, map_sum]
  refine sum_mem fun j hj => den ok ((homogeneousComponent_isHomogeneous j H).map _)
    ((Nat.le_of_lt_succ (Finset.mem_range.1 hj)).trans (d.trans l)) fun p hp => ?_
  rw [← map_aeval_eq_aeval_map_of_compatible τ.toRingHom τ.toRingHom (fun _ => rfl) fun i => theta_eq_iff_mem_orbit.1 (hp.2.2.1 i) τ, map_eq_zero]
  exact hp.2.1 (D.hom H m j)
theorem top {L : Type} [Field L] [Algebra base_field L] {x : Fin (M + 1) → L} (e : eval_eq_zero_of_mapped_theta_vanishing base_field x = D.I) :
    AlgebraicCoordinates_1.K.Top {P ∈ D.I | P.totalDegree ≤ k} x := ⟨fun _ m => e.ge m.1, fun _ _ _ _ z o _ => minor_rank_le_of_specialization (e.le.trans fun P m => by
  haveI : (eval_eq_zero_of_mapped_theta_vanishing base_field z).IsPrime := RingHom.ker_isPrime _
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := base_field) (eval_eq_zero_of_mapped_theta_vanishing base_field z), mem_vanishingIdeal_iff]
  exact fun v wed_100 => ok.cut v (fun H a b => wed_100 H (o H ⟨a, b⟩)) m)⟩
end ValuedPolynomialAlgebra.ValuationRingExtension_1

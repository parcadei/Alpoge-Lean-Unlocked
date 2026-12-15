module
public import P.EvalPeriodPolynomialSmul_M62682
public import P.QuotientTrdegLe_M62933
public import P.PrimeHeightGeTwoOfDimensionGap_M97562
public import P.ExpLeNormDerivationDivergence_M61779
public import P.DifferentialIdealEqTop_M88567
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

section Dimension

private theorem krull_dim_le_of_integral_injective (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] : ringKrullDim A ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum A => (⟨P.asIdeal.under R, inferInstance⟩ : PrimeSpectrum R))
    fun _ _ hPQ => Ideal.IsIntegral.under_lt_under (R := R) hPQ

private theorem krull_dim_le_of_integral_injective_1 (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] (h : Function.Injective (algebraMap R A)) :
    ringKrullDim R ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := A) l.head.asIdeal ⊥
    (Ideal.comap_bot_le_of_injective _ h)
  have : Q.LiesOver l.head.asIdeal := ⟨hQl.symm⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

private theorem krull_dim_le_of_trdeg_le (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : Algebra.trdeg k A ≤ m) : ringKrullDim A ≤ m := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have hs : s ≤ m := by
    have hx := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
    have := hx.cardinalMk_le_trdeg.trans h
    simpa using this
  calc ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) k) := krull_dim_le_of_integral_injective _ _
    _ = s := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ m := by exact_mod_cast hs

private theorem le_krull_dim_of_le_trdeg (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : (m : Cardinal) ≤ Algebra.trdeg k A) :
    (m : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have trace_bound_of_entry_bounds := trdeg_add_eq (R := k) (S := MvPolynomial (Fin s) k) (A := A)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A), add_zero, MvPolynomial.trdeg_of_isDomain] at trace_bound_of_entry_bounds
  have hs : m ≤ s := by
    have := h.trans trace_bound_of_entry_bounds.ge
    simpa using this
  calc (m : WithBot ℕ∞) ≤ s := by exact_mod_cast hs
    _ = ringKrullDim (MvPolynomial (Fin s) k) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ ringKrullDim A := krull_dim_le_of_integral_injective_1  _ _ hinj

end Dimension

section Jacobian

variable {k L H ι : Type*} [Field k] [CommRing L] [CommRing H] [Algebra k L] [Algebra L H]
  [Algebra k H] [IsScalarTower k L H]

private theorem derivation_mv_polynomial_aeval [Fintype ι] (D : Derivation L H H) (x : ι → H) (p : MvPolynomial ι k) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply k L H, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X]
    simp only [Derivation.leibniz, map_mul, map_add, pderiv_X, aeval_X, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    simp only [apply_ite (aeval x), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring_nf

private theorem algebraic_independent_of_det_ne_zero_1 [CharZero k] [IsDomain H] [Fintype ι] [DecidableEq ι]
    (x : ι → H) (d : ι → Derivation L H H) (dif_105 : (Matrix.of fun s t => d t (x s)).det ≠ 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_injective_aeval]
  refine (RingHom.injective_iff_ker_eq_bot (aeval (R := k) x).toRingHom).mpr ?_
  by_contra eva_108
  have hstab : ∀ i, ∀ p ∈ RingHom.ker (aeval (R := k) x).toRingHom,
      pderiv i p ∈ RingHom.ker (aeval (R := k) x).toRingHom := by
    intro i p hp
    rw [RingHom.mem_ker] at hp ⊢
    change aeval x p = 0 at hp
    change aeval x (pderiv i p) = 0
    set J : Matrix ι ι H := Matrix.of fun s t => d t (x s) with blo_104
    set v : ι → H := fun s => aeval x (pderiv s p) with wed_100
    have h_le_771 : Matrix.vecMul v J = 0 := by
      funext t
      have h := derivation_mv_polynomial_aeval (d t) x p
      rw [hp, map_zero] at h
      simp only [Matrix.vecMul, dotProduct, blo_104, Matrix.of_apply, Pi.zero_apply, wed_100]
      exact h.symm
    have h2 : J.det • v = 0 := by
      have h3 := congrArg (fun w => Matrix.vecMul w J.adjugate) h_le_771
      simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul] at h3
      rwa [Matrix.vecMul_smul, Matrix.vecMul_one] at h3
    have h4 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h4
    exact h4.resolve_left dif_105
  have h1 := (Ideal.eq_top_iff_one _).mp (CoordinateRings.differential_ideal_eq_top _ hstab eva_108)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end Jacobian

section DifferentialExactness

variable {g : ℕ}

private theorem period_degree_zero_polynomial (d : ℕ) : period_degree_condition d (0 : polynomial_index_space_1 g) :=
  ⟨0, fun x => by simp⟩

private theorem period_degree_one_polynomial : period_degree_condition 0 (1 : polynomial_index_space_1 g) := by
  simpa using constant_has_degree_zero (g := g) 1

private theorem period_degree_pow_2 {d : ℕ} {F : polynomial_index_space_1 g} (hF : period_degree_condition d F) (n : ℕ) :
    period_degree_condition (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using period_degree_one_polynomial (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem period_degree_aeval_monomial {σ : Type*} {w : σ → ℕ} {v : σ → polynomial_index_space_1 g}
    (wed_100 : ∀ s, period_degree_condition (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    period_degree_condition (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : period_degree_condition (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using period_degree_one_polynomial (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (period_degree_pow_2 (wed_100 a) (u a)).mul ih
  have hc : period_degree_condition 0 (algebraMap ℚ (polynomial_index_space_1 g) c) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (polynomial_index_space_1 g)]
    exact constant_has_degree_zero _
  simpa using hc.mul h

private theorem period_degree_aeval_weighted {σ : Type*} {w : σ → ℕ} {v : σ → polynomial_index_space_1 g}
    (wed_100 : ∀ s, period_degree_condition (w s) (v s)) {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsWeightedHomogeneous w m) : period_degree_condition m (aeval v p) := by
  classical
  rw [p.as_sum, map_sum]
  refine Finset.sum_induction _ (period_degree_condition m) (fun _ _ h₁ h₂ => h₁.add h₂)
    (period_degree_zero_polynomial m) ?_
  intro u hu
  rw [← hp (mem_support_iff.mp hu)]
  exact period_degree_aeval_monomial wed_100 u _

private theorem sum_weighted_homogeneous_components {σ : Type*} (w : σ → ℕ) (p : MvPolynomial σ ℚ) :
    ∑ m ∈ p.support.image (Finsupp.weight w), weightedHomogeneousComponent w m p = p := by
  classical
  have hsub : (Function.support fun m => weightedHomogeneousComponent w m p) ⊆
      ((p.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro m hm
    by_contra hmt
    exact hm (weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hmt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdm⟩)))
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem aeval_weighted_component_eq_zero_1 {σ : Type*} {w : σ → ℕ}
    {v : σ → polynomial_index_space_1 g} (wed_100 : ∀ s, period_degree_condition (w s) (v s)) {p : MvPolynomial σ ℚ}
    (hp : aeval v p = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m p) = 0 := by
  classical
  set s := p.support.image (Finsupp.weight w)
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k p) = 0 := by
      rw [← map_sum, sum_weighted_homogeneous_components, hp]
    exact period_degree_condition.integral_relation_of_relatively_closed
      (fun k _ => period_degree_aeval_weighted wed_100 (weightedHomogeneousComponent_isWeightedHomogeneous k p))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end DifferentialExactness

section Degenerate

variable {g' M : ℕ}

private theorem period_degree_specialize_action_var (s : level_index (g' + 1) M) (j : Fin (g' + 1))
    (o : Option (Der_100 (g' + 1) M)) :
    period_degree_condition (optional_characteristic_index (g' + 1) M o) (coordinate_specialization_3 M j (level_polynomial_action s (X o))) := by
  cases o with
  | none =>
    simpa [level_polynomial_action, coordinate_specialization_3, optional_characteristic_index] using constant_has_degree_zero (g := g') (residue_character_component M)
  | some a =>
    have h1 : period_degree_condition 0 (algebraMap ℂ (polynomial_index_space_1 g') (residue_character_component M) ^ (s.2 a : ℕ)) := by
      rw [← map_pow]
      exact constant_has_degree_zero _
    have h2 : period_degree_condition 1 (if ((s.1 a).1 j : ℕ) = 0 then theta_constant M ((s.1 a).erase j) else 0) := by
      split_ifs
      · exact theta_constant_period_degree M _
      · exact period_degree_zero_polynomial 1
    simpa [level_polynomial_action, coordinate_specialization_3, optional_characteristic_index] using h1.mul h2

private theorem specialize_weighted_component_eq_zero (s : level_index (g' + 1) M) (j : Fin (g' + 1))
    {r : polynomial_data_type (g' + 1) M} (hr : coordinate_specialization_3 M j (level_polynomial_action s r) = 0) (m : ℕ) :
    coordinate_specialization_3 M j (level_polynomial_action s (weightedHomogeneousComponent (optional_characteristic_index (g' + 1) M) m r)) = 0 := by
  have hφ := MvPolynomial.aeval_unique ((coordinate_specialization_3 M j).comp (level_polynomial_action s))
  have hr' : ((coordinate_specialization_3 M j).comp (level_polynomial_action s)) r = 0 := hr
  rw [hφ] at hr'
  have := aeval_weighted_component_eq_zero_1
    (fun o => period_degree_specialize_action_var s j o) hr' m
  change ((coordinate_specialization_3 M j).comp (level_polynomial_action s)) _ = 0
  rw [hφ]
  exact this

private theorem coordinate_specialization_eq_comp (j : Fin (g' + 1)) :
    coordinate_specialization_3 M j = (polynomial_index_hom g' M).comp (aeval fun o : Option (Der_100 (g' + 1) M) =>
      o.elim (X none) fun a => if (a.1 j : ℕ) = 0 then X (some (a.erase j)) else 0) := by
  refine MvPolynomial.algHom_ext fun o => ?_
  cases o with
  | none => simp [coordinate_specialization_3, polynomial_index_hom]
  | some a =>
    by_cases h : (a.1 j : ℕ) = 0 <;> simp [coordinate_specialization_3, polynomial_index_hom, h]

private theorem specialization_mem_rational_subalgebra (j : Fin (g' + 1)) (r : polynomial_data_type (g' + 1) M) :
    coordinate_specialization_3 M j r ∈ rational_polynomial_subalgebra g' M := by
  rw [coordinate_specialization_eq_comp]
  exact polynomial_index_mem_subalgebra M _

end Degenerate

private theorem card_upper_triangular_indices_1 (g : ℕ) : Fintype.card (upper_triangular_indices g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem card_polynomial_grid_succ (g' : ℕ) :
    Fintype.card (polynomial_grid (g' + 1)) = Fintype.card (polynomial_grid g') + (g' + 1) := by
  simp only [Fintype.card_option, card_upper_triangular_indices_1]
  have h : (g' + 1) * (g' + 1 + 1) = g' * (g' + 1) + (g' + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ two_pos]
  ring

private theorem exists_frame_index_ne_zero {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∃ f : Frame g M, frame_index M f ≠ 0 := by
  obtain ⟨K, -, blo_104⟩ := exp_le_norm_derivation_divergence g hL.pos_of_finite_size
  obtain ⟨C, hC, h_le_3681⟩ := blo_104 M hL.localized_indicator_weight_sub_eq hL.matrix_bound_of_finite_size
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.matrix_size_of_le le_rfl (symmetric_matrix_of_upper t) ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (h_le_3681 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, derivation_divergence M (Γ.act (symmetric_matrix_of_upper t)) f ≠ 0 := by
    by_contra! h0
    have h_loc_23187 : derivation_divergence M (Γ.act (symmetric_matrix_of_upper t)) = 0 := funext h0
    rw [h_loc_23187, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := exists_siegel_lift_with_value hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h := frame_index_apply M f x
  rw [h0, hx, hx1, one_pow, one_mul] at h
  exact h.symm

private theorem algebraic_independent_theta_of_frame {g M : ℕ} (f : Frame g M) (hf : frame_index M f ≠ 0) :
    AlgebraicIndependent ℚ fun t => theta_constant M (f t) := by
  classical
  refine algebraic_independent_of_det_ne_zero_1 (L := ℂ) _
    (fun t => AnalyticHypotheses.holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1)) fun h0 => hf ?_
  have h1 : AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian (fun t => theta_constant M (f t)) = 0 := by
    rw [AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian]
    convert h0
  simp [frame_index, combine_polynomial_indices, h1]

private theorem weighted_specialization_criterion (hB : dedekind_fiber.prime_height_ge_two_of_dimension_gap) {g' M : ℕ} (hg' : 1 ≤ g')
    (h_loc_1568 : ∀ r : level_index (g' + 1) M → Fin (g' + 1) → polynomial_data_type (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (optional_characteristic_index (g' + 1) M) d) →
        (∀ s j, coordinate_specialization_3 M j (level_polynomial_action s (r s j)) = 0) →
        (⟨polynomial_index_hom (g' + 1) M (∏ s, ∏ j, r s j), polynomial_index_mem_subalgebra M _⟩ : rational_polynomial_subalgebra (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : Der_100 (g' + 1) 2 → Der_100 (g' + 1) M //
            derivation_index_compatibility σ} => rank_reindex_matrix M σ.1)).radical)
    (trace_bound_of_entry_bounds : level_algebraic_relation_condition (g' + 1) M) (h_loc_1143 : level_algebraic_relation_condition g' M)
    (f : Frame (g' + 1) M) (hf : frame_index M f ≠ 0) (P : WeightedGenerators (g' + 1) M)
    (Q : Ideal P.ring) (hQ : Q.IsPrime)
    (h_loc_111 : ∀ σ, derivation_index_compatibility σ → ∀ x : P.ring,
      (x : relative_polynomial (g' + 1)) = algebraMap (polynomial_index_space_1 (g' + 1)) (relative_polynomial (g' + 1)) (rank_reindex_matrix M σ).1 →
        x ∈ Q) :
    2 ≤ Q.height := by
  classical
  set ι := IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 (g' + 1)) (relative_polynomial (g' + 1)) with hι
  have orbit_height : ∀ F ∈ rational_polynomial_subalgebra (g' + 1) M, ι F ∈ P.ring := fun F hF =>
    P.le_adjoin_generators (Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩)
  let Θ : polynomial_data_type (g' + 1) M →ₐ[ℚ] P.ring :=
    (ι.comp (polynomial_index_hom (g' + 1) M)).codRestrict P.ring fun r => orbit_height _ (polynomial_index_mem_subalgebra M r)
  let S : Subalgebra ℚ P.ring := Θ.range
  let weight_stage : polynomial_data_type (g' + 1) M →ₐ[ℚ] S := Θ.rangeRestrict
  have h_loc_22141 : Function.Surjective weight_stage := Θ.rangeRestrict_surjective
  have h_loc_6425 : ∀ a : Der_100 (g' + 1) M, relative_polynomial_of_rank M a ∈ P.ring := fun a =>
    Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
  let θ' : Der_100 (g' + 1) M → P.ring := fun a => ⟨relative_polynomial_of_rank M a, h_loc_6425 a⟩
  have h_mem_1539 : ∀ a, θ' a ∈ S := fun a =>
    ⟨X (some a), Subtype.ext (by simp [Θ, θ', polynomial_index_hom, relative_polynomial_of_rank, ι])⟩
  have : Algebra.FiniteType ℚ P.ring := Algebra.FiniteType.adjoin_of_finite (Set.finite_range P.standard_monomial)
  have : Algebra.FiniteType ℚ S := Algebra.FiniteType.of_surjective weight_stage h_loc_22141
  have h_loc_23485 : ∀ p : MvPolynomial (Der_100 (g' + 1) M) ℤ,
      eval₂Hom (Int.castRingHom P.ring) θ' p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p a hp => simpa using mul_mem hp (h_mem_1539 a)
  let φ : MvPolynomial (Der_100 (g' + 1) M) ℤ →+* S :=
    (eval₂Hom (Int.castRingHom P.ring) θ').codRestrict S h_loc_23485
  have hφ : P.ring.val.toRingHom.comp ((algebraMap S P.ring).comp φ) =
      eval₂Hom (Int.castRingHom (relative_polynomial (g' + 1))) (relative_polynomial_of_rank M) :=
    MvPolynomial.ringHom_ext (fun n => by simp [φ]) (fun a => by simp [φ, θ'])
  have : Algebra.IsIntegral S P.ring := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := x
    change y ∈ Algebra.adjoin ℚ (Set.range P.standard_monomial) at hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      cases i with
      | inl a => exact isIntegral_algebraMap (x := (⟨θ' a, h_mem_1539 a⟩ : S))
      | inr e =>
        obtain ⟨q, hq, tan_101⟩ := P.integral e
        refine ⟨q.map φ, hq.map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        apply Subtype.val_injective
        have h := Polynomial.hom_eval₂ q ((algebraMap S P.ring).comp φ) P.ring.val.toRingHom
          ⟨P.standard_monomial (Sum.inr e), Algebra.subset_adjoin ⟨Sum.inr e, rfl⟩⟩
        rw [hφ] at h
        exact h.trans tan_101
    | algebraMap q => exact isIntegral_algebraMap (x := algebraMap ℚ S q)
    | add a b ha hb iha ihb => exact iha.add ihb
    | mul a b ha hb iha ihb => exact iha.mul ihb
  have hind : AlgebraicIndependent ℚ fun t => weight_stage (X (some (f t))) := by
    have h := (algebraic_independent_theta_of_frame f hf).map' (f := ι) (IsFractionRing.injective _ _)
    refine AlgebraicIndependent.of_comp (P.ring.val.comp S.val) ?_
    convert h using 1
    funext t
    change ι (polynomial_index_hom (g' + 1) M (X (some (f t)))) = ι (theta_constant M (f t))
    simp [polynomial_index_hom]
  have hei_109 : (Fintype.card (polynomial_grid (g' + 1)) : WithBot ℕ∞) ≤ ringKrullDim S := by
    refine le_krull_dim_of_le_trdeg ℚ S ?_
    simpa using hind.cardinalMk_le_trdeg
  have height_linear_forms_le : ringKrullDim S ≤ Fintype.card (polynomial_grid (g' + 1)) :=
    krull_dim_le_of_trdeg_le ℚ S
      ((trdeg_le_of_injective S.val Subtype.val_injective).trans (P.trdeg_le_card_grid trace_bound_of_entry_bounds))
  have := hQ
  have key : ∃ (s : level_index (g' + 1) M) (j : Fin (g' + 1)),
      ∀ r, coordinate_specialization_3 M j (level_polynomial_action s r) = 0 → Θ r ∈ Q := by
    by_contra hcon
    push Not at hcon
    have hhom : ∀ s j, ∃ r : polynomial_data_type (g' + 1) M, (∃ d, r.IsWeightedHomogeneous (optional_characteristic_index (g' + 1) M) d) ∧
        coordinate_specialization_3 M j (level_polynomial_action s r) = 0 ∧ Θ r ∉ Q := by
      intro s j
      obtain ⟨r, hr0, h_ne_zero_839⟩ := hcon s j
      by_contra! szp_100
      apply h_ne_zero_839
      rw [← sum_weighted_homogeneous_components (optional_characteristic_index (g' + 1) M) r, map_sum]
      exact Ideal.sum_mem _ fun m _ =>
        szp_100 _ ⟨m, weightedHomogeneousComponent_isWeightedHomogeneous m r⟩
          (specialize_weighted_component_eq_zero s j hr0 m)
    choose r h_loc_1577 hr0 h_ne_zero_839 using hhom
    obtain ⟨n, hn⟩ := h_loc_1568 r h_loc_1577 hr0
    let ψ : rational_polynomial_subalgebra (g' + 1) M →ₐ[ℚ] P.ring :=
      (ι.comp (rational_polynomial_subalgebra (g' + 1) M).val).codRestrict P.ring fun F => orbit_height _ F.2
    have hlo_136 : Ideal.span (Set.range fun σ : {σ : Der_100 (g' + 1) 2 → Der_100 (g' + 1) M //
        derivation_index_compatibility σ} => rank_reindex_matrix M σ.1) ≤ Q.comap ψ := by
      rw [Ideal.span_le]
      rintro _ ⟨σ, rfl⟩
      exact h_loc_111 σ.1 σ.2 _ rfl
    have ten_101 := hlo_136 hn
    rw [Ideal.mem_comap, map_pow] at ten_101
    have height_bound_prod := hQ.mem_of_pow_mem n ten_101
    have heq : ψ ⟨polynomial_index_hom (g' + 1) M (∏ s, ∏ j, r s j), polynomial_index_mem_subalgebra M _⟩ =
        ∏ s, ∏ j, Θ (r s j) := by
      change Θ (∏ s, ∏ j, r s j) = _
      simp only [map_prod]
    rw [heq] at height_bound_prod
    obtain ⟨s, -, hs⟩ := Ideal.IsPrime.prod_mem_iff.mp height_bound_prod
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hs
    exact h_ne_zero_839 s j hj
  obtain ⟨s, j, hsj⟩ := key
  let Ψ := (coordinate_specialization_3 M j).comp (level_polynomial_action s)
  let I : Ideal S := (RingHom.ker Ψ).map weight_stage
  have hIQ : I.map (algebraMap S P.ring) ≤ Q := by
    change ((RingHom.ker Ψ).map weight_stage).map (algebraMap S P.ring) ≤ Q
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro r hr
    exact hsj r hr
  have hquot : ringKrullDim (S ⧸ I) ≤ ringKrullDim (polynomial_data_type (g' + 1) M ⧸ RingHom.ker Ψ) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift (RingHom.ker Ψ) ((Ideal.Quotient.mk I).comp weight_stage.toRingHom)
        fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
      (Ideal.Quotient.lift_surjective_of_surjective (I := RingHom.ker Ψ) _
        (Ideal.Quotient.mk_surjective.comp h_loc_22141))
  have h_loc_8696 : ∀ q : polynomial_data_type (g' + 1) M ⧸ RingHom.ker Ψ, Ideal.kerLiftAlg Ψ q ∈ rational_polynomial_subalgebra g' M := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact specialization_mem_rational_subalgebra j _
  let h_loc_7724 := (Ideal.kerLiftAlg Ψ).codRestrict (rational_polynomial_subalgebra g' M) h_loc_8696
  have h_loc_20096 : Function.Injective h_loc_7724 := fun a b h =>
    Ideal.kerLiftAlg_injective Ψ (congrArg Subtype.val h)
  have : Nontrivial (polynomial_data_type (g' + 1) M ⧸ RingHom.ker Ψ) := RingHom.domain_nontrivial h_loc_7724.toRingHom
  have h_loc_24743 : ringKrullDim (polynomial_data_type (g' + 1) M ⧸ RingHom.ker Ψ) ≤ Fintype.card (polynomial_grid g') :=
    krull_dim_le_of_trdeg_le ℚ _ ((trdeg_le_of_injective h_loc_7724 h_loc_20096).trans h_loc_1143)
  have hcard := card_polynomial_grid_succ g'
  have hdim : ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S := by
    calc ringKrullDim (S ⧸ I) + 2 ≤ (Fintype.card (polynomial_grid g') : WithBot ℕ∞) + 2 := by
          gcongr
          exact hquot.trans h_loc_24743
      _ ≤ Fintype.card (polynomial_grid (g' + 1)) := by
          rw [hcard]
          norm_cast
          omega
      _ ≤ ringKrullDim S := hei_109
  have hI : I ≠ ⊥ := by
    intro hI0
    have h1 : ringKrullDim (S ⧸ I) = ringKrullDim S := by
      rw [hI0]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)
    have h2 : ringKrullDim S = Fintype.card (polynomial_grid (g' + 1)) := le_antisymm height_linear_forms_le hei_109
    rw [h1, h2] at hdim
    norm_cast at hdim
    omega
  exact hB ℚ S P.ring I Subtype.val_injective hI hdim Q hQ hIQ

theorem WeightedGenerators.prime_fiber_derivation_compatibility (hB : dedekind_fiber.prime_height_ge_two_of_dimension_gap) {g M : ℕ} {c : ℝ}
    (hg : 2 ≤ g) (hL : finite_size_condition g c M) (hF : ∀ g' ≤ g, derivation_rank_condition g' M) :
    ∀ (P : WeightedGenerators g M) (Q : Ideal P.ring), Q.IsPrime →
      (∀ σ, derivation_index_compatibility σ → ∀ x : P.ring,
        (x : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ).1 → x ∈ Q) →
      2 ≤ Q.height := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  intro P Q hQ h_loc_111
  obtain ⟨f, eq_zero_of_rat_mul_integral⟩ := exists_frame_index_ne_zero hL
  exact weighted_specialization_criterion hB (by omega) (exists_weighted_homogeneous_family (by omega) hL hF)
    (hF (g' + 1) le_rfl).2.1 (hF g' (by omega)).2.1 f eq_zero_of_rat_mul_integral P Q hQ h_loc_111

theorem WeightedGenerators.derivation_frame_compatibility (hB : dedekind_fiber.prime_height_ge_two_of_dimension_gap) (hr : complex_matrix_condition) (hf : eventual_level_conditions_at_multiples_of_four)
    {g : ℕ} (hg : 2 ≤ g) : ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∀ (P : WeightedGenerators g M)
      (Q : Ideal P.ring), Q.IsPrime →
        (∀ σ, derivation_index_compatibility σ → ∀ x : P.ring,
          (x : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ).1 → x ∈ Q) →
        2 ≤ Q.height := by
  obtain ⟨c, M₁, hM₁⟩ := eventually_finite_size_of_matrix_condition hr g
  choose N hN using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup N), fun M hM h_loc_3537 h4 => ?_⟩
  refine WeightedGenerators.prime_fiber_derivation_compatibility hB hg (hM₁ M (le_of_max_le_left h_loc_3537) hM h4)
    fun g' hg' => hN g' M hM ?_ h4
  exact (Finset.le_sup (Finset.mem_range.mpr (by omega))).trans (le_of_max_le_right h_loc_3537)

end w_arith.AbelianHeights_1

import P.ExistsComplexLatticeRealization_M71681

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open Function

section h_arg_5027

variable {k : Type} [Field k]

theorem lattice_parameter_mem_finite_subring : exists_complex_lattice_realization k ∈ finite_place_subring (exists_complex_lattice_realization k) :=
  (mem_integralClosure_iff _ _).2 (isIntegral_algebraMap (R := Algebra.adjoin k {exists_complex_lattice_realization k})
    (x := ⟨exists_complex_lattice_realization k, Algebra.self_mem_adjoin_singleton k _⟩))

theorem constant_mem_finite_place_subring {c : field_extension_type k} (hc : IsAlgebraic k c) :
    c ∈ finite_place_subring (exists_complex_lattice_realization k) :=
  (mem_integralClosure_iff _ _).2 (hc.isIntegral.tower_top (A := Algebra.adjoin k {exists_complex_lattice_realization k}))

theorem algebra_map_eq_aeval :
    algebraMap (Polynomial k) (field_extension_type k) = (Polynomial.aeval (exists_complex_lattice_realization k)).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (field_extension_type k), RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    simp
  · simp [exists_complex_lattice_realization, IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (field_extension_type k),
      RatFunc.algebraMap_X]

theorem coe_aeval_eq_aeval (x : finite_place_subring (exists_complex_lattice_realization k)) (f : Polynomial k) :
    ((Polynomial.aeval x f : finite_place_subring (exists_complex_lattice_realization k)) : field_extension_type k) =
      Polynomial.aeval (x : field_extension_type k) f := by
  simpa using (Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom k (finite_place_subring (exists_complex_lattice_realization k)) (field_extension_type k)) x f).symm

theorem integral_over_polynomial {y : field_extension_type k} (hy : y ∈ finite_place_subring (exists_complex_lattice_realization k)) :
    IsIntegral (Polynomial k) y := by
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := (mem_integralClosure_iff _ _).1 hy
  let ψ : Polynomial k →ₐ[k] Algebra.adjoin k {exists_complex_lattice_realization k} :=
    Polynomial.aeval ⟨exists_complex_lattice_realization k, Algebra.self_mem_adjoin_singleton k _⟩
  have hψ : Surjective ψ := by
    rintro ⟨r, hr⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨h, rfl⟩ := hr
    exact ⟨h, Subtype.ext (by simp [ψ, Polynomial.aeval_subalgebra_coe])⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective ψ.toRingHom hψ p)) projection_intertwines_matrix
  refine ⟨q, hqm, ?_⟩
  have hcomp : algebraMap (Polynomial k) (field_extension_type k) =
      (algebraMap (Algebra.adjoin k {exists_complex_lattice_realization k}) (field_extension_type k)).comp ψ.toRingHom := by
    rw [algebra_map_eq_aeval]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  rw [hcomp, ← Polynomial.eval₂_map, hq]
  exact hp

theorem automorphism_mem_finite_place_subring (τ : field_extension_type k →+* field_extension_type k)
    (hk : ∀ c : k, τ (algebraMap k _ c) = algebraMap k _ c) (ht : τ (exists_complex_lattice_realization k) = exists_complex_lattice_realization k) :
    ∀ x ∈ finite_place_subring (exists_complex_lattice_realization k), τ x ∈ finite_place_subring (exists_complex_lattice_realization k) := by
  have hR : ∀ r ∈ Algebra.adjoin k {exists_complex_lattice_realization k}, τ r = r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ht
    | algebraMap c => exact hk c
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  intro x hx
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := (mem_integralClosure_iff _ _).1 hx
  refine (mem_integralClosure_iff _ _).2 ⟨p, projection_intertwines_matrix, ?_⟩
  have hc : τ.comp (algebraMap (Algebra.adjoin k {exists_complex_lattice_realization k}) (field_extension_type k)) = algebraMap _ _ := by
    ext r; exact hR r.1 r.2
  rw [← hc, ← Polynomial.hom_eval₂, hp, map_zero]

theorem algebraic_mem_prime_eq_zero {P : Ideal (finite_place_subring (exists_complex_lattice_realization k))} (hP : P ≠ ⊤)
    {z : finite_place_subring (exists_complex_lattice_realization k)} (hz : IsAlgebraic k (z : field_extension_type k)) (h_loc_3506 : z ∈ P) : z = 0 := by
  by_contra h
  have h_loc_8439 : (z : field_extension_type k) ≠ 0 := fun h' => h (Subtype.ext h')
  have hinv := constant_mem_finite_place_subring hz.inv
  exact hP (Ideal.eq_top_of_isUnit_mem P h_loc_3506
    (IsUnit.of_mul_eq_one (a := z) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h_loc_8439))))

theorem frobenius_alg_hom_pow_apply [Fintype k] {R : Type} [CommRing R] [Algebra k R] (n : ℕ)
    (x : R) : ((FiniteField.frobeniusAlgHom k R).toRingHom ^ n) x = x ^ (Fintype.card k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RingHom.coe_pow] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    simp [← pow_mul, pow_succ]

end h_arg_5027

section h_arg_4913

variable {k : Type} [Field k]

theorem exists_integral_minpoly (k : Type) [Field k] (N : ℕ) :
    ∃ f : Fin N → Polynomial k, Injective f ∧
      ∀ i, ∃ b : field_extension_type k, IsIntegral k b ∧ f i = minpoly k b := by
  let A : Set (field_extension_type k) := {b | IsIntegral k b}
  let M : Set (Polynomial k) := (fun b => minpoly k b) '' A
  have hA : A.Infinite := by
    have : IsAlgClosed (algebraicClosure k (field_extension_type k)) :=
      (inferInstance : IsAlgClosure k (algebraicClosure k (field_extension_type k))).isAlgClosed
    have hsub : Set.range (fun x : algebraicClosure k (field_extension_type k) => (x : field_extension_type k)) ⊆ A := by
      rintro _ ⟨x, rfl⟩
      exact (mem_algebraicClosure_iff.1 x.2).isIntegral
    exact Set.Infinite.mono hsub (Set.infinite_range_of_injective Subtype.val_injective)
  have hM : M.Infinite := by
    intro hfin
    apply hA
    refine (hfin.biUnion fun f _ => f.rootSet_finite (field_extension_type k)).subset ?_
    intro b hb
    simp only [Set.mem_iUnion]
    refine ⟨minpoly k b, ⟨b, hb, rfl⟩, ?_⟩
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hb, minpoly.aeval k b⟩
  let e := hM.natEmbedding
  refine ⟨fun i => (e i.val).1, fun i j h => Fin.ext (e.injective (Subtype.ext h)), fun i => ?_⟩
  obtain ⟨b, hb, hbe⟩ := (e i.val).2
  exact ⟨b, hb, hbe.symm⟩

theorem map_polynomial_mem_prime {f : Polynomial k} (hf : 0 < f.natDegree) :
    ∃ P : Ideal (finite_place_subring (exists_complex_lattice_realization k)), P.IsMaximal ∧
      Polynomial.aeval (⟨exists_complex_lattice_realization k, lattice_parameter_mem_finite_subring⟩ : finite_place_subring (exists_complex_lattice_realization k)) f ∈ P := by
  let local_pair_relation := Algebra.adjoin k {exists_complex_lattice_realization k}
  let t0 : local_pair_relation := ⟨exists_complex_lattice_realization k, Algebra.self_mem_adjoin_singleton k _⟩
  have trace_bound_of_entry_bounds : Transcendental k (exists_complex_lattice_realization k) := by
    unfold exists_complex_lattice_realization
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (field_extension_type k)).injective]
    exact RatFunc.transcendental_X
  have h_loc_6260 : ¬ IsUnit (Polynomial.aeval t0 f) := by
    rintro ⟨u, hu⟩
    obtain ⟨h, hh⟩ : ∃ h : Polynomial k, Polynomial.aeval (exists_complex_lattice_realization k) h = ((u⁻¹ : local_pair_relationˣ) : local_pair_relation) := by
      have := ((u⁻¹ : local_pair_relationˣ) : local_pair_relation).2
      change _ ∈ Algebra.adjoin k {exists_complex_lattice_realization k} at this
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      obtain ⟨h, hh⟩ := this
      exact ⟨h, hh⟩
    have h1 : Polynomial.aeval (exists_complex_lattice_realization k) (f * h - 1) = 0 := by
      have hmul : ((u : local_pair_relation) * ((u⁻¹ : local_pair_relationˣ) : local_pair_relation)) = 1 := u.mul_inv
      rw [hu] at hmul
      have hc := congrArg Subtype.val hmul
      rw [map_sub, map_mul, map_one, hh, ← sub_eq_zero.2 hc]
      simp [t0, local_pair_relation, Polynomial.aeval_subalgebra_coe]
    have h2 : f * h - 1 = 0 := by
      by_contra eva_108
      exact trace_bound_of_entry_bounds ⟨_, eva_108, h1⟩
    have h3 : IsUnit f := IsUnit.of_mul_eq_one h (sub_eq_zero.1 h2)
    have := Polynomial.natDegree_eq_zero_of_isUnit h3
    omega
  obtain ⟨P0, hP0, h_loc_23799⟩ := Ideal.exists_le_maximal (Ideal.span {Polynomial.aeval t0 f})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := finite_place_subring (exists_complex_lattice_realization k)) P0 (by
      intro x hx
      have hx0 : x = 0 := Subtype.ext (by
        have := congrArg Subtype.val ((RingHom.mem_ker).1 hx)
        exact this)
      rw [hx0]; exact P0.zero_mem)
  refine ⟨Q, hQ, ?_⟩
  have hmem : Polynomial.aeval t0 f ∈ Q.under local_pair_relation := hQP ▸ h_loc_23799 (Ideal.subset_span rfl)
  have heq : algebraMap local_pair_relation (finite_place_subring (exists_complex_lattice_realization k)) (Polynomial.aeval t0 f) =
      Polynomial.aeval (⟨exists_complex_lattice_realization k, lattice_parameter_mem_finite_subring⟩ : finite_place_subring (exists_complex_lattice_realization k)) f := by
    apply Subtype.ext
    rw [coe_aeval_eq_aeval]
    simp [t0, local_pair_relation, Polynomial.aeval_subalgebra_coe]
  rw [← heq]
  exact hmem

theorem minpoly_nat_degree_le_finrank (E : IntermediateField (RatFunc k) (field_extension_type k))
    [FiniteDimensional (RatFunc k) E] {y : field_extension_type k} (h_loc_18099 : y ∈ E)
    (hyi : IsIntegral (Polynomial k) y) :
    (minpoly (Polynomial k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) hyi
  have h2 : (minpoly (RatFunc k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
    rw [← IntermediateField.minpoly_eq (⟨y, h_loc_18099⟩ : E)]
    exact minpoly.natDegree_le _
  rwa [h1, Polynomial.natDegree_map_eq_of_injective
    (IsFractionRing.injective (Polynomial k) (RatFunc k))] at h2

end h_arg_4913

section h_arg_2155

variable {k : Type} [Field k]

theorem eval_mapped_relation_eq_zero (y : finite_place_subring (exists_complex_lattice_realization k)) (g : Polynomial (Polynomial k))
    (hg : Polynomial.aeval (y : field_extension_type k) g = 0) :
    g.eval₂ (Polynomial.aeval (⟨exists_complex_lattice_realization k, lattice_parameter_mem_finite_subring⟩ : finite_place_subring (exists_complex_lattice_realization k))).toRingHom y
      = 0 := by
  apply Subtype.ext
  have hc : (algebraMap (finite_place_subring (exists_complex_lattice_realization k)) (field_extension_type k)).comp
      (Polynomial.aeval (⟨exists_complex_lattice_realization k, lattice_parameter_mem_finite_subring⟩ : finite_place_subring (exists_complex_lattice_realization k))).toRingHom =
      algebraMap (Polynomial k) (field_extension_type k) := by
    rw [algebra_map_eq_aeval]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C]
      rfl
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X]
      rfl
  have := Polynomial.hom_eval₂ g
    (Polynomial.aeval (⟨exists_complex_lattice_realization k, lattice_parameter_mem_finite_subring⟩ : finite_place_subring (exists_complex_lattice_realization k))).toRingHom
    (algebraMap (finite_place_subring (exists_complex_lattice_realization k)) (field_extension_type k)) y
  rw [hc] at this
  exact this.trans hg

theorem monic_relation_at_prime [Fintype k] {F : Type} [Field F] [Algebra k F]
    (f : Polynomial k) (eq_zero_of_rat_mul_integral : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A) (b z : F)
    (hb : Polynomial.aeval b f = 0) (g : Polynomial (Polynomial k)) (hgm : g.Monic)
    (h_mem_12 : g.natDegree ≤ D) (hz : g.eval₂ (Polynomial.aeval b).toRingHom z = 0) :
    z ^ (Fintype.card k ^ (A * D).factorial) = z := by
  classical
  have pri_105 : IsIntegral k b := (show IsAlgebraic k b from ⟨f, eq_zero_of_rat_mul_integral, hb⟩).isIntegral
  let constraint_indicator_product := IntermediateField.adjoin k {b}
  have : FiniteDimensional k constraint_indicator_product := IntermediateField.adjoin.finiteDimensional pri_105
  have : Finite constraint_indicator_product := Module.finite_of_finite k
  let _ : Fintype constraint_indicator_product := Fintype.ofFinite _
  have exists_normalized_moment_derivative : Fintype.card constraint_indicator_product = Fintype.card k ^ Module.finrank k constraint_indicator_product := Module.card_eq_pow_finrank
  have h_le_7626 : Module.finrank k constraint_indicator_product ≤ A := by
    rw [IntermediateField.adjoin.finrank pri_105]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd k b hb) eq_zero_of_rat_mul_integral).trans hfA
  have h_lt_1070 : 0 < Module.finrank k constraint_indicator_product := Module.finrank_pos
  let evr_100 : constraint_indicator_product := ⟨b, IntermediateField.mem_adjoin_simple_self k b⟩
  let G := g.map (Polynomial.aeval evr_100).toRingHom
  have h_measurable_43 : G.Monic := hgm.map _
  have h_le_8386 : G.natDegree ≤ D := by
    rw [hgm.natDegree_map]; exact h_mem_12
  have hG : Polynomial.aeval z G = 0 := by
    have hc1 : (algebraMap (↥constraint_indicator_product) F).comp (Polynomial.aeval evr_100).toRingHom =
        (Polynomial.aeval (R := k) b).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C]
        rfl
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
        rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc1, hz]
  have hzi : IsIntegral constraint_indicator_product z := ⟨G, h_measurable_43, hG⟩
  let joint_observable_filtration := IntermediateField.adjoin constraint_indicator_product {z}
  have : FiniteDimensional constraint_indicator_product joint_observable_filtration := IntermediateField.adjoin.finiteDimensional hzi
  have : Finite joint_observable_filtration := Module.finite_of_finite constraint_indicator_product
  let _ : Fintype joint_observable_filtration := Fintype.ofFinite _
  have has_deriv_at_linear_mul_difference : Fintype.card joint_observable_filtration = Fintype.card constraint_indicator_product ^ Module.finrank constraint_indicator_product joint_observable_filtration :=
    Module.card_eq_pow_finrank
  have h_le_2336 : Module.finrank constraint_indicator_product joint_observable_filtration ≤ D := by
    rw [IntermediateField.adjoin.finrank hzi]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd constraint_indicator_product _ hG) h_measurable_43.ne_zero).trans h_le_8386
  have h_lt_264 : 0 < Module.finrank constraint_indicator_product joint_observable_filtration := Module.finrank_pos
  obtain ⟨j, hj⟩ : Module.finrank k constraint_indicator_product * Module.finrank constraint_indicator_product joint_observable_filtration ∣ (A * D).factorial :=
    Nat.dvd_factorial (Nat.mul_pos h_lt_1070 h_lt_264) (Nat.mul_le_mul h_le_7626 h_le_2336)
  have key := FiniteField.pow_card_pow j
    (⟨z, IntermediateField.mem_adjoin_simple_self constraint_indicator_product _⟩ : joint_observable_filtration)
  rw [has_deriv_at_linear_mul_difference, exists_normalized_moment_derivative, ← pow_mul, ← pow_mul, ← mul_assoc, ← hj] at key
  exact congrArg Subtype.val key

theorem finite_place_residue_relation [Fintype k] (P : Ideal (finite_place_subring (exists_complex_lattice_realization k))) [P.IsMaximal]
    (f : Polynomial k) (eq_zero_of_rat_mul_integral : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨exists_complex_lattice_realization k, lattice_parameter_mem_finite_subring⟩ : finite_place_subring (exists_complex_lattice_realization k)) f ∈ P)
    (y : finite_place_subring (exists_complex_lattice_realization k)) (hyi : IsIntegral (Polynomial k) (y : field_extension_type k))
    (h_mem_1263 : (minpoly (Polynomial k) (y : field_extension_type k)).natDegree ≤ D) :
    y ^ (Fintype.card k ^ (A * D).factorial) - y ∈ P := by
  let _ : Field (finite_place_subring (exists_complex_lattice_realization k) ⧸ P) := Ideal.Quotient.field P
  let residue_parameter_endomorphism : finite_place_subring (exists_complex_lattice_realization k) := ⟨exists_complex_lattice_realization k, lattice_parameter_mem_finite_subring⟩
  let π := Ideal.Quotient.mkₐ k P
  have hb : Polynomial.aeval (π residue_parameter_endomorphism) f = 0 := by
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 hfP]
  have hgm : (minpoly (Polynomial k) (y : field_extension_type k)).Monic := minpoly.monic hyi
  have hz : (minpoly (Polynomial k) (y : field_extension_type k)).eval₂ (Polynomial.aeval (π residue_parameter_endomorphism)).toRingHom
      (π y) = 0 := by
    have hc1 : (Polynomial.aeval (R := k) (π residue_parameter_endomorphism)).toRingHom =
        π.toRingHom.comp (Polynomial.aeval (R := k) residue_parameter_endomorphism).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C, AlgHom.commutes]
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
    rw [hc1]
    refine (Polynomial.hom_eval₂ (minpoly (Polynomial k) (y : field_extension_type k))
      (Polynomial.aeval (R := k) residue_parameter_endomorphism).toRingHom π.toRingHom y).symm.trans ?_
    rw [eval_mapped_relation_eq_zero y _ (minpoly.aeval _ _), map_zero]
  have key := monic_relation_at_prime f eq_zero_of_rat_mul_integral A D hfA (π residue_parameter_endomorphism) (π y) hb _ hgm h_mem_1263 hz
  rw [← Ideal.Quotient.eq]
  simpa [π, map_pow] using key

theorem valuation_center_map (P : Ideal (finite_place_subring (exists_complex_lattice_realization k))) [hP : P.IsPrime]
    (O : ValuationSubring (field_extension_type k))
    (hO : ∀ x, x ∈ O ↔ ∃ a b : finite_place_subring (exists_complex_lattice_realization k), b ∉ P ∧ x * b = a)
    (hN : ∀ x : finite_place_subring (exists_complex_lattice_realization k), x.1 ∈ O.nonunits ↔ x ∈ P)
    (φ : field_extension_type k →+* field_extension_type k) (Q : ℕ)
    (h_loc_13001 : ∀ x ∈ finite_place_subring (exists_complex_lattice_realization k), φ x ∈ finite_place_subring (exists_complex_lattice_realization k))
    (hφ : ∀ x : finite_place_subring (exists_complex_lattice_realization k), (⟨φ x, h_loc_13001 x x.2⟩ : finite_place_subring (exists_complex_lattice_realization k)) - x ^ Q ∈ P) :
    congruent_mod_valuation O φ (· ^ Q) := by
  intro x hx
  obtain ⟨a, b, hb, hab⟩ := (hO x).1 hx
  let h_loc_13623 : finite_place_subring (exists_complex_lattice_realization k) := ⟨φ a, h_loc_13001 a a.2⟩
  let h_loc_23098 : finite_place_subring (exists_complex_lattice_realization k) := ⟨φ b, h_loc_13001 b b.2⟩
  have h_loc_24222 : b ^ Q ∉ P := fun h => hb (hP.mem_of_pow_mem Q h)
  have h_loc_7993 : h_loc_23098 ∉ P := by
    intro h
    apply h_loc_24222
    have : b ^ Q = h_loc_23098 - (h_loc_23098 - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem h (hφ b)
  have h_loc_20884 : φ x * φ b = φ a := by rw [← map_mul, hab]
  have h_mem_755 : φ x ∈ O := (hO _).2 ⟨h_loc_13623, h_loc_23098, h_loc_7993, h_loc_20884⟩
  refine ⟨h_mem_755, O.pow_mem hx Q, ?_⟩
  let B : finite_place_subring (exists_complex_lattice_realization k) := h_loc_23098 * b ^ Q
  have hB : B ∉ P := by
    intro h
    rcases hP.mem_or_mem h with h | h
    · exact h_loc_7993 h
    · exact h_loc_24222 h
  let n : finite_place_subring (exists_complex_lattice_realization k) := h_loc_13623 * b ^ Q - a ^ Q * h_loc_23098
  have hn : n ∈ P := by
    have : n = (h_loc_13623 - a ^ Q) * b ^ Q - a ^ Q * (h_loc_23098 - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem (P.mul_mem_right _ (hφ a)) (P.mul_mem_left _ (hφ b))
  have hab' : x ^ Q * (b : field_extension_type k) ^ Q = (a : field_extension_type k) ^ Q := by rw [← mul_pow, hab]
  have height_bound_prod : (φ x - x ^ Q) * (B : field_extension_type k) = (n : field_extension_type k) := by
    simp only [B, n, h_loc_13623, h_loc_23098, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow]
    linear_combination ((b : field_extension_type k) ^ Q) * h_loc_20884 - (φ b) * hab'
  have h_loc_21923 : (B : field_extension_type k) ∈ O :=
    (hO _).2 ⟨B, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h),
    by simp⟩
  have hv1 : O.valuation (B : field_extension_type k) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 h_loc_21923
    have h2 : ¬ O.valuation (B : field_extension_type k) < 1 := fun h => hB ((hN B).1
      ((O.mem_nonunits_iff).2 h))
    exact le_antisymm h1 (not_lt.1 h2)
  have h_loc_21870 : O.valuation (n : field_extension_type k) < 1 := (O.mem_nonunits_iff).1 ((hN n).2 hn)
  rw [O.mem_nonunits_iff]
  rw [← height_bound_prod, map_mul, hv1, mul_one] at h_loc_21870
  exact h_loc_21870

end h_arg_2155

section h_arg_6812

variable {k : Type} [Field k]

theorem maximal_ideal_of_torsion_permutation [Fintype k] (hconj : TorsionPhasePermutation) (s : Set (field_extension_type k))
    (E : IntermediateField (RatFunc k) (field_extension_type k)) [FiniteDimensional (RatFunc k) E]
    (h_le_329 : insert (exists_complex_lattice_realization k) s ⊆ E) (P : Ideal (finite_place_subring (exists_complex_lattice_realization k))) [P.IsMaximal]
    (f : Polynomial k) (eq_zero_of_rat_mul_integral : f ≠ 0) (A : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨exists_complex_lattice_realization k, lattice_parameter_mem_finite_subring⟩ : finite_place_subring (exists_complex_lattice_realization k)) f ∈ P) :
    ∃ φ : field_extension_type k ≃ₐ[k] field_extension_type k, (∀ x ∈ insert (exists_complex_lattice_realization k) s, φ x = x) ∧
      ∃ hS : ∀ x ∈ finite_place_subring (exists_complex_lattice_realization k), φ x ∈ finite_place_subring (exists_complex_lattice_realization k),
        ∀ x : finite_place_subring (exists_complex_lattice_realization k), (⟨φ x, hS x x.2⟩ : finite_place_subring (exists_complex_lattice_realization k)) -
          x ^ (Fintype.card k ^ (A * Module.finrank (RatFunc k) E).factorial) ∈ P := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists k
  have hp : p.Prime := CharP.char_is_prime k p
  have : ExpChar k p := ExpChar.prime hp
  let D := Module.finrank (RatFunc k) E
  let Q := Fintype.card k ^ (A * D).factorial
  let L := perfectClosure E (field_extension_type k)
  have : ExpChar E p := expChar_of_injective_ringHom (algebraMap k E).injective p
  have : Algebra.IsAlgebraic E (field_extension_type k) := Algebra.IsAlgebraic.tower_top (K := RatFunc k) E
  have : Algebra.IsAlgebraic L (field_extension_type k) := Algebra.IsAlgebraic.tower_top (K := E) L
  have : IsAlgClosure L (field_extension_type k) := ⟨inferInstance, inferInstance⟩
  have : IsGalois L (field_extension_type k) := ⟨⟩
  let S := finite_place_subring (exists_complex_lattice_realization k)
  let _ : Field (S ⧸ P) := Ideal.Quotient.field P
  have : ExpChar (S ⧸ P) p := expChar_of_injective_ringHom (algebraMap k (S ⧸ P)).injective p
  have hfix : ∀ z ∈ E, ∀ σ : field_extension_type k ≃ₐ[L] field_extension_type k, σ z = z := by
    intro z hz σ
    have h_mem_2075 : z ∈ L := by
      simpa using IntermediateField.algebraMap_mem L (⟨z, hz⟩ : E)
    exact σ.commutes (⟨z, h_mem_2075⟩ : L)
  have h_le_274 : ∀ c : k, algebraMap k (field_extension_type k) c ∈ E := fun c => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (field_extension_type k)]
    exact E.algebraMap_mem _
  have h_mem_58 : exists_complex_lattice_realization k ∈ E := h_le_329 (Set.mem_insert _ _)
  have hstab : ∀ σ : field_extension_type k ≃ₐ[L] field_extension_type k, ∀ x ∈ S.toSubring, σ x ∈ S.toSubring :=
    fun σ x hx => automorphism_mem_finite_place_subring (σ : field_extension_type k →+* field_extension_type k)
      (fun c => hfix _ (h_le_274 c) σ) (hfix _ h_mem_58 σ) x hx
  let j : S.toSubring →+* S := S.toSubring.subtype.codRestrict S (fun x => x.2)
  let fr : S →+* S := (FiniteField.frobeniusAlgHom k S).toRingHom ^ (A * D).factorial
  have hfr : ∀ x : S, fr x = x ^ Q := frobenius_alg_hom_pow_apply _
  let e : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp j
  let e' : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp (fr.comp j)
  have h_loc_19329 : ∀ (x : S.toSubring) (c : L), (x : field_extension_type k) = algebraMap L (field_extension_type k) c →
      e x = e' x := by
    intro x c hxc
    obtain ⟨n, w, hw⟩ := (mem_perfectClosure_iff_pow_mem p).1 c.2
    let y : S := (j x) ^ (p ^ n)
    have h_loc_18099 : (y : field_extension_type k) ∈ E := by
      have hy : (y : field_extension_type k) = (c : field_extension_type k) ^ p ^ n := by
        rw [Subalgebra.coe_pow]
        exact congrArg (fun z => z ^ p ^ n) hxc
      rw [hy, ← hw]
      exact w.2
    have hyi := integral_over_polynomial y.2
    have hres := finite_place_residue_relation P f eq_zero_of_rat_mul_integral A D hfA hfP y hyi
      (minpoly_nat_degree_le_finrank E h_loc_18099 hyi)
    have h1 : (Ideal.Quotient.mk P (j x) ^ Q) ^ p ^ n = (Ideal.Quotient.mk P (j x)) ^ p ^ n := by
      rw [pow_right_comm, ← map_pow, ← map_pow]
      exact Ideal.Quotient.eq.2 hres
    have h2 : Ideal.Quotient.mk P (j x) ^ Q = Ideal.Quotient.mk P (j x) :=
      iterateFrobenius_inj (S ⧸ P) p n
        (by rw [iterateFrobenius_def, iterateFrobenius_def]; exact h1)
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr, map_pow]
    exact h2.symm
  obtain ⟨σ, hσ⟩ := hconj L (field_extension_type k) (S ⧸ P) S.toSubring hstab e e' h_loc_19329
  refine ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => hfix _ (h_le_274 c) σ), ?_,
    fun x hx => hstab σ x hx, ?_⟩
  · intro x hx
    exact hfix x (h_le_329 hx) σ
  · intro x
    have h := hσ ⟨x.1, x.2⟩
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr] at h
    rw [← Ideal.Quotient.eq]
    exact h.symm

end h_arg_6812

theorem intermediate_field_condition_holds_11 : intermediate_field_condition_25 := by
  intro hconj hloc k _ _ s N hs
  classical
  let E := IntermediateField.adjoin (RatFunc k) (insert (exists_complex_lattice_realization k) s)
  have : Finite (insert (exists_complex_lattice_realization k) s : Set (field_extension_type k)) := (hs.insert _).to_subtype
  have : FiniteDimensional (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨f, hfinj, hfb⟩ := exists_integral_minpoly k N
  choose b pri_105 h_ne_zero_104 using hfb
  let A := Finset.univ.sup (fun i => (f i).natDegree)
  have hfA : ∀ i, (f i).natDegree ≤ A := fun i =>
    Finset.le_sup (f := fun i => (f i).natDegree) (Finset.mem_univ i)
  have eq_zero_of_rat_mul_integral : ∀ i, f i ≠ 0 := fun i => by rw [h_ne_zero_104 i]; exact minpoly.ne_zero (pri_105 i)
  have h_loc_13924 : ∀ i, 0 < (f i).natDegree := fun i => by
    rw [h_ne_zero_104 i]; exact minpoly.natDegree_pos (pri_105 i)
  choose P h_loc_1119 hfP using fun i => map_polynomial_mem_prime (h_loc_13924 i)
  have hL := fun i => hloc k (exists_complex_lattice_realization k) (P i) (Or.inl rfl) (h_loc_1119 i)
  choose c hc using fun i => (hL i).1 ⟨exists_complex_lattice_realization k, lattice_parameter_mem_finite_subring⟩
  choose O hO hN using fun i => (hL i).2
  have h_le_329 : insert (exists_complex_lattice_realization k) s ⊆ E := IntermediateField.subset_adjoin _ _
  have hfr := fun i => @maximal_ideal_of_torsion_permutation k _ _ hconj s E _ h_le_329 (P i) (h_loc_1119 i) (f i)
    (eq_zero_of_rat_mul_integral i) A (hfA i) (hfP i)
  choose φ h_arg_10476 h_loc_13001 hφ using hfr
  have scaled_root_bound : ∀ i, Polynomial.aeval (c i : field_extension_type k) (f i) = 0 := by
    intro i
    let residue_parameter_endomorphism : finite_place_subring (exists_complex_lattice_realization k) := ⟨exists_complex_lattice_realization k, lattice_parameter_mem_finite_subring⟩
    have h_loc_3566 : Polynomial.aeval (c i) (f i) ∈ P i := by
      obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub (c i) residue_parameter_endomorphism
        ((f i).map (algebraMap k (finite_place_subring (exists_complex_lattice_realization k))))
      rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hr
      have hsplit : Polynomial.aeval (c i) (f i) =
          (Polynomial.aeval (c i) (f i) - Polynomial.aeval residue_parameter_endomorphism (f i)) +
            Polynomial.aeval residue_parameter_endomorphism (f i) := by
        ring
      rw [hsplit, hr]
      refine (P i).add_mem ((P i).mul_mem_right r ?_) (hfP i)
      have := (P i).neg_mem (hc i).2
      rwa [neg_sub] at this
    have halg : IsAlgebraic k ((Polynomial.aeval (c i) (f i) : finite_place_subring (exists_complex_lattice_realization k)) : field_extension_type k) := by
      rw [coe_aeval_eq_aeval]
      exact ((mem_integralClosure_iff _ _).1 (adjoin_le_integralClosure (hc i).1.isIntegral
        (Polynomial.aeval_mem_adjoin_singleton k _))).isAlgebraic
    have h0 := algebraic_mem_prime_eq_zero (h_loc_1119 i).ne_top halg h_loc_3566
    have := congrArg Subtype.val h0
    rwa [coe_aeval_eq_aeval] at this
  have stable_subspace_of_commuting_span : ∀ i, f i = minpoly k (c i : field_extension_type k) := fun i =>
    minpoly.eq_of_irreducible_of_monic (by rw [h_ne_zero_104 i]; exact minpoly.irreducible (pri_105 i))
      (scaled_root_bound i) (by rw [h_ne_zero_104 i]; exact minpoly.monic (pri_105 i))
  refine ⟨(A * Module.finrank (RatFunc k) E).factorial, fun i => (c i : field_extension_type k), O, φ,
    Nat.factorial_pos _, ?_, fun i => ⟨(hc i).1, ?_, ?_, h_arg_10476 i, ?_⟩⟩
  · intro i j hij
    apply hfinj
    rw [stable_subspace_of_commuting_span i, stable_subspace_of_commuting_span j]
    simp only at hij
    rw [hij]
  · intro y hy
    exact (hO i y).2 ⟨⟨y, hy⟩, 1, fun h => (h_loc_1119 i).ne_top ((Ideal.eq_top_iff_one _).2 h),
      by simp⟩
  · exact (hN i (⟨exists_complex_lattice_realization k, lattice_parameter_mem_finite_subring⟩ - c i)).2 (hc i).2
  · exact valuation_center_map (P i) (O i) (hO i) (hN i) (φ i : field_extension_type k →+* field_extension_type k) _
      (h_loc_13001 i) (hφ i)

end w_arith.AbelianHeights_1.WeierstrassModelHeights

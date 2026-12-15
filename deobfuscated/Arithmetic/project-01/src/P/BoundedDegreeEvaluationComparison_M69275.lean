import P.ThetaLevelHypotheses_M72019
import P.PowDvdOfMemSupSpan_M95212
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open ValuedFieldExtensions_6.D ValuedFieldExtensions_6.spanning_family_vanishing_criterion Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra base_field Ω]
theorem exists_adjoin_basis [IsAlgClosed Ω] (K : IntermediateField base_field Ω) (η : Fin N → Ω) [FiniteDimensional K (adjoin K (range η))] {ρ : Ω}
    (m : ρ ∈ K) (n : ρ ≠ 0) : ∃ (c : Fin N → base_field) (β : Fin (finrank K (adjoin K (range η))) → Ω),
    LinearIndependent K (fun i : Fin (finrank K (adjoin K (range η))) => (∑ l, c l • η l) ^ (i : ℕ)) ∧
      ∀ g ∈ adjoin K (range η), ∃ t : _ → K, g = ∑ i, (t i : Ω) * β i ∧ ∀ i, ∃ (J : Type) (_ : Fintype J) (τ : J → Ω ≃ₐ[K] Ω),
        (t i : Ω) = ∑ j, τ j (g * (ρ * ∑ l, c l • η l) ^ (i : ℕ)) := by
  classical
  haveI := charZero_of_injective_algebraMap (algebraMap base_field K).injective
  obtain ⟨y, hy, ext⟩ : ∃ y : Fin N → adjoin K (range η), (∀ l, (y l : Ω) = η l) ∧
      ∀ φ ψ : adjoin K (range η) →ₐ[K] Ω, φ ∘ y = ψ ∘ y → φ = ψ :=
    ⟨fun l => ⟨η l, subset_adjoin _ _ (mem_range_self l)⟩, fun _ => rfl, fun φ ψ h =>
      IntermediateField.adjoin_algHom_ext K (by rintro _ ⟨l, rfl⟩; exact congrFun h l)⟩
  generalize adjoin K (range η) = L at *
  obtain ⟨c, hc⟩ := exists_index_of_distinct_coordinates (k := base_field) (range fun φ : L →ₐ[K] Ω => φ ∘ y) (finite_range _)
  have e : ∀ φ : L →ₐ[K] Ω, φ (∑ l, algebraMap base_field K (c l) • y l) = ∑ l, c l • φ (y l) := fun φ => by
    rw [map_sum]; exact Finset.sum_congr rfl fun l _ => (map_smul φ _ _).trans (algebraMap_smul K _ _)
  have e0 := e L.val
  simp only [IntermediateField.coe_val, hy] at e0
  have li := linearIndependent_pow (K := K) (∑ l, algebraMap base_field K (c l) • y l)
  rw [(Field.primitive_element_iff_minpoly_natDegree_eq K _).1 ((Field.primitive_element_iff_algHom_eq_of_eval' K Ω
    (fun _ => IsAlgClosed.splits _) _).2 fun φ ψ h => ext φ ψ (hc ⟨φ, rfl⟩ ⟨ψ, rfl⟩ ((e φ).symm.trans (h.trans (e ψ)))))] at li
  generalize ∑ l, algebraMap base_field K (c l) • y l = θ at li e0
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank K L)) K L, ∀ i, (b i : Ω) = (ρ * θ) ^ (i : ℕ) :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' _ (li.units_smul fun i => Units.mk0 (⟨ρ, m⟩ : K)
      (fun k => n (congrArg Subtype.val k)) ^ (i : ℕ)) (by simp), fun i => by
      simp [basisOfLinearIndependentOfCardEqFinrank', Units.smul_def, mul_pow, Algebra.smul_def]⟩
  refine ⟨c, fun i => b.traceDual i, ?_, fun g hg => ⟨b.traceDual.repr ⟨g, hg⟩, ?_, fun i => ?_⟩⟩
  · simpa [Function.comp_def, e0] using li.map' L.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  · simpa [Algebra.smul_def] using congrArg Subtype.val (b.traceDual.sum_repr ⟨g, hg⟩).symm
  · choose τ hτ using fun σ : L →ₐ[K] Ω => algebraic_adjoin_of_dimension_gap ((quadratic_annihilator_comp_alg_hom L.val fun _ : Unit => ⟨g, hg⟩ * b i).trans (quadratic_annihilator_comp_alg_hom σ _).symm)
    refine ⟨_, inferInstance, τ, ?_⟩
    rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← e0, ← hb]
    exact (trace_eq_sum_embeddings (K := K) (L := L) Ω).trans (Finset.sum_congr rfl fun σ _ => (congrFun (hτ σ) ()).symm)
theorem finite_place_sum_aut {ξ : Fin N → Ω} {D : ℕ} {a : Ω} (h : finite_place_sum base_field ξ D a) (τ : Ω ≃ₐ[adjoin base_field (range ξ)] Ω) : finite_place_sum base_field ξ D (τ a) := by
  intro O hO
  obtain ⟨w, wei_121, tez_100, twm_100⟩ := exists_coordinate_denominator_1 (O.comap (τ : Ω →+* Ω)) ξ a D (h _ fun c =>
    (congrArg (· ∈ O) (τ.commutes (algebraMap base_field _ c))).mpr (hO c))
  have : τ w = w ∧ O.valuation w ≤ max 1 (sup_coordinate_valuation O ξ) := by
    rcases tez_100 with rfl | ⟨j, rfl⟩
    · simp
    · exact ⟨τ.commutes ⟨_, subset_adjoin _ _ (mem_range_self j)⟩, le_max_of_le_right (valuation_le_sup_1 O ξ j)⟩
  refine le_trans ((valuation_le_iff_div_mem_1 O (pow_ne_zero D wei_121)).2 ?_) ((map_pow _ _ _).trans_le (pow_le_pow_left' this.2 D))
  simpa [this.1, div_eq_mul_inv] using twm_100
theorem bounded_degree_evaluation_comparison [IsAlgClosed Ω] {ξ η : Fin N → Ω} (i : compatible_level_coordinates ξ)
    [FiniteDimensional (adjoin base_field (range ξ)) (adjoin (adjoin base_field (range ξ)) (range η))] {r : scaled_corrections_mem_valuation_subring N} {D : ℕ}
    (r1 : r.totalDegree ≤ D) (r2 : aeval ξ r ≠ 0) (add_le_mul_add_div : ∀ l, finite_place_sum base_field ξ D (aeval ξ r * η l)) {a : ℕ}
    (ha : finrank (adjoin base_field (range ξ)) (adjoin (adjoin base_field (range ξ)) (range η)) = a) (p q : ℕ) :
    (a * (p + N).choose N : ℕ) ≤ Module.rank base_field (PolarizedPeriodData base_field ξ η p a) ∧
      Module.rank base_field (PolarizedPeriodData base_field ξ η p q) ≤ (a * (p + D * q + D * a + N).choose N : ℕ) := by
  have map_affine_points := aeval_mem_of_rat_mem (F := adjoin base_field (range ξ)) fun l => subset_adjoin _ _ (mem_range_self (f := ξ) l)
  obtain ⟨c, β, li, H⟩ := exists_adjoin_basis _ η (map_affine_points r) r2
  subst ha
  have index_equiv_3 : ∑ l, c l • η l = aeval η (∑ l, c l • X l : scaled_corrections_mem_valuation_subring N) := by simp
  have h_loc_23986 : (∑ l, c l • X l : scaled_corrections_mem_valuation_subring N).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun l _ => (totalDegree_smul_le _ _).trans (totalDegree_X l).le
  have hr : ∀ (B : scaled_corrections_mem_valuation_subring N) q, B.totalDegree ≤ q → finite_place_sum base_field ξ (D * q) (aeval ξ r ^ q * aeval η B) := fun B q hB O hO => by
    rw [map_mul, map_pow, pow_mul]
    refine (mul_le_mul' le_rfl (finite_place_sum_of_total_degree_le η hB O hO)).trans ((mul_pow _ _ _).ge.trans (pow_le_pow_left' ?_ q))
    have := finite_place_sum_of_total_degree_le ξ r1 O hO
    rw [mul_max, mul_one]
    refine max_le this (Finset.sup_induction (p := fun x => O.valuation (aeval ξ r) * x ≤ max 1 (sup_coordinate_valuation O ξ) ^ D)
      ((mul_zero _).trans_le zero_le') (fun a x b y => ?_) fun l _ =>
      (map_mul _ _ _).ge.trans (add_le_mul_add_div l O hO))
    rcases le_total a b with k | k <;> simpa [k]
  refine ⟨?_, ?_⟩
  · have l1 : LinearIndependent base_field fun m : Fin N →₀ ℕ => (⟨_, map_affine_points (monomial m 1)⟩ : adjoin base_field (range ξ)) :=
      .of_comp (adjoin base_field (range ξ)).val.toLinearMap ((basisMonomials (Fin N) base_field).linearIndependent.map'
        (aeval ξ : scaled_corrections_mem_valuation_subring N →ₐ[base_field] Ω).toLinearMap (LinearMap.ker_eq_bot.2 i))
    have exists_square_decomposition_of_quartic := linearIndependent_smul (l1.comp (Subtype.val : ((Finset.range (p + 1)).biUnion fun j =>
      (Finset.univ : Finset (Fin N)).finsuppAntidiag j) → _) Subtype.val_injective) li
    refine le_trans ?_ ((rank_span exists_square_decomposition_of_quartic).ge.trans (Submodule.rank_mono (Submodule.span_mono ?_)))
    · rw [Cardinal.mk_range_eq _ exists_square_decomposition_of_quartic.injective, Cardinal.mk_fintype, Nat.cast_le, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_right _ (choose_le_card_bounded_multiindices N p)
    · rintro _ ⟨⟨⟨m, hm⟩, j⟩, rfl⟩
      obtain ⟨s, s1, s2⟩ := Finset.mem_biUnion.1 hm
      refine ⟨monomial m 1, (∑ l, c l • X l) ^ (j : ℕ), (totalDegree_monomial_le _ _).trans ?_,
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul j.2.le h_loc_23986).trans_eq (mul_one _)), by rw [map_pow, ← index_equiv_3]; rfl⟩
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact (Finset.mem_finsuppAntidiag.1 s2).1.trans_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 s1))
  · refine le_trans (Submodule.rank_mono (Submodule.span_le.2 ?_)) (rank_polynomial_span_le ξ (fun j => β j / aeval ξ r ^ q) _)
    rintro _ ⟨A, B, hA, hB, rfl⟩
    have m1 : ∀ P : scaled_corrections_mem_valuation_subring N, aeval ξ P ∈ adjoin (adjoin base_field (range ξ)) (range η) := fun P =>
      IntermediateField.algebraMap_mem _ (⟨aeval ξ P, map_affine_points P⟩ : adjoin base_field (range ξ))
    have dot_product_singleton_words : aeval η B ∈ (adjoin (adjoin base_field (range ξ)) (range η)).restrictScalars base_field := aeval_mem_of_rat_mem (fun l =>
      (IntermediateField.mem_restrictScalars base_field).2 (subset_adjoin _ _ (mem_range_self l))) B
    obtain ⟨t, t1, t2⟩ := H (aeval ξ A * (aeval ξ r ^ q * aeval η B)) (mul_mem (m1 A)
      (mul_mem (pow_mem (m1 r) q) ((IntermediateField.mem_restrictScalars base_field).1 dot_product_singleton_words)))
    rw [mul_left_comm, mul_comm, ← eq_div_iff (pow_ne_zero q r2), Finset.sum_div] at t1
    rw [t1]
    refine sum_mem fun j _ => Submodule.subset_span ?_
    obtain ⟨J, _, τ, e⟩ := t2 j
    refine (exists_polynomial_of_valuation_bound i (t j).2 fun O hO => ?_).imp fun Q k => ⟨j, k.1, by rw [k.2, mul_div_assoc]⟩
    rw [e]
    refine O.valuation.map_sum_le fun s _ => finite_place_sum_aut (fun O hO => ?_) _ O hO
    rw [map_mul, map_mul, pow_add, pow_add, mul_pow, index_equiv_3, ← map_pow (aeval η)]
    exact mul_le_mul' (mul_le_mul' (finite_place_sum_of_total_degree_le ξ hA O hO) (hr B q hB O hO)) ((hr _ j ((totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ h_loc_23986).trans_eq (mul_one _))) O hO).trans
        (pow_le_pow_right' (le_max_left _ _) (Nat.mul_le_mul_left _ j.2.le)))
theorem field_condition_of_valuation_bound (int : intermediate_field_valuation_bound_6) : valuation_subextension_condition_2 := fun N => by
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + Fintype.card (Fin N ⊕ Fin N), fun T S Ω' _ _ coordinate_values η' h d t i al => ?_⟩
  obtain ⟨Ω, _, _, _, φ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra base_field Ω) (_ : IsAlgClosed Ω), Nonempty (Ω' →ₐ[base_field] Ω) :=
    ⟨AlgebraicClosure Ω', _, _, inferInstance, ⟨IsScalarTower.toAlgHom _ _ _⟩⟩
  obtain ⟨φ⟩ := φ
  have e : ∀ p q, finrank base_field (PolarizedPeriodData base_field coordinate_values η' p q) = finrank base_field (PolarizedPeriodData base_field (φ ∘ coordinate_values) (φ ∘ η') p q) := fun p q => by
    refine (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.trans (congrArg
      (fun U : Submodule base_field Ω => finrank base_field U) ((Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ?_))))
    simp only [aeval_comp_alg_hom, ← map_mul]
    exact ⟨fun ⟨_, ⟨A, B, a, b, c⟩, k⟩ => ⟨A, B, a, b, c ▸ k.symm⟩, fun ⟨A, B, a, b, c⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, c.symm⟩⟩
  simp only [e]
  replace t := t.map φ
  rw [Sum.comp_elim] at t
  replace i := i.map' φ.injective
  replace al : ∀ l, NaturalScalarFamilyCondition base_field (φ ∘ coordinate_values) ((φ ∘ η') l) := fun l => (al l).map φ
  generalize φ ∘ coordinate_values = ξ at t i al
  generalize φ ∘ η' = η at t al
  have h_loc_18757 : ∀ s, NaturalScalarFamilyCondition base_field ξ (Sum.elim ξ η s) := by rintro (l | l); exacts [parametric_polynomial_coordinate ξ l, al l]
  obtain ⟨r, r1, r2, add_le_mul_add_div, -⟩ := int T S Ω _ Sum.inl 1 h d t h_loc_18757 (by simp) (by simp)
  obtain ⟨f1, f2⟩ := parametric_polynomial_of_integral_coordinates (by omega) d (fun l => X (.inl l)) (fun l => (totalDegree_X _).trans_le (by omega)) t
    (by simp only [aeval_X]; exact h_loc_18757) (adjoin base_field (range ξ)) fun l => ⟨⟨_, subset_adjoin _ _ (mem_range_self l)⟩,
      (aeval_X (Sum.elim ξ η) (.inl l)).symm⟩
  have le : adjoin (adjoin base_field (range ξ)) (range η) ≤ _ := IntermediateField.adjoin.mono _ _ _ (commute_or_bounded_common_multiple ξ η)
  haveI := Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have a1 := (IntermediateField.finrank_le_of_le_right le).trans f2
  have k := bounded_degree_evaluation_comparison (η := η) i r1 r2 (fun l => add_le_mul_add_div (.inr l)) rfl
  refine ⟨_, finrank_pos, a1.trans (ackermann_iterate_bound h (by omega)), fun p q => ⟨?_, (finrank_le_of_rank_le (k p q).2).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))⟩⟩
  · exact (Cardinal.toNat_natCast _).ge.trans (Cardinal.toNat_le_toNat (k p 0).1 ((k p _).2.trans_lt Cardinal.natCast_lt_aleph0))
  · have := mul_le_pow_add h (le_refl (T ^ c)) a1 le_rfl
    have := Nat.mul_le_mul_right q (ackermann_iterate_bound h (c.le_add_right (Fintype.card (Fin N ⊕ Fin N))))
    nlinarith

end AlgebraicCoordinates_1.K

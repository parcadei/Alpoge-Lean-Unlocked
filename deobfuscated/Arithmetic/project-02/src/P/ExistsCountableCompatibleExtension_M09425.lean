import P.Full_M70473
import P.TendstoOfFlatValuationTransfer_M08963

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module
open scoped NNReal

namespace IntermediateFieldPolynomial_2

theorem is_algebraic_of_range_subset_1 {R S Ω : Type} [Field R] [Field S] [Field Ω] [Algebra R Ω] [Algebra S Ω]
    (h : ∀ c, algebraMap R Ω c ∈ Set.range (algebraMap S Ω)) {a : Ω} (ha : IsAlgebraic R a) : IsAlgebraic S a := by
  obtain ⟨p, p0, hp⟩ := ha
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap S Ω)
    (p.map (algebraMap R Ω))).2 fun n => by rw [Polynomial.coeff_map]; exact h _)
  refine ⟨q, fun c => Polynomial.map_ne_zero (f := algebraMap R Ω) p0 (by rw [← hq, c, Polynomial.map_zero]), ?_⟩
  rw [← Polynomial.eval_map_algebraMap, hq, Polynomial.eval_map_algebraMap, hp]

theorem alg_of_size_sub {Ω : Type} (p : Ω → Prop) [DecidablePred p] (u : Ω → ℝ≥0) {A : Finset Ω} (h : ∀ a ∈ A, p a) :
    size (fun a : Subtype p => u a.1) (A.subtype p) = size u A :=
  le_antisymm (auxiliary_index_card_le.2 ⟨one_le_prod_max_abs_1 _ _, fun _ ha => one_add_sum_pos_and_ge u (Finset.mem_subtype.1 ha)⟩)
    (auxiliary_index_card_le.2 ⟨one_le_prod_max_abs_1 _ _, fun a ha =>
      one_add_sum_pos_and_ge (fun a : Subtype p => u a.1) (i := ⟨a, h a ha⟩) (Finset.mem_subtype.2 ha)⟩)

theorem exists_countable_compatible_extension {M Ω Ω' : Type} [Field M] [Field Ω] [Field Ω'] [Algebra M Ω] [Algebra.IsAlgebraic M Ω] [IsAlgClosed Ω']
    (i : M →+* Ω') : ∃ j : Ω →+* Ω', ∀ a, j (algebraMap M Ω a) = i a :=
  let _ := i.toAlgebra
  ⟨(IsAlgClosed.lift : Ω →ₐ[M] Ω').toRingHom, (IsAlgClosed.lift : Ω →ₐ[M] Ω').commutes⟩

end IntermediateFieldPolynomial_2

open IntermediateFieldPolynomial_2 in
theorem derivation_square_zero_lift : valuation_comparison_principle := by
  classical
  intro hA hI k Ω _ _ _ _ _ P N H Z ε hε hH h
  let F := algebraicClosure k Ω
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let M := adjoin F ((P ∪ N ∪ H ∪ Z : Finset Ω) : Set Ω)
  have ad_commutes_with_local_operators : ∀ a ∈ P, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have index_mem : ∀ a ∈ N, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have mem_iff_mul_vec_eq : ∀ a ∈ H, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have mZ : ∀ a ∈ Z, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have alg : ∀ a : Ω, IsAlgebraic (adjoin F ((H.subtype (· ∈ M) : Finset M) : Set M)) a := fun a =>
    is_algebraic_of_range_subset_1 (R := adjoin k (H : Set Ω)) (fun c => adjoin_le_subfield (K := RingHom.fieldRange _) k _
      (by rintro _ ⟨c, rfl⟩; exact ⟨algebraMap F _ (algebraMap k F c), rfl⟩)
      (fun a ha => ⟨⟨⟨a, mem_iff_mul_vec_eq a ha⟩, subset_adjoin _ _ (Finset.mem_subtype.2 ha)⟩, rfl⟩) c.2) (hH.1 a)
  have : Algebra.IsAlgebraic M Ω := ⟨fun a => is_algebraic_of_range_subset_1 (fun c => ⟨c.1, rfl⟩) (alg a)⟩
  have fg : (⊤ : IntermediateField F M).FG := by
    refine ⟨(P ∪ N ∪ H ∪ Z).subtype (· ∈ M), map_injective M.val ?_⟩
    rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    refine congrArg _ (Set.ext fun a => ⟨?_, fun ha => ⟨⟨a, subset_adjoin _ _ ha⟩, Finset.mem_subtype.2 ha, rfl⟩⟩)
    rintro ⟨b, hb, rfl⟩
    exact Finset.mem_subtype.1 hb
  obtain ⟨n, f, pair_eq_code_of_equality, hf⟩ := hI F M fg (P.subtype _) (N.subtype _) (H.subtype _) (Z.subtype _) ε hε
    ⟨fun a => (isAlgebraic_algebraMap_iff (algebraMap M Ω).injective).1 (alg a.1)⟩ (by
      rintro _ ⟨L, Ω', _, _, _, t, i, hb, hi, rfl⟩
      have := hb.closed
      obtain ⟨j, hj⟩ := exists_countable_compatible_extension (Ω := Ω) i
      have e : ∀ A : Finset Ω, (∀ a ∈ A, a ∈ M) → ht L t i (A.subtype (· ∈ M)) = ht L t j A := fun A hA =>
        congrArg mul_volume_ball_le_lintegral_of_circle_average (funext fun b => by
          rw [← alg_of_size_sub (· ∈ M) _ hA]
          exact congrArg (fun u => Real.log (size u _)) (funext fun a => congrArg b.1 (hj a).symm))
      rw [e _ mem_iff_mul_vec_eq, e _ ad_commutes_with_local_operators, e _ index_mem]
      exact h L Ω' t hb _ fun c => (hi (algebraMap k F c)).imp fun l e => (hj _).trans e)
  refine ⟨n, f.1, fun c => pair_eq_code_of_equality (Subtype.ext c), fun v wed_100 => ?_⟩
  have := hf (v.comap (algebraMap M Ω)) fun c hc =>
    (hA k Ω v wed_100).2 c.1 (fun e => hc (Subtype.ext e)) (mem_algebraicClosure_iff.1 c.2)
  have e : ∀ A : Finset Ω, (∀ a ∈ A, a ∈ M) →
      Real.exp (is_algebraic_of_mem_adjoin_1 id (A.subtype (· ∈ M)) (v.comap (algebraMap M Ω))) = size v A := fun A hA =>
    (exp_log_size _ _ _).trans (congrArg _ (alg_of_size_sub (· ∈ M) v hA))
  rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Real.exp_sub, Real.exp_nsmul, Real.exp_sub, e _ ad_commutes_with_local_operators, e _ index_mem, e _ mZ,
    div_pow, le_div_iff₀ (size_pos_1 _ _), le_div_iff₀ (pow_pos (size_pos_1 _ _) _), mul_right_comm] at this
  exact_mod_cast this

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

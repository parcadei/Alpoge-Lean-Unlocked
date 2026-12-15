import P.ComputableAlgebraicOrbit_M02595
import P.PadicEmbeddingsEqOfClose_M69248
import P.ExistsBoundedIntegralBasis_M66252
import P.FinrankNormalClosureLePow_M35401
import P.ExistsExpressionBoundOfHeight_M04546
import P.PowMulMemOfSpanMulLe_M88735

namespace NumberFieldEmbeddings_1

open Eff_100 IntermediateField NumberField ind_102.val_166

theorem prime_condition_iff_integral_basis {α δ z : Alg_100} {l : List Alg_100} (int : ∀ x ∈ l, valuation_compatible_subalgebra 0 x {v | v ∈ [1]}) {κ : Type}
    [NumberField ℚ⟮α, z⟯] (b : Module.Basis κ ℤ (𝓞 ℚ⟮α, z⟯)) (mem : ∀ i, ((b i : ℚ⟮α, z⟯) : Alg_100) ∈ l) :
    equivariant_coordinate_condition ℚ⟮α⟯ δ z ↔ ∀ γ : RingAut Alg_100, γ α = α → γ z = z ∨ algebraic_orbit_condition δ 1 {w | w ∈ l.map fun x => γ x - x} := by
  have fix (γ : RingAut Alg_100) {s : Set Alg_100} (h : ∀ x ∈ s, γ x = x) : ∀ x ∈ adjoin ℚ s, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  refine ⟨fun h γ hγ => or_iff_not_imp_left.2 fun ne p _ ι u => ?_, fun h p _ ι γ u f => ?_⟩
  · obtain ⟨i, hi⟩ := exists_basis_element_moved_by_one (ι := ι) (adjoin.mono ℚ {α} {α, z} (by simp)) (fun s f => fix s.1 (by
      rintro _ (rfl | rfl)
      exacts [s.2 _ (mem_adjoin_simple_self ℚ _), h p ι s u f])) b (γ := ⟨γ, fix γ (by simpa using hγ)⟩)
      (subset_adjoin ℚ _ (by simp)) ne
    exact ⟨_, List.mem_map_of_mem (mem i), fun o => by norm_num [show γ _ - _ = 0 from o] at hi, by simpa using hi⟩
  refine (h γ.1 (γ.2 _ (mem_adjoin_simple_self ℚ α))).resolve_right fun d => ?_
  obtain ⟨_, m, -, le⟩ := d p ι u
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  obtain ⟨_, m, -, le'⟩ := int x hx p ι (Fact.out : p.Prime).pos
  rw [List.mem_singleton.1 m] at le'
  rw [map_one, norm_one] at le le'
  exact le.not_gt (by simpa using f x le')

theorem exists_computable_integral_basis_bound : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (L : Equ_100) [NumberField L] β n, L ≤ ℚ⟮β⟯ → β ∈ ind_102.bounded_embedding_set n →
    ∃ (κ : Type) (b : Module.Basis κ ℤ (𝓞 L)), ∀ i,
      ((b i : L) : Alg_100) ∈ ind_102.bounded_embedding_set (H n) ∧ valuation_compatible_subalgebra 0 (b i : L) {v | v ∈ [1]} := by
  obtain ⟨Φ, ⟨hΦ, -⟩, scaled_ball_mean_le_integral⟩ := ind_102.degree_discriminant_bound_of_expression
  obtain ⟨Ψ, ⟨hΨ, -⟩, basis⟩ := ind_102.exists_bounded_integral_basis
  refine ⟨fun n => Ψ (n + Φ n), by fun_prop, fun L _ β n le ⟨P, p₁, p₂, p₃, p₄⟩ => ?_⟩
  obtain ⟨d₁, d₂⟩ := scaled_ball_mean_le_integral ℚ⟮β⟯ n (AdjoinSimple.gen ℚ β) (lift_injective _ ((lift_adjoin_simple ℚ _ _).trans
    (lift_top ℚ _).symm)) ⟨P, p₁, p₂, p₃, Subtype.ext ((Polynomial.aeval_algHom_apply
      (algebraMap ℚ⟮β⟯ Alg_100).toIntAlgHom _ P).symm.trans p₄)⟩
  let _ := (inclusion le).toRingHom.toAlgebra
  obtain ⟨b, hb⟩ := basis L (n + Φ n) (le_add_right ((finrank_le_of_le_right le).trans d₁)) (le_add_left
    ((Int.natAbs_le_of_dvd_ne_zero (discr_dvd_discr L ℚ⟮β⟯) (discr_ne_zero _)).trans d₂))
  exact ⟨_, b, fun i => ⟨(hb i).imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
    (Polynomial.aeval_algHom_apply (algebraMap L Alg_100).toIntAlgHom _ P).trans (by rw [k.2.2.2, map_zero])⟩,
    fun p _ ι _ => ⟨1, List.mem_cons_self, one_ne_zero, by simpa using ind_102.norm_product_le_one_of_integral (m := 1) (z := ι (b i : L)) (by
      rw [Nat.cast_one, one_mul]
      exact map_isIntegral_int (ι.comp (algebraMap L Alg_100)) (b i).2)⟩⟩⟩

attribute [local irreducible] Computable valuation_compatible_subalgebra algebraic_orbit_condition

attribute [local irreducible] adjoin in
theorem exists_computable_common_generator [Primcodable Alg_100] [ComputableAlgebraicArithmetic] :
    ∃ G : Alg_100 × Alg_100 → Alg_100, Computable G ∧ ∀ x, x.1 ∈ ℚ⟮G x⟯ ∧ x.2 ∈ ℚ⟮G x⟯ := by
  have exists_marked_curve_family := ind_102.PolynomialExtensions.computable_generated_membership ind_102.computable_ring_of_algebraic_arithmetic
  have h₁ := comp_pow_eq_pow_comp exists_marked_curve_family (g := fun x : (Alg_100 × Alg_100) × Alg_100 => (x.2, x.1.1)) (by fun_prop)
  have h₂ := comp_pow_eq_pow_comp exists_marked_curve_family (g := fun x : (Alg_100 × Alg_100) × Alg_100 => (x.2, x.1.2)) (by fun_prop)
  refine matrix_span_of_local_relations (r := fun (x : Alg_100 × Alg_100) (β : Alg_100) => x.1 ∈ ℚ⟮β⟯ ∧ x.2 ∈ ℚ⟮β⟯) (eventually_mono h₁ h₂) fun x => ?_
  have : FiniteDimensional ℚ ℚ⟮x.1, x.2⟯ := finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨β, e⟩ := Field.exists_primitive_element ℚ ℚ⟮x.1, x.2⟯
  have := (lift_top ℚ _).symm.trans ((congrArg lift e.symm).trans (lift_adjoin_simple ℚ _ β))
  exact ⟨β, this.le (subset_adjoin ℚ _ (by simp)), this.le (subset_adjoin ℚ _ (by simp))⟩

theorem exists_computable_integral_basis_list [Primcodable Alg_100] [ComputableAlgebraicArithmetic] : ∃ l : Alg_100 × Alg_100 → List Alg_100, Computable l ∧ ∀ α z,
    (∀ x ∈ l (α, z), valuation_compatible_subalgebra 0 x {v | v ∈ [1]}) ∧ ∃ (κ : Type) (_ : NumberField ℚ⟮α, z⟯)
      (b : Module.Basis κ ℤ (𝓞 ℚ⟮α, z⟯)), ∀ i, ((b i : ℚ⟮α, z⟯) : Alg_100) ∈ l (α, z) := by
  classical
  have field (α z : Alg_100) : NumberField ℚ⟮α, z⟯ := { to_finiteDimensional := finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral }
  obtain ⟨G, hG, gen⟩ := exists_computable_common_generator
  obtain ⟨S, hS, short⟩ := ind_102.PolynomialExtensions.exists_measurable_bounded_enclosure
  obtain ⟨R, hR, list⟩ := ind_102.PolynomialExtensions.exists_computable_algebraic_enumeration
  obtain ⟨H, hH, basis⟩ := exists_computable_integral_basis_bound
  have int := comp_pow_eq_pow_comp valuation_list_representation (g := fun x : (Alg_100 × Alg_100) × Alg_100 => (0, x.2, [1])) (by fun_prop)
  have all : Computable fun x => R (H (S [G x]).2) := by fun_prop
  refine ⟨_, computable_filter all (h := fun _ w => decide (valuation_compatible_subalgebra 0 w {v | v ∈ [1]})) int.decide,
    fun α z => ⟨fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2, ?_⟩⟩
  obtain ⟨κ, b, hb⟩ := basis ℚ⟮α, z⟯ _ _ (adjoin_le_iff.2 (Set.pair_subset (gen (α, z)).1 (gen (α, z)).2))
    (((short [G (α, z)]).2 _).1 ((short _).1 _ List.mem_cons_self))
  exact ⟨κ, field α z, b, fun i => List.mem_filter.2 ⟨(list _ _).2 (hb i).1, decide_eq_true (hb i).2⟩⟩

theorem computable_prime_condition_1 [Primcodable Alg_100] (field : algebraic_numbers_coding_condition) :
    ComputablePred fun x : Alg_100 × Alg_100 × Alg_100 => equivariant_coordinate_condition ℚ⟮x.1⟯ x.2.1 x.2.2 := by
  have : ComputableAlgebraicArithmetic := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := ind_102.PolynomialExtensions.exists_automorphism_fixing_set ind_102.computable_ring_of_algebraic_arithmetic
  obtain ⟨l, hl, h⟩ := exists_computable_integral_basis_list
  have test : ComputablePred fun x : Alg_100 × Alg_100 × Alg_100 => ∀ t ∈ I ([x.1], x.2.2 :: l (x.1, x.2.2)),
      bounded_height_family_estimate (x.2.2 :: l (x.1, x.2.2)) t x.2.2 = x.2.2 ∨ algebraic_orbit_condition x.2.1 1
        {w | w ∈ (l (x.1, x.2.2)).map fun y => bounded_height_family_estimate (x.2.2 :: l (x.1, x.2.2)) t y - y} := by
    refine computable_pred_forall_mem_list ?_ (by fun_prop)
    exact computable_pred_or (computable_pred_eq (by fun_prop) (by fun_prop)) (comp_pow_eq_pow_comp computable_algebraic_orbit
      (g := fun x : (Alg_100 × Alg_100 × Alg_100) × List Alg_100 => (x.1.2.1, 1, (l (x.1.1, x.1.2.2)).map fun y =>
        bounded_height_family_estimate (x.1.2.2 :: l (x.1.1, x.1.2.2)) x.2 y - y)) (by fun_prop))
  refine test.of_eq fun ⟨α, δ, z⟩ => ?_
  obtain ⟨int, κ, _, b, mem⟩ := h α z
  rw [prime_condition_iff_integral_basis int b mem]
  dsimp only
  generalize l (α, z) = l
  have key (γ : RingAut Alg_100) : bounded_height_family_estimate (z :: l) ((z :: l).map γ) z = γ z ∧
      (l.map fun x => bounded_height_family_estimate (z :: l) ((z :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨mapped_list_estimate_eq_image γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [mapped_list_estimate_eq_image γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ hγ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, by simpa using hγ, rfl⟩)
  obtain ⟨γ, hγ, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ (hγ α List.mem_cons_self)

end NumberFieldEmbeddings_1

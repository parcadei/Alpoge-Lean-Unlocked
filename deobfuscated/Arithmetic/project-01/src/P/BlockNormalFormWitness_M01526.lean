import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.NsmulMemAdjointRepresentation_M72952
import P.ExistsPolynomialRelationsOfIntegral_M24090
import P.TrdegOfIndependentCoordinatePolynomial_M57673
import P.SumReindexedEqSumDigits_M88834
import P.MemZmultiplesIffDvd_M34837
import P.ExistsBoundedLocalIdealExpansion_M92979

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106 finite_place_sum finite_place_sum.K
noncomputable section
namespace automorphic_forms_1

theorem coordinate_bounds_iff_bounded_witnesses {g r : ℕ} (P : ℕ → Prop) : CoordinateComplexityBounds (fun b => P (reindex_sigma_of_admissible g r b)) ↔
    ∀ a < r ^ g * r ^ g, ∃ b < r ^ g * r ^ g, dvd_four_mul_digit_differences g r a b ∧ P b := by
  refine ⟨fun h a u => ?_, fun h a => ?_⟩
  · obtain ⟨b, v, w⟩ := h ((reindex_sigma_of_admissible g r).symm ⟨a, u⟩)
    exact ⟨_, (reindex_sigma_of_admissible g r b).2, (mem_adjoint_iff_list_condition ⟨a, u⟩ _).1 (by rwa [Equiv.symm_apply_apply]), w⟩
  · obtain ⟨b, u, v, w⟩ := h _ (reindex_sigma_of_admissible g r a).2
    refine ⟨(reindex_sigma_of_admissible g r).symm ⟨b, u⟩, ?_, by simpa using w⟩
    have := (mem_adjoint_iff_list_condition (reindex_sigma_of_admissible g r a) ⟨b, u⟩).2 v
    rwa [Equiv.symm_apply_apply] at this

theorem linear_relations_of_encoded_equations {Ω : Type} [Field Ω] (e : Alg_100 →+* Ω)
    {A : (Alg_100 × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × Alg_100))} (ζ : Alg_100) (g r D N : ℕ)
    (hA : ∀ (l : ℕ) (x : List ℕ → Ω),
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → FiniteRelationWitnesses (Fin g) r, x (List.ofFn fun j => reindex_sigma_of_admissible g r (m j)) * row m (e ζ) M = 0)
    (Y : ℕ → Ω) (n : ℕ) (hn : n = r ^ g * r ^ g) :
    (∀ l < D + 1, ∀ x : ℕ → Ω,
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x (Encodable.encode t.1) * e t.2).sum = 0) →
      ((List.range (n ^ l)).map fun j =>
        x (Encodable.encode ((List.range l).map fun i => j / n ^ i % n)) *
        (((List.range l).map fun i => j / n ^ i % n).map Y).prod).sum = 0) ↔
      BlockNormalFormConditions (e ζ) D N fun b => Y (reindex_sigma_of_admissible g r b) := by
  subst hn
  refine forall_congr' fun l => imp_congr Nat.lt_succ_iff ?_
  have j : Function.Injective fun m : Fin l → FiniteRelationWitnesses (Fin g) r =>
      Encodable.encode (List.ofFn fun j => (reindex_sigma_of_admissible g r (m j) : ℕ)) := fun m m' h =>
    _root_.funext fun j => (reindex_sigma_of_admissible g r).injective
      (Fin.ext (congrFun (List.ofFn_injective (Encodable.encode_injective h)) j))
  rw [j.surjective_comp_right.forall]
  refine forall_congr' fun x => imp_congr ?_ ?_
  · simpa only [Nat.cast_le, Function.comp_apply] using hA l fun s => x (Encodable.encode s)
  · rw [← sum_reindexed_eq_sum_digits g r l fun s => x (Encodable.encode s) * (s.map Y).prod]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

attribute [local irreducible] Computable

open iterated_twisted_derivation.U in
theorem bounded_relation_complexity_of_presentation [Primcodable Alg_100] {e : MarkedSubalgebraFamily} (he : ComputableAlgebraicPresentation e) :
    iterated_twisted_derivation.U.HasBoundedRelationComplexity e fun (a : (Alg_100 × ℕ × ℕ) × ℕ × ℕ) l _ V =>
      CoordinateComplexityBounds (fun b => V 0 (reindex_sigma_of_admissible a.1.2.1 a.1.2.2 b) ≠ 0) ∧
        BlockNormalFormConditions (e l a.1.1) a.2.1 a.2.2 fun b => V 0 (reindex_sigma_of_admissible a.1.2.1 a.1.2.2 b) := by
  have := he.computable_arithmetic_of_effective
  obtain ⟨A, hA, h⟩ := exists_computable_relation_list
  obtain ⟨n, en⟩ : ∃ n : (Alg_100 × ℕ × ℕ) × ℕ × ℕ → ℕ,
    n = fun a => a.1.2.2 ^ a.1.2.1 * a.1.2.2 ^ a.1.2.1 := ⟨_, rfl⟩
  have hn : Computable n := by rw [en]; fun_prop
  have r : ComputablePred fun z : (((Alg_100 × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      dvd_four_mul_digit_differences z.1.1.1.2.1 z.1.1.1.2.2 z.1.2 z.2 :=
    val_166.comp_pow_eq_pow_comp computable_coordinate_relation (g := fun z : (((Alg_100 × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => (z.1.1.1.2, z.1.2, z.2))
      (by fun_prop)
  have a₁ : HasBoundedRelationComplexity e fun (a : (Alg_100 × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ i < n a, ∃ j < n a,
      dvd_four_mul_digit_differences a.1.2.1 a.1.2.2 i j ∧ ¬ V 0 j = 0 :=
    .polynomial_relation_bounded_forall hn (.polynomial_pair_bounded_exists (hn.comp .fst) (.eve_100 (.const r) ((IsTerm.exists_complex_lattice_realization 0 Computable.snd).eq .exists_bounded_local_ideal_expansion).prime_power_window_not))
  have h₁ : Computable fun x : ((Alg_100 × ℕ × ℕ) × ℕ × ℕ) × ℕ => A (x.1.1, x.2, x.1.2.2) :=
    hA.comp (by fun_prop)
  have a₃ : HasBoundedRelationComplexity e fun (x : ((Alg_100 × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V => ∀ w ∈ A (x.1.1, x.2, x.1.2.2),
      (w.map fun t => V 0 (Encodable.encode t.1) * e l t.2).sum = 0 :=
    .uniform_padic_forall_list h₁ ((IsTerm.is_term_list_sum ((IsTerm.exists_complex_lattice_realization 0 (val_166.polynomial_family_assignment (Computable.fst.comp .snd))).mul
      (.const (Computable.snd.comp .snd))) .snd).eq .exists_bounded_local_ideal_expansion)
  have h₂ : Computable fun z : (((Alg_100 × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      (List.range z.1.2).map fun i => z.2 / n z.1.1 ^ i % n z.1.1 := by fun_prop
  have h₃ : Computable fun x : ((Alg_100 × ℕ × ℕ) × ℕ × ℕ) × ℕ => List.range (n x.1 ^ x.2) := by
    fun_prop
  have a₄ : HasBoundedRelationComplexity e fun (x : ((Alg_100 × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V =>
      ((List.range (n x.1 ^ x.2)).map fun j =>
        V 0 (Encodable.encode ((List.range x.2).map fun i => j / n x.1 ^ i % n x.1)) *
        (((List.range x.2).map fun i => j / n x.1 ^ i % n x.1).map (V 1)).prod).sum = 0 :=
    (IsTerm.is_term_list_sum ((IsTerm.exists_complex_lattice_realization 0 (val_166.polynomial_family_assignment h₂)).mul (IsTerm.is_term_list_prod (IsTerm.exists_complex_lattice_realization 1 Computable.snd) h₂)) h₃).eq
      .exists_bounded_local_ideal_expansion
  have a₅ : HasBoundedRelationComplexity e fun (a : (Alg_100 × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ k < a.2.1 + 1, ∀ x : ℕ → PadicAlgCl l,
      (∀ w ∈ A (a.1, k, a.2.2), (w.map fun t => x (Encodable.encode t.1) * e l t.2).sum = 0) →
      ((List.range (n a ^ k)).map fun j =>
        x (Encodable.encode ((List.range k).map fun i => j / n a ^ i % n a)) *
        (((List.range k).map fun i => j / n a ^ i % n a).map (V 0)).prod).sum = 0 :=
    .polynomial_relation_bounded_forall (by fun_prop) (.all (a₃.projective_point_condition_mono a₄))
  refine (a₁.eve_100 a₅).finite_condition_congr ?_
  rintro ⟨⟨ζ, g, r⟩, D, N⟩ l _ V
  subst en
  exact and_congr (coordinate_bounds_iff_bounded_witnesses fun j => V 0 j ≠ 0).symm
    (linear_relations_of_encoded_equations _ ζ g r D N (fun k x => h ζ g r k N _ _ x) (V 0) _ rfl)

open iterated_twisted_derivation.U in
theorem block_normal_form_witness [Primcodable Alg_100] {e : MarkedSubalgebraFamily} (he : ComputableAlgebraicPresentation e) :
    ComputablePred fun a : ((Alg_100 × ℕ × ℕ) × ℕ × ℕ) × List Alg_100 =>
      CoordinateComplexityBounds (fun b => a.2.getD (reindex_sigma_of_admissible a.1.1.2.1 a.1.1.2.2 b) 0 ≠ 0) ∧
        BlockNormalFormConditions a.1.1.1 a.1.2.1 a.1.2.2 fun b => a.2.getD (reindex_sigma_of_admissible a.1.1.2.1 a.1.1.2.2 b) 0 := by
  have := he.computable_arithmetic_of_effective
  have hn : Computable fun a : ((Alg_100 × ℕ × ℕ) × ℕ × ℕ) × List Alg_100 =>
      a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1 := by fun_prop
  have hc : Computable fun x : (((Alg_100 × ℕ × ℕ) × ℕ × ℕ) × List Alg_100) × ℕ => x.1.2.getD x.2 0 := by
    fun_prop
  have d : HasBoundedRelationComplexity e fun (a : ((Alg_100 × ℕ × ℕ) × ℕ × ℕ) × List Alg_100) l _ _ => ∀ w : ℕ → PadicAlgCl l,
      (∀ i < a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1, w i = e l (a.2.getD i 0)) →
      CoordinateComplexityBounds (fun b => w (reindex_sigma_of_admissible a.1.1.2.1 a.1.1.2.2 b) ≠ 0) ∧
        BlockNormalFormConditions (e l a.1.1.1) a.1.2.1 a.1.2.2 fun b => w (reindex_sigma_of_admissible a.1.1.2.1 a.1.1.2.2 b) :=
    .all ((HasBoundedRelationComplexity.polynomial_relation_bounded_forall hn ((IsTerm.exists_complex_lattice_realization 0 Computable.snd).eq (.const hc))).projective_point_condition_mono ((bounded_relation_complexity_of_presentation he).comp .fst))
  refine (val_166.comp_pow_eq_pow_comp (d.computable_prime_zero_specialization he) (g := fun a => (a, 2)) (by fun_prop)).of_eq ?_
  rintro ⟨⟨⟨ζ, g, r⟩, D, N⟩, L⟩
  have k : (CoordinateComplexityBounds (fun b => e 2 (L.getD (reindex_sigma_of_admissible g r b) 0) ≠ 0) ∧
      BlockNormalFormConditions (e 2 ζ) D N fun b => e 2 (L.getD (reindex_sigma_of_admissible g r b) 0)) ↔
      CoordinateComplexityBounds (fun b => L.getD (reindex_sigma_of_admissible g r b) 0 ≠ 0) ∧ BlockNormalFormConditions ζ D N fun b => L.getD (reindex_sigma_of_admissible g r b) 0 := by
    rw [sum_monomials_eq_zero_of_row_relations]
    simp only [_root_.map_ne_zero, ← map_prod, ← map_mul, ← map_sum, _root_.map_eq_zero, K.BlockNormalFormConditions]
  refine ⟨fun ⟨_, h⟩ => k.1 (h _ fun _ _ => rfl), fun h => ⟨inferInstance, fun w hw => ?_⟩⟩
  simp only [fun b : FiniteRelationWitnesses (Fin g) r => hw _ (reindex_sigma_of_admissible g r b).2]
  exact k.2 h

end automorphic_forms_1

end

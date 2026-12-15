import P.ContDiffAndPolynomialOfLinearGenerator_M02267

namespace ind_102.PolynomialExtensions

open val_166 Polynomial
open FieldCoordinates

variable [Primcodable Alg_100]

theorem exists_computable_algebraic_enumeration [ComputableAlgebraicArithmetic] :
    ∃ R : ℕ → List Alg_100, Computable R ∧ ∀ b z, z ∈ R b ↔ z ∈ bounded_embedding_set b := by
  classical
  obtain ⟨R, h1, h2⟩ := computable_polynomial_roots
  have hq : Computable fun f : List ℤ => decide (∃ a ∈ f, a ≠ 0) :=
    (computable_pred_exists_mem_list (r := fun _ (a : ℤ) => a ≠ 0) (computable_pred_eq (by fun_prop) (by fun_prop)).not (by fun_prop)).decide
  refine ⟨fun b => ((lists_of_length_1 (IntegralFieldRealization.computable_realization_comp b) (b + 1)).filter fun f => decide (∃ a ∈ f, a ≠ 0)).flatMap
    fun f => R (f.map fun a : ℤ => (a : Alg_100)),
    com_100 (computable_filter (by fun_prop) (hq.comp Computable.snd)) (by fun_prop), fun b z => ?_⟩
  rw [exists_integer_polynomial_root]
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc]
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun ⟨a, ha, h0⟩ => ?_
  exact h2 _ ⟨a, List.mem_map.2 ⟨a, ha, rfl⟩, by simpa using h0⟩ z

theorem exists_measurable_bounded_enclosure [ComputableAlgebraicArithmetic] : ∃ S : List Alg_100 → List Alg_100 × ℕ, Computable S ∧ ∀ xs,
    (∀ z ∈ xs, z ∈ (S xs).1) ∧ ∀ z, z ∈ (S xs).1 ↔ z ∈ bounded_embedding_set (S xs).2 := by
  obtain ⟨R, h1, h2⟩ := exists_computable_algebraic_enumeration
  obtain ⟨b, shifted_commutator_sandwich_eq_zero, mul_106⟩ := matrix_span_of_local_relations (r := fun (xs : List Alg_100) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (by h_arg_6873) fun xs => by simpa [h2] using exists_common_embedding_bound xs
  exact ⟨fun xs => (R (b xs), b xs), by fun_prop, fun xs => ⟨mul_106 xs, h2 _⟩⟩

theorem computable_list_automorphism_orbit (hc : algebraic_numbers_coding) {A : Type} [Primcodable A] {l l' : A → List Alg_100} (hl : Computable l)
    (hl' : Computable l') : ComputablePred fun a => ∃ g : RingAut Alg_100, (l a).map g = l' a :=
  comp_pow_eq_pow_comp hc (hl.pair hl')

theorem exists_automorphism_fixing_set [ComputableAlgebraicArithmetic] (hc : algebraic_numbers_coding) :
    ∃ I : List Alg_100 × List Alg_100 → List (List Alg_100), Computable I ∧ ∀ fixed xs distinguished_filtration,
      distinguished_filtration ∈ I (fixed, xs) ↔ ∃ g : RingAut Alg_100, (∀ z ∈ fixed, g z = z) ∧ xs.map g = distinguished_filtration := by
  classical
  obtain ⟨R, h1, h2⟩ := exists_computable_algebraic_enumeration
  obtain ⟨b, shifted_commutator_sandwich_eq_zero, mul_106⟩ := matrix_span_of_local_relations (r := fun (xs : List Alg_100) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (computable_pred_forall_mem_list (r := fun (y : List Alg_100 × ℕ) z => z ∈ R y.2) (eval_pair_mem_of_variables_mem (by fun_prop) (by fun_prop))
      (by fun_prop)) fun xs => by simpa [h2] using exists_common_embedding_bound xs
  refine ⟨fun x => (lists_of_length_1 (R (b x.2)) x.2.length).filter fun distinguished_filtration =>
      decide (∃ g : RingAut Alg_100, (x.1 ++ x.2).map g = x.1 ++ distinguished_filtration),
    computable_filter (by fun_prop) (comp_pow_eq_pow_comp hc
      (g := fun y : (List Alg_100 × List Alg_100) × List Alg_100 => (y.1.1 ++ y.1.2, y.1.1 ++ y.2))
      (by fun_prop)).decide, fun fixed xs distinguished_filtration => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq, map_eq_iff_fixed, mem_lists_of_length_1]
  refine and_iff_right_of_imp ?_
  rintro ⟨g, -, rfl⟩
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  exact (h2 _ _).2 (aut_mem_bounded_embedding_set g ((h2 _ _).1 (mul_106 xs z hz)))

theorem computable_generated_membership [ComputableAlgebraicArithmetic] (hc : algebraic_numbers_coding) :
    ComputablePred fun x : Alg_100 × Alg_100 => x.2 ∈ gen x.1 := by
  obtain ⟨I, h1, h2⟩ := exists_automorphism_fixing_set hc
  refine (computable_pred_forall_mem_list (r := fun (x : Alg_100 × Alg_100) distinguished_filtration => distinguished_filtration = [x.2]) (computable_pred_eq (by fun_prop) (by fun_prop))
    (l := fun x => I ([x.1], [x.2])) (by fun_prop)).of_eq fun x => ?_
  simp only [mem_gen_iff_fixed, h2]
  constructor
  · intro h g hg
    simpa using h _ ⟨g, by simpa using hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    simpa using h g (by simpa using hg)

theorem orbit_membership_iff_exists_list_map [ComputableAlgebraicArithmetic] (hc : algebraic_numbers_coding) :
    ∃ I : Alg_100 × List Alg_100 → List (List Alg_100), Computable I ∧ ∀ α xs distinguished_filtration,
      distinguished_filtration ∈ I (α, xs) ↔ ∃ g : compatible_group_actions (gen α), xs.map g.1 = distinguished_filtration := by
  obtain ⟨I, h1, h2⟩ := exists_automorphism_fixing_set hc
  refine ⟨fun x => I ([x.1], x.2), by fun_prop, fun α xs distinguished_filtration => (h2 _ _ _).trans ?_⟩
  exact ⟨fun ⟨g, a, b⟩ => ⟨⟨g, mem_generator_stabilizer_iff.2 (a α (by simp))⟩, b⟩,
    fun ⟨g, b⟩ => ⟨g.1, by simpa using mem_generator_stabilizer_iff.1 g.2, b⟩⟩

end ind_102.PolynomialExtensions

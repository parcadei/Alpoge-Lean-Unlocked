import P.Eval2PderivSumSmulMap_M25460

namespace NumberFieldEmbeddings_1

open polynomial_degree_condition Eff_100 ind_102.val_166 IntermediateField

variable [Primcodable Alg_100]

attribute [local irreducible] The_100.ValuationExtensionAxioms in
theorem computable_lattice_data [ComputableAlgebraicArithmetic] : ComputablePred fun x : ((Alg_100 × ℕ × ℕ) × ℕ) × Sea_100 × Sea_100 =>
    (prime_level_slice x.1.2 x.2.1).ValuationExtensionAxioms (prime_level_slice x.1.2 ((x.2.1.1.1, x.2.2.1.2), x.2.2.2)) ℚ⟮x.1.1.1⟯ x.1.1.2.1 x.1.1.2.2 :=
  have x : Computable fun x : ((Alg_100 × ℕ × ℕ) × ℕ) × Sea_100 × Sea_100 => x.2.1 := exists_level_three_translate .snd
  have y : Computable fun x : ((Alg_100 × ℕ × ℕ) × ℕ) × Sea_100 × Sea_100 => x.2.2 := snd .snd
  (computable_matrix_data (C := fun x => x.2.1.2.1.1) (C' := fun x => x.2.2.2.1.1) (W := fun x => x.2.1.2.1.2.1)
    (W' := fun x => x.2.2.2.1.2.1) (F := fun x => x.2.1.2.2.2.2) (F' := fun x => x.2.2.2.2.2.2)
    (ν := fun x => x.2.1.2.1.2.2) (ν' := fun x => x.2.2.2.1.2.2) (snd .fst) (exists_level_three_translate (exists_level_three_translate x)) (snd (exists_level_three_translate x)) (snd (exists_level_three_translate y))
    (exists_level_three_translate (snd (exists_level_three_translate .fst))) (snd (snd (exists_level_three_translate .fst))) (exists_level_three_translate (exists_level_three_translate .fst)) (exists_level_three_translate (snd (snd x))) (exists_level_three_translate (snd (snd y)))
    (exists_level_three_translate (snd (snd (snd x)))) (exists_level_three_translate (snd (snd (snd y))))).of_eq fun _ => Iff.rfl

structure AlgebraicSearchCertificate (α δ ζ : Alg_100) (n g k q R : ℕ) (x : Sea_100) : Prop where
  exponent : x.1.1 = k
  length : x.2.2.2.1.length = x.1.2
  valid : (prime_level_slice g x).theta_value_entry_nonvanishing ℚ⟮α⟯ n
  two : (prime_level_slice g x).ThetaValueCompatibility ℚ⟮α⟯ (2 * δ)
  three : (prime_level_slice g x).ThetaTableReduction ℚ⟮α⟯ (3 * δ)
  exists_integral_tuple_of_valuation_bound : (prime_level_slice g x).InvariantPairApproximation ζ q R

theorem exists_algebraic_search_certificates (c : algebraic_numbers_coding_condition) (D : DecidableAlgebraicTables) :
    ∃ L : (((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × ℕ × Alg_100 × ℕ × ℕ → List Sea_100, Computable L ∧ ∀ α δ n g H k ζ q R,
      (∀ x ∈ L ((((α, δ), n), g, H), k, ζ, q, R), AlgebraicSearchCertificate α δ ζ n g k q R x) ∧
      ∀ m (c : The_100 g k m), c.theta_value_entry_nonvanishing ℚ⟮α⟯ n → c.ThetaValueCompatibility ℚ⟮α⟯ (2 * δ) → c.ThetaTableReduction ℚ⟮α⟯ (3 * δ) → c.InvariantPairApproximation ζ q R →
        c.projective_point_field_condition H → ∃ y, ((k, m), y) ∈ L ((((α, δ), n), g, H), k, ζ, q, R) ∧ prime_level_slice g ((k, m), y) = c := by
  classical
  have : ComputableAlgebraicArithmetic := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := ind_102.PolynomialExtensions.exists_computable_algebraic_enumeration
  have π : Computable fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := exists_level_three_translate (snd .fst)
  have T := pow (mul (mul (const 16) (exists_level_three_translate .snd)) (computable_extension_degree_bound_1 π (exists_level_three_translate .snd))) π
  have H := exists_preimage_of_polynomial_relation (add (snd (Computable.snd (α := (Alg_100 × Alg_100) × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_flat_map_2 (computable_list_product H (computable_list_product H H)) (computable_algebraic_search_list π
    (exists_level_three_translate .snd) (exists_level_three_translate (snd .snd)) (snd (snd .snd)) (mul T T) (computable_polynomial_level_bound_1 π (exists_level_three_translate .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × Sea_100 => x.2.2 := snd .snd
  have v : ComputablePred fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × Sea_100 =>
      (prime_level_slice x.1.2.1 x.2).theta_value_entry_nonvanishing ℚ⟮x.1.1.1.1⟯ x.1.1.2 :=
    normalized_gap_basis_of_search D (exists_level_three_translate (snd .fst)) (exists_level_three_translate (exists_level_three_translate .snd)) (snd (exists_level_three_translate .snd)) (snd (exists_level_three_translate .fst)) (exists_level_three_translate (exists_level_three_translate x))
      (exists_level_three_translate (snd (exists_level_three_translate x))) (exists_level_three_translate (snd x)) (snd (snd (snd x))) (snd (snd (exists_level_three_translate x))) (exists_level_three_translate (snd (snd x)))
        (exists_level_three_translate (exists_level_three_translate (exists_level_three_translate .fst)))
  have w : ComputablePred fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × Sea_100 =>
      (prime_level_slice x.1.2.1 x.2).ThetaValueCompatibility ℚ⟮x.1.1.1.1⟯ (2 * x.1.1.1.2) :=
    theta_value_compatibility_of_family (exists_level_three_translate (snd .fst)) (normalized_inverse_mul (const 2) (snd (exists_level_three_translate (exists_level_three_translate .fst)))) (exists_level_three_translate (exists_level_three_translate .snd)) (snd (exists_level_three_translate .snd))
      (exists_level_three_translate (exists_level_three_translate (exists_level_three_translate .fst))) (exists_level_three_translate (exists_level_three_translate x)) (exists_level_three_translate (snd x)) (snd (snd (exists_level_three_translate x)))
  have u : ComputablePred fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × Sea_100 =>
      (prime_level_slice x.1.2.1 x.2).ThetaTableReduction ℚ⟮x.1.1.1.1⟯ (3 * x.1.1.1.2) :=
    theta_table_reduction_over_adjoin (exists_level_three_translate (snd .fst)) (normalized_inverse_mul (const 3) (snd (exists_level_three_translate (exists_level_three_translate .fst)))) (exists_level_three_translate (snd (exists_level_three_translate x)))
      (exists_level_three_translate (exists_level_three_translate .snd)) (snd (exists_level_three_translate .snd)) (exists_level_three_translate (exists_level_three_translate (exists_level_three_translate .fst))) (exists_level_three_translate (exists_level_three_translate x)) (exists_level_three_translate (snd x))
  have L' := computable_filter_of_computable_pred L (eventually_mono (eventually_mono v (eventually_mono w u)) (computable_pred_eq (tuple_height (exists_level_three_translate (snd (snd x)))) (snd (exists_level_three_translate .snd))))
  have y : Computable fun x : ((((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × ℕ × Alg_100 × ℕ × ℕ) × Sea_100 => x.1.2.2 := snd (snd .fst)
  have f : ComputablePred fun x : ((((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ) × ℕ × Alg_100 × ℕ × ℕ) × Sea_100 => x.2.1.1 ≠ 0 ∧
      (prime_level_slice x.1.1.2.1 x.2).InvariantPairApproximation x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 :=
    computable_theta_table_predicate (exists_level_three_translate (snd (exists_level_three_translate .fst))) (exists_level_three_translate (exists_level_three_translate .snd)) (exists_level_three_translate (snd y)) (snd (snd y)) (exists_level_three_translate y)
      (exists_level_three_translate (exists_level_three_translate (snd .snd))) (exists_level_three_translate (snd (exists_level_three_translate (snd .snd))))
  refine ⟨_, computable_filter_of_computable_pred (L'.comp .fst) (eventually_mono f (computable_pred_eq (exists_level_three_translate (exists_level_three_translate .snd)) (exists_level_three_translate (snd .fst)))),
    fun α δ n g H k ζ q R => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun y ⟨⟨_, ⟨v, w, u⟩, l⟩, f, e⟩ => ⟨e, l, v, w, u, f.2⟩, fun m c v w u f o => ?_⟩
  obtain ⟨y, p, rfl⟩ := exists_finset_encoder_decoder v fun z q => (s H z).2 (o.2 z q)
  have l := (ind_102.FieldCoordinates.mem_lists_of_length_1.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
    (List.mem_product.1 p).2).2).2).1).1
  have := o.1
  exact ⟨_, ⟨⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
    ⟨v, w, u⟩, l⟩, ⟨v.ne_zero, f⟩, trivial⟩, rfl⟩

theorem exists_computable_primitive_roots (c : algebraic_numbers_coding_condition) :
    ∃ Z : ℕ → Alg_100, Computable Z ∧ ∀ N, N ≠ 0 → IsPrimitiveRoot (Z N) N := by
  have : ComputableAlgebraicArithmetic := ⟨c.1, c.2⟩
  obtain ⟨Z, int_109, z⟩ := matrix_span_of_local_relations (r := fun (N : ℕ) (ζ : Alg_100) => ζ ^ N = 1 ∧ ∀ l ∈ List.range N, 0 < l → ¬ ζ ^ l = 1)
    (eventually_mono (computable_pred_eq (computable_pow_of_computable_exponent .snd .fst) (const 1)) (computable_pred_forall_mem_list (r := fun (x : ℕ × Alg_100) l => 0 < l → ¬ x.2 ^ l = 1)
      (computable_pred_imp (prod_lt_prod_iff (const 0) .snd) (computable_pred_eq (computable_pow_of_computable_exponent (snd .fst) .snd) (const 1)).not) (exists_preimage_of_polynomial_relation .fst))) fun N => by
    rcases eq_or_ne N 0 with rfl | o
    · exact ⟨1, pow_zero _, by simp⟩
    have := NeZero.mk o
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Alg_100 N
    exact ⟨ζ, h.pow_eq_one, fun l m p => h.pow_ne_one_of_pos_of_lt p.ne' (List.mem_range.1 m)⟩
  exact ⟨Z, int_109, fun N o => .mk_of_lt _ o.bot_lt (z N).1 fun l p m => (z N).2 l (List.mem_range.2 m) p⟩

end NumberFieldEmbeddings_1

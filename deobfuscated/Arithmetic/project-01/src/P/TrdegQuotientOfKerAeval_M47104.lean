import P.ExistsAlgebraicSearchCertificates_M97169
import P.CardLePowOfBinaryMapHeightBound_M41485

namespace NumberFieldEmbeddings_1

open polynomial_degree_condition Eff_100 NumberField IntermediateField int_106.Int_102

theorem Isomorphic_1.trdeg_quotient_of_ker_aeval {K : Equ_100} {A B : Abe_100 K} (h : Isomorphic_1 A B) : dim A = dim B := by
  obtain ⟨f, -⟩ := h
  exact congrArg (fun x => (WithBot.unbotD 0 x).toNat) (IsHomeomorph.topologicalKrullDim_eq _
    (AlgebraicGeometry.Scheme.homeoOfIso ((CategoryTheory.Over.forget _).mapIso f)).isHomeomorph)

noncomputable def equations (g : ℕ) (x : Sea_100) : intermediate_field_type :=
  (x.2.2.2.1, x.2.2.2.2.map (valuation_monomial_lt_comparison (polynomial_level_bound g (16 * x.1.1)) x.1.2))

def scaled_factorial_degree_bound (g q d : ℕ) : ℕ := 9 * (q * q * (number_field_degree_bound_2 g q d).factorial)

variable [Primcodable Alg_100]

private theorem exists_local_approximation_bound (field : algebraic_numbers_coding_condition) {D H : ℕ → ℕ → ℕ} {q : ℕ → ℕ}
    (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) :
    ∃ R : ((Alg_100 × Alg_100) × ℕ) × ℕ → List intermediate_field_type, Computable R ∧ ∀ α δ n g, ∃ (ζ : Alg_100) (k : ℕ) (L : List Sea_100),
      k = scaled_factorial_degree_bound g (q n) (D n (q n)) ∧ IsPrimitiveRoot ζ (2 * extension_degree_bound g k ^ 2) ∧
      R (((α, δ), n), g) = (card_le_pow_of_binary_map_height_bound (fun x y => open Classical in decide ((prime_level_slice g x).ValuationExtensionAxioms
        (prime_level_slice g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L).map (equations g) ∧
      (∀ x ∈ L, AlgebraicSearchCertificate α δ ζ n g k (q n) (number_field_degree_bound_2 g (q n) (D n (q n))) x) ∧
      ∀ m (c : The_100 g k m), c.theta_value_entry_nonvanishing ℚ⟮α⟯ n → c.ThetaValueCompatibility ℚ⟮α⟯ (2 * δ) → c.ThetaTableReduction ℚ⟮α⟯ (3 * δ) →
        c.InvariantPairApproximation ζ (q n) (number_field_degree_bound_2 g (q n) (D n (q n))) → c.projective_point_field_condition (H n k) →
          ∃ y, ((k, m), y) ∈ L ∧ prime_level_slice g ((k, m), y) = c := by
  classical
  have : ind_102.val_166.ComputableAlgebraicArithmetic := ⟨field.1, field.2⟩
  obtain ⟨L, hL, l⟩ := exists_algebraic_search_certificates field (decidable_algebraic_tables_of_coding field)
  obtain ⟨Z, int_109, z⟩ := exists_computable_primitive_roots field
  have n : Computable fun x : ((Alg_100 × Alg_100) × ℕ) × ℕ => x.1.2 := ind_102.val_166.snd .fst
  have q' := hq.comp n
  have d := hD.comp n q'
  have r : Computable fun x : ((Alg_100 × Alg_100) × ℕ) × ℕ => number_field_degree_bound_2 x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    ind_102.val_166.add (ind_102.val_166.add (ind_102.val_166.add (ind_102.val_166.mul (computable_polynomial_level_bound_1 .snd q') d) (ind_102.val_166.mul (.const 8) d))
      (ind_102.val_166.mul d d)) (.const 1)
  have k : Computable fun x : ((Alg_100 × Alg_100) × ℕ) × ℕ => scaled_factorial_degree_bound x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    ind_102.val_166.mul (.const 9) (ind_102.val_166.mul (ind_102.val_166.mul q' q') (ind_102.val_166.counting_profile_condition_factorial r))
  have ζ := int_109.comp (ind_102.val_166.mul (.const 2) (ind_102.val_166.pow (computable_extension_degree_bound_1 .snd k) (.const 2)))
  have c := hL.comp ((Computable.fst.pair (Computable.snd.pair (hH.comp n k))).pair (k.pair (ζ.pair (q'.pair r))))
  have T := (ind_102.val_166.comp_pow_eq_pow_comp computable_lattice_data (g := fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ) × Sea_100 × Sea_100 =>
    (((x.1.1.1.1, q x.1.1.2, D x.1.1.2 (q x.1.1.2)), x.1.2), x.2)) ((((ind_102.val_166.exists_level_three_translate (ind_102.val_166.exists_level_three_translate (ind_102.val_166.exists_level_three_translate .fst))).pair
      ((q'.comp .fst).pair (d.comp .fst))).pair (ind_102.val_166.snd .fst)).pair .snd)).decide
  have x : Computable fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ) × Sea_100 => x.2.2.2.2 := ind_102.val_166.snd (ind_102.val_166.snd (ind_102.val_166.snd .snd))
  have e : Computable fun x : (((Alg_100 × Alg_100) × ℕ) × ℕ) × Sea_100 => equations x.1.2 x.2 := (ind_102.val_166.exists_level_three_translate x).pair
    (computable_polynomial_map (computable_polynomial_level_bound_1 (ind_102.val_166.snd .fst) (ind_102.val_166.exists_level_three_translate (ind_102.val_166.exists_level_three_translate .snd))) (ind_102.val_166.snd (ind_102.val_166.exists_level_three_translate .snd))
      (ind_102.val_166.snd x))
  refine ⟨_, computable_list_map_3 (computable_pairwise_selection (T := fun (a : ((Alg_100 × Alg_100) × ℕ) × ℕ) x y => decide ((prime_level_slice a.2 x).ValuationExtensionAxioms
    (prime_level_slice a.2 ((x.1.1, y.1.2), y.2)) ℚ⟮a.1.1.1⟯ (q a.1.2) (D a.1.2 (q a.1.2)))) T c) e, fun α δ n g =>
      ⟨_, _, _, rfl, z _ ?_, rfl, l _ _ _ _ _ _ _ _ _⟩⟩
  have := q₀ n
  unfold extension_degree_bound polynomial_level_bound scaled_factorial_degree_bound
  positivity

theorem algebraic_number_encoding_bound (field : algebraic_numbers_coding_condition) {β : ℕ → ℕ} {D H : ℕ → ℕ → ℕ}
    {q : ℕ → ℕ} (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) (covers : field_coordinate_relations β)
    (sound : isomorphic_of_invariant_pair_approximation) (complete : theta_pair_valuation_extension_bound β D) (exists_integral_tuple_of_valuation_bound : uniform_polynomial_height_condition β q H) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → bounded_field_list_1 R b := by
  classical
  obtain ⟨R, hR, linear_functional_bound_of_thresholds⟩ := exists_local_approximation_bound field hD hH hq q₀
  obtain ⟨N, hN, level⟩ := exists_projective_data_at_blowup_stage field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g), ind_102.val_166.com_100
    (ind_102.val_166.exists_preimage_of_polynomial_relation (ind_102.val_166.add .snd (.const 1))) (h := fun (x : (Alg_100 × Alg_100) × ℕ) g => R ((x.1, N x), g))
    (hR.comp (((ind_102.val_166.exists_level_three_translate .fst).pair (hN.comp .fst)).pair .snd)), fun b hb => ?_⟩
  have key (α δ : Alg_100) [NumberField ℚ⟮α⟯] (deg : Module.finrank ℚ ℚ⟮α⟯ ≤ b) (m : δ ∈ ℚ⟮α⟯) (o : δ ≠ 0)
      (i : IsIntegral ℤ δ) (g : ℕ) (hg : g ≤ b) :
      (∀ x ∈ R (((α, δ), N ((α, δ), b)), g), ∃ A : Abe_100 ℚ⟮α⟯, dim A = g ∧ ThetaValueCompatibility b δ A ∧ CompatiblePolynomialPresentation x A) ∧
      (∀ A : Abe_100 ℚ⟮α⟯, dim A = g → ThetaValueCompatibility b δ A → ∃ x ∈ R (((α, δ), N ((α, δ), b)), g), CompatiblePolynomialPresentation x A) ∧
      (R (((α, δ), N ((α, δ), b)), g)).Pairwise fun x y =>
        ∀ A B : Abe_100 ℚ⟮α⟯, CompatiblePolynomialPresentation x A → CompatiblePolynomialPresentation y B → ¬ Isomorphic_1 A B := by
    obtain ⟨h₂, h₃, scaled_ball_mean_le_integral, exi_138⟩ := level α δ b
    replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
    obtain ⟨ζ, k, L, hk, root, e, pass, algebraic_search_list⟩ := linear_functional_bound_of_thresholds α δ (N ((α, δ), b)) g
    generalize N ((α, δ), b) = n at *
    obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : Alg_100) = δ :=
      ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
    have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : Alg_100) = 2 * ((x : ℚ⟮α⟯) : Alg_100) := rfl
    have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : Alg_100) = 3 * ((x : ℚ⟮α⟯) : Alg_100) := rfl
    have nine : 9 ∣ k := hk ▸ dvd_mul_right _ _
    have above {A : Abe_100 ℚ⟮α⟯} (good : ThetaValueCompatibility b ((x : ℚ⟮α⟯) : Alg_100) A) : abelian_variety_bound (β n) n A :=
      ⟨good.1.trans (hb _ h₃), fun w E l => ((frobenius_derivative_criterion x).1 good.2).1 w E
        (le_antisymm (abs_le_one_of_is_integral (E.e.comp (algebraMap ℚ⟮α⟯ Alg_100)) (2 * x)) (two ▸ exi_138 _ E.e o l))⟩
    have matrix_bound_of_analytic_bound (y) (hy : y ∈ L) : ∃ A : Abe_100 ℚ⟮α⟯, dim A = g ∧ ThetaValueCompatibility b ((x : ℚ⟮α⟯) : Alg_100) A ∧
        (prime_level_slice g y).Isw_100 A ∧ CompatiblePolynomialPresentation (equations g y) A := by
      have p := pass y hy
      obtain ⟨A, dim, h_arg_8353, -⟩ := p.valid.base_change_degree_discriminant_bound
      exact ⟨A, dim, ⟨dim.trans_le hg, (frobenius_derivative_criterion x).2 ⟨(p.valid.double_mem_iff_local_condition h_arg_8353 x).1 (two ▸ p.two),
        (p.valid.theta_reduction_of_weighted_system (p.exponent ▸ nine) (p.valid.weighted_monomial_system_estimate covers h₂ deg scaled_ball_mean_le_integral (hg.trans (hb _ h₃)))
          h_arg_8353 x).1 (three ▸ p.three)⟩⟩, h_arg_8353, compatible_presentation_of_gap_basis p.length p.valid A h_arg_8353⟩
    obtain ⟨sub, pair, cover⟩ := pairwise_and_cover_of_selection (fun x y => open Classical in decide ((prime_level_slice g x).ValuationExtensionAxioms
      (prime_level_slice g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L
    rw [e]
    refine ⟨List.forall_mem_map.2 fun y hy => (matrix_bound_of_analytic_bound y (sub.subset hy)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩,
      ?_, List.pairwise_map.2 (pair.imp_of_mem ?_)⟩
    · rintro A rfl good
      obtain ⟨p, p'⟩ := (frobenius_derivative_criterion x).1 good.2
      obtain ⟨m, c, valid, small, h_arg_8353, f⟩ := exists_integral_tuple_of_valuation_bound _ n A k _ ζ h₂ deg scaled_ball_mean_le_integral (above good)
        (by have := q₀ n; rw [hk, scaled_factorial_degree_bound]; positivity) (Dvd.intro_left 9 hk.symm) root
      obtain ⟨y, hy, rfl⟩ := algebraic_search_list m c valid (two ▸ (valid.double_mem_iff_local_condition h_arg_8353 x).2 p) (three ▸
        (valid.theta_reduction_of_weighted_system nine (valid.weighted_monomial_system_estimate covers h₂ deg scaled_ball_mean_le_integral (hg.trans (hb _ h₃))) h_arg_8353 x).2 p') f small
      obtain h | ⟨⟨⟨k', m'⟩, z⟩, hz, h⟩ := cover _ hy
      · exact ⟨_, List.mem_map_of_mem h, compatible_presentation_of_gap_basis (pass _ hy).length valid A h_arg_8353⟩
      · obtain ⟨B, -, -, d, p⟩ := matrix_bound_of_analytic_bound _ (sub.subset hz)
        have u := pass _ (sub.subset hz)
        obtain rfl : k' = k := u.exponent
        exact ⟨_, List.mem_map_of_mem hz, p.the_101
          (sound _ n n _ _ _ _ _ _ ζ _ _ A B valid u.valid f u.exists_integral_tuple_of_valuation_bound h_arg_8353 d (by simpa using h))⟩
    · rintro ⟨⟨k₁, m₁⟩, y⟩ ⟨⟨k₂, m₂⟩, z⟩ hy hz h A B p p' j
      obtain ⟨A', -, good, d, r⟩ := matrix_bound_of_analytic_bound _ (sub.subset hy)
      obtain ⟨B', -, -, d', r'⟩ := matrix_bound_of_analytic_bound _ (sub.subset hz)
      have u := pass _ (sub.subset hy)
      have v := pass _ (sub.subset hz)
      obtain rfl : k₁ = k := u.exponent
      obtain rfl : k₂ = k₁ := v.exponent
      exact (show ¬ _ by simpa using h) (complete _ n n n _ _ _ _ _ _ ζ _ _ A' B' deg scaled_ball_mean_le_integral (hg.trans (hb _ h₃)) (above good)
        u.valid v.valid u.exists_integral_tuple_of_valuation_bound v.exists_integral_tuple_of_valuation_bound d d' (((p'.the_101 j).the_101 (r.uniformization_kernel_comparison p)).uniformization_kernel_comparison r'))
  refine ⟨fun α δ _ deg m o i => ⟨fun x hx => ?_, fun A good => ?_⟩, fun α δ _ deg m o i =>
    List.pairwise_flatMap.2 ⟨fun g hg => (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).2.2,
      List.pairwise_lt_range.imp_of_mem fun {g g'} hg hg' l x hx y hy A B p p' j => l.ne ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    exact ((key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx).imp fun _ h => h.2
  · obtain ⟨x, hx, p⟩ := (key α δ deg m o i _ good.1).2.1 A rfl good
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, p⟩
  · obtain ⟨A', rfl, -, r⟩ := (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx
    obtain ⟨B', rfl, -, r'⟩ := (key α δ deg m o i g' (Nat.lt_succ_iff.1 (List.mem_range.1 hg'))).1 y hy
    exact (r.uniformization_kernel_comparison p).trdeg_quotient_of_ker_aeval.trans (j.trdeg_quotient_of_ker_aeval.trans (p'.uniformization_kernel_comparison r').trdeg_quotient_of_ker_aeval)

end NumberFieldEmbeddings_1

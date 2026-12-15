module
public import P.Value_M88451
public import P.RowDependenceOrExistsInvertibleMinor_M04981
public import P.AevalVarsEqMap_M93490
public import P.DegreeCostLeIterate_M67079
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.substitution_of_integral_polynomial_tests

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype local_bound_of_relation_and_growth

section
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {X : L}

theorem aeval_delta_ne_zero (M : ProjectiveImageCriterion s ρ w θ u v X n) :
    aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term X w)) M.Δ ≠ 0 := by
  intro h
  apply M.ne_zero.2.2.1
  have h' : aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term X w)) (map (Int.castRingHom ℚ) M.Δ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact h
  have h0 := M.indep.eq_zero_of_aeval_eq_zero _ h'
  exact map_injective _ Int.cast_injective (by rw [h0, map_zero])

theorem minor_term_base_value (M : ProjectiveImageCriterion s ρ w θ u v X n) : M.value_1 ∘ M.base = filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term X w) := by
  funext j
  simp only [Function.comp_apply, ProjectiveImageCriterion.value_1, M.integral_polynomial_condition_79.1 j]
  exact mul_div_cancel_left₀ _ (aeval_delta_ne_zero M)

theorem aeval_tower_apply (M : ProjectiveImageCriterion s ρ w θ u v X n) (i : ℕ) : aeval M.value_1 (M.rel i) = 0 := by
  have hmem : map (Int.castRingHom ℚ) (M.rel i) ∈ RingHom.ker (aeval (R := ℚ) M.value_1) := by
    rw [show RingHom.ker (aeval (R := ℚ) M.value_1) = _ from M.relations]
    exact Ideal.subset_span ⟨i, rfl⟩
  rw [RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap] at hmem
  exact hmem

theorem value_integral_over_base (M : ProjectiveImageCriterion s ρ w θ u v X n) (k : Fin M.N) :
    IsIntegral (number_field_absolute_value_condition_33.rat_adjoin_range (M.value_1 ∘ M.base)) (M.value_1 k) := by
  rw [minor_term_base_value]
  set t := filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term X w)
  let φ : MvPolynomial (Fin (n + 2)) ℤ →+* number_field_absolute_value_condition_33.rat_adjoin_range t :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : number_field_absolute_value_condition_33.rat_adjoin_range t)).toRingHom
  refine ⟨(M.eqn k).map φ, (M.monic.2 k).map φ, ?_⟩
  have hφ : (algebraMap (number_field_absolute_value_condition_33.rat_adjoin_range t) L).comp φ = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · simp [φ]
  rw [Polynomial.eval₂_map, hφ]
  exact M.integral_polynomial_eq k

end

theorem bounded_polynomial_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

abbrev sta_100 (N s n : ℕ) : Type :=
  Fin s ⊕ (Unit ⊕ {p : (B : Finset (Fin N)) × (B → Fin s) // p.1.card + (n + 2) = N})

def theta_coordinate_products {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) : sta_100 N s n → MvPolynomial (Fin N) ℤ
  | .inl i => rel i
  | .inr (.inl _) => rename b Δ
  | .inr (.inr p) => row_100 rel p.1.1 fun i => (p.1.2 i : ℕ)

def exists_uniform_model_threshold {σ : Type} (r : MvPolynomial σ ℤ) (rel : ℕ → MvPolynomial σ ℤ) : ℕ → MvPolynomial σ ℤ
  | 0 => r
  | i + 1 => rel i

theorem span_relations_of_eventually_zero {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hrel : ∀ i, s ≤ i → rel i = 0) :
    Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪ {map (Int.castRingHom ℚ) (rename b Δ)} ∪
      {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (row_100 rel B e)}) ≤
    number_field_absolute_value_condition_33.ideal_of_integer_polynomials ℚ (theta_coordinate_products (s := s) rel b Δ) := by
  rw [Ideal.span_le]
  rintro p ((⟨i, rfl⟩ | rfl) | ⟨B, e, hB, rfl⟩)
  · by_cases hi : i < s
    · exact Ideal.subset_span ⟨.inl ⟨i, hi⟩, rfl⟩
    · show map _ (rel i) ∈ _
      rw [hrel i (not_lt.mp hi), map_zero]; exact zero_mem _
  · exact Ideal.subset_span ⟨.inr (.inl ()), rfl⟩
  · by_cases he : ∀ i, e i < s
    · exact Ideal.subset_span ⟨.inr (.inr ⟨⟨B, fun i => ⟨e i, he i⟩⟩, hB⟩), rfl⟩
    · push_neg at he
      obtain ⟨i, hi⟩ := he
      have h0 : row_100 rel B e = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hrel _ hi]
      rw [h0, map_zero]; exact zero_mem _

theorem card_standard_monomial_index_le (N s n : ℕ) : card (sta_100 N s n) ≤ s + 1 + 2 ^ N * (s + 1) ^ N := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have h1 := Fintype.card_subtype_le (fun p : (B : Finset (Fin N)) × (B → Fin s) => p.1.card + (n + 2) = N)
  have h2 : card ((B : Finset (Fin N)) × (B → Fin s)) ≤ 2 ^ N * (s + 1) ^ N := by
    rw [Fintype.card_sigma]
    calc ∑ B : Finset (Fin N), card (B → Fin s) ≤ ∑ _B : Finset (Fin N), (s + 1) ^ N := by
          refine Finset.sum_le_sum fun B _ => ?_
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          calc s ^ B.card ≤ (s + 1) ^ B.card := Nat.pow_le_pow_left (Nat.le_succ s) _
            _ ≤ (s + 1) ^ N := Nat.pow_le_pow_right (Nat.succ_pos s) (by simpa using B.card_le_univ)
      _ = 2 ^ N * (s + 1) ^ N := by simp [Finset.card_univ, Fintype.card_finset]
  omega

theorem bounded_standard_monomial_relation {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hN : N ≤ s) (hrel : ∀ i, Bounded_1 s (rel i)) (hΔ : Bounded_1 s Δ)
    (j : sta_100 N s n) : Bounded_1 (s * (3 * s)) (theta_coordinate_products rel b Δ j) := by
  have hs : s ≤ s * (3 * s) := by rcases Nat.eq_zero_or_pos s with h | h <;> [simp [h]; nlinarith]
  rcases j with i | _ | ⟨⟨B, e⟩, hB⟩
  · exact bounded_polynomial_mono hs (hrel i)
  · exact bounded_polynomial_mono hs ((bombieri_lang_height_conjecture_holds_1 (Fin (n + 2)) (Fin N) s s Δ 0).2.2.2.2.2.2.2.2.2.1 hΔ b)
  · have h_loc_576 : ∀ i j : B, Bounded_1 (2 * s) (pderiv (j : Fin N) (rel (e i : ℕ))) := fun i j =>
      (bombieri_lang_height_conjecture_holds_1 (Fin N) (Fin N) s s (rel (e i : ℕ)) 0).2.2.2.2.2.2.2.2.1 (hrel _) j
    have dif_105 := (bombieri_lang_height_conjecture_holds_1 (Fin N) B (2 * s) (2 * s) 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i : ℕ))) fun i j => h_loc_576 i j
    have hB' : card B ≤ s := (Fintype.card_coe B ▸ B.card_le_univ.trans (by simpa using hN))
    refine bounded_polynomial_mono ?_ dif_105
    calc card B * (2 * s + card B) ≤ s * (2 * s + s) := Nat.mul_le_mul hB' (by omega)
      _ = s * (3 * s) := by ring

theorem auxiliary_index_card_le {G : ℕ → ℕ} (hG : Num_100 G) (s : ℕ) :
    s + s + 1 + (s + 1 + 2 ^ s * (s + 1) ^ s) ≤ G^[6] s ∧ s * (3 * s) ≤ G^[6] s := by
  have h0 : s ≤ G^[0] s := le_rfl
  have hs1 : s + 1 ≤ G^[1] s := hG.add_le_iterate_succ_of_le_iterate_2 1 s
  have hs : s ≤ G^[1] s := hG.le_iterate_of_growth 1 s
  have hp : (s + 1) ^ s ≤ G^[2] s := hG.pow_le_span_bounded_monomials hs1 hs
  have h2 : 2 ^ s ≤ G^[2] s := hG.up (hG.two_pow_succ_le_of_scale_separation h0) (by norm_num)
  have hm : 2 ^ s * (s + 1) ^ s ≤ G^[3] s := hG.mat_101 h2 hp
  have h_le_7763 : s + 1 ≤ G^[3] s := hG.up hs1 (by norm_num)
  have ha : s + 1 + 2 ^ s * (s + 1) ^ s ≤ G^[4] s := hG.lev_100 h_le_7763 hm
  have hss : s + s + 1 ≤ s + 1 + 2 ^ s * (s + 1) ^ s := by
    have h3 := Nat.lt_two_pow_self (n := s)
    have h4 : 1 ≤ (s + 1) ^ s := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hss' : s + s ≤ G^[1] s := hG.lev_100 h0 h0
  have h3s : s + s + s ≤ G^[2] s := hG.lev_100 hss' hs
  refine ⟨hG.up (hG.lev_100 (hss.trans ha) ha) (by norm_num), hG.up ?_ (by norm_num : 3 ≤ 6)⟩
  calc s * (3 * s) = s * (s + s + s) := by ring
    _ ≤ G^[3] s := hG.mat_101 (hG.up hs (by norm_num)) h3s

theorem polynomial_elimination_of_integral_bounds (hE : integral_polynomial_condition_37) (hS : integral_multivariate_condition_1) : substitution_of_integral_polynomial_tests := by
  intro stable_subspace_of_commuting_span G hG growth_duality_hypotheses_of_size_bounds s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M hΔ
  obtain ⟨hn, -, h_arg_3566, -, -, -, h_mem_1729, -, h_arg_2525, h_mem_1283⟩ := M.size
  obtain ⟨r₀, hr₀, h_loc_12384⟩ := hE stable_subspace_of_commuting_span L M.N n M.value_1 M.base M.rel M.Δ
    (by rw [minor_term_base_value]; exact M.indep) (value_integral_over_base M) M.closed M.relations hΔ
  have log_height_le_of_size_bound := auxiliary_index_card_le hG s
  have hcard : M.N + (n + 1) + card (sta_100 M.N s n) ≤ G^[6] s := by
    have hc := card_standard_monomial_index_le M.N s n
    have ten_101 : 2 ^ M.N * (s + 1) ^ M.N ≤ 2 ^ s * (s + 1) ^ s :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h_mem_1729) (Nat.pow_le_pow_right (by omega) h_mem_1729)
    have := log_height_le_of_size_bound.1
    omega
  have hbdd : ∀ j, Bounded_1 (G^[6] s) (theta_coordinate_products (s := s) M.rel M.base M.Δ j) :=
    fun j => bounded_polynomial_mono log_height_le_of_size_bound.2 (bounded_standard_monomial_relation _ _ _ h_mem_1729 h_arg_2525 h_arg_3566 j)
  obtain ⟨res, h_ne_zero_432, h_mem_981, h_arg_10005⟩ := hS G hG growth_duality_hypotheses_of_size_bounds.2.1 (G^[6] s) M.N (n + 1) (sta_100 M.N s n)
    (theta_coordinate_products (s := s) M.rel M.base M.Δ) (M.base ∘ Fin.succ) hcard hbdd
    ⟨r₀, hr₀, span_relations_of_eventually_zero M.rel M.base M.Δ h_mem_1283 h_loc_12384⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h_arg_10005
  set h_loc_15086 := rename (M.base ∘ Fin.succ) res -
    ∑ j : Unit ⊕ {p : (B : Finset (Fin M.N)) × (B → Fin s) // p.1.card + (n + 2) = M.N},
      c (.inr j) * theta_coordinate_products (s := s) M.rel M.base M.Δ (.inr j) with h_arg_13830
  have h0 : h_loc_15086 = ∑ i : Fin s, c (.inl i) * M.rel i := by
    rw [h_arg_13830, ← hc, Fintype.sum_sum_type, add_sub_cancel_right]
    rfl
  refine ⟨{ res := res, rel := exists_uniform_model_threshold h_loc_15086 M.rel, size := ?_, ne_zero := h_ne_zero_432, frobenius_lift_approximation := ?_, smooth := ?_ }⟩
  · refine bounded_polynomial_mono ?_ h_mem_981
    rw [← Function.iterate_add_apply]
    exact hG.iterate_le_size_add_mul (by norm_num) le_rfl
  · rintro (_ | i)
    · simp [exists_uniform_model_threshold, h0, aeval_tower_apply]
    · exact aeval_tower_apply M i
  · intro k _ z hz h_loc_10125 h_arg_303
    have h_loc_8439 : aeval z h_loc_15086 = 0 := hz 0
    rw [h_arg_13830, map_sub, Fintype.sum_sum_type, Fintype.sum_unique, map_add, sub_add_eq_sub_sub] at h_loc_8439
    have h_loc_21985 : aeval z (c (.inr (.inl default)) * theta_coordinate_products (s := s) M.rel M.base M.Δ (.inr (.inl default))) = 0 := by
      rw [map_mul]
      simp only [theta_coordinate_products, aeval_rename]
      rw [h_loc_10125, mul_zero]
    rw [h_loc_21985, sub_zero, sub_eq_zero, aeval_rename] at h_loc_8439
    rw [h_loc_8439] at h_arg_303
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa using h_arg_303)
    have hm := right_ne_zero_of_mul hp
    refine ⟨p.1.1, fun i => (p.1.2 i : ℕ) + 1, by rw [Fintype.card_fin]; exact p.2, ?_⟩
    have dif_105 : (Matrix.of fun i j : p.1.1 => aeval z (pderiv (j : Fin M.N)
        (exists_uniform_model_threshold h_loc_15086 M.rel ((p.1.2 i : ℕ) + 1)))).det = aeval z (row_100 M.rel p.1.1 fun i => (p.1.2 i : ℕ)) := by
      rw [row_100, AlgHom.map_det]; rfl
    rw [dif_105]; exact hm

end w_arith.AbelianHeights_1.GradedOperatorExpansion.substitution_of_integral_polynomial_tests

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

public theorem polynomial_elimination_condition_holds_7 : local_bound_of_relation_and_growth.substitution_of_integral_polynomial_tests :=
  substitution_of_integral_polynomial_tests.polynomial_elimination_of_integral_bounds substitution_of_integral_polynomial_tests.IntegralMvPolynomial.integral_polynomial_elimination
    substitution_of_integral_polynomial_tests.PolynomialRestriction_2.polynomial_support_estimate_4

end w_arith.AbelianHeights_1.GradedOperatorExpansion

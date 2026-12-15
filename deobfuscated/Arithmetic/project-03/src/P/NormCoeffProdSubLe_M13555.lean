module
public import P.IsFractionFieldImage_M05035

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open Polynomial

theorem norm_coeff_prod_sub_le (M : ℝ) (hM : 1 ≤ M) (Z : Multiset ℂ) (int_109 : ∀ z ∈ Z, ‖z‖ ≤ M) :
    ∀ k, ‖((Z.map fun z => X - C z).prod).coeff k‖ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by
  induction Z using Multiset.induction_on with
  | empty =>
    intro k
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, pow_zero, mul_one, coeff_one]
    split_ifs <;> simp
  | cons a Z ih =>
    intro k
    have hQ := ih fun z hz => int_109 z (Multiset.mem_cons_of_mem hz)
    have ha : ‖a‖ ≤ M := int_109 a (Multiset.mem_cons_self a Z)
    have hB : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by positivity
    have h_le_2943 : 2 ^ Multiset.card Z * M ^ Multiset.card Z ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
      le_mul_of_one_le_right hB hM
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm]
    rcases k with _ | k
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      calc ‖((Z.map fun z => X - C z).prod).coeff 0‖ * ‖a‖
          ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := mul_le_mul (hQ 0) ha (norm_nonneg _) hB
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          have : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := by positivity
          rw [pow_succ, pow_succ]; nlinarith
    · rw [coeff_mul_X_sub_C]
      calc ‖((Z.map fun z => X - C z).prod).coeff k - ((Z.map fun z => X - C z).prod).coeff (k + 1) * a‖
          ≤ ‖((Z.map fun z => X - C z).prod).coeff k‖ + ‖((Z.map fun z => X - C z).prod).coeff (k + 1)‖ * ‖a‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z + 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
            add_le_add (hQ k) (mul_le_mul (hQ _) ha (norm_nonneg _) hB)
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          rw [pow_succ, pow_succ]; nlinarith

theorem norm_multiset_sum_le_card_mul (M : ℝ) (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ ≤ M) :
    ‖W.sum‖ ≤ Multiset.card W * M := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := ih fun w hw => hW w (Multiset.mem_cons_of_mem hw)
    have h2 := hW a (Multiset.mem_cons_self a W)
    push_cast
    linarith [norm_add_le a W.sum]

theorem nat_cast_le_pow_of_two_le_2 {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N := by
  have h : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h.trans (pow_le_pow_left₀ (by norm_num) hu N)

theorem mul_pow_le_two_pow {u : ℝ} (hu : 2 ≤ u) {d N : ℕ} (b : ℕ) (hd : d ≤ N) :
    2 ^ d * (u ^ b) ^ d ≤ u ^ (N * b + N) := by
  calc 2 ^ d * (u ^ b) ^ d ≤ u ^ d * (u ^ b) ^ d := by gcongr
    _ = u ^ (d + b * d) := by rw [← pow_mul, ← pow_add]
    _ ≤ u ^ (N * b + N) := pow_le_pow_right₀ (by linarith) (by nlinarith)

theorem x_loc_11.next_coeff_map_of_monic_1 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {p : R[X]}
    (hp : p.Monic) (f : R →+* S) : (p.map f).nextCoeff = f p.nextCoeff := by
  unfold nextCoeff
  rw [hp.natDegree_map]
  split_ifs <;> simp [coeff_map]

variable {s : ℕ}

theorem exists_alg_equiv_of_root {y a : integral_index_type s} (hy : IsIntegral (integral_parameter_space s) y)
    (ha : aeval a (minpoly (integral_parameter_space s) y) = 0) : ∃ φ : integral_index_type s ≃ₐ[extension_index_2 s] integral_index_type s, φ y = a := by
  have definable_irreducible_chart_criterion : IsIntegral (extension_index_2 s) y := hy.tower_top
  have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (extension_index_2 s) hy
  have scaled_root_bound : aeval a (minpoly (extension_index_2 s) y) = 0 := by
    rw [hF, aeval_map_algebraMap]
    exact ha
  exact minpoly.exists_algEquiv_of_root' definable_irreducible_chart_criterion.isAlgebraic scaled_root_bound

theorem exists_conjugate_finset (y : integral_coordinate_family_1 s) :
    ∃ Z : Multiset (integral_coordinate_family_1 s), (minpoly (integral_parameter_space s) y).map restrict_derivation_to_int = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (integral_parameter_space s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : integral_index_type s ≃ₐ[extension_index_2 s] integral_index_type s, φ (y : integral_index_type s) = (z : integral_index_type s) := by
  have h_loc_14410 : IsIntegral (integral_parameter_space s) (y : integral_index_type s) := y.2
  have h_loc_1915 : minpoly (integral_parameter_space s) (y : integral_index_type s) = minpoly (integral_parameter_space s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (integral_parameter_space s) (y : integral_index_type s)).Monic := minpoly.monic h_loc_14410
  set p := (minpoly (integral_parameter_space s) (y : integral_index_type s)).map (algebraMap (integral_parameter_space s) (integral_index_type s)) with h_loc_5588
  have projection_intertwines_matrix : p.Monic := hqm.map _
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have hp : (p.roots.map fun a => X - C a).prod = p := prod_multiset_X_sub_C_of_monic_of_roots_card_eq projection_intertwines_matrix hcard
  have scaled_root_bound : ∀ a ∈ p.roots, aeval a (minpoly (integral_parameter_space s) (y : integral_index_type s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, h_loc_5588, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (integral_parameter_space s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact scaled_root_bound a ha⟩
  set Z : Multiset (integral_coordinate_family_1 s) := p.roots.attach.map fun a => (⟨a.1, hint a.1 a.2⟩ : integral_coordinate_family_1 s) with int_109
  refine ⟨Z, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (integral_coordinate_family_1 s) (integral_index_type s)) Subtype.val_injective
    have hL : ((minpoly (integral_parameter_space s) y).map restrict_derivation_to_int).map (algebraMap (integral_coordinate_family_1 s) (integral_index_type s)) = p := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← h_loc_1915]
    have hR : ((Z.map fun z => X - C z).prod).map (algebraMap (integral_coordinate_family_1 s) (integral_index_type s)) =
        (p.roots.map fun a => X - C a).prod := by
      rw [int_109, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map,
        ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
      congr 1
      apply Multiset.map_congr rfl
      intro a _
      simp
    rw [hL, hR, hp]
  · rw [int_109, Multiset.card_map, Multiset.card_attach, hcard, h_loc_5588, hqm.natDegree_map, h_loc_1915]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 (int_109 ▸ hz)
    exact exists_alg_equiv_of_root h_loc_14410 (scaled_root_bound a ha)

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

open Polynomial IntermediateField w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 in
theorem w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.integral_polynomial_model_condition_1 : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.witt_lift_condition_1 := by
  intro bounded_convex_lie_chart_laws siegel_uniformization_of_galois_compatibility log_growth_profile b N s K _ y hy hX hN hH
  obtain ⟨Z, h_mem_666, hZc, h_arg_9961⟩ := exists_conjugate_finset y
  have hyI : IsIntegral (integral_parameter_space s) y := integralClosure.isIntegral y
  have h_loc_14410 : IsIntegral (integral_parameter_space s) (y : integral_index_type s) := y.2
  have hqm : (minpoly (integral_parameter_space s) y).Monic := minpoly.monic hyI
  have h_loc_1915 : minpoly (integral_parameter_space s) (y : integral_index_type s) = minpoly (integral_parameter_space s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hF : minpoly (extension_index_2 s) (y : integral_index_type s) =
      (minpoly (integral_parameter_space s) y).map (algebraMap (integral_parameter_space s) (extension_index_2 s)) := by
    rw [← h_loc_1915]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (extension_index_2 s) h_loc_14410
  have hK : minpoly (extension_index_2 s) (⟨y, hy⟩ : K) = (minpoly (integral_parameter_space s) y).map (algebraMap (integral_parameter_space s) (extension_index_2 s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (integral_index_type s)).injective ⟨y, hy⟩).symm
  have hlo_123 : IsIntegral (extension_index_2 s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have exists_weighted_homogeneous_monic_relation : (minpoly (integral_parameter_space s) y).natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := extension_index_2 s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have h_mem_1333 : ∀ z ∈ Z, arithmetic_point_condition log_growth_profile b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := h_arg_9961 z hz
    have hint : IsIntegral (integral_parameter_space s) (φ (y : integral_index_type s)) := by
      rw [hφ]
      exact z.2
    have h := (bounded_convex_lie_chart_laws s log_growth_profile b b y y hX).2.2.2.2.2.2 φ hint hH
    have e : (⟨φ (y : integral_index_type s), hint⟩ : integral_coordinate_family_1 s) = z := Subtype.ext hφ
    rwa [e] at h
  have is_unit_of_matrix_base_change : ∀ χ : integral_coordinate_family_1 s →+* ℂ,
      ((minpoly (integral_parameter_space s) y).map restrict_derivation_to_int).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [h_mem_666, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ log_growth_profile * r := fun r hr => by
    have : (2 : ℝ) ≤ log_growth_profile := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : integral_coordinate_family_1 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (restrict_derivation_to_int (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((log_growth_profile : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact h_mem_1333 z hz χ r hr hχ
  have hcoeff : ∀ k, arithmetic_point_condition log_growth_profile (N * b + N) (restrict_derivation_to_int ((minpoly (integral_parameter_space s) y).coeff k)) := by
    intro k χ r hr hχ
    have e : χ (restrict_derivation_to_int ((minpoly (integral_parameter_space s) y).coeff k)) = (((Z.map χ).map fun w => X - C w).prod).coeff k := by
      rw [← is_unit_of_matrix_base_change, coeff_map, coeff_map]
    rw [e]
    refine (norm_coeff_prod_sub_le _ (one_le_pow₀ (by linarith [hu r hr])) _ (hbound χ r hr hχ) k).trans ?_
    rw [Multiset.card_map, hZc]
    exact mul_pow_le_two_pow (hu r hr) b exists_weighted_homogeneous_monic_relation
  refine ⟨⟨exists_weighted_homogeneous_monic_relation.trans ?_, fun k => ?_⟩, exists_weighted_homogeneous_monic_relation, ?_, ?_⟩
  · calc N ≤ N * b + N := Nat.le_add_left _ _
      _ ≤ (s + 1) * (N * b + N) := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
  · have h := (siegel_uniformization_of_galois_compatibility log_growth_profile (N * b + N) s _ hX (hcoeff k)).2.2
    have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    rw [e]
    exact h
  · have trace_bound_of_entry_bounds := trace_eq_finrank_mul_minpoly_nextCoeff (extension_index_2 s) (⟨y, hy⟩ : K)
    refine ⟨(Module.finrank (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K : integral_parameter_space s) * -(minpoly (integral_parameter_space s) y).nextCoeff, ?_, ?_⟩
    · rw [trace_bound_of_entry_bounds, hK, nextCoeff_map (IsFractionRing.injective (integral_parameter_space s) (extension_index_2 s)), map_mul, map_neg, map_natCast]
    · intro χ r hr hχ
      have hu0 : (0 : ℝ) ≤ log_growth_profile * r := by linarith [hu r hr]
      have hfd : Module.finrank (extension_index_2 s) (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ = (minpoly (integral_parameter_space s) y).natDegree := by
        rw [IntermediateField.adjoin.finrank hlo_123, hK, hqm.natDegree_map]
      have : Module.Free (extension_index_2 s) (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have hmul := Module.finrank_mul_finrank (extension_index_2 s) (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K
      have hnext : χ (restrict_derivation_to_int (minpoly (integral_parameter_space s) y).nextCoeff) = -(Z.map χ).sum := by
        rw [← x_loc_11.next_coeff_map_of_monic_1 hqm, ← x_loc_11.next_coeff_map_of_monic_1 (hqm.map _), is_unit_of_matrix_base_change,
          multiset_prod_X_sub_C_nextCoeff]
      simp only [map_mul, map_neg, map_natCast]
      rw [hnext, neg_neg, norm_mul, Complex.norm_natCast]
      have hs := norm_multiset_sum_le_card_mul _ _ (hbound χ r hr hχ)
      rw [Multiset.card_map, hZc] at hs
      have h_le_3771 : Module.finrank (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K * (minpoly (integral_parameter_space s) y).natDegree ≤ N := by
        rw [mul_comm, ← hfd, hmul]
        exact hN
      have h_loc_18453 : ((Module.finrank (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (integral_parameter_space s) y).natDegree : ℝ)) ≤ N := by
        exact_mod_cast h_le_3771
      calc (Module.finrank (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
          ≤ (Module.finrank (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) *
            ((minpoly (integral_parameter_space s) y).natDegree * ((log_growth_profile : ℝ) * r) ^ b) :=
            mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
        _ = ((Module.finrank (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (integral_parameter_space s) y).natDegree : ℝ)) *
            ((log_growth_profile : ℝ) * r) ^ b := by ring
        _ ≤ N * ((log_growth_profile : ℝ) * r) ^ b := mul_le_mul_of_nonneg_right h_loc_18453 (pow_nonneg hu0 _)
        _ ≤ ((log_growth_profile : ℝ) * r) ^ N * ((log_growth_profile : ℝ) * r) ^ b :=
            mul_le_mul_of_nonneg_right (nat_cast_le_pow_of_two_le_2 (hu r hr) N) (pow_nonneg hu0 _)
        _ = ((log_growth_profile : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  · by_cases hy0 : y = 0
    · have h0 : ∀ c, arithmetic_point_condition log_growth_profile c (0 : integral_coordinate_family_1 s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      refine ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, ?_, h0 _⟩
      rw [map_zero]
      exact h0 _
    · have has_matrix_derivative_at_ratio : 0 < (minpoly (integral_parameter_space s) y).natDegree := minpoly.natDegree_pos hyI
      refine ⟨(minpoly (integral_parameter_space s) y).coeff 0, -aeval y (divX (minpoly (integral_parameter_space s) y)), ?_, ?_,
        fun _ h => ?_,
        (bounded_convex_lie_chart_laws s log_growth_profile (N * b + N) (2 * (N * b + N)) (restrict_derivation_to_int ((minpoly (integral_parameter_space s) y).coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
      · have e : ((-aeval y (divX (minpoly (integral_parameter_space s) y)) : integral_coordinate_family_1 s) : integral_index_type s) =
            -aeval (y : integral_index_type s) (divX (minpoly (integral_parameter_space s) y)) := by
          rw [show ((-aeval y (divX (minpoly (integral_parameter_space s) y)) : integral_coordinate_family_1 s) : integral_index_type s) =
            -((aeval y (divX (minpoly (integral_parameter_space s) y)) : integral_coordinate_family_1 s) : integral_index_type s) from rfl]
          congr 1
          exact (aeval_algHom_apply (integral_coordinate_family_1 s).val y _).symm
        have e2 : aeval (y : integral_index_type s) (divX (minpoly (integral_parameter_space s) y)) =
            K.val (aeval (⟨y, hy⟩ : K) ((divX (minpoly (integral_parameter_space s) y)).map (algebraMap (integral_parameter_space s) (extension_index_2 s)))) := by
          rw [← aeval_algHom_apply, aeval_map_algebraMap]
          rfl
        rw [e, e2]
        exact neg_mem (aeval (⟨y, hy⟩ : K) _).2
      · have h0 := minpoly.aeval (integral_parameter_space s) y
        have h := congrArg (aeval y) (divX_mul_X_add (minpoly (integral_parameter_space s) y))
        rw [h0, map_add, map_mul, aeval_X, aeval_C] at h
        linear_combination h
      · have definable_irreducible_chart_criterion : IsIntegral (extension_index_2 s) (y : integral_index_type s) := h_loc_14410.tower_top
        have h_loc_1219 : (y : integral_index_type s) ≠ 0 := fun h' => hy0 (Subtype.ext h')
        have h1 := minpoly.coeff_zero_ne_zero definable_irreducible_chart_criterion h_loc_1219
        rw [hF, coeff_map, h, map_zero] at h1
        exact h1 rfl
      · intro χ r hr hχ
        have hu0 : (0 : ℝ) ≤ log_growth_profile * r := by linarith [hu r hr]
        have hsum : aeval y (divX (minpoly (integral_parameter_space s) y)) =
            ∑ i ∈ Finset.range (minpoly (integral_parameter_space s) y).natDegree, restrict_derivation_to_int ((minpoly (integral_parameter_space s) y).coeff (i + 1)) * y ^ i := by
          rw [aeval_eq_sum_range' (show (divX (minpoly (integral_parameter_space s) y)).natDegree < (minpoly (integral_parameter_space s) y).natDegree by
            rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_divX, Algebra.smul_def]
        rw [hsum, map_neg, map_sum, norm_neg]
        calc ‖∑ i ∈ Finset.range (minpoly (integral_parameter_space s) y).natDegree,
              χ (restrict_derivation_to_int ((minpoly (integral_parameter_space s) y).coeff (i + 1)) * y ^ i)‖
            ≤ ∑ i ∈ Finset.range (minpoly (integral_parameter_space s) y).natDegree,
              ‖χ (restrict_derivation_to_int ((minpoly (integral_parameter_space s) y).coeff (i + 1)) * y ^ i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (minpoly (integral_parameter_space s) y).natDegree,
              ((log_growth_profile : ℝ) * r) ^ (N * b + N) * ((log_growth_profile : ℝ) * r) ^ (N * b) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [map_mul, map_pow, norm_mul, norm_pow]
            refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (pow_nonneg (norm_nonneg _) _) (pow_nonneg hu0 _)
            calc ‖χ y‖ ^ i ≤ (((log_growth_profile : ℝ) * r) ^ b) ^ i := pow_le_pow_left₀ (norm_nonneg _) (hH χ r hr hχ) i
              _ ≤ (((log_growth_profile : ℝ) * r) ^ b) ^ N :=
                pow_le_pow_right₀ (one_le_pow₀ (by linarith [hu r hr])) (by have := Finset.mem_range.1 hi; omega)
              _ = ((log_growth_profile : ℝ) * r) ^ (N * b) := by rw [← pow_mul, Nat.mul_comm b N]
          _ = (minpoly (integral_parameter_space s) y).natDegree * (((log_growth_profile : ℝ) * r) ^ (N * b + N) * ((log_growth_profile : ℝ) * r) ^ (N * b)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((log_growth_profile : ℝ) * r) ^ N * (((log_growth_profile : ℝ) * r) ^ (N * b + N) * ((log_growth_profile : ℝ) * r) ^ (N * b)) :=
            mul_le_mul_of_nonneg_right ((Nat.cast_le.2 exists_weighted_homogeneous_monic_relation).trans (nat_cast_le_pow_of_two_le_2 (hu r hr) N))
              (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu0 _))
          _ = ((log_growth_profile : ℝ) * r) ^ (2 * (N * b + N)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring

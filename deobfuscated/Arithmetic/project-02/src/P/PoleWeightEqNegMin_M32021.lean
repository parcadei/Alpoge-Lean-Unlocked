import P.PolynomialParameterBoundOfPowLe_M82316

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial
open scoped NNReal Classical

section h_arg_13074

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

def parameter_divisor (n : ℕ) (y : K) : CartierDivisor L K :=
  CartierDivisor.witt_vector_of_family fun P : Place_1 L K => -((n : ℤ) * min 0 (P.valuation_pow_degree_le_of_total_degree_le y))

theorem pole_weight_eq_neg_min (hC : Bou_101) {y : K} (hy : y ≠ 0) (n : ℕ) (P : Place_1 L K) :
    parameter_divisor n y P = -((n : ℤ) * min 0 (P.valuation_pow_degree_le_of_total_degree_le y)) := by
  unfold parameter_divisor
  refine CartierDivisor.divisor_of_function_apply _ ((hC.algebraic_relation L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem valuation_bound_of_polynomial (hC : Bou_101) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ galois_double_theta_translate L (parameter_divisor n y) ↔ ∀ P : Place_1 L K, P.finrank_le_sum_local_contributions ((n : ℤ) * min 0 (P.valuation_pow_degree_le_of_total_degree_le y)) q := by
  rw [hC.algebraic_extension_condition_1 L K]
  simp only [pole_weight_eq_neg_min hC hy, neg_neg]

theorem pole_support_subset (hC : Bou_101) {y : K} (hy : y ≠ 0) :
    (hol_100 L y).support ⊆ (hC.algebraic_relation L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem degree_pole_divisor_multiple (hC : Bou_101) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (parameter_divisor n y : CartierDivisor L K).finrank_adjoin_le_card_of_galois_labels = n * (hol_100 L y).divisor_degree_1 := by
  have hE : (parameter_divisor n y : CartierDivisor L K).support ⊆ (hC.algebraic_relation L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, pole_weight_eq_neg_min hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels CartierDivisor.divisor_degree_1
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (pole_support_subset hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [pole_weight_eq_neg_min hC hy, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hy]
  rcases le_total (P.valuation_pow_degree_le_of_total_degree_le y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem exists_pole_and_pos_degree (hC : Bou_101) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : Place_1 L K, Q.valuation_pow_degree_le_of_total_degree_le y < 0 ∧ 1 ≤ (hol_100 L y).divisor_degree_1 := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := exists_of_prescribed_valuation hC hy
  have hQ' : Q.valuation_pow_degree_le_of_total_degree_le y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold CartierDivisor.divisor_degree_1
  rw [Finsupp.sum_of_support_subset _ (pole_support_subset hC hy0) _ (fun _ _ => by simp)]
  have h_loc_17510 : Q ∈ (hC.algebraic_relation L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(hol_100 L y Q)) := by
        rw [holomorphic_order_eq_valuation_exponent hC.algebraic_relation hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(hol_100 L y P))) (fun P _ => le_max_left _ _) h_loc_17510

theorem exists_simultaneous_place_approximation (hC : Bou_101) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (Place_1 L K)) (hT : ∀ P ∈ T, P.finrank_le_sum_local_contributions 0 y) (h : Place_1 L K → K) (hh : ∀ P : Place_1 L K, P.finrank_le_sum_local_contributions 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.finrank_le_sum_local_contributions 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : Place_1 L K, P.finrank_le_sum_local_contributions ((n : ℤ) * min 0 (P.valuation_pow_degree_le_of_total_degree_le y)) f := by
  obtain ⟨Q, hQ, -⟩ := exists_pole_and_pos_degree hC hy
  have h_loc_21966 : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.finite_field_condition_14 L K T Q h (fun _ => 1) h_loc_21966
  refine ⟨f, (-(Q.valuation_pow_degree_le_of_total_degree_le f)).toNat, hf1, fun n hn P => ?_⟩
  have stable_subspace_of_commuting_span : (n : ℤ) * min 0 (P.valuation_pow_degree_le_of_total_degree_le y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.valuation_pow_degree_le_of_total_degree_le y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.valuation_pow_degree_le_of_total_degree_le y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.valuation_pow_degree_le_of_total_degree_le f)).toNat ≤ n := hn
      omega
  · by_cases h_le_7061 : P ∈ T
    · have h1 : P.finrank_le_sum_local_contributions 1 (f - h P) := hf1 P h_le_7061
      have h2 : P.finrank_le_sum_local_contributions 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.to_add_valuation_1 L K P 0 _ _ (P.place_order_antitone (by norm_num) h1) (hh P)
      exact P.place_order_antitone stable_subspace_of_commuting_span h2
    · exact P.place_order_antitone stable_subspace_of_commuting_span (hf2 P h_le_7061 hPQ)

theorem place_val_add (hC : Bou_101) (P : Place_1 L K) {a a' : K} (ha : P.finrank_le_sum_local_contributions 0 a) (ha' : P.finrank_le_sum_local_contributions 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ha ha'

theorem residue_smul_1 (hC : Bou_101) (P : Place_1 L K) {a : K} (ha : P.finrank_le_sum_local_contributions 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (P.constant_regular_at_place hC.field_algebra_condition c) ha,
    P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]

end h_arg_13074

theorem valued_extension_hypothesis_holds : valued_extension_hypothesis_4 := by
  intro hC L _ S y B π hy hB
  have hy0 : ∀ i, y i ≠ 0 := fun i => by simpa using hy i 0
  have hreg : ∀ γ ∈ B ∪ B.image π, γ.2.finrank_le_sum_local_contributions 0 (y γ.1) := by
    intro γ hγ
    rcases Finset.mem_union.1 hγ with h | h
    · exact (hB γ h).1
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h
      exact (hB β hβ).2.1
  have h_loc_16949 : ∀ (β : S.monodromy_comparison_condition) (i : S.ι), ∃ f : S.K i, ∃ m : ℕ,
      (∀ P ∈ (B ∪ B.image π).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.finrank_le_sum_local_contributions 1 (f - algebraMap L (S.K i) (if (⟨i, P⟩ : S.monodromy_comparison_condition) = β then 1 else 0))) ∧
      ∀ n ≥ m, ∀ P : Place_1 L (S.K i), P.finrank_le_sum_local_contributions ((n : ℤ) * min 0 (P.valuation_pow_degree_le_of_total_degree_le (y i))) f := by
    intro β i
    exact exists_simultaneous_place_approximation hC (hy i) _ (fun P hP => hreg ⟨i, P⟩ (Finset.mem_preimage.1 hP)) _
      (fun P => P.constant_regular_at_place hC.field_algebra_condition _)
  choose f m hf1 hf2 using h_loc_16949
  refine ⟨∑ β ∈ B, ∑ i, m β i + ∑ i, 2 * prime_matrix_condition_of_siegel_geometry L (S.K i), fun n hn => ?_⟩
  have hmn : ∀ β ∈ B, ∀ i, m β i ≤ n := fun β hβ i =>
    le_trans (le_trans (Finset.single_le_sum (f := fun j => m β j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun β => ∑ j, m β j) (fun _ _ => Nat.zero_le _) hβ))
      (le_trans (Nat.le_add_right _ _) hn)
  haveI hfin : ∀ i, FiniteDimensional L (galois_double_theta_translate L (parameter_divisor n (y i))) := fun i => hC.field_algebra_condition_18 L (S.K i) _
  set W : Submodule L (∀ i, S.K i) := Submodule.pi Set.univ fun i => galois_double_theta_translate L (parameter_divisor n (y i)) with hW
  have h_loc_23711 : ∀ q, q ∈ W ↔ ∀ β : S.monodromy_comparison_condition, β.2.finrank_le_sum_local_contributions ((n : ℤ) * min 0 (β.2.valuation_pow_degree_le_of_total_degree_le (y β.1))) (q β.1) := by
    intro q
    rw [hW, Submodule.mem_pi]
    constructor
    · intro h β
      exact (valuation_bound_of_polynomial hC (hy0 β.1) n (q β.1)).1 (h β.1 (Set.mem_univ _)) β.2
    · intro h i _
      exact (valuation_bound_of_polynomial hC (hy0 i) n (q i)).2 fun P => h ⟨i, P⟩
  have h_mem_1064 : ∀ q ∈ W, ∀ γ ∈ B ∪ B.image π, γ.2.finrank_le_sum_local_contributions 0 (q γ.1) := by
    intro q hq γ hγ
    have h1 := (h_loc_23711 q).1 hq γ
    rcases hreg γ hγ with h0 | h0
    · exact absurd h0 (hy0 _)
    · rwa [min_eq_left h0, mul_zero] at h1
  have hB1 : ∀ β ∈ B, β ∈ B ∪ B.image π := fun β h => Finset.mem_union_left _ h
  have submodule_independence : ∀ β ∈ B, π β ∈ B ∪ B.image π := fun β h =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem π h)
  let e : W ≃ₗ[L] (∀ i, galois_double_theta_translate L (parameter_divisor n (y i))) :=
    { toFun := fun w i => ⟨w.1 i, (Submodule.mem_pi.1 w.2) i (Set.mem_univ _)⟩
      invFun := fun u => ⟨fun i => (u i).1, Submodule.mem_pi.2 fun i _ => (u i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : FiniteDimensional L W := LinearEquiv.finiteDimensional e.symm
  let φ : W →ₗ[L] (B → L) :=
    { toFun := fun w β => β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1)
      map_add' := by
        intro w w'
        funext β
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [place_val_add hC _ (h_mem_1064 _ w.2 _ (hB1 _ β.2)) (h_mem_1064 _ w'.2 _ (hB1 _ β.2)),
          place_val_add hC _ (h_mem_1064 _ w.2 _ (submodule_independence _ β.2)) (h_mem_1064 _ w'.2 _ (submodule_independence _ β.2))]
        ring
      map_smul' := by
        intro c w
        funext β
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [residue_smul_1 hC _ (h_mem_1064 _ w.2 _ (hB1 _ β.2)),
          residue_smul_1 hC _ (h_mem_1064 _ w.2 _ (submodule_independence _ β.2))]
        ring }
  have hφ : ∀ w β, φ w β = β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1) := fun _ _ => rfl
  have hwB : ∀ β : B, (fun i => f β.1 i) ∈ W := fun β =>
    (h_loc_23711 _).2 fun γ => hf2 β.1 γ.1 n (hmn β.1 β.2 γ.1) γ.2
  have com_102 : ∀ (β : S.monodromy_comparison_condition) (γ : S.monodromy_comparison_condition), γ ∈ B ∪ B.image π →
      γ.2.val (f β γ.1) = if γ = β then 1 else 0 := by
    intro β γ hγ
    refine γ.2.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ?_
    exact hf1 β γ.1 γ.2 (Finset.mem_preimage.2 hγ)
  have hsurj : Function.Surjective φ := by
    intro t
    refine ⟨∑ β : B, t β • ⟨fun i => f β.1 i, hwB β⟩, ?_⟩
    rw [map_sum]
    funext β'
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφ]
    rw [Finset.sum_eq_single β']
    · rw [com_102 β'.1 β'.1 (hB1 _ β'.2), com_102 β'.1 (π β'.1) (submodule_independence _ β'.2), if_pos rfl,
        if_neg (fun (h : π β'.1 = β'.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β'.2))]
      ring
    · intro β _ eva_108
      rw [com_102 β.1 β'.1 (hB1 _ β'.2), com_102 β.1 (π β'.1) (submodule_independence _ β'.2),
        if_neg (fun h => eva_108 (Subtype.ext h).symm),
        if_neg (fun (h : π β'.1 = β.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β.2))]
      ring
    · intro h
      exact absurd (Finset.mem_univ β') h
  have h_le_2234 : ∀ i, (finrank L (galois_double_theta_translate L (parameter_divisor n (y i))) : ℤ) =
      n * (hol_100 L (y i)).divisor_degree_1 + 1 - prime_matrix_condition_of_siegel_geometry L (S.K i) := by
    intro i
    obtain ⟨_, _, hd⟩ := exists_pole_and_pos_degree hC (hy i)
    have hg : 2 * prime_matrix_condition_of_siegel_geometry L (S.K i) ≤ n :=
      le_trans (Finset.single_le_sum (f := fun j => 2 * prime_matrix_condition_of_siegel_geometry L (S.K j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) (le_trans (Nat.le_add_left _ _) hn)
    have hg' : (2 * prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) ≤ n := by exact_mod_cast hg
    have form_nonneg_of_mem : (0 : ℤ) ≤ n := by positivity
    rw [hC.field_algebra_condition_16 L (S.K i) _ (by rw [degree_pole_divisor_multiple hC (hy0 i)]; nlinarith), degree_pole_divisor_multiple hC (hy0 i)]
  have hsum : (finrank L W : ℤ) =
      n * ∑ i, (hol_100 L (y i)).divisor_degree_1 + S.n - ∑ i, (prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) := by
    rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
    simp only [h_le_2234]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp [FiniteFieldFamily.n]
  refine ⟨(LinearMap.ker φ).map W.subtype, ?_, ?_, ?_⟩
  · exact Submodule.finiteDimensional_of_le (Submodule.map_subtype_le _ _)
  · intro q
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(h_loc_23711 _).1 w.2, fun β hβ => ?_⟩
      have h := congrFun (LinearMap.mem_ker.1 hw) ⟨β, hβ⟩
      rw [hφ] at h
      exact sub_eq_zero.1 h
    · rintro ⟨h1, h2⟩
      refine ⟨⟨q, (h_loc_23711 q).2 h1⟩, LinearMap.mem_ker.2 (funext fun β => ?_), rfl⟩
      rw [hφ]
      exact sub_eq_zero.2 (h2 β.1 β.2)
  · have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hrn
    rw [Submodule.finrank_map_subtype_eq]
    have h := congrArg (Nat.cast : ℕ → ℤ) hrn
    push_cast at h ⊢
    linarith

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

import P.TrivialPolynomialReduction_M00775
import P.MemIffSupportWeightLe_M28137
import P.HermitianPairingEqTwiceNormSq_M04901
import P.WeightSingle_M29515
import P.PolynomialDegreeConditionHolds_M40608

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private theorem fin_coordinate_injective {d n : ℕ} (l : Fin d) :
    Function.Injective (tower_relation_index (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have h_loc_15441 : j = j' := congrArg (fun v : RelationTerm (exponent_vector d n) => v.1.2) h
  subst h_loc_15441
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem reindexed_weight_eq {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : Mat_100 (exponent_vector 1 n)) :
    exists_ring_maps_with_nilpotent_images p (mapDomain (tower_relation_index l) J) l' = if l' = l then exists_ring_maps_with_nilpotent_images p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [exists_ring_maps_with_nilpotent_images]
  | add J J' blo_104 hJ' =>
    rw [mapDomain_add]
    simp only [exists_ring_maps_with_nilpotent_images, map_add] at blo_104 hJ' ⊢
    rw [blo_104, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, exists_ring_maps_with_nilpotent_images, exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, Finsupp.weight_single]
    have wed_100 : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [tower_relation_index, h, wed_100]
    · simp [tower_relation_index, h, Ne.symm h]

private theorem coordinate_zero_of_support {d n : ℕ} (p : ℕ) (l : Fin d) (b : Mat_100 (exponent_vector d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : exists_ring_maps_with_nilpotent_images p b l = 0 := by
  rw [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v wed_100 => by simp [hb v wed_100]

private theorem label_bound_eq_weighted_sum {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : Mat_100 (exponent_vector d n)) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = ∑ l, (exists_ring_maps_with_nilpotent_images p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [adjoint_weight_one_eq_sum]
  simp

theorem polynomial_extension_condition_holds_1 : all_degrees_of_specialization_and_degree_one := by
  intro scaled_matrix_product_expansion g₁ d n M p _ hB K _ _ _ θ Q hθ hQ h_lt_654
  by_contra h_ne_zero_368
  have exists_weighted_homogeneous_monic_relation : ∀ (z : Fin d → ℤ) a, a ∈ (trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K z) Q).support → finrank_adjoin_le_card_of_galois_labels p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := valuation_refinement_congr ha
    refine le_trans ?_ (mem_iff_support_weight_le.1 hQ q hq)
    rw [label_bound_eq_weighted_sum, label_bound_eq_weighted_sum]
    gcongr with l
    exact_mod_cast hle l
  have h_loc_21273 : ∀ (x y : Mat_100 (exponent_vector d n)) l, exists_ring_maps_with_nilpotent_images p (x + y) l = exists_ring_maps_with_nilpotent_images p x l + exists_ring_maps_with_nilpotent_images p y l :=
      fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ four_parameter_polynomial_complexity_bound d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K z) Q).support,
        ∀ l ∈ S, (exists_ring_maps_with_nilpotent_images p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : integer_witt_lift p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [integer_witt_lift]
      rw [h0, period_action_zero, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 h_ne_zero_368
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, h_loc_14058, h_loc_8439, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K z) Q with hP
      set b : Mat_100 (exponent_vector d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : Mat_100 (exponent_vector 1 n) := a.comapDomain (tower_relation_index l) (fin_coordinate_injective l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v wed_100 => by
        rw [hb, Finsupp.support_filter] at wed_100
        exact (Finset.mem_filter.1 wed_100).2
      have hab : a = b + mapDomain (tower_relation_index l) I := by
        ext v
        by_cases wed_100 : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (tower_relation_index l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext wed_100.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg
              (fun v : RelationTerm (exponent_vector d n) => v.1.1 ≠ l) a (not_not.2 wed_100),
            zero_add, mapDomain_apply_of_injective (fin_coordinate_injective l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos
              (fun v : RelationTerm (exponent_vector d n) => v.1.1 ≠ l) a wed_100,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact wed_100 (congrArg (fun v : RelationTerm (exponent_vector d n) => v.1.1) hw).symm
      obtain ⟨c, hc, trace_bound_of_entry_bounds⟩ := scaled_matrix_product_expansion p K d n l b hbl
      have h_loc_1392 : ∀ J : Mat_100 (exponent_vector 1 n), exists_ring_maps_with_nilpotent_images p (mapDomain (tower_relation_index l) J) l = exists_ring_maps_with_nilpotent_images p J 0 := fun J => by
        rw [reindexed_weight_eq]
        simp
      have h_loc_36 : ∀ (J : Mat_100 (exponent_vector 1 n)) (l' : Fin d), l' ≠ l →
          exists_ring_maps_with_nilpotent_images p (mapDomain (tower_relation_index l) J) l' = 0 :=
        fun J l' h => by
          rw [reindexed_weight_eq]
          simp [h]
      have h_loc_21733 : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ weight_filtration_1 p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine mem_iff_support_weight_le.2 fun J blo_104 => ?_
        have hJ' : b + mapDomain (tower_relation_index l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 blo_104
        have h1 := exists_weighted_homogeneous_monic_relation z _ hJ'
        rw [label_bound_eq_weighted_sum] at h1
        rw [label_bound_eq_weighted_sum, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (exists_ring_maps_with_nilpotent_images p (b + mapDomain (tower_relation_index l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [h_loc_21273, coordinate_zero_of_support p l b hbl, h_loc_1392, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : four_parameter_polynomial_complexity_bound 1 n (d * M) = four_parameter_polynomial_complexity_bound d n M := by
        simp only [four_parameter_polynomial_complexity_bound]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ four_parameter_polynomial_complexity_bound 1 n (d * M)) ∧
          c P ∉ weight_filtration_submodule _ K (integer_witt_lift p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact h_loc_21733 (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have h_loc_968 : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [h_loc_968, weight_filtration_submodule, Submodule.mem_comap, AlgHom.toLinearMap_apply, mem_weight_submodule_iff, ← trace_bound_of_entry_bounds] at hnot
      push Not at hnot
      obtain ⟨J, blo_104, h_arg_10564⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (tower_relation_index l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases intermediate_valuation_condition_holds_2 : i = l
        · rw [intermediate_valuation_condition_holds_2, Pi.add_apply, Pi.single_eq_same, h_loc_8439 l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne intermediate_valuation_condition_holds_2, add_zero]
          exact h_loc_14058 i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, h_loc_8439 i hi.2]
      · have e : integer_witt_lift p K (z + Pi.single l (ω 0)) = integer_witt_lift p K (Pi.single l (ω 0)) + integer_witt_lift p K z := by
          funext i
          simp [integer_witt_lift, add_comm]
        rw [e, period_uniformization_add, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 blo_104
      · rw [h_loc_21273]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, coordinate_zero_of_support p l b hbl, zero_add, h_loc_1392]
          rw [label_bound_eq_weighted_sum, Fin.sum_univ_one] at h_arg_10564
          exact h_arg_10564
        · have eva_108 : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => exists_ring_maps_with_nilpotent_images p x l') hab
          simp only [h_loc_21273, h_loc_36 _ l' eva_108, add_zero] at e
          rw [h_loc_36 _ l' eva_108, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, h_loc_14058, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < finrank_adjoin_le_card_of_galois_labels p 1 a := mem_weight_submodule_iff.1 (h_lt_654 z h_loc_14058) a ha
  rw [label_bound_eq_weighted_sum] at h2
  have h3 : ∑ l, (exists_ring_maps_with_nilpotent_images p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

theorem multivariate_polynomial_condition_holds_8 : multivariate_polynomial_condition_11 := by
  intro h_lt_654 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_loc_23822 hθ hN hQ hω z
  refine eval_derivative_eq_zero.2 fun I hI => ?_
  have exists_weighted_homogeneous_monic_relation : D p K I Q ∈ weight_filtration_1 p dep K 1 N := mem_iff_support_weight_le.2 fun a ha =>
    (mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 I hQ) a ha).trans (sub_le_self _ (degree_nonneg_of_effective (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ four_parameter_polynomial_complexity_bound d n M) →
      D p K I Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) 1 θ :=
          fun ω h => mem_weight_submodule_iff.2 fun a ha => by
    have h1 := mem_weight_submodule_iff.1 (monomial_mem_weight_filtration I (hω ω h)) a ha
    have h2 : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ finrank_adjoin_le_card_of_galois_labels p 1 a :=
        adjoint_bound_mono (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (number_field_polynomial_property.hermitian_pairing_eq_twice_norm_sq p n K dep Ξ) (D p K I Q) ∈ weight_filtration_1 p (exponent_vector d n) K 1 (M * θ) :=
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 (number_field_polynomial_property.eval_mem_degree_filtration hn h_loc_23822 exists_weighted_homogeneous_monic_relation) a ha).trans hN
  have h0 := h_lt_654 d n M p hp K θ _ hθ hsub fun ω h => number_field_polynomial_property.eval_mem_witt_weight_filtration hn ω (hind ω h)
  rw [← number_field_polynomial_property.eval_subst_and_chain_rule hn z, h0, map_zero]

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private theorem card_relation_term (r n : ℕ) : Fintype.card (RelationTerm (exponent_vector r n)) = r * n := by
  let e : RelationTerm (exponent_vector r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem cast_weight_eq_pow_mul (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : Mat_100 (exponent_vector r (m + 1))) :
    (weight (fun v : RelationTerm (exponent_vector r (m + 1)) => p ^ v.1.2) a : ℝ) = finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, exists_monic_division_degree_bound, Pi.one_apply, one_mul, exponent_vector]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem polynomial_dimension_condition_holds : polynomial_symmetry_of_elimination := by
  intro homogeneous_pullback_vanishing ranked_height_criterion low p _ K _ _ _ r m N Q γ hN hp hQ hγ h_le_479
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hlo_102 : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold polynomial_rank_bound
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have h_mem_608 : Q ∈ weight_filtration_1 p _ K 1 (N : ℕ) := mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hγ a ha).le.trans h_le_479
  obtain ⟨ρ, R, hρ, hlo_118, hRs, h_loc_20370, h_loc_14013⟩ :=
    homogeneous_pullback_vanishing p K r m Q N 1 (N + 1) hQ h_mem_608 Nat.one_pos hN (by rw [mul_one]) hlo_102
  set w : RelationTerm (exponent_vector r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have h_loc_17074 : all_support_weights_le w R (c * ρ) := by
    intro a ha
    have h1 := mem_iff_support_weight_le.1 h_loc_14013 a ha
    have h2 := cast_weight_eq_pow_mul p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, hne_106, h_le_3485, h_loc_21509, h_loc_2234⟩ := ranked_height_criterion p (RelationTerm (exponent_vector r (m + 1))) K w _ _ R ρ c hρ hlo_118 hRs h_loc_20370 h_loc_17074
  have h_le_8386 : ∀ a ∈ G.support, finrank_adjoin_le_card_of_galois_labels p 1 a ≤ polynomial_rank_bound r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (RelationTerm (exponent_vector r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (h_loc_2234 a ha)
    rw [cast_weight_eq_pow_mul p a, card_relation_term, hc] at h1
    unfold polynomial_rank_bound
    push_cast at h1 ⊢
    have h2 : finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 hne_106
  set G' := MultivariatePolynomialCoefficients.comp p _ K (finrank_adjoin_le_card_of_galois_labels p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', MultivariatePolynomialCoefficients.comp, coeff_weightedHomogeneousComponent]
    rfl
  have h_ne_zero_454 : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have h_mem_370 : G' ∈ weighted_polynomial_subspace p _ K 1 (finrank_adjoin_le_card_of_galois_labels p 1 a₀) := by
    refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have h_mem_865 : G' ∈ supported K {v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at h_le_3485 ⊢
    intro v wed_100
    obtain ⟨d, hd, h_loc_15804⟩ := (mem_vars_iff_mem_support v).1 wed_100
    exact h_le_3485 ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, h_loc_15804⟩)
  have h_mem_974 : G' ∈ polynomial_threshold_ideal p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := MultivariatePolynomialCoefficients.exists_bounded_weight_representative (δ := finrank_adjoin_le_card_of_galois_labels p 1 a₀) hγ h_loc_21509 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (polynomial_threshold_ideal p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (MultivariatePolynomialCoefficients.derivation_of_witt_relations hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, h_loc_16210⟩ := low p K r m G' (finrank_adjoin_le_card_of_galois_labels p 1 a₀) h_ne_zero_454 h_mem_865 h_mem_370
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (h_le_8386 a₀ ha₀)
  · rw [h_loc_16210]
    refine MultivariatePolynomialCoefficients.polynomial_threshold_ideal_mono ?_ Q (MultivariatePolynomialCoefficients.mem_threshold_ideal_add_weight h_mem_974 I)
    push_cast
    linarith

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

section map_coefficients_additive
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def map_coefficients_additive (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem coeff_map_add_hom_1 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (map_coefficients_additive ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [map_coefficients_additive, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem map_coefficients_add (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    map_coefficients_additive ℓ (F + G) = map_coefficients_additive ℓ F + map_coefficients_additive ℓ G := by
  ext b
  simp [coeff_map_add_hom_1]

private theorem map_coefficients_monomial_1 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    map_coefficients_additive ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [coeff_map_add_hom_1, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem map_coefficients_base_mul (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    map_coefficients_additive ℓ (map (algebraMap K L) F * G) = F * map_coefficients_additive ℓ G := by
  classical
  ext b
  rw [coeff_map_add_hom_1, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_map_add_hom_1, ← Algebra.smul_def, map_smul, smul_eq_mul]

end map_coefficients_additive

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L]
  [Algebra K L]

omit [Fact p.Prime] in
private theorem polynomial_transform_constant (R : Type) [Field R] (c : R) : disjoint_average_norm_dist_bounds p dep R (C c) = C c := by
  rw [disjoint_average_norm_dist_bounds, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem map_universal_polynomial_constant (l : ι) :
    map (algebraMap K L) ((exists_universal_support_polynomial p dep K l).coeff 0) = (exists_universal_support_polynomial p dep L l).coeff 0 := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem map_average_polynomial (g : MvPolynomial ι K) :
    map (algebraMap K L) (disjoint_average_norm_dist_bounds p dep K g) = disjoint_average_norm_dist_bounds p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [disjoint_average_norm_dist_bounds, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [disjoint_average_norm_dist_bounds, aeval_X, map_pow, map_universal_polynomial_constant]

omit [Fact p.Prime] in
private theorem linear_map_average_polynomial (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    map_coefficients_additive ℓ (disjoint_average_norm_dist_bounds p dep L h) = disjoint_average_norm_dist_bounds p dep K (map_coefficients_additive ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) =
        C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [map_coefficients_monomial_1, e L c, e K (ℓ c), map_mul, map_mul, polynomial_transform_constant, polynomial_transform_constant]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← map_average_polynomial, mul_comm, map_coefficients_base_mul, ← monomial_zero', map_coefficients_monomial_1,
        monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, map_coefficients_add, hf, hg, map_coefficients_add, map_add]

private theorem map_coefficients_mem_threshold_ideal (ℓ : L →ₗ[K] K) {c : ℝ} {Q : Pol_101 K dep} {x : Pol_101 L dep}
    (hx : x ∈ polynomial_threshold_ideal p c (map (algebraMap K L) Q)) : map_coefficients_additive ℓ x ∈ polynomial_threshold_ideal p c Q := by
  suffices h : ∀ G : Pol_101 L dep, map_coefficients_additive ℓ (G * x) ∈ polynomial_threshold_ideal p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [differential_relation_under_embedding, mul_comm, map_coefficients_base_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show map_coefficients_additive ℓ (0 : Pol_101 L dep) = 0 by ext b; simp [coeff_map_add_hom_1]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, map_coefficients_add]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem polynomial_action_condition_holds : polynomial_action_condition_1 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ h_le_479
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ weighted_polynomial_subspace p _ L 1 γ := by
    rw [weighted_polynomial_subspace, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' h_le_479
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨map_coefficients_additive ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← coeff_map_add_hom_1, e]
    rfl
  · rw [coeff_map_add_hom_1, e, map_zero]
  · rw [← linear_map_average_polynomial]
    exact map_coefficients_mem_threshold_ideal ℓ hmem

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp Ari_102.Pri_101.PolynomialElimination_2
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

theorem multivariate_degree_property : polynomial_generators_of_integral_tests := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_nonzero_weight_component hP hP0
  have h_le_479 : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_iff_support_weight_le.1 (adjoint_filtration_le_weight_filtration h1) a ha
    rw [mem_weighted_polynomial_subspace_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, log_height_linear_family, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ h_le_479
  refine ⟨h, δ, log_height_linear_family, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (exists_filtered_derivative_representation hγ (homogeneous_transform_mem (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := deriv_mem_joint_filtration h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

theorem polynomial_specialization_theorem_1 : reduction_polynomial_generation_condition := by
  intro hc l
  have hpc : E.ValuationOperatorBounds.joint_weight_filtration_nontrivial (E.ValuationOperatorBounds.isa_101 + 2) (E.ValuationOperatorBounds.level_bound l) l :=
    E.ValuationOperatorBounds.InseparableResidueComparison.polynomial_coefficient_condition_holds_5 _ _ _ (E.ValuationOperatorBounds.InseparableResidueComparison.polynomial_degree_condition_holds_5 2 3 _ _ _ (E.ValuationOperatorBounds.InseparableResidueComparison.height_bound_succ_pow_genus_succ 2 4 E.ValuationOperatorBounds.bounded_constant E.ValuationOperatorBounds.tot_100
      (by norm_num [E.ValuationOperatorBounds.bounded_constant]) (by norm_num [E.ValuationOperatorBounds.bounded_constant, E.ValuationOperatorBounds.tot_100]) l))
  refine hc (E.ValuationOperatorBounds.isa_101 + 2) (E.ValuationOperatorBounds.level_bound l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end w_arith.MultivariatePolynomialCoefficients

end

end

import P.TrivialPolynomialReduction_M00775
import P.MemIffSupportWeightLe_M28137

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private theorem fin_coordinate_injective {d n : ℕ} (l : Fin d) : Function.Injective (tower_relation_index (n := n) l) := by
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
  have h_loc_21273 : ∀ (x y : Mat_100 (exponent_vector d n)) l, exists_ring_maps_with_nilpotent_images p (x + y) l = exists_ring_maps_with_nilpotent_images p x l + exists_ring_maps_with_nilpotent_images p y l := fun _ _ _ => map_add _ _ _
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
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg (fun v : RelationTerm (exponent_vector d n) => v.1.1 ≠ l) a (not_not.2 wed_100),
            zero_add, mapDomain_apply_of_injective (fin_coordinate_injective l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos (fun v : RelationTerm (exponent_vector d n) => v.1.1 ≠ l) a wed_100,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact wed_100 (congrArg (fun v : RelationTerm (exponent_vector d n) => v.1.1) hw).symm
      obtain ⟨c, hc, trace_bound_of_entry_bounds⟩ := scaled_matrix_product_expansion p K d n l b hbl
      have h_loc_1392 : ∀ J : Mat_100 (exponent_vector 1 n), exists_ring_maps_with_nilpotent_images p (mapDomain (tower_relation_index l) J) l = exists_ring_maps_with_nilpotent_images p J 0 := fun J => by
        rw [reindexed_weight_eq]
        simp
      have h_loc_36 : ∀ (J : Mat_100 (exponent_vector 1 n)) (l' : Fin d), l' ≠ l → exists_ring_maps_with_nilpotent_images p (mapDomain (tower_relation_index l) J) l' = 0 :=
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

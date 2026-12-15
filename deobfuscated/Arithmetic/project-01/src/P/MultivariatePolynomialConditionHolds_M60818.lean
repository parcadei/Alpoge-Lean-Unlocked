module
public import P.AlgOfSizeMono_M72554

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial PolynomialDescent_2

theorem multivariate_polynomial_condition_holds_8 : multivariate_polynomial_condition_11 := by
  intro G G' hGG' h_mem_1466 h_loc_22492 hlo_138 h_loc_1261 hSA har_101 E g γ ι _ _ c z x hc hz hx hlo_136
  classical
  have hG := hGG'.1
  obtain ⟨Y₂, J, h_arg_2397, h_subset_3, h_arg_7727, h_loc_11055, h_arg_11006⟩ := exists_independent_partition E.y c
  have h_finite_56 : Y₂.Finite := (Set.finite_range E.y).subset h_arg_2397
  have h_finite_80 : J.Finite := ((Set.finite_range c).union h_finite_56).subset h_subset_3
  let : Fintype Y₂ := h_finite_56.fintype
  let : Fintype J := h_finite_80.fintype
  let E' : FinitelyIndexedField := { K := E.K, τ := J, y := Subtype.val, indep := h_loc_11055 }
  have hsq := add_two_sq_le_window hG g
  have continuous_matrix_eq := prime_power_window_bounds_1 hG g
  have h2g : 2 * g + 1 ≤ G g := by nlinarith
  have differential_eq := prime_power_window_bounds_1 hG (G g)
  have h_le_4891 : Fintype.card Y₂ ≤ g := by
    refine le_trans ?_ hc.1
    calc Fintype.card Y₂ = Y₂.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image E.y).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := h_arg_2397 (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have h_le_4373 : Fintype.card J ≤ 2 * g := by
    have h_le_8500 : (Finset.univ.image c).card ≤ g := Finset.card_image_le.trans hc.2.1
    calc Fintype.card J = J.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image c ∪ Y₂.toFinset).card := Finset.card_le_card fun a ha => by
          rcases h_subset_3 (Set.mem_toFinset.mp ha) with ⟨i, rfl⟩ | h <;> simp [*]
      _ ≤ _ := (Finset.card_union_le _ _).trans (by rw [Set.toFinset_card]; omega)
  have hyi : ∀ i, Alg_102 (G g) E.y (E.y i) := (h_mem_1466 E g x x hx hx).2.2.2.2.1
  have h_loc_12513 : ∀ a : J, Alg_102 (G g) E.y (a : E.K) := fun a => by
    rcases h_subset_3 a.2 with ⟨i, hi⟩ | h
    · rw [← hi]
      exact alg_111 continuous_matrix_eq (hc.2.2 i)
    · obtain ⟨i, hi⟩ := h_arg_2397 h
      rw [← hi]
      exact hyi i
  have over_object : ∀ v, Alg_102 (G g) E.y v → Alg_102 (G (G g)) E'.y v := fun v wed_100 =>
    hlo_138 E (G g) (Option J) (fun o => o.elim v Subtype.val)
      ⟨hc.1.trans continuous_matrix_eq, by rw [Fintype.card_option]; omega, fun o => by
        cases o
        exacts [wed_100, h_loc_12513 _]⟩
      (not_algebraic_independent_option (by
        rw [Subtype.range_coe]
        exact h_arg_11006 v (is_algebraic_adjoin_of_alg_of_size E.indep wed_100)))
  have h_loc_18716 : ∀ v, Alg_102 g E.y v → Alg_102 (G (G g)) E'.y v := fun v wed_100 =>
    over_object v (alg_111 continuous_matrix_eq wed_100)
  set w : Y₂ ⊕ γ → E.K := Sum.elim Subtype.val c with hw
  have h_loc_15996 : ∀ l, w l ∈ gen w := fun l => IntermediateField.subset_adjoin ℚ _ ⟨l, rfl⟩
  have h_le_8086 : gen c ≤ gen w := IntermediateField.adjoin.mono ℚ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inr i, rfl⟩)
  have h_mem_1851 : ∀ i, E'.y i ∈ gen w := fun i => by
    rcases h_subset_3 i.2 with ⟨j, hj⟩ | h
    · change (i : E.K) ∈ gen w
      rw [← hj]
      exact h_loc_15996 (Sum.inr j)
    · exact h_loc_15996 (Sum.inl ⟨_, h⟩)
  obtain ⟨B, h_mem_1702, h_arg_2178, h_arg_3249⟩ := exists_linearIndependent (gen w) (Set.range z)
  have h_finite_41 : B.Finite := (Set.finite_range z).subset h_mem_1702
  let : Fintype B := h_finite_41.fintype
  have h_le_2768 : Fintype.card B ≤ g := by
    refine le_trans ?_ hz.2.1
    calc Fintype.card B = B.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image z).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := h_mem_1702 (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have h_loc_23950 : ∀ b : B, Alg_102 g E.y (b : E.K) := fun b => by
    obtain ⟨j, hj⟩ := h_mem_1702 b.2
    rw [← hj]
    exact hz.2.2 j
  let v : Option ι → E.K := fun k => k.elim x z
  have h_loc_3659 : ∀ k, Alg_102 g E.y (v k) := fun k => by
    cases k
    exacts [hx, hz.2.2 _]
  have h_mem_2204 : ∀ k, v k ∈ Submodule.span (gen w) (Set.range (Subtype.val : B → E.K)) := by
    intro k
    rw [Subtype.range_coe, h_arg_2178]
    cases k
    · exact mem_span_of_coeff_vanishing_1 h_le_8086 hlo_136
    · exact Submodule.subset_span ⟨_, rfl⟩
  choose β hβ h_loc_8719 using fun k => hSA E' (G (G g)) (gen w) B Subtype.val (v k) h_mem_1851
    ⟨by change Fintype.card J ≤ _; omega, by omega, fun b => h_loc_18716 _ (h_loc_23950 b)⟩
    (h_loc_18716 _ (h_loc_3659 k)) (h_mem_2204 k)
  have lift_compatibility_1 := prime_power_window_bounds_1 hG (G (G g))
  have h_loc_17994 : ∀ l, Alg_102 (G (G (G g))) E'.y (w l) := fun l => by
    cases l with
    | inl a =>
      obtain ⟨i, hi⟩ := h_arg_2397 a.2
      have ha : Alg_102 (G g) E.y (a : E.K) := hi ▸ hyi i
      exact alg_111 lift_compatibility_1 (over_object _ ha)
    | inr i => exact alg_111 lift_compatibility_1 (h_loc_18716 _ (hc.2.2 i))
  choose P Q hP hQ h_ne_zero_368 hPQ using fun k b => har_101 E' (G (G (G g))) (Y₂ ⊕ γ) w (β k b)
    ⟨by change Fintype.card J ≤ _; omega, by rw [Fintype.card_sum]; have := hc.2.1; omega,
      h_loc_17994⟩
    (hβ k b).2 (hβ k b).1
  set e := G (G (G (G g)))
  have he : g ≤ e := continuous_matrix_eq.trans (differential_eq.trans (lift_compatibility_1.trans (prime_power_window_bounds_1 hG _)))
  let R : Option ι → B → MvPolynomial (Y₂ ⊕ γ) ℤ := fun k b =>
    P k b * ∏ k' ∈ Finset.univ.erase k, Q k' b
  have hR : ∀ k b, Bounded_1 (G e) (R k b) := fun k b => by
    refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (hP k b) (bounded_finset_prod _ _ fun k' _ => hQ k' b))
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_option,
      Nat.add_sub_cancel]
    have := add_two_sq_le_window hG e
    have := hz.2.1
    nlinarith
  have hD : ∀ k b, aeval w (∏ k', Q k' b) * β k b = aeval w (R k b) := fun k b => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), map_mul, mul_right_comm, hPQ,
      ← map_mul]
  have hD0 : ∀ b, aeval w (∏ k', Q k' b) ≠ 0 := fun b => by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => h_ne_zero_368 k b
  have h_loc_22623 : ∀ a : ι → E.K, ∑ j, a j * z j = ∑ b : B, (∑ j, a j * β (some j) b) * b := by
    intro a
    calc ∑ j, a j * z j = ∑ j, a j * ∑ b : B, β (some j) b * b :=
          Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (h_loc_8719 (some j))
      _ = _ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  have hrel : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, β none b = ∑ j, a j * β (some j) b) := by
    intro a ha
    have hx' : x = ∑ b : B, β none b * b := h_loc_8719 none
    rw [h_loc_22623]
    constructor
    · intro h b
      have hmem : ∀ b, β none b - ∑ j, a j * β (some j) b ∈ gen w := fun b =>
        sub_mem (hβ none b).1 (sum_mem fun j _ => mul_mem (ha j) (hβ (some j) b).1)
      have h0 := Fintype.linearIndependent_iff.mp h_arg_3249 (fun b => ⟨_, hmem b⟩) (by
        simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [← hx', ← h, sub_self]) b
      simpa [sub_eq_zero] using congrArg Subtype.val h0
    · intro h
      rw [hx']
      exact Finset.sum_congr rfl fun b _ => by rw [h b]
  have exists_mvpolynomial_of_bivariate : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, aeval w (R none b) = ∑ j, a j * aeval w (R (some j) b)) := by
    intro a ha
    rw [hrel a ha]
    refine forall_congr' fun b => ?_
    simp_rw [← hD, mul_left_comm _ (aeval w (∏ k', Q k' b)), ← Finset.mul_sum]
    exact (mul_right_inj' (hD0 b)).symm
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (gen c)).mp hlo_136
  have hxa : x = ∑ j, (a j : E.K) * z j := by
    rw [← ha]
    simp [Algebra.smul_def]
  have h_loc_10555 := he.trans (prime_power_window_bounds_1 hG e)
  obtain ⟨a', h_le_3904, h_arg_6839⟩ := bounded_algebraic_coordinates hG h_loc_22492 h_loc_1261 E c hc.2.2 h_loc_10555
    (hz.2.1.trans h_loc_10555) (Subtype.val : Y₂ → E.K) h_arg_7727 R hR (fun j => a j) (fun j => (a j).2)
    ((exists_mvpolynomial_of_bivariate _ fun j => h_le_8086 (a j).2).mp hxa)
  refine ⟨a', fun j => ⟨(h_le_3904 j).1, alg_111 ?_ (h_le_3904 j).2⟩,
    (exists_mvpolynomial_of_bivariate a' fun j => h_le_8086 (h_le_3904 j).1).mpr h_arg_6839⟩
  exact (iterate_mono_of_prime_power_window_1 hG (by norm_num : 7 ≤ 99) g).trans (hGG'.2 g)

end w_arith.V.EffectiveForm_1.Pol_100

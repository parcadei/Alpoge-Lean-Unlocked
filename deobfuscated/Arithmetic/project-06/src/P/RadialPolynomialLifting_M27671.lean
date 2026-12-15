import P.IterateUpperBound_M49271
import P.EffectiveFormBoundMono_M04155

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open NumberField Height MvPolynomial Module AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field
open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2
open Fintype (card)

namespace lift_radial_polynomial_bound

theorem recursive_complexity_comparison (hT : dedekind_factorial_bound_context_condition) {G G' : ℕ → ℕ} (h_le_5658 : Lift G G') (F : Type) [Field F]
    [NumberField F] (g : ℕ) : 1 + recursive_complexity_bound (G (G (G (G g)))) F ≤ recursive_complexity_bound (G' g) F := by
  obtain ⟨-, hmono, has_independent_restrictions, -, hmul⟩ := hT F
  have hG : Num_100 G := h_le_5658.1
  have hb : 1 ≤ G (G (G (G g))) := le_trans (by omega) (add_two_le_window hG (G (G (G g))))
  have h1 : (1 : ℝ) ≤ recursive_complexity_bound (G (G (G (G g)))) F :=
    le_trans (by exact_mod_cast hb) (has_independent_restrictions _)
  have h2 : ((2 : ℕ) : ℝ) * recursive_complexity_bound (G (G (G (G g)))) F ≤ recursive_complexity_bound (2 * G (G (G (G g)))) F := hmul _ 2
  have h3 : 2 * G (G (G (G g))) ≤ G' g :=
    (prime_window_dominates_doubling hG _).trans (iterate_le_lift_1 h_le_5658 (by norm_num : 5 ≤ 99) g)
  have h4 := hmono _ _ h3
  push_cast at h2
  linarith

end lift_radial_polynomial_bound

open lift_radial_polynomial_bound in
theorem radial_polynomial_lifting : lift_radial_polynomial_bound := by
  intro h_arg_7588 G G' h_le_5658 hL hR hF g P T B _ u h_loc_24806 h_loc_6143 hB hu blo_104
  classical
  obtain ⟨h_arg_5863, h_loc_12541, -, -, -, -, h_loc_22093, h_loc_1631, -⟩ := hL
  have hG : Num_100 G := h_le_5658.1
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_loc_24806.2.1 }
  have hx : ∀ b, Alg_102 g E.y (P.x b) := h_loc_24806.2.2.1
  have hT : Function.Injective T := h_loc_24806.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := h_loc_24806.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := h_loc_24806.1; omega
  have hg2 : g + 2 ≤ G g := add_two_le_window hG g
  have h_le_4488 : G g + 2 ≤ G (G g) := add_two_le_window hG (G g)
  have h_le_3966 : G (G g) + 2 ≤ G (G (G g)) := add_two_le_window hG (G (G g))
  have h_le_3194 : G (G (G g)) + 2 ≤ G (G (G (G g))) := add_two_le_window hG (G (G (G g)))
  have h_subset_95 : ∀ β i, Alg_102 (G g) E.y (u β i) := fun β i =>
    (h_loc_12541 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    blo_104 β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb h_ne_zero_368 h_loc_3705 using fun p : B × Fin P.n => h_loc_22093 E (G g) (u p.1 p.2) (h_subset_95 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have h_loc_22751 : ∀ p, ξ ∘ exists_realization_with_prescribed_basis p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (exists_realization_with_prescribed_basis p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, h_loc_22751]
    exact h_ne_zero_368 p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := mul_le_prime_power_window hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have h_loc_3362 : ∀ l, Alg_102 (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact alg_111 (prime_power_window_bounds_1 hG g) (hx (T t))
    · exact h_subset_95 p.1 p.2
  obtain ⟨h_arg_12406, h_arg_9556, h_loc_19600⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => alg_111 (prime_power_window_bounds_1 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact h_loc_3362 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.integral_comparison_eq]
      exact IntermediateField.mem_top)

  have period_coordinates_2 : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → Alg_102 (G^[k] g) E.y f → Alg_102 (G' g) E.y f :=
    fun hk hf => alg_111 (iterate_le_lift_1 h_le_5658 hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, Alg_102 k E.y f → Alg_102 (G k) E.y f⁻¹ :=
    fun hf => (h_arg_5863 E _ _ _ hf hf).2.2.2.1
  have h_loc_4808 : ∀ s (p : B × Fin P.n), Alg_102 (G (G (G g))) E.y (P.aev_100 s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → Alg_102 (G (G g)) E.y (m : P.K) := fun m hm =>
      (h_arg_5863 E _ _ _ (h_subset_95 p.1 p.2) (h_subset_95 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine h_loc_1631 E (G (G g)) (P.aev_100 s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (alg_111 (prime_power_window_bounds_1 hG _) (h_subset_95 p.1 p.2))
    show Alg_102 (G (G g)) E.y (P.aev_100 s (P.x (T l)))
    rw [h_loc_6143 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have h_exists_166 : ∀ β, Alg_102 (G^[6] g) E.y (P.der_117 (u β))⁻¹ := by
    intro β
    have h_loc_576 : ∀ i j, Alg_102 (G (G (G (G g)))) E.y (P.aev_100 j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (h_arg_5863 E _ _ _ (h_loc_4808 j (β, i))
        (alg_111 (prime_power_window_bounds_1 hG _) (hInv (h_subset_95 β i)))).2.1
    have dif_105 := (h_loc_12541 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.aev_100 j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) h_loc_576
    exact hInv dif_105
  have h_lt_508 : ∀ p : B × Fin P.n, Alg_102 (G^[5] g) E.y (aeval (ξ ∘ exists_realization_with_prescribed_basis p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((h_loc_12541 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ exists_realization_with_prescribed_basis p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, effective_form_bound_mono (prime_window_dominates_doubling hG _) (bounded_pderiv_3 (hQb p) none),
        bounded_of_variable_or_constant _, by simp, by simp⟩)
    rw [h_loc_22751]
    cases o with
    | none => exact alg_111 ((prime_power_window_bounds_1 hG _).trans (prime_power_window_bounds_1 hG _)) (h_subset_95 p.1 p.2)
    | some t => exact alg_111 (maj_100 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let indexed_polynomial_row := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let finitary_prime_condition := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.aev_100 q.1 (u q.2.1 q.2.2)
  let integral_polynomial_hypothesis := Finset.univ.image fun β => (P.der_117 (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ exists_realization_with_prescribed_basis p) (pderiv none (Q p)))⁻¹
  refine ⟨h_arg_12406 ∪ Finset.univ.image ξ ∪ indexed_polynomial_row ∪ finitary_prime_condition ∪ integral_polynomial_hypothesis ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := h_arg_9556.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have curve_point_vanishing_of_fiber_hypotheses : indexed_polynomial_row.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have integer_ring_criterion_of_saturation : finitary_prime_condition.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact mul_le_prime_power_window hG (by omega) (by omega))
    have curve_point_bound_of_auxiliary_bounds : integral_polynomial_hypothesis.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have valuation_extension_of_approximation : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (h_arg_12406 ∪ Finset.univ.image ξ ∪ indexed_polynomial_row ∪ finitary_prime_condition ∪ integral_polynomial_hypothesis ∪ E6).card ≤
        h_arg_12406.card + (Finset.univ.image ξ).card + indexed_polynomial_row.card + finitary_prime_condition.card + integral_polynomial_hypothesis.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have abv_100 : 6 * G (G g) ≤ G (G (G g)) := mul_le_prime_power_window hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := iterate_le_lift_1 h_le_5658 (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, indexed_polynomial_row, finitary_prime_condition, integral_polynomial_hypothesis, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact period_coordinates_2 (k := 2) (by norm_num) (h_arg_9556.2 f hf)
    · exact period_coordinates_2 (k := 1) (by norm_num) (h_loc_3362 l)
    · exact period_coordinates_2 (k := 2) (by norm_num) (hInv (h_subset_95 p.1 p.2))
    · exact period_coordinates_2 (k := 3) (by norm_num) (h_loc_4808 q.1 q.2)
    · exact period_coordinates_2 (by norm_num) (h_exists_166 β)
    · exact period_coordinates_2 (by norm_num) (h_lt_508 p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ h_arg_12406 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ indexed_polynomial_row ∨ f ∈ finitary_prime_condition ∨ f ∈ integral_polynomial_hypothesis ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have h_mem_2277 : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h_loc_24839 : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have h_mem_2486 : ∀ s l, P.aev_100 s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.aev_100 s (P.x (T t)) ∈ z.A
      rw [h_loc_6143 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have h_inj_43 : ∀ β, (P.der_117 (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have h_le_4957 : ∀ p, (aeval (ξ ∘ exists_realization_with_prescribed_basis p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have h_loc_18077 : ∀ p, z.val (aeval (ξ ∘ exists_realization_with_prescribed_basis p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (map_inv_of_mem z (place_aeval z (ξ ∘ exists_realization_with_prescribed_basis p) (fun o => h_mem_2277 _) _).1 (h_le_4957 p) (by rw [h_loc_22751]; exact h_loc_3705 p)).1
  have htan := derivation_polynomial_relations (fun s => P.aev_100 s) ξ ρ hρ (fun s t => h_loc_6143 t s) z h_mem_2277 h_mem_2486
    (valuation_estimate_of_polynomial_relations ξ Q z h_mem_2277 h_loc_18077)
  have noe_100 : ∀ p, Bounded_1 (G (G (G g))) (ρ p) := fun p =>
    bounded_rename_of_le (injective_coordinate_index p) (effective_form_bound_mono (prime_power_window_bounds_1 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) noe_100 F _ _ htan with hex | hineq
  · exact Or.inl (exceptional_mono_1 (iterate_le_lift_1 h_le_5658 (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.der_117 (u β)) ∈ z.A ∧ coordinate_minor (fun l => z.val (ξ l))
      (fun s l => z.val (P.aev_100 s (ξ l))) (I β) = z.val (P.der_117 (u β)) := fun β =>
    valuation_point_coordinate_bound (fun s => P.aev_100 s) ξ z (I β) (fun t => hu0 β t) (fun t => h_mem_2277 _) (fun t => h_loc_24839 (β, t))
      (fun s t => h_mem_2486 s _)
  have eva_108 : ∀ β, coordinate_minor (fun l => z.val (ξ l)) (fun s l => z.val (P.aev_100 s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (map_inv_of_mem z (hfr β).1 (h_inj_43 β) (blo_104 β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => eva_108 (a w)) (fun w => eva_108 (b w))
  have heq : adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b =
      adelic_height (coordinate_minor (fun l => z.val (ξ l)) (fun s l => z.val (P.aev_100 s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.der_117 (u β))) =
        fun β => coordinate_minor (fun l => z.val (ξ l)) (fun s l => z.val (P.aev_100 s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (fourfold_mul_le_growth hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := exists_bounded_height_polynomial_data (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, val_100]) (G (G g)) g (G (G (G g)))
    (fun l => h_loc_19600 F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  have h_loc_3150 := recursive_complexity_comparison h_arg_7588 h_le_5658 F g
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hdt := mul_le_mul_of_nonneg_left h_loc_3150 has_matrix_derivative_at_ratio
  rw [mul_add, mul_one] at hdt
  linarith

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1

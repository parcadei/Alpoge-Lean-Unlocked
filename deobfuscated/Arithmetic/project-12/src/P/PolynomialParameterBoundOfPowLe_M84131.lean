import P.ExistsCongruentLiftOfSmallCoordinates_M51035

noncomputable section
namespace w_arith.ValueGroupArithmetic.filtration_degree_additivity
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.ValueGroupArithmetic w_arith.ValueGroupArithmetic.eval_optional_coordinate w_arith.ValueGroupArithmetic.satisfies_lie_constraints

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem pol_103 (S : DirectionalValuationData 2 K F D) (hN : LocalBasisConditions K S.wei_121) {c : K} (hc : ‖c‖ ≤ 1) (d : S.Dir) :
    S.w d (ι c) ≤ 1 := by
  have : S.wei_121 (ι c) ≤ 1 := by
    have := (hN c 1).2 (by rw [norm_one]; exact hc); rwa [map_one, Valuation.map_one] at this
  exact directional_le_one_of_order_zero d this (S.const d c)

theorem valuation_lt_one_transfer (S : DirectionalValuationData 2 K F D) {c : K} {d : S.Dir} (h : S.w d (ι c) < 1) (d' : S.Dir) :
    S.w d' (ι c) < 1 := by
  by_cases c0 : ι c = 0
  · rw [c0, Valuation.map_zero]; exact zero_lt_one
  have n : ∀ d, S.w d (ι c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 c0
  have l : eta_100 (S.w d (ι c)) < 0 := by
    rcases (real_coordinate_nonpos (n d) h.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (weierstrass_derivation_substitution (n d) one_ne_zero (by rw [h', multiplier_one]) (by rw [S.const, order_one_of_is_big_o])) h.ne
  rw [S.size] at l
  exact lt_one_of_pow_half (n d') (by rw [S.size]; exact l)

theorem norm_le_one_of_directional_le_one (S : DirectionalValuationData 2 K F D) (hN : LocalBasisConditions K S.wei_121) {c : K} {d : S.Dir} (h : S.w d (ι c) ≤ 1) :
    ‖c‖ ≤ 1 := by
  by_cases c0 : ι c = 0
  · rw [(map_eq_zero_iff _ (algebraMap K F).injective).1 c0, norm_zero]; exact zero_le_one
  have n := (Valuation.ne_zero_iff S.wei_121).2 c0
  have l := real_coordinate_nonpos ((Valuation.ne_zero_iff _).2 c0) h
  rw [S.size] at l
  have : S.wei_121 (ι c) ≤ 1 := le_one_of_coordinate_signs n l (by rw [S.sum_compl_eq_zero_1])
  have := (hN c 1).1 (by rwa [map_one, Valuation.map_one])
  rwa [norm_one] at this

section
variable {base : Set F} {valuation_monomial_lt_comparison : (F → F) → Set F} (C : Complex 2 K F D base valuation_monomial_lt_comparison)

theorem orbit_cover_comparison {t g : F} (k : ℕ) (exc_101 : t ≠ 0) (hg0 : g ≠ 0) (hb : g ∈ base ∧ t ∈ base)
    (hT : ∀ δ, g ∈ valuation_monomial_lt_comparison δ ∧ t ∈ valuation_monomial_lt_comparison δ ∧ t⁻¹ ∈ valuation_monomial_lt_comparison δ) (hgl : g ∈ IsFiniteOrbitCover K t k)
    (hmax : ∀ z, exists_scaled_comparison_maps (C.S z) g t k ≤ 0) {x : C.V} (hx : valuation_vector_condition C t x) (hle : (C.S x).wei_121 g ≤ 1)
    (d : (C.S x).Dir) : (C.S x).w d g ≤ max 1 ((C.S x).w d t) ^ k := by
  have adjoin_image_eq_top_of_base_change : ∀ (S : DirectionalValuationData 2 K F D) d, S.w d g ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 hg0
  have first_factor_relation_of_product : ∀ (S : DirectionalValuationData 2 K F D) d, S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 exc_101
  have weight_lt_of_forall_direction_lt : eta_100 ((C.S x).w d t) = 0 := by rw [(C.S x).size, valuation_parameter_eq_one_1 hx, multiplier_one]
  have finite_dimensional_algebra_continuity : eta_100 ((C.S x).w d g) ≤ 0 := by
    rw [(C.S x).size]; exact real_coordinate_nonpos ((Valuation.ne_zero_iff _).2 hg0) hle
  rcases finite_dimensional_algebra_continuity.lt_or_eq with hl | hl
  · exact (lt_one_of_pow_half (adjoin_image_eq_top_of_base_change _ d) hl).le.trans (one_le_pow₀ (le_max_left _ _))
  have Q : (0 ≤ sum_109 ((C.S x).w d t) → 0 ≤ sum_109 ((C.S x).w d g)) ∧
      (sum_109 ((C.S x).w d t) < 0 → k * sum_109 ((C.S x).w d t) ≤ sum_109 ((C.S x).w d g)) := by
    rcases C.kinds x d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨-, len, hlen, hl'⟩ := C.edge _ _ he
      have eg := (hl' g (hT _).1).2.1
      have exists_unique_adic_variable_lift := (hl' t (hT _).2.1).2.1
      simp only [] at eg exists_unique_adic_variable_lift
      rw [(C.S z').size] at eg exists_unique_adic_variable_lift
      have hm := hmax z'
      unfold exists_scaled_comparison_maps at hm
      rw [eg, exists_unique_adic_variable_lift, hl, weight_lt_of_forall_direction_lt] at hm
      constructor
      · intro h
        have : max 0 (0 - len * (sum_109 ((C.S x).w d t) : ℝ)) = 0 :=
          max_eq_left (by have h0 : (0 : ℝ) ≤ sum_109 ((C.S x).w d t) := (by exact_mod_cast h); nlinarith)
        rw [this] at hm
        have : (0 : ℝ) ≤ sum_109 ((C.S x).w d g) := by by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
      · intro h
        have h' : (sum_109 ((C.S x).w d t) : ℝ) < 0 := by exact_mod_cast h
        have : max 0 (0 - len * (sum_109 ((C.S x).w d t) : ℝ)) = 0 - len * sum_109 ((C.S x).w d t) :=
          max_eq_right (by nlinarith)
        rw [this] at hm
        have : (k : ℝ) * sum_109 ((C.S x).w d t) ≤ sum_109 ((C.S x).w d g) := by
          by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
    · have mem_of_compatible_ring_lift := (hR' g (hR g hb.1).1).2.2
      have submodule_estimate_of_analytic_bounds := (hR' t (hR t hb.2).1).2.2
      have mul_vec_mem_ideal_1 := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, sum_104 (first_factor_relation_of_product _ d)] at mul_vec_mem_ideal_1
      exact ⟨fun _ => mem_of_compatible_ring_lift, fun h => by omega⟩
    · have hP : Place_1 K u := ⟨hu1, hu2⟩
      have invariant_form_functional := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨exists_unique_adic_variable_lift, -⟩ := hu t (hT _).2.1
      have un : ∀ y : F, y ≠ 0 → u y ≠ 0 := fun y hy => (Valuation.ne_zero_iff _).2 hy
      rw [eg, exists_unique_adic_variable_lift]
      constructor
      · intro h
        have : u t ≤ 1 := le_one_of_coordinate_signs (un t exc_101) (by rw [hu1]) h
        rw [max_eq_left this, one_pow] at invariant_form_functional
        exact secondary_nonneg_of_le_one (un g hg0) (hu1 g) invariant_form_functional
      · intro h
        have h_le_2041 : 1 ≤ u t := one_le_of_order_nonpos (un t exc_101) (hu1 t) h.le
        rw [max_eq_right h_le_2041] at invariant_form_functional
        rcases (weight_le_of_valuation_le (un g hg0) (pow_ne_zero _ (un t exc_101))).1 invariant_form_functional with h' | ⟨-, h'⟩
        · rw [hu1, matrix_bounds_of_pow (un t exc_101), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rwa [sum_compl_coordinates_pow (un t exc_101)] at h'
  rcases le_or_gt 0 (sum_109 ((C.S x).w d t)) with h | h
  · have : (C.S x).w d t ≤ 1 := le_one_of_coordinate_signs (first_factor_relation_of_product _ d) weight_lt_of_forall_direction_lt.le h
    rw [max_eq_left this, one_pow]
    exact le_one_of_coordinate_signs (adjoin_image_eq_top_of_base_change _ d) hl.le (Q.1 h)
  · have h_le_2041 : 1 ≤ (C.S x).w d t := one_le_of_order_nonpos (first_factor_relation_of_product _ d) weight_lt_of_forall_direction_lt h.le
    rw [max_eq_right h_le_2041]
    refine (weight_le_of_valuation_le (adjoin_image_eq_top_of_base_change _ d) (pow_ne_zero _ (first_factor_relation_of_product _ d))).2 (Or.inr ⟨?_, ?_⟩)
    · rw [matrix_bounds_of_pow (first_factor_relation_of_product _ d), weight_lt_of_forall_direction_lt, hl, mul_zero]
    · rw [sum_compl_coordinates_pow (first_factor_relation_of_product _ d)]; exact Q.2 h
end

theorem trans_gen_preserves {α : Type*} {r : α → α → Prop} {P : α → Prop} (h : ∀ a b, r a b → P a → P b) {a b : α}
    (hab : Relation.TransGen r a b) (ha : P a) : P b := by
  induction hab with
  | single hs => exact h _ _ hs ha
  | tail _ hs ih => exact h _ _ hs ih

section steps
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {valuation_monomial_lt_comparison : (F → F) → Set F} (C : Complex 2 K F D base valuation_monomial_lt_comparison)

theorem one_le_of_inv_le_one {v : Valuation F Γ} {t : F} (exc_101 : t ≠ 0) (h : v t⁻¹ ≤ 1) : 1 ≤ v t :=
  calc (1 : Γ) = v (t * t⁻¹) := by rw [mul_inv_cancel₀ exc_101, Valuation.map_one]
    _ = v t * v t⁻¹ := Valuation.map_mul _ _ _
    _ ≤ v t * 1 := mul_le_mul_right h _
    _ = v t := mul_one _

theorem inv_le_one' {v : Valuation F Γ} {t : F} (exc_101 : t ≠ 0) (h : 1 ≤ v t) : v t⁻¹ ≤ 1 := by
  by_contra b
  rw [not_le] at b
  have : (1 : Γ) < v t * v t⁻¹ := lt_of_lt_of_le b (le_mul_of_one_le_left' h)
  rw [← Valuation.map_mul, mul_inv_cancel₀ exc_101, Valuation.map_one] at this
  exact lt_irrefl _ this

theorem generator_step_max_transfer (hN : ∀ x, LocalBasisConditions K (C.S x).wei_121) {t m : F} (exc_101 : t ≠ 0) (h_loc_10696 : ∀ δ, t ∈ valuation_monomial_lt_comparison δ ∧ t⁻¹ ∈ valuation_monomial_lt_comparison δ)
    (hm : m = 1 ∨ m = t) {e1 e2 : Σ x, (C.S x).Dir} (hs : SiegelGeneratorStep C t e1 e2)
    (h : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t)) :
    (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) := by
  cases hs with
  | edge he =>
    obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
    have c1 := (hl t (h_loc_10696 _).1).2.2
    have c2 := (hl t⁻¹ (h_loc_10696 _).2).2.2
    rcases hm with rfl | rfl
    · rw [Valuation.map_one] at h ⊢
      have : (C.S e1.1).w e1.2 t ≤ 1 := by
        have := le_max_right 1 ((C.S e1.1).w e1.2 t); rwa [← h] at this
      exact (max_eq_left (c1.1 this)).symm
    · have : 1 ≤ (C.S e1.1).w e1.2 m := by
        have := le_max_left 1 ((C.S e1.1).w e1.2 m); rwa [← h] at this
      exact (max_eq_right (one_le_of_inv_le_one exc_101 (c2.1 (inv_le_one' exc_101 this)))).symm
  | mul_eq_map_inv_of_inv_eq d d' hz =>
    dsimp only at h ⊢
    rename_i z
    have hns : ¬ ((C.S z).wei_121 t = 1 ∧ ∀ c : K, ¬ (C.S z).wei_121 (t - ι c) < 1) := fun ⟨a, b⟩ =>
      hz (place_bound_reduction _ (hN z) a b)
    rcases adjoint_compatibility_of_pos_def (C.S z) hns with hl | hg
    · rw [max_eq_left (hl d)] at h; rw [max_eq_left (hl d')]
      rcases hm with rfl | rfl
      · exact Valuation.map_one _
      · have analytic_at_of_local_condition : eta_100 ((C.S z).wei_121 m) = 0 := by rw [← (C.S z).size d, h, multiplier_one]
        exact flat (C.S z) exc_101 hns analytic_at_of_local_condition d'
    · rw [max_eq_right (hg d).le] at h; rw [max_eq_right (hg d').le]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one] at h; exact absurd h (hg d).ne
      · rfl

theorem normalized_weight_difference {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    eta_100 (v (g / m ^ k)) = eta_100 (v g) - k * eta_100 (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, val_131 hg (inv_ne_zero (pow_ne_zero _ hm)),
    val_102 (pow_ne_zero _ hm), matrix_bounds_of_pow hm]; ring

theorem order_div_pow {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    sum_109 (v (g / m ^ k)) = sum_109 (v g) - k * sum_109 (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, mul_103 hg (inv_ne_zero (pow_ne_zero _ hm)),
    sum_104 (pow_ne_zero _ hm), sum_compl_coordinates_pow hm]; ring

theorem affine_chart_of_stalk_condition (hN : ∀ x, LocalBasisConditions K (C.S x).wei_121) {t g m : F} (k : ℕ) (exc_101 : t ≠ 0) (hg0 : g ≠ 0)
    (hm : m = 1 ∨ m = t) {z : C.V} (hz : ¬ valuation_vector_condition C t z) {d : (C.S z).Dir}
    (h : (C.S z).w d m = max 1 ((C.S z).w d t)) :
    eta_100 ((C.S z).wei_121 (g / m ^ k)) = exists_scaled_comparison_maps (C.S z) g t k ∧ ∀ d'', sum_109 ((C.S z).w d'' (g / m ^ k)) = uniform_pair_independence (C.S z) g t k d'' := by
  have hns : ¬ ((C.S z).wei_121 t = 1 ∧ ∀ c : K, ¬ (C.S z).wei_121 (t - ι c) < 1) := fun ⟨a, b⟩ =>
    hz (place_bound_reduction _ (hN z) a b)
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, exc_101]
  have valuation_nat_cast_eq_one_of_ne_zero : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
  unfold exists_scaled_comparison_maps uniform_pair_independence
  rcases lt_trichotomy (eta_100 ((C.S z).wei_121 t)) 0 with hl | hl | hl
  ·
    have valuation_eval_var_lt_one : (C.S z).w d t < 1 := lt_one_of_pow_half (valuation_nat_cast_eq_one_of_ne_zero _ exc_101) (by rw [(C.S z).size]; exact hl)
    have e1 : m = 1 := by
      rcases hm with rfl | rfl
      · rfl
      · rw [max_eq_left valuation_eval_var_lt_one.le] at h; exact absurd h valuation_eval_var_lt_one.ne
    subst e1
    simp only [one_pow, div_one, max_eq_left hl.le, mul_zero, sub_zero, if_neg (not_lt.2 hl.le), implies_true,
      and_self]
  · have fl := flat (C.S z) exc_101 hns hl
    have tez_100 : (C.S z).wei_121 t = 1 := weierstrass_derivation_substitution (valuation_nat_cast_eq_one_of_ne_zero _ exc_101) one_ne_zero (by rw [hl, multiplier_one]) (by rw [(C.S z).sum_compl_eq_zero_1, order_one_of_is_big_o])
    refine ⟨?_, fun d'' => ?_⟩
    · rw [normalized_weight_difference k (valuation_nat_cast_eq_one_of_ne_zero _ hg0) (valuation_nat_cast_eq_one_of_ne_zero _ m0), hl, max_self, mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, multiplier_one, mul_zero, sub_zero]
      · rw [tez_100, multiplier_one, mul_zero, sub_zero]
    · rw [order_div_pow k (valuation_nat_cast_eq_one_of_ne_zero _ hg0) (valuation_nat_cast_eq_one_of_ne_zero _ m0), if_neg (by rw [hl]; exact lt_irrefl _), mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, order_one_of_is_big_o, mul_zero, sub_zero]
      · rw [fl d'', order_one_of_is_big_o, mul_zero, sub_zero]
  ·
    have parameter_value_eq_one : 1 < (C.S z).w d t := one_lt_of_log_pos_1 (valuation_nat_cast_eq_one_of_ne_zero _ exc_101) (by rw [(C.S z).size]; exact hl)
    have e1 : m = t := by
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, max_eq_right parameter_value_eq_one.le] at h; exact absurd h.symm parameter_value_eq_one.ne'
      · rfl
    subst e1
    refine ⟨?_, fun d'' => ?_⟩
    · rw [normalized_weight_difference k (valuation_nat_cast_eq_one_of_ne_zero _ hg0) (valuation_nat_cast_eq_one_of_ne_zero _ exc_101), max_eq_right hl.le]
    · rw [order_div_pow k (valuation_nat_cast_eq_one_of_ne_zero _ hg0) (valuation_nat_cast_eq_one_of_ne_zero _ exc_101), if_pos hl]

theorem local_to_global_monomial_bound (hN : ∀ x, LocalBasisConditions K (C.S x).wei_121) {t g m : F} (k : ℕ) (exc_101 : t ≠ 0) (hg0 : g ≠ 0)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ valuation_monomial_lt_comparison δ ∧ t ∈ valuation_monomial_lt_comparison δ ∧ t⁻¹ ∈ valuation_monomial_lt_comparison δ)
    (h_loc_8028 : ∀ δ, g / m ^ k ∈ valuation_monomial_lt_comparison δ) (hgl : g ∈ IsFiniteOrbitCover K t k) (hmax : ∀ z, exists_scaled_comparison_maps (C.S z) g t k ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ valuation_monomial_lt_comparison ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    (hm : m = 1 ∨ m = t) {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : SiegelGeneratorStep C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (wed_100 : (C.S e1.1).w e1.2 (g / m ^ k - ι c) < 1) : (C.S e2.1).w e2.2 (g / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    refine hlast _ _ he _ (h_loc_8028 _) c ?_ wed_100
    rw [show g / m ^ k = (g / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le wed_100.le (pol_103 _ (hN _) hc _))
  | mul_eq_map_inv_of_inv_eq d d' hz =>
    dsimp only at hI wed_100 ⊢
    rename_i z
    have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, exc_101]
    have x0 : g / m ^ k ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ m0)
    have valuation_nat_cast_eq_one_of_ne_zero : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
    obtain ⟨hlg, finite_criterion_of_specialization⟩ := affine_chart_of_stalk_condition C hN k exc_101 hg0 hm hz hI
    have exists_chain_preimage : ∀ z : C.V, ¬ valuation_vector_condition C t z → eta_100 ((C.S z).wei_121 t) = 0 → ∀ d, sum_109 ((C.S z).w d t) = 0 :=
      fun z hz h0 d => by rw [flat (C.S z) exc_101 (fun ⟨a, b⟩ => hz (place_bound_reduction _ (hN z) a b)) h0 d, order_one_of_is_big_o]
    rcases (hmax z).lt_or_eq with hp | hp
    · have xl : ∀ d'', (C.S z).w d'' (g / m ^ k) < 1 := fun d'' =>
        lt_one_of_pow_half (valuation_nat_cast_eq_one_of_ne_zero _ x0) (by rw [(C.S z).size, hlg]; exact hp)
      have cl : (C.S z).w d (ι c) < 1 := by
        rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d) wed_100)
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d') (valuation_lt_one_transfer _ cl d'))
    · have h_loc_2442 : ∀ z', exists_scaled_comparison_maps (C.S z') g t k ≤ exists_scaled_comparison_maps (C.S z) g t k := fun z' => (hmax z').trans hp.symm.le
      have h_loc_3648 := exists_ratio_multiplier_of_domain C k hg0 exc_101 h_loc_2442 exists_chain_preimage hz hb hT hgl
      have x1 : ∀ d'', (C.S z).w d'' (g / m ^ k) ≤ 1 := fun d'' =>
        le_one_of_coordinate_signs (valuation_nat_cast_eq_one_of_ne_zero _ x0) (by rw [(C.S z).size, hlg, hp]) (by rw [finite_criterion_of_specialization, h_loc_3648])
      obtain ⟨c', hc'⟩ := (C.S z).regular _ x1
      have l' : ∀ d'', (C.S z).w d'' (g / m ^ k - ι c') < 1 := fun d'' => direction_weight_lt_one_1 (S := C.S z) d'' hc'
      have cd : (C.S z).w d (ι (c' - c)) < 1 := by
        rw [map_sub, show ι c' - ι c = (g / m ^ k - ι c) - (g / m ^ k - ι c') by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt wed_100 (l' d))
      have h_loc_14641 := valuation_lt_one_transfer _ cd d'
      rw [map_sub] at h_loc_14641
      rw [show g / m ^ k - ι c = (g / m ^ k - ι c') + (ι c' - ι c) by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (l' d') h_loc_14641)
end steps

section lie_representation_subquotient
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {valuation_monomial_lt_comparison : (F → F) → Set F}
  {C : Complex 2 K F D base valuation_monomial_lt_comparison}

theorem val_111 (core : Core C) (hN : ∀ x, LocalBasisConditions K (C.S x).wei_121) (hc : ∀ x, LevelSeven_1.direction_set_condition_1 (C.S x) ∅) {t : F}
    (hcov : ∀ w ∈ ValuationIntegralityCriterion K t, ∃ x, (C.S x).wei_121.IsEquiv w) (x0 : {x // valuation_vector_condition C t x}) (G : Set (ℕ × F))
    (hD : D t ≠ 0) (h1 : (1 : F) ∈ base) (denominator_mul_height_le_prod : t ∈ base) (h_loc_1919 : ∀ s ∈ G, s.2 ∈ base)
    (hT : ∀ δ, t ∈ valuation_monomial_lt_comparison δ ∧ t⁻¹ ∈ valuation_monomial_lt_comparison δ ∧ ∀ s ∈ G, s.2 ∈ valuation_monomial_lt_comparison δ ∧ s.2 / t ^ s.1 ∈ valuation_monomial_lt_comparison δ)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ valuation_monomial_lt_comparison ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (valuation_comparison_of_linear_forms hc hcov x0).AuxiliarySizeBounds G := by
  rintro ⟨k, g⟩ hs hgl hle
  dsimp only at hgl hle ⊢
  have exc_101 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have h_loc_10696 : ∀ δ, t ∈ valuation_monomial_lt_comparison δ ∧ t⁻¹ ∈ valuation_monomial_lt_comparison δ := fun δ => ⟨(hT δ).1, (hT δ).2.1⟩
  have h_loc_10635 : ∀ {m : F}, m = 1 ∨ m = t → ∀ {e1 e2 : Σ x, (C.S x).Dir}, Relation.TransGen (SiegelGeneratorStep C t) e1 e2 →
      (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t) → (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) :=
by
    intro m hm e1 e2 p h
    exact trans_gen_preserves (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t))
      (fun _ _ s h => generator_step_max_transfer C hN exc_101 h_loc_10696 hm s h) p h
  have mem : ∀ {m : F}, m ∈ ({1, t} : Set F) → m = 1 ∨ m = t := fun hm => by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  by_cases hg0 : g = 0
  · subst hg0
    refine ⟨fun x d => by rw [Valuation.map_zero]; exact zero_le', fun e e' he m hm h => ⟨h_loc_10635 (mem hm) he h, 0, ?_, ?_⟩⟩
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
  have h_le_1198 : ∀ δ, g ∈ valuation_monomial_lt_comparison δ ∧ t ∈ valuation_monomial_lt_comparison δ ∧ t⁻¹ ∈ valuation_monomial_lt_comparison δ := fun δ => ⟨((hT δ).2.2 _ hs).1, (hT δ).1, (hT δ).2.1⟩
  have hb : g ∈ base ∧ t ∈ base := ⟨h_loc_1919 _ hs, denominator_mul_height_le_prod⟩
  have diagonal_exponent_le_add_one : ∀ x, valuation_vector_condition C t x → (C.S x).wei_121 g ≤ 1 := fun x hx => by
    have := hle _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have hlg : ∀ x, valuation_vector_condition C t x → eta_100 ((C.S x).wei_121 g) ≤ 0 := fun x hx =>
    real_coordinate_nonpos ((Valuation.ne_zero_iff _).2 hg0) (diagonal_exponent_le_add_one x hx)
  have hmax := derivation_height_gap_bound C core hN k hg0 hD h1 hb h_le_1198 hgl hlg
  have g1 : ∀ (x : {x // valuation_vector_condition C t x}) d, (C.S x.1).w d g ≤ max 1 ((C.S x.1).w d t) ^ k := fun x d =>
    orbit_cover_comparison C k exc_101 hg0 hb h_le_1198 hgl hmax x.2 (diagonal_exponent_le_add_one _ x.2) d
  refine ⟨fun x d => g1 x d, fun e e' he m hm h => ?_⟩
  change (C.S e.1.1).w e.2 m = max 1 ((C.S e.1.1).w e.2 t) at h
  change (C.S e'.1.1).w e'.2 m = max 1 ((C.S e'.1.1).w e'.2 t) ∧ ∃ c : K,
    (C.S e.1.1).w e.2 (g / m ^ k - ι c) < 1 ∧ (C.S e'.1.1).w e'.2 (g / m ^ k - ι c) < 1
  have hm' := mem hm
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, exc_101]
  have h_loc_8028 : ∀ δ, g / m ^ k ∈ valuation_monomial_lt_comparison δ := fun δ => by
    rcases hm' with rfl | rfl
    · rw [one_pow, div_one]; exact ((hT δ).2.2 _ hs).1
    · exact ((hT δ).2.2 _ hs).2
  have st : (C.S e.1.1).w e.2 (g / m ^ k) ≤ 1 := by
    have hw : (C.S e.1.1).w e.2 m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
    rw [map_div₀, Valuation.map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hw))]
    have := g1 e.1 e.2; rwa [← h] at this
  obtain ⟨c, h_le_1258⟩ := (C.S e.1.1).value e.2 _ st
  have hc : ‖c‖ ≤ 1 := by
    refine norm_le_one_of_directional_le_one (C.S e.1.1) (hN _) (d := e.2) ?_
    rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le st h_le_1258.le)
  have res := trans_gen_preserves (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t) ∧
      (C.S e.1).w e.2 (g / m ^ k - ι c) < 1)
    (fun _ _ s ⟨hI, wed_100⟩ => ⟨generator_step_max_transfer C hN exc_101 h_loc_10696 hm' s hI,
      local_to_global_monomial_bound C hN k exc_101 hg0 hb h_le_1198 h_loc_8028 hgl hmax hlast hm' hc s hI wed_100⟩) he ⟨h, h_le_1258⟩
  exact ⟨res.1, c, h_le_1258, res.2⟩
end lie_representation_subquotient

end w_arith.ValueGroupArithmetic.filtration_degree_additivity

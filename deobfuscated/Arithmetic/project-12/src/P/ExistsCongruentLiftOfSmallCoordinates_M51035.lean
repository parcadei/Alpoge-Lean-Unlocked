import P.IntegralFieldRealizationNormOfCoords_M61979

noncomputable section
namespace w_arith.ValueGroupArithmetic.satisfies_lie_constraints
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.ValueGroupArithmetic w_arith.ValueGroupArithmetic.eval_optional_coordinate

def exists_congruent_lift_of_small_coordinates (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)
theorem lift_mul_eq_lift_add (x y : ℝ) (k j : ℤ) : exists_congruent_lift_of_small_coordinates x k * exists_congruent_lift_of_small_coordinates y j = exists_congruent_lift_of_small_coordinates (x + y) (k + j) := by
  unfold exists_congruent_lift_of_small_coordinates; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem lift_mul_inv_and_inv_mul (x : ℝ) (k : ℤ) : (exists_congruent_lift_of_small_coordinates x k)⁻¹ = exists_congruent_lift_of_small_coordinates (-x) (-k) := by
  unfold exists_congruent_lift_of_small_coordinates; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl
theorem log_value_lift (x : ℝ) (k : ℤ) : eta_100 (exists_congruent_lift_of_small_coordinates x k) = x := by simp [eta_100, exists_congruent_lift_of_small_coordinates]
theorem order_lift (x : ℝ) (k : ℤ) : sum_109 (exists_congruent_lift_of_small_coordinates x k) = -k := by simp [sum_109, exists_congruent_lift_of_small_coordinates]
theorem exists_lift_1 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = exists_congruent_lift_of_small_coordinates x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [exists_congruent_lift_of_small_coordinates]⟩
theorem one_eq_lex_origin : (1 : Γ) = exists_congruent_lift_of_small_coordinates 0 0 := rfl
theorem multiplier_one : eta_100 (1 : Γ) = 0 := by rw [one_eq_lex_origin, log_value_lift]
theorem order_one_of_is_big_o : sum_109 (1 : Γ) = 0 := by rw [one_eq_lex_origin, order_lift]; rfl
theorem val_131 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, k, rfl⟩ := exists_lift_1 a ha; obtain ⟨y, j, rfl⟩ := exists_lift_1 b hb
  rw [lift_mul_eq_lift_add, log_value_lift, log_value_lift, log_value_lift]
theorem mul_103 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, k, rfl⟩ := exists_lift_1 a ha; obtain ⟨y, j, rfl⟩ := exists_lift_1 b hb
  rw [lift_mul_eq_lift_add, order_lift, order_lift, order_lift]; ring
theorem val_102 {a : Γ} (ha : a ≠ 0) : eta_100 a⁻¹ = -eta_100 a := by
  obtain ⟨x, k, rfl⟩ := exists_lift_1 a ha; rw [lift_mul_inv_and_inv_mul, log_value_lift, log_value_lift]
theorem sum_104 {a : Γ} (ha : a ≠ 0) : sum_109 a⁻¹ = -sum_109 a := by
  obtain ⟨x, k, rfl⟩ := exists_lift_1 a ha; rw [lift_mul_inv_and_inv_mul, order_lift, order_lift]
theorem matrix_bounds_of_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [multiplier_one]
  | succ n ih => rw [pow_succ, val_131 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem sum_compl_coordinates_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ n ih => rw [pow_succ, mul_103 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem weierstrass_derivation_substitution {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : eta_100 a = eta_100 b) (h2 : sum_109 a = sum_109 b) : a = b :=
  le_antisymm ((weight_le_of_valuation_le ha hb).2 (Or.inr ⟨h1, h2.ge⟩)) ((weight_le_of_valuation_le hb ha).2 (Or.inr ⟨h1.symm, h2.le⟩))
theorem real_coordinate_nonpos {a : Γ} (ha : a ≠ 0) (h : a ≤ 1) : eta_100 a ≤ 0 := by
  rcases (weight_le_of_valuation_le ha one_ne_zero).1 h with h | ⟨h, -⟩
  · rw [multiplier_one] at h; exact h.le
  · rw [multiplier_one] at h; exact h.le
theorem lt_one_of_pow_half {a : Γ} (ha : a ≠ 0) (h : eta_100 a < 0) : a < 1 :=
  lt_of_le_of_ne ((weight_le_of_valuation_le ha one_ne_zero).2 (Or.inl (by rwa [multiplier_one])))
    fun e => by rw [e, multiplier_one] at h; exact lt_irrefl _ h
theorem one_lt_of_log_pos_1 {a : Γ} (ha : a ≠ 0) (h : 0 < eta_100 a) : 1 < a :=
  lt_of_le_of_ne ((weight_le_of_valuation_le one_ne_zero ha).2 (Or.inl (by rwa [multiplier_one])))
    fun e => by rw [← e, multiplier_one] at h; exact lt_irrefl _ h
theorem le_one_of_coordinate_signs {a : Γ} (ha : a ≠ 0) (h1 : eta_100 a ≤ 0) (h2 : 0 ≤ sum_109 a) : a ≤ 1 := by
  refine (weight_le_of_valuation_le ha one_ne_zero).2 ?_
  rcases h1.lt_or_eq with h | h
  · exact Or.inl (by rwa [multiplier_one])
  · exact Or.inr ⟨by rw [h, multiplier_one], by rw [order_one_of_is_big_o]; exact h2⟩
theorem secondary_nonneg_of_le_one {a : Γ} (ha : a ≠ 0) (h0 : eta_100 a = 0) (h : a ≤ 1) : 0 ≤ sum_109 a := by
  rcases (weight_le_of_valuation_le ha one_ne_zero).1 h with h | ⟨-, h⟩
  · rw [multiplier_one, h0] at h; exact absurd h (lt_irrefl _)
  · rwa [order_one_of_is_big_o] at h
theorem one_le_of_order_nonpos {a : Γ} (ha : a ≠ 0) (h0 : eta_100 a = 0) (h : sum_109 a ≤ 0) : 1 ≤ a :=
  (weight_le_of_valuation_le one_ne_zero ha).2 (Or.inr ⟨by rw [multiplier_one, h0], by rwa [order_one_of_is_big_o]⟩)

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem valuation_parameter_eq_one_1 {t : F} {w : Valuation F Γ} (hw : w ∈ ValuationIntegralityCriterion K t) : w t = 1 := by
  simpa using hw.2 Polynomial.X

def exists_scaled_comparison_maps (S : DirectionalValuationData 2 K F D) (g t : F) (k : ℕ) : ℝ := eta_100 (S.wei_121 g) - k * max 0 (eta_100 (S.wei_121 t))
def uniform_pair_independence (S : DirectionalValuationData 2 K F D) (g t : F) (k : ℕ) (d : S.Dir) : ℤ :=
  sum_109 (S.w d g) - k * (if 0 < eta_100 (S.wei_121 t) then sum_109 (S.w d t) else 0)

theorem flat (S : DirectionalValuationData 2 K F D) {t : F} (ht : t ≠ 0) (hns : ¬ (S.wei_121 t = 1 ∧ ∀ c : K, ¬ S.wei_121 (t - ι c) < 1))
    (h0 : eta_100 (S.wei_121 t) = 0) (d : S.Dir) : S.w d t = 1 := by
  have e1 : S.wei_121 t = 1 := weierstrass_derivation_substitution ((Valuation.ne_zero_iff _).2 ht) one_ne_zero (by rw [h0, multiplier_one])
    (by rw [S.sum_compl_eq_zero_1, order_one_of_is_big_o])
  push_neg at hns
  obtain ⟨c, hc⟩ := hns e1
  have hc1 : S.wei_121 (ι c) = 1 := by
    have := S.wei_121.map_sub_eq_of_lt_left (x := t) (y := t - ι c) (by rw [e1]; exact hc)
    rwa [sub_sub_cancel, e1] at this
  have c0 : ι c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
  have exists_normalized_moment_derivative : S.w d (ι c) = 1 := weierstrass_derivation_substitution ((Valuation.ne_zero_iff _).2 c0) one_ne_zero
    (by rw [S.size, hc1, multiplier_one]) (by rw [S.const, order_one_of_is_big_o])
  have := (S.w d).map_add_eq_of_lt_right (x := t - ι c) (y := ι c) (by rw [exists_normalized_moment_derivative]; exact direction_weight_lt_one_1 (S := S) d hc)
  rwa [sub_add_cancel, exists_normalized_moment_derivative] at this

variable {base : Set F} {valuation_monomial_lt_comparison : (F → F) → Set F}

theorem directional_monomial_comparison (C : Complex 2 K F D base valuation_monomial_lt_comparison) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (exc_101 : t ≠ 0)
    (hT : g ∈ valuation_monomial_lt_comparison ((C.S z).δ d) ∧ t ∈ valuation_monomial_lt_comparison ((C.S z).δ d) ∧ t⁻¹ ∈ valuation_monomial_lt_comparison ((C.S z).δ d))
    (exists_chain_preimage : eta_100 ((C.S z).wei_121 t) = 0 → ∀ d, sum_109 ((C.S z).w d t) = 0) :
    ∃ len : ℝ, 0 < len ∧ exists_scaled_comparison_maps (C.S z') g t k = exists_scaled_comparison_maps (C.S z) g t k - len * uniform_pair_independence (C.S z) g t k d := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have exists_unique_adic_variable_lift := (hl t hT.2.1).2.1
  have embed_doubled_index := (hl t⁻¹ hT.2.2).2.2
  simp only [] at eg exists_unique_adic_variable_lift embed_doubled_index
  rw [(C.S z').size, (C.S z).size] at eg exists_unique_adic_variable_lift
  have t0 : ∀ (S : DirectionalValuationData 2 K F D) (d : S.Dir), S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 exc_101
  refine ⟨len, hlen, ?_⟩
  unfold exists_scaled_comparison_maps uniform_pair_independence
  rcases lt_trichotomy (eta_100 ((C.S z).wei_121 t)) 0 with h | h | h
  · have h1 : (C.S z).w d t ≤ 1 := (lt_one_of_pow_half (t0 _ _) (by rw [(C.S z).size]; exact h)).le
    have h2 := real_coordinate_nonpos (t0 _ _) ((hl t hT.2.1).2.2.1 h1)
    rw [(C.S z').size] at h2
    rw [max_eq_left h.le, max_eq_left h2, if_neg (not_lt.2 h.le), eg]; push_cast; ring
  · have h2 : eta_100 ((C.S z').wei_121 t) = 0 := by rw [exists_unique_adic_variable_lift, h, exists_chain_preimage h d]; simp
    rw [h, h2, if_neg (lt_irrefl _), eg]; push_cast;  ring
  · have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (one_lt_of_log_pos_1 (t0 _ _) (by rw [(C.S z).size]; exact h))).le
    have h2 := real_coordinate_nonpos ((Valuation.ne_zero_iff _).2 (inv_ne_zero exc_101)) (embed_doubled_index.1 h1)
    rw [map_inv₀, val_102 (t0 _ _), (C.S z').size] at h2
    rw [max_eq_right h.le, max_eq_right (by linarith), if_pos h, eg, exists_unique_adic_variable_lift]; push_cast; ring

theorem exists_ratio_multiplier_of_domain (C : Complex 2 K F D base valuation_monomial_lt_comparison) {z : C.V} {g t : F} (k : ℕ) (hg0 : g ≠ 0) (exc_101 : t ≠ 0)
    (hmax : ∀ z', exists_scaled_comparison_maps (C.S z') g t k ≤ exists_scaled_comparison_maps (C.S z) g t k)
    (exists_chain_preimage : ∀ z : C.V, ¬ valuation_vector_condition C t z → eta_100 ((C.S z).wei_121 t) = 0 → ∀ d, sum_109 ((C.S z).w d t) = 0)
    (hz : ¬ valuation_vector_condition C t z) (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ valuation_monomial_lt_comparison δ ∧ t ∈ valuation_monomial_lt_comparison δ ∧ t⁻¹ ∈ valuation_monomial_lt_comparison δ)
    (hgl : g ∈ IsFiniteOrbitCover K t k) : ∀ d, uniform_pair_independence (C.S z) g t k d = 0 := by
  have adjoin_image_eq_top_of_base_change : ∀ d, (C.S z).w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hg0
  have first_factor_relation_of_product : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 exc_101
  have nonneg : ∀ d, 0 ≤ uniform_pair_independence (C.S z) g t k d := by
    intro d
    rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨len, hlen, e⟩ := directional_monomial_comparison C he k hg0 exc_101 (hT _) (exists_chain_preimage z hz)
      have := hmax z'
      rw [e] at this
      have : (0 : ℝ) ≤ uniform_pair_independence (C.S z) g t k d := by
        by_contra h; push_neg at h; nlinarith
      exact_mod_cast this
    · have mem_of_compatible_ring_lift := (hR' g (hR g hb.1).1).2.2
      have submodule_estimate_of_analytic_bounds := (hR' t (hR t hb.2).1).2.2
      have mul_vec_mem_ideal_1 := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, sum_104 (first_factor_relation_of_product d)] at mul_vec_mem_ideal_1
      have : sum_109 ((C.S z).w d t) = 0 := by omega
      unfold uniform_pair_independence; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact mem_of_compatible_ring_lift
    · have hP : Place_1 K u := ⟨hu1, hu2⟩
      have invariant_form_functional := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨exists_unique_adic_variable_lift, mem_base_of_mem_dvr_localizations⟩ := hu t (hT _).2.1
      obtain ⟨-, hi1⟩ := hu t⁻¹ (hT _).2.2
      have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
      unfold uniform_pair_independence; rw [eg]
      rcases lt_trichotomy (eta_100 ((C.S z).wei_121 t)) 0 with h | h | h
      · rw [if_neg (not_lt.2 h.le)]
        have := mem_base_of_mem_dvr_localizations (lt_one_of_pow_half (first_factor_relation_of_product d) (by rw [(C.S z).size]; exact h)).le
        rw [max_eq_left this, one_pow] at invariant_form_functional
        simpa using secondary_nonneg_of_le_one (un g hg0) (hu1 g) invariant_form_functional
      · rw [if_neg (by rw [h]; exact lt_irrefl _)]
        have := mem_base_of_mem_dvr_localizations (le_one_of_coordinate_signs (first_factor_relation_of_product d) (by rw [(C.S z).size, h]) (by rw [exists_chain_preimage z hz h d]))
        rw [max_eq_left this, one_pow] at invariant_form_functional
        simpa using secondary_nonneg_of_le_one (un g hg0) (hu1 g) invariant_form_functional
      · rw [if_pos h, exists_unique_adic_variable_lift]
        have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
          rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (one_lt_of_log_pos_1 (first_factor_relation_of_product d) (by rw [(C.S z).size]; exact h))).le
        have := secondary_nonneg_of_le_one (un _ (inv_ne_zero exc_101)) (hu1 _) (hi1 h1)
        rw [map_inv₀, sum_104 (un t exc_101)] at this
        have h_le_2041 : 1 ≤ u t := one_le_of_order_nonpos (un t exc_101) (hu1 t) (by omega)
        rw [max_eq_right h_le_2041] at invariant_form_functional
        rcases (weight_le_of_valuation_le (un g hg0) (pow_ne_zero _ (un t exc_101))).1 invariant_form_functional with h' | ⟨-, h'⟩
        · rw [hu1, matrix_bounds_of_pow (un t exc_101), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rw [sum_compl_coordinates_pow (un t exc_101)] at h'; omega
  have fg := (C.S z).fin g
  have exists_common_period_mod_ideal := (C.S z).fin t
  have fin : (Function.support fun d => uniform_pair_independence (C.S z) g t k d).Finite := by
    refine (fg.union exists_common_period_mod_ideal).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [uniform_pair_independence, h.1, h.2])
  have sum : ∑ᶠ d, uniform_pair_independence (C.S z) g t k d = 0 := by
    unfold uniform_pair_independence
    by_cases h : 0 < eta_100 ((C.S z).wei_121 t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (exists_common_period_mod_ideal.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => sum_109 ((C.S z).w d t)) (k : ℤ), (C.S z).sum g, (C.S z).sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact (C.S z).sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

theorem derivation_height_gap_bound [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base valuation_monomial_lt_comparison) (core : Core C)
    (hN : ∀ x, LocalBasisConditions K (C.S x).wei_121) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (hD : D t ≠ 0) (h1 : (1 : F) ∈ base)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ valuation_monomial_lt_comparison δ ∧ t ∈ valuation_monomial_lt_comparison δ ∧ t⁻¹ ∈ valuation_monomial_lt_comparison δ) (hgl : g ∈ IsFiniteOrbitCover K t k)
    (hle : ∀ x, valuation_vector_condition C t x → eta_100 ((C.S x).wei_121 g) ≤ 0) : ∀ z, exists_scaled_comparison_maps (C.S z) g t k ≤ 0 := by
  have exc_101 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have exists_chain_preimage : ∀ z : C.V, ¬ valuation_vector_condition C t z → eta_100 ((C.S z).wei_121 t) = 0 → ∀ d, sum_109 ((C.S z).w d t) = 0 :=
    fun z hz h0 d => by
      rw [flat (C.S z) exc_101 (fun ⟨a, b⟩ => hz (place_bound_reduction _ (hN z) a b)) h0 d, order_one_of_is_big_o]
  have hV : ∀ x, valuation_vector_condition C t x → exists_scaled_comparison_maps (C.S x) g t k ≤ 0 := fun x hx => by
    unfold exists_scaled_comparison_maps; rw [valuation_parameter_eq_one_1 hx, multiplier_one, max_self, mul_zero, sub_zero]; exact hle x hx
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => exists_scaled_comparison_maps (C.S z) g t k
  suffices exists_scaled_comparison_maps (C.S z) g t k ≤ 0 from fun y => (hz y).trans this
  by_contra hpos
  push_neg at hpos
  obtain ⟨x, hx⟩ := regular_parameter_criterion C core hN h1 hb.2 (fun δ => (hT δ).2.1) hD
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      exists_scaled_comparison_maps (C.S y) g t k = exists_scaled_comparison_maps (C.S z) g t k := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail y y' _ h_loc_7969 ih =>
      obtain ⟨d, d', he⟩ := h_loc_7969
      have ny : ¬ valuation_vector_condition C t y := fun h => by have := hV y h; linarith
      have hmax : ∀ z', exists_scaled_comparison_maps (C.S z') g t k ≤ exists_scaled_comparison_maps (C.S y) g t k := fun z' => ih ▸ hz z'
      obtain ⟨len, -, e⟩ := directional_monomial_comparison C he k hg0 exc_101 (hT _) (exists_chain_preimage y ny)
      rw [e, exists_ratio_multiplier_of_domain C k hg0 exc_101 hmax exists_chain_preimage ny hb hT hgl d, ih]; simp
  have := key x (complex_vertices_connected C _ _)
  have := hV x hx
  linarith

end w_arith.ValueGroupArithmetic.satisfies_lie_constraints

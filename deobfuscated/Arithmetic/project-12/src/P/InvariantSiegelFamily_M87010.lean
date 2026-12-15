import P.ExistsCongruentLiftOfSmallCoordinates_M51035

noncomputable section
namespace w_arith.ValueGroupArithmetic.bounded_integral_lie_matrix_realization
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.ValueGroupArithmetic w_arith.ValueGroupArithmetic.eval_optional_coordinate w_arith.ValueGroupArithmetic.satisfies_lie_constraints

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem ratio_multiplier_mono {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  rcases (weight_le_of_valuation_le ha hb).1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem lt_of_zero_or_log_lt {a b : Γ} (ha : a ≠ 0) (h : b = 0 ∨ eta_100 b < eta_100 a) : b < a := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.2 ha
  · by_cases hb : b = 0
    · rw [hb]; exact zero_lt_iff.2 ha
    exact lt_of_le_of_ne ((weight_le_of_valuation_le hb ha).2 (Or.inl h)) fun e => by rw [e] at h; exact lt_irrefl _ h

theorem prime_quotient_substitution_relations (S : DirectionalValuationData 2 K F D) {g h : F} (hg : g ≠ 0) (hh : S.wei_121 h = 0 ∨ eta_100 (S.wei_121 h) < eta_100 (S.wei_121 g)) :
    S.wei_121 (g + h) = S.wei_121 g ∧ ∀ d, S.w d (g + h) = S.w d g := by
  have l := lt_of_zero_or_log_lt ((Valuation.ne_zero_iff _).2 hg) hh
  exact ⟨S.wei_121.map_add_eq_of_lt_left l, fun d => (S.w d).map_add_eq_of_lt_left (weight_lt_of_index_lt (S := S) d l)⟩

variable {base : Set F} {valuation_monomial_lt_comparison : (F → F) → Set F}

theorem local_polynomial_comparison (C : Complex 2 K F D base valuation_monomial_lt_comparison) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (exc_101 : t ≠ 0)
    (hT : g ∈ valuation_monomial_lt_comparison ((C.S z).δ d) ∧ t ∈ valuation_monomial_lt_comparison ((C.S z).δ d)) (h0 : eta_100 ((C.S z).wei_121 t) = 0) :
    ∃ len : ℝ, 0 < len ∧ exists_scaled_comparison_maps (C.S z') g t k =
      exists_scaled_comparison_maps (C.S z) g t k - len * (sum_109 ((C.S z).w d g) - k * min 0 (sum_109 ((C.S z).w d t)) : ℤ) := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have exists_unique_adic_variable_lift := (hl t hT.2).2.1
  rw [(C.S z').size, (C.S z).size] at eg exists_unique_adic_variable_lift
  refine ⟨len, hlen, ?_⟩
  unfold exists_scaled_comparison_maps
  rw [eg, exists_unique_adic_variable_lift, h0, max_self]
  rcases le_total 0 (sum_109 ((C.S z).w d t)) with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith [show (0 : ℝ) ≤ sum_109 ((C.S z).w d t) by exact_mod_cast h])]
    push_cast; ring
  · rw [min_eq_right h, max_eq_right (by nlinarith [show (sum_109 ((C.S z).w d t) : ℝ) ≤ 0 by exact_mod_cast h])]
    push_cast; ring

theorem local_inverse_comparison (C : Complex 2 K F D base valuation_monomial_lt_comparison) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (exc_101 : t ≠ 0) (denominator_mul_height_le_prod : t ∈ base) (hT : g ∈ valuation_monomial_lt_comparison ((C.S z).δ d) ∧ t ∈ valuation_monomial_lt_comparison ((C.S z).δ d) ∧ t⁻¹ ∈ valuation_monomial_lt_comparison ((C.S z).δ d))
    (exists_chain_preimage : eta_100 ((C.S z).wei_121 t) = 0 → ∀ d, sum_109 ((C.S z).w d t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → exists_scaled_comparison_maps (C.S z') g t k ≤ exists_scaled_comparison_maps (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, Place_1 K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    0 ≤ uniform_pair_independence (C.S z) g t k d := by
  have first_factor_relation_of_product : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 exc_101
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := directional_monomial_comparison C he k hg0 exc_101 hT exists_chain_preimage
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ uniform_pair_independence (C.S z) g t k d := by
      by_contra h; push_neg at h; nlinarith
    exact_mod_cast this
  · have mem_of_compatible_ring_lift := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have submodule_estimate_of_analytic_bounds := (hR' t (hR t denominator_mul_height_le_prod).1).2.2
    have mul_vec_mem_ideal_1 := (hR' t⁻¹ (hR t denominator_mul_height_le_prod).2).2.2
    rw [map_inv₀, sum_104 (first_factor_relation_of_product d)] at mul_vec_mem_ideal_1
    have : sum_109 ((C.S z).w d t) = 0 := by omega
    unfold uniform_pair_independence; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact mem_of_compatible_ring_lift
  · have hP : Place_1 K u := ⟨hu1, hu2⟩
    have invariant_form_functional := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨exists_unique_adic_variable_lift, mem_base_of_mem_dvr_localizations⟩ := hu t hT.2.1
    obtain ⟨-, hi1⟩ := hu t⁻¹ hT.2.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    unfold uniform_pair_independence; rw [eg]
    rcases lt_trichotomy (eta_100 ((C.S z).wei_121 t)) 0 with h | h | h
    · rw [if_neg (not_lt.2 h.le)]
      have := mem_base_of_mem_dvr_localizations (lt_one_of_pow_half (first_factor_relation_of_product d) (by rw [(C.S z).size]; exact h)).le
      rw [max_eq_left this, one_pow] at invariant_form_functional
      simpa using secondary_nonneg_of_le_one (un g hg0) (hu1 g) invariant_form_functional
    · rw [if_neg (by rw [h]; exact lt_irrefl _)]
      have := mem_base_of_mem_dvr_localizations (le_one_of_coordinate_signs (first_factor_relation_of_product d) (by rw [(C.S z).size, h]) (by rw [exists_chain_preimage h d]))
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

theorem directional_monomial_estimate (C : Complex 2 K F D base valuation_monomial_lt_comparison) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (exc_101 : t ≠ 0) (denominator_mul_height_le_prod : t ∈ base) (hT : g ∈ valuation_monomial_lt_comparison ((C.S z).δ d) ∧ t ∈ valuation_monomial_lt_comparison ((C.S z).δ d))
    (h0 : eta_100 ((C.S z).wei_121 t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → exists_scaled_comparison_maps (C.S z') g t k ≤ exists_scaled_comparison_maps (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, Place_1 K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    k * min 0 (sum_109 ((C.S z).w d t)) ≤ sum_109 ((C.S z).w d g) := by
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := local_polynomial_comparison C he k hg0 exc_101 hT h0
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ ((sum_109 ((C.S z).w d g) - k * min 0 (sum_109 ((C.S z).w d t)) : ℤ) : ℝ) := by
      by_contra h; push_neg at h; nlinarith
    have h2 : 0 ≤ sum_109 ((C.S z).w d g) - k * min 0 (sum_109 ((C.S z).w d t)) := by exact_mod_cast this
    omega
  · have mem_of_compatible_ring_lift := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have submodule_estimate_of_analytic_bounds := (hR' t (hR t denominator_mul_height_le_prod).1).2.2
    have : min 0 (sum_109 ((C.S z).w d t)) = 0 := min_eq_left submodule_estimate_of_analytic_bounds
    rw [this, mul_zero]; exact mem_of_compatible_ring_lift
  · have hP : Place_1 K u := ⟨hu1, hu2⟩
    have invariant_form_functional := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨exists_unique_adic_variable_lift, -⟩ := hu t hT.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    rw [eg, exists_unique_adic_variable_lift]
    rcases le_total 0 (sum_109 (u t)) with h | h
    · rw [min_eq_left h, mul_zero]
      rw [max_eq_left (le_one_of_coordinate_signs (un t exc_101) (by rw [hu1]) h), one_pow] at invariant_form_functional
      exact secondary_nonneg_of_le_one (un g hg0) (hu1 g) invariant_form_functional
    · rw [min_eq_right h]
      rw [max_eq_right (one_le_of_order_nonpos (un t exc_101) (hu1 t) h)] at invariant_form_functional
      rcases (weight_le_of_valuation_le (un g hg0) (pow_ne_zero _ (un t exc_101))).1 invariant_form_functional with h' | ⟨-, h'⟩
      · rw [hu1, matrix_bounds_of_pow (un t exc_101), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [sum_compl_coordinates_pow (un t exc_101)] at h'; exact h'

theorem pair_index_eq_zero (S : DirectionalValuationData 2 K F D) {g t : F} (k : ℕ) (nonneg : ∀ d, 0 ≤ uniform_pair_independence S g t k d) : ∀ d, uniform_pair_independence S g t k d = 0 := by
  have fg := S.fin g
  have exists_common_period_mod_ideal := S.fin t
  have fin : (Function.support fun d => uniform_pair_independence S g t k d).Finite := by
    refine (fg.union exists_common_period_mod_ideal).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [uniform_pair_independence, h.1, h.2])
  have sum : ∑ᶠ d, uniform_pair_independence S g t k d = 0 := by
    unfold uniform_pair_independence
    by_cases h : 0 < eta_100 (S.wei_121 t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (exists_common_period_mod_ideal.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => sum_109 (S.w d t)) (k : ℤ), S.sum g, S.sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact S.sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

section pro_100
variable (C : Complex 2 K F D base valuation_monomial_lt_comparison) (LevelCorrespondenceLifting : (F → F) → F) (t : F) (k : ℕ) (θ : ℝ)

def valuation_weight_2 (z : C.V) : ℝ := if LevelCorrespondenceLifting (C.S z).δ0 = 0 then θ else exists_scaled_comparison_maps (C.S z) (LevelCorrespondenceLifting (C.S z).δ0) t k

structure Inv_100 : Prop where
  tm : ∀ δ, LevelCorrespondenceLifting δ ∈ valuation_monomial_lt_comparison δ ∧ t ∈ valuation_monomial_lt_comparison δ ∧ t⁻¹ ∈ valuation_monomial_lt_comparison δ
  weierstrass_invariants_and_torsion_mem : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) → LevelCorrespondenceLifting δ ∈ R
  pl : ∀ (δ : F → F) (u : Valuation F Γ), Place_1 K u → (∀ x, u (δ x) ≤ u x) → u (LevelCorrespondenceLifting δ) ≤ max 1 (u t) ^ k
  cl : ∀ z (d : (C.S z).Dir), (C.S z).wei_121 (LevelCorrespondenceLifting ((C.S z).δ d) - LevelCorrespondenceLifting (C.S z).δ0) = 0 ∨
    eta_100 ((C.S z).wei_121 (LevelCorrespondenceLifting ((C.S z).δ d) - LevelCorrespondenceLifting (C.S z).δ0)) ≤ θ + k * max 0 (eta_100 ((C.S z).wei_121 t))
end pro_100

variable {C : Complex 2 K F D base valuation_monomial_lt_comparison} {LevelCorrespondenceLifting : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem lift_value_eq_base (hF : Inv_100 C LevelCorrespondenceLifting t k θ) {z : C.V} (h0 : LevelCorrespondenceLifting (C.S z).δ0 ≠ 0)
    (hM : θ < exists_scaled_comparison_maps (C.S z) (LevelCorrespondenceLifting (C.S z).δ0) t k) (d : (C.S z).Dir) :
    (C.S z).wei_121 (LevelCorrespondenceLifting ((C.S z).δ d)) = (C.S z).wei_121 (LevelCorrespondenceLifting (C.S z).δ0) ∧
      ∀ d', (C.S z).w d' (LevelCorrespondenceLifting ((C.S z).δ d)) = (C.S z).w d' (LevelCorrespondenceLifting (C.S z).δ0) := by
  have := prime_quotient_substitution_relations (C.S z) h0 (h := LevelCorrespondenceLifting ((C.S z).δ d) - LevelCorrespondenceLifting (C.S z).δ0) (by
    rcases hF.cl z d with h | h
    · exact Or.inl h
    · right; unfold exists_scaled_comparison_maps at hM; linarith)
  rwa [add_sub_cancel] at this

theorem local_weight_le_max (hF : Inv_100 C LevelCorrespondenceLifting t k θ) (z : C.V) (d : (C.S z).Dir) (hd : LevelCorrespondenceLifting ((C.S z).δ d) ≠ 0) :
    exists_scaled_comparison_maps (C.S z) (LevelCorrespondenceLifting ((C.S z).δ d)) t k ≤ max (valuation_weight_2 C LevelCorrespondenceLifting t k θ z) θ := by
  have e : LevelCorrespondenceLifting ((C.S z).δ d) = LevelCorrespondenceLifting (C.S z).δ0 + (LevelCorrespondenceLifting ((C.S z).δ d) - LevelCorrespondenceLifting (C.S z).δ0) := by ring
  have nd : (C.S z).wei_121 (LevelCorrespondenceLifting ((C.S z).δ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 hd
  have exists_ultraproduct_field_maps := (C.S z).wei_121.map_add (LevelCorrespondenceLifting (C.S z).δ0) (LevelCorrespondenceLifting ((C.S z).δ d) - LevelCorrespondenceLifting (C.S z).δ0)
  rw [← e] at exists_ultraproduct_field_maps
  unfold valuation_weight_2 exists_scaled_comparison_maps
  rcases max_cases ((C.S z).wei_121 (LevelCorrespondenceLifting (C.S z).δ0)) ((C.S z).wei_121 (LevelCorrespondenceLifting ((C.S z).δ d) - LevelCorrespondenceLifting (C.S z).δ0)) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm] at exists_ultraproduct_field_maps
    by_cases h0 : LevelCorrespondenceLifting (C.S z).δ0 = 0
    · rw [h0, map_zero] at exists_ultraproduct_field_maps; exact absurd (le_antisymm exists_ultraproduct_field_maps zero_le') nd
    · rw [if_neg h0]
      have := ratio_multiplier_mono nd ((Valuation.ne_zero_iff _).2 h0) exists_ultraproduct_field_maps
      exact le_max_of_le_left (by linarith)
  · rw [hm] at exists_ultraproduct_field_maps
    have eq_zero_of_pairing_vanishes_1 : (C.S z).wei_121 (LevelCorrespondenceLifting ((C.S z).δ d) - LevelCorrespondenceLifting (C.S z).δ0) ≠ 0 := fun e0 => by
      rw [e0] at exists_ultraproduct_field_maps; exact nd (le_antisymm exists_ultraproduct_field_maps zero_le')
    have l1 := ratio_multiplier_mono nd eq_zero_of_pairing_vanishes_1 exists_ultraproduct_field_maps
    rcases hF.cl z d with h | h
    · exact absurd h eq_zero_of_pairing_vanishes_1
    · exact le_max_of_le_right (by linarith)

theorem maximal_weight_estimate (hF : Inv_100 C LevelCorrespondenceLifting t k θ) {z : C.V} (exc_101 : t ≠ 0) (denominator_mul_height_le_prod : t ∈ base)
    (exists_chain_preimage : eta_100 ((C.S z).wei_121 t) = 0 → ∀ d, sum_109 ((C.S z).w d t) = 0)
    (hM : θ < valuation_weight_2 C LevelCorrespondenceLifting t k θ z) (hmax : ∀ z', valuation_weight_2 C LevelCorrespondenceLifting t k θ z' ≤ valuation_weight_2 C LevelCorrespondenceLifting t k θ z) :
    (∀ d, uniform_pair_independence (C.S z) (LevelCorrespondenceLifting (C.S z).δ0) t k d = 0) ∧
      ∀ z' d d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → valuation_weight_2 C LevelCorrespondenceLifting t k θ z' = valuation_weight_2 C LevelCorrespondenceLifting t k θ z := by
  have h0 : LevelCorrespondenceLifting (C.S z).δ0 ≠ 0 := fun h => by unfold valuation_weight_2 at hM; rw [if_pos h] at hM; exact lt_irrefl _ hM
  have leibniz_defect_le_1 : valuation_weight_2 C LevelCorrespondenceLifting t k θ z = exists_scaled_comparison_maps (C.S z) (LevelCorrespondenceLifting (C.S z).δ0) t k := by unfold valuation_weight_2; rw [if_neg h0]
  rw [leibniz_defect_le_1] at hM hmax
  have cd := lift_value_eq_base hF h0 hM
  have nd : ∀ d, LevelCorrespondenceLifting ((C.S z).δ d) ≠ 0 := fun d h => by
    have := (cd d).1; rw [h, map_zero] at this; exact h0 ((Valuation.zero_iff _).1 this.symm)
  have pd : ∀ d, exists_scaled_comparison_maps (C.S z) (LevelCorrespondenceLifting ((C.S z).δ d)) t k = exists_scaled_comparison_maps (C.S z) (LevelCorrespondenceLifting (C.S z).δ0) t k := fun d => by
    unfold exists_scaled_comparison_maps; rw [(cd d).1]
  have nonproportional_of_distinct_unit_residues : ∀ d z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → exists_scaled_comparison_maps (C.S z') (LevelCorrespondenceLifting ((C.S z).δ d)) t k ≤ exists_scaled_comparison_maps (C.S z) (LevelCorrespondenceLifting ((C.S z).δ d)) t k := by
    intro d z' d' he
    have h_loc_8447 : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
    rw [pd d, h_loc_8447]
    refine (local_weight_le_max hF z' d' (h_loc_8447 ▸ nd d)).trans (max_le (hmax z') hM.le)
  have nonneg : ∀ d, 0 ≤ uniform_pair_independence (C.S z) (LevelCorrespondenceLifting (C.S z).δ0) t k d := fun d => by
    have := local_inverse_comparison C d k (nd d) exc_101 denominator_mul_height_le_prod (hF.tm _) exists_chain_preimage (nonproportional_of_distinct_unit_residues d)
      (fun R hR hR' => hF.weierstrass_invariants_and_torsion_mem R hR _ hR') (fun u hu hu' => hF.pl _ u hu hu')
    unfold uniform_pair_independence at this ⊢; rwa [(cd d).2 d] at this
  have zero := pair_index_eq_zero (C.S z) k nonneg
  refine ⟨zero, fun z' d d' he => le_antisymm (leibniz_defect_le_1 ▸ hmax z') ?_⟩
  have h_loc_8447 : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
  obtain ⟨len, -, e⟩ := directional_monomial_comparison C he k (nd d) exc_101 (hF.tm _) exists_chain_preimage
  have h_loc_8439 : uniform_pair_independence (C.S z) (LevelCorrespondenceLifting ((C.S z).δ d)) t k d = 0 := by
    have := zero d; unfold uniform_pair_independence at this ⊢; rwa [(cd d).2 d]
  rw [h_loc_8439, Int.cast_zero, mul_zero, sub_zero, pd d] at e
  have := local_weight_le_max hF z' d' (h_loc_8447 ▸ nd d)
  rw [← h_loc_8447, e] at this
  rw [leibniz_defect_le_1]
  rcases le_max_iff.1 this with h | h
  · exact h
  · exact absurd h (not_le.2 hM)

theorem valuation_weight_threshold_bound (hF : Inv_100 C LevelCorrespondenceLifting t k θ) (exc_101 : t ≠ 0) (denominator_mul_height_le_prod : t ∈ base)
    (exists_chain_preimage : ∀ z : C.V, ¬ valuation_vector_condition C t z → eta_100 ((C.S z).wei_121 t) = 0 → ∀ d, sum_109 ((C.S z).w d t) = 0) {z : C.V}
    (hM : θ < valuation_weight_2 C LevelCorrespondenceLifting t k θ z) (hmax : ∀ z', valuation_weight_2 C LevelCorrespondenceLifting t k θ z' ≤ valuation_weight_2 C LevelCorrespondenceLifting t k θ z) {x0 : C.V} (hx0 : valuation_vector_condition C t x0) :
    ∃ x, valuation_vector_condition C t x ∧ valuation_weight_2 C LevelCorrespondenceLifting t k θ x = valuation_weight_2 C LevelCorrespondenceLifting t k θ z := by
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      (∃ x, valuation_vector_condition C t x ∧ valuation_weight_2 C LevelCorrespondenceLifting t k θ x = valuation_weight_2 C LevelCorrespondenceLifting t k θ z) ∨ valuation_weight_2 C LevelCorrespondenceLifting t k θ y = valuation_weight_2 C LevelCorrespondenceLifting t k θ z := by
    intro y hy
    induction hy with
    | refl => exact Or.inr rfl
    | @tail y y' _ h_loc_7969 ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases wed_100 : valuation_vector_condition C t y
        · exact Or.inl ⟨y, wed_100, h⟩
        · obtain ⟨d, d', he⟩ := h_loc_7969
          right
          have := (maximal_weight_estimate hF exc_101 denominator_mul_height_le_prod (exists_chain_preimage y wed_100) (by rw [h]; exact hM) (fun z' => by rw [h]; exact hmax z')).2 y' d d' he
          rw [this, h]
  rcases key x0 (complex_vertices_connected C _ _) with h | h
  · exact h
  · exact ⟨x0, hx0, h⟩

theorem one_le_valuation_sub_const {t : F} {w : Valuation F Γ} (hw : w ∈ ValuationIntegralityCriterion K t) (c : K) : 1 ≤ w (t - ι c) := by
  have e := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      if_neg one_ne_zero, sub_zero]; exact one_ne_zero
  have := Finset.le_sup (f := fun n => w (ι ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← e] at this
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero,
    map_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  exact this

theorem both (S : DirectionalValuationData 2 K F D) {A B : F} {M : ℝ} (hA : A ≠ 0) (h_mem_1466 : eta_100 (S.wei_121 A) = M) (hM : 0 < M)
    (hB : B = 0 ∨ eta_100 (S.wei_121 B) ≤ M) (hs : S.wei_121 (A + B) ≤ 1) : B ≠ 0 ∧ eta_100 (S.wei_121 B) = M := by
  have n746359 : S.wei_121 A ≠ 0 := (Valuation.ne_zero_iff _).2 hA
  by_contra hc
  have lt : S.wei_121 B = 0 ∨ eta_100 (S.wei_121 B) < eta_100 (S.wei_121 A) := by
    by_cases exi_122 : B = 0
    · exact Or.inl (by rw [exi_122, map_zero])
    · right; rcases hB with h | h
      · exact absurd h exi_122
      · rw [h_mem_1466]; exact lt_of_le_of_ne h fun e => hc ⟨exi_122, e⟩
  have := (prime_quotient_substitution_relations S hA lt).1
  rw [this] at hs
  have := real_coordinate_nonpos n746359 hs
  linarith

theorem siegel_family_bound {h_arg_8428 : (F → F) → F} (hF : Inv_100 C LevelCorrespondenceLifting t 3 θ) (hF' : Inv_100 C h_arg_8428 t 3 θ) (hθ : θ < 0) (exc_101 : t ≠ 0)
    (denominator_mul_height_le_prod : t ∈ base) {x : C.V} (hx : valuation_vector_condition C t x) {M : ℝ} (hM : 0 < M)
    (hY : ∀ z, valuation_weight_2 C LevelCorrespondenceLifting t 3 θ z ≤ M) (hY' : ∀ z, valuation_weight_2 C h_arg_8428 t 3 θ z ≤ M)
    (hat : valuation_weight_2 C LevelCorrespondenceLifting t 3 θ x = M ∨ valuation_weight_2 C h_arg_8428 t 3 θ x = M)
    (hs : (C.S x).wei_121 (t ^ 7 * LevelCorrespondenceLifting (C.S x).δ0 + h_arg_8428 (C.S x).δ0) ≤ 1) : False := by
  set S := C.S x with hS
  have t1 : S.wei_121 t = 1 := valuation_parameter_eq_one_1 hx
  have analytic_at_of_local_condition : eta_100 (S.wei_121 t) = 0 := by rw [t1, multiplier_one]
  have first_factor_relation_of_product : ∀ d, S.w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 exc_101
  have h_loc_19929 : ∀ g : F, exists_scaled_comparison_maps S g t 3 = eta_100 (S.wei_121 g) := fun g => by unfold exists_scaled_comparison_maps; rw [analytic_at_of_local_condition, max_self, mul_zero, sub_zero]
  have even_coordinate_form : ∀ (G : (F → F) → F), G S.δ0 ≠ 0 → valuation_weight_2 C G t 3 θ x = eta_100 (S.wei_121 (G S.δ0)) := fun G h => by
    unfold valuation_weight_2; rw [if_neg h, h_loc_19929]
  have pair_eq_code_of_equality : ∀ (G : (F → F) → F), G S.δ0 = 0 ∨ eta_100 (S.wei_121 (G S.δ0)) ≤ valuation_weight_2 C G t 3 θ x := fun G => by
    by_cases h : G S.δ0 = 0
    · exact Or.inl h
    · exact Or.inr (even_coordinate_form G h).ge
  have prime_condition_of_torsion_uniformization : ∀ g : F, S.wei_121 (t ^ 7 * g) = S.wei_121 g := fun g => by rw [map_mul, map_pow, t1, one_pow, one_mul]
  obtain ⟨pol_105, PairedArithmeticSchemes, h_arg_6115, h_arg_9392⟩ : LevelCorrespondenceLifting S.δ0 ≠ 0 ∧ eta_100 (S.wei_121 (LevelCorrespondenceLifting S.δ0)) = M ∧ h_arg_8428 S.δ0 ≠ 0 ∧ eta_100 (S.wei_121 (h_arg_8428 S.δ0)) = M := by
    rcases hat with h | h
    · have h0 : LevelCorrespondenceLifting S.δ0 ≠ 0 := fun e => by unfold valuation_weight_2 at h; rw [if_pos e] at h; linarith
      have hm : eta_100 (S.wei_121 (LevelCorrespondenceLifting S.δ0)) = M := by rw [← even_coordinate_form _ h0]; exact h
      have := both S (A := t ^ 7 * LevelCorrespondenceLifting S.δ0) (B := h_arg_8428 S.δ0) (mul_ne_zero (pow_ne_zero _ exc_101) h0) (by rw [prime_condition_of_torsion_uniformization, hm]) hM
        (by rcases pair_eq_code_of_equality h_arg_8428 with e | e; exact Or.inl e; exact Or.inr (e.trans (hY' x))) hs
      exact ⟨h0, hm, this⟩
    · have h0 : h_arg_8428 S.δ0 ≠ 0 := fun e => by unfold valuation_weight_2 at h; rw [if_pos e] at h; linarith
      have hm : eta_100 (S.wei_121 (h_arg_8428 S.δ0)) = M := by rw [← even_coordinate_form _ h0]; exact h
      have := both S (A := h_arg_8428 S.δ0) (B := t ^ 7 * LevelCorrespondenceLifting S.δ0) h0 hm hM
        (by rcases pair_eq_code_of_equality LevelCorrespondenceLifting with e | e
            · exact Or.inl (by rw [e, mul_zero])
            · exact Or.inr (by rw [prime_condition_of_torsion_uniformization]; exact e.trans (hY x))) (by rwa [add_comm])
      have pol_105 : LevelCorrespondenceLifting S.δ0 ≠ 0 := fun e => this.1 (by rw [e, mul_zero])
      exact ⟨pol_105, by rw [← prime_condition_of_torsion_uniformization]; exact this.2, h0, hm⟩
  have exists_bounded_normalizing_exponent : ∀ (G : (F → F) → F), Inv_100 C G t 3 θ → G S.δ0 ≠ 0 → eta_100 (S.wei_121 (G S.δ0)) = M →
      (∀ z, valuation_weight_2 C G t 3 θ z ≤ M) → ∀ d, 3 * min 0 (sum_109 (S.w d t)) ≤ sum_109 (S.w d (G S.δ0)) := by
    intro G hG symmetric_shear_conjugation polynomial_size_bound_5 h_loc_3028 d
    have hM' : θ < exists_scaled_comparison_maps S (G S.δ0) t 3 := by rw [h_loc_19929, polynomial_size_bound_5]; linarith
    have cd := lift_value_eq_base hG symmetric_shear_conjugation hM'
    have nd : G (S.δ d) ≠ 0 := fun h => by
      have := (cd d).1; rw [h, map_zero] at this; exact symmetric_shear_conjugation ((Valuation.zero_iff _).1 this.symm)
    have := directional_monomial_estimate C d 3 nd exc_101 denominator_mul_height_le_prod ⟨(hG.tm _).1, (hG.tm _).2.1⟩ analytic_at_of_local_condition (fun z' d' he => by
        have h_loc_8447 : S.δ d = (C.S z').δ d' := (C.edge _ _ he).1
        rw [h_loc_8447]
        refine (local_weight_le_max hG z' d' (h_loc_8447 ▸ nd)).trans (max_le (h_loc_3028 z') ?_) |>.trans (le_of_eq ?_)
        · linarith
        · rw [← h_loc_8447, h_loc_19929, (cd d).1, polynomial_size_bound_5])
      (fun R hR hR' => hG.weierstrass_invariants_and_torsion_mem R hR _ hR') (fun u hu hu' => hG.pl _ u hu hu')
    rwa [(cd d).2 d] at this
  have h_loc_11384 := exists_bounded_normalizing_exponent LevelCorrespondenceLifting hF pol_105 PairedArithmeticSchemes hY
  have h_loc_2206 := exists_bounded_normalizing_exponent h_arg_8428 hF' h_arg_6115 h_arg_9392 hY'
  have exists_scalar_transform_of_homogeneous : ∀ d, sum_109 (S.w d (h_arg_8428 S.δ0)) = 7 * sum_109 (S.w d t) + sum_109 (S.w d (LevelCorrespondenceLifting S.δ0)) := by
    intro d
    have a0 : S.w d (t ^ 7 * LevelCorrespondenceLifting S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero (pow_ne_zero _ exc_101) pol_105)
    have exi_122 : S.w d (h_arg_8428 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 h_arg_6115
    have extend_integer_vector : sum_109 (S.w d (t ^ 7 * LevelCorrespondenceLifting S.δ0)) = 7 * sum_109 (S.w d t) + sum_109 (S.w d (LevelCorrespondenceLifting S.δ0)) := by
      rw [map_mul, map_pow, mul_103 (pow_ne_zero _ (first_factor_relation_of_product d)) ((Valuation.ne_zero_iff _).2 pol_105), sum_compl_coordinates_pow (first_factor_relation_of_product d)]; push_cast; ring
    rw [← extend_integer_vector]
    by_contra eva_108
    have la : eta_100 (S.w d (t ^ 7 * LevelCorrespondenceLifting S.δ0)) = M := by rw [S.size, prime_condition_of_torsion_uniformization, PairedArithmeticSchemes]
    have lb : eta_100 (S.w d (h_arg_8428 S.δ0)) = M := by rw [S.size, h_arg_9392]
    have module_condition_of_valuation_and_aut : eta_100 (S.w d (t ^ 7 * LevelCorrespondenceLifting S.δ0 + h_arg_8428 S.δ0)) ≤ 0 := by
      rw [S.size]
      by_cases z0 : t ^ 7 * LevelCorrespondenceLifting S.δ0 + h_arg_8428 S.δ0 = 0
      · rw [z0, map_zero]; simp [eta_100]
      · exact real_coordinate_nonpos ((Valuation.ne_zero_iff _).2 z0) hs
    rcases lt_or_gt_of_ne (show S.w d (t ^ 7 * LevelCorrespondenceLifting S.δ0) ≠ S.w d (h_arg_8428 S.δ0) from fun e => eva_108 (by rw [e])) with h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, lb] at module_condition_of_valuation_and_aut; linarith
    · rw [(S.w d).map_add_eq_of_lt_left h, la] at module_condition_of_valuation_and_aut; linarith
  have some : ∃ d, sum_109 (S.w d t) ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨c, hc⟩ := S.regular t fun d => le_one_of_coordinate_signs (first_factor_relation_of_product d) (by rw [S.size, analytic_at_of_local_condition]) (by rw [h d])
    exact not_lt.2 (one_le_valuation_sub_const hx c) hc
  have nonneg : ∀ d, 0 ≤ sum_109 (S.w d (h_arg_8428 S.δ0)) - 5 * sum_109 (S.w d t) := fun d => by
    have := h_loc_11384 d; have := h_loc_2206 d; have := exists_scalar_transform_of_homogeneous d
    rcases le_total 0 (sum_109 (S.w d t)) with h | h
    · rw [min_eq_left h] at *; omega
    · rw [min_eq_right h] at *; omega
  have valuation_cutoff_1 := S.fin (h_arg_8428 S.δ0)
  have exists_common_period_mod_ideal := S.fin t
  have fin : (Function.support fun d => sum_109 (S.w d (h_arg_8428 S.δ0)) - 5 * sum_109 (S.w d t)).Finite := by
    refine (valuation_cutoff_1.union exists_common_period_mod_ideal).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [h.1, h.2])
  have sum : ∑ᶠ d, (sum_109 (S.w d (h_arg_8428 S.δ0)) - 5 * sum_109 (S.w d t)) = 0 := by
    rw [finsum_sub_distrib valuation_cutoff_1 (exists_common_period_mod_ideal.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
      ← mul_finsum (fun d => sum_109 (S.w d t)) (5 : ℤ), S.sum, S.sum]; simp
  obtain ⟨d, hd⟩ := some
  have := single_le_finsum d fin nonneg
  rw [sum] at this
  have := h_loc_11384 d; have := h_loc_2206 d; have := exists_scalar_transform_of_homogeneous d
  rcases le_total 0 (sum_109 (S.w d t)) with h | h
  · rw [min_eq_left h] at *; omega
  · rw [min_eq_right h] at *; omega

theorem invariant_siegel_family_comparison {h_arg_8428 : (F → F) → F} (hF : Inv_100 C LevelCorrespondenceLifting t 3 θ) (hF' : Inv_100 C h_arg_8428 t 3 θ) (hθ : θ < 0) (exc_101 : t ≠ 0)
    (denominator_mul_height_le_prod : t ∈ base) (exists_chain_preimage : ∀ z : C.V, ¬ valuation_vector_condition C t z → eta_100 ((C.S z).wei_121 t) = 0 → ∀ d, sum_109 ((C.S z).w d t) = 0)
    {x0 : C.V} (hx0 : valuation_vector_condition C t x0)
    (hs : ∀ x, valuation_vector_condition C t x → (C.S x).wei_121 (t ^ 7 * LevelCorrespondenceLifting (C.S x).δ0 + h_arg_8428 (C.S x).δ0) ≤ 1) :
    ∀ z, valuation_weight_2 C LevelCorrespondenceLifting t 3 θ z ≤ 0 ∧ valuation_weight_2 C h_arg_8428 t 3 θ z ≤ 0 := by
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => max (valuation_weight_2 C LevelCorrespondenceLifting t 3 θ z) (valuation_weight_2 C h_arg_8428 t 3 θ z)
  have hY : ∀ z', valuation_weight_2 C LevelCorrespondenceLifting t 3 θ z' ≤ max (valuation_weight_2 C LevelCorrespondenceLifting t 3 θ z) (valuation_weight_2 C h_arg_8428 t 3 θ z) :=
    fun z' => (le_max_left _ _).trans (hz z')
  have hY' : ∀ z', valuation_weight_2 C h_arg_8428 t 3 θ z' ≤ max (valuation_weight_2 C LevelCorrespondenceLifting t 3 θ z) (valuation_weight_2 C h_arg_8428 t 3 θ z) :=
    fun z' => (le_max_right _ _).trans (hz z')
  suffices h : max (valuation_weight_2 C LevelCorrespondenceLifting t 3 θ z) (valuation_weight_2 C h_arg_8428 t 3 θ z) ≤ 0 from fun z' => ⟨(hY z').trans h, (hY' z').trans h⟩
  by_contra hM
  push_neg at hM
  rcases max_choice (valuation_weight_2 C LevelCorrespondenceLifting t 3 θ z) (valuation_weight_2 C h_arg_8428 t 3 θ z) with e | e
  · obtain ⟨x, hx, hxe⟩ := valuation_weight_threshold_bound hF exc_101 denominator_mul_height_le_prod exists_chain_preimage (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY z') hx0
    exact siegel_family_bound hF hF' hθ exc_101 denominator_mul_height_le_prod hx hM hY hY' (Or.inl (by rw [hxe, e])) (hs x hx)
  · obtain ⟨x, hx, hxe⟩ := valuation_weight_threshold_bound hF' exc_101 denominator_mul_height_le_prod exists_chain_preimage (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY' z') hx0
    exact siegel_family_bound hF hF' hθ exc_101 denominator_mul_height_le_prod hx hM hY hY' (Or.inr (by rw [hxe, e])) (hs x hx)

theorem conv {w : Valuation F Γ} {g t : F} {k : ℕ} (hg : g ≠ 0) (ht : t ≠ 0) (finite_dimensional_algebra_continuity : eta_100 (w g) = 0) (weight_lt_of_forall_direction_lt : eta_100 (w t) = 0)
    (ho : k * min 0 (sum_109 (w t)) ≤ sum_109 (w g)) : w g ≤ max 1 (w t) ^ k := by
  have adjoin_image_eq_top_of_base_change : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have first_factor_relation_of_product : w t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total 0 (sum_109 (w t)) with h | h
  · rw [min_eq_left h, mul_zero] at ho
    rw [max_eq_left (le_one_of_coordinate_signs first_factor_relation_of_product weight_lt_of_forall_direction_lt.le h), one_pow]
    exact le_one_of_coordinate_signs adjoin_image_eq_top_of_base_change finite_dimensional_algebra_continuity.le ho
  · rw [min_eq_right h] at ho
    rw [max_eq_right (one_le_of_order_nonpos first_factor_relation_of_product weight_lt_of_forall_direction_lt h)]
    refine (weight_le_of_valuation_le adjoin_image_eq_top_of_base_change (pow_ne_zero _ first_factor_relation_of_product)).2 (Or.inr ⟨by rw [matrix_bounds_of_pow first_factor_relation_of_product, weight_lt_of_forall_direction_lt, finite_dimensional_algebra_continuity, mul_zero], ?_⟩)
    rw [sum_compl_coordinates_pow first_factor_relation_of_product]; exact ho

theorem directional_lift_le_max (hF : Inv_100 C LevelCorrespondenceLifting t k θ) (hθ : θ < 0) (exc_101 : t ≠ 0) (denominator_mul_height_le_prod : t ∈ base) (hb : ∀ z, valuation_weight_2 C LevelCorrespondenceLifting t k θ z ≤ 0)
    {x : C.V} (hx : valuation_vector_condition C t x) (d : (C.S x).Dir) :
    (C.S x).w d (LevelCorrespondenceLifting (C.S x).δ0) ≤ max 1 ((C.S x).w d t) ^ k := by
  have t1 : (C.S x).wei_121 t = 1 := valuation_parameter_eq_one_1 hx
  have analytic_at_of_local_condition : eta_100 ((C.S x).wei_121 t) = 0 := by rw [t1, multiplier_one]
  have h_loc_19929 : ∀ g : F, exists_scaled_comparison_maps (C.S x) g t k = eta_100 ((C.S x).wei_121 g) := fun g => by unfold exists_scaled_comparison_maps; rw [analytic_at_of_local_condition, max_self, mul_zero, sub_zero]
  by_cases symmetric_shear_conjugation : LevelCorrespondenceLifting (C.S x).δ0 = 0
  · rw [symmetric_shear_conjugation, map_zero]; exact zero_le'
  have hl : eta_100 ((C.S x).wei_121 (LevelCorrespondenceLifting (C.S x).δ0)) ≤ 0 := by
    have := hb x; unfold valuation_weight_2 at this; rw [if_neg symmetric_shear_conjugation, h_loc_19929] at this; exact this
  rcases hl.lt_or_eq with h | h
  · exact (direction_weight_lt_one_1 (S := C.S x) d (lt_one_of_pow_half ((Valuation.ne_zero_iff _).2 symmetric_shear_conjugation) h)).le.trans
      (one_le_pow₀ (le_max_left _ _))
  · have hM' : θ < exists_scaled_comparison_maps (C.S x) (LevelCorrespondenceLifting (C.S x).δ0) t k := by rw [h_loc_19929, h]; exact hθ
    have cd := lift_value_eq_base hF symmetric_shear_conjugation hM'
    have nd : LevelCorrespondenceLifting ((C.S x).δ d) ≠ 0 := fun e => by
      have := (cd d).1; rw [e, map_zero] at this; exact symmetric_shear_conjugation    ((Valuation.zero_iff _).1 this.symm)
    have := directional_monomial_estimate C d k nd exc_101 denominator_mul_height_le_prod ⟨(hF.tm _).1, (hF.tm  _).2.1⟩ analytic_at_of_local_condition (fun z' d' he => by
        have h_loc_8447 : (C.S x).δ d = (C.S z').δ d' := (C.edge _    _ he).1
        rw [h_loc_8447]
        refine (local_weight_le_max hF z' d' (h_loc_8447 ▸ nd)).trans (max_le     (hb z') hθ.le) |>.trans (le_of_eq ?_)
        rw [← h_loc_8447, h_loc_19929, (cd d).1, h])
      (fun R hR hR' => hF.weierstrass_invariants_and_torsion_mem R hR _ hR') (fun u hu hu' =>     hF.pl _ u hu hu')
    rw [(cd d).2 d] at this
    exact conv symmetric_shear_conjugation exc_101 (by rw [(C.S x).size, h]) (by rw [(C.S x).size, analytic_at_of_local_condition]) this

end w_arith.ValueGroupArithmetic.bounded_integral_lie_matrix_realization

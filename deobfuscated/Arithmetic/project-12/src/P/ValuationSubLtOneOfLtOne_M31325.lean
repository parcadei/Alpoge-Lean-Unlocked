import P.PolynomialParameterBoundOfPowLe_M84131
import P.InvariantSiegelFamily_M87010

noncomputable section
namespace w_arith.ValueGroupArithmetic.AdmissibleHeightParameters
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.ValueGroupArithmetic w_arith.ValueGroupArithmetic.eval_optional_coordinate w_arith.ValueGroupArithmetic.satisfies_lie_constraints w_arith.ValueGroupArithmetic.filtration_degree_additivity w_arith.ValueGroupArithmetic.bounded_integral_lie_matrix_realization

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {valuation_monomial_lt_comparison : (F → F) → Set F}
  {C : Complex 2 K F D base valuation_monomial_lt_comparison} {LevelCorrespondenceLifting : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem directional_max_norm_estimate (hN : ∀ x, LocalBasisConditions K (C.S x).wei_121) (hF : Inv_100 C LevelCorrespondenceLifting t k θ) (hθ : θ < 0) (exc_101 : t ≠ 0)
    {m : F} (hm : m = 1 ∨ m = t) {z : C.V} {d : (C.S z).Dir}
    (hI : (C.S z).w d m = max 1 ((C.S z).w d t)) (hz : ¬ valuation_vector_condition C t z ∨ eta_100 ((C.S z).wei_121 t) = 0) (d' : (C.S z).Dir) :
    (C.S z).wei_121 ((LevelCorrespondenceLifting ((C.S z).δ d') - LevelCorrespondenceLifting (C.S z).δ0) / m ^ k) < 1 := by
  by_cases h0 : LevelCorrespondenceLifting ((C.S z).δ d') - LevelCorrespondenceLifting (C.S z).δ0 = 0
  · rw [h0, zero_div, map_zero]; exact zero_lt_one
  have cl := hF.cl z d'
  rcases cl with c | c
  · exact absurd ((Valuation.zero_iff _).1 c) h0
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, exc_101]
  have n := (Valuation.ne_zero_iff (C.S z).wei_121).2 (div_ne_zero h0 (pow_ne_zero k m0))
  refine lt_one_of_pow_half n ?_
  rcases hz with hz | hz
  · rw [(affine_chart_of_stalk_condition C hN k exc_101 h0 hm hz hI).1]; unfold exists_scaled_comparison_maps; linarith
  · have first_factor_relation_of_product : (C.S z).wei_121 t ≠ 0 := (Valuation.ne_zero_iff _).2 exc_101
    have lm : eta_100 ((C.S z).wei_121 m) = 0 := by
      rcases hm with rfl | rfl
      · rw [map_one, multiplier_one]
      · exact hz
    rw [normalized_weight_difference k ((Valuation.ne_zero_iff _).2 h0) ((Valuation.ne_zero_iff _).2 m0)]
    rw [hz, max_self, mul_zero, add_zero] at c
    rw [lm, mul_zero, sub_zero]; linarith

theorem valuation_sub_lt_one_of_lt_one_1 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a - b) < 1 :=
  lt_of_le_of_lt (w.map_sub a b) (max_lt ha hb)
theorem valuation_add_lt_one {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a + b) < 1 :=
  lt_of_le_of_lt (w.map_add a b) (max_lt ha hb)

theorem valuation_weight_bound_of_lifting (hN : ∀ x, LocalBasisConditions K (C.S x).wei_121) (hF : Inv_100 C LevelCorrespondenceLifting t k θ) (hθ : θ < 0) (exc_101 : t ≠ 0) (denominator_mul_height_le_prod : t ∈ base)
    {m : F} (hm : m = 1 ∨ m = t) (h_loc_8028 : ∀ δ, LevelCorrespondenceLifting δ / m ^ k ∈ valuation_monomial_lt_comparison δ) (hb : ∀ z, valuation_weight_2 C LevelCorrespondenceLifting t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ valuation_monomial_lt_comparison ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : SiegelGeneratorStep C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (wed_100 : (C.S e1.1).w e1.2 (LevelCorrespondenceLifting ((C.S e1.1).δ e1.2) / m ^ k - ι c) < 1) :
    (C.S e2.1).w e2.2 (LevelCorrespondenceLifting ((C.S e2.1).δ e2.2) / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    have h_loc_8447 : (C.S e1.1).δ e1.2 = (C.S e2.1).δ e2.2 := (C.edge _ _ he).1
    rw [← h_loc_8447]
    refine hlast _ _ he _ (h_loc_8028 _) c ?_ wed_100
    rw [show LevelCorrespondenceLifting ((C.S e1.1).δ e1.2) / m ^ k = (LevelCorrespondenceLifting ((C.S e1.1).δ e1.2) / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le wed_100.le (pol_103 _ (hN _) hc _))
  | @mul_eq_map_inv_of_inv_eq z d d' hz =>
    dsimp only at hI wed_100 ⊢
    have small : ∀ d1 d2, (C.S z).w d2 ((LevelCorrespondenceLifting ((C.S z).δ d1) - LevelCorrespondenceLifting (C.S z).δ0) / m ^ k) < 1 := fun d1 d2 =>
      direction_weight_lt_one_1 (S := C.S z) d2 (directional_max_norm_estimate hN hF hθ exc_101 hm hI (Or.inl hz) d1)
    have h_loc_3709 : (C.S z).w d (LevelCorrespondenceLifting (C.S z).δ0 / m ^ k - ι c) < 1 := by
      rw [show LevelCorrespondenceLifting (C.S z).δ0 / m ^ k - ι c = (LevelCorrespondenceLifting ((C.S z).δ d) / m ^ k - ι c) -
        (LevelCorrespondenceLifting ((C.S z).δ d) - LevelCorrespondenceLifting (C.S z).δ0) / m ^ k by ring]
      exact valuation_sub_lt_one_of_lt_one_1 wed_100 (small d d)
    have key : ∀ d2, (C.S z).w d2 (LevelCorrespondenceLifting (C.S z).δ0 / m ^ k - ι c) < 1 := by
      by_cases symmetric_shear_conjugation : LevelCorrespondenceLifting (C.S z).δ0 = 0
      · rw [symmetric_shear_conjugation, zero_div, zero_sub, Valuation.map_neg] at h_loc_3709
        intro d2; rw [symmetric_shear_conjugation, zero_div, zero_sub, Valuation.map_neg]; exact valuation_lt_one_transfer _ h_loc_3709 d2
      have sh := affine_chart_of_stalk_condition C hN k exc_101 symmetric_shear_conjugation hm hz hI
      have hp : exists_scaled_comparison_maps (C.S z) (LevelCorrespondenceLifting (C.S z).δ0) t k ≤ 0 := by
        have := hb z; unfold valuation_weight_2 at this; rwa [if_neg symmetric_shear_conjugation] at this
      have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, exc_101]
      have padic_valuation_scale : ∀ (v : Valuation F Γ), v (LevelCorrespondenceLifting (C.S z).δ0 / m ^ k) ≠ 0 := fun v =>
        (Valuation.ne_zero_iff _).2 (div_ne_zero symmetric_shear_conjugation (pow_ne_zero _ m0))
      rcases hp.lt_or_eq with hp | hp
      · have bracket_quadratic_form_le : (C.S z).wei_121 (LevelCorrespondenceLifting (C.S z).δ0 / m ^ k) < 1 := lt_one_of_pow_half (padic_valuation_scale _) (by rw [sh.1]; exact hp)
        have cd : (C.S z).w d (ι c) < 1 := by
          rw [show ι c = LevelCorrespondenceLifting (C.S z).δ0 / m ^ k - (LevelCorrespondenceLifting (C.S z).δ0 / m ^ k - ι c) by ring]
          exact valuation_sub_lt_one_of_lt_one_1 (direction_weight_lt_one_1 (S := C.S z) d bracket_quadratic_form_le) h_loc_3709
        exact fun d2 => valuation_sub_lt_one_of_lt_one_1 (direction_weight_lt_one_1 (S := C.S z) d2 bracket_quadratic_form_le) (valuation_lt_one_transfer _ cd d2)
      · have hns : ¬ ((C.S z).wei_121 t = 1 ∧ ∀ c : K, ¬ (C.S z).wei_121 (t - ι c) < 1) := fun ⟨a, b⟩ =>
          hz (place_bound_reduction _ (hN z) a b)
        have exists_chain_preimage : eta_100 ((C.S z).wei_121 t) = 0 → ∀ d, sum_109 ((C.S z).w d t) = 0 := fun h0 d => by
          rw [flat (C.S z) exc_101 hns h0 d, order_one_of_is_big_o]
        have finite_of_separating_valuations : valuation_weight_2 C LevelCorrespondenceLifting t k θ z = 0 := by unfold valuation_weight_2; rw [if_neg symmetric_shear_conjugation, hp]
        have zero := (maximal_weight_estimate hF exc_101 denominator_mul_height_le_prod exists_chain_preimage (by rw [finite_of_separating_valuations]; exact hθ) (fun z' => by rw [finite_of_separating_valuations]; exact hb z')).1
        obtain ⟨c', hc'⟩ := (C.S z).regular (LevelCorrespondenceLifting (C.S z).δ0 / m ^ k) fun d'' =>
          le_one_of_coordinate_signs (padic_valuation_scale _) (by rw [(C.S z).size, sh.1, hp]) (by rw [sh.2 d'', zero d''])
        have cd : (C.S z).w d (ι c' - ι c) < 1 := by
          rw [show ι c' - ι c = (LevelCorrespondenceLifting (C.S z).δ0 / m ^ k - ι c) - (LevelCorrespondenceLifting (C.S z).δ0 / m ^ k - ι c') by ring]
          exact valuation_sub_lt_one_of_lt_one_1 h_loc_3709 (direction_weight_lt_one_1 (S := C.S z) d hc')
        rw [← map_sub] at cd
        intro d2
        rw [show LevelCorrespondenceLifting (C.S z).δ0 / m ^ k - ι c = (LevelCorrespondenceLifting (C.S z).δ0 / m ^ k - ι c') + ι (c' - c) by rw [map_sub]; ring]
        exact valuation_add_lt_one (direction_weight_lt_one_1 (S := C.S z) d2 hc') (valuation_lt_one_transfer _ cd d2)
    rw [show LevelCorrespondenceLifting ((C.S z).δ d') / m ^ k - ι c = (LevelCorrespondenceLifting (C.S z).δ0 / m ^ k - ι c) +
      (LevelCorrespondenceLifting ((C.S z).δ d') - LevelCorrespondenceLifting (C.S z).δ0) / m ^ k by ring]
    exact valuation_add_lt_one (key d') (small d' d')

theorem negative_parameter_weight_bound (hN : ∀ x, LocalBasisConditions K (C.S x).wei_121) (hc : ∀ x, LevelSeven_1.direction_set_condition_1 (C.S x) ∅)
    (hcov : ∀ w ∈ ValuationIntegralityCriterion K t, ∃ x, (C.S x).wei_121.IsEquiv w) (x0 : {x // valuation_vector_condition C t x})
    (hF : Inv_100 C LevelCorrespondenceLifting t k θ) (hθ : θ < 0) (exc_101 : t ≠ 0) (denominator_mul_height_le_prod : t ∈ base)
    (pol_110 : ∀ δ, LevelCorrespondenceLifting δ / 1 ^ k ∈ valuation_monomial_lt_comparison δ) (h_loc_10696 : ∀ δ, LevelCorrespondenceLifting δ / t ^ k ∈ valuation_monomial_lt_comparison δ) (hb : ∀ z, valuation_weight_2 C LevelCorrespondenceLifting t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ valuation_monomial_lt_comparison ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (eval_optional_coordinate.valuation_comparison_of_linear_forms hc hcov x0).Num_100 k fun x => LevelCorrespondenceLifting (C.S x.1).δ0 := by
  refine ⟨fun x d => directional_lift_le_max hF hθ exc_101 denominator_mul_height_le_prod hb x.2 d, fun e e' he m hm hI => ?_⟩
  have hm' : m = 1 ∨ m = t := by simpa using hm
  have h_loc_8028 : ∀ δ, LevelCorrespondenceLifting δ / m ^ k ∈ valuation_monomial_lt_comparison δ := by rcases hm' with rfl | rfl; exacts [pol_110, h_loc_10696]
  have h_loc_10516 : ∀ δ, t ∈ valuation_monomial_lt_comparison δ ∧ t⁻¹ ∈ valuation_monomial_lt_comparison δ := fun δ => ⟨(hF.tm δ).2.1, (hF.tm δ).2.2⟩
  obtain ⟨x, d⟩ := e
  obtain ⟨x', d'⟩ := e'
  change (C.S x.1).w d m = max 1 ((C.S x.1).w d t) at hI
  change Relation.TransGen (SiegelGeneratorStep C t) ⟨x.1, d⟩ ⟨x'.1, d'⟩ at he
  change (C.S x'.1).w d' m = max 1 ((C.S x'.1).w d' t) ∧ ∃ c : K,
    (C.S x.1).w d (LevelCorrespondenceLifting (C.S x.1).δ0 / m ^ k - ι c) < 1 ∧ (C.S x'.1).w d' (LevelCorrespondenceLifting (C.S x'.1).δ0 / m ^ k - ι c) < 1
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, exc_101]
  have exi_136 : (C.S x.1).w d m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
  have start : (C.S x.1).w d (LevelCorrespondenceLifting (C.S x.1).δ0 / m ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 exi_136) _), hI]
    exact directional_lift_le_max hF hθ exc_101 denominator_mul_height_le_prod hb x.2 d
  obtain ⟨c, h_le_1258⟩ := (C.S x.1).value d _ start
  have hc1 : ‖c‖ ≤ 1 := by
    refine norm_le_one_of_directional_le_one _ (hN _) (d := d) ?_
    rw [show ι c = LevelCorrespondenceLifting (C.S x.1).δ0 / m ^ k - (LevelCorrespondenceLifting (C.S x.1).δ0 / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le start h_le_1258.le)
  have analytic_at_of_local_condition : ∀ y : {x // valuation_vector_condition C t x}, eta_100 ((C.S y.1).wei_121 t) = 0 := fun y => by rw [valuation_parameter_eq_one_1 y.2, multiplier_one]
  refine ⟨?_, c, h_le_1258, ?_⟩
  · exact trans_gen_preserves (fun a b h hh => generator_step_max_transfer C hN exc_101 h_loc_10516 hm' h hh) he hI
  · have P : ∀ a b : Σ x, (C.S x).Dir, SiegelGeneratorStep C t a b →
        ((C.S a.1).w a.2 m = max 1 ((C.S a.1).w a.2 t) ∧ (C.S a.1).w a.2 (LevelCorrespondenceLifting ((C.S a.1).δ a.2) / m ^ k - ι c) < 1) →
        ((C.S b.1).w b.2 m = max 1 ((C.S b.1).w b.2 t) ∧ (C.S b.1).w b.2 (LevelCorrespondenceLifting ((C.S b.1).δ b.2) / m ^ k - ι c) < 1) :=
      fun a b h hh => ⟨generator_step_max_transfer C hN exc_101 h_loc_10516 hm' h hh.1, valuation_weight_bound_of_lifting hN hF hθ exc_101 denominator_mul_height_le_prod hm' h_loc_8028 hb hlast hc1 h hh.1 hh.2⟩
    have s0 : (C.S x.1).w d (LevelCorrespondenceLifting ((C.S x.1).δ d) / m ^ k - ι c) < 1 := by
      rw [show LevelCorrespondenceLifting ((C.S x.1).δ d) / m ^ k - ι c = (LevelCorrespondenceLifting (C.S x.1).δ0 / m ^ k - ι c) +
        (LevelCorrespondenceLifting ((C.S x.1).δ d) - LevelCorrespondenceLifting (C.S x.1).δ0) / m ^ k by ring]
      exact valuation_add_lt_one h_le_1258 (direction_weight_lt_one_1 (S := C.S x.1) d (directional_max_norm_estimate hN hF hθ exc_101 hm' hI (Or.inr (analytic_at_of_local_condition x)) d))
    obtain ⟨hI', hv'⟩ := trans_gen_preserves P he ⟨hI, s0⟩
    dsimp only at hI' hv'
    rw [show LevelCorrespondenceLifting (C.S x'.1).δ0 / m ^ k - ι c = (LevelCorrespondenceLifting ((C.S x'.1).δ d') / m ^ k - ι c) -
      (LevelCorrespondenceLifting ((C.S x'.1).δ d') - LevelCorrespondenceLifting (C.S x'.1).δ0) / m ^ k by ring]
    exact valuation_sub_lt_one_of_lt_one_1 hv' (direction_weight_lt_one_1 (S := C.S x'.1) d' (directional_max_norm_estimate hN hF hθ exc_101 hm' hI' (Or.inr (analytic_at_of_local_condition x')) d'))

end w_arith.ValueGroupArithmetic.AdmissibleHeightParameters

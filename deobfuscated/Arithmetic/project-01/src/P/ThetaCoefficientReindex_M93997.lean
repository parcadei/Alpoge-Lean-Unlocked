import P.BaseOfValuationConditions_M50873
import P.ExistsBoundedAnnihilatorOfAeval_M17741
import P.PolynomialDataOfDegreeBounds_M87973

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.SchemeSetting_1
open w_arith.AbelianHeights_1 Matrix Complex

variable {g M : ℕ}

theorem twice_dvd_sub_iff (hM : 0 < M) (a : ℤ) (c : ℕ) :
    (2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ M ∣ 4 * c ∧ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2 := by
  have hz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ∀ t : ℕ, 4 * c = M * t → ((2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2) := by
    intro t ht
    have h1 : 4 * (c : ℤ) - M * a = M * (t - a) := by
      have : (4 * c : ℤ) = M * t := by exact_mod_cast ht
      rw [this]; ring
    rw [h1, ht, Nat.mul_div_cancel_left _ hM, mul_comm (2 : ℤ), mul_dvd_mul_iff_left hz]
    omega
  constructor
  · intro h
    have hd : M ∣ 4 * c := by
      obtain ⟨r, hr⟩ := h
      exact Int.natCast_dvd_natCast.1 ⟨a + 2 * r, by push_cast; linear_combination hr⟩
    obtain ⟨t, ht⟩ := hd
    exact ⟨⟨t, ht⟩, (key t ht).1 h⟩
  · rintro ⟨⟨t, ht⟩, h⟩
    exact (key t ht).2 h

theorem finite_witness_iff (hM : 0 < M) (T : Finset (FiniteRelationWitnesses g M)) : relation_witnesses_complete T ↔ weighted_degree_sequence_condition.finite_witness_condition T := by
  classical
  constructor
  · intro h
    refine ⟨card_admissible_eq_four_pow h, fun a => ?_⟩
    obtain ⟨c, hc, e⟩ := h.2.2.2 (show (fun i => (a i % 2).toNat) ∈ {e : power_series_order_ideal g → ℕ | ∀ i, e i < 2} from
      fun i => by show (a i % 2).toNat < 2; omega)
    refine ⟨c, hc, fun i => (twice_dvd_sub_iff hM _ _).2 ⟨h.1 c hc i, ?_⟩⟩
    have : 4 * (c i : ℕ) / M % 2 = (a i % 2).toNat := congrFun e i
    rw [this]; omega
  · rintro ⟨hc, h⟩
    choose s hs nonvanishing_on_closed_ball_of_frequently using fun e : power_series_order_ideal g → Fin 2 => h fun i => ((e i : ℕ) : ℤ)
    have h1 : ∀ e i, M ∣ 4 * (s e i : ℕ) := fun e i => ((twice_dvd_sub_iff hM _ _).1 (nonvanishing_on_closed_ball_of_frequently e i)).1
    have h2 : ∀ e i, 4 * (s e i : ℕ) / M % 2 = e i := fun e i => by
      have : ((4 * (s e i : ℕ) / M % 2 : ℕ) : ℤ) = ((e i : ℕ) : ℤ) % 2 := ((twice_dvd_sub_iff hM _ _).1 (nonvanishing_on_closed_ball_of_frequently e i)).2
      have := (e i).2
      omega
    have hinj : Function.Injective s := fun e e' he => funext fun i => Fin.ext (by rw [← h2, ← h2, he])
    have h_loc_2541 : Finset.univ.image s = T := by
      refine Finset.eq_of_subset_of_card_le (fun c hc' => ?_) ?_
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc'
        exact hs e
      · rw [Finset.card_image_of_injective _ hinj, hc]
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum]
        rw [pow_add, ← mul_pow]; rfl
    have hsurj : ∀ c ∈ T, ∃ e, s e = c := fun c hc' => by
      rw [← h_loc_2541] at hc'
      obtain ⟨e, -, he⟩ := Finset.mem_image.1 hc'
      exact ⟨e, he⟩
    refine ⟨fun c hc' => ?_, fun c _ i => Nat.mod_lt _ two_pos, fun c hc' d hd hcd => ?_, fun e he => ?_⟩
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      exact h1 e
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      obtain ⟨e', rfl⟩ := hsurj d hd
      rw [show e = e' from funext fun i => Fin.ext (by rw [← h2, ← h2]; exact congrFun hcd i)]
    · exact ⟨s fun i => ⟨e i, he i⟩, hs _, funext fun i => h2 _ i⟩

theorem valuation_estimate_of_lie_comparison (hA : uniform_lie_comparison) : weighted_degree_sequence_condition.local_valuation_bound_1 := fun g =>
  let ⟨M₀, h0, h⟩ := matrix_bound_of_lie_comparison hA g
  ⟨M₀, h0, fun M hM d => ⟨_, h M hM d, fun T => mem_relation_witness_subsets_iff.trans (finite_witness_iff hM T)⟩⟩

theorem theta_coefficient_reindex [NeZero M] {τ : WittCoordinateLift g} (hτ : τ.IsSymm) (i : FiniteRelationWitnesses g M) :
    ∃ n : ℕ, number_field_evaluation_estimate M τ i = ex (1 / (8 * M ^ 2)) ^ n * NumberFieldEmbeddings_1.theta_coefficient M τ (exi_103 i) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  refine ⟨4 * (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) + ∑ j, ((exi_103 i).1 j : ℕ) * ((exi_103 i).2 j : ℕ)), ?_⟩
  rw [theta_value_eq_scaled_eval, theta_value_at_level, CoordinateMap.theta_value_expansion hτ, NumberFieldEmbeddings_1.theta_coefficient, ComplexArithmetic.K.EvenAutomorphicFunctionConditions, CoordinateMap.rank_vector_decomposition,
    CoordinateMap.valuation_estimate_of_derivation_rank, zero_add, zero_add, ← mul_assoc, ← mul_assoc, exists_integral_adjoint_separator, ex, ex, ComplexArithmetic.K.ex, ComplexArithmetic.K.ex,
    ← exp_nat_mul, ← exp_add, ← exp_add, dotProduct_add]
  have e : CoordinateMap.rank_condition_vector_1 M (exi_103 i) ⬝ᵥ CoordinateMap.rank_condition_vector M (exi_103 i) =
      ((∑ j, ((exi_103 i).1 j : ℕ) * ((exi_103 i).2 j : ℕ) : ℕ) : ℂ) / M ^ 2 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [CoordinateMap.rank_condition_vector_1, CoordinateMap.rank_condition_vector]; field_simp
  rw [e]
  generalize (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) : ℕ) = S
  generalize (∑ j, ((exi_103 i).1 j : ℕ) * ((exi_103 i).2 j : ℕ) : ℕ) = R
  congr 2
  push_cast; field_simp; ring

theorem theta_valuation_condition_holds : weighted_degree_sequence_condition.even_theta_relations_valuation_condition := by
  intro g
  obtain ⟨M₀, B, h0, -, h⟩ := FiniteMatrixOperators.exists_polynomial_data g
  refine ⟨M₀, Nat.pos_of_ne_zero h0, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨A, hA⟩ := h M hM.ne' hd
  refine ⟨A, B, fun τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  choose n hn using fun i => theta_coefficient_reindex (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← ex_zpow]
    refine Eq.trans ?_ (quadratic_exp_invariant_int_shift 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (exi_103.symm c) / ζ ^ n (exi_103.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, ComplexArithmetic.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, number_field_evaluation_estimate M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := exi_103.surjective c
      have h1 : algebraMap k ℂ (y i) = number_field_evaluation_estimate M τ i / number_field_evaluation_estimate M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := ex_pow_succ_ne_zero (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : Der_100 g M => y (exi_103.symm c) / ζ ^ n (exi_103.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (exi_103 (g := g) (M := M)).symm y]
    refine NumberFieldEmbeddings_1.log_height_congr_abs fun v c => ?_
    have wed_100 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, wed_100, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

end SiegelGeometry.SchemeSetting_1

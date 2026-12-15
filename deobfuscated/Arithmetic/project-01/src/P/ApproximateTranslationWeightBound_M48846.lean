import P.ThetaConstant_M01788
import P.IdealBoundOfPolynomialGrowth_M19516
import P.ExIntMul_M55249
import P.ExistsUniformTraceBound_M06476

namespace NumberFieldEmbeddings_1

open NumberField Height Matrix Module Eff_100 ComplexArithmetic.K Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

theorem AlgebraicPeriodData.exists_theta_constant_height_bound (z : AlgebraicPeriodData g M K) (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M) :
    ∃ (y : _ → K) (κ : ℂ), theta_constant z.Ω = κ • (z.i ∘ y) ∧ logHeight y ≤ logHeight z.y := by
  obtain ⟨x, ⟨κ, -, hκ⟩, hx⟩ := polynomial_specialization_condition_holds_9 g 8 M K z M₀ h_loc_9582 0
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨j, rfl⟩ := h_loc_9582
  have j₀ : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have e : z.i (ζ ^ j ^ 2) = Complex.exp (π * Complex.I / 64) := by
    rw [map_pow, hζ, ex, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    norm_num
  generalize ζ ^ j ^ 2 = η at e
  have one : η ^ 128 = 1 := z.i.injective (by
    rw [map_pow, e, map_one, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  refine ⟨fun c => η ^ (∑ i, (c.1 i * c.2 i : ℕ)) * x c, κ, funext fun c => ?_,
    (log_height_congr_abs fun v c => ?_).trans_le hx⟩
  · have t : torsion_card_le_degree_pow (ν := Fin g) (8 * j) 0 = 0 := by ext <;> simp [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier]
    rw [Pi.smul_apply, Function.comp_apply, map_mul, map_pow, e, smul_eq_mul, mul_left_comm,
      show κ * z.i (x c) = _ from (congrFun hκ c).symm, t, ← Complex.exp_nat_mul]
    simp only [exi_109, valuation_comparison_of_linear_forms, of_apply, exists_glued_residue_data, sym, zero_add, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ex, Option.elim, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← tsum_mul_left, theta_constant]
    refine tsum_congr fun l => ?_
    rw [← Complex.exp_add]
    congr 1
    simp only [field_range_le_of_ratios_generate, dotProduct_add]
    push_cast
    rw [mul_add, mul_add, add_left_comm]
    congr 1
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [complex_of_rooted_direction_system]; push_cast; ring
  · have : v η = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 128) (by decide)).1 (by
      rw [← v.map_pow, one, v.map_one])
    simp [this]

theorem norm_embedding_le_mul_height_one_1 (φ : K →+* ℂ) (z : K) : ‖φ z‖ ≤ mulHeight₁ z := by
  classical
  rw [NumberField.mulHeight₁_eq]
  have h1 : (1 : ℝ) ≤ ∏ᶠ v : FinitePlace K, max (v z) 1 := one_le_finprod fun v => le_max_right _ _
  have h2 : ‖φ z‖ ≤ ∏ v : InfinitePlace K, max (v z) 1 ^ v.mult := by
    calc ‖φ z‖ = InfinitePlace.mk φ z := (InfinitePlace.apply φ z).symm
      _ ≤ max (InfinitePlace.mk φ z) 1 := le_max_left _ _
      _ ≤ max (InfinitePlace.mk φ z) 1 ^ (InfinitePlace.mk φ).mult :=
          le_self_pow₀ (le_max_right _ _) (InfinitePlace.mult_ne_zero)
      _ ≤ _ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ))]
        refine le_mul_of_one_le_right (by positivity) ?_
        exact Finset.prod_induction _ (fun a => (1 : ℝ) ≤ a)
          (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
          fun v _ => one_le_pow₀ (le_max_right _ _)
  exact h2.trans (le_mul_of_one_le_right (by positivity) h1)

def integer_tuple_list (b k : ℕ) : List (List ℤ) :=
  (fun L => L.flatMap fun l => (int_106.IntegralFieldRealization.computable_realization_comp b).map (· :: l))^[k] [[]]

theorem mem_integer_tuple_list {b : ℕ} {l : List ℤ} (h : ∀ a ∈ l, a.natAbs ≤ b) : l ∈ integer_tuple_list b l.length := by
  induction l with
  | nil => exact .head _
  | cons a l ih =>
    rw [integer_tuple_list, List.length_cons, Function.iterate_succ_apply']
    have := h a (.head _)
    exact List.mem_flatMap.2 ⟨l, ih fun c m => h c (.tail _ m), List.mem_map.2 ⟨a, List.mem_map.2
      ⟨(a + b).toNat, List.mem_range.2 (by omega), by omega⟩, rfl⟩⟩

theorem computable_integer_tuple_list : Computable fun H => integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1) := by
  have step : Computable fun x : (ℕ × ℕ) × List (List ℤ) =>
      x.2.flatMap fun l => (int_106.IntegralFieldRealization.computable_realization_comp x.1.1).map (· :: l) := by fun_prop
  have two : Computable₂ integer_tuple_list := int_106.val_166.iterate step .snd (.const _)
  exact two.comp (by fun_prop) .succ

theorem le_sum_range_of_le (f : ℕ → ℕ) {i k : ℕ} (h : i ≤ k) : f i ≤ ((List.range (k + 1)).map f).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le h)))

theorem foldr_eq_sum_powers {k : ℕ} (a : Fin k → ℤ) (x : ℂ) :
    (List.ofFn a).foldr (fun (a : ℤ) s => a + x * s) 0 = ∑ i, a i * x ^ i.1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [Fin.sum_univ_succ, ih, Finset.mul_sum, pow_succ', mul_left_comm]

theorem exists_bounded_integer_relation_1 (i : K →+* ℂ) {x : K} (hd : finrank ℚ K ≤ H) (hx : mulHeight₁ x ≤ H) :
    ∃ l ∈ integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1), (∃ a ∈ l, a ≠ 0) ∧
      l.foldr (fun (a : ℤ) s => a + i x * s) 0 = 0 := by
  obtain ⟨d, d₀, h_diff_67, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨List.ofFn fun j : Fin (H + 1) => (minpoly ℤ (d * x)).coeff j * d ^ j.1, ?_, ⟨_, List.mem_ofFn.2
    ⟨⟨_, Nat.lt_succ_of_le deg⟩, rfl⟩, by simp [(minpoly.monic int).coeff_natDegree, d₀]⟩, ?_⟩
  · refine (List.length_ofFn ▸ mem_integer_tuple_list (List.forall_mem_ofFn_iff.2 fun j => ?_) :)
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (h_diff_67.trans hx) ((norm_embedding_le_mul_height_one_1 φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (h_diff_67.trans hx) _).trans (pow_le_pow_right₀ H₁ j.is_le)) (by positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have e := congrArg i (minpoly.aeval ℤ (d * x))
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le deg), Finset.sum_range, map_sum, map_zero] at e
    rw [foldr_eq_sum_powers, ← e]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_pow, mul_assoc]

theorem mul_height_div_le {ι : Type} [Finite ι] (y : ι → K) (c c' : ι) : mulHeight₁ (y c / y c') ≤ mulHeight y := by
  refine (mulHeight₁_div_eq_mulHeight _ _).trans_le (le_of_eq_of_le (congrArg _ ?_) (mulHeight_comp_le ![c, c'] y))
  ext j
  fin_cases j <;> rfl

theorem period_matrix_height_condition.presentation_polynomials {Ω : Matrix (Fin g) (Fin g) ℂ} (h : period_matrix_height_condition H Ω) :
    period_matrix_relations (integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)) Ω := fun c c' => by
  obtain ⟨L, _, i, y, κ, e, hd, hy⟩ := h
  rcases eq_or_ne κ 0 with rfl | infinite_place_bounds_1
  · simpa [e] using exists_bounded_integer_relation_1 i (x := 0) hd (mulHeight₁_zero.trans_le ((one_le_mulHeight y).trans hy))
  have := exists_bounded_integer_relation_1 i hd ((mul_height_div_le y c c').trans hy)
  simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinite_place_bounds_1, Function.comp_apply] using this

theorem approximate_translation_weight_bound (K : Equ_100) [NumberField K] (n : ℕ) : ∃ S : Finset (Pad_200 K),
    (∀ w ∉ S, ∀ E : TaggedMatrixPreservation w, n < E.p) ∧ ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * n.factorial := by
  have ne : Ideal.span {(n.factorial : 𝓞 K)} ≠ 0 := by simp [Nat.factorial_ne_zero]
  refine ⟨(Ideal.finite_factors ne).toFinset, fun w hw E => not_le.1 fun c => hw ?_, ?_⟩
  · refine (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 (w.asIdeal.mem_of_dvd
      (Nat.cast_dvd_cast (E.prime.out.dvd_factorial.2 c)) ((E.above _).2 ?_)))
    have : E.e (((E.p : 𝓞 K) : K) : Alg_100) = algebraMap ℚ_[E.p] _ E.p := by simp
    rw [this, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have eva_108 (w : Pad_200 K) : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hd := _root_.map_dvd Ideal.absNorm (Finset.prod_dvd_of_coprime (t := (Ideal.finite_factors ne).toFinset)
    (fun v _ w _ c => v.isCoprime_of_ne w c) fun w => (Ideal.finite_factors ne).mem_toFinset.1)
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (eva_108 w), ← Nat.cast_prod]
  refine (log_le_log (Nat.cast_pos.2 (Finset.prod_ne_zero_iff.2 fun w _ => eva_108 w).bot_lt)
    (Nat.cast_le.2 (Nat.le_of_dvd (by positivity) hd))).trans ?_
  rw [Nat.cast_pow, log_pow]
  gcongr
  exact log_le_self (Nat.cast_nonneg _)

theorem discriminant_factorial_bounds {D : ℕ} {s : ℝ} (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (hs : s ≤ finrank ℚ K * n.factorial) : D ≤ D * (n * n.factorial + n + 1) ∧
      D * (s + log |(discr K : ℝ)| + 1) ≤ (D * (n * n.factorial + n + 1) : ℕ) := by
  refine ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _), ?_⟩
  push_cast
  gcongr
  · exact hs.trans (by gcongr; exact hK.1)
  · rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hK.2)

theorem mul_height_le_of_log_height_le_1 {ι : Type} [Finite ι] {y : ι → K} (h : logHeight y ≤ H) : mulHeight y ≤ (3 ^ H : ℕ) := by
  rw [← exp_log (mulHeight_pos y), ← logHeight_eq_log_mulHeight, Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le _)
  rwa [exp_one_pow, exp_le_exp]

theorem AlgebraicPeriodData.period_height_le_of_log_height {L : Equ_100} [NumberField L] (z : AlgebraicPeriodData g M L) (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M)
    (hL : finrank ℚ L ≤ H) (h : logHeight z.y ≤ H) : period_matrix_height_condition (3 ^ H) z.Ω :=
  have ⟨y, κ, e, hy⟩ := z.exists_theta_constant_height_bound M₀ h_loc_9582
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (Nat.lt_pow_self (by decide)).le, mul_height_le_of_log_height_le_1 (hy.trans h)⟩

theorem matrix_bound_of_level_divisibility {P : ℕ → ℕ → Prop} {D : ℕ → ℕ} (hD : Computable D)
    (h : ∀ g d n, P g d → g ≤ n → d ≤ n → ∃ M ≠ 0, 8 ∣ M ∧ ∃ d', d ≤ d' ∧ degree_height_bound g M d' (D n) (D n)) :
    uniform_binary_condition P := by
  have hH : Computable fun n => 3 ^ (D n * (n * n.factorial + n + 1)) := by fun_prop
  refine ⟨_, _, hH, computable_integer_tuple_list.comp hH, fun n K _ A σ U t u p hK hA good x => ?_⟩
  obtain ⟨M, M₀, h_loc_9582, d, hd, k⟩ := h _ _ n p hA hK.1
  obtain ⟨S, out, size⟩ := approximate_translation_weight_bound K n
  obtain ⟨L, _, z, N, Q, deg, q, q', exists_kernel_vector_or_bounded_multiplier, ht⟩ := k K A S σ U t u hd rfl
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) x
  have low := z.period_height_le_of_log_height M₀ h_loc_9582 (deg.trans (discriminant_factorial_bounds hK size).1) (ht.trans (discriminant_factorial_bounds hK size).2)
  exact ⟨_, N, Q, z.exi_130, q, q', exists_kernel_vector_or_bounded_multiplier, low, low.presentation_polynomials⟩

theorem coordinate_bound_of_computable_growth {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : computable_uniform_ideal_bound) (hM : Computable M)
    (hC : Computable₂ C) (h : polynomial_growth_bounds_compatible M C) : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (n : ℕ) (K : Equ_100) [NumberField K]
      (A : Abe_100 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ WittCoordinateLift A σ)
      (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ), finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
      (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound A w) → AbelianUniformizationCondition (U := U) t u → Adj_101 Ω → N.det ≠ 0 →
      (∀ z, u (N *ᵥ z) = 0 → ∃ m : _ ⊕ Fin (dim A) → ℤ, z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
      (∀ m : _ ⊕ Fin (dim A) → ℤ, n.factorial • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
      ∃ (L : Equ_100) (_ : NumberField L) (z : AlgebraicPeriodData (dim A) (M (dim A)) L), z.Ω = Ω ∧ finrank ℚ L ≤ H n ∧
        logHeight z.y ≤ H n := by
  obtain ⟨D, hD, p⟩ := p
  obtain ⟨E, hE, e⟩ : ∃ E : ℕ × ℕ → ℕ, Computable E ∧ ∀ n g, E (n, g) = D (g + M g + n + n.factorial) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => D (x.2 + M x.2 + x.1 + x.1.factorial)), fun _ _ => rfl⟩
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ i ≤ E x, C x.2 i ≤ B x :=
    ⟨fun x => ((List.range (E x + 1)).map (C x.2)).sum, int_106.val_166.computable_list_sum_3 (int_106.val_166.map (by fun_prop)
      (hC.comp (Computable.snd.comp .fst) .snd)), fun x _ => le_sum_range_of_le _⟩
  obtain ⟨T, hT, a⟩ : ∃ T : ℕ → ℕ, Computable T ∧ ∀ n, ∀ g ≤ n, E (n, g) * B (n, g) + E (n, g) ≤ T n :=
    ⟨fun n => ((List.range (n + 1)).map fun g => E (n, g) * B (n, g) + E (n, g)).sum, by fun_prop,
      fun n _ => le_sum_range_of_le fun g => E (n, g) * B (n, g) + E (n, g)⟩
  refine ⟨fun n => T n * (n * n.factorial + n + 1), by fun_prop, fun n K _ A σ U t u Ω N hK hA good x s d k k' => ?_⟩
  obtain ⟨S, out, size⟩ := approximate_translation_weight_bound K n
  obtain ⟨M₀, h_loc_9582, θ⟩ := h (dim A)
  obtain ⟨L, _, z, rfl, deg, ht⟩ := p _ _ n _ _ _ M₀ h_loc_9582 n.factorial_ne_zero θ (e n _ ▸ b (n, dim A)) K A S σ U t u Ω N
    hK.1 rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) x s d k k'
  rw [← e] at deg ht
  have : 0 ≤ log |(discr K : ℝ)| := (log_intCast_nonneg _).trans_eq (log_abs _).symm
  exact ⟨L, ‹_›, z, rfl, (deg.trans (le_add_self.trans (a n _ hA))).trans (discriminant_factorial_bounds hK size).1,
    (ht.trans (by gcongr; exact le_self_add.trans (a n _ hA))).trans (discriminant_factorial_bounds hK size).2⟩

theorem number_field_bound_of_computable_growth {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : computable_uniform_ideal_bound) (hM : Computable M)
    (hC : Computable₂ C) (h : polynomial_growth_bounds_compatible M C) : period_matrix_height_and_relations := by
  obtain ⟨H, hH, k⟩ := coordinate_bound_of_computable_growth p hM hC h
  replace hH : Computable fun n => 3 ^ H n := by fun_prop
  refine ⟨_, _, hH, computable_integer_tuple_list.comp hH, fun n K _ A σ U t u Ω N a b c d e f g i => ?_⟩
  obtain ⟨L, _, z, rfl, deg, ht⟩ := k n K A σ U t u Ω N a b c d e f g i
  have low := z.period_height_le_of_log_height (h _).1 (h _).2.1 deg ht
  exact ⟨low, low.presentation_polynomials⟩

theorem integer_ring_computability : number_field_matrix_condition_3 := by
  refine ⟨fun h g d => ?_, fun ⟨M, D, _, hD, h⟩ => ?_, fun _ _ => number_field_bound_of_computable_growth⟩
  · obtain ⟨M, M₀, h_loc_9582, k⟩ := h g
    obtain ⟨D, A, k⟩ := k d
    exact matrix_bound_of_level_divisibility (.const (D + A)) fun _ _ _ p _ _ =>
      ⟨M, M₀, h_loc_9582, d, p.2, p.1 ▸ k.mono le_self_add le_add_self⟩
  refine matrix_bound_of_level_divisibility (D := fun n => ((List.range (n + 1)).map (D · n)).sum) (int_106.val_166.computable_list_sum_3 (int_106.val_166.map
    (by fun_prop) (hD.comp .snd .fst))) fun g d n _ hg hd => ⟨_, (h g).1, (h g).2.1, n, hd, ?_⟩
  exact ((h g).2.2 n).mono (le_sum_range_of_le (D · n) hg) (le_sum_range_of_le (D · n) hg)

end NumberFieldEmbeddings_1

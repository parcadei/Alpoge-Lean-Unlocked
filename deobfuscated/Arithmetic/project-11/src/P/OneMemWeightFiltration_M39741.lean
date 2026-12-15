import P.MemWeightFiltrationMono_M46574
import P.WeightMapDomain_M67371
import P.CeilMonomialCountMulLe_M35618
import P.NullSuccEqSup_M42359

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem weight_filtration_linear_combination {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : Pol_101 K dep} (h₁ : P ∈ weight_filtration_1 p dep K ω₁ a)
    (h₂ : P ∈ weight_filtration_1 p dep K ω₂ b) : P ∈ weight_filtration_1 p dep K ω (x * a + y * b) := mem_iff_support_weight_le.2 fun m hm => by
  have e : ∀ m : Mat_100 dep,
      finrank_adjoin_le_card_of_galois_labels p (fun l => x * ω₁ l + y * ω₂ l) m = x * finrank_adjoin_le_card_of_galois_labels p ω₁ m + y * finrank_adjoin_le_card_of_galois_labels p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [finrank_adjoin_le_card_of_galois_labels]
    | add a b ha hb => rw [support_partial_degree_add, support_partial_degree_add, support_partial_degree_add, ha, hb]; ring
    | single v c => simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (adjoint_bound_mono h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h₂ m hm) hy

private theorem one_mem_weight_filtration_2 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω x := by
  refine ArithmeticGrowth.mem_filtration_of_le_2 hx ?_
  simpa using pow_mem_weight_filtration_4 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0

end Degrees

private theorem polynomial_filtration_monotone {ι κ φ : Type} {p : ℕ} {K : Type} [Field K] {n k : ℕ}
    {r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Pol_101 K fun _ : ι => n} :
    Monotone (w_arith.null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem weight_index_add_le_degree {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ}
    (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    weight_index_bound n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ atlas_endomorphism_degree_bound n k := by
  have h1 : ⌈(monomial_count_1 n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 <| by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [monomial_count_1]
    push_cast
    ring
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := exists_uniform_valuation_bound_of_is_algebraic 4 (by norm_num)
  have h3 := exists_uniform_valuation_bound_of_is_algebraic 3 (by norm_num)
  have h4 := exists_uniform_valuation_bound_of_is_algebraic 1 (by norm_num)
  have e : atlas_endomorphism_degree_bound n k = 12 * ((n + 1) * k ^ 5) := by rw [atlas_endomorphism_degree_bound, monomial_count_1]; ring
  have spe_100 : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [weight_index_bound, e, spe_100]
  omega

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem integral_transform_estimate (hn : 0 < n) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hnk : n ≤ k) (hs : s ≤ k)
    {integral_transform_congruence : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (blo_104 : 0 < J)
    (hC : w_arith.ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ) (p : ℕ) [Fact p.Prime] {i : ℕ} (hi : i <
        s)
    {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n}
    (hP : P ∈ ArithmeticGrowth.relation_filtration_submodule p n k (indexed_padic_subspace p n ρ) τ γ (tower_polynomial_family p n u g) i) :
    specialize_option_vars (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P ∈
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (prime_family_weight (s := s) n k τ) (weight_index_bound n k γ i) ∧
      tower_atlas (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (weight_index_bound n k γ i)
          (specialize_option_vars (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P) ∈
        w_arith.null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (polynomial_degree_bound_12 k) (tower_witt_lift (s := s) p n k τ ρ u)
          (tower_coordinate_data (s := s) n k τ u) (weighted_coefficient k γ) (tower_polynomial_atlas (s := s) p n g) (i + 1) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_loc_14747, h_loc_10932, prime_power_coordinate_2⟩ := polynomial_weight_estimate_1 hφ hn hnk blo_104 hC
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨(h_loc_14747 l).1, (hC.1 l).2⟩
  have hρ : ∀ i, (ρ i).totalDegree ≤ k := fun i => (hC.2.1 i).1.1
  have h_loc_16975 : 4 * (atlas_endomorphism_degree_bound n k : ℝ) + 2 * k ≤ polynomial_degree_bound_12 k := by exact_mod_cast prime_power_coordinate_2
  have com_109 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have inverse_matrix_relations : (0 : ℝ) ≤ atlas_endomorphism_degree_bound n k := Nat.cast_nonneg _
  have mul : ∀ {a b : ℕ} {F G : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : tower_index ι φ s => n},
      F ∈ weight_filtration_1 p _ _ (prime_family_weight n k τ) a → G ∈ weight_filtration_1 p _ _ (prime_family_weight n k τ) b →
      tower_atlas p _ n k hn τ (a + b) (F * G) =
        tower_atlas p _ n k hn τ a F * tower_atlas p _ n k hn τ b G := fun hF hG => by
    rw [tower_atlas, mul_add]
    exact weighted_transform_mul ((weighted_submodule_mem_iff _ _).1 hF) ((weighted_submodule_mem_iff _ _).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : tower_index ι φ s => n},
      F ∈ weight_filtration_1 p _ _ 1 d → tower_atlas p _ n k hn τ a F ∈ weight_filtration_1 p _ _ 1 (d + a) :=
    fun a d F hF => by
    have := weighted_transform_mem_filtration_1 (hn := hn) (k := k) (τ := τ) (N := p ^ (n - 1) * a) hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  set Φ := specialize_option_vars (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ
  have cof : ∀ A ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
      Φ A ∈ weight_filtration_1 p _ _ (prime_family_weight n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧
        Φ A ∈ weight_filtration_1 p _ _ 1 (n * k) := fun A hA => by
    have h2 := specialize_option_vars_filtration (s := s) (φ := φ) k τ hn hA (weight_filtration_linear_combination
      (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (h_loc_14747 l).2.2)
      hA hA)
    refine ⟨ArithmeticGrowth.mem_filtration_of_le_2 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  induction i using Nat.strong_induction_on generalizing P with
  | _ i ih =>
  obtain ⟨-, -, d1, d2, d3⟩ := h_loc_10932 i hi
  have h_loc_9581 : (n : ℝ) * k + weight_index_bound n k γ i ≤ atlas_endomorphism_degree_bound n k := by exact_mod_cast d2
  have wt : Φ P ∈ weight_filtration_1 p _ _ (prime_family_weight n k τ) (weight_index_bound n k γ i) := by
    refine ArithmeticGrowth.mem_filtration_of_le_2 ?_ (specialize_option_vars_filtration k τ hn hP.1.1 (weight_filtration_linear_combination
      (Nat.cast_nonneg (monomial_count_1 n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (h_loc_14747 l).2.1) hP.1.2 hP.1.1)).1
    linarith
  have bounded_bilinear_relation_complexity := ArithmeticGrowth.mem_filtration_of_le_2 h_loc_9581 (dg (weight_index_bound n k γ i) (cof P hP.1.1).2)
  refine ⟨wt, ?_⟩
  rw [ArithmeticGrowth.null_succ_eq_sup]
  refine Submodule.mem_sup_right ⟨⟨ArithmeticGrowth.mem_filtration_of_le_2 (by linarith) bounded_bilinear_relation_complexity, ?_⟩,
    (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : tower_atlas p _ n k hn τ (weight_index_bound n k γ i) (Φ P) ∈
        weight_filtration_1 p _ _ (prime_family_weight n k τ) (weight_index_bound n k γ i) :=
      (weighted_submodule_mem_iff _ _).2 fun a ha =>
        le_of_eq (weighted_transform_mem_1 ((weighted_submodule_mem_iff _ _).1 wt) ha)
    have h3 := atlas_filtration_estimate (hn := hn) (k := k) (τ := τ)
      (N := p ^ (n - 1) * weight_index_bound n k γ i)
      (specialize_atlas_variables (p := p) (s := s) (φ := φ) k τ P)
    have t0 : 0 ≤ degree_weight_1 n k := by
      unfold degree_weight_1 degree_constant_2 polynomial_index_bound_2; positivity
    refine ArithmeticGrowth.mem_filtration_of_le_2 (by linarith) (weight_filtration_linear_combination
      (y := ∑ l, |tower_coordinate_data (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun l => |tower_coordinate_data (s := s) n k τ u l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [tower_coordinate_data, prime_family_weight, tower_last_indicator]; ring)
    · exact le_of_eq (by simp only [tower_coordinate_data, prime_family_weight, tower_last_indicator]; ring)
    · simpa only [prime_family_weight, tower_last_indicator, mul_zero, mul_one, zero_add] using h4
  set S := Submodule.span _ {tower_polynomial_atlas (s := s) p n g i f} ⊔
    w_arith.associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (polynomial_degree_bound_12 k) (tower_witt_lift (s := s) p n k τ ρ u) ⊔
    w_arith.null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (polynomial_degree_bound_12 k) (tower_witt_lift (s := s) p n k τ ρ u)
      (tower_coordinate_data (s := s) n k τ u) (weighted_coefficient k γ) (tower_polynomial_atlas (s := s) p n g) i
  have s1 : Submodule.span _ {tower_polynomial_atlas (s := s) p n g i f} ⊔
      w_arith.associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (polynomial_degree_bound_12 k) (tower_witt_lift (s := s) p n k τ ρ u) ≤
          S :=
    le_sup_left
  have s2 : w_arith.null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (polynomial_degree_bound_12 k) (tower_witt_lift (s := s) p n k τ ρ u)
      (tower_coordinate_data (s := s) n k τ u) (weighted_coefficient k γ) (tower_polynomial_atlas (s := s) p n g) i ≤ S :=
    le_sup_right
  obtain ⟨Z, int_109⟩ : ∃ Z : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n), ∀ X,
      X ∈ Z ↔ tower_atlas p _ n k hn τ (atlas_endomorphism_degree_bound n k) (Φ X) ∈
        S * weight_filtration_1 p _ _ 1 (2 * (atlas_endomorphism_degree_bound n k : ℝ)) :=
    ⟨(S * weight_filtration_1 p _ _ 1 (2 * (atlas_endomorphism_degree_bound n k : ℝ))).comap
      (({ toFun := tower_atlas p _ n k hn τ (atlas_endomorphism_degree_bound n k)
          map_add' := weighted_transform_add _
          map_smul' := weighted_transform_smul _ } : _ →ₗ[PrimeLocalAnalysis.padic_matrix_set_transform p] _) ∘ₗ Φ.toLinearMap),
      fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, bounded_analytic_chart_of_prime, -⟩ := (hC.2.2 i hi).1 f
  have padic_complex_valuation_partial_deriv : ∀ j ≤ i, w_arith.null p _ n k (indexed_padic_subspace p n ρ) τ γ (tower_polynomial_family p n u g) j *
      weight_filtration_1 p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j h_loc_16660 =>
      rw [ArithmeticGrowth.null_succ_eq_sup, Submodule.sup_mul]
      refine sup_le (h_loc_16660 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) hQ
      have log_terms_le_fractional_powers := weight_index_add_le_degree (n := n) hk (h_loc_10932 j (by omega)).2.1
      obtain ⟨b, hb⟩ : ∃ b, atlas_endomorphism_degree_bound n k = weight_index_bound n k γ j + b :=
        Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * atlas_endomorphism_degree_bound n k := by
        exact_mod_cast (show n * k + b ≤ 2 * atlas_endomorphism_degree_bound n k by omega)
      have e := mul w (ArithmeticGrowth.mem_filtration_of_le_2 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [int_109, map_mul, e]
      exact Submodule.mul_mem_mul (s2 (polynomial_filtration_monotone hj hw))
        (ArithmeticGrowth.mem_filtration_of_le_2 hb' (dg b (cof A hA).2))
  have exi_138 : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hP.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (padic_complex_valuation_partial_deriv i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((int_109 _).2
        (mul_le_mul' s1 le_rfl (degree_bound_of_family hn hnk ρ p hτ hi f du bounded_analytic_chart_of_prime hA).2))
    · exact (int_109 _).2
        (mul_le_mul' (le_sup_right.trans s1) le_rfl (atlas_of_padic_transform hn hnk ρ u p hτ hρ hc hA).2)
  obtain ⟨a, ha⟩ : ∃ a, atlas_endomorphism_degree_bound n k = weight_index_bound n k γ i + a :=
    Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ atlas_endomorphism_degree_bound n k := Nat.cast_le.2 (by omega)
  have h_loc_5355 : (g i f : ℝ) ≤ k := Nat.cast_le.2 bounded_analytic_chart_of_prime
  have e := mul wt (one_mem_weight_filtration_2 (Nat.cast_nonneg a))
  have e1 : tower_atlas (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ a 1 =
      constant_depth_atlas p _ n hn ^ a := by
    rw [constant_depth_atlas, ← pow_mul]
    exact weighted_polynomial_transform_spec _
  rw [← ha, mul_one, e1] at e
  rw [int_109, e] at exi_138
  obtain ⟨α, β, γ', hα, hβ, hγ, bounded_field_representation_one⟩ := exists_filtered_bezout_triple (k := k) hn τ ρ u p ⟨i, hi⟩ f a (g i f)
  have log_104 : tower_polynomial_atlas (ι := ι) (s := s) p n g i f =
      disjoint_average_norm_dist_bounds p _ _ (X (block_coordinate_index_1 ⟨i, hi⟩ f 0)) ^ g i f := by
    simp only [tower_polynomial_atlas, tower_generator_index, hi, ↓reduceDIte, map_X]
  rw [← log_104] at bounded_field_representation_one
  have hb := tower_polynomial_coeff_bound hn hk τ ρ u p (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize tower_atlas p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (weight_index_bound n k γ i) (Φ P) = T at exi_138 bounded_bilinear_relation_complexity ⊢
  rw [← mul_one T, bounded_field_representation_one, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul exi_138 hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (ArithmeticGrowth.weight_filtration_mul_le_add.trans (ArithmeticGrowth.mem_filtration_of_le_2
        (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (ArithmeticGrowth.mem_filtration_of_le_2 (by linarith) (mul_mem_weight_filtration_add_2 bounded_bilinear_relation_complexity hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
      (ArithmeticGrowth.mem_filtration_of_le_2 (by linarith) (mul_mem_weight_filtration_add_2 bounded_bilinear_relation_complexity hγ))

end ExplicitBounds_1.polynomial_lifting_property

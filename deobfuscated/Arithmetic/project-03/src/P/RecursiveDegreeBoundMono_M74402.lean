module
public import P.Bounded_M83086
public import P.CoeffAddIterateVerschiebung_M67488
public import P.BoundedAdjoinMono_M04371
public import P.WittCoeffZeroNeOfUnit_M80097

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc.Sized_1
open Polynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.SeparatingFormFamily

def polynomial_complexity_relation (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, bounded_adjoin_representation p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    bounded_adjoin_representation p K n x c (WittVector.teichmuller p (θ.coeff 0)) → bounded_adjoin_representation p K n x c (WittVector.teichmuller p u) →
    bounded_adjoin_representation p K n x c' θ

def witt_eval_submodule_factorization_condition (δ n isa_101 : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (infinite_place_bounds_1 k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : RootEnumerationCertificate (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : Pol_101 K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.AffineRelationSystem (isa_101 * infinite_place_bounds_1) (mul_106 isa_101 infinite_place_bounds_1 k) → T.vp.coeff 0 ≠ 0 →
    T.filtered_piece_le_homogeneous_image ⊆ Set.range r → R ∈ weight_filtration_1 p _ K 1 k → R ∈ weight_filtration_1 p _ K (Sum.elim 0 1) infinite_place_bounds_1 →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ w_arith.V.SeparatingFormFamily.witt_evaluation_submodule p K n r (2 * mul_106 isa_101 infinite_place_bounds_1 k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

theorem recursive_degree_bound_spec_1 (hs : polynomial_elimination_condition_70) (G c n : ℕ) : polynomial_complexity_relation G c n (affine_recursive_degree_bound G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg scaled_root_bound hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_loc_13410, -, int, h_arg_4944, mulI, -⟩ := hs p K n η S x
  have h_loc_17822 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → bounded_adjoin_representation p K n x a z → bounded_adjoin_representation p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have h_loc_6313 : ∀ a : ℕ, bounded_adjoin_representation p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have h_loc_22330 : ∀ {a : ℕ} {z : WittVector p S}, bounded_adjoin_representation p K n x a z → ∀ m : ℕ,
      bounded_adjoin_representation p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have finite_matrix_condition_63 : ∀ {a : ℝ} {y : S}, y ∈ witt_evaluation_submodule p K n x a → ∀ m : ℕ, y ^ m ∈ witt_evaluation_submodule p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_loc_13410 _ _ _ _ ih hy
  have h_loc_22830 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, bounded_adjoin_representation p K n x C (f k)) →
      bounded_adjoin_representation p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (bounded_adjoin_representation p K n x C) (fun a b ha hb => (h_arg_4944 C a b ha hb).1) (h_loc_6313 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ witt_evaluation_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := finite_matrix_condition_63 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ witt_evaluation_submodule p K n x (affine_recursive_degree_bound G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show affine_recursive_degree_bound G c 0 = c from rfl]
      exact h1
    | succ i =>
      have h_loc_10794 : bounded_adjoin_representation p K n x (affine_recursive_degree_bound G c i) (restrict_series_degree θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [restrict_series_degree, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast recursive_degree_bound_mono_1 G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [restrict_series_degree, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have exi_115 : bounded_adjoin_representation p K n x (c + G * affine_recursive_degree_bound G c i : ℕ) (g.eval (restrict_series_degree θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine h_loc_22830 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_loc_17822 (by gcongr) (mulI _ _ _ _ (hg k) (h_loc_22330 h_loc_10794 k))
      have local_valuation_transfer_of_variable_family := witt_eval_coeff_taylor (j := i + 1) g θ (by omega)
      rw [scaled_root_bound] at local_valuation_transfer_of_variable_family
      simp only [WittVector.zero_coeff] at local_valuation_transfer_of_variable_family
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_loc_16978 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (restrict_series_degree θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * local_valuation_transfer_of_variable_family.symm - θ.coeff (i + 1) * hD
      rw [h_loc_16978]
      refine Submodule.neg_mem _ ?_
      have hm := h_loc_13410 _ _ _ _ (hu0 (i + 1) hj) (exi_115 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * affine_recursive_degree_bound G c i) ≤ affine_recursive_degree_bound G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * affine_recursive_degree_bound G c i
        nlinarith [Nat.zero_le (affine_recursive_degree_bound G c i)]
      calc _ = ((c + (c + G * affine_recursive_degree_bound G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast recursive_degree_bound_mono_1 G c hj.le) (main j hj)

open w_arith.exists_symplectic_action_with_shift.Loc.basic_hypothesis_3 in
theorem finite_prime_bound_of_field_bounds (special_linear : polynomial_elimination_condition_70) (h_loc_8987 : polynomial_parametrization_condition_1) (h_arg_2797 : polynomial_fiber_hypothesis) (h_loc_17789 : scaled_value_mem_witt_evaluation_submodule) {δ n c₁ c₂ : ℕ}
    (hc₁ : polynomial_complexity_relation δ 2 n c₁) (hc₂ : polynomial_complexity_relation 1 (3 + δ * c₁) n c₂) : witt_eval_submodule_factorization_condition δ n (c₂ + 1) := by
  intro p _ K Ω _ _ _ _ infinite_place_bounds_1 k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE h_loc_852 hvp h_loc_17562 h_loc_23653 h_le_5038 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set h_loc_3001 := T.vp.coeff 0 with h_ne_zero_997
  set k₂ := mul_106 (c₂ + 1) infinite_place_bounds_1 k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.le_pow_of_exponent_le a] (Sum.elim (T.y · a) fun v => ![T.exists_rational_intertwiner_of_weight_vanishing v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := theta_coordinate_products r t
  let u : A → Ω := fun _ => h_loc_3001⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, bounded_adjoin_representation p K n x 1 (x l) := (special_linear p K n _ _ x).2.2.2.1
  have hx' : ∀ o, bounded_adjoin_representation p K n x' 1 (x' o) := (special_linear p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, bounded_adjoin_representation p K n x' c a → bounded_adjoin_representation p K n x' c' b →
      bounded_adjoin_representation p K n x' (c + c' : ℕ) (a * b) := (special_linear p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, bounded_adjoin_representation p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have h_loc_6084 : ∀ j, bounded_adjoin_representation p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : bounded_adjoin_representation p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, bounded_adjoin_representation p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * h_loc_3001⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (h_loc_6084 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => witt_vector_of_family fun a => T.exists_rational_intertwiner_of_weight_vanishing i (T.s i a)
  have h_loc_14612 : ∀ i a, proj a (Θ i) = T.exists_rational_intertwiner_of_weight_vanishing i (T.s i a) := fun i a => project_witt_family _ a
  have has_deriv_at_radial_eval : ∀ i τ, (derivative (∏ σ, (X - C (T.exists_rational_intertwiner_of_weight_vanishing i σ)))).eval (T.exists_rational_intertwiner_of_weight_vanishing i τ) = T.g' i τ := fun i τ => by
    have := h_arg_2797 _ _ (T.exists_rational_intertwiner_of_weight_vanishing i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, RootEnumerationCertificate.g', ← this]
    simp
  have hΘ : ∀ i, bounded_adjoin_representation p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.exists_rational_intertwiner_of_weight_vanishing i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * h_loc_3001⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((nat_degree_prod_linear_le_card _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := h_loc_17562 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact boa_100 special_linear (hconst l) (by norm_num)
    · refine witt_ext_of_proj_eq fun a => ?_
      rw [proj_eval_witt, map_zero, h_loc_14612, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (h_loc_852.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, witt_coeff_apply, derivative_map, proj_eval_witt, h_loc_14612, has_deriv_at_radial_eval]
      show (T.ia i a).coeff 0 * h_loc_3001⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact boa_100 special_linear (h_loc_6084 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let h_loc_13803 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.polynomial_growth_and_local_extension i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (h_loc_13803 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (h_loc_13803 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => witt_vector_of_family fun a => T.z i (T.s i a)
  have h_loc_22801 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => project_witt_family _ a
  have h_loc_23360 : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_witt, h_loc_14612]; exact h_arg_2797 _ _ (T.exists_rational_intertwiner_of_weight_vanishing i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_witt, h_loc_14612]; exact h_arg_2797 _ _ (T.exists_rational_intertwiner_of_weight_vanishing i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, bounded_adjoin_representation p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    bounded_adjoin_polynomial_eval special_linear x' _ (natDegree_map_le.trans ((nat_degree_interpolation_sum_le_card _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_loc_17562 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, bounded_adjoin_representation p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    bounded_adjoin_polynomial_eval special_linear x' _ (natDegree_map_le.trans ((nat_degree_interpolation_sum_le_card _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_loc_17562 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have int_109 : ∀ i, bounded_adjoin_representation p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = h_loc_3001 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (h_loc_852.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * h_loc_3001⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact boa_100 special_linear (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact boa_100 special_linear (((special_linear p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact boa_100 special_linear (bounded_adjoin_zero special_linear x' 0) (by push_cast; positivity)
    · refine witt_ext_of_proj_eq fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, h_loc_23360, hpL, h_loc_22801]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, witt_coeff_apply, h_loc_23360, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * h_loc_3001⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * h_loc_3001⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, witt_coeff_apply (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * h_loc_3001⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * h_loc_3001⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * h_loc_3001⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact boa_100 special_linear (hmul' _ _ _ _ (hinv _) (bounded_adjoin_teichmuller_constant (hL i))) (by push_cast; linarith)
    · exact boa_100 special_linear (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have wed_100 : bounded_adjoin_representation p K n x 1 (WittVector.teichmuller p fun _ : A => h_loc_3001) := hx (.inr (.inl 1))
  have h_loc_20170 := witt_elimination_of_bounded_adjoin special_linear h_loc_8987 hn x (fun _ => h_loc_3001) u (funext fun _ => mul_inv_cancel₀ hvp) wed_100 Y (fun j => hx _)
    Z c₂ int_109 R k infinite_place_bounds_1 h_loc_23653 h_le_5038
  have h_loc_10071 := pow_mem_witt_evaluation_submodule special_linear (witt_coeff_zero_mem hn (hx (.inr (.inl 2)))) q
  have h_loc_23247 := pow_mem_witt_evaluation_submodule special_linear (witt_coeff_zero_mem hn wed_100) (infinite_place_bounds_1 * q)
  rw [prime_pow_mul_reciprocal] at h_loc_10071
  rw [Nat.cast_mul, mul_assoc, prime_pow_mul_reciprocal, mul_one] at h_loc_23247
  have hW := (special_linear p K n _ _ x).2.2.1 _ _ _ _ ((special_linear p K n _ _ x).2.2.1 _ _ _ _ h_loc_10071 h_loc_23247) h_loc_20170
  obtain ⟨ValuationRestriction_13, hQW, h_loc_15393⟩ := Submodule.mem_map.1 (mem_filtration_of_le special_linear hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, mul_106]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) infinite_place_bounds_1,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * infinite_place_bounds_1)]))
  have h_analytic_53 : ∀ a, ev K _ x ValuationRestriction_13 a = (T.le_pow_of_exponent_le a).coeff 0 ^ q * h_loc_3001 ^ (infinite_place_bounds_1 * q) * (h_loc_3001 ^ (c₂ * infinite_place_bounds_1 * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun h_loc_15393 a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ev_apply_eq_ev_proj]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, theta_coordinate_products, proj_teichmuller, t, st]
    · exact h_loc_22801 i a
  have htrace := witt_character_coeff_bound special_linear h_loc_17789 hn r t (fun a => (T.f670928 a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := h_loc_17562 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have is_unit_of_matrix_base_change : (∏ a, (X - C (T.analytic_jet_coordinates j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.f670928 a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← is_unit_of_matrix_base_change, coeff_map, ← hl]
      exact witt_coeff_zero_mem hn ((special_linear p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := h_loc_17562 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.f670928 a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.analytic_jet_coordinates j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact witt_coeff_zero_mem hn ((special_linear p K n _ _ r).2.2.2.1 l)) ValuationRestriction_13 k₂ hQW
  obtain ⟨l₀, hl₀⟩ := h_loc_17562 (Or.inl rfl)
  have h_loc_21909 := pow_mem_witt_evaluation_submodule special_linear (witt_coeff_zero_mem hn ((special_linear p K n _ _ r).2.2.2.1 l₀)) q
  rw [prime_pow_mul_reciprocal, hl₀] at h_loc_21909
  refine ⟨T.integral_field_realization_norm_of_coords.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) * ev K _ x ValuationRestriction_13 a,
    mem_filtration_of_le special_linear ((special_linear p K n _ _ r).2.2.1 _ _ _ _ h_loc_21909 htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.le_pow_of_exponent_le a).coeff 0 * T.β.coeff 0 * h_loc_3001 ^ ((c₂ + 1) * infinite_place_bounds_1 + 1) := fun a => by
    rw [← (h_loc_852.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, pow_coeff_zero]
  have h_loc_290 : h_loc_3001 = T.integral_field_realization_norm_of_coords.coeff 0 * ∑ a, (T.f670928 a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff h_loc_852.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * h_loc_3001 ^ q * ev K _ x ValuationRestriction_13 a := fun a => by
    rw [h_analytic_53 a, hc₀ a, hbe a]
    ring
  have h_loc_15541 : (∑ a, (T.f670928 a).coeff 0 ^ k₂) ^ q = ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * h_loc_3001 ^ q = c₀ * (T.integral_field_realization_norm_of_coords.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂)) by
    rw [h_loc_290, mul_pow, h_loc_15541]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

open w_arith.exists_symplectic_action_with_shift.Core in
theorem specialization_bound_of_finite_prime_bound (h_arg_13615 : witt_splitting_of_separable_reduction) {δ n isa_101 : ℕ} (h_loc_24499 : witt_eval_submodule_factorization_condition δ n isa_101) : parametric_degree_condition δ n isa_101 := by
  intro γ σ ν η ζ φ _ _ 𝒜 infinite_place_bounds_1 k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW h_le_8158 h_loc_16015 h_arg_13934 hR1 h_le_389 complex_function_pairing hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (padic_complex_valuation_partial_deriv (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ padic_complex_valuation_partial_deriv
  have hcomp : (normalized_residue_map c x).comp up = normalized_residue_map c x' := normalized_residue_map_reindex c x padic_complex_valuation_partial_deriv
  have exists_mvpolynomial_of_bivariate : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (normalized_residue_map c x) t = residue_weighted_subobject c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have h_loc_18551 : (period_polynomial_bounds 𝒜 δ f).W = 𝒜.W.map up := rfl
  have h_loc_12574 : ∀ i, (period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i = (𝒜.prime_ideal_matrix_lift (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_loc_1433 : ∀ i, (period_polynomial_bounds 𝒜 δ f).exists_rational_intertwiner_of_weight_vanishing i = (𝒜.exists_rational_intertwiner_of_weight_vanishing (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_loc_13510 : ∀ i, (period_polynomial_bounds 𝒜 δ f).adjoint_conjugate_bracket_coordinates i = (𝒜.adjoint_conjugate_bracket_coordinates (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_loc_2486 : ∀ j, (period_polynomial_bounds 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have h_loc_16255 : (period_polynomial_bounds 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have hne_103 : normalized_residue_map c x (period_polynomial_bounds 𝒜 δ f).D = normalized_residue_map c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have h_loc_16566 : normalized_residue_map c x (period_polynomial_bounds 𝒜 δ f).β = x (slice_intersection_dimension_bound f (.inr (.inr 1))) := normalized_residue_map_right c x _
  have hunit : IsUnit (normalized_residue_map c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨h_loc_14607, h_arg_12771, h_arg_13568, h_arg_11015⟩ := (h_loc_16015 (WittVector p Ω) (normalized_residue_map c x)).1 hunit
  have h_loc_23688 : IsUnit (normalized_residue_map c x' 𝒜.D) := hne_103 ▸ h_loc_14607
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := h_arg_13615 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have h_monic_35 : ((period_polynomial_bounds 𝒜 δ f).W.map (normalized_residue_map c x)).Monic := by
    rw [h_loc_18551]
    exact (𝒜.monic.1.map up).map _
  have h_monic_14 : ∀ i, (((period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i).map (normalized_residue_map c x)).Monic := by
    intro i
    rw [h_loc_12574]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, h_loc_12274⟩ := roots _ h_monic_35 h_arg_13568
  choose ρ hρ h_integrable_55 using fun i => roots _ (h_monic_14 i) (h_arg_11015 i)
  have h_loc_21782 : ((period_polynomial_bounds 𝒜 δ f).W.map (normalized_residue_map c x)).natDegree = 𝒜.W.natDegree := by
    rw [h_loc_18551, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have h_loc_5693 : ∀ i, (((period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i).map (normalized_residue_map c x)).natDegree = (𝒜.prime_ideal_matrix_lift (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [h_loc_12574, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((period_polynomial_bounds 𝒜 δ f).W.map (normalized_residue_map c x)).natDegree) := ⟨⟨0, by rw [h_loc_21782]; exact hW⟩⟩
  have h_loc_4153 : ∀ a, residue_weighted_subobject c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((period_polynomial_bounds 𝒜 δ f).W.map (normalized_residue_map c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, h_loc_18551, exists_mvpolynomial_of_bivariate] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((period_polynomial_bounds 𝒜 δ f).exists_rational_intertwiner_of_weight_vanishing i).eval₂ (normalized_residue_map c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i).map (normalized_residue_map c x)).eval (((period_polynomial_bounds 𝒜 δ f).exists_rational_intertwiner_of_weight_vanishing i).eval₂ (normalized_residue_map c x) (Θ a)) = 0 := by
      rw [eval_map, h_loc_12574, h_loc_1433, exists_mvpolynomial_of_bivariate, exists_mvpolynomial_of_bivariate]
      exact (h_arg_13934 (WittVector p Ω) x' (Θ a) h_loc_23688 (h_loc_4153 a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (period_polynomial_bounds 𝒜 δ f).WeightFiltrationSplitting (normalized_residue_map c x) (Fin ((period_polynomial_bounds 𝒜 δ f).W.map (normalized_residue_map c x)).natDegree)
      (fun i => Fin (((period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i).map (normalized_residue_map c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨h_loc_12274, h_integrable_55⟩, weighted_monomial_mem := ⟨hΘ, hρ⟩, exists_rational_intertwiner_of_weight_vanishing := hs }
  obtain ⟨T, r', h_loc_8030, h_loc_2816, hr', hrange⟩ := ((h_loc_16015 (WittVector p Ω) (normalized_residue_map c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, h_arg_11307, h_loc_22088, h_loc_6865, h_le_4924⟩ := h_loc_8030
  have h_loc_5812 : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have h_loc_17562 : T.filtered_piece_le_homogeneous_image ⊆ Set.range r := by
    rw [← h_loc_5812, hrange]
  have h_ne_zero_997 : T.vp.coeff 0 ≠ 0 := by
    rw [h_arg_11307]
    exact witt_coeff_zero_ne_of_unit h_arg_12771
  have hcard : ∀ i, Fintype.card (Fin (((period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i).map (normalized_residue_map c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, h_loc_5693]
    exact h_le_8158 i
  have h_loc_3471 : ∀ a, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine complex_function_pairing Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (is_unit_constant_coeff h_loc_23688) (fun j _ => by rw [h_loc_4153 a]) ?_ ?_ ?_
    · intro j
      have h := (h_le_4924 a).2.2 j
      rw [hne_103, h_loc_2486, exists_mvpolynomial_of_bivariate] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : normalized_residue_map c x' 𝒜.D * T.z i (T.s i a) =
          residue_weighted_subobject c x' (residue_weighted_subobject c x' (Θ a) (𝒜.exists_rational_intertwiner_of_weight_vanishing (f.getD 𝒜.inf) i)) (𝒜.adjoint_conjugate_bracket_coordinates (f.getD 𝒜.inf) i) := by
        have h := (h_loc_6865 i (T.s i a)).2.2
        rw [hne_103] at h
        rw [h, hTs]
        show ((period_polynomial_bounds 𝒜 δ f).adjoint_conjugate_bracket_coordinates i).eval₂ (normalized_residue_map c x) (ρ i (s i a)) = _
        rw [← hs i a, h_loc_13510, h_loc_1433, exists_mvpolynomial_of_bivariate, exists_mvpolynomial_of_bivariate]
      exact fun j _ => by rw [e]
    · have h := (h_le_4924 a).2.1
      rw [hne_103, h_loc_16255, exists_mvpolynomial_of_bivariate] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := h_loc_24499 p (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω infinite_place_bounds_1 k η ζ _ (Fin M) _ T r
    (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀) R hn hcard h_loc_2816 h_ne_zero_997 h_loc_17562 hR1 h_le_389 h_loc_3471
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, h_loc_22088, h_loc_16566]
  rfl

def recursive_polynomial_degree_bound (δ n : ℕ) : ℕ := affine_recursive_degree_bound 1 (3 + δ * affine_recursive_degree_bound δ 2 n) n + 1

theorem recursive_degree_bound_mono {G c n G' c' n' : ℕ} (hG : G ≤ G') (hc : c ≤ c') (hn : n ≤ n') :
    affine_recursive_degree_bound G c n ≤ affine_recursive_degree_bound G' c' n' := by
  refine le_trans ?_ (recursive_degree_bound_mono_1 G' c' hn)
  clear hn
  induction n with
  | zero => exact hc
  | succ n ih => exact Nat.add_le_add (Nat.mul_le_mul_left 2 hc) (Nat.mul_le_mul (Nat.succ_le_succ hG) ih)

theorem specialization_bound_le_diagonal {δ n g : ℕ} (hδ : δ ≤ g) (hn : n ≤ g) : recursive_polynomial_degree_bound δ n ≤ recursive_polynomial_degree_bound g g :=
  Nat.succ_le_succ (recursive_degree_bound_mono le_rfl (Nat.add_le_add_left (Nat.mul_le_mul hδ (recursive_degree_bound_mono hδ le_rfl hn)) 3) hn)

theorem explicit_polynomial_specialization_bound (special_linear : polynomial_elimination_condition_70) (h_loc_8987 : polynomial_parametrization_condition_1) (h_arg_2797 : polynomial_fiber_hypothesis) (h_loc_17789 : scaled_value_mem_witt_evaluation_submodule) (hW : witt_splitting_of_separable_reduction) (δ n : ℕ) :
    parametric_degree_condition δ n (recursive_polynomial_degree_bound δ n) :=
  specialization_bound_of_finite_prime_bound hW (finite_prime_bound_of_field_bounds special_linear h_loc_8987 h_arg_2797 h_loc_17789 (recursive_degree_bound_spec_1 special_linear _ _ _) (recursive_degree_bound_spec_1 special_linear _ _ _))

end w_arith.exists_symplectic_action_with_shift.Loc.Sized_1

module

public import P.TraceDualEmbeddingOrthogonality_M31701
public import P.MarkedCoordinateWeight_M75602

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteNorm
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : M → (∀ v, X v) → ℚ} {S : Finset V} {m₀ : M}

omit [∀ v, Fintype (X v)] in
theorem extended_tensor_apply {u₀ : V} (h_mem_1062 : u₀ ∈ S) (z : ∀ v, X v × M) : tensor_state_value S m₀ T z =
    if (∀ u ∈ S, (z u).2 = (z u₀).2) ∧ (∀ u ∉ S, (z u).2 = m₀) then T (z u₀).2 fun v => (z v).1 else 0 :=
  sum_eq_single _ (fun _ _ hm => ite_eq_right fun h => hm (h.1 u₀ h_mem_1062).symm) fun h => (h (mem_univ _)).elim

omit [∀ v, Fintype (X v)] in
theorem finite_transform_ne_zero (hS : S.Nonempty) (hT : T m₀ ≠ 0) : tensor_state_value S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  obtain ⟨u₀, h_mem_1062⟩ := hS
  refine Function.ne_iff.2 ⟨fun v => (x v, m₀), ?_⟩
  rw [extended_tensor_apply h_mem_1062]
  exact ite_ne_right_iff.2 ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, hx⟩

omit [Fintype V] in
theorem nonempty_of_positive_functional (F : MonotoneTensorFunctional P) (y : V → P) (hg : 0 < F.g fun v : S => y v) : S.Nonempty := by
  refine nonempty_iff_ne_empty.2 fun h => hg.ne' ?_
  subst h
  rw [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun u => (notMem_empty _ u.2).elim, zero_div]

def slice (T : M → (∀ v, X v) → ℚ) (w : M → ∀ v, X v → ℝ) (c : V → ℝ) {n : ℕ} (ω : Fin n → M)
    (x : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, w (ω i) v (x v i) = c v then ∏ i, T (ω i) fun v => x v i else 0

omit [Fintype M] in
theorem exists_equiv_of_fiber_counts {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m) :
    ∃ e : (Σ m, Fin (τ m)) ≃ Fin n, ∀ p, ω (e p) = p.1 := by
  have e m : Fin (τ m) ≃ {i // ω i = m} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])).symm
  exact ⟨(Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv ω), fun p => (e p.1 p.2).2⟩

theorem slice_count_fiber_comparison (w : M → ∀ v, X v → ℝ) {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m)
    (σ : M → ∀ v, X v → ℕ) : BasedComparisonFamily (family_comparison_of_pointwise fun m => weighted_sum_on_count_fibre (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l, w m v l * σ m v l) ω) := by
  obtain ⟨e, he⟩ := exists_equiv_of_fiber_counts ω h
  refine based_comparison_of_support (fun v a => ∀ m, has_multiplicities (a m) (σ m v)) (fun _ a i => a (e.symm i).1 (e.symm i).2)
    (fun z hz => ?_) fun z hz v m => (multiplicities_and_nonvanishing (prod_ne_zero_iff.1 hz m (mem_univ m))).1 v
  rw [slice, ite_eq_left fun v => ?_, ← e.prod_comp, Fintype.prod_sigma]
  · refine prod_congr rfl fun m _ => ?_
    refine (abs_eq_of_prime_dvd ..).trans ((ite_eq_left fun v => hz v m).trans ?_)
    exact prod_congr rfl fun j _ => by rw [he, e.symm_apply_apply]
  · rw [← e.sum_comp, Fintype.sum_sigma]
    refine sum_congr rfl fun m _ => ?_
    rw [← (hz v m).trace_dual_embedding_orthogonality]
    exact sum_congr rfl fun j _ => by rw [he, e.symm_apply_apply]

theorem slice_bound_of_injective_words (φ : BoundedTensorFunctional V) (hS : S.Nonempty) (hT : T m₀ ≠ 0) (wt : ∀ v, X v × M → ℝ) (c : V → ℝ) {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (word : W → Fin n → M) (h_loc_15247 : Function.Injective word) (h_loc_16306 : W)
    (h0 : slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word h_loc_16306) ≠ 0) :
    φ.val (tensor_state_value S h_loc_16306 fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) + ∑ v, c v ≤
      n * φ.weighted_tensor_size (tensor_state_value S m₀ T) wt := by
  obtain ⟨u₀, h_mem_1062⟩ := id hS
  have key (z : ∀ v, (Fin n → X v) × W) (hz : tensor_state_value S h_loc_16306 (fun ω =>
      slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) z ≠ 0) (v : V) :
      (v ∉ S → (z v).2 = h_loc_16306) ∧ ∑ i, wt v ((z v).1 i, if v ∈ S then word (z v).2 i else m₀) = c v := by
    rw [extended_tensor_apply h_mem_1062] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := ite_ne_right_iff.1 hz
    refine ⟨h2 v, Eq.trans (sum_congr rfl fun i _ => ?_) ((ite_ne_right_iff.1 h3).1 v)⟩
    exact congrArg (fun m => wt v ((z v).1 i, m)) (ite_congr rfl (fun wed_100 => by rw [h1 v wed_100]) fun _ => rfl)
  refine φ.tensor_weight_of_restriction (Z := fun v => (Fin n → X v) × W) (finite_transform_ne_zero hS hT) wt
    (finite_transform_ne_zero (m₀ := h_loc_16306) hS (by exact h0))
    (fun v a => (v ∉ S → a.2 = h_loc_16306) ∧ ∑ i, wt v (a.1 i, if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i, if v ∈ S then word a.2 i else m₀)) (fun z hz => ?_) key
    fun z hz => (sum_congr rfl fun v _ => (key z hz v).2).ge
  simp only [exists_uniform_valuation_bound_of_is_algebraic, extended_tensor_apply h_mem_1062, h_mem_1062, ite_true]
  by_cases h : ∀ u ∈ S, (z u).2 = (z u₀).2
  · rw [ite_eq_left ⟨h, fun u hu => (hz u).1 hu⟩, slice, ite_eq_left fun v => ?_]
    · exact prod_congr rfl fun i _ => (ite_eq_left
        ⟨fun u hu => by rw [ite_eq_left hu, h u hu], fun u hu => ite_eq_right hu⟩).symm
    · refine Eq.trans (sum_congr rfl fun i _ => ?_) (hz v).2
      exact congrArg (fun m => wt v ((z v).1 i, m)) (ite_congr rfl (fun wed_100 => by rw [h v wed_100]) fun _ => rfl)
  · rw [ite_eq_right fun h' => h h'.1]
    simp only [not_forall] at h
    obtain ⟨u, hu, h⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h_loc_15247.ne h)
    exact (prod_eq_zero (mem_univ i) (ite_eq_right fun h' => hi ((ite_eq_left hu).symm.trans (h'.1 u hu)))).symm

theorem sum_pow_le_type_count_mul_bound (E : M → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ h_loc_16306 : Fin n → M, #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_loc_16306 i = m}} * ∏ i, E (h_loc_16306 i) ≤ B) :
    (∑ m, E m) ^ n ≤ (n + 1) ^ Fintype.card M * B := by
  let ty (ω : Fin n → M) (m : M) : Fin (n + 1) :=
    ⟨#{i | ω i = m}, Nat.lt_succ_of_le ((card_filter_le ..).trans (card_fin n).le)⟩
  have hE (ω : Fin n → M) : ∏ i, E (ω i) = ∏ m, E m ^ (ty ω m : ℕ) := by
    rw [← prod_fiberwise univ ω]
    refine prod_congr rfl fun m _ => ?_
    rw [prod_congr rfl (g := fun _ => E m) fun i hi => by rw [(mem_filter.1 hi).2], prod_const]
  rw [← Fin.prod_const, Fintype.prod_sum, ← sum_fiberwise univ ty]
  refine (sum_le_card_nsmul _ _ B fun t _ => ?_).trans (by simp)
  rcases ({ω | ty ω = t} : Finset (Fin n → M)).eq_empty_or_nonempty with ht | ⟨h_loc_16306, ht⟩
  · rwa [ht, sum_empty]
  · obtain rfl := (mem_filter.1 ht).2
    rw [sum_congr rfl (g := fun _ => ∏ i, E (h_loc_16306 i)) fun ω hω => by rw [hE, hE, (mem_filter.1 hω).2], sum_const,
      nsmul_eq_mul]
    refine le_of_eq_of_le ?_ (h h_loc_16306)
    simp only [ty, funext_iff, Fin.mk.injEq]

variable (F : MonotoneTensorFunctional P)

theorem tensor_size_sum_estimate (y : V → P) (hS : S.Nonempty) (hT : ∀ m, T m ≠ 0) (wt : ∀ v, X v × M → ℝ) {n : ℕ} (h_loc_16306 : Fin n → M) :
    ∑ i, (canonical_tensor_functional F y).weighted_tensor_size (T (h_loc_16306 i)) (fun v a => wt v (a, if v ∈ S then h_loc_16306 i else m₀)) + (F.g fun v : S => y v) *
      Real.log #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_loc_16306 i = m}} ≤ n * (canonical_tensor_functional F y).weighted_tensor_size (tensor_state_value S m₀ T) wt +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M * Real.log (n + 1) := by
  set w : M → ∀ v, X v → ℝ := fun m v a => wt v (a, if v ∈ S then m else m₀)
  set τ : M → ℕ := fun m => #{i | h_loc_16306 i = m}
  choose σ hσ htop using fun m => (canonical_tensor_functional F y).exists_nonzero_weighted_fiber (fun _ a => a) (w m) (hT m) (τ m)
  set c : V → ℝ := fun v => ∑ m, ∑ l, w m v l * σ m v l
  have hres (ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m}) := slice_count_fiber_comparison (T := T) w ω.1 ω.2 σ
  have eva_108 (ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m}) := (hres ω).local_factor_congruence (product_form_ne_zero hσ)
  have h1 := F.value_direct_sum_ge_log_card (fun ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m} => slice T w c ω.1) y S hS
    (fun ω => ⟨eva_108 ω, (F.family_comparison_of_pointwise _ hσ y).ge.trans (F.exists_residue_specialization (hres ω) y)⟩) ⟨h_loc_16306, fun _ => rfl⟩
  have h2 := slice_bound_of_injective_words (canonical_tensor_functional F y) hS (hT m₀) wt c
    (Subtype.val : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m} → _) Subtype.val_injective ⟨h_loc_16306, fun _ => rfl⟩
    (eva_108 _)
  have h3 : ∑ i, (canonical_tensor_functional F y).weighted_tensor_size (T (h_loc_16306 i)) (w (h_loc_16306 i)) ≤
      ∑ m, (F.val (is_term_eval_section (weighted_sum_on_count_fibre (fun _ a => a) (T m) (τ m) (σ m)) y) + weighted_degree_sum (w m) (σ m) +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1)) := by
    rw [sum_eq_sum_weight_mul_card_fiber (fun m => (canonical_tensor_functional F y).weighted_tensor_size (T m) (w m)) h_loc_16306]
    refine sum_le_sum fun m _ => (mul_comm ..).trans_le ((htop m).trans ?_)
    have hτ : (τ m : ℝ) ≤ n := Nat.cast_le.2 ((card_filter_le ..).trans (card_fin n).le)
    have hg := F.g_nonneg_1 y
    rw [section_value_1, canonical_tensor_functional_value, mul_assoc (F.g y)]
    gcongr
  have h4 : ∑ m, weighted_degree_sum (w m) (σ m) = ∑ v, c v := sum_comm
  rw [Fintype.card_subtype] at h1
  rw [sum_add_distrib, sum_add_distrib, h4, sum_const, card_univ, nsmul_eq_mul] at h3
  have h5 := add_le_add h1 (le_refl (∑ v, c v)) |>.trans h2
  linarith

theorem weighted_log_sum_estimate (y : V → P) (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((canonical_tensor_functional F y).weighted_tensor_size (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (canonical_tensor_functional F y).weighted_tensor_size (tensor_state_value S m₀ T) wt := by
  have h_loc_3528 := fun n => tensor_size_sum_estimate (m₀ := m₀) (n := n) F y (nonempty_of_positive_functional F y hg) hT wt
  set g := F.g fun v : S => y v
  set γ : M → ℝ := fun m => (canonical_tensor_functional F y).weighted_tensor_size (T m) fun v a => wt v (a, if v ∈ S then m else m₀)
  set Γ := (canonical_tensor_functional F y).weighted_tensor_size (tensor_state_value S m₀ T) wt
  set C := F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M
  refine le_of_linear_le_add_log (C := C + g * Fintype.card M) fun n => ?_
  have h1 := sum_pow_le_type_count_mul_bound (fun m => Real.exp (γ m / g)) n (Real.exp_pos ((n * Γ + C * Real.log (n + 1)) / g)).le
    fun h_loc_16306 => by
      have hpos : (0 : ℝ) < #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_loc_16306 i = m}} :=
        Nat.cast_pos.2 (card_pos.2 ⟨h_loc_16306, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩)
      rw [← Real.exp_log hpos, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← sum_div, le_div_iff₀ hg, add_mul,
        div_mul_cancel₀ _ hg.ne']
      linarith [h_loc_3528 n h_loc_16306]
  have hsum : 0 < ∑ m, Real.exp (γ m / g) := sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, mem_univ _⟩
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log (pow_pos hsum n) h1) hg.le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_pow, Real.log_exp, mul_add,
    mul_div_cancel₀ _ hg.ne'] at h2
  linarith

end Ari_102.FiniteConfigurations.FiniteNorm

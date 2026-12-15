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
    if (∀ u ∈ S, (z u).2 = (z u₀).2) ∧ (∀ u ∉ S, (z u).2 = m₀) then T (z u₀).2 fun v => (z v).1
    else 0 := by
  rw [tensor_state_value, Finset.sum_eq_single (z u₀).2 (fun m _ hm => if_neg fun h => hm (h.1 u₀ h_mem_1062).symm)
    (by simp)]

omit [∀ v, Fintype (X v)] in
theorem finite_transform_ne_zero (hS : S.Nonempty) (hT : T m₀ ≠ 0) : tensor_state_value S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by
    rw [extended_tensor_apply hS.choose_spec]; simpa using hx⟩

omit [Fintype V] in
theorem nonempty_of_positive_functional (F : MonotoneTensorFunctional P) (y : V → P) (hg : 0 < F.g fun v : S => y v) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  rw [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun u => by simpa using u.2] at hg
  simp at hg

def slice (T : M → (∀ v, X v) → ℚ) (w : M → ∀ v, X v → ℝ) (c : V → ℝ) {n : ℕ} (ω : Fin n → M)
    (x : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, w (ω i) v (x v i) = c v then ∏ i, T (ω i) fun v => x v i else 0

omit [Fintype M] in
theorem exists_equiv_of_fiber_counts {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m) :
    ∃ e : (Σ m, Fin (τ m)) ≃ Fin n, ∀ p, ω (e p) = p.1 := by
  let f : ∀ m, Fin (τ m) ≃ {i // ω i = m} := fun m =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])).symm
  exact ⟨(Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv ω), fun p => (f p.1 p.2).2⟩

theorem slice_count_fiber_comparison (w : M → ∀ v, X v → ℝ) {n : ℕ} (ω : Fin n → M) {τ : M → ℕ}
    (h : ∀ m, #{i | ω i = m} = τ m) (σ : M → ∀ v, X v → ℕ) :
    BasedComparisonFamily (family_comparison_of_pointwise fun m => weighted_sum_on_count_fibre (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l, w m v l * σ m v l) ω) := by
  obtain ⟨e, he⟩ := exists_equiv_of_fiber_counts ω h
  refine based_comparison_of_support (fun v z => ∀ m, has_multiplicities (z m) (σ m v))
    (fun v z i => z (e.symm i).1 (e.symm i).2)
    (fun x hx => ?_) fun x hx v m => (multiplicities_and_nonvanishing (prod_ne_zero_iff.1 hx m (mem_univ _))).1 v
  have hω : ∀ i, ω i = (e.symm i).1 := fun i => by rw [← he, e.apply_symm_apply]
  have key : ∀ v, ∑ i, w (ω i) v (x v (e.symm i).1 (e.symm i).2) = ∑ m, ∑ l, w m v l * σ m v l :=
    fun v => by
      simp only [hω]
      exact (e.symm.sum_comp fun p => w p.1 v (x v p.1 p.2)).trans
        ((Fintype.sum_sigma _).trans (sum_congr rfl fun m _ => (hx v m).trace_dual_embedding_orthogonality (w m v)))
  simp only [slice]
  rw [if_pos key]
  simp only [hω, family_comparison_of_pointwise]
  refine Eq.trans ?_ (e.symm.prod_comp fun p : Σ m, Fin (τ m) => T p.1 fun v => x v p.1 p.2).symm
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun m _ => by rw [abs_eq_of_prime_dvd, if_pos fun v => hx v m]; rfl

theorem slice_bound_of_injective_words (φ : BoundedTensorFunctional V) (hS : S.Nonempty) (hT : T m₀ ≠ 0) (wt : ∀ v, X v × M → ℝ)
    (c : V → ℝ) {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] (word : W → Fin n → M)
    (h_loc_15247 : Function.Injective word) (h_loc_16306 : W)
    (h0 : slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word h_loc_16306) ≠ 0) :
    φ.val (tensor_state_value S h_loc_16306 fun ω =>
        slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) + ∑ v, c v ≤
      n * φ.weighted_tensor_size (tensor_state_value S m₀ T) wt := by
  obtain ⟨u₀, h_mem_1062⟩ := hS
  have supp : ∀ z : ∀ v, (Fin n → X v) × W,
      tensor_state_value S h_loc_16306 (fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) z
        ≠ 0 →
      ∀ v, (v ∉ S → (z v).2 = h_loc_16306) ∧
        ∑ i, wt v ((z v).1 i, if v ∈ S then word (z v).2 i else m₀) = c v := by
    intro z hz
    rw [extended_tensor_apply h_mem_1062] at hz
    split_ifs at hz with hc
    · simp only [slice] at hz
      split_ifs at hz with hs
      · refine fun v => ⟨hc.2 v, ?_⟩
        rw [← hs v]
        by_cases wed_100 : v ∈ S <;> simp [wed_100, hc.1 v]
      · exact absurd rfl hz
    · exact absurd rfl hz
  refine φ.tensor_weight_of_restriction (finite_transform_ne_zero ⟨u₀, h_mem_1062⟩ hT) wt (finite_transform_ne_zero (m₀ := h_loc_16306)
    (T := fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω))
    ⟨u₀, h_mem_1062⟩ h0)
    (fun v a => (v ∉ S → a.2 = h_loc_16306) ∧ ∑ i, wt v (a.1 i, if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i, if v ∈ S then word a.2 i else m₀)) (fun z hp => ?_) supp
    fun z hz => le_of_eq (sum_congr rfl fun v _ => (supp z hz v).2.symm)
  simp only [exists_uniform_valuation_bound_of_is_algebraic, extended_tensor_apply h_mem_1062, slice]
  by_cases h_le_4758 : ∀ u ∈ S, (z u).2 = (z u₀).2
  · rw [if_pos ⟨h_le_4758, fun v wed_100 => (hp v).1 wed_100⟩, if_pos fun v => ?_]
    · refine prod_congr rfl fun i _ => ?_
      rw [if_pos ⟨fun u hu => by simp [hu, h_mem_1062, h_le_4758 u hu], fun u hu => by simp [hu]⟩]
      simp [h_mem_1062]
    · rw [← (hp v).2]
      by_cases wed_100 : v ∈ S <;> simp [wed_100, h_le_4758 v]
  · rw [if_neg fun h => h_le_4758 h.1]
    push_neg at h_le_4758
    obtain ⟨u, hu, eva_108⟩ := h_le_4758
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h_loc_15247.ne eva_108)
    exact (prod_eq_zero (mem_univ i) (if_neg fun h => hi (by simpa [hu, h_mem_1062] using h.1 u hu))).symm

theorem sum_pow_le_type_count_mul_bound (E : M → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ h_loc_16306 : Fin n → M,
      #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_loc_16306 i = m}} * ∏ i, E (h_loc_16306 i) ≤ B) :
    (∑ m, E m) ^ n ≤ (n + 1) ^ Fintype.card M * B := by
  let t : (Fin n → M) → M → Fin (n + 1) := fun ω m =>
    ⟨#{i | ω i = m}, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩
  have hp : ∀ ω : Fin n → M, ∏ i, E (ω i) = ∏ m, E m ^ #{i | ω i = m} := fun ω => by
    rw [← prod_fiberwise univ ω]
    exact prod_congr rfl fun m _ => prod_eq_pow_card fun i hi => by rw [(mem_filter.1 hi).2]
  rw [Fintype.sum_pow, ← sum_fiberwise univ t]
  calc _ ≤ ∑ h_arg_5252 : M → Fin (n + 1), B := sum_le_sum fun τ _ => ?_
    _ = _ := by simp
  by_cases eva_108 : (univ.filter fun ω => t ω = τ).Nonempty
  · obtain ⟨h_loc_16306, h_ne_zero_1075⟩ := eva_108
    have hf : (univ.filter fun ω => t ω = τ) =
        univ.filter fun ω : Fin n → M => ∀ m, #{i | ω i = m} = #{i | h_loc_16306 i = m} := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, ← (mem_filter.1 h_ne_zero_1075).2, t, funext_iff, Fin.ext_iff]
    have hc : ∀ ω ∈ ({ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_loc_16306 i = m}} : Finset _),
        ∏ i, E (ω i) = ∏ i, E (h_loc_16306 i) := fun ω hω => by
      rw [hp, hp h_loc_16306]
      exact prod_congr rfl fun m _ => by rw [(mem_filter.1 hω).2 m]
    rw [hf, sum_congr rfl hc, sum_const, nsmul_eq_mul]
    exact h h_loc_16306
  · rw [not_nonempty_iff_eq_empty.1 eva_108, sum_empty]
    exact hB

variable (F : MonotoneTensorFunctional P)

theorem tensor_size_sum_estimate (y : V → P) (hS : S.Nonempty) (hT : ∀ m, T m ≠ 0) (wt : ∀ v, X v × M → ℝ) {n : ℕ}
    (h_loc_16306 : Fin n → M) :
    ∑ i, (canonical_tensor_functional F y).weighted_tensor_size (T (h_loc_16306 i)) (fun v a => wt v (a, if v ∈ S then h_loc_16306 i else m₀)) +
      (F.g fun v : S => y v) * Real.log #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_loc_16306 i = m}} ≤
      n * (canonical_tensor_functional F y).weighted_tensor_size (tensor_state_value S m₀ T) wt +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M * Real.log (n + 1) := by
  choose σ h_le_6533 hσ using fun m => (canonical_tensor_functional F y).exists_nonzero_weighted_fiber (fun _ a => a)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) (hT m) #{i | h_loc_16306 i = m}
  let W := {ω : Fin n → M // ∀ m, #{i | ω i = m} = #{i | h_loc_16306 i = m}}
  let c : V → ℝ := fun v => ∑ m, ∑ l, wt v (l, if v ∈ S then m else m₀) * σ m v l
  have hR := fun ω : W =>
    slice_count_fiber_comparison (T := T) (fun m v a => wt v (a, if v ∈ S then m else m₀)) ω.1 ω.2 σ
  have hU : ∀ ω : W, slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c ω.1 ≠ 0 :=
    fun ω hω => by
    simp only [c] at hω
    choose x hx using fun m => Function.ne_iff.1 (h_le_6533 m)
    obtain ⟨A, hA⟩ := hR ω
    exact prod_ne_zero_iff.2 (fun m _ => hx m) ((hA fun v m => x m v).trans (by simp [hω, map_sum_bilinear_columns]))
  have hchain := F.value_direct_sum_ge_log_card _ y S hS (fun ω => ⟨hU ω, F.exists_residue_specialization (hR ω) y⟩) ⟨h_loc_16306, fun _ => rfl⟩
  have com_102 := slice_bound_of_injective_words (canonical_tensor_functional F y) hS (hT m₀) wt c Subtype.val Subtype.val_injective
    ⟨h_loc_16306, fun _ => rfl⟩ (hU _)
  have hc : ∑ v, c v = ∑ m, weighted_degree_sum (fun v a => wt v (a, if v ∈ S then m else m₀)) (σ m) := sum_comm
  have hsum := sum_le_sum fun m (_ : m ∈ univ) => (hσ m).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_log (y := n + 1)
      (by positivity) (by gcongr; exact_mod_cast (card_filter_le _ _).trans_eq (card_fin n))) (by
        positivity))
      (F.g_nonneg_1 y)))
  rw [F.family_comparison_of_pointwise _ h_le_6533] at hchain
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  unfold tensor_state_value at com_102 ⊢
  rw [sum_eq_sum_weight_mul_card_fiber (fun m => (canonical_tensor_functional F y).weighted_tensor_size (T m) fun v a => wt v (a, if v ∈ S then m else m₀)) h_loc_16306,
    Fintype.card_subtype] at *
  simp only [section_value_1, canonical_tensor_functional_value, mul_comm (Nat.cast _)] at *
  linarith

theorem weighted_log_sum_estimate (y : V → P) (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v)
    (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((canonical_tensor_functional F y).weighted_tensor_size (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) /
        F.g fun v : S => y v)) ≤
      (canonical_tensor_functional F y).weighted_tensor_size (tensor_state_value S m₀ T) wt := by
  have hS := nonempty_of_positive_functional F y hg
  set g := F.g fun v : S => y v
  set C := F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M
  refine le_of_linear_le_add_log (C := C + g * Fintype.card M) fun n => ?_
  have : Nonempty M := ⟨m₀⟩
  have key := sum_pow_le_type_count_mul_bound (fun m => Real.exp ((canonical_tensor_functional F y).weighted_tensor_size (T m)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) / g)) n (Real.exp_pos _).le
    (B := Real.exp ((n * (canonical_tensor_functional F y).weighted_tensor_size (tensor_state_value S m₀ T) wt + C * Real.log (n + 1)) / g))
    fun h_loc_16306 => by
      have hc := tensor_size_sum_estimate (m₀ := m₀) F y hS hT wt h_loc_16306
      have hpos : (0 : ℝ) < #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_loc_16306 i = m}} := by
        exact_mod_cast card_pos.2 ⟨h_loc_16306, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩
      rw [← Real.exp_sum, ← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp, ← sum_div,
        le_div_iff₀ hg,
        add_mul, div_mul_cancel₀ _ hg.ne']
      linarith
  have h1 := Real.log_le_log (by positivity) key
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hg.le
  rw [mul_add, mul_div_cancel₀ _ hg.ne'] at h2
  nlinarith

end Ari_102.FiniteConfigurations.FiniteNorm

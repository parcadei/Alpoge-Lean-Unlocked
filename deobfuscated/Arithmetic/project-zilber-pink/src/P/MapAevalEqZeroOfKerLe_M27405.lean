import P.ExistsBoundedReductionOfLocalBounds_M44971

set_option autoImplicit false
namespace finite_scale_index.bounded_affine_hypersurface_realization.T
open Matrix Finset finite_scale_index.LT.R
attribute [-simp] zsmul_eq_mul
variable {n : ℕ}

def lam (n : ℕ) (i : Fin 2) : Fin (n + 1 + 3) → ℤ := fun k => if i.1 = 1 ∧ n % 2 = 0 ∧ k.1 = n + 3 then -1 else 1
def off_diagonal_entry_eq_zero (n : ℕ) (i : Fin 2) : Fin (n + 1 + 3) := ⟨if i.1 = 1 ∧ n % 2 = 0 then n + 2 else n + 3, by split_ifs <;> omega⟩
def polynomial_family_relation_of_det_bound (n : ℕ) (i : Fin 2) (a : Fin (n + 3)) : Fin (n + 1 + 3) :=
  ⟨if i.1 = 1 ∧ n % 2 = 0 ∧ a.1 = n + 2 then n + 3 else a, by split_ifs <;> omega⟩
abbrev AdjointInvariantProjector (k : Fin (n + 1 + 3)) : Prop := 1 ≤ k.1 ∧ k.1 ≤ (n + 3) / 2 * 2
def uniform_points_of_uniform_bounds (k : Fin (n + 1 + 3)) : Fin (n + 1 + 3) := ⟨if AdjointInvariantProjector k then (n + 3) / 2 * 2 + 1 - k else k, by unfold AdjointInvariantProjector; split_ifs <;> omega⟩
def map_aeval_eq_zero_of_ker_le (n : ℕ) (s : ℤ) : Fin (n + 1 + 3) → ℤ := fun k => if k.1 = 0 then s else if k.1 % 2 = 1 then 1 else -1
def LieRepresentationData (y : coefficient_family_condition_1 (n + 1 + 3)) (ξ : Fin (n + 1 + 3) → ℤ) : Prop :=
  integral_matrix_polynomial_bound (n + 1) *ᵥ ξ = (2 : ℤ) • y ∧ (ξ = 0 ∨ ξ = Pi.single 0 2 ∨ ξ = map_aeval_eq_zero_of_ker_le n 1 ∨ ξ = map_aeval_eq_zero_of_ker_le n (-1))
theorem adjacent_coordinate_formula (ξ : Fin (n + 1 + 3) → ℤ) (a : Fin (n + 1 + 3)) : (integral_matrix_polynomial_bound (n + 1) *ᵥ ξ) a =
    ξ ⟨min a (n + 2), by omega⟩ + (if a.1 = n + 3 then 1 else -1) * ξ ⟨min (a + 1) (n + 3), by omega⟩ := by
  change (_ + _) ⬝ᵥ ξ = _
  rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul]
theorem projector_involution_properties (k : Fin (n + 1 + 3)) : uniform_points_of_uniform_bounds (uniform_points_of_uniform_bounds k) = k ∧ (AdjointInvariantProjector (uniform_points_of_uniform_bounds k) ↔ AdjointInvariantProjector k) ∧ (AdjointInvariantProjector k → uniform_points_of_uniform_bounds k ≠ k) := by
  simp only [uniform_points_of_uniform_bounds, AdjointInvariantProjector, Fin.ext_iff, ne_eq]
  split_ifs <;> omega
theorem type_d_subspace_divisor_data (h : AnalyticParametrization (CartanMatrix.D (n + 1 + 3))) (x : coefficient_family_condition_1 (n + 1 + 3)) : ∃ y ∈ {y | ∃ ξ, LieRepresentationData y ξ}, SubspaceDivisorData (CartanMatrix.D (n + 1 + 3)) x y := by
  obtain ⟨e, exists_kernel_vector_or_bounded_multiplier⟩ := row_mul_eq_single_sub (n + 1)
  rw [e] at h ⊢
  obtain ⟨P, p1, -⟩ := exists_derivation_extension_of_separable (O := fun _ _ => False) (fun _ _ _ a => a.elim) ⟨h.two, h.pos, .rfl⟩ 0 exists_kernel_vector_or_bounded_multiplier
  have k : ∀ ξ η : Fin (n + 1 + 3) → ℤ, P *ᵥ x = ξ + (2 : ℤ) • η → Even (∑ i, η i) → (ξ = 0 ∨ ξ = Pi.single 0 2 ∨ ξ = map_aeval_eq_zero_of_ker_le n 1 ∨ ξ = map_aeval_eq_zero_of_ker_le n (-1)) →
      ∃ y ∈ {y | ∃ ξ, LieRepresentationData y ξ}, SubspaceDivisorData (integral_matrix_polynomial_bound (n + 1) * (integral_matrix_polynomial_bound (n + 1))ᵀ) x y := fun ξ η a ⟨c, b⟩ d => by
    obtain ⟨v, q⟩ : η ∈ LinearMap.range (integral_matrix_polynomial_bound (n + 1)).vecMulLinear := by
      convert (LinearMap.range (integral_matrix_polynomial_bound (n + 1)).vecMulLinear).add_mem (sum_mem fun i (_ : i ∈ univ) =>
        Submodule.smul_mem _ (η i) (exists_kernel_vector_or_bounded_multiplier i 0).2) (Submodule.smul_mem _ c (exists_kernel_vector_or_bounded_multiplier 0 0).1)
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, b, ← pi_eq_sum_univ' η]
      module
    exact ⟨x - integral_matrix_polynomial_bound (n + 1) *ᵥ η, ⟨ξ, by rw [smul_sub, ← p1, a, mulVec_add, mulVec_smul, add_sub_cancel_right], d⟩, v, by
      rw [sub_sub_cancel, ← mulVec_mulVec, mulVec_transpose, ← q]; rfl⟩
  have mul_106 : ∀ ξ coordinate_values : Fin (n + 1 + 3) → ℤ, coordinate_values = ξ + Pi.single 0 2 → (∀ i, ξ i % 2 = (P *ᵥ x) 0 % 2) → _ → _ → _ := fun ξ coordinate_values a b c d => by
    have q : P *ᵥ x = ξ + (2 : ℤ) • fun i => ((P *ᵥ x) i - ξ i) / 2 := funext fun i => by
      obtain ⟨v, q⟩ := (exists_kernel_vector_or_bounded_multiplier i 0).2
      have := dotProduct_mulVec v (integral_matrix_polynomial_bound (n + 1)) (P *ᵥ x)
      have := b i
      simp only [p1, q, sub_dotProduct, single_dotProduct, dotProduct_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      omega
    generalize (fun i => ((P *ᵥ x) i - ξ i) / 2) = η at q
    exact (Int.even_or_odd _).elim (k ξ η q · c) fun o => k coordinate_values (η - Pi.single 0 1) (by
      rw [q, a, smul_sub, ← Pi.single_smul]; simp) (by simpa [sum_sub_distrib] using o.sub_odd odd_one) d
  rcases Int.emod_two_eq_zero_or_one ((P *ᵥ x) 0) with q | q
  · exact mul_106 0 _ (zero_add _).symm (fun _ => q.symm) (.inl rfl) (.inr (.inl rfl))
  exact mul_106 (map_aeval_eq_zero_of_ker_le n (-1)) (map_aeval_eq_zero_of_ker_le n 1) (funext fun i => by by_cases q : i = 0 <;> simp [map_aeval_eq_zero_of_ker_le, q]) (fun i => by
    unfold map_aeval_eq_zero_of_ker_le; split_ifs <;> omega) (.inr (.inr (.inr rfl))) (.inr (.inr (.inl rfl)))
theorem pow_ratio_bounds_of_mul_eq : ∀ i, (CartanMatrix.D (n + 1 + 3)).submatrix (polynomial_family_relation_of_det_bound n i) (polynomial_family_relation_of_det_bound n i) = CartanMatrix.A (n + 3) := fun i => Matrix.ext fun a b => by
  simp only [CartanMatrix.D, CartanMatrix.A, polynomial_family_relation_of_det_bound, submatrix_apply, of_apply, Fin.ext_iff]
  split_ifs <;> omega
theorem prod_ratio_le_of_pointwise_le : ∀ i, univ.image (polynomial_family_relation_of_det_bound n i) = univ.erase (off_diagonal_entry_eq_zero n i) := fun i => Finset.ext fun k => by
  simp only [mem_image, mem_erase, mem_univ, true_and, and_true, polynomial_family_relation_of_det_bound, off_diagonal_entry_eq_zero, ne_eq, Fin.ext_iff]
  exact ⟨fun ⟨a, q⟩ => by split_ifs at * <;> omega, fun q => ⟨⟨min k (n + 2), by omega⟩, by dsimp only; split_ifs at * <;> omega⟩⟩
theorem type_d_cartan_bipartite : ∀ i j, i ≠ j → CartanMatrix.D (n + 1 + 3) i j ≠ 0 → (i ∈ ({i | min i.1 (n + 2) % 2 = 0} : Finset (Fin (n + 1 + 3))) ↔
    j ∉ ({i | min i.1 (n + 2) % 2 = 0} : Finset (Fin (n + 1 + 3)))) := fun i j d q => by
  simp only [CartanMatrix.D, of_apply, d, if_false, mem_filter, mem_univ, true_and] at q ⊢
  split_ifs at q <;> omega
theorem endpoint_pairing_formula (y : Fin (n + 1 + 3) → ℤ) : ∀ i, y ⬝ᵥ lam n i = ∑ k, (if AdjointInvariantProjector k then y k else 0) + y ⬝ᵥ Pi.single 0 1 +
    y ⬝ᵥ Pi.single (Fin.last _) (if n % 2 = 0 then 1 - 2 * (i.1 : ℤ) else 0) := fun i => by
  simp only [dotProduct, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have := i.2
  simp only [lam, AdjointInvariantProjector, Pi.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  generalize i.1 = i at *
  interval_cases i <;> split_ifs <;> first | omega | (exfalso; tauto)
theorem signed_weight_unique_mod_four {k k' : Fin (n + 1 + 3)} {ε ε' : ℤ} (a : ¬ AdjointInvariantProjector k) (a' : ¬ AdjointInvariantProjector k') (p : ε = 1 ∨ ε = -1) (p' : ε' = 1 ∨ ε' = -1)
    (c : ∀ i, (ε * lam n i k + ε' * lam n i k') % 4 = 2) : k = k' ∧ ε = ε' := by
  have := c 0; have := c 1
  simp only [lam, AdjointInvariantProjector, Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_ne_one, false_and, if_false, true_and] at *
  split_ifs at this <;> omega
set_option maxHeartbeats 400000 in
theorem root_certificate_type_d {𝓝 : Set (coefficient_family_condition_1 (n + 1 + 3))} (h : AnalyticParametrization (CartanMatrix.D (n + 1 + 3))) (l : 𝓝 ⊆ {y | ∃ ξ, LieRepresentationData y ξ})
    (z : ∀ i, ∃ y ∈ 𝓝, y ≠ 0 ∧ (n ≠ 0 ∨ ∃ ξ, LieRepresentationData y ξ ∧ lam n i ⬝ᵥ ξ = 0)) : RootEnumerationCertificate (CartanMatrix.D (n + 1 + 3)) 𝓝 := by
  obtain ⟨e, exists_kernel_vector_or_bounded_multiplier⟩ := row_mul_eq_single_sub (n + 1)
  have g1 := pow_ratio_bounds_of_mul_eq (n := n)
  have g2 := prod_ratio_le_of_pointwise_le (n := n)
  have col := type_d_cartan_bipartite (n := n)
  have lift_compatibility_of_intertwining := fun i => g2 i ▸ value_direct_sum_ge_log_card (g1 i) (by omega)
  rw [show CartanMatrix.D (n + 1 + 3) = _ from e] at h g1 lift_compatibility_of_intertwining col ⊢
  obtain ⟨P, -, p2, -⟩ := exists_derivation_extension_of_separable (O := fun _ _ => False) (fun _ _ _ a => a.elim) ⟨h.two, h.pos, .rfl⟩ 0 exists_kernel_vector_or_bounded_multiplier
  have mk : ∀ a k ε, (integral_matrix_polynomial_bound (n + 1) *ᵥ Pi.single k ε) a = (if min a.1 (n + 2) = k then ε else 0) +
      (if a.1 = n + 3 then 1 else -1) * if min (a.1 + 1) (n + 3) = k then ε else 0 := fun a k ε => by
    simp only [adjacent_coordinate_formula, Pi.single_apply, Fin.ext_iff]
  obtain ⟨s, s1, s2⟩ := h.exi_110 (o := 0) col (fun q => by simpa [q] using mk 0 0 1) fun m k ε a _ => or_iff_not_imp_left.2 fun q =>
    ⟨⟨if ε = 1 then k - 1 else k, by split_ifs <;> omega⟩, (dotProduct_single _ _ _).symm.trans ((mk _ k ε).trans (by
      simp only [Fin.ext_iff, Fin.val_zero] at q ⊢
      split_ifs <;> omega))⟩
  have l1 : ∀ i k, lam n i k = 1 ∨ lam n i k = -1 := fun i k => by unfold lam; split_ifs <;> simp
  have exists_square_decomposition_of_quartic : ∀ i k, |lam n i k| ≤ 1 := fun i k => by rcases l1 i k with q | q <;> simp [q]
  have exi_119 : ∀ i, integral_matrix_polynomial_bound (n + 1) *ᵥ lam n i = Pi.single (off_diagonal_entry_eq_zero n i) 2 := fun i => funext fun a => by
    simp only [adjacent_coordinate_formula, lam, off_diagonal_entry_eq_zero, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  have exists_affine_fourth_power_repr : ∀ i v, (v ᵥ* integral_matrix_polynomial_bound (n + 1)) ⬝ᵥ lam n i = sum_109 (univ.erase (off_diagonal_entry_eq_zero n i)) v * 2 := fun i v => by
    rw [← dotProduct_mulVec, exi_119, dotProduct_single, sum_compl_erase_eq (mem_univ _) (by simp)]
  have count_le_succ_height_mul_pi : ∀ i m k ε, Pi.single 0 1 - m ᵥ* integral_matrix_polynomial_bound (n + 1) = Pi.single k ε → 1 - sum_109 (univ.erase (off_diagonal_entry_eq_zero n i)) m * 2 = ε * lam n i k :=
    fun i m k ε a => by simpa [exists_affine_fourth_power_repr, lam] using congrArg (· ⬝ᵥ lam n i) a
  have height_succ_le_pow_two : ∀ i m, m ∈ s ∧ Even (sum_109 (univ.erase (off_diagonal_entry_eq_zero n i)) m + 0) ↔ ∃ k, Pi.single 0 1 - m ᵥ* integral_matrix_polynomial_bound (n + 1) = Pi.single k (lam n i k) :=
    fun i m => ⟨fun ⟨a, b⟩ => ((s2 m).1 a).imp fun k ⟨ε, a, c⟩ => c.trans (congrArg _ (by
      have := count_le_succ_height_mul_pi i m k ε c; have := l1 i k
      rw [Int.even_iff] at b
      rcases a with rfl | rfl <;> omega)), fun ⟨k, a⟩ => ⟨(s2 m).2 ⟨k, _, l1 i k, a⟩, by
      have := count_le_succ_height_mul_pi i m k _ a
      rw [mul_self_eq_one_iff.2 (l1 i k)] at this
      exact ⟨0, by omega⟩⟩⟩
  have base_le_threshold : ∀ i (u u' : coefficient_family_condition_1 (n + 1 + 3)), (∀ j ∈ univ.erase (off_diagonal_entry_eq_zero n i), ((integral_matrix_polynomial_bound (n + 1) * (integral_matrix_polynomial_bound (n + 1))ᵀ) *ᵥ u) j = (_ *ᵥ u') j) →
      ∃ c : ℤ, u ᵥ* integral_matrix_polynomial_bound (n + 1) - u' ᵥ* integral_matrix_polynomial_bound (n + 1) = c • lam n i ∧ (u ᵥ* integral_matrix_polynomial_bound (n + 1) - u' ᵥ* integral_matrix_polynomial_bound (n + 1)) ⬝ᵥ lam n i = c * (n + 4) :=
    fun i u u' a => by
    obtain ⟨c, q⟩ := h.exists_scaled_difference (b := lam n i ᵥ* P) (t := 4) (by simp) (fun k _ => by
      rw [← mulVec_mulVec, mulVec_transpose, p2, mulVec_smul, exi_119, ← Pi.single_smul]; rfl) (by simp) (by simp) a
    replace q := congrArg (· ᵥ* integral_matrix_polynomial_bound (n + 1)) q
    simp only [smul_vecMul, p2, sub_vecMul] at q
    generalize u ᵥ* integral_matrix_polynomial_bound (n + 1) - u' ᵥ* integral_matrix_polynomial_bound (n + 1) = w at q
    obtain rfl : w = (c / 2) • lam n i := funext fun k => by
      have : 4 * w k = c * (2 * lam n i k) := congrFun q k
      change _ = c / 2 * lam n i k
      rcases l1 i k with q | q <;> rw [q] at this ⊢ <;> omega
    exact ⟨_, rfl, by rw [smul_dotProduct, dotProduct, sum_congr rfl fun k _ => mul_self_eq_one_iff.2 (l1 i k)]; simp; omega⟩
  have h_loc_10482 : ∀ i, ∀ m ∈ s, ∀ m' ∈ s, (∀ j ∈ univ.erase (off_diagonal_entry_eq_zero n i), wt (integral_matrix_polynomial_bound (n + 1) * (integral_matrix_polynomial_bound (n + 1))ᵀ) (integral_matrix_polynomial_bound (n + 1) *ᵥ Pi.single 0 1) m j =
      wt _ _ m' j) → m = m' := fun i m a m' a' q => by
    obtain ⟨c, c1, c2⟩ := base_le_threshold i m m' fun j k => by
      rw [← h.sym, mulVec_transpose, mulVec_transpose]; exact sub_right_injective (q j k)
    obtain ⟨k, ε, b, d⟩ := (s2 m).1 a
    obtain ⟨k', ε', b', d'⟩ := (s2 m').1 a'
    have := count_le_succ_height_mul_pi i _ _ _ d; have := count_le_succ_height_mul_pi i _ _ _ d'; have := l1 i k; have := l1 i k'
    rw [sub_dotProduct, exists_affine_fourth_power_repr, exists_affine_fourth_power_repr] at c2
    have : -2 ≤ c * (n + 4) ∧ c * (n + 4) ≤ 2 := by rcases b with rfl | rfl <;> rcases b' with rfl | rfl <;> omega
    obtain rfl : c = 0 := by nlinarith [Nat.cast_nonneg (α := ℤ) n]
    exact h.inj (y := 0) (congrArg _ (sub_eq_zero.1 (c1.trans (zero_smul _ _))))
  have r1 : ∀ {y ξ}, LieRepresentationData y ξ → ∀ v, (v ᵥ* integral_matrix_polynomial_bound (n + 1)) ⬝ᵥ ξ = 2 * v ⬝ᵥ y := fun a v => by
    rw [← dotProduct_mulVec, a.1, dotProduct_smul, smul_eq_mul]
  have r2 : ∀ u : Fin (n + 1 + 3) → ℤ, u ⬝ᵥ u = 2 → ∀ k, -1 ≤ u k ∧ u k ≤ 1 := fun u a k => by
    have := (single_le_sum (f := fun k => u k * u k) (fun _ _ => mul_self_nonneg _) (mem_univ k)).trans_eq a
    constructor <;> nlinarith
  have tendsto_inv_pow_at_top_zero : ∀ i (k : Fin (n + 1 + 3)), k.1 ≤ 1 → k ∈ univ.erase (off_diagonal_entry_eq_zero n i) := fun i k a => mem_erase.2 ⟨fun q => by
    have := congrArg Fin.val q
    simp only [off_diagonal_entry_eq_zero] at this
    split_ifs at this <;> omega, mem_univ _⟩
  have add_le_mul_add_div : ∀ i, ∀ y ∈ 𝓝, y ≠ 0 → ∃ j ∈ univ.erase (off_diagonal_entry_eq_zero n i), y j ≠ 0 := fun i y a d => by
    obtain ⟨ξ, b, c⟩ := l a
    by_contra! q
    have p := (adjacent_coordinate_formula ξ 0).symm.trans (congrFun b 0)
    have p' := (adjacent_coordinate_formula ξ 1).symm.trans (congrFun b 1)
    rw [Pi.smul_apply, q _ (tendsto_inv_pow_at_top_zero i _ (by simp))] at p p'
    rcases c with rfl | rfl | rfl | rfl
    · exact d (by simpa using b.symm)
    all_goals simp [map_aeval_eq_zero_of_ker_le, Pi.single_apply, Fin.ext_iff] at p p'
  choose V v using fun k => (exists_kernel_vector_or_bounded_multiplier k (uniform_points_of_uniform_bounds k)).1
  have v1 : ∀ k u, V k ⬝ᵥ integral_matrix_polynomial_bound (n + 1) *ᵥ u = u k + u (uniform_points_of_uniform_bounds k) := fun k u => by simp [dotProduct_mulVec, v]
  have v2 : ∀ k u, u ⬝ᵥ (integral_matrix_polynomial_bound (n + 1) * (integral_matrix_polynomial_bound (n + 1))ᵀ) *ᵥ V k = (u ᵥ* integral_matrix_polynomial_bound (n + 1)) k + (u ᵥ* integral_matrix_polynomial_bound (n + 1)) (uniform_points_of_uniform_bounds k) := fun k u => by
    rw [h.bounded_polynomial_projection, ← mulVec_mulVec, mulVec_transpose, v1]
  choose W w using fun i k => show ∃ m, Pi.single 0 1 - m ᵥ* integral_matrix_polynomial_bound (n + 1) = Pi.single k (lam n i k) from (l1 i k).elim
    (fun q => (exists_kernel_vector_or_bounded_multiplier 0 k).2.imp fun m a => by simp [a, q]) fun q => (exists_kernel_vector_or_bounded_multiplier 0 k).1.imp fun m a => by simp [a, q, Pi.single_neg]
  have cd : ∀ i, #(univ : Finset (Fin (n + 1 + 3))) = #{m ∈ s | Even (sum_109 (univ.erase (off_diagonal_entry_eq_zero n i)) m + 0)} := fun i =>
    card_bij (fun k _ => W i k) (fun k _ => mem_filter.2 ((height_succ_le_pow_two i _).2 ⟨k, w i k⟩)) (fun k _ k' _ q => by_contra fun d => by
      have := congrFun ((w i k).symm.trans (q ▸ w i k')) k
      rcases l1 i k with q | q <;> simp [d, q] at this) fun m a => ((height_succ_le_pow_two i m).1 (mem_filter.1 a)).imp fun k b =>
        ⟨mem_univ _, h.inj ((w i k).trans b.symm)⟩
  refine ⟨_, s, _, fun i => univ.erase (off_diagonal_entry_eq_zero n i), (univ.filter AdjointInvariantProjector).image V, fun _ => 0, s1, ⟨fun i => ⟨subset_univ _, lift_compatibility_of_intertwining i⟩,
    forall_mem_image.2 fun k a => ?_, fun i u _ _ a _ b => ⟨a.1, fun j q => ?_⟩, fun u _ _ a _ b => ?_, fun i => (z i).imp fun y a =>
    ⟨a.1, add_le_mul_add_div i y a.1 a.2.1, fun u u' b b' q => ?_⟩⟩, fun y a => ?_, (cd 0).symm.trans (cd 1), ⟨0, 1, one_pos, fun i => ⟨tendsto_inv_pow_at_top_zero i 0 zero_le_one,
      card_eq_one.2 ⟨0, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨s1.z.1, by simp [sum_109], by
      simpa [wt] using mk 0 0 1⟩, fun m a => ?_⟩⟩⟩⟩, .inr fun m a m' a' b c => ?_, fun i => ⟨_, polynomial_family_relation_of_det_bound n i, ∅, (by
      rw [g2]; exact h.triv (lift_compatibility_of_intertwining i) ((z i).imp fun y a => ⟨a.1, add_le_mul_add_div i y a.1 a.2.1⟩)), ⟨g1 i, by omega, fun a => g2 i ▸ mem_image_of_mem _ (mem_univ a)⟩,
      ⟨0, s1.z.1, by simp [sum_109], fun a => ?_⟩, fun m a m' a' q => h_loc_10482 i m a m' a' q ▸ ⟨_, rfl⟩, fun _ _ m a m' a' _ _ b b' =>
      h_loc_10482 i m a m' a' (g2 i ▸ forall_mem_image.2 fun k _ => (b k).trans (b' k).symm) ▸ rfl⟩⟩
  · replace a := (mem_filter.1 a).2
    have d := (projector_involution_properties k).2.2 a
    refine ⟨projector_data_of_norm_sq_two (by simp [v2, v, d, d.symm]), fun y b => ?_, fun i => ⟨0, ?_⟩, forall_mem_image.2 fun k' _ q => ?_⟩
    · obtain ⟨ξ, b, c⟩ := l b
      have := v1 k ξ
      rw [b, dotProduct_smul, smul_eq_mul] at this
      rcases c with rfl | rfl | rfl | rfl <;> simp only [map_aeval_eq_zero_of_ker_le, uniform_points_of_uniform_bounds, AdjointInvariantProjector, Pi.zero_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero] at this a <;>
        (try split_ifs at this) <;> omega
    · have := exists_affine_fourth_power_repr i (V k)
      simp only [v, add_dotProduct, single_dotProduct, lam, uniform_points_of_uniform_bounds, AdjointInvariantProjector] at this a
      split_ifs at this <;> omega
    have bracket_quadratic_form_le : k' ≠ k := fun o => q (o ▸ rfl)
    have definable_formula_exists_arrays : k' ≠ uniform_points_of_uniform_bounds k := fun o => q (h.inj (y := 0) (by rw [v, v, o, (projector_involution_properties k).1, add_comm (Pi.single k 1)]))
    have eva_104 : uniform_points_of_uniform_bounds k' ≠ k := fun o => definable_formula_exists_arrays (by rw [← o, (projector_involution_properties k').1])
    have definable_exists_finite_coefficient_data : uniform_points_of_uniform_bounds k' ≠ uniform_points_of_uniform_bounds k := fun o => bracket_quadratic_form_le (by rw [← (projector_involution_properties k).1, ← o, (projector_involution_properties k').1])
    simp [v2, v, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data]
  · have := abs_le.1 ((norm_map_det_le_factorial_mul_pow (exists_square_decomposition_of_quartic i)).trans_eq ((gram_quadratic_form_eq_dot u).symm.trans a.1))
    rw [exists_affine_fourth_power_repr, Int.even_iff, sum_compl_erase_eq (mem_univ _) a.2] at *
    rw [show j = off_diagonal_entry_eq_zero n i by simpa using q]
    omega
  · have p := r2 _ ((gram_quadratic_form_eq_dot u).symm.trans a.1)
    have q := fun i => exists_affine_fourth_power_repr i u
    replace b := fun k m => (v2 k u).symm.trans (b _ (mem_image_of_mem V (mem_filter.2 ⟨mem_univ k, m⟩)))
    generalize u ᵥ* integral_matrix_polynomial_bound (n + 1) = y at p q b
    have t : ∑ k, (if AdjointInvariantProjector k then y k else 0) + ∑ k, (if AdjointInvariantProjector k then y k else 0) = 0 := by
      nth_rw 1 [← Equiv.sum_comp (Function.Involutive.toPerm uniform_points_of_uniform_bounds fun k => (projector_involution_properties k).1), ← sum_add_distrib]
      exact sum_eq_zero fun k _ => by
        change ite (AdjointInvariantProjector (uniform_points_of_uniform_bounds k)) (y (uniform_points_of_uniform_bounds k)) 0 + _ = 0
        have := (projector_involution_properties k).2.1; have := b k
        split_ifs <;> omega
    have := endpoint_pairing_formula y 0; have := endpoint_pairing_formula y 1; have := p 0; have := p (Fin.last _)
    simp only [q, dotProduct_single, Fin.exists_fin_two, Int.even_iff, Fin.val_zero, Fin.val_one] at *
    split_ifs at * <;> omega
  · obtain ⟨c, c1, c2⟩ := base_le_threshold i u u' q
    obtain ⟨ξ, p, d⟩ : ∃ ξ, LieRepresentationData y ξ ∧ c * lam n i ⬝ᵥ ξ = 0 := a.2.2.elim (fun d => (l a.1).imp fun ξ p => ⟨p, by
      have f : ∀ u, u = 0 ∨ ArithmeticProjectorData (integral_matrix_polynomial_bound (n + 1) * (integral_matrix_polynomial_bound (n + 1))ᵀ) univ u → |(u ᵥ* integral_matrix_polynomial_bound (n + 1)) ⬝ᵥ lam n i| ≤ 2 := fun u b =>
        b.elim (fun o => by simp [o]) fun b => (norm_map_det_le_factorial_mul_pow (exists_square_decomposition_of_quartic i)).trans_eq ((gram_quadratic_form_eq_dot u).symm.trans b.1)
      have := abs_le.1 (f u b); have := abs_le.1 (f u' b')
      have : (1 : ℤ) ≤ n := by omega
      rw [sub_dotProduct] at c2
      rw [show c = 0 by nlinarith, zero_mul]⟩) (Exists.imp fun ξ p => ⟨p.1, by rw [p.2, mul_zero]⟩)
    rw [← smul_eq_mul, ← smul_dotProduct, ← c1, sub_dotProduct, r1 p, r1 p] at d
    omega
  · obtain ⟨ξ, p⟩ := l a
    refine ⟨fun u b => ?_, min (ξ 0) 0, fun i m b c => ?_⟩
    · have q := r1 p u
      have b := (gram_quadratic_form_eq_dot u).symm.trans b.1
      have := r2 _ b 0
      have f : ∀ s : ℤ, |s| ≤ 1 → _ := fun s d => abs_le.1 ((norm_map_det_le_factorial_mul_pow (ξ := map_aeval_eq_zero_of_ker_le n s) fun k => by unfold map_aeval_eq_zero_of_ker_le; split_ifs <;> simp [d]).trans_eq b)
      have := f 1 (by simp); have := f (-1) (by simp)
      rcases p.2 with rfl | rfl | rfl | rfl <;> simp only [dotProduct_zero, dotProduct_single, abs_le] at * <;> omega
    obtain ⟨k, q⟩ := (height_succ_le_pow_two i m).1 ⟨b, c⟩
    have := congrArg (· ⬝ᵥ ξ) q
    simp only [sub_dotProduct, single_dotProduct, r1 p] at this
    rcases p.2 with rfl | rfl | rfl | rfl <;> simp only [map_aeval_eq_zero_of_ker_le, lam, Pi.zero_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero, if_true] at this ⊢ <;>
      split_ifs at this <;> omega
  · obtain ⟨a, b, c⟩ := mem_filter.1 a
    obtain ⟨k, q⟩ := (height_succ_le_pow_two i m).1 ⟨a, b⟩
    rw [weight_gram_mul_vec, q, mk] at c
    obtain rfl : k = 0 := Fin.ext (by
      simp only [lam, Fin.val_zero, Nat.zero_min, show ¬ 0 = n + 3 by omega, show min (0 + 1) (n + 3) = 1 by omega, if_false] at c ⊢
      split_ifs at c <;> omega)
    exact h.inj (q.trans (by simp [lam]))
  · obtain ⟨k, ε, p, q⟩ := (s2 m).1 a
    obtain ⟨k', ε', p', q'⟩ := (s2 m').1 a'
    simp only [weight_gram_mul_vec, q, q', forall_mem_image, v1, mem_filter, mem_univ, true_and] at b
    obtain ⟨rfl, rfl⟩ := signed_weight_unique_mod_four (k := k) (k' := k') (fun o => by rcases p with rfl | rfl <;> simpa [(projector_involution_properties k).2.2 o] using (b o).1)
      (fun o => by rcases p' with rfl | rfl <;> simpa [(projector_involution_properties k').2.2 o] using (b o).2) p p' fun i => by
        have := count_le_succ_height_mul_pi i _ _ _ q; have := count_le_succ_height_mul_pi i _ _ _ q'; have := Int.even_iff.1 (c i)
        omega
    exact h.inj (q.trans q'.symm)
  simp only [wt, zero_vecMul, sub_zero, mk, polynomial_family_relation_of_det_bound, Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | contradiction
theorem type_d_matrix_family_condition {𝓜 : Set (coefficient_family_condition_1 (n + 1 + 3))} (h : AnalyticParametrization (CartanMatrix.D (n + 1 + 3))) (m : ∀ μ ∈ 𝓜, LabelledRowArray (CartanMatrix.D (n + 1 + 3)) μ)
    (z : ∃ x ∈ 𝓜, x ≠ 0) : integer_matrix_family_condition (CartanMatrix.D (n + 1 + 3)) 𝓜 := by
  rcases eq_or_ne n 0 with rfl | d
  swap
  · exact scale_upper_bound _ (fun x _ => type_d_subspace_divisor_data h x) fun 𝓝 l c => root_certificate_type_d h l fun _ => (h.eval_ne_zero_iff_eventually m z c).imp fun _ a => ⟨a.1, a.2, .inl d⟩
  have a : ∀ 𝓜 : Set (coefficient_family_condition_1 4), (∀ i : Fin 2, ∃ x ∈ 𝓜, (x 0 + x 2) % 2 = i ∧ (x 0 + x 3) % 2 = 1 - i) → integer_matrix_family_condition (CartanMatrix.D 4) 𝓜 :=
    fun 𝓜 k => scale_upper_bound _ (fun x _ => type_d_subspace_divisor_data h x) fun 𝓝 l c => root_certificate_type_d h l fun i => by
      obtain ⟨x, a, b⟩ := k i
      obtain ⟨y, p, q⟩ := c x a
      obtain ⟨ξ, u, v⟩ := l p
      have q := range_subset_slice_closure.1 q
      have f := fun j => (adjacent_coordinate_formula ξ j).symm.trans (congrFun u j)
      have pair_eq_code_of_equality := f 0; have f2 := f 2; have map_ring_bifiltration_exp_mul_exp := f 3
      refine ⟨y, p, fun o => by simp [o] at q; omega, .inr ⟨ξ, ⟨u, v⟩, ?_⟩⟩
      fin_cases i <;> rcases v with rfl | rfl | rfl | rfl <;> first | decide | (simp [map_aeval_eq_zero_of_ker_le] at pair_eq_code_of_equality f2 map_ring_bifiltration_exp_mul_exp b; omega)
  have t : ∀ e : Fin 4 ≃ Fin 4, (CartanMatrix.D 4).submatrix e e = CartanMatrix.D 4 → ∀ i j k, e 0 = i ∧ e 2 = j ∧ e 3 = k →
      ¬ integer_matrix_family_condition (CartanMatrix.D 4) 𝓜 → (∃ x ∈ 𝓜, (x i + x j) % 2 ≠ 0) ∧ ∀ x ∈ 𝓜, ∀ y ∈ 𝓜,
        ¬ (((x i + x j) % 2 = 0 ∧ (x i + x k) % 2 = 1) ∧ (y i + y j) % 2 = 1 ∧ (y i + y k) % 2 = 0) := by
    rintro e q _ _ _ ⟨rfl, rfl, rfl⟩ c
    exact ⟨by_contra fun o => c (is_transcendence_basis_reindex e (q.symm ▸ type_d_four_family_of_even_parity h (Set.forall_mem_image.2 fun x a => q ▸ (m x a).chain_of_injective_reindexing e)
      (let ⟨x, a, d⟩ := z; ⟨_, ⟨x, a, rfl⟩, fun o => d (funext fun i => by simpa using congrFun o (e.symm i))⟩)
      (Set.forall_mem_image.2 fun x a => by_contra fun d => o ⟨x, a, d⟩))), fun x p y p' o => c (is_transcendence_basis_reindex e (q.symm ▸ a _
      (Fin.forall_fin_two.2 ⟨⟨_, ⟨x, p, rfl⟩, o.1⟩, _, ⟨y, p', rfl⟩, o.2⟩)))⟩
  by_contra c
  obtain ⟨⟨x, x1, deformed_anticommutator⟩, p⟩ := t (.refl _) rfl 0 2 3 (by decide) c
  obtain ⟨⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩, q⟩ := t (.swap 0 3) (by decide) 3 2 0 (by decide) c
  obtain ⟨⟨w, tez_100, twm_100⟩, -⟩ := t (.swap 2 3) (by decide) 0 3 2 (by decide) c
  obtain ⟨-, u⟩ := t (.swap 0 2) (by decide) 2 0 3 (by decide) c
  have := p w tez_100 x x1; have := q w tez_100 x x1; have := q x x1 y mixed_anticommutator_eq_scaled_delta; have := u y mixed_anticommutator_eq_scaled_delta x x1
  omega

end finite_scale_index.bounded_affine_hypersurface_realization.T

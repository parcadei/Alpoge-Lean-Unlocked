import P.AnalyticAtOfLocalCondition_M59094
import P.ExistsMaximalIdealOfValuation_M94415
import P.FieldRangeLeOfRatiosGenerate_M17013

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {K : Type} [Field K] {𝒢 : Set (Matrix ι ι K)} {n n' a a' : Matrix ι ι K}
structure NormalizedWeightCoordinates (𝒢 : Set (Matrix ι ι K)) (n n' : Matrix ι ι K) : Prop where
  m : n ∈ Algebra.adjoin K 𝒢
  m' : n' ∈ Algebra.adjoin K 𝒢
  i : n * n' = 1
  g : ∀ g ∈ 𝒢, n * g * n' ∈ 𝒢 ∧ n' * g * n ∈ 𝒢
theorem NormalizedWeightCoordinates.symm (h : NormalizedWeightCoordinates 𝒢 n n') : NormalizedWeightCoordinates 𝒢 n' n := ⟨h.m', h.m, mul_eq_one_comm.1 h.i, fun g m => (h.g g m).symm⟩
theorem NormalizedWeightCoordinates.mul (h : NormalizedWeightCoordinates 𝒢 n n') (k : NormalizedWeightCoordinates 𝒢 a a') : NormalizedWeightCoordinates 𝒢 (n * a) (a' * n') :=
  ⟨mul_mem h.m k.m, mul_mem k.m' h.m', by rw [mul_assoc, ← mul_assoc a, k.i, one_mul, h.i], fun g m => by
    simpa only [mul_assoc] using And.intro (h.g _ (k.g g m).1).1 (k.g _ (h.g g m).2).2⟩
theorem normalized_coordinates_of_unit (h : a ∈ ind_102 (Algebra.adjoin K 𝒢)) (h' : a' ∈ Algebra.adjoin K 𝒢) (e : a * a' = 1) : NormalizedWeightCoordinates 𝒢 a a' :=
  ⟨h.1, h', e, fun g m => by
    have := h.2 g (Algebra.subset_adjoin m)
    rw [mul_assoc a', this, ← mul_assoc, mul_eq_one_comm.1 e, ← this, mul_assoc, e, mul_one, one_mul]; exact ⟨m, m⟩⟩
theorem NormalizedWeightCoordinates.is_algebraic_of_mem_adjoin_1 (h : NormalizedWeightCoordinates 𝒢 n n') {o : Matrix ι ι K} (m : o ∈ Submonoid.closure 𝒢) : n * o * n' ∈ Submonoid.closure 𝒢 := by
  induction m using Submonoid.closure_induction with
  | mem g m => exact Submonoid.subset_closure (h.g g m).1
  | one => rw [mul_one, h.i]; exact one_mem _
  | mul x y _ _ a b => simpa only [mul_assoc, ← mul_assoc n' n, h.symm.i, one_mul] using mul_mem a b
structure OrthogonalIdempotentDecomposition (A : Subalgebra K (Matrix ι ι K)) {Λ : Type} [Fintype Λ] (ε : Λ → Matrix ι ι K) : Prop where
  card : Fintype.card Λ ≤ Fintype.card ι
  sum : ∑ i, ε i = 1
  pm : ∀ i, lie_coordinate_transform A (ε i)
  mul_vec_eq_zero_iff_of_intertwining : Pairwise fun i j => ε i * ε j = 0
theorem exists_orthogonal_idempotent_decomposition [CharZero K] (A : Subalgebra K (Matrix ι ι K)) : ∃ (Λ : Type) (_ : Fintype Λ) (ε : Λ → Matrix ι ι K), OrthogonalIdempotentDecomposition A ε := by
  by_cases z : (1 : Matrix ι ι K) = 0
  · exact ⟨Empty, inferInstance, nofun, by simp, by rw [z]; exact Finset.sum_of_isEmpty _, nofun, nofun⟩
  obtain ⟨Λ, _, ε, a, b, c, d⟩ := exists_idempotent_of_prime_components _ 1 (one_mem (ind_102 A)) (one_mul 1) z trace_one
  exact ⟨Λ, inferInstance, ε, a, b, fun i => (c i).1, d⟩
end
variable {l : ℕ} [Fact l.Prime] {𝒢 : Set (Matrix ι ι ℚ_[l])} {n n' a a' x y e : Matrix ι ι ℚ_[l]}
theorem NormalizedWeightCoordinates.eval_ne_zero_iff_eventually (h : NormalizedWeightCoordinates 𝒢 n n') (p : lie_coordinate_transform (Algebra.adjoin ℚ_[l] 𝒢) e) : (n * e + (1 - e)).det ≠ 0 :=
  (det_pair_ne_zero p h.m' (by rw [h.i, one_mul])).1
theorem NormalizedWeightCoordinates.exists_fixed_tripotent_of_idempotent (h : NormalizedWeightCoordinates 𝒢 n n') (k : NormalizedWeightCoordinates 𝒢 a a') (p : lie_coordinate_transform (Algebra.adjoin ℚ_[l] 𝒢) e) : value_group_bound_le e (n * a) = value_group_bound_le e n + value_group_bound_le e a :=
  value_group_bound_mul p k.m (h.eval_ne_zero_iff_eventually p) (k.eval_ne_zero_iff_eventually p)
theorem factor_quotient_derivative {c : ℚ_[l]} (h : c ∈ PadicInt.subring l) (m : x ∈ padic_matrix_subring l) : c • x ∈ padic_matrix_subring l :=
  fun i j => (PadicInt.subring l).mul_mem h (m i j)
def padic_matrix_set_transform (𝒢 : Set (Matrix ι ι ℚ_[l])) : Set (Matrix ι ι ℚ_[l]) := {n | (∃ n', NormalizedWeightCoordinates 𝒢 n n') ∧ Int_100 n}
structure LocalMatrixAlgebraData (𝒢 : Set (Matrix ι ι ℚ_[l])) {Λ : Type} [Fintype Λ] (ε : Λ → Matrix ι ι ℚ_[l]) : Prop where
  id : OrthogonalIdempotentDecomposition (Algebra.adjoin ℚ_[l] 𝒢) ε
  du : ∃ b b' : ι × ι → Matrix ι ι ℚ_[l], IsTraceDualFrame (Algebra.adjoin ℚ_[l] 𝒢).toSubmodule b b'
  norm_sq_mul_pow_le_sum_of_squares : ∃ s : ℕ, ∀ o ∈ Submonoid.closure 𝒢, bounded_complexity_polynomial_locus s o
variable {Λ : Type} [Fintype Λ] {ε : Λ → Matrix ι ι ℚ_[l]} (L : LocalMatrixAlgebraData 𝒢 ε)
include L
theorem LocalMatrixAlgebraData.exists_uniform_lattice_bound_1 : ∃ s : ℕ, ∀ n n', NormalizedWeightCoordinates 𝒢 n n' → (∀ i, 0 ≤ value_group_bound_le (ε i) n) → bounded_complexity_polynomial_locus s n := by
  obtain ⟨b, b', d⟩ := L.du
  obtain ⟨s₀, o⟩ := L.norm_sq_mul_pow_le_sum_of_squares
  choose s h using fun i => exists_uniform_congruence_of_span (L.id.pm i) d (Algebra.adjoin_eq_span _ _) s₀
  refine ⟨∑ i, s i, fun n n' k v => ?_⟩
  rw [bounded_complexity_polynomial_locus, ← mul_one n, ← L.id.sum, Finset.mul_sum, Finset.smul_sum]
  exact sum_mem fun i m => candidate_span_mono (h i n k.m n' k.m' k.i (fun a m => o _ (k.is_algebraic_of_mem_adjoin_1 m)) (v i))
    (Int.ofNat_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) m))
theorem LocalMatrixAlgebraData.exists_simple_lie_algebra_realization (h : NormalizedWeightCoordinates 𝒢 n n') : Int_100 n ↔ ∀ i, 0 ≤ value_group_bound_le (ε i) n := by
  refine ⟨fun k i => value_group_bound_nonneg (L.id.pm i) h.m (h.eval_ne_zero_iff_eventually (L.id.pm i)) k, fun v => L.exists_uniform_lattice_bound_1.imp fun s b k => ?_⟩
  suffices H : NormalizedWeightCoordinates 𝒢 (n ^ k) (n' ^ k) ∧ ∀ i, 0 ≤ value_group_bound_le (ε i) (n ^ k) from b _ _ H.1 H.2
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact ⟨normalized_coordinates_of_unit (one_mem _) (one_mem _) (one_mul 1), fun i => by simp [value_group_bound_le]⟩
  | succ k ih =>
    rw [pow_succ, pow_succ']
    exact ⟨ih.1.mul h, fun i => by rw [ih.1.exists_fixed_tripotent_of_idempotent h (L.id.pm i)]; exact add_nonneg (ih.2 i) (v i)⟩
theorem LocalMatrixAlgebraData.compare_compatible_matrix_images : ∃ s : ℕ, ∀ x ∈ Submonoid.closure (𝒢 ∪ padic_matrix_set_transform 𝒢), bounded_complexity_polynomial_locus s x := by
  obtain ⟨s, b⟩ := L.exists_uniform_lattice_bound_1
  obtain ⟨s₀, o⟩ := L.norm_sq_mul_pow_le_sum_of_squares
  have n1 : NormalizedWeightCoordinates 𝒢 1 1 ∧ ∀ i, 0 ≤ value_group_bound_le (ε i) 1 := ⟨normalized_coordinates_of_unit (one_mem _) (one_mem _) (one_mul 1), fun i => by simp [value_group_bound_le]⟩
  refine ⟨s + s₀, fun x m => ?_⟩
  obtain ⟨n, n', h, w, k, rfl⟩ : ∃ n n', (NormalizedWeightCoordinates 𝒢 n n' ∧ ∀ i, 0 ≤ value_group_bound_le (ε i) n) ∧ ∃ w ∈ Submonoid.closure 𝒢, x = n * w := by
    induction m using Submonoid.closure_induction with
    | mem g m =>
      obtain m | ⟨⟨n', a⟩, c⟩ := m
      exacts [⟨1, 1, n1, g, Submonoid.subset_closure m, (one_mul g).symm⟩, ⟨g, n', ⟨a, (L.exists_simple_lie_algebra_realization a).1 c⟩, 1, one_mem _, (mul_one g).symm⟩]
    | one => exact ⟨1, 1, n1, 1, one_mem _, (one_mul 1).symm⟩
    | mul x y _ _ a c =>
      obtain ⟨n, n', h, w, k, rfl⟩ := a
      obtain ⟨u, u', h', w', k', rfl⟩ := c
      exact ⟨_, _, ⟨h.1.mul h'.1, fun i => by rw [h.1.exists_fixed_tripotent_of_idempotent h'.1 (L.id.pm i)]; exact add_nonneg (h.2 i) (h'.2 i)⟩, _,
        mul_mem (h'.1.symm.is_algebraic_of_mem_adjoin_1 k) k', by simp only [mul_assoc, ← mul_assoc u u', h'.1.i, one_mul]⟩
  exact_mod_cast bounded_complexity_mul (b n n' h.1 h.2) (o w k)
theorem LocalMatrixAlgebraData.exists_multiple_of_eigenvalue_mem : ∃ f : Matrix ι ι ℚ_[l] → Fin (Fintype.card ι) → Fin (Fintype.card ι + 1), ∀ n n' u u', NormalizedWeightCoordinates 𝒢 n n' → NormalizedWeightCoordinates 𝒢 u u' →
    f n = f u → ∃ a ∈ ind_102 (Algebra.adjoin ℚ_[l] 𝒢), ∃ k', a * (n * u') * k' = 1 ∧ a * (n * u') ∈ padic_matrix_set_transform 𝒢 ∧ k' ∈ padic_matrix_set_transform 𝒢 := by
  classical
  choose d d0 d1 _ d2 using fun i => exists_trace_valuation_shift (L.id.pm i)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (L.id.card.trans_eq (Fintype.card_fin _).symm)
  have r : ∀ i (t : ℤ), 0 ≤ t % d i ∧ t % d i < d i := fun i t =>
    ⟨Int.emod_nonneg _ (by have := d0 i; omega), Int.emod_lt_of_pos _ (by have := d0 i; omega)⟩
  refine ⟨fun n => Function.extend j (fun i => ⟨(value_group_bound_le (ε i) n % d i).toNat, by have := r i (value_group_bound_le (ε i) n); have := d1 i; omega⟩) 0,
    fun n n' u u' h k e => ?_⟩
  have w := h.mul k.symm
  have : ∀ i, ∃ t : ℤ, value_group_bound_le (ε i) (n * u') = d i * t := fun i => by
    have := congrFun e (j i)
    simp only [j.injective.extend_apply, Fin.mk.injEq] at this
    rw [h.exists_fixed_tripotent_of_idempotent k.symm (L.id.pm i), eq_neg_of_add_eq_zero_right (value_add_eq_zero_of_inverse (L.id.pm i) k.m' (by rw [k.i, one_mul])), ← sub_eq_add_neg]
    exact Int.ModEq.dvd (by have := r i (value_group_bound_le (ε i) n); have := r i (value_group_bound_le (ε i) u); unfold Int.ModEq; omega)
  choose t ht using this
  have c : ∀ c : Λ → ℚ_[l], ∑ i, c i • ε i ∈ ind_102 (Algebra.adjoin ℚ_[l] 𝒢) ∧ ∀ i, (∑ i, c i • ε i) * ε i = c i • ε i := fun c =>
    ⟨sum_mem fun i _ => Subalgebra.smul_mem _ (L.id.pm i).1 _, fun i => by
      rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ n => by rw [smul_mul_assoc, L.id.mul_vec_eq_zero_iff_of_intertwining n, smul_zero]) (by simp),
        smul_mul_assoc, (L.id.pm i).2.1]⟩
  have q := (normalized_coordinates_of_unit (c fun i => l ^ (-t i)).1 (c fun i => l ^ t i).1.1 (by
    rw [Finset.mul_sum, ← L.id.sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm, (c _).2, smul_smul, ← zpow_add₀ analytic_at_of_local_condition, add_neg_cancel, _root_.zpow_zero, one_smul])).mul w
  have z : ∀ i, value_group_bound_le (ε i) ((∑ i, (l : ℚ_[l]) ^ (-t i) • ε i) * (n * u')) = 0 := fun i => by
    rw [value_group_bound_le, ← (c _).1.2 _ w.m, mul_assoc, (c _).2, mul_smul_comm, ← smul_mul_assoc, ← value_group_bound_le, (d2 i _ _ w.m (w.eval_ne_zero_iff_eventually (L.id.pm i))).2, ht]
    ring
  exact ⟨_, (c _).1, _, q.i, ⟨⟨_, q⟩, (L.exists_simple_lie_algebra_realization q).2 fun i => (z i).ge⟩, ⟨_, q.symm⟩, (L.exists_simple_lie_algebra_realization q.symm).2 fun i => by
    have := value_add_eq_zero_of_inverse (L.id.pm i) q.m' (by rw [q.i, one_mul])
    rw [z, zero_add] at this; exact this.ge⟩
variable (G : ∀ ⦃x⦄, x ∈ padic_matrix_set_transform 𝒢 → x ∈ padic_matrix_subring l)
include G
theorem LocalMatrixAlgebraData.admissible_polynomial_family_estimate (i : Λ) (m : x ∈ ind_102 (Algebra.adjoin ℚ_[l] 𝒢)) (n : (x * ε i + (1 - ε i)).det ≠ 0) (v : 0 ≤ value_group_bound_le (ε i) x) :
    x * ε i ∈ padic_matrix_subring l := by
  obtain ⟨b, b', d⟩ := L.du
  have p := L.id.pm i
  have k : ∀ x ∈ ind_102 (Algebra.adjoin ℚ_[l] 𝒢), (x * ε i + (1 - ε i)).det ≠ 0 → 0 ≤ value_group_bound_le (ε i) x → x * ε i + (1 - ε i) ∈ padic_matrix_subring l :=
    fun x m n v => by
      have e : (x * ε i + (1 - ε i)) * ε i = x * ε i := by rw [add_mul, sub_mul, mul_assoc, p.2.1, one_mul, sub_self, add_zero]
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := p.exi_104 d m fun z => p.2.2.1 (by
        rw [← nonsing_inv_mul_cancel_left _ (ε i) n.isUnit, e, z, mul_zero])
      have o : ∀ x ∈ ind_102 (Algebra.adjoin ℚ_[l] 𝒢), x * ε i + (1 - ε i) ∈ ind_102 (Algebra.adjoin ℚ_[l] 𝒢) := fun x m =>
        add_mem (mul_mem m p.1) (sub_mem (one_mem _) p.1)
      have q := (normalized_coordinates_of_unit (o y mixed_anticommutator_eq_scaled_delta) (o x m).1 (by rw [← mul_mem_local_subgroup p m.1, y2, p.2.1, add_sub_cancel])).symm
      refine G ⟨⟨_, q⟩, (L.exists_simple_lie_algebra_realization q).2 fun j => ?_⟩
      by_cases z : i = j
      · rwa [← z, value_group_bound_le, e]
      · rw [value_group_bound_le, add_mul, sub_mul, mul_assoc, L.id.mul_vec_eq_zero_iff_of_intertwining z]; simp
  obtain ⟨r, -, -, -, r1⟩ := exists_trace_valuation_shift p
  have u : 1 ≤ ‖(1 : ℚ_[l]) - l‖ := by
    have := Padic.nonarchimedean (1 - l : ℚ_[l]) l
    rw [sub_add_cancel, norm_one, le_max_iff] at this
    exact this.resolve_right (not_le.2 Padic.norm_p_lt_one)
  have := factor_quotient_derivative (c := (1 - l)⁻¹) ((norm_inv _).trans_le (inv_le_one_of_one_le₀ u)) (sub_mem (k x m n v)
    (k _ (Subalgebra.smul_mem _ m _) (r1 1 x m.1 n).1 (by rw [(r1 1 x m.1 n).2]; positivity)))
  rwa [add_sub_add_right_eq_sub, _root_.zpow_one, smul_mul_assoc, show x * ε i - (l : ℚ_[l]) • (x * ε i) = (1 - l : ℚ_[l]) • (x * ε i) by
    rw [sub_smul, one_smul], inv_smul_smul₀ (norm_pos_iff.1 (one_pos.trans_le u))] at this
theorem LocalMatrixAlgebraData.exists_dual_coordinate_expansion (m : x ∈ ind_102 (Algebra.adjoin ℚ_[l] 𝒢))
    (h : ∀ y ∈ ind_102 (Algebra.adjoin ℚ_[l] 𝒢), y ∈ padic_matrix_subring l → (y * x).trace ∈ PadicInt.subring l) (s : ℕ)
    (u : s = 1 ∨ ∀ i, (x * ε i + (1 - ε i)).det ≠ 0 → ∃ t : ℤ, value_group_bound_le (ε i) ((l : ℚ_[l]) ^ t • x) = 0) :
    (((Fintype.card ι).factorial * l ^ s : ℕ) : ℚ_[l]) • x ∈ padic_matrix_subring l := by
  obtain ⟨b, b', d⟩ := L.du
  rw [← mul_one x, ← L.id.sum, Finset.mul_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  by_cases z : x * ε i = 0
  · rw [z, smul_zero]; exact zero_mem _
  have p := L.id.pm i
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := p.exi_104 d m z
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ := exists_trace_valuation_shift p
  have e : y * x * ε i = ε i := by rw [y2, p.2.1]
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := det_pair_ne_zero p m.1 e
  have v := value_add_eq_zero_of_inverse p m.1 e
  obtain ⟨t, t1, t2⟩ : ∃ t : ℤ, t * r + value_group_bound_le (ε i) x ≤ 0 ∧ 0 ≤ (t + s) * r + value_group_bound_le (ε i) x := by
    obtain rfl | u := u
    · have a := Int.ediv_mul_le (-value_group_bound_le (ε i) x) (show (r : ℤ) ≠ 0 by omega)
      have b := Int.lt_ediv_add_one_mul_self (-value_group_bound_le (ε i) x) (show (0 : ℤ) < r by omega)
      exact ⟨_, by linarith, by push_cast; linarith⟩
    · obtain ⟨t, a⟩ := u i power_growth_estimate_of_le_pow
      rw [(add_le_mul_add_div t x m.1 power_growth_estimate_of_le_pow).2] at a
      exact ⟨t, a.le, by nlinarith [Int.natCast_nonneg (s * r)]⟩
  have k := h _ (mul_mem (Subalgebra.smul_mem _ mixed_anticommutator_eq_scaled_delta _) p.1) (L.admissible_polynomial_family_estimate G i (Subalgebra.smul_mem _ mixed_anticommutator_eq_scaled_delta _) (add_le_mul_add_div (-t) y mixed_anticommutator_eq_scaled_delta.1 n1).1
    (by rw [(add_le_mul_add_div (-t) y mixed_anticommutator_eq_scaled_delta.1 n1).2]; linarith))
  rw [mul_assoc, ← p.1.2 x m.1, smul_mul_assoc, ← mul_assoc, e, trace_smul, r2, smul_eq_mul] at k
  obtain ⟨j, f⟩ := Nat.dvd_factorial tendsto_inv_pow_at_top_zero r1
  convert factor_quotient_derivative (mul_mem k (natCast_mem _ j)) (L.admissible_polynomial_family_estimate G i (Subalgebra.smul_mem _ m _) (add_le_mul_add_div (t + s) x m.1 power_growth_estimate_of_le_pow).1
    ((add_le_mul_add_div (t + s) x m.1 power_growth_estimate_of_le_pow).2 ▸ t2)) using 1
  rw [smul_mul_assoc, smul_smul, f, zpow_add₀ analytic_at_of_local_condition, _root_.zpow_neg, _root_.zpow_natCast]
  congr 1; have := zpow_ne_zero t (analytic_at_of_local_condition (l := l)); push_cast; field_simp
theorem LocalMatrixAlgebraData.derivation_of_leibniz_1 (P : BinaryPolynomial_1.PadicComplexValuation l) (i : Λ) (m : x ∈ ind_102 (Algebra.adjoin ℚ_[l] 𝒢)) (n : (x * ε i + (1 - ε i)).det ≠ 0)
    (h : ∀ a ∈ spectrum ℂ (x.map P.j), a ≠ 0 → ∃ t : ℤ, P.O.valuation a = P.O.valuation (l : ℂ) ^ t) :
    ∃ t : ℤ, value_group_bound_le (ε i) ((l : ℚ_[l]) ^ t • x) = 0 := by
  obtain ⟨b, b', d⟩ := L.du
  have p := L.id.pm i
  obtain ⟨r, tendsto_inv_pow_at_top_zero, -, -, add_le_mul_add_div⟩ := exists_trace_valuation_shift p
  let f : Matrix ι ι ℚ_[l] →+* Matrix ι ι ℂ := P.j.mapMatrix
  have sp : ∀ {M : Matrix ι ι ℂ} {a : ℂ} {w}, w ≠ 0 → M *ᵥ w = a • w → a ∈ spectrum ℂ M := fun wei_121 e => by
    rw [← spectrum_toLin']
    exact (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, wei_121⟩).mem_spectrum
  obtain ⟨w, wei_121, tez_100, twm_100⟩ := continuous_at_eval_of_continuous_coeff (Z := f '' ind_102 (Algebra.adjoin ℚ_[l] 𝒢)) (A := f (ε i)) (a := 1) (by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩; rw [← map_mul, b.2 A a.1, map_mul]) ⟨_, p.1, rfl⟩ (by
      obtain ⟨k, o⟩ : ∃ k, f (ε i) *ᵥ Pi.single k 1 ≠ 0 := by
        by_contra! z
        exact p.2.2.1 (Matrix.map_injective P.j.injective (show f _ = f 0 from ext_of_mulVec_single fun k => by
          rw [z, map_zero, zero_mulVec]))
      exact sp o (by rw [mulVec_mulVec, ← map_mul, p.2.1, one_smul]))
  have eigenvalue_valuation_eq_of_integral_left_mul : P.O.valuation (l : ℂ) < 1 := by
    rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
      P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, not_le]
    exact (one_lt_inv₀ (norm_pos_iff.2 analytic_at_of_local_condition)).2 Padic.norm_p_lt_one
  have v0 : P.O.valuation (l : ℂ) ≠ 0 := by simpa using (Fact.out : l.Prime).ne_zero
  have fs : ∀ (t : ℤ) M, f ((l : ℚ_[l]) ^ t • M) = (l : ℂ) ^ t • f M := fun t M => by ext; simp [f]
  have key : ∀ x ∈ ind_102 (Algebra.adjoin ℚ_[l] 𝒢), (x * ε i + (1 - ε i)).det ≠ 0 → ∀ a : ℂ, f x *ᵥ w = a • w →
      P.O.valuation a = 1 → value_group_bound_le (ε i) x ≤ 0 := fun x m n a e v => by_contra fun c => by
    have k : ∀ k : ℕ, (x ^ k * ε i + (1 - ε i)).det ≠ 0 ∧ value_group_bound_le (ε i) (x ^ k) = k * value_group_bound_le (ε i) x ∧ f (x ^ k) *ᵥ w = a ^ k • w :=
      fun k => by
        induction k with
        | zero => simp [value_group_bound_le]
        | succ k ih =>
          rw [pow_succ, value_group_bound_mul p m.1 ih.1 n, mul_mem_local_subgroup p m.1, det_mul, map_mul, ← mulVec_mulVec, e, mulVec_smul, ih.2.2, ih.2.1,
            smul_smul, pow_succ']
          exact ⟨mul_ne_zero ih.1 n, by push_cast; ring, rfl⟩
    have g := add_le_mul_add_div (-1) _ (pow_mem m r).1 (k r).1
    have g := L.admissible_polynomial_family_estimate G i (Subalgebra.smul_mem _ (pow_mem m r) _) g.1 (by rw [g.2, (k r).2.1]; nlinarith)
    have e' : f ((l : ℚ_[l]) ^ (-1 : ℤ) • x ^ r * ε i) *ᵥ w = ((l : ℂ)⁻¹ * a ^ r) • w := by
      rw [map_mul, ← mulVec_mulVec, tez_100, one_smul, fs, smul_mulVec, (k r).2.2, smul_smul, _root_.zpow_neg_one]
    obtain ⟨s, s0⟩ := Function.ne_iff.1 wei_121
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => P.O.valuation (w j)) ⟨s, Finset.mem_univ _⟩
    have : P.O.valuation ((l : ℂ)⁻¹ * a ^ r * w j) ≤ P.O.valuation (w j) := (congrArg _ (congrFun e' j)).ge.trans
      (P.O.valuation.map_sum_le fun u _ => by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((P.O.valuation_le_one_iff _).2 ((P.int _).2 (g j u)))).trans (hj u (Finset.mem_univ _)))
    rw [map_mul, map_mul, map_pow, v, one_pow, mul_one, map_inv₀, mul_le_iff_le_one_left
      (((Valuation.pos_iff _).2 s0).trans_le (hj s (Finset.mem_univ _))), inv_le_one₀ (zero_lt_iff.2 v0)] at this
    exact this.not_gt eigenvalue_valuation_eq_of_integral_left_mul
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := p.exi_104 d m fun z => p.2.2.1 (by
    rw [← nonsing_inv_mul_cancel_left _ (ε i) n.isUnit, z, zero_add, sub_mul, p.2.1, one_mul, sub_self, mul_zero])
  obtain ⟨a, complex_linear_part_basis⟩ := twm_100 _ ⟨x, m, rfl⟩
  obtain ⟨c, aeval_tower_eq_eval_map⟩ := twm_100 _ ⟨y, mixed_anticommutator_eq_scaled_delta, rfl⟩
  have ac : a * c = 1 := smul_left_injective ℂ wei_121 (by
    change _ • w = _ • w; rw [← tez_100, ← y2, map_mul, ← mulVec_mulVec, complex_linear_part_basis, mulVec_smul, aeval_tower_eq_eval_map, smul_smul])
  obtain ⟨t, ht⟩ := h a (sp wei_121 complex_linear_part_basis) (left_ne_zero_of_mul_eq_one ac)
  have e : y * x * ε i = ε i := by rw [y2, p.2.1]
  have bracket_quadratic_form_le := add_le_mul_add_div (-t) x m.1 n
  have definable_formula_exists_arrays := add_le_mul_add_div t y mixed_anticommutator_eq_scaled_delta.1 (det_pair_ne_zero p m.1 e).1
  have shifted_commutator_sandwich_eq_zero := key _ (Subalgebra.smul_mem _ m _) bracket_quadratic_form_le.1 _ (by rw [fs, smul_mulVec, complex_linear_part_basis, smul_smul])
    (by rw [map_mul, map_zpow₀, ht, ← zpow_add₀ v0, neg_add_cancel, _root_.zpow_zero])
  have mul_106 := key _ (Subalgebra.smul_mem _ mixed_anticommutator_eq_scaled_delta _) definable_formula_exists_arrays.1 _ (by rw [fs, smul_mulVec, aeval_tower_eq_eval_map, smul_smul])
    (by rw [map_mul, map_zpow₀, ← ht, ← map_mul, ac, map_one])
  exact ⟨-t, by linarith [bracket_quadratic_form_le.2, definable_formula_exists_arrays.2, value_add_eq_zero_of_inverse p m.1 e]⟩

end finite_scale_index.ClosedProjectiveEmbedding

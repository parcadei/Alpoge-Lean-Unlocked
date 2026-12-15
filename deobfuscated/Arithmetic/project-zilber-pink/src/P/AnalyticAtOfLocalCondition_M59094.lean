import P.AdjointConjugateBracketCoordinates_M27646

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {K : Type} [Field K] {A : Subalgebra K (Matrix ι ι K)}
def ind_102 (A : Subalgebra K (Matrix ι ι K)) : Subalgebra K (Matrix ι ι K) := A ⊓ Subalgebra.centralizer K (A : Set (Matrix ι ι K))
theorem exists_trace_det_of_idempotent {e : Matrix ι ι K} (h : e * e = e) : ∃ d : ℕ, e.trace = d ∧ ∀ c : K, (c • e + (1 - e)).det = c ^ d := by
  have p : LinearMap.IsProj (LinearMap.range e.toLin') e.toLin' :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  refine ⟨_, by rw [← p.trace, trace_toLin'_eq], fun c => ?_⟩
  have : (c • e + (1 - e)).toLin' = (Submodule.prodEquivOfIsCompl _ _ p.isCompl).conj ((c • LinearMap.id).prodMap LinearMap.id) := by
    rw [map_add, map_sub, map_smul, toLin'_one, ← (Submodule.prodEquivOfIsCompl _ _ p.isCompl).conj_id]
    refine (congrArg (fun f => c • f + (_ - f)) p.eq_conj_prodMap).trans ?_
    rw [← map_smul, ← map_sub, ← map_add]
    congr 1; ext <;> simp
  rw [← LinearMap.det_toLin', this, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap]
  simp
def lie_coordinate_transform (A : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) : Prop :=
  e ∈ ind_102 A ∧ e * e = e ∧ e ≠ 0 ∧ ∀ f ∈ ind_102 A, f * f = f → f * e = 0 ∨ f * e = e
theorem exists_idempotent_of_prime_components [CharZero K] (k : ℕ) : ∀ e ∈ ind_102 A, e * e = e → e ≠ 0 → e.trace = k → ∃ (Λ : Type) (_ : Fintype Λ)
    (ε : Λ → Matrix ι ι K), Fintype.card Λ ≤ k ∧ ∑ i, ε i = e ∧ (∀ i, lie_coordinate_transform A (ε i) ∧ ε i * e = ε i) ∧
      Pairwise fun i j => ε i * ε j = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro e e1 e2 e0 spe_100
  by_cases p : lie_coordinate_transform A e
  · obtain ⟨a, a0, -, a1⟩ := trace_idempotent_eq_positive_nat e2 e0
    exact ⟨Unit, inferInstance, fun _ => e, by rwa [← Nat.cast_injective (a1.symm.trans spe_100)], by simp, fun _ => ⟨p, e2⟩,
      Subsingleton.pairwise⟩
  simp only [lie_coordinate_transform, e1, e2, true_and, not_and, not_forall, not_or] at p
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := p e0
  have c := e1.2 f f1.1
  have g1 : f * e * (f * e) = f * e := by linear_combination (norm := noncomm_ring) f2 * e * e + f * e2 - f * c * e
  have lift_compatibility_of_intertwining : f * e * e = f * e := by rw [mul_assoc, e2]
  have m := mul_mem f1 e1
  generalize f * e = u at *
  have level_subgroup_of_matrix_and_polynomial : e * u = u := (m.2 e e1.1).trans lift_compatibility_of_intertwining
  have g2 : (e - u) * (e - u) = e - u := by linear_combination (norm := noncomm_ring) e2 + g1 - lift_compatibility_of_intertwining - level_subgroup_of_matrix_and_polynomial
  obtain ⟨a, a0, -, a1⟩ := trace_idempotent_eq_positive_nat g1 map_ring_bifiltration_exp_mul_exp
  obtain ⟨b, exi_122, -, evr_100⟩ := trace_idempotent_eq_positive_nat g2 (sub_ne_zero.2 (Ne.symm lie_bracket_matrix_intertwine))
  obtain rfl : k = a + b := Nat.cast_injective (R := K) (by rw [Nat.cast_add, ← spe_100, ← a1, ← evr_100, trace_sub, add_sub_cancel])
  obtain ⟨Λ, _, ε, h1, h2, h3, h4⟩ := ih a (by omega) u m g1 map_ring_bifiltration_exp_mul_exp a1
  obtain ⟨Λ', _, ε', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := ih b (by omega) _ (sub_mem e1 m) g2 (sub_ne_zero.2 (Ne.symm lie_bracket_matrix_intertwine)) evr_100
  have o : ∀ i j, ε i * ε' j = 0 := fun i j => by
    rw [← (h3 i).2, ← (ad_mul_vec_eq_inclusion_mul_ad_mul_projection j).2, ← (ad_mul_vec_eq_inclusion_mul_ad_mul_projection j).1.1.2 _ (sub_mem e1 m).1, mul_assoc, ← mul_assoc u, mul_sub, lift_compatibility_of_intertwining, g1]; simp
  refine ⟨Λ ⊕ Λ', inferInstance, Sum.elim ε ε', by rw [Fintype.card_sum]; omega, by simp [h2, mul_106], ?_, ?_⟩
  · rintro (i | i)
    · exact ⟨(h3 i).1, show ε i * e = ε i by rw [← (h3 i).2, mul_assoc, lift_compatibility_of_intertwining]⟩
    · exact ⟨(ad_mul_vec_eq_inclusion_mul_ad_mul_projection i).1, show ε' i * e = ε' i by rw [← (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i).2, mul_assoc, sub_mul, lift_compatibility_of_intertwining, e2]⟩
  · rintro (i | i) (j | j) n
    exacts [h4 fun z => n (congrArg _ z), o i j, ((h3 j).1.1.2 _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i).1.1.1).trans (o j i), scaled_product_le_scaled_sq fun z => n (congrArg _ z)]
variable {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι K} (d : IsTraceDualFrame A.toSubmodule b b') {e : Matrix ι ι K} (p : lie_coordinate_transform A e)
include d p
theorem lie_coordinate_transform.exi_104 {x : Matrix ι ι K} (m : x ∈ ind_102 A) (n : x * e ≠ 0) : ∃ y ∈ ind_102 A, y * x = e := by
  obtain ⟨f, y, f1, mixed_anticommutator_eq_scaled_delta, -, f2, map_ring_bifiltration_exp_mul_exp, y2⟩ := d.lie_representation_subquotient m.1 m.2
  refine ⟨e * y, mul_mem p.1 mixed_anticommutator_eq_scaled_delta, ?_⟩
  rw [mul_assoc, y2, mul_sub, f1.2 e p.1.1, (p.2.2.2 f f1 f2).resolve_right fun z => n (by
    rw [← z, ← mul_assoc, map_ring_bifiltration_exp_mul_exp, zero_mul]), mul_one, sub_zero]
theorem lie_coordinate_transform.pol_102 [CharZero K] {x y : Matrix ι ι K} (m : x ∈ A) (x1 : x * e = x) (mixed_anticommutator_eq_scaled_delta : e * y = y) (h : ∀ a ∈ A, x * a * y = 0) :
    x = 0 ∨ y = 0 := by
  obtain ⟨w, tez_100, -, analytic_tensor_entry⟩ := d.sum_imaginary_smul_eq
  refine or_iff_not_imp_right.2 fun n => d.faithful_killing_representation m fun a k => ?_
  have c : ∑ j, b j * (w * a * x) * b' j ∈ ind_102 A :=
    ⟨sum_mem fun j _ => mul_mem (mul_mem (d.m' j).1 (mul_mem (mul_mem tez_100 k) m)) (d.m' j).2, fun _ k => d.exists_common_valuation_denominator k _⟩
  have := d.trace_sum_mul_of_commute (w * a * x) e p.1.2
  have z0 : (∑ j, b j * (w * a * x) * b' j) * e = 0 := by_contra fun z => n (by
    obtain ⟨u, -, k⟩ := p.exi_104 d c z
    rw [← mixed_anticommutator_eq_scaled_delta, ← k, mul_assoc, Finset.sum_mul]
    simp only [mul_assoc, ← mul_assoc x, h _ (d.m' _).2, mul_zero, Finset.sum_const_zero])
  rw [z0, trace_zero, ← mul_assoc, mul_assoc _ x, x1, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 analytic_tensor_entry, one_mul, trace_mul_comm] at this
  exact this.symm
end
variable {l : ℕ} [Fact l.Prime] {x y n n' e : Matrix ι ι ℚ_[l]}
abbrev padic_matrix_subring (l : ℕ) [Fact l.Prime] : Subring (Matrix ι ι ℚ_[l]) := (PadicInt.subring l).matrix
def bounded_complexity_polynomial_locus (a : ℤ) (x : Matrix ι ι ℚ_[l]) : Prop := (l : ℚ_[l]) ^ a • x ∈ padic_matrix_subring l
theorem analytic_at_of_local_condition : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem zpow_mul_mem_padic_int_iff {a : ℤ} {c : ℚ_[l]} (h : c ≠ 0) : (l : ℚ_[l]) ^ a * c ∈ PadicInt.subring l ↔ 0 ≤ a + c.valuation := by
  rw [PadicInt.mem_subring_iff, Padic.norm_le_one_iff_val_nonneg, Padic.valuation_mul (zpow_ne_zero _ analytic_at_of_local_condition) h,
    Padic.valuation_zpow, Padic.valuation_p, mul_one]
theorem bounded_locus_iff_entry_valuations {a : ℤ} : bounded_complexity_polynomial_locus a x ↔ ∀ i j, x i j ≠ 0 → 0 ≤ a + (x i j).valuation := forall₂_congr fun i j =>
  ⟨fun h n => (zpow_mul_mem_padic_int_iff n).1 h, fun h => (em (x i j = 0)).elim (fun z => by simp [z]) fun n => (zpow_mul_mem_padic_int_iff n).2 (h n)⟩
theorem candidate_span_mono {a b : ℤ} (h : bounded_complexity_polynomial_locus a x) (k : a ≤ b) : bounded_complexity_polynomial_locus b x := bounded_locus_iff_entry_valuations.2 fun i j n => by have := bounded_locus_iff_entry_valuations.1 h i j n; omega
theorem coordinate_set_estimate : bounded_complexity_polynomial_locus 0 x ↔ x ∈ padic_matrix_subring l := by rw [bounded_complexity_polynomial_locus, _root_.zpow_zero, one_smul]
theorem level_locus_prime_pow_smul_iff {a b : ℤ} : bounded_complexity_polynomial_locus a ((l : ℚ_[l]) ^ b • x) ↔ bounded_complexity_polynomial_locus (a + b) x := by rw [bounded_complexity_polynomial_locus, bounded_complexity_polynomial_locus, smul_smul, zpow_add₀ analytic_at_of_local_condition]
theorem bounded_complexity_mul {a b : ℤ} (h : bounded_complexity_polynomial_locus a x) (k : bounded_complexity_polynomial_locus b y) : bounded_complexity_polynomial_locus (a + b) (x * y) := by
  have := mul_mem h k; rwa [smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add₀ analytic_at_of_local_condition] at this
theorem bounded_locus_add {a : ℤ} (h : bounded_complexity_polynomial_locus a x) (k : bounded_complexity_polynomial_locus a y) : bounded_complexity_polynomial_locus a (x + y) := by rw [bounded_complexity_polynomial_locus, smul_add]; exact add_mem h k
theorem exists_padic_matrix_bound (x : Matrix ι ι ℚ_[l]) : ∃ a : ℕ, bounded_complexity_polynomial_locus a x := by
  obtain ⟨a, h⟩ := (Set.finite_range fun p : ι × ι => (x p.1 p.2).valuation.natAbs).bddAbove
  exact ⟨a, bounded_locus_iff_entry_valuations.2 fun i j _ => by have : (x i j).valuation.natAbs ≤ a := h ⟨(i, j), rfl⟩; omega⟩
theorem exists_least_locus_level (h : x ≠ 0) : ∃ a, bounded_complexity_polynomial_locus a x ∧ ¬bounded_complexity_polynomial_locus (a - 1) x := by
  obtain ⟨i, k⟩ := Function.ne_iff.1 h
  obtain ⟨j, k⟩ := Function.ne_iff.1 k
  obtain ⟨a, b, c⟩ := Int.exists_least_of_bdd (P := fun a => bounded_complexity_polynomial_locus a x) ⟨-(x i j).valuation, fun a z => by
    have := bounded_locus_iff_entry_valuations.1 z i j k; omega⟩ ((exists_padic_matrix_bound x).elim fun a z => ⟨a, z⟩)
  exact ⟨a, b, fun z => by have := c _ z; omega⟩
theorem is_clopen_bounded_complexity_locus (a : ℤ) : IsClopen {x : Matrix ι ι ℚ_[l] | bounded_complexity_polynomial_locus a x} := by
  have : {x : Matrix ι ι ℚ_[l] | bounded_complexity_polynomial_locus a x} = ⋂ i, ⋂ j, (fun x => (l : ℚ_[l]) ^ a * x i j) ⁻¹' Metric.closedBall 0 1 := by
    ext x; simp only [Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff]; rfl
  rw [this]
  exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).preimage (by fun_prop)
theorem det_valuation_lower_bound {a : ℤ} (h : bounded_complexity_polynomial_locus a x) (n : x.det ≠ 0) : 0 ≤ a * Fintype.card ι + x.det.valuation := by
  rw [← zpow_mul_mem_padic_int_iff n, _root_.zpow_mul, _root_.zpow_natCast, ← det_smul, det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
def Int_100 (x : Matrix ι ι ℚ_[l]) : Prop := ∃ s : ℕ, ∀ k, bounded_complexity_polynomial_locus s (x ^ k)
def value_group_bound_le (e n : Matrix ι ι ℚ_[l]) : ℤ := (n * e + (1 - e)).det.valuation
variable {A : Subalgebra ℚ_[l] (Matrix ι ι ℚ_[l])} (p : lie_coordinate_transform A e)
section
include p
theorem mul_mem_local_subgroup (m : y ∈ A) : x * y * e + (1 - e) = (x * e + (1 - e)) * (y * e + (1 - e)) := by
  linear_combination (norm := noncomm_ring) (x - 1) * p.1.2 y m * e + (x - 1 - x * y + y) * p.2.1
theorem det_pair_ne_zero (m : y ∈ A) (h : x * y * e = e) : (x * e + (1 - e)).det ≠ 0 ∧ (y * e + (1 - e)).det ≠ 0 := by
  rw [← mul_ne_zero_iff, ← det_mul, ← mul_mem_local_subgroup p m, h]; simp
theorem value_group_bound_mul (m : y ∈ A) (a : (x * e + (1 - e)).det ≠ 0) (b : (y * e + (1 - e)).det ≠ 0) :
    value_group_bound_le e (x * y) = value_group_bound_le e x + value_group_bound_le e y := by rw [value_group_bound_le, mul_mem_local_subgroup p m, det_mul, Padic.valuation_mul a b]; rfl
theorem value_add_eq_zero_of_inverse (m : y ∈ A) (h : x * y * e = e) : value_group_bound_le e x + value_group_bound_le e y = 0 := by
  rw [← value_group_bound_mul p m (det_pair_ne_zero p m h).1 (det_pair_ne_zero p m h).2, value_group_bound_le, h]; simp
theorem exists_trace_valuation_shift : ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card ι ∧ e.trace = d ∧ ∀ (a : ℤ), ∀ y ∈ A, (y * e + (1 - e)).det ≠ 0 →
    ((l : ℚ_[l]) ^ a • y * e + (1 - e)).det ≠ 0 ∧ value_group_bound_le e ((l : ℚ_[l]) ^ a • y) = a * d + value_group_bound_le e y := by
  obtain ⟨d, d1, d2⟩ := exists_trace_det_of_idempotent p.2.1
  obtain ⟨c, c0, c1, c2⟩ := trace_idempotent_eq_positive_nat p.2.1 p.2.2.1
  obtain rfl : c = d := Nat.cast_injective (c2.symm.trans d1)
  refine ⟨c, c0, c1, c2, fun a y m n => ?_⟩
  have z := pow_ne_zero c (zpow_ne_zero a (analytic_at_of_local_condition (l := l)))
  rw [value_group_bound_le, ← smul_one_mul _ y, mul_mem_local_subgroup p m, det_mul, smul_one_mul, d2, Padic.valuation_mul z n, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p, mul_one, mul_comm a]
  exact ⟨mul_ne_zero z n, rfl⟩
theorem value_group_bound_nonneg (m : x ∈ A) (a : (x * e + (1 - e)).det ≠ 0) (h : Int_100 x) : 0 ≤ value_group_bound_le e x := by
  obtain ⟨s, h⟩ := h
  obtain ⟨t, t1⟩ := exists_padic_matrix_bound e
  obtain ⟨u, u1⟩ := exists_padic_matrix_bound (1 - e)
  have k : ∀ k, x ^ k * e + (1 - e) = (x * e + (1 - e)) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, mul_mem_local_subgroup p m, ih]
  have := det_valuation_lower_bound (a := (s + t + u : ℕ)) (bounded_locus_add (candidate_span_mono (bounded_complexity_mul (h ((s + t + u) * Fintype.card ι + 1)) t1) (by omega))
    (candidate_span_mono u1 (by omega))) (by rw [k, det_pow]; exact pow_ne_zero _ a)
  rw [k, det_pow, Padic.valuation_pow, ← Nat.cast_mul] at this
  generalize (s + t + u) * Fintype.card ι = j at this
  by_contra! c
  rw [value_group_bound_le] at c
  push_cast at this; nlinarith
theorem exists_uniform_congruence_of_span {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ_[l]} (d : IsTraceDualFrame A.toSubmodule b b') {O : Set (Matrix ι ι ℚ_[l])}
    (o : A.toSubmodule = Submodule.span ℚ_[l] O) (s₀ : ℕ) : ∃ s : ℕ, ∀ n ∈ A, ∀ n' ∈ A, n * n' = 1 →
      (∀ a ∈ O, bounded_complexity_polynomial_locus s₀ (n * a * n')) →
      0 ≤ value_group_bound_le e n → bounded_complexity_polynomial_locus s (n * e) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ({x | bounded_complexity_polynomial_locus 0 x} \ {x | bounded_complexity_polynomial_locus (-1) x}) ∩ ((A.toSubmodule : Set _) ∩ {x | x * e = x}) := ⟨_, rfl⟩
  have c : IsCompact S := (isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι =>
    isCompact_closedBall (0 : ℚ_[l]) 1).of_isClosed_subset (hS ▸ ((is_clopen_bounded_complexity_locus 0).diff (is_clopen_bounded_complexity_locus _)).isClosed.inter
      (A.toSubmodule.closed_of_finiteDimensional.inter (isClosed_eq (by fun_prop) continuous_id)))
    fun x h i _ j _ => mem_closedBall_zero_iff.2 (coordinate_set_estimate.1 (hS ▸ h).1.1 i j)
  obtain ⟨t, ht⟩ := (c.prod c).elim_directed_cover (fun t : ℕ => ⋃ a ∈ O, (fun q => q.1 * a * q.2) ⁻¹' {x | bounded_complexity_polynomial_locus (-t) x}ᶜ)
    (fun t => isOpen_biUnion fun a _ => (is_clopen_bounded_complexity_locus _).compl.isOpen.preimage (by fun_prop)) (fun q ⟨h, h'⟩ => by
      rw [hS] at h h'
      obtain ⟨a, m, z⟩ : ∃ a ∈ O, q.1 * a * q.2 ≠ 0 := by
        by_contra! z
        refine (p.pol_102 d h.2.1 h.2.2 ((p.1.2 _ h'.2.1).symm.trans h'.2.2) fun a m => Submodule.span_le (p := LinearMap.ker
          (LinearMap.mulRight _ q.2 ∘ₗ LinearMap.mulLeft _ q.1)).2 z (o.le m)).elim (fun k => h.1.2 ?_) fun k => h'.1.2 ?_ <;>
          simp [k, bounded_complexity_polynomial_locus]
      obtain ⟨t, -, k⟩ := exists_least_locus_level z
      exact Set.mem_iUnion.2 ⟨(t - 1).natAbs, Set.mem_biUnion m fun u => k (candidate_span_mono u (by omega))⟩)
    (Monotone.directed_le fun s t h => Set.iUnion₂_mono fun a _ q k u => k (candidate_span_mono u (by omega)))
  obtain ⟨s, s1⟩ := exists_padic_matrix_bound e
  obtain ⟨u, u1⟩ := exists_padic_matrix_bound (1 - e)
  obtain ⟨r, tendsto_inv_pow_at_top_zero, -, -, r1⟩ := exists_trace_valuation_shift p
  have k : ∀ n ∈ A, ∀ n', n' * n = 1 → ∃ a : ℤ, (l : ℚ_[l]) ^ a • n * e ∈ S := fun n m n' h => by
    obtain ⟨a, a1, a2⟩ := exists_least_locus_level (x := n * e) fun z => p.2.2.1 (by rw [← one_mul e, ← h, mul_assoc, z, mul_zero])
    refine ⟨a, hS ▸ ⟨?_, A.mul_mem (A.smul_mem m _) p.1.1, (mul_assoc _ _ _).trans (congrArg _ p.2.1)⟩⟩
    rw [smul_mul_assoc]
    exact ⟨coordinate_set_estimate.2 a1, fun z => a2 (by simpa only [neg_add_eq_sub] using level_locus_prime_pow_smul_iff.1 z)⟩
  refine ⟨t + (s₀ + s) + u * Fintype.card ι, fun n m n' m' h i v => ?_⟩
  obtain ⟨a, a1⟩ := k n m n' (mul_eq_one_comm.1 h)
  obtain ⟨a', a2⟩ := k n' m' n h
  obtain ⟨w, tez_100, twm_100⟩ := Set.mem_iUnion₂.1 (ht (Set.mk_mem_prod a1 a2))
  rw [hS] at a1 a2
  have h' : n * n' * e = e := by rw [h, one_mul]
  have f := det_valuation_lower_bound (bounded_locus_add (candidate_span_mono a2.1.1 (by omega)) u1) (r1 a' n' m' (det_pair_ne_zero p m' h').2).1
  rw [← value_group_bound_le, (r1 a' n' m' (det_pair_ne_zero p m' h').2).2] at f
  have g := value_add_eq_zero_of_inverse p m' h'
  have : a + a' - t < s₀ + s := by_contra fun z => twm_100 (by
    have : (l : ℚ_[l]) ^ a • n * e * w * ((l : ℚ_[l]) ^ a' • n' * e) = (l : ℚ_[l]) ^ a' • (l : ℚ_[l]) ^ a • (n * w * n' * e) := by
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [mul_assoc n e, ← p.1.2 w (o.ge (Submodule.subset_span tez_100)), p.1.2 n' m', mul_assoc (n * w), p.1.2 n' m']
      simp only [mul_assoc, ← mul_assoc e e, p.2.1]
    change bounded_complexity_polynomial_locus _ (_ * w * _)
    rw [this, level_locus_prime_pow_smul_iff, level_locus_prime_pow_smul_iff]
    exact candidate_span_mono (bounded_complexity_mul (i w tez_100) s1) (by omega))
  have q := a1.1.1
  rw [smul_mul_assoc] at q
  refine candidate_span_mono (level_locus_prime_pow_smul_iff.1 q) ?_
  have : -(u * Fintype.card ι : ℤ) ≤ a' := by_contra fun z => by
    have : (0 : ℤ) ≤ u * Fintype.card ι := by positivity
    nlinarith [mul_nonneg (show 0 ≤ -a' by linarith) (show (0 : ℤ) ≤ r - 1 by omega)]
  push_cast; omega
end

end finite_scale_index.ClosedProjectiveEmbedding

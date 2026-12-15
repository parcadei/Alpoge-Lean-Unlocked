import P.ProjectiveGeneratorsTrdegBound_M13842

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT
open Matrix Finset finite_scale_index.Lie
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {u v p q : ι → ℤ} {P : (ι → ℤ) → Prop}

variable (M) in
def cusp_norm_bounds (i : ι) (v : ι → ℤ) : ι → ℤ := v - Pi.single i ((v ᵥ* M) i)
theorem projector_single_of_mem (i : ι) : LocalPeriodChart M (Pi.single i 1) := ⟨i, 0, .z, (sub_zero _).symm⟩
theorem single_sub_eq_weight_reflection (i j : ι) (m : ι → ℤ) : Pi.single i 1 - (m + Pi.single j ((M i - m ᵥ* M) j)) = cusp_norm_bounds M j (Pi.single i 1 - m) := by
  rw [cusp_norm_bounds, sub_vecMul, single_one_vecMul, sub_add_eq_sub_sub]; rfl
theorem local_period_chart_transform (h : LocalPeriodChart M v) (j : ι) : LocalPeriodChart M (cusp_norm_bounds M j v) :=
  let ⟨i, m, o, e⟩ := h; ⟨i, _, o.s m j, e ▸ (single_sub_eq_weight_reflection i j m).symm⟩
theorem local_period_chart_induction (a : ∀ i, P (Pi.single i 1)) (c : ∀ v i, P v → P (cusp_norm_bounds M i v)) (h : LocalPeriodChart M v) : P v := by
  obtain ⟨i, m, o, rfl⟩ := h
  induction o with
  | z => exact (sub_zero (Pi.single i 1 : ι → ℤ)).symm ▸ a i
  | s m j _ ih => exact (single_sub_eq_weight_reflection i j m).symm ▸ c _ j ih
theorem local_period_chart_neg (t : ∀ i, M i i = 2) (h : LocalPeriodChart M v) : LocalPeriodChart M (-v) := local_period_chart_induction (P := fun v => LocalPeriodChart M (-v))
  (fun i => by convert local_period_chart_transform (projector_single_of_mem (M := M) i) i using 1; ext j; by_cases q : j = i <;> simp [cusp_norm_bounds, q, t])
  (fun v i k => by convert local_period_chart_transform k i using 1; rw [cusp_norm_bounds, cusp_norm_bounds, neg_vecMul, Pi.neg_apply, Pi.single_neg]; abel) h
theorem cusp_map_involutive (t : ∀ i, M i i = 2) (i : ι) : cusp_norm_bounds M i (cusp_norm_bounds M i v) = v := by
  ext j; by_cases q : j = i <;> simp [cusp_norm_bounds, q, t, sub_vecMul]; ring
theorem dot_product_reflection (i : ι) : cusp_norm_bounds M i v ⬝ᵥ p = v ⬝ᵥ p - (v ᵥ* M) i * p i := by rw [cusp_norm_bounds, sub_dotProduct, single_dotProduct]
theorem abs_weight_le_one (h : integer_weight_condition M p) (i : ι) : |p i| ≤ 1 := by simpa using h _ (projector_single_of_mem i)
theorem symmetrizer_entries_eq (h : PairedAnticommutationRelations M) (s : Mᵀ = M) {R : Type} [CommRing R] [IsDomain R] [CharZero R] {d : ι → R}
    (e : ∀ i j, (M i j : R) * d j = M j i * d i) (i j : ι) : d j = d i :=
  (h.con {j | d j = d i} ⟨i, rfl⟩ fun a k b z => (mul_left_cancel₀ (Int.cast_ne_zero.2 z)
    ((e a b).trans (congrArg (fun x : ℤ => (x : R) * d a) (congrFun₂ s a b)))).trans k).ge trivial
variable (M) in
structure PositiveDefiniteLatticeData (N : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ) : Prop where
  operator_relations_of_anticommutation : PairedAnticommutationRelations M
  sym : Mᵀ = M
  pos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ M *ᵥ v
  exists_local_modular_solution : ∀ p, ∃ (δ : ℤ) (v : ι → ℤ), 0 < δ ∧ M *ᵥ v = δ • p
  adjoint_commutator_estimate : ∀ p q, N p q = N q p
  definable_coordinate_bounds : ∀ v p, N (M *ᵥ v) p = (v ⬝ᵥ p : ℤ)
theorem exists_positive_lattice_of_symmetric (h : PairedAnticommutationRelations M) (s : Mᵀ = M) : ∃ N, PositiveDefiniteLatticeData M N := by
  obtain ⟨d, d1, d2⟩ := h.pos
  have zero_free_polydisc_iff_ring_bifiltration : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ M *ᵥ v := fun v n => by
    obtain ⟨i, -⟩ := Function.ne_iff.1 n
    have := d2.dotProduct_mulVec_pos n
    rw [show d = fun _ => d i from funext (symmetrizer_entries_eq h s (fun a b => by simpa using d2.1.apply b a) i), ← mulVec_mulVec,
      diagonal_const_mulVec, mulVec_smul, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left (d1 i)).1 this
  have dt : M.det ≠ 0 := fun z => let ⟨v, n, e⟩ := exists_mulVec_eq_zero_iff.2 z; by simpa [e] using zero_free_polydisc_iff_ring_bifiltration v n
  have cm : ∀ p q, p ⬝ᵥ adjugate M *ᵥ q = q ⬝ᵥ adjugate M *ᵥ p := fun p q => by
    rw [dotProduct_mulVec, ← mulVec_transpose, adjugate_transpose, s, dotProduct_comm]
  refine ⟨LinearMap.mk₂ ℤ (fun p q => (p ⬝ᵥ adjugate M *ᵥ q : ℤ) / M.det) (by simp [add_div]) (fun c m n => by
    rw [smul_dotProduct]; simp [mul_div_assoc]) (by simp [mulVec_add, add_div]) (fun c m n => by
    rw [mulVec_smul, dotProduct_smul]; simp [mul_div_assoc]), h, s, zero_free_polydisc_iff_ring_bifiltration, fun p => ⟨_, M.det • adjugate M *ᵥ p,
    mul_self_pos.2 dt, by rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mul_smul]⟩,
    fun p q => congrArg (fun x : ℤ => (x : ℚ) / M.det) (cm p q), fun v p => ?_⟩
  rw [LinearMap.mk₂_apply, cm, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_comm, smul_eq_mul,
    Int.cast_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 dt)]
variable (M) in
def WeightedColumnData (a b : ℤ) : Prop := ∃ (θ : ι → ℤ) (Y : ι → ι → ℤ), θ ⬝ᵥ M *ᵥ θ = 2 ∧
  ∀ i, 1 ≤ θ i ∧ (θ i = 1 → M *ᵥ Y i = (12 : ℤ) • Pi.single i 1 ∧ a ≤ Y i i ∧ Y i i ≤ b)

namespace PositiveDefiniteLatticeData
variable {N : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ} (h : PositiveDefiniteLatticeData M N)
include h
theorem homogeneous_eval_ne_zero_and_place (v : ι → ℤ) : v ᵥ* M = M *ᵥ v := by rw [← mulVec_transpose, h.sym]
theorem bounded_polynomial_projection (u v : ι → ℤ) : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by rw [dotProduct_mulVec, h.homogeneous_eval_ne_zero_and_place, dotProduct_comm]
theorem row (i : ι) : M *ᵥ Pi.single i 1 = M i := by rw [← h.homogeneous_eval_ne_zero_and_place, single_one_vecMul]; rfl
theorem pairing_mul_vec_eq_dot (v p : ι → ℤ) : N p (M *ᵥ v) = (v ⬝ᵥ p : ℤ) := (h.adjoint_commutator_estimate _ _).trans (h.definable_coordinate_bounds v p)
theorem padic_norm_nat_cast_pos (n : p ≠ 0) : 0 < N p p := by
  obtain ⟨δ, v, d, e⟩ := h.exists_local_modular_solution p
  have a := h.definable_coordinate_bounds v (M *ᵥ v)
  have b : (0 : ℚ) < (v ⬝ᵥ M *ᵥ v : ℤ) := Int.cast_pos.2 (h.pos v fun z => smul_ne_zero d.ne' n (by rw [← e, z, mulVec_zero]))
  rw [← a, e, map_smul, map_smul, LinearMap.smul_apply] at b
  exact (smul_pos_iff_of_pos_left d).1 ((smul_pos_iff_of_pos_left d).1 b)
theorem exists_bounded_local_ideal_expansion (n : N p p ≤ 0) : p = 0 := by_contra fun z => (h.padic_norm_nat_cast_pos z).not_ge n
theorem o153732 (p : ι → ℤ) : 0 ≤ N p p := le_of_not_gt fun n => by simp [h.exists_bounded_local_ideal_expansion n.le] at n
theorem sq_le_sum_norm_pow_sq (a b : ℤ) (p q : ι → ℤ) : N (a • p + b • q) (a • p + b • q) = a ^ 2 * N p p + 2 * a * b * N p q + b ^ 2 * N q q := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.adjoint_commutator_estimate q p]
  simp only [zsmul_eq_mul]
  ring
theorem exists_root_reflection_matrix (a : v ⬝ᵥ M *ᵥ v = 2) : N (p - (v ⬝ᵥ p) • M *ᵥ v) (p - (v ⬝ᵥ p) • M *ᵥ v) = N p p := by
  have := h.sq_le_sum_norm_pow_sq 1 (-(v ⬝ᵥ p)) p (M *ᵥ v)
  rw [one_smul, neg_smul, ← sub_eq_add_neg, h.definable_coordinate_bounds, h.pairing_mul_vec_eq_dot, a] at this
  rw [this]; push_cast; ring
theorem eval_product_coeff_relation (i : ι) : Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single i 1 = 2 := by rw [h.row, single_dotProduct, h.operator_relations_of_anticommutation.two, one_mul]
theorem dot_product_row_correction (i : ι) : v ⬝ᵥ (p - p i • M i) = cusp_norm_bounds M i v ⬝ᵥ p := by
  rw [dot_product_reflection, dotProduct_sub, dotProduct_smul, ← h.row, h.bounded_polynomial_projection, single_dotProduct, h.homogeneous_eval_ne_zero_and_place, one_mul, smul_eq_mul, mul_comm]
theorem sum_100 (i : ι) (u v : ι → ℤ) : cusp_norm_bounds M i u ⬝ᵥ M *ᵥ cusp_norm_bounds M i v = u ⬝ᵥ M *ᵥ v := by
  nth_rw 2 [← cusp_map_involutive (v := u) h.operator_relations_of_anticommutation.two i]
  rw [← h.dot_product_row_correction (v := cusp_norm_bounds M i u), ← h.row, ← mulVec_smul, ← mulVec_sub, ← Pi.single_smul, smul_eq_mul, mul_one, ← h.homogeneous_eval_ne_zero_and_place v]; rfl
theorem period_quadratic_form_eq_two (r : LocalPeriodChart M v) : v ⬝ᵥ M *ᵥ v = 2 := local_period_chart_induction (P := fun v => v ⬝ᵥ M *ᵥ v = 2) h.eval_product_coeff_relation (fun v i k => (h.sum_100 i v v).trans k) r
theorem integer_weight_of_tensor_stabilizer (n : N p p < 2) : integer_weight_condition M p := fun v r => by
  have := (h.o153732 _).trans_eq (h.sq_le_sum_norm_pow_sq 2 (-(v ⬝ᵥ p)) p (M *ᵥ v))
  rw [h.definable_coordinate_bounds, h.pairing_mul_vec_eq_dot, h.period_quadratic_form_eq_two r] at this
  have k : (v ⬝ᵥ p) ^ 2 < 2 ^ 2 := by rify; qify at this; exact_mod_cast (by push_cast at this; linarith : ((v ⬝ᵥ p : ℤ) : ℚ) ^ 2 < 4)
  exact Int.lt_add_one_iff.1 (abs_lt_of_sq_lt_sq k zero_le_two)
theorem exists_rescaled_parameter_bounds (a : u ⬝ᵥ M *ᵥ u = 2) (b : v ⬝ᵥ M *ᵥ v = 2) (c : 2 ≤ u ⬝ᵥ M *ᵥ v) : u = v := by_contra fun n => by
  have := h.pos _ (sub_ne_zero.2 n)
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h.bounded_polynomial_projection v u] at this
  omega
theorem neg_eq_of_pairing_le_neg_two (a : u ⬝ᵥ M *ᵥ u = 2) (b : v ⬝ᵥ M *ᵥ v = 2) (c : u ⬝ᵥ M *ᵥ v ≤ -2) : -u = v :=
  h.exists_rescaled_parameter_bounds (by simpa [mulVec_neg] using a) b (by rw [neg_dotProduct]; omega)
theorem local_period_chart (a : v ⬝ᵥ M *ᵥ v = 2) : LocalPeriodChart M v := by
  induction e : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain ⟨i, -, p⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (M *ᵥ v) i)
    (sum_const_zero.trans_lt (two_pos.trans_eq a.symm))
  by_cases q : 2 ≤ (M *ᵥ v) i
  · exact h.exists_rescaled_parameter_bounds (h.eval_product_coeff_relation i) a (by simpa using q) ▸ projector_single_of_mem i
  by_cases q' : (M *ᵥ v) i ≤ -2
  · exact h.neg_eq_of_pairing_le_neg_two (h.eval_product_coeff_relation i) a (by simpa using q') ▸ local_period_chart_neg h.operator_relations_of_anticommutation.two (projector_single_of_mem i)
  have l : (cusp_norm_bounds M i v i).natAbs < (v i).natAbs := by
    rw [cusp_norm_bounds, Pi.sub_apply, Pi.single_eq_same, h.homogeneous_eval_ne_zero_and_place]
    obtain k | k | k : (M *ᵥ v) i = 1 ∨ (M *ᵥ v) i = 0 ∨ (M *ᵥ v) i = -1 := by omega
    all_goals rw [k] at p ⊢; omega
  refine cusp_map_involutive (v := v) h.operator_relations_of_anticommutation.two i ▸ local_period_chart_transform (ih _ (e ▸ sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, l⟩) ((h.sum_100 i v v).trans a) rfl) i
  by_cases k : j = i
  exacts [k ▸ l.le, by simp [cusp_norm_bounds, k]]
theorem arithmetic_projector_induction (c : ∀ v i, P v → P (cusp_norm_bounds M i v)) {i : ι} (a : P (Pi.single i 1)) (r : LocalPeriodChart M v) : P v := by
  refine local_period_chart_induction (fun j => (h.operator_relations_of_anticommutation.con {j | P (Pi.single j 1)} ⟨i, a⟩ fun i a j z => ?_).ge trivial) c r
  by_cases d : i = j
  · exact d ▸ a
  have k : ∀ i j, i ≠ j → M i j ≤ -1 → M i j = -1 := fun i j d l => by_contra fun n => by
    simpa [d] using congrFun (h.neg_eq_of_pairing_le_neg_two (h.eval_product_coeff_relation i) (h.eval_product_coeff_relation j) (by rw [h.bounded_polynomial_projection, h.row, single_dotProduct]; omega)) i
  have := off_diag_pair_le_neg_one h.operator_relations_of_anticommutation d z
  refine (congrArg P (funext fun l => ?_)).mp (c _ i (c _ j a))
  simp only [cusp_norm_bounds, sub_vecMul, single_vecMul, Pi.sub_apply, Pi.smul_apply, row_apply, h.operator_relations_of_anticommutation.two, k i j d this.1,
    k j i (Ne.symm d) this.2, Pi.single_apply, smul_eq_mul]
  split_ifs <;> omega
theorem prime_quotient_substitution_relations (c : ∀ p i, P (p - p i • M i) → P p) (a : ∀ p, integer_weight_condition M p → 0 ≤ p → P p) (m : integer_weight_condition M p) : P p := by
  obtain ⟨δ, ρ, d, e⟩ := h.exists_local_modular_solution 1
  induction k : (∑ i, |ρ i| - ρ ⬝ᵥ p).toNat using Nat.strong_induction_on generalizing p with | _ n ih => ?_
  by_cases z : 0 ≤ p
  · exact a p m z
  obtain ⟨i, l⟩ := not_forall.1 z
  have m' : integer_weight_condition M (p - p i • M i) := fun v r => h.dot_product_row_correction i ▸ m _ (local_period_chart_transform r i)
  have b : ρ ⬝ᵥ (p - p i • M i) ≤ ∑ i, |ρ i| := sum_le_sum fun j _ => (le_abs_self _).trans
    ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (abs_weight_le_one m' j)))
  refine c p i (ih _ ?_ m' rfl)
  have := mul_neg_of_pos_of_neg d (not_le.1 l)
  rw [h.dot_product_row_correction, dot_product_reflection, h.homogeneous_eval_ne_zero_and_place, e, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at b ⊢
  omega
theorem transcendence_under_algebraic_extension {a b : ℤ} (t : WeightedColumnData M a b) (m : integer_weight_condition M p) : N p p = 0 ∨ a ≤ 12 * N p p ∧ 12 * N p p ≤ b := by
  obtain ⟨θ, Y, t1, t2⟩ := t
  refine h.prime_quotient_substitution_relations (P := fun p => N p p = 0 ∨ a ≤ 12 * N p p ∧ 12 * N p p ≤ b) (fun p i k => ?_) (fun p m z => ?_) m
  · have := h.exists_root_reflection_matrix (p := p) (h.eval_product_coeff_relation i)
    rw [single_dotProduct, one_mul, h.row] at this
    exact this ▸ k
  refine (em (p = 0)).imp (fun e => by simp [e]) fun n => ?_
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have l := (abs_le.1 (m θ (h.local_period_chart t1))).2
  have g : ∀ j, p j ≤ θ j * p j := fun j => le_mul_of_one_le_left (z j) (t2 j).1
  have p1 : p i = 1 := (abs_le.1 (abs_weight_le_one m i)).2.antisymm ((z i).lt_of_ne' n)
  obtain rfl : p = Pi.single i 1 := funext fun j => by
    by_cases q : j = i
    · rw [q, p1, Pi.single_eq_same]
    · have := (add_le_sum (f := fun j => θ j * p j) (fun j _ => (z j).trans (g j)) (mem_univ j) (mem_univ i) q).trans l
      rw [Pi.single_eq_of_ne q]
      exact le_antisymm (by linarith [g i, g j]) (z j)
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := (t2 i).2 (le_antisymm (by simpa using l) (t2 i).1)
  have := h.definable_coordinate_bounds (Y i) (Pi.single i 1)
  rw [mixed_anticommutator_eq_scaled_delta, map_smul, LinearMap.smul_apply, zsmul_eq_mul, dotProduct_single, mul_one, Int.cast_ofNat] at this
  rw [this]; exact_mod_cast y2
theorem row_update_residual (ϖ m : ι → ℤ) (i : ι) : ϖ - (m + Pi.single i ((ϖ - m ᵥ* M) i)) ᵥ* M = ϖ - m ᵥ* M - (ϖ - m ᵥ* M) i • M i := by
  rw [add_vecMul, single_vecMul, sub_add_eq_sub_sub]; rfl
theorem integer_weight_transpose_of_isomorphism (t : LieFactorIsomorphism M q p) (n : p ≠ 0) : integer_weight_condition Mᵀ q := fun v r => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  simpa using h.arithmetic_projector_induction (P := fun v => ∀ m, WeightReflectionOrbit M q m → |v ⬝ᵥ (q - m ᵥ* M)| ≤ 1) (i := i) (fun v j k m o => by
    rw [← h.dot_product_row_correction, ← h.row_update_residual]; exact k _ (o.s m j)) (fun m o => by
    have a := t _ _ (o.s m i) o
    have b := t _ _ o (o.s m i)
    rw [add_sub_cancel_left, single_dotProduct] at a
    rw [sub_add_cancel_left, neg_dotProduct, single_dotProduct] at b
    rw [single_dotProduct, one_mul]
    exact (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs n)).trans ((abs_mul _ _).symm.trans_le (abs_le'.2 ⟨a, b⟩)))
    (h.sym ▸ r) 0 .z
end PositiveDefiniteLatticeData

end finite_scale_index.LT

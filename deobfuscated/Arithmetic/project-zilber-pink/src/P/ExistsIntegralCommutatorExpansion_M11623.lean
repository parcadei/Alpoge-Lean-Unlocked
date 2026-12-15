import P.BoundedDoubledCoordinates_M53624

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.IntegralMatrixLattices
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

structure IntegralFieldRealization (H : Submodule ℝ (Matrix n n ℝ)) (N : ℝ) (e : Matrix (n × n) (n × n) ℝ) : Prop where
  mem : ∀ x, exists_ball_eventually_regular e x ∈ H
  id : ∀ x ∈ H, exists_ball_eventually_regular e x = N • x
  sym : ∀ x y, (exists_ball_eventually_regular e x * y).trace = (x * exists_ball_eventually_regular e y).trace

theorem le_of_quadratic_bounds {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 ≤ c * a) : a ≤ c := by
  rcases ha.lt_or_eq with h0 | h0
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0
  · rwa [← h0]

variable {st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} {b : n × n → Matrix n n ℝ}

theorem PositiveTraceInvolution.proj (I : PositiveTraceInvolution st b) {H : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} {e : Matrix (n × n) (n × n) ℝ}
    (he : IntegralFieldRealization H N e) (hst : ∀ x ∈ H, st x ∈ H) (x : Matrix n n ℝ) :
    (exists_ball_eventually_regular e x * st (exists_ball_eventually_regular e x)).trace ≤ N ^ 2 * (x * st x).trace := by
  refine le_of_quadratic_bounds (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
  have h1 : (exists_ball_eventually_regular e x * st (exists_ball_eventually_regular e x)).trace = N * (x * st (exists_ball_eventually_regular e x)).trace := by
    rw [he.sym, he.id _ (hst _ (he.mem x)), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  conv_lhs => rw [h1]
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (I.cs _ _) (sq_nonneg _)

theorem PositiveTraceInvolution.exists_integral_commutator_expansion (I : PositiveTraceInvolution st b) (a x : Matrix n n ℝ) :
    ((a * x - x * a) * st (a * x - x * a)).trace ≤ 4 * (a * st a).trace * (x * st x).trace := by
  have h1 := I.sub a x
  have h2 := I.sub x a
  have h3 := I.nn (a * x + x * a)
  generalize a * x = u at *
  generalize x * a = w at *
  simp only [map_sub, map_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add] at *
  linarith

theorem PositiveTraceInvolution.exists_bounded_integral_realization (a c : ℝ) (x y : Matrix n n ℝ) :
    ((a • x - c • y) * st (a • x - c • y)).trace + ((c • x + a • y) * st (c • x + a • y)).trace =
      (a ^ 2 + c ^ 2) * ((x * st x).trace + (y * st y).trace) := by
  simp only [map_sub, map_add, map_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem PositiveTraceInvolution.trace_ad_product_sq_le (I : PositiveTraceInvolution st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : IntegralFieldRealization M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (x y : Matrix n n ℝ) :
    (ad x * ad y * p).trace ^ 2 ≤
      (4 * Fintype.card (n × n)) ^ 2 * ((x * st x).trace * (y * st y).trace) := by
  rw [I.tr]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have h : ∀ q : n × n, (exists_ball_eventually_regular (ad x * ad y * p) (b q) * st (b q)).trace ^ 2 ≤
      16 * ((x * st x).trace * (y * st y).trace) := by
    intro q
    refine (I.cs _ _).trans ?_
    rw [I.one, mul_one, tensor_action_mul_1, tensor_action_mul_1, adjoint_apply_eq_commutator, adjoint_apply_eq_commutator]
    have h1 := I.proj hp hst (b q)
    rw [I.one] at h1
    have h2 := I.exists_integral_commutator_expansion y (exists_ball_eventually_regular p (b q))
    have h3 := I.nn x
    have h4 := I.nn y
    refine (I.exists_integral_commutator_expansion _ _).trans ?_
    have h5 : ((y * exists_ball_eventually_regular p (b q) - exists_ball_eventually_regular p (b q) * y) * st (y * exists_ball_eventually_regular p (b q) - exists_ball_eventually_regular p (b q) * y)).trace ≤
      4 * (y * st y).trace := h2.trans (by nlinarith)
    nlinarith
  have h' := Finset.sum_le_card_nsmul Finset.univ _ _ fun q _ => h q
  rw [nsmul_eq_mul, Finset.card_univ] at h'
  rw [Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

theorem PositiveTraceInvolution.commutator_subspace_criterion (I : PositiveTraceInvolution st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : IntegralFieldRealization M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (h_loc_19016 : ∀ a ∈ M, ∀ z ∈ M, a * z - z * a ∈ M)
    (h_loc_14232 : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (x : Matrix n n ℝ) (hx : x ∈ M) (h : (ad x * ad (st x) * p).trace = 0) : x = 0 := by
  have h1 : ∀ y, (exists_ball_eventually_regular (ad x * ad (st x) * p) y * st y).trace =
      (exists_ball_eventually_regular (ad (st x) * p) y * st (exists_ball_eventually_regular (ad (st x) * p) y)).trace := by
    intro y
    rw [tensor_action_mul_1, tensor_action_mul_1, tensor_action_mul_1, adjoint_apply_eq_commutator, adjoint_apply_eq_commutator]
    have hz := hp.mem y
    have hw := h_loc_19016 x hx _ (h_loc_19016 _ (hst x hx) _ hz)
    have e1 : ∀ w ∈ M, (w * st y).trace = (w * st (exists_ball_eventually_regular p y)).trace := by
      intro w hw
      rw [I.sym w y, I.sym w (exists_ball_eventually_regular p y), hp.sym, hp.id _ (hst w hw), one_smul]
    rw [e1 _ hw]
    generalize exists_ball_eventually_regular p y = z
    rw [map_sub, I.mul, I.mul, I.inv]
    generalize st x * z - z * st x = u
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm x (u * st z), Matrix.mul_assoc]
  rw [I.tr] at h
  simp only [h1] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => I.nn _] at h
  have h2 : ad (st x) * p = 0 := I.span _ fun q => I.eval_eq_zero_iff_of_equiv _ (h q (Finset.mem_univ _))
  refine I.eval_eq_zero_iff_of_equiv x ?_
  rw [Matrix.trace_mul_comm]
  refine h_loc_14232 _ (fun z hz z' _ => ?_) x hx
  have h3 : st x * z - z * st x = 0 := by
    have := homogeneous_linear_eval_zero z
    rwa [← h2, tensor_action_mul_1, hp.id z hz, one_smul, adjoint_apply_eq_commutator] at this
  rw [← trace_commutator_mul_1, h3, Matrix.zero_mul, Matrix.trace_zero]

theorem PositiveTraceInvolution.exists_quartic_duplication_matrix (I : PositiveTraceInvolution st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} (hN : N ≠ 0)
    {e p T : Matrix (n × n) (n × n) ℝ} (he : IntegralFieldRealization H N e) (hp : IntegralFieldRealization M 1 p)
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (h_loc_19016 : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (h_loc_14232 : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (hT : ∀ r q, T r q = (ad (exists_ball_eventually_regular e (single q.1 q.2 1)) * ad (exists_ball_eventually_regular e (single r.2 r.1 1)) * p).trace) :
    (∀ x, exists_ball_eventually_regular T x ∈ M) ∧ (∀ x, exists_ball_eventually_regular T (x - exists_ball_eventually_regular p x) = 0) ∧ (∀ x ∈ M, exists_ball_eventually_regular T x = 0 → x = 0) ∧
      ∀ x, (exists_ball_eventually_regular T x * st (exists_ball_eventually_regular T x)).trace ≤ (4 * Fintype.card (n × n) * N ^ 2) ^ 2 * (x * st x).trace := by
  have hK : ∀ x y, (exists_ball_eventually_regular T x * y).trace = (ad (exists_ball_eventually_regular e x) * ad (exists_ball_eventually_regular e y) * p).trace :=
    trace_pairing_represents_form (LinearMap.mk₂ ℝ (fun x y => (ad (exists_ball_eventually_regular e x) * ad (exists_ball_eventually_regular e y) * p).trace)
      (fun _ _ _ => by simp only [map_add, ad_add_3, Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, ad_smul_of_comm_ring, Matrix.smul_mul, Matrix.trace_smul])
      (fun _ _ _ => by simp only [map_add, ad_add_3, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, ad_smul_of_comm_ring, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]))
      T hT
  have hc : ∀ x, ∀ z ∈ M, exists_ball_eventually_regular e (x - exists_ball_eventually_regular p x) * z - z * exists_ball_eventually_regular e (x - exists_ball_eventually_regular p x) = 0 := by
    intro x z hz
    refine I.eval_eq_zero_iff_of_equiv _ ?_
    have h1 := h_loc_19016 _ (hle hz) _ (hM _ (h_loc_19016 _ (he.mem (x - exists_ball_eventually_regular p x)) z hz))
    rw [trace_commutator_mul_1, he.sym, he.id _ (hle h1), Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_mul x,
      Matrix.trace_sub, hp.sym, hp.id _ h1, one_smul, sub_self, smul_zero]
  have h1 : ∀ x, exists_ball_eventually_regular T x ∈ M := by
    intro x
    have h2 : exists_ball_eventually_regular T x - exists_ball_eventually_regular p (exists_ball_eventually_regular T x) = 0 := by
      refine I.eval_eq_zero_iff_of_equiv _ ?_
      generalize st (exists_ball_eventually_regular T x - exists_ball_eventually_regular p (exists_ball_eventually_regular T x)) = y
      have h3 : ad (exists_ball_eventually_regular e (y - exists_ball_eventually_regular p y)) * p = 0 := matrix_ext_of_eval_eq_2 fun Y => by
        rw [tensor_action_mul_1, adjoint_apply_eq_commutator, homogeneous_linear_eval_zero, hc _ _ (hp.mem Y)]
      rw [Matrix.sub_mul, Matrix.trace_sub, hp.sym, ← Matrix.trace_sub, ← Matrix.mul_sub, hK, Matrix.mul_assoc,
        h3, Matrix.mul_zero, Matrix.trace_zero]
    rw [sub_eq_zero.1 h2]
    exact hp.mem _
  refine ⟨h1, fun x => ?_, fun x hx h => ?_, fun x => ?_⟩
  · refine I.eval_eq_zero_iff_of_equiv _ ?_
    generalize st (exists_ball_eventually_regular T (x - exists_ball_eventually_regular p x)) = y
    have h3 : ad (exists_ball_eventually_regular e (x - exists_ball_eventually_regular p x)) * ad (exists_ball_eventually_regular e y) * p = 0 := matrix_ext_of_eval_eq_2 fun Y => by
      rw [tensor_action_mul_1, tensor_action_mul_1, adjoint_apply_eq_commutator, adjoint_apply_eq_commutator, homogeneous_linear_eval_zero, hc _ _ (h_loc_19016 _ (he.mem y) _ (hp.mem Y))]
    rw [hK, h3, Matrix.trace_zero]
  · refine I.commutator_subspace_criterion hp hM (fun a ha => h_loc_19016 a (hle ha)) h_loc_14232 x hx ?_
    have h2 := hK x (st x)
    rw [h, Matrix.zero_mul, Matrix.trace_zero, he.id x (hle hx), he.id _ (hle (hM x hx)), ad_smul_of_comm_ring, ad_smul_of_comm_ring,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left hN)).resolve_left hN
  · refine le_of_quadratic_bounds (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
    conv_lhs => rw [hK]
    refine (I.trace_ad_product_sq_le hp hM _ _).trans ?_
    have h2 := I.proj he hH x
    have h3 := I.proj he hH (st (exists_ball_eventually_regular T x))
    rw [I.inv, Matrix.trace_mul_comm (st (exists_ball_eventually_regular T x))] at h3
    have h4 := mul_le_mul h2 h3 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _))
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans (le_of_eq ?_)
    ring

theorem PositiveTraceInvolution.den (I : PositiveTraceInvolution st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N N₀ : ℕ} (hN : 0 < N)
    {v v₀ : Matrix (n × n) (n × n) ℤ} (he : IntegralFieldRealization H N (v.map (Int.castRingHom ℝ)))
    (hp : IntegralFieldRealization M 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)))
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (h_loc_19016 : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (h_loc_14232 : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (2 * ((4 * Fintype.card (n × n) + 1) * N ^ 2)) ^ Fintype.card (n × n) ∧
      ∀ A : Matrix n n ℤ, ∃ B : Matrix n n ℤ, B.map (Int.castRingHom ℝ) ∈ M ∧ ∀ z ∈ M,
        (((D : ℝ) • A.map (Int.castRingHom ℝ) - B.map (Int.castRingHom ℝ)) * z).trace = 0 := by
  set f := Int.castRingHom ℝ with hf
  set p := (N₀ : ℝ)⁻¹ • v₀.map f with hpd
  set e := v.map f with hed
  have hs : ∀ i j : n, (single i j (1 : ℤ)).map f = single i j (1 : ℝ) := fun i j => by
    rw [Matrix.map_single, map_one]
  have hint : ∀ r q : n × n, ∃ y : ℤ,
      (y : ℝ) = (ad (exists_ball_eventually_regular e (single q.1 q.2 1)) * ad (exists_ball_eventually_regular e (single r.2 r.1 1)) * p).trace := by
    intro r q
    have hS : (ad (exists_ball_eventually_regular v (single q.1 q.2 1)) * ad (exists_ball_eventually_regular v (single r.2 r.1 1))).map f =
        ad (exists_ball_eventually_regular e (single q.1 q.2 1)) * ad (exists_ball_eventually_regular e (single r.2 r.1 1)) := by
      rw [Matrix.map_mul, map_matrix_ad, map_matrix_ad, map_regular_specialization, map_regular_specialization, hs, hs]
    rw [← hS]
    refine exists_integer_trace_1 _ p (((ad (exists_ball_eventually_regular v (single q.1 q.2 1)) * ad (exists_ball_eventually_regular v (single r.2 r.1 1)) * v₀).trace : ℤ) / N₀)
      ?_ ?_
    · change p * (Matrix.map _ f * p) = Matrix.map _ f * p
      rw [hS]
      refine matrix_ext_of_eval_eq_2 fun Y => ?_
      rw [tensor_action_mul_1, hp.id, one_smul]
      rw [tensor_action_mul_1, tensor_action_mul_1, adjoint_apply_eq_commutator, adjoint_apply_eq_commutator]
      exact h_loc_19016 _ (he.mem _) _ (h_loc_19016 _ (he.mem _) _ (hp.mem Y))
    · change (Matrix.map _ f * p).trace = _
      rw [hpd, Matrix.mul_smul, ← Matrix.map_mul, Matrix.trace_smul, ← AddMonoidHom.map_trace f]
      simp [hf, div_eq_inv_mul]
  choose T hT using hint
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := I.exists_quartic_duplication_matrix (T := (Matrix.of T).map f) (by linarith) he hp hH hM hle h_loc_19016 h_loc_14232 hT
  set T' := (Matrix.of T).map f with hT'
  have hm : (0 : ℝ) ≤ Fintype.card (n × n) := Nat.cast_nonneg _
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN'
  obtain ⟨D, k, U, hD, h_le_3096, hc, hk⟩ := exists_bounded_commuting_matrix (Matrix.of T) ((4 * Fintype.card (n × n) + 1) * (N : ℝ) ^ 2)
    (by nlinarith) fun z hz => by
      refine le_trans (quadratic_form_rotation_criterion T' (fun x => (bounded_doubled_coordinates x * st (bounded_doubled_coordinates x)).trace) (4 * Fintype.card (n × n) * (N : ℝ) ^ 2)
        (by positivity) (fun x => I.nn _) (fun x hx => ?_) (fun a c x y => PositiveTraceInvolution.exists_bounded_integral_realization a c (bounded_doubled_coordinates x) (bounded_doubled_coordinates y))
        (fun x => integral_base_of_positive_level (bounded_doubled_coordinates x)) z hz) (by nlinarith)
      ext q
      exact congrFun (congrFun (I.eval_eq_zero_iff_of_equiv _ hx) q.1) q.2
  refine ⟨D, hD, by exact_mod_cast h_le_3096, fun A => ⟨exists_ball_eventually_regular (Matrix.of T * U) A, ?_, fun z hz => ?_⟩⟩
  · rw [map_regular_specialization, Matrix.map_mul, tensor_action_mul_1]
    exact t1 _
  · have hinj : ∀ j : ℕ, ∀ x ∈ M, exists_ball_eventually_regular (T' ^ j) x = 0 → x = 0 := by
      intro j
      induction j with
      | zero => intro x _ h; rwa [pow_zero, identity_matrix_action] at h
      | succ j ih => intro x hx h; rw [pow_succ, tensor_action_mul_1] at h; exact matrix_submodule_bound_combined x hx (ih _ (t1 x) h)
    have hc' : T' * U.map f = U.map f * T' := by rw [hT', ← Matrix.map_mul, hc, Matrix.map_mul]
    have hk' : T' ^ k * ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) = 0 := by
      have := congrArg f.mapMatrix hk
      rw [map_mul, map_pow, map_sub, map_mul, map_zsmul, map_one, map_zero, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℝ] at this
      exact this
    rw [map_regular_specialization, Matrix.map_mul]
    generalize A.map f = x
    have h1 : exists_ball_eventually_regular ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) (exists_ball_eventually_regular p x) = 0 := by
      refine hinj k _ ?_ (by rw [← tensor_action_mul_1, hk', homogeneous_linear_eval_zero])
      rw [regular_ball_sub_left, homogeneous_family_smul_pow, identity_matrix_action, tensor_action_mul_1]
      exact M.sub_mem (M.smul_mem _ (hp.mem x)) (t1 _)
    rw [regular_ball_sub_left, homogeneous_family_smul_pow, identity_matrix_action, sub_eq_zero] at h1
    have h2 : exists_ball_eventually_regular (T' * U.map f) (x - exists_ball_eventually_regular p x) = 0 := by rw [hc', tensor_action_mul_1, t2, map_zero]
    rw [map_sub, sub_eq_zero, ← h1] at h2
    rw [h2, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, hp.sym,
      hp.id z hz, one_smul, sub_self, smul_zero]

end SiegelGeometry.IntegralMatrixLattices

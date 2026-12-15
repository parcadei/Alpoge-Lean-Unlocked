import P.FiniteIndexCondition_M13821
import P.ExistsBoundedIntegerKernelGenerators_M99085

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.ArithmeticPlaces
open Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison
open finite_scale_index.analytic_on_complex_ball (has_normalized_inverse_data)

variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {k l : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ}
variable (Γ k f) in
def DefinableFormula : Prop := f ∈ dyadic_quadratic_valuation_bound D ∧ AdicLiftingConditions D Γ k f ∧ has_normalized_inverse_data D k f
theorem DefinableFormula.mul (a : DefinableFormula Γ k f) (b : DefinableFormula Γ l g) : DefinableFormula Γ (k + l) (f * g) := by
  obtain ⟨C, c⟩ := derivative_bounds_iff_list.1 a.2.2
  obtain ⟨C', c'⟩ := derivative_bounds_iff_list.1 b.2.2
  refine ⟨mul_mem a.1 b.1, fun γ u y v => ?_, derivative_bounds_iff_list.2 ⟨C * C', fun y v => ?_⟩⟩
  · rw [Pi.mul_apply, a.2.1 γ u y v, b.2.1 γ u y v, Pi.mul_apply, pow_add, mul_mul_mul_comm]
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem DefinableFormula.pow (a : DefinableFormula Γ k f) (n : ℕ) : DefinableFormula Γ (k * n) (f ^ n) := by
  induction n with
  | zero => exact ⟨pow_mem a.1 0, fun _ _ _ _ => by simp, 1, fun _ _ => by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul a
variable (Γ) in
structure Inv_100 where
  k : ℕ
  ι : Type
  [fin : Finite ι]
  u : ι → complex_coordinate_condition D.n ℝ → ℂ
  pos : 0 < k
  definable_of_prime_presentations : ∀ i, DefinableFormula Γ k (u i)
attribute [instance] Inv_100.fin
def Inv_100.siegel_family_limit_condition (F : Inv_100 Γ) : Prop := ∀ y ∈ D.X, ∃ i, F.u i y ≠ 0
theorem exists_embedding_transcendental_image (v : RationalMatrixAlgebraConditions) (s : exists_bounded_signed_level_realization) (ar : is_arithmetic_subgroup D.L D.y₀ Γ) : ∃ F : Inv_100 Γ, F.siegel_family_limit_condition := by
  have h := field_tower_polynomial_criterion v ar
  obtain ⟨_, ⟨F, rfl⟩, m⟩ := h.n.wf (range fun F : Inv_100 Γ => {x ∈ D.X | ∀ f ∈ range F.u, f x = 0})
    ⟨_, ⟨1, Empty, Empty.elim, one_pos, fun i => i.elim⟩, rfl⟩ (by
      rintro _ ⟨F, rfl⟩
      exact ⟨_, range_subset_iff.2 fun i => ⟨F.k, (F.definable_of_prime_presentations i).1.1, (F.definable_of_prime_presentations i).2⟩, rfl⟩)
  refine ⟨F, fun x u => by_contra fun n => ?_⟩
  obtain ⟨a, b⟩ := s D Γ h.g1
  obtain ⟨Q, -, e, e0, b⟩ := b x u
  obtain ⟨evr_100, blm_100⟩ := b _ (constant_mem_dyadic_bound 1)
  obtain ⟨j, eventually_eq_of_equal_invariants, c1, c2⟩ := ((Filter.eventually_gt_atTop 0).and ((blm_100 one_ne_zero).and
    ((Filter.tendsto_id.const_mul_atTop' e0).eventually (a _ evr_100)))).exists
  have w := mul_pos e0 eventually_eq_of_equal_invariants
  refine pow_ne_zero F.k c1 ((m ⟨⟨F.k * (e * j), Option F.ι, fun o => o.elim (_ ^ F.k) fun i => F.u i ^ (e * j), mul_pos F.pos w, fun o => ?_⟩, rfl⟩
    (fun y t => ⟨t.1, forall_mem_range.2 fun i => pow_eq_zero_iff w.ne' |>.1 (t.2 _ ⟨some i, rfl⟩)⟩)
    ⟨u, forall_mem_range.2 fun i => by_contra fun z => n ⟨i, z⟩⟩).2 _ ⟨none, rfl⟩)
  cases o
  exacts [mul_comm F.k _ ▸ DefinableFormula.pow ⟨c2.1, c2.2.1, c2.2.2.1⟩ _, (F.definable_of_prime_presentations _).pow _]

theorem scalar_tower_polynomial_comparison : finite_coordinate_condition_3 := fun v s D Γ ar => by
  obtain ⟨E, e, h⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv D D
  obtain ⟨Δ, g, h_loc_9566⟩ := exists_compatible_arithmetic_subgroup h v ar ar
  have b := field_tower_polynomial_criterion v h_loc_9566
  have g1 := (field_tower_polynomial_criterion v ar).g1
  let Z : Inv_100 Γ → Set (complex_coordinate_condition E.n ℝ) := fun F => {z | ∃ x ∈ D.X, ∃ y ∈ D.X, z = bound_succ_of_transfer e x y ∧ ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y}
  have mZ : ∀ F x y, bound_succ_of_transfer e x y ∈ Z F → ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y := fun F x y ⟨x', _, y', _, q, r⟩ => by
    obtain ⟨rfl, rfl⟩ := (transfer_mem_product_iff (Z := {x'}) (V := {y'})).1 ⟨x', rfl, y', rfl, q⟩
    exact r
  obtain ⟨_, ⟨F, ne, rfl⟩, m⟩ := b.n.wf (Z '' {F | F.siegel_family_limit_condition}) (Nonempty.image Z (exists_embedding_transcendental_image v s ar)) (by
    rintro _ ⟨F, -, rfl⟩
    refine (b.cl _).2 ⟨differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.2 ⟨fun _ ⟨x, s, y, t, k, _⟩ => k ▸ (mem_product_domain_iff h x y).2 ⟨s, t⟩, fun p t n => ?_⟩,
      saturation_eq_self_iff.2 fun γ m _ ⟨x, s, y, t, k, r⟩ => ?_⟩
    · obtain ⟨x, y, rfl⟩ := exists_split_fin_vector e p
      obtain ⟨i, j, n⟩ : ∃ i j, F.u i x * F.u j y ≠ F.u j x * F.u i y := by
        by_contra! z
        exact n ⟨x, ((mem_product_domain_iff h x y).1 t).1, y, ((mem_product_domain_iff h x y).1 t).2, rfl, z⟩
      refine ⟨_, (dyadic_quadratic_valuation_bound E).sub_mem ((dyadic_quadratic_valuation_bound E).mul_mem (left_coordinate_pullback_mem h v.ch (F.definable_of_prime_presentations i).1) (right_coordinate_pullback_mem h v.ch (F.definable_of_prime_presentations j).1))
        ((dyadic_quadratic_valuation_bound E).mul_mem (left_coordinate_pullback_mem h v.ch (F.definable_of_prime_presentations j).1) (right_coordinate_pullback_mem h v.ch (F.definable_of_prime_presentations i).1)), ?_, fun _ ⟨x, _, y, _, k, r⟩ => ?_⟩
      · simpa only [Pi.sub_apply, Pi.mul_apply, transfer_inl, transfer_inr, sub_ne_zero] using n
      · simp only [k, Pi.sub_apply, Pi.mul_apply, transfer_inl, transfer_inr, r i j, sub_self]
    obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    refine ⟨_, matrix_action_mem_of_maps_le v.lv (g1 i) s, _, matrix_action_mem_of_maps_le v.lv (g1 j) t, k ▸ arithmetic_action_block_sum _ _ _ _, fun p q => ?_⟩
    rw [(F.definable_of_prime_presentations p).2.1 α i x s, (F.definable_of_prime_presentations q).2.1 α i x s, (F.definable_of_prime_presentations p).2.1 β j y t, (F.definable_of_prime_presentations q).2.1 β j y t, mul_mul_mul_comm, r, mul_mul_mul_comm])
  obtain ⟨r, ⟨q⟩⟩ := Finite.exists_equiv_fin F.ι
  refine ⟨r, F.k, fun y i => F.u (q.symm i) y, ⟨fun i => ⟨(F.definable_of_prime_presentations _).1, (F.definable_of_prime_presentations _).2.1⟩, fun y u z => (ne y u).elim fun i n => n (by
    simpa using congrFun z (q i)), fun x s y t ⟨c, _, p⟩ => by_contra fun n => ?_⟩, fun i => (F.definable_of_prime_presentations _).2.2⟩
  obtain ⟨f, pair_eq_code_of_equality, f1, f2⟩ := (v.zero_free_polydisc_iff_ring_bifiltration D Γ g1).2.2 y t {x} (singleton_subset_iff.2 s) (finite_singleton x) n
  obtain ⟨l, map_ring_bifiltration_exp_mul_exp⟩ := id pair_eq_code_of_equality
  let G : Inv_100 Γ := ⟨F.k * l + F.k, Option F.ι × F.ι, fun o => (o.1.elim (f ^ F.k) fun i => F.u i ^ l) * F.u o.2, Nat.add_pos_right _ F.pos,
    fun ⟨o, j⟩ => DefinableFormula.mul (by
      cases o
      exacts [mul_comm F.k l ▸ DefinableFormula.pow ⟨(v.zero_free_polydisc_iff_ring_bifiltration D Γ g1).1 pair_eq_code_of_equality, map_ring_bifiltration_exp_mul_exp.2⟩ _, (F.definable_of_prime_presentations _).pow _]) (F.definable_of_prime_presentations j)⟩
  have nz : ∀ {i y}, F.u i y ≠ 0 → F.u i y ^ l * F.u i y ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ z) z
  have key := mZ G x y (m ⟨G, fun y u => (ne y u).elim fun i z => ⟨(some i, i), nz z⟩, rfl⟩ (fun _ ⟨x, s, y, t, k, w⟩ => ⟨x, s, y, t, k, fun i j => by
    obtain ⟨a, a0⟩ := ne x s
    obtain ⟨b, exi_122⟩ := ne y t
    have tez_100 : F.u a x ^ l * F.u a x * (F.u b y ^ l * F.u b y) = _ * (F.u a y ^ l * F.u a y) := w (some a, a) (some b, b)
    have twm_100 : F.u a x ^ l * F.u i x * (F.u a y ^ l * F.u j y) = F.u a x ^ l * F.u j x * (F.u a y ^ l * F.u i y) := w (some a, i) (some a, j)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero l a0) (left_ne_zero_of_mul (right_ne_zero_of_mul (tez_100 ▸ mul_ne_zero (nz a0) (nz exi_122))))) ?_
    rw [mul_mul_mul_comm, twm_100, mul_mul_mul_comm]⟩) ⟨x, s, y, t, rfl, fun i j => by
    have p : ∀ i, F.u i y = c * F.u i x := fun i => by simpa using congrFun p (q i)
    rw [p i, p j]; ring⟩)
  obtain ⟨a, a0⟩ := ne x s
  obtain ⟨j, eventually_eq_of_equal_invariants⟩ := ne y t
  have w : F.u a x ^ l * F.u a x * (f y ^ F.k * F.u j y) = f x ^ F.k * F.u j x * _ := key (some a, a) (none, j)
  rw [f2 x rfl, zero_pow F.pos.ne', zero_mul, zero_mul] at w
  exact mul_ne_zero (nz a0) (mul_ne_zero (pow_ne_zero _ f1) eventually_eq_of_equal_invariants) w

end finite_scale_index.WeightedAutomorphyFactor.ArithmeticPlaces

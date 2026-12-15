import P.ScaledMulMemFiltration_M93327
import P.IsIntegralOfPrimeLocalTests_M64353

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.R
open LieAlgebra LieModule Module
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H 𝔥 : LieSubalgebra ℂ 𝔤} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

variable (H ι κ) in
structure ArithmeticProjectorData where
  w : (ι → ℤ) →+ 𝔤 →ₗ[ℂ] ℂ
  el : (ι → ℂ) →ₗ[ℂ] 𝔤
  B : Basis κ ℂ 𝔤
  ω : κ → ι → ℤ
  mem_adjoin_iff_exists_preimage : ∀ x, x ∈ H ↔ ∃ y, el y = x
  uniform_submodule_of_bounds : ∀ v y, w v (el y) = ∑ i, v i * y i
  wt : ∀ k, ∀ x ∈ H, ⁅x, B k⁆ = w (ω k) x • B k
  norm_bound_operator_action : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0
  zero : ∀ k, ω k = 0 → B k ∈ H
  inj : ∀ k k', ω k = ω k' → ω k ≠ 0 → k = k'
  prime_ideal_criterion_of_residue_generator : ∀ i, ∃ k, ω k = Pi.single i 1
def prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (S : Set 𝔤) : LieSubalgebra ℂ 𝔤 where
  carrier := {z | ∀ s ∈ S, ⁅s, z⁆ = 0}
  add_mem' u v s a := by rw [lie_add, u s a, v s a, add_zero]
  zero_mem' s _ := lie_zero s
  smul_mem' c _ u s a := by rw [lie_smul, u s a, smul_zero]
  lie_mem' u v s a := by rw [leibniz_lie, u s a, v s a, zero_lie, lie_zero, add_zero]
def projection_sum_smul_eq_self (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, End.eigenspace (ad ℂ 𝔤 x) k
def lie_subalgebra_compatibility (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop :=
  ∃ x ∈ 𝔥 ⊓ H, projection_sum_smul_eq_self x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ projection_sum_smul_eq_self x
def matrix_transform_compatible (𝔥 : LieSubalgebra ℂ 𝔤) (N : Submodule ℂ 𝔤) : Prop := ∀ x ∈ 𝔥, ∀ z ∈ N, ⁅x, z⁆ ∈ N
def lie_subalgebra_condition (𝔥 : LieSubalgebra ℂ 𝔤) : Prop := ∀ I ≤ 𝔥.toSubmodule, matrix_transform_compatible 𝔥 I → I = ⊥ ∨ 𝔥.toSubmodule ≤ I
theorem iterated_ratio_analytic_criterion : matrix_transform_compatible 𝔥 𝔥.toSubmodule := fun _ a _ b => 𝔥.lie_mem a b
local notation "κ⟮" x ", " y "⟯" => killingForm ℂ _ x y
theorem mem_level_three_of_related (x y z : 𝔤) : κ⟮⁅x, y⁆, z⟯ = κ⟮x, ⁅y, z⁆⟯ := traceForm_apply_lie_apply ..
theorem analytic_growth_bound_of_local_estimates (x y z : 𝔤) : κ⟮⁅x, y⁆, z⟯ = -κ⟮y, ⁅x, z⁆⟯ := traceForm_apply_lie_apply' ..
theorem dot_product_ad_eq (x y : 𝔤) : κ⟮x, y⟯ = κ⟮y, x⟯ := traceForm_comm ..
theorem exists_finite_level_representatives [FiniteDimensional ℂ 𝔤] {N : Submodule ℂ 𝔤} (n : ∀ x ∈ N, (∀ y ∈ N, κ⟮x, y⟯ = 0) → x = 0) (φ : 𝔤 →ₗ[ℂ] ℂ) :
    ∃ t ∈ N, ∀ x ∈ N, κ⟮t, x⟯ = φ x := by
  obtain ⟨t, e⟩ := (((killingForm ℂ 𝔤).restrict N).toDual ⟨fun x a => Subtype.ext (n x x.2 fun y m => a ⟨y, m⟩),
    fun x a => Subtype.ext (n x x.2 fun y m => (dot_product_ad_eq _ _).trans (a ⟨y, m⟩))⟩).surjective (φ ∘ₗ N.subtype)
  exact ⟨t, t.2, fun x m => LinearMap.congr_fun e ⟨x, m⟩⟩
theorem coordinate_eq_zero_of_single_mem_span [FiniteDimensional ℂ 𝔤] {N I : Submodule ℂ 𝔤} (l : I ≤ N) (n : ∀ x ∈ N, (∀ y ∈ I, κ⟮x, y⟯ = 0) → x = 0) : N ≤ I :=
  fun x m => by
  by_contra c
  obtain ⟨φ, p, q⟩ := I.exists_dual_map_eq_bot_of_notMem c inferInstance
  obtain ⟨t, a, b⟩ := exists_finite_level_representatives (fun x m a => n x m fun y k => a y (l k)) φ
  exact p (by rw [← b x m, n t a fun y k => (b y (l k)).trans (q.le ⟨y, k, rfl⟩)]; simp)

namespace ArithmeticProjectorData
variable (R : ArithmeticProjectorData H ι κ) {x z e f e' : 𝔤} {u v y : ι → ℤ} {k : κ}
def specialize_integer_variables : (ι → ℤ) →+ 𝔤 := R.el.toAddMonoidHom.comp ((Int.castAddHom ℂ).compLeft ι)
def DifferentialHeightData (𝔥 : LieSubalgebra ℂ 𝔤) (v : ι → ℤ) (z : 𝔤) : Prop := ∀ x ∈ 𝔥 ⊓ H, ⁅x, z⁆ = R.w v x • z
structure IndicatorDecomposition (𝔥 : LieSubalgebra ℂ 𝔤) (v y : ι → ℤ) (e f : 𝔤) : Prop where
  t : IsSl2Triple (R.specialize_integer_variables y) e f
  mul_idempotent_both : e ∈ 𝔥
  matrix_coordinate_polynomial_of_nondegenerate : f ∈ 𝔥
  theta_valuation_criterion : R.DifferentialHeightData 𝔥 v e
  wf : R.DifferentialHeightData 𝔥 (-v) f
def relation_witness_row (𝔥 : LieSubalgebra ℂ 𝔤) (v y : ι → ℤ) : Prop := ∃ e f, R.IndicatorDecomposition 𝔥 v y e f
def T (𝔥 : LieSubalgebra ℂ 𝔤) : AddSubgroup (ι → ℤ) := 𝔥.toSubmodule.toAddSubgroup.comap R.specialize_integer_variables
theorem specialize_integer_variables_mem (y : ι → ℤ) : R.specialize_integer_variables y ∈ H := (R.mem_adjoin_iff_exists_preimage _).2 ⟨_, rfl⟩
theorem weight_specialize_eq_dot (v y : ι → ℤ) : R.w v (R.specialize_integer_variables y) = (v ⬝ᵥ y : ℤ) := (R.uniform_submodule_of_bounds _ _).trans (by simp [dotProduct])
theorem int (m : x ∈ H) (h : ∀ k, ∃ n : ℤ, R.w (R.ω k) x = n) : ∃ y, R.specialize_integer_variables y = x := by
  obtain ⟨y, rfl⟩ := (R.mem_adjoin_iff_exists_preimage x).1 m
  choose k e using R.prime_ideal_criterion_of_residue_generator
  choose n a using h
  exact ⟨fun i => n (k i), congrArg R.el (funext fun i => by simpa [e, R.uniform_submodule_of_bounds, Pi.single_apply] using (a (k i)).symm)⟩
theorem eval_ne_zero_iff_eventually (m : x ∈ H) (h : ∀ k, R.w (R.ω k) x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := (R.mem_adjoin_iff_exists_preimage x).1 m
  rw [show y = 0 from funext fun i => let ⟨k, e⟩ := R.prime_ideal_criterion_of_residue_generator i; by simpa [e, R.uniform_submodule_of_bounds, Pi.single_apply] using h k, map_zero]
theorem co (m : x ∈ H) (z : 𝔤) (k : κ) : R.B.repr ⁅x, z⁆ k = R.w (R.ω k) x * R.B.repr z k :=
  LinearMap.congr_fun (R.B.ext (f₁ := R.B.coord k ∘ₗ ad ℂ 𝔤 x) (f₂ := R.w (R.ω k) x • R.B.coord k) fun j => by
    classical
    rcases eq_or_ne j k with rfl | d
    · simp [R.wt j x m]
    simp [R.wt j x m, Finsupp.single_eq_of_ne d.symm]) z
theorem killing_pairing_ne_zero (m : x ∈ H) (n : z ∈ H) : κ⟮x, z⟯ = ∑ k, R.w (R.ω k) x * R.w (R.ω k) z := by
  classical
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ R.B]
  exact Finset.sum_congr rfl fun k _ => by simp [LinearMap.toMatrix_apply, R.co m, R.co n]
theorem triple_iterate_le_of_ack_bound (x y : ι → ℤ) : κ⟮R.specialize_integer_variables x, R.specialize_integer_variables y⟯ = Q R.ω x y := by
  rw [R.killing_pairing_ne_zero (R.specialize_integer_variables_mem x) (R.specialize_integer_variables_mem y)]
  simp [weight_specialize_eq_dot, Q]
theorem exists_diagonalizing_matrix (k : κ) : R.DifferentialHeightData 𝔥 (R.ω k) (R.B k) := fun x m => R.wt k x m.2
variable {R}
theorem DifferentialHeightData.ana_100 (h : R.DifferentialHeightData 𝔥 v z) (d : R.B.repr z k ≠ 0) (x : 𝔤) (m : x ∈ 𝔥 ⊓ H) : R.w (R.ω k) x = R.w v x :=
  mul_right_cancel₀ d ((R.co m.2 z k).symm.trans (by simp [h x m]))
theorem DifferentialHeightData.ex (h : R.DifferentialHeightData 𝔥 v z) (d : z ≠ 0) : ∃ k, ∀ x ∈ 𝔥 ⊓ H, R.w (R.ω k) x = R.w v x := by
  by_contra c
  exact d (R.B.forall_coord_eq_zero_iff.1 fun k => by_contra fun q => c ⟨k, h.ana_100 q⟩)
omit [Fintype κ] in
theorem DifferentialHeightData.reindex_bounded_family (h : R.DifferentialHeightData 𝔥 v z) (a : ∀ x ∈ 𝔥 ⊓ H, R.w u x = R.w v x) : R.DifferentialHeightData 𝔥 u z := fun x m => a x m ▸ h x m
omit [Fintype κ] in
theorem DifferentialHeightData.exists_simple_lie_retract (h : R.DifferentialHeightData 𝔥 v z) (a : R.DifferentialHeightData 𝔥 u e) : R.DifferentialHeightData 𝔥 (u + v) ⁅e, z⁆ := fun x m => by
  rw [leibniz_lie, h x m, a x m, smul_lie, lie_smul, map_add, LinearMap.add_apply, add_smul]
omit [Fintype κ] in
theorem DifferentialHeightData.mul_vec_eq_zero_iff_of_intertwining (h : R.DifferentialHeightData 𝔥 v z) (a : R.DifferentialHeightData 𝔥 u e) (d : κ⟮e, z⟯ ≠ 0) : R.DifferentialHeightData 𝔥 (-u) z := h.reindex_bounded_family fun x m => by
  have := analytic_growth_bound_of_local_estimates x e z
  simp only [h x m, a x m, map_smul, LinearMap.smul_apply, smul_eq_mul, ← neg_mul] at this
  simp [mul_right_cancel₀ d this]
variable (R) in
theorem exists_approx_of_decomposition_invariant {N p : Submodule ℂ 𝔤} (s : matrix_transform_compatible (𝔥 ⊓ H) N) (h : ∀ k, ∀ z ∈ N, z ≠ 0 → R.DifferentialHeightData 𝔥 (R.ω k) z → z ∈ p) : N ≤ p := fun z m => by
  classical
  induction n : (R.B.repr z).support.card using Nat.strong_induction_on generalizing z with | _ n i =>
  rcases eq_or_ne z 0 with rfl | d
  · exact zero_mem _
  obtain ⟨k, a⟩ := not_forall.1 (mt R.B.forall_coord_eq_zero_iff.1 d)
  by_contra c
  refine c (h k z m d fun x b => R.B.ext_elem fun j => by_contra fun q => c ?_)
  rw [R.co b.2, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_mul_right_iff, not_or] at q
  have : ∀ j, R.B.repr z j ≠ 0 → ⁅x, z⁆ - R.w (R.ω j) x • z ∈ p := fun j a => i _ (n ▸ Finset.card_lt_card ⟨fun l b' =>
    Finsupp.mem_support_iff.2 fun z => by simp [R.co b.2, z] at b', fun l => by
      simpa [R.co b.2] using l (Finsupp.mem_support_iff.2 a)⟩) _ (sub_mem (s x b z m) (N.smul_mem _ m)) rfl
  refine (p.smul_mem_iff (sub_ne_zero.2 q.1)).1 ?_
  convert sub_mem (this k a) (this j q.2) using 1
  module
theorem _root_.finite_scale_index.LT.R.matrix_transform_compatible.t {N : Submodule ℂ 𝔤} (s : matrix_transform_compatible 𝔥 N) : matrix_transform_compatible (𝔥 ⊓ H) N := fun x a => s x a.1
section
variable (t : R.IndicatorDecomposition 𝔥 v y e f)
include t
theorem IndicatorDecomposition.pow_mul_mem_of_span_mul_le : R.specialize_integer_variables y ∈ 𝔥 ⊓ H := ⟨t.t.lie_e_f ▸ 𝔥.lie_mem t.mul_idempotent_both t.matrix_coordinate_polynomial_of_nondegenerate, R.specialize_integer_variables_mem y⟩
theorem IndicatorDecomposition.symm : R.IndicatorDecomposition 𝔥 (-v) (-y) f e := ⟨map_neg R.specialize_integer_variables y ▸ t.t.symm, t.matrix_coordinate_polynomial_of_nondegenerate, t.mul_idempotent_both, t.wf, (neg_neg v).symm ▸ t.theta_valuation_criterion⟩
theorem IndicatorDecomposition.exists_rescaled_parameter_bounds : v ⬝ᵥ y = 2 := by
  have := smul_left_injective ℂ t.t.e_ne_zero ((t.theta_valuation_criterion _ t.pow_mul_mem_of_span_mul_le).symm.trans (t.t.lie_h_e_smul ℂ))
  rw [weight_specialize_eq_dot] at this
  exact_mod_cast this
theorem IndicatorDecomposition.shifted_commutator_sandwich_eq_zero (m : x ∈ 𝔥 ⊓ H) : κ⟮R.specialize_integer_variables y, x⟯ = R.w v x * κ⟮e, f⟯ := by
  rw [← t.t.lie_e_f, mem_level_three_of_related, ← lie_skew, t.wf x m]; simp
end
theorem IndicatorDecomposition.mul_106 (t : R.IndicatorDecomposition 𝔥 v y e f) : 2 * κ⟮e, f⟯ = Q R.ω y y := by rw [← triple_iterate_le_of_ack_bound, t.shifted_commutator_sandwich_eq_zero t.pow_mul_mem_of_span_mul_le, weight_specialize_eq_dot, t.exists_rescaled_parameter_bounds]; simp
theorem IndicatorDecomposition.exists_bounded_germ_expression (t : R.IndicatorDecomposition 𝔥 v y e f) : IsTraceDualFrame R.ω (R.T 𝔥) v y := ⟨t.pow_mul_mem_of_span_mul_le.1, t.exists_rescaled_parameter_bounds, fun x m => by
  have := t.shifted_commutator_sandwich_eq_zero ⟨m, R.specialize_integer_variables_mem x⟩
  rw [triple_iterate_le_of_ack_bound, weight_specialize_eq_dot] at this
  exact_mod_cast (by rw [this, ← t.mul_106]; ring : (2 * Q R.ω y x : ℂ) = Q R.ω y y * (v ⬝ᵥ x : ℤ))⟩
theorem IndicatorDecomposition.com_109 (t : R.IndicatorDecomposition 𝔥 v y e f) : κ⟮e, f⟯ ≠ 0 := fun z => (t.exists_bounded_germ_expression.localized_indicator_weight_sub_eq R.prime_ideal_criterion_of_residue_generator).ne' (by simpa [z] using t.mul_106.symm)
variable [FiniteDimensional ℂ 𝔤]
theorem IndicatorDecomposition.exists_root_reflection_matrix (t : R.IndicatorDecomposition 𝔥 v y e f) {N : Submodule ℂ 𝔤} (s : matrix_transform_compatible 𝔥 N) (m : z ∈ N) (d : z ≠ 0) (a : R.DifferentialHeightData 𝔥 u z) :
    ∃ z' ∈ N, z' ≠ 0 ∧ R.DifferentialHeightData 𝔥 (u - (u ⬝ᵥ y) • v) z' := by
  obtain ⟨n, p, z', q, r⟩ := exists_basis_with_residue_control t.t (fun j => {z ∈ N | R.DifferentialHeightData 𝔥 (u + j • v) z}) (fun j z b => ⟨s _ t.mul_idempotent_both _ b.1, by
    convert b.2.exists_simple_lie_retract t.theta_valuation_criterion using 1; module⟩) (fun j z b => ⟨s _ t.matrix_coordinate_polynomial_of_nondegenerate _ b.1, by convert b.2.exists_simple_lie_retract t.wf using 1; module⟩)
    ⟨m, by simpa using a⟩ d (a _ t.pow_mul_mem_of_span_mul_le)
  obtain rfl : u ⬝ᵥ y = n := by rw [weight_specialize_eq_dot] at p; exact_mod_cast p
  exact ⟨z', q.1, r, by convert q.2 using 1; module⟩
theorem use (m : x ∈ 𝔥 ⊓ H) (n : ∀ j : ℤ, R.w (R.ω k) x ≠ j) {𝔯 : LieSubalgebra ℂ 𝔤} (d : Non_101 𝔯) (a : e ∈ 𝔯) (b : f ∈ 𝔯)
    (c : ⁅e, f⁆ ≠ 0) (l : matrix_transform_compatible 𝔥 𝔯.toSubmodule) (q : 𝔯.toSubmodule ≤ projection_sum_smul_eq_self x) : lie_subalgebra_compatibility H 𝔥 := by
  obtain ⟨𝔰, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := scaled_mul_mem_filtration d a b c
  refine ⟨x, m, fun z => ?_, 𝔰, s1, s2, fun y a => mul_vec_eq_zero_of_det_ne_zero ((𝔯.mem_normalizer_iff y).2 (l y a)), fun _ a => q (determinant_product_equations_of_pos a)⟩
  refine absurd ((iSup_le fun j y a => ?_ : projection_sum_smul_eq_self x ≤ LinearMap.ker (R.B.coord k)) (z.ge (Submodule.mem_top (x := R.B k)))) (by simp)
  have := R.co m.2 y k
  rw [show ⁅x, y⁆ = _ from End.mem_eigenspace_iff.1 a] at this
  simpa [(n j).symm] using this
include R in
theorem submodule_condition_of_centralizing (m : x ∈ 𝔥 ⊓ H) (n : x ≠ 0) {𝔯 : LieSubalgebra ℂ 𝔤} (d : Non_101 𝔯) (a : e ∈ 𝔯) (b : f ∈ 𝔯)
    (c : ⁅e, f⁆ ≠ 0) (l : matrix_transform_compatible 𝔥 𝔯.toSubmodule) (q : ∀ z ∈ 𝔯, ⁅x, z⁆ = 0) : lie_subalgebra_compatibility H 𝔥 := by
  obtain ⟨k, p⟩ := not_forall.1 (mt (R.eval_ne_zero_iff_eventually m.2) n)
  refine use (R := R) (k := k) (LieSubalgebra.smul_mem _ (2 * R.w (R.ω k) x)⁻¹ m) (fun j z => ?_) d a b c l fun z a =>
    Submodule.mem_iSup_of_mem 0 (End.mem_eigenspace_iff.2 (by simp [q z a]))
  rw [map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero p)] at z
  have : (1 : ℤ) = 2 * j := by exact_mod_cast mul_left_cancel₀ p (by linear_combination z : _ * (1 : ℂ) = _ * (2 * j))
  omega
omit [FiniteDimensional ℂ 𝔤] in
theorem gen (s : lie_subalgebra_condition 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) (m : x ∈ 𝔥 ⊓ H) (d : x ≠ 0) {K : LieSubalgebra ℂ 𝔤}
    (h : ∀ k, ∀ z ∈ 𝔥, z ≠ 0 → R.DifferentialHeightData 𝔥 (R.ω k) z → R.w (R.ω k) x ≠ 0 → z ∈ K) : 𝔥 ≤ K := by
  let S := LieSubalgebra.lieSpan ℂ 𝔤 {z ∈ 𝔥 | ∃ v, R.DifferentialHeightData 𝔥 v z ∧ R.w v x ≠ 0}
  have l : S ≤ K := LieSubalgebra.lieSpan_le.2 fun z ⟨a, v, b, c⟩ => by
    rcases eq_or_ne z 0 with rfl | d
    · exact zero_mem _
    obtain ⟨k, q⟩ := b.ex d
    exact h k z a d (b.reindex_bounded_family q) (q x m ▸ c)
  refine fun _ q => l (((s S.toSubmodule (LieSubalgebra.lieSpan_le.2 fun _ a => a.1)
    fun z a => (S.mem_normalizer_iff z).1 (R.exists_approx_of_decomposition_invariant (p := S.normalizer.toSubmodule) iterated_ratio_analytic_criterion.t (fun k z a _ b => ?_) a)).resolve_left
    fun z => d (c x m (R.exists_approx_of_decomposition_invariant (p := LinearMap.ker (ad ℂ 𝔤 x)) iterated_ratio_analytic_criterion.t fun k e e1 e2 spe_100 => by_contra fun finite_prime_condition_of_max_valuation_diff => e2 (z.le
      (LieSubalgebra.subset_lieSpan ⟨e1, _, spe_100, fun z => finite_prime_condition_of_max_valuation_diff ((spe_100 x m).trans (by rw [z, zero_smul]))⟩))))) q)
  rcases eq_or_ne (R.w (R.ω k) x) 0 with q | q
  · refine (S.mem_normalizer_iff z).2 fun y m => ?_
    induction m using LieSubalgebra.lieSpan_induction with
    | zero => rw [lie_zero]; exact zero_mem _
    | add _ _ _ _ u v => rw [lie_add]; exact add_mem u v
    | smul _ _ _ u => rw [lie_smul]; exact S.smul_mem _ u
    | lie _ _ s t u v => rw [leibniz_lie]; exact add_mem (S.lie_mem u t) (S.lie_mem s v)
    | mem y m => exact LieSubalgebra.subset_lieSpan ⟨𝔥.lie_mem a m.1, m.2.elim fun v c => ⟨_, c.1.exists_simple_lie_retract b, by simpa [q] using c.2⟩⟩
  exact S.le_normalizer (LieSubalgebra.subset_lieSpan ⟨a, _, b, q⟩)

variable (nd : Non_101 𝔥) (sc : ∀ z ∈ 𝔥, (∀ x ∈ 𝔥 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H)
include nd sc
omit [FiniteDimensional ℂ 𝔤] in
include R in
theorem eq_zero_of_killing_orthogonal (x : 𝔤) (m : x ∈ 𝔥 ⊓ H) (h : ∀ y ∈ 𝔥 ⊓ H, κ⟮x, y⟯ = 0) : x = 0 :=
  nd x m.1 (R.exists_approx_of_decomposition_invariant (p := LinearMap.ker (killingForm ℂ 𝔤 x)) iterated_ratio_analytic_criterion.t fun _ z a _ b => by_contra fun c => c (h z ⟨a, sc z a fun y k => by
    simpa using b.mul_vec_eq_zero_iff_of_intertwining (u := 0) (fun y k => by simpa using R.norm_bound_operator_action y k.2 x m.2) c y k⟩))
theorem exi_200 (a : e ∈ 𝔥) (d : e ≠ 0) (b : R.DifferentialHeightData 𝔥 v e) (c : R.w v x ≠ 0) (m : x ∈ 𝔥 ⊓ H) : ∃ y f, R.IndicatorDecomposition 𝔥 v y e f := by
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ : ∃ f ∈ 𝔥, R.DifferentialHeightData 𝔥 (-v) f ∧ κ⟮e, f⟯ ≠ 0 := by_contra fun q =>
    d (nd e a (R.exists_approx_of_decomposition_invariant (p := LinearMap.ker (killingForm ℂ 𝔤 e)) iterated_ratio_analytic_criterion.t fun _ z a _ w => by_contra fun c => q ⟨z, a, w.mul_vec_eq_zero_iff_of_intertwining b c, c⟩))
  have t : ⁅e, f⁆ ∈ 𝔥 ⊓ H := ⟨𝔥.lie_mem a f1, sc _ (𝔥.lie_mem a f1) fun y k => by simpa using f2.exists_simple_lie_retract b y k⟩
  have n : R.w v ⁅e, f⁆ ≠ 0 := fun z => by
    obtain ⟨j, q⟩ := polynomial_lift_specialization (L := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero {⁅e, f⁆}) (M := 𝔤) (n := ⁅(⟨e, by rintro _ rfl; simp [b _ t, z]⟩ : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero {⁅e, f⁆}),
      (⟨f, by rintro _ rfl; simp [f2 _ t, z]⟩ : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero {⁅e, f⁆})⁆) (LieSubmodule.lie_mem_lie trivial trivial)
      fun y => Subtype.ext (Subtype.prop (p := (· ∈ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero {⁅e, f⁆})) _ _ rfl)
    have := mem_level_three_of_related e f x
    rw [R.eval_ne_zero_iff_eventually t.2 fun k => eq_zero_of_pow_eq_zero (n := j) ((smul_eq_zero.1 ((End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2
      (R.wt k _ t.2), R.B.ne_zero k⟩ j).symm.trans (LinearMap.congr_fun q _))).resolve_right (R.B.ne_zero k)), ← lie_skew, f2 x m] at this
    simp [c, map_ring_bifiltration_exp_mul_exp] at this
  have s : IsSl2Triple ((2 / R.w v ⁅e, f⁆) • ⁅e, f⁆) e ((2 / R.w v ⁅e, f⁆) • f) :=
    ⟨smul_ne_zero (div_ne_zero two_ne_zero n) fun z => n (by rw [z, map_zero]), lie_smul .., by
      rw [smul_lie, b _ t, smul_smul, div_mul_cancel₀ _ n, two_smul, two_smul], by
      rw [smul_lie, lie_smul, f2 _ t, smul_comm (2 / _) (R.w _ _), smul_smul, map_neg, LinearMap.neg_apply, mul_neg,
        div_mul_cancel₀ _ n, neg_smul, two_smul, two_smul]⟩
  obtain ⟨y, q⟩ := R.int (H.smul_mem _ t.2) fun k => (exists_basis_with_residue_control s (fun _ => Set.univ) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    trivial (R.B.ne_zero k) (R.wt k _ (H.smul_mem _ t.2))).imp fun _ a => a.1
  exact ⟨y, _, q ▸ s, a, 𝔥.smul_mem _ f1, b, fun x m => by rw [lie_smul, f2 x m, smul_comm]⟩
theorem IndicatorDecomposition.exists_branched_fibers_and_pullback (t : R.IndicatorDecomposition 𝔥 v y e f) (a : e' ∈ 𝔥) (b : R.DifferentialHeightData 𝔥 v e') : ∃ c : ℂ, e' = c • e := by
  have m := sub_mem a (𝔥.smul_mem (κ⟮e', f⟯ / κ⟮e, f⟯) t.mul_idempotent_both)
  have w : R.DifferentialHeightData 𝔥 v (e' - (κ⟮e', f⟯ / κ⟮e, f⟯) • e) := fun x k => by rw [lie_sub, lie_smul, b x k, t.theta_valuation_criterion x k]; module
  refine ⟨_, sub_eq_zero.1 (low t.t (k := 2) (by rw [w _ t.pow_mul_mem_of_span_mul_le, weight_specialize_eq_dot, t.exists_rescaled_parameter_bounds]) (R.eq_zero_of_killing_orthogonal nd sc _ ⟨𝔥.lie_mem t.matrix_coordinate_polynomial_of_nondegenerate m,
    sc _ (𝔥.lie_mem t.matrix_coordinate_polynomial_of_nondegenerate m) fun y k => by simpa using w.exists_simple_lie_retract t.wf y k⟩ fun x k => ?_) two_pos)⟩
  rw [mem_level_three_of_related, ← lie_skew, w x k]
  simp [dot_product_ad_eq f, t.com_109]
theorem minimal_relation_of_independent_eval (s : lie_subalgebra_condition 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) {U : Submodule ℂ 𝔤} (l : U ≤ (𝔥 ⊓ H).toSubmodule)
    (m : x ∈ U) (d : x ≠ 0) (h : ∀ v y, R.relation_witness_row 𝔥 v y → R.w v x ≠ 0 → R.specialize_integer_variables y ∈ U) : (𝔥 ⊓ H).toSubmodule ≤ U := by
  refine coordinate_eq_zero_of_single_mem_span l fun t a b => c t a fun z q => gen (R := R) (K := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero {t}) s c (l m) d (fun k z map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le four_tuple_coordinates => ?_) q t rfl
  rintro _ rfl
  obtain ⟨y, f, p⟩ := exi_200 nd sc map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le four_tuple_coordinates (l m)
  rw [unit_equation_ratio_height_le _ a, (mul_eq_zero.1 ((p.shifted_commutator_sandwich_eq_zero a).symm.trans ((dot_product_ad_eq _ _).trans (b _ (h _ y ⟨_, _, p⟩ four_tuple_coordinates))))).resolve_right p.com_109, zero_smul]
theorem exists_subst_hom_preserving_constant (s : lie_subalgebra_condition 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) {Y : Set (ι → ℤ)} (l : Y ⊆ R.T 𝔥) (m : y ∈ Y) (d : y ≠ 0)
    (h : ∀ v y, R.relation_witness_row 𝔥 v y → ∀ x ∈ Y, x - (v ⬝ᵥ x) • y ∈ Y) : (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ (R.specialize_integer_variables '' Y) := by
  have p := Submodule.subset_span (R := ℂ) (Set.mem_image_of_mem R.specialize_integer_variables m)
  refine minimal_relation_of_independent_eval (R := R) nd sc s c (Submodule.span_le.2 (by rintro _ ⟨x, a, rfl⟩; exact ⟨l a, R.specialize_integer_variables_mem x⟩)) p
    (fun z => d (eq_zero_of_quadratic_nonpos R.prime_ideal_criterion_of_residue_generator (by simpa [z] using (R.triple_iterate_le_of_ack_bound y y).symm : _ = _).le)) fun v y' a n => (Submodule.smul_mem_iff _ n).1 ?_
  convert sub_mem p (Submodule.subset_span (Set.mem_image_of_mem R.specialize_integer_variables (h v y' a y m))) using 1
  rw [map_sub, map_zsmul, weight_specialize_eq_dot, sub_sub_cancel, Int.cast_smul_eq_zsmul]
theorem submodule_bound_of_projector (g : ¬ lie_subalgebra_compatibility H 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) (R : ArithmeticProjectorData H ι κ) : lie_subalgebra_condition 𝔥 := fun I l s => by
  have p : ∀ I ≤ 𝔥.toSubmodule, matrix_transform_compatible 𝔥 I → I ≠ ⊥ → ∃ t ∈ I, t ∈ H ∧ ∃ e ∈ I, ⁅t, e⁆ ≠ 0 := fun I l s d => by
    by_contra! q
    refine d (eq_bot_iff.2 (R.exists_approx_of_decomposition_invariant s.t fun k z a b w => ?_))
    by_cases n : ∀ x ∈ 𝔥 ⊓ H, R.w (R.ω k) x = 0
    · have m := sc z (l a) fun x m => by rw [w x m, n x m, zero_smul]
      refine c z ⟨l a, m⟩ (R.exists_approx_of_decomposition_invariant (p := LinearMap.ker (ad ℂ 𝔤 z)) iterated_ratio_analytic_criterion.t fun k e e1 e2 spe_100 => ?_)
      have := q z a m _ (s e e1 z a)
      rw [← lie_skew e, spe_100 z ⟨l a, m⟩, lie_neg, lie_smul, neg_eq_zero, smul_eq_zero] at this
      exact this.elim (fun o => (spe_100 z ⟨l a, m⟩).trans (by rw [o, zero_smul])) id
    push Not at n
    obtain ⟨x, m, n⟩ := n
    obtain ⟨y, f, t⟩ := exi_200 nd sc (l a) b w n m
    have := q _ (t.symm.t.lie_e_f ▸ s f t.matrix_coordinate_polynomial_of_nondegenerate z a) (R.specialize_integer_variables_mem _) z a
    rw [w _ t.symm.pow_mul_mem_of_span_mul_le, weight_specialize_eq_dot, dotProduct_neg, t.exists_rescaled_parameter_bounds] at this
    simpa using this
  refine or_iff_not_imp_left.2 fun d => coordinate_eq_zero_of_single_mem_span l fun x m o => by_contra fun n => g ?_
  let J := 𝔥.toSubmodule ⊓ (killingForm ℂ 𝔤).orthogonal I
  have j : matrix_transform_compatible 𝔥 J := fun x a z b => ⟨𝔥.lie_mem a b.1, fun y k => (mem_level_three_of_related y x z).symm.trans (b.2 _ (lie_skew y x ▸ neg_mem (s x a y k)))⟩
  have cm : ∀ x ∈ J, ∀ y ∈ I, ⁅x, y⁆ = 0 := fun x a y b => nd _ (𝔥.lie_mem a.1 (l b)) fun z k =>
    (mem_level_three_of_related ..).trans ((dot_product_ad_eq _ _).trans (a.2 _ (lie_skew y z ▸ neg_mem (s z k y b))))
  obtain ⟨t, t1, t2, e, -, matrix_submodule_bound_combined⟩ := p J inf_le_left j fun z => n (z.le ⟨m, fun y k => (dot_product_ad_eq _ _).trans (o y k)⟩)
  obtain ⟨u, u1, -, f, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := p I l s d
  refine R.submodule_condition_of_centralizing ⟨t1.1, t2⟩ (fun z => matrix_submodule_bound_combined (by rw [z, zero_lie])) (𝔯 := ⟨I, fun a b => s _ (l a) _ b⟩) (fun z a b => by_contra fun n => ?_)
    u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero s (cm t t1)
  obtain ⟨t, t1, -, e, e1, matrix_submodule_bound_combined⟩ := p (I ⊓ J) (inf_le_left.trans l) (fun x a z b => ⟨s x a z b.1, j x a z b.2⟩)
    fun q => n (q.le ⟨a, l a, fun y k => (dot_product_ad_eq _ _).trans (b y k)⟩)
  exact matrix_submodule_bound_combined (cm t t1.2 e e1.1)

end ArithmeticProjectorData
end finite_scale_index.LT.R

import P.CompareCompatibleMatrixImages_M35072
import P.PadicComplexValuation_M83859

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.MatrixModules
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.LT.A
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (exi_103 exists_uniform_fixed_space_bounds SeparatedWeightBounds)
variable {n N l l₀ : ℕ}

section
variable {L : IntegralLieBracket n} {π : transform_compatible n ℂ} {x : complex_coordinate_condition n ℂ}
def ConvexCoordinateChart (L : IntegralLieBracket n) (π : transform_compatible n ℂ) : Prop := ∀ y, Commute π (ad L ℂ y)
def is_lie_invariant (L : IntegralLieBracket n) (W : Submodule ℂ (complex_coordinate_condition n ℂ)) : Prop := ∀ x, ∀ y ∈ W, B L x y ∈ W
theorem ConvexCoordinateChart.r (h : ConvexCoordinateChart L π) (x y) : π *ᵥ B L x y = B L x (π *ᵥ y) := by rw [bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, mulVec_mulVec, mulVec_mulVec, (h x).eq]
theorem ConvexCoordinateChart.affine_lie_morphism_of_torsion_fixed (h : ConvexCoordinateChart L π) (x y) : π *ᵥ B L x y = B L (π *ᵥ x) y := by rw [prod_linear_combinations_eq_det_smul x, mulVec_neg, h.r, ← prod_linear_combinations_eq_det_smul]
variable (k : (scaled_mul_mem_filtration L ℂ).det ≠ 0)
include k
theorem eq_zero_of_pairing_zero (h : ∀ z, z ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero k (funext fun i => (single_one_dotProduct i _).symm.trans (h _))
theorem sq_le_sum_coeff_mul_sum_norm (h : ∀ z y, B L x (B L z (B L x y)) = 0) : x = 0 := eq_zero_of_pairing_zero k fun z => (dot_killing_mul_vec_eq_trace_2 _ _).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun y => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact (congrArg (B L z) (h z y)).trans (map_zero _)⟩).eq_zero
theorem ConvexCoordinateChart.exists_bounded_local_ideal_expansion (h : ConvexCoordinateChart L π) (e : π * π = 0) : π = 0 := ext_iff_mulVec.2 fun x => (sq_le_sum_coeff_mul_sum_norm k fun z y => by
  rw [← h.affine_lie_morphism_of_torsion_fixed x y, ← h.r, ← h.r, ← h.affine_lie_morphism_of_torsion_fixed, mulVec_mulVec, e, zero_mulVec]).trans (zero_mulVec x).symm
theorem proj_comp_smul_add {W : Submodule ℂ (complex_coordinate_condition n ℂ)} (w : is_lie_invariant L W) : ∃ π, ConvexCoordinateChart L π ∧ (∀ x, π *ᵥ x ∈ W) ∧ (∀ y ∈ W, π *ᵥ y = y) ∧
    ∀ y, (∀ z ∈ W, B L y z = 0) → π *ᵥ y = 0 := by
  have o : ∀ {y}, y ∈ (toBilin' (scaled_mul_mem_filtration L ℂ)).orthogonal W ↔ ∀ z ∈ W, z ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ y = 0 := by
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, toBilin'_apply', implies_true]
  have ist_100 : is_lie_invariant L ((toBilin' (scaled_mul_mem_filtration L ℂ)).orthogonal W) := fun x y m => o.2 fun z u => by
    rw [bracket_eq_ad_mul_vec_1, ← neg_eq_zero, ← ad_skew_adjoint]; exact o.1 m _ (w x z u)
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (scaled_mul_mem_filtration L ℂ)) (W := W) fun a b e => by
    rwa [toBilin'_apply', scaled_pairing_comm, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun x a b => sq_le_sum_coeff_mul_sum_norm k fun z y => eq_zero_of_pairing_zero k fun v => by
      rw [prod_linear_combinations_eq_det_smul x, mulVec_neg, dotProduct_neg, bracket_eq_ad_mul_vec_1, ← ad_skew_adjoint, ← bracket_eq_ad_mul_vec_1, prod_linear_combinations_eq_det_smul _ v]
      exact o.1 b _ (neg_mem (w _ _ (w _ _ (prod_linear_combinations_eq_det_smul x y ▸ neg_mem (w y x a))))))
  have p : ∀ x, LinearMap.toMatrix' (W.projection _ c) *ᵥ x = W.projection _ c x := fun x => LinearMap.toMatrix'_mulVec _ _
  have p1 : ∀ y ∈ W, W.projection _ c y = y := fun y m => Submodule.projection_apply_left c ⟨y, m⟩
  have p2 : ∀ y ∈ (toBilin' (scaled_mul_mem_filtration L ℂ)).orthogonal W, W.projection _ c y = 0 := fun y m => Submodule.projection_apply_right c ⟨y, m⟩
  have d : ConvexCoordinateChart L (LinearMap.toMatrix' (W.projection _ c)) := fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl c y
    rw [← mulVec_mulVec, ← mulVec_mulVec, p, p, ← bracket_eq_ad_mul_vec_1, ← bracket_eq_ad_mul_vec_1, map_add, map_add, map_add, p1 _ u.2, p2 _ v.2, p1 _ (w _ _ u.2),
      p2 _ (ist_100 _ _ v.2), add_zero, add_zero]
  refine ⟨_, d, fun x => p x ▸ Submodule.projection_apply_mem c x, fun y m => (p y).trans (p1 y m), fun y e => sq_le_sum_coeff_mul_sum_norm k fun z v => ?_⟩
  rw [← d.affine_lie_morphism_of_torsion_fixed, d.r, e _ (p _ ▸ Submodule.projection_apply_mem c _)]
end

variable {H : WeightedLieBasis N l} {H₀ : WeightedLieBasis n l₀} {x x' : complex_coordinate_condition N ℂ} {i i' : Fin N} {j j' : Fin n}
abbrev antilinear_part_eq (i : Fin N) : complex_coordinate_condition N ℂ := Pi.single i 1
abbrev hypersurface_complexity_bound_1 (H : WeightedLieBasis N l) := integer_relation_submodule H ℂ {0}
def exists_bounded_projective_scaling (H : WeightedLieBasis N l) (i : Fin N) : complex_coordinate_condition N ℂ →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i i).comp (matrix_to_derivation_polynomial H.L ℂ)
def WeightedAutomorphyFactor (H : WeightedLieBasis N l) (ν : Fin l → ℤ) (h : complex_coordinate_condition N ℂ) : Prop := h ∈ hypersurface_complexity_bound_1 H ∧ ∀ i, exists_bounded_projective_scaling H i h = (H.wt i ⬝ᵥ ν : ℤ)
theorem adjoint_chart_relation : exists_bounded_projective_scaling H i x = ad H.L ℂ x i i := rfl
theorem antilinear_part_ne_zero : antilinear_part_eq i ≠ 0 := fun e => by simpa using congrFun e i
theorem adjoint_eq_diagonal (h : x ∈ hypersurface_complexity_bound_1 H) : ad H.L ℂ x = diagonal (exists_bounded_projective_scaling H · x) := Matrix.ext fun a b => by
  by_cases e : a = b
  · rw [e, diagonal_apply_eq, adjoint_chart_relation]
  · rw [diagonal_apply_ne _ e, adjoint_eq_diagonal_1 h, diagonal_apply_ne _ e]
theorem diagonal_action_apply (h : x ∈ hypersurface_complexity_bound_1 H) (v i) : B H.L x v i = exists_bounded_projective_scaling H i x * v i := by rw [bracket_eq_ad_mul_vec_1, adjoint_eq_diagonal h, mulVec_diagonal]
theorem hypersurface_scaling_eq (h : x ∈ hypersurface_complexity_bound_1 H) (i) : B H.L x (antilinear_part_eq i) = exists_bounded_projective_scaling H i x • antilinear_part_eq i := by rw [bracket_eq_ad_mul_vec_1, adjoint_eq_diagonal h, binary_lie_comparison_property.diagonal_mul_vec_single]
theorem weighted_sum_comp_vec_mul {R : Type} [CommRing R] (u : Fin l₀ → Rˣ) (V : Matrix (Fin l) (Fin l₀) ℤ) (w) : exi_103 (fun k => exi_103 u (V k)) w = exi_103 u (w ᵥ* V) := by
  simp only [exi_103, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun k _ => binary_lie_comparison_property.prod_powers_eq_pow_dot_product (fun a => V a k) w (u k))
section
variable (σ : Std H)
include σ
theorem exists_uniform_factorial_threshold : SeparatedWeightHypotheses H ℂ ∧ SeparatedWeightBounds H ℂ := let ⟨c, _, h⟩ := σ.exists_factorial_unit_threshold_of_std; h c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
theorem mul_ad_eq_zero_of_weights : (scaled_mul_mem_filtration H.L ℂ).det ≠ 0 := (exists_uniform_factorial_threshold σ).1.scaled_mul_mem_filtration.ne_zero
theorem dependent_of_bounded_fraction (h : x ∈ hypersurface_complexity_bound_1 H) : ∃ t : Fin l → ℂ, ∀ i, exists_bounded_projective_scaling H i x = ∑ k, H.wt i k * t k :=
  (σ.exists_ad_parameter h).imp fun t e i => by rw [adjoint_chart_relation, e, coefficient_bound_of_algebraic_independence, diagonal_apply_eq]; rfl
theorem projective_scaling_eq_zero_of_weight_zero (h : x ∈ hypersurface_complexity_bound_1 H) (e : H.wt i = 0) : exists_bounded_projective_scaling H i x = 0 := by obtain ⟨t, u⟩ := dependent_of_bounded_fraction σ h; simp [u, e]
theorem projective_scaling_independent (h : x ∈ hypersurface_complexity_bound_1 H) (e : H.wt i = H.wt i') : exists_bounded_projective_scaling H i x = exists_bounded_projective_scaling H i' x := by obtain ⟨t, u⟩ := dependent_of_bounded_fraction σ h; simp [u, e]
theorem projective_scaling_sign_change (h : x ∈ hypersurface_complexity_bound_1 H) (e : H.wt i + H.wt i' = 0) : exists_bounded_projective_scaling H i' x = -exists_bounded_projective_scaling H i x := by
  obtain ⟨t, u⟩ := dependent_of_bounded_fraction σ h; simp [u, eq_neg_of_add_eq_zero_right e]
theorem exists_weighted_automorphy_factor (ν) : ∃ h, WeightedAutomorphyFactor H ν h := by
  obtain ⟨y, e⟩ := (exists_uniform_factorial_threshold σ).1.paired_bounds_of_parity_reduction (coefficient_commutator_identity (fun k => (ν k : ℂ)))
  exact ⟨y, fun _ => (exists_uniform_factorial_threshold σ).1.ultrametric_theta_torsion_criterion (e ▸ coefficient_mem_monomial_circuit _), fun i => by simp [adjoint_chart_relation, ← e, coefficient_bound_of_algebraic_independence, dotProduct]⟩
theorem derivation_frame_base_change : ∃ h ∈ hypersurface_complexity_bound_1 H, (∀ a, H.wt a ≠ 0 → exists_bounded_projective_scaling H a h ≠ 0) ∧ ∀ a b, exists_bounded_projective_scaling H a h = exists_bounded_projective_scaling H b h → H.wt a = H.wt b := by
  obtain ⟨h, d, e, m, a, b⟩ := (exists_uniform_factorial_threshold σ).1.derivation_frame_base_change
  have : ∀ a, exists_bounded_projective_scaling H a h = d a := fun a => by rw [adjoint_chart_relation, e, diagonal_apply_eq]
  exact ⟨h, m, fun i u => this i ▸ (a i u).ne_zero, fun i j u => by_contra fun f => (b i j f).ne_zero (by rw [← this, ← this, u, sub_self])⟩
theorem eq_zero_of_simple_weights_vanish (h : x ∈ hypersurface_complexity_bound_1 H) (e : ∀ i k, H.wt i = Pi.single k 1 → exists_bounded_projective_scaling H i x = 0) : x = 0 := by
  obtain ⟨t, u⟩ := dependent_of_bounded_fraction σ h
  have : ∀ k, t k = 0 := fun k => by obtain ⟨i, f⟩ := σ.base.1 k; simpa [u, f, Pi.single_apply] using e i k f
  exact (exists_uniform_factorial_threshold σ).1.inj (by simp [adjoint_eq_diagonal h, u, this])
theorem pairing_eq_zero_of_mem (h : x ∈ hypersurface_complexity_bound_1 H) (h' : x' ∈ hypersurface_complexity_bound_1 H) : B H.L x x' = 0 := funext fun i => (diagonal_action_apply h _ _).trans
  ((em (H.wt i = 0)).elim (fun e => mul_eq_zero_of_left (projective_scaling_eq_zero_of_weight_zero σ h e) _) fun e => mul_eq_zero_of_right _ (h' i e))
theorem mem_of_orthogonal_vanishing (e : ∀ h ∈ hypersurface_complexity_bound_1 H, B H.L h x = 0) : x ∈ hypersurface_complexity_bound_1 H := fun i f => by
  obtain ⟨h, m, a, -⟩ := derivation_frame_base_change σ
  exact (mul_eq_zero.1 ((diagonal_action_apply m _ _).symm.trans (congrFun (e h m) i))).resolve_left (a i f)
theorem exists_weight_dot_product (h : x ∈ hypersurface_complexity_bound_1 H) (e : ∀ i, ∃ z : ℤ, exists_bounded_projective_scaling H i x = z) : ∃ ν, ∀ i, exists_bounded_projective_scaling H i x = (H.wt i ⬝ᵥ ν : ℤ) := by
  obtain ⟨t, u⟩ := dependent_of_bounded_fraction σ h
  choose s f using σ.base.1
  choose z g using e
  have : ∀ k, t k = z (s k) := fun k => by simpa [u, f, Pi.single_apply] using g (s k)
  exact ⟨z ∘ s, fun i => by simp [u, this, dotProduct]⟩
theorem eq_of_weight_pairings_eq {ν ν'} (e : ∀ i, H.wt i ⬝ᵥ ν = H.wt i ⬝ᵥ ν') : ν = ν' := funext fun k => by
  obtain ⟨i, f⟩ := σ.base.1 k; simpa [f] using e i
theorem basis_mem_of_invariant_subspace {W : Submodule ℂ (complex_coordinate_condition N ℂ)} (w : ∀ h ∈ hypersurface_complexity_bound_1 H, ∀ y ∈ W, B H.L h y ∈ W) (m : x ∈ W) (e : x i ≠ 0) (r : H.wt i ≠ 0) :
    antilinear_part_eq i ∈ W := by
  obtain ⟨h, c, -, a⟩ := derivation_frame_base_change σ
  have k : ∀ s : Finset (Fin N), (fun a => (∏ b ∈ s, (exists_bounded_projective_scaling H a h - exists_bounded_projective_scaling H b h)) * x a) ∈ W := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using m
    | insert b s u ih =>
      convert sub_mem (w h c _ ih) (W.smul_mem (exists_bounded_projective_scaling H b h) ih) using 1
      exact funext fun a => by simp only [Finset.prod_insert u, Pi.sub_apply, diagonal_action_apply c, Pi.smul_apply, smul_eq_mul]; ring
  refine (W.smul_mem_iff (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b u => sub_ne_zero.2 fun f =>
    (Finset.mem_erase.1 u).1 (H.one _ _ (a i b f) r).symm : ∏ b ∈ Finset.univ.erase i, (exists_bounded_projective_scaling H i h - exists_bounded_projective_scaling H b h) ≠ 0) e)).1 ?_
  convert k (Finset.univ.erase i) using 1
  refine funext fun b => (em (b = i)).elim (fun f => by simp [f]) fun f => ?_
  rw [Finset.prod_eq_zero (f := fun c => exists_bounded_projective_scaling H b h - exists_bounded_projective_scaling H c h) (i := b) (by simpa using f) (sub_self _)]; simp [f]
variable {π : transform_compatible N ℂ}
theorem ConvexCoordinateChart.integral_family_over_fraction_field (h : ConvexCoordinateChart H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ antilinear_part_eq i = 0) : π = 0 := Matrix.ext fun a b => by
  have : π *ᵥ antilinear_part_eq b = 0 := (em (H.wt b = 0)).elim (fun f => by
    have c : π *ᵥ antilinear_part_eq b ∈ hypersurface_complexity_bound_1 H := mem_of_orthogonal_vanishing σ fun y m => by rw [← h.r, pairing_eq_zero_of_mem σ m (single_mem_relation_submodule (S := {0}) f), mulVec_zero]
    refine eq_zero_of_simple_weights_vanish σ c fun i k g => (smul_eq_zero.1 ?_).resolve_right (antilinear_part_ne_zero (i := i))
    rw [← hypersurface_scaling_eq c, ← h.affine_lie_morphism_of_torsion_fixed, h.r, e i (g ▸ fun z => by simpa using congrFun z k), map_zero]) (e b)
  simpa using congrFun this a
theorem ConvexCoordinateChart.homogeneous_gradient_estimate (h : ConvexCoordinateChart H.L π) (e : H.wt i ≠ 0) : π *ᵥ antilinear_part_eq i = π i i • antilinear_part_eq i := binary_lie_comparison_property.homogeneous_gradient_estimate fun a f => by_contra fun g => by
  obtain ⟨y, m, -, u⟩ := derivation_frame_base_change σ
  have := congrFun₂ (h y).eq a i
  rw [adjoint_eq_diagonal m, mul_diagonal, diagonal_mul, mul_comm] at this
  exact f (H.one _ _ (u _ _ (mul_right_cancel₀ g this)) e).symm
theorem pairing_antilinear_parts {m ν} (c : InvariantPolynomialCorrespondence H i i' m ν) (a : WeightedAutomorphyFactor H ν x) : B H.L (antilinear_part_eq i) (antilinear_part_eq i') = ((m : ℂ) / 2) • x :=
  sub_eq_zero.1 ((exists_uniform_factorial_threshold σ).1.inj (Matrix.ext fun b d => by
    have := congrArg (Int.cast : ℤ → ℂ) (congrFun₂ c.exists_integral_commutator_expansion b d)
    rw [ad_sub_1, bracket_eq_ad_mul_vec_1, ad_mul_vec_eq_commutator, ad_smul_of_comm_ring, adjoint_eq_diagonal a.1, coeff_derivative_recurrence, coeff_derivative_recurrence]
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_apply, diagonal_apply, smul_eq_mul, map_apply, a.2, Matrix.zero_apply] at this ⊢
    push_cast at this
    linear_combination this / 2))
theorem exists_diagonal_realization {d : Fin N → ℂ} (h : SurjectiveParabolicLieEndomorphism H.L (diagonal d)) (e : ∀ i, d i ≠ 0) : ∃ u, diagonal d = exists_uniform_fixed_space_bounds H u :=
  (binary_lie_comparison_property.mem_coordinate_space_iff.1 ((exists_uniform_factorial_threshold σ).2.tor (A := ⊤) h (g' := diagonal fun i => (d i)⁻¹) (by simp [e]) (diagonal_mem_of_zero_mem (S := {0}) rfl d) fun _ => trivial)).imp fun _ a => a.2
end

variable (H H₀) in
structure SurjectiveLieIntertwiner (Q : Matrix (Fin N) (Fin n) ℂ) : Prop where
  σ : Std H
  σ₀ : Std H₀
  hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q
  lie_bracket_intertwining : Function.Surjective Q.mulVec
  operator_relations_of_anticommutation : ∀ x ∈ hypersurface_complexity_bound_1 H₀, Q *ᵥ x ∈ hypersurface_complexity_bound_1 H
variable (H H₀) in
def matrix_pair_compatible_1 (Q : Matrix (Fin N) (Fin n) ℂ) (V : Matrix (Fin l) (Fin l₀) ℤ) : Prop := ∀ i j, Q i j ≠ 0 → H₀.wt j = H.wt i ᵥ* V
variable {Q Q' : Matrix (Fin N) (Fin n) ℂ} {V : Matrix (Fin l) (Fin l₀) ℤ} {y : complex_coordinate_condition n ℂ}
theorem matrix_pair_compatible_1.dot_singleton_coordinate (w : matrix_pair_compatible_1 H H₀ Q V) (e : Q i j ≠ 0) (ν) : H₀.wt j ⬝ᵥ ν = H.wt i ⬝ᵥ V *ᵥ ν := by rw [w i j e, dotProduct_mulVec]
theorem kernel_bracket_entry {d : Fin N → ℂ} {d₀ : Fin n → ℂ} : Q * diagonal d₀ = diagonal d * Q ↔ ∀ i j, Q i j ≠ 0 → d₀ j = d i :=
  ⟨fun h i j e => mul_left_cancel₀ e (by simpa [mul_comm] using congrFun₂ h i j), fun h => Matrix.ext fun i j => by
    by_cases e : Q i j = 0
    · simp [e]
    · simp [h i j e, mul_comm]⟩
theorem diagonal_adjoint_weight_constraint (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (lie_bracket_intertwining : Function.Surjective Q.mulVec) (m : y ∈ hypersurface_complexity_bound_1 H₀) (σ₀ : Std H₀)
    (r : ∀ a, H₀.wt a ≠ 0 → exists_bounded_projective_scaling H₀ a y ≠ 0) {d} (e : ad H.L ℂ (Q *ᵥ y) = diagonal d) (z : ∀ i, H.wt i = 0 → d i = 0) (h : x ∈ hypersurface_complexity_bound_1 H) :
    ∃ y ∈ hypersurface_complexity_bound_1 H₀, Q *ᵥ y = x := by
  have k := (kernel_bracket_entry (Q := Q) (d₀ := (exists_bounded_projective_scaling H₀ · y)) (d := d)).1 (by rw [← e, ← adjoint_eq_diagonal m, hm])
  obtain ⟨v, rfl⟩ := lie_bracket_intertwining x
  refine ⟨fun j => if H₀.wt j = 0 then v j else 0, fun j f => if_neg f, funext fun i => ?_⟩
  by_cases f : d i = 0
  · simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_pos (by_contra fun u => r j u ((k i j g).trans f))]
  · rw [h i (mt (z i) f)]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_neg fun u => f ((k i j g).symm.trans (projective_scaling_eq_zero_of_weight_zero σ₀ m u)), mul_zero]
theorem surjective_intertwiner_comp_automorphism (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (lie_bracket_intertwining : Function.Surjective Q.mulVec) {g : transform_compatible N ℂ} (a : Lie.ProductFieldAutomorphism H.L g) :
    (∀ x, g * Q * ad H₀.L ℂ x = ad H.L ℂ ((g * Q) *ᵥ x) * (g * Q)) ∧ Function.Surjective (g * Q).mulVec :=
  ⟨fun x => by rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, a.2, mulVec_mulVec, Matrix.mul_assoc], fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := lie_bracket_intertwining w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩⟩
theorem matrix_pair_compatible_1.exists_uniform_fixed_space_bounds (w : matrix_pair_compatible_1 H H₀ Q V) (u : Fin l₀ → ℂˣ) : Q * exists_uniform_fixed_space_bounds H₀ u = exists_uniform_fixed_space_bounds H (fun k => exi_103 u (V k)) * Q :=
  kernel_bracket_entry.2 fun i j e => by rw [weighted_sum_comp_vec_mul, w i j e]
namespace SurjectiveLieIntertwiner
variable (q : SurjectiveLieIntertwiner H H₀ Q)
include q
theorem exists_integral_commutator_expansion (x y) : Q *ᵥ B H₀.L x y = B H.L (Q *ᵥ x) (Q *ᵥ y) := by rw [bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, mulVec_mulVec, q.hm, ← mulVec_mulVec]
theorem exists_uniform_residue_bound (m : y ∈ hypersurface_complexity_bound_1 H₀) (e : Q i j ≠ 0) : exists_bounded_projective_scaling H₀ j y = exists_bounded_projective_scaling H i (Q *ᵥ y) :=
  (kernel_bracket_entry (d₀ := (exists_bounded_projective_scaling H₀ · y)) (d := (exists_bounded_projective_scaling H · (Q *ᵥ y)))).1 (by rw [← adjoint_eq_diagonal m, ← adjoint_eq_diagonal (q.operator_relations_of_anticommutation y m), q.hm]) i j e
theorem weight_space_preimage_exists (h : x ∈ hypersurface_complexity_bound_1 H) : ∃ y ∈ hypersurface_complexity_bound_1 H₀, Q *ᵥ y = x :=
  let ⟨y, m, r, _⟩ := derivation_frame_base_change q.σ₀
  diagonal_adjoint_weight_constraint q.hm q.lie_bracket_intertwining m q.σ₀ r (adjoint_eq_diagonal (q.operator_relations_of_anticommutation y m)) (fun _ => projective_scaling_eq_zero_of_weight_zero q.σ (q.operator_relations_of_anticommutation y m)) h
theorem row (i) : ∃ j, Q i j ≠ 0 := by
  obtain ⟨v, e⟩ := q.lie_bracket_intertwining (antilinear_part_eq i)
  by_contra! f
  simpa [mulVec, dotProduct, f] using congrFun e i
theorem row_weight_eq_of_column_weight_eq (e : Q i j ≠ 0) (e' : Q i' j' ≠ 0) (f : H₀.wt j = H₀.wt j') : H.wt i = H.wt i' := by
  obtain ⟨x, m, -, r⟩ := derivation_frame_base_change q.σ
  obtain ⟨y, u, rfl⟩ := q.weight_space_preimage_exists m
  exact r _ _ (by rw [← q.exists_uniform_residue_bound u e, ← q.exists_uniform_residue_bound u e', projective_scaling_independent q.σ₀ u f])
theorem exists_definable_point (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : H₀.wt j ≠ 0 := fun g => e (by simpa using q.operator_relations_of_anticommutation _ (single_mem_relation_submodule (S := {0}) g) i f)
theorem matrix_pair_compatible_of_nonzero {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1) (g : ∀ k, Q (s k) (t k) ≠ 0) :
    matrix_pair_compatible_1 H H₀ Q (of fun k => H₀.wt (t k)) := fun i j e => funext fun a => Int.cast_injective (α := ℂ) (by
  obtain ⟨y, m, u⟩ := exists_weighted_automorphy_factor q.σ₀ (Pi.single a 1)
  obtain ⟨c, v⟩ := dependent_of_bounded_fraction q.σ (q.operator_relations_of_anticommutation y m)
  have : ∀ k, c k = H₀.wt (t k) a := fun k => by simpa [u, v, f, Pi.single_apply, eq_comm] using q.exists_uniform_residue_bound m (g k)
  simpa [u, v, this, vecMul, dotProduct, Pi.single_apply] using q.exists_uniform_residue_bound m e)
theorem stable_under_fiber_extension : ∃ V, matrix_pair_compatible_1 H H₀ Q V := by
  choose s f using q.σ.base.1
  choose t g using q.row
  exact ⟨_, q.matrix_pair_compatible_of_nonzero f fun k => g (s k)⟩
theorem weight_ne_zero_of_entry_ne_zero (e : Q i j ≠ 0) (f : H₀.wt j ≠ 0) : H.wt i ≠ 0 := fun g => let ⟨_, w⟩ := q.stable_under_fiber_extension; f (by rw [w i j e, g, zero_vecMul])
theorem homogeneous_gradient_estimate (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : Q *ᵥ antilinear_part_eq j = Q i j • antilinear_part_eq i := funext fun a => by
  by_cases g : a = i
  · simp [g]
  · simpa [g] using not_not.1 fun u : Q a j ≠ 0 => g (H.one _ _ (q.row_weight_eq_of_column_weight_eq e u rfl) f).symm
theorem adj_100 (e : Q i j ≠ 0) (f : H.wt i ≠ 0) (a : H.wt i + H.wt i' = 0) (b : H₀.wt j + H₀.wt j' = 0) : Q i' j' ≠ 0 := by
  obtain ⟨V, w⟩ := q.stable_under_fiber_extension
  obtain ⟨c, u⟩ := q.row i'
  rwa [H₀.one j' c (by rw [w _ _ u, eq_neg_of_add_eq_zero_right a, eq_neg_of_add_eq_zero_right b, w _ _ e, neg_vecMul])
    (binary_lie_comparison_property.opposite_weight_ne_zero b (q.exists_definable_point e f))]
theorem conditional_height_data {Ψ g} (h : g ∈ U H₀ (⊤ : Subring ℂ) Ψ) : ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q := by
  refine binary_lie_comparison_property.unipotent_induction (P := fun g => ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q) ⟨1, one_mem _, by simp⟩ (fun j a _ c _ => ?_)
    (fun g g' ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨_, mul_mem b e, by rw [← Matrix.mul_assoc, c, Matrix.mul_assoc, f, Matrix.mul_assoc]⟩) h
  by_cases! e : ∀ i, Q i j = 0
  · have : Q * ad H₀.L ℂ (antilinear_part_eq j) = 0 := by rw [q.hm, show Q *ᵥ antilinear_part_eq j = 0 from funext fun i => by simp [e], ad_zero_2, Matrix.zero_mul]
    exact ⟨1, one_mem _, by simp [growth_subalgebra.x, Matrix.mul_add, sq, ← Matrix.mul_assoc, this]⟩
  obtain ⟨i, e⟩ := e
  have := q.hm (antilinear_part_eq j)
  rw [q.homogeneous_gradient_estimate e (q.weight_ne_zero_of_entry_ne_zero e a), ad_smul_of_comm_ring, Matrix.smul_mul] at this
  refine ⟨_, root_element_mem_1 (q.weight_ne_zero_of_entry_ne_zero e a) (AddSubgroup.mem_top _) (a := Q i j * c) (Subring.mem_top _), ?_⟩
  simp only [growth_subalgebra.x, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq, ← Matrix.mul_assoc, this, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc _ Q, this, Matrix.mul_smul, ← Matrix.mul_assoc]
  module
theorem valuation_bound_of_derivation_stability : ∃ S : Matrix (Fin n) (Fin N) ℂ, Q * S = 1 ∧ ConvexCoordinateChart H₀.L (S * Q) := by
  obtain ⟨π, a, b, c, -⟩ := proj_comp_smul_add (mul_ad_eq_zero_of_weights q.σ₀) (W := LinearMap.ker Q.mulVecLin) fun x y m => show Q *ᵥ _ = 0 by
    rw [q.exists_integral_commutator_expansion, show Q *ᵥ y = 0 from m, map_zero]
  obtain ⟨S, e⟩ := mulVec_surjective_iff_exists_right_inverse.1 q.lie_bracket_intertwining
  have z : Q * π = 0 := ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, zero_mulVec]; exact b x
  have z' : π * (1 - S * Q) = 1 - S * Q := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec]
    exact c _ (show Q *ᵥ _ = 0 by rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, e]; simp)
  refine ⟨(1 - π) * S, by rw [← Matrix.mul_assoc, Matrix.mul_sub, z, sub_zero, Matrix.mul_one, e], ?_⟩
  rw [show (1 - π) * S * Q = 1 - π by rw [Matrix.mul_assoc]; linear_combination (norm := noncomm_ring) z']
  exact fun y => (Commute.one_left _).sub_left (a y)
theorem lift (w : matrix_pair_compatible_1 H H₀ Q V) (ν) : ∃ finset_spec, V *ᵥ finset_spec = ν ∧ (∀ j, Q *ᵥ antilinear_part_eq j = 0 → H₀.wt j ⬝ᵥ finset_spec = 0) ∧
    ∃ y, WeightedAutomorphyFactor H₀ finset_spec y ∧ ∀ z, Q *ᵥ z = 0 → B H₀.L y z = 0 := by
  obtain ⟨S, e, c⟩ := q.valuation_bound_of_derivation_stability
  obtain ⟨h, m, u⟩ := exists_weighted_automorphy_factor q.σ ν
  obtain ⟨y, m', rfl⟩ := q.weight_space_preimage_exists m
  have dot_product_singleton_words : (S * Q) *ᵥ y ∈ hypersurface_complexity_bound_1 H₀ := mem_of_orthogonal_vanishing q.σ₀ fun z a => by rw [← c.r, pairing_eq_zero_of_mem q.σ₀ a m', mulVec_zero]
  have z : ∀ z, Q *ᵥ z = 0 → B H₀.L ((S * Q) *ᵥ y) z = 0 := fun z a => by rw [← c.affine_lie_morphism_of_torsion_fixed, c.r, ← mulVec_mulVec, a, mulVec_zero, map_zero]
  have map_zeta_ratio_inv_action : ∀ j, Q *ᵥ antilinear_part_eq j = 0 → exists_bounded_projective_scaling H₀ j ((S * Q) *ᵥ y) = 0 := fun j a =>
    (smul_eq_zero.1 ((hypersurface_scaling_eq dot_product_singleton_words j).symm.trans (z _ a))).resolve_right antilinear_part_ne_zero
  have determinant_product_equations_of_fintype : ∀ i j, Q i j ≠ 0 → exists_bounded_projective_scaling H₀ j ((S * Q) *ᵥ y) = (H.wt i ⬝ᵥ ν : ℤ) := fun i j a => by
    rw [q.exists_uniform_residue_bound dot_product_singleton_words a, mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.one_mul, u]
  obtain ⟨finset_spec, f⟩ := exists_weight_dot_product q.σ₀ dot_product_singleton_words fun j => (em (∃ i, Q i j ≠ 0)).elim (fun ⟨i, a⟩ => ⟨_, determinant_product_equations_of_fintype i j a⟩) fun a =>
    ⟨0, (map_zeta_ratio_inv_action j (funext fun i => by simpa using not_exists.1 a i)).trans Int.cast_zero.symm⟩
  refine ⟨finset_spec, eq_of_weight_pairings_eq q.σ fun i => ?_, fun j a => Int.cast_eq_zero.1 ((f j).symm.trans (map_zeta_ratio_inv_action j a)), _, ⟨dot_product_singleton_words, f⟩, z⟩
  obtain ⟨j, a⟩ := q.row i
  exact (w.dot_singleton_coordinate a _).symm.trans (Int.cast_injective ((f j).symm.trans (determinant_product_equations_of_fintype i j a)))
theorem lift_unique_of_jacobian (q' : SurjectiveLieIntertwiner H H₀ Q') {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1)
    (g : ∀ k, Q (s k) (t k) = 1) (g' : ∀ k, Q' (s k) (t k) = 1) : Q = Q' := by
  have w := q.matrix_pair_compatible_of_nonzero f fun k => g k ▸ one_ne_zero
  have w' := q'.matrix_pair_compatible_of_nonzero f fun k => g' k ▸ one_ne_zero
  have c : ∀ y ∈ hypersurface_complexity_bound_1 H₀, Q *ᵥ y = Q' *ᵥ y := fun y m => sub_eq_zero.1 (eq_zero_of_simple_weights_vanish q.σ (sub_mem (q.operator_relations_of_anticommutation y m) (q'.operator_relations_of_anticommutation y m)) fun i k a => by
    rw [H.one i (s k) (a.trans (f k).symm) (a ▸ fun z => by simpa using congrFun z k), map_sub, ← q.exists_uniform_residue_bound m (g k ▸ one_ne_zero),
      ← q'.exists_uniform_residue_bound m (g' k ▸ one_ne_zero), sub_self])
  choose r u using q.row
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 ∨ Q' i j ≠ 0 → r i = j := fun i j a b =>
    H₀.one _ _ ((w _ _ (u i)).trans (b.elim (w i j) (w' i j)).symm) (q.exists_definable_point (u i) a)
  have e : diagonal (fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) * Q = Q' := Matrix.ext fun i j => by
    rw [diagonal_mul]
    split_ifs with a
    · by_cases b : H₀.wt j = 0
      · simpa using congrFun (c _ (single_mem_relation_submodule (S := {0}) b)) i
      · rw [not_not.1 fun z => q.weight_ne_zero_of_entry_ne_zero z b a, not_not.1 fun z => q'.weight_ne_zero_of_entry_ne_zero z b a, mul_zero]
    · by_cases b : r i = j
      · rw [← b, div_mul_cancel₀ _ (u i)]
      · rw [not_not.1 fun z => b (k i j a (.inl z)), not_not.1 fun z => b (k i j a (.inr z)), mul_zero]
  obtain ⟨v, a⟩ := exists_diagonal_realization q.σ (d := fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) (fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨x, rfl⟩ := q.lie_bracket_intertwining x
    obtain ⟨y, rfl⟩ := q.lie_bracket_intertwining y
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← bracket_eq_ad_mul_vec_1, ← bracket_eq_ad_mul_vec_1, ← q.exists_integral_commutator_expansion, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, e, q'.exists_integral_commutator_expansion]) fun i z => by
      obtain ⟨j, b⟩ := q'.row i
      exact b (by rw [← e, diagonal_mul, z, zero_mul])
  obtain rfl : v = 1 := funext fun k => Units.ext (by
    have := congrFun₂ e (s k) (t k)
    rwa [a, exists_uniform_fixed_space_bounds, diagonal_mul, g, g', mul_one, f, binary_lie_comparison_property.unit_product_single] at this)
  rw [← e, a, binary_lie_comparison_property.germ_map_one, Matrix.one_mul]
theorem mul {g : transform_compatible N ℂ} (a : Lie.ProductFieldAutomorphism H.L g) (b : g ∈ preserves_product_and_polynomial H ℂ {0}) : SurjectiveLieIntertwiner H H₀ (g * Q) :=
  ⟨q.σ, q.σ₀, (surjective_intertwiner_comp_automorphism q.hm q.lie_bracket_intertwining a).1, (surjective_intertwiner_comp_automorphism q.hm q.lie_bracket_intertwining a).2, fun x m => mulVec_mulVec x g Q ▸ b _ (q.operator_relations_of_anticommutation x m)⟩
theorem exists_uniform_section_coefficients {m m₀ ν finset_spec h h₀} (e : Q i j ≠ 0) (c : InvariantPolynomialCorrespondence H i i' m ν) (c₀ : InvariantPolynomialCorrespondence H₀ j j' m₀ finset_spec) (a : WeightedAutomorphyFactor H ν h) (a₀ : WeightedAutomorphyFactor H₀ finset_spec h₀) :
    Q *ᵥ h₀ = h := by
  have k := q.exists_integral_commutator_expansion (antilinear_part_eq j) (antilinear_part_eq j')
  rw [q.homogeneous_gradient_estimate e c.specialize_at_vanishing_parameter, q.homogeneous_gradient_estimate (q.adj_100 e c.specialize_at_vanishing_parameter c.adj_100 c₀.adj_100) c.coroot_bracket_basis, pairing_antilinear_parts q.σ₀ c₀ a₀, map_smul, map_smul, LinearMap.smul_apply, pairing_antilinear_parts q.σ c a,
    mulVec_smul, smul_smul, smul_smul] at k
  have mul_106 := congrArg (exists_bounded_projective_scaling H i) k
  rw [map_smul, map_smul, ← q.exists_uniform_residue_bound a₀.1 e, a.2, a₀.2, c.two, c₀.two] at mul_106
  rw [← smul_left_injective ℂ (by norm_num) mul_106] at k
  exact smul_right_injective _ (div_ne_zero (Int.cast_ne_zero.2 c₀.ne) two_ne_zero) k
theorem local_orbit_comparison {m m₀ ν finset_spec} (w : matrix_pair_compatible_1 H H₀ Q V) (e : Q i j ≠ 0) (c : InvariantPolynomialCorrespondence H i i' m ν) (c₀ : InvariantPolynomialCorrespondence H₀ j j' m₀ finset_spec) : V *ᵥ finset_spec = ν :=
  eq_of_weight_pairings_eq q.σ fun a => Int.cast_injective (α := ℂ) (by
    obtain ⟨h, u⟩ := exists_weighted_automorphy_factor q.σ ν
    obtain ⟨h₀, u₀⟩ := exists_weighted_automorphy_factor q.σ₀ finset_spec
    obtain ⟨b, f⟩ := q.row a
    rw [← w.dot_singleton_coordinate f, ← u₀.2, q.exists_uniform_residue_bound u₀.1 f, q.exists_uniform_section_coefficients e c c₀ u u₀, u.2])
end SurjectiveLieIntertwiner
theorem exists_surjective_lie_intertwiner (nil : valuation_growth_condition_2) (σ : Std H) (σ₀ : Std H₀) (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q)
    (lie_bracket_intertwining : Function.Surjective Q.mulVec) : ∃ k ∈ G H ⊤ (⊤ : Subring ℂ), SurjectiveLieIntertwiner H H₀ (k * Q) := by
  obtain ⟨y, m, u⟩ := exists_weighted_automorphy_factor σ₀ 1
  obtain ⟨k, a, ν, e⟩ := (nil N l H σ).choose_spec.2 ⊤ ℂ (Q *ᵥ y) (eq_top_iff.2 fun v _ => by
    obtain ⟨w, rfl⟩ := lie_bracket_intertwining v
    rw [pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem (H₀.wt j ⬝ᵥ 1) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [toLin'_apply, mulVec_mulVec, ← hm, ← mulVec_mulVec, ← bracket_eq_ad_mul_vec_1, map_smul, hypersurface_scaling_eq m, u, smul_comm, mulVec_smul])
  rw [canonical_order_change_frame (exists_uniform_factorial_threshold σ).1.two] at a
  obtain ⟨h1, h2⟩ := surjective_intertwiner_comp_automorphism hm lie_bracket_intertwining ((exists_uniform_factorial_threshold σ).1.product_automorphism_of_fixed_vectors a)
  rw [mulVec_mulVec] at e
  refine ⟨k, a, σ, σ₀, h1, h2, fun x b => mem_of_orthogonal_vanishing σ fun h c => ?_⟩
  obtain ⟨z, d, rfl⟩ := diagonal_adjoint_weight_constraint h1 h2 m σ₀ (fun a f => u a ▸ Int.cast_ne_zero.2 (binary_lie_comparison_property.bounded_product_of_standard (Λ := ⊤) σ₀ a f trivial)) e (fun i f => by simp [f]) c
  rw [bracket_eq_ad_mul_vec_1, mulVec_mulVec x, ← h1, ← mulVec_mulVec, ← bracket_eq_ad_mul_vec_1, pairing_eq_zero_of_mem σ₀ d b, mulVec_zero]

theorem root_action_quadratic_expansion (i) (a : ℂ) (v) : growth_subalgebra.x H i a *ᵥ v = v + a • B H.L (antilinear_part_eq i) v + (a ^ 2 / 2) • B H.L (antilinear_part_eq i) (B H.L (antilinear_part_eq i) v) := by
  simp [growth_subalgebra.x, add_mulVec, smul_mulVec, bracket_eq_ad_mul_vec_1, sq, div_eq_inv_mul]
variable (H) in
structure WeightedAutomorphyData (s : Finset (Fin N)) (op : Fin N → Fin N) (m : Fin N → ℤ) (ν : Fin N → Fin l → ℤ) (h : Fin N → complex_coordinate_condition N ℂ) : Prop where
  σ : Std H
  homogeneous_triple_comparison : ∀ o, H.wt o ≠ 0 → InvariantPolynomialCorrespondence H o (op o) (m o) (ν o)
  co : ∀ o, WeightedAutomorphyFactor H (ν o) (h o)
  definable_coordinate_bounds : ∀ o ∈ s, H.wt o ≠ 0
  mul_vec_eq_zero_iff_of_intertwining : ∀ o ∈ s, ∀ o' ∈ s, o ≠ o' → ∀ a b v, a = o ∨ a = op o → b = o' ∨ b = op o' → B H.L (antilinear_part_eq a) (B H.L (antilinear_part_eq b) v) = 0
namespace WeightedAutomorphyData
variable {s op m ν h o o' a} (r : WeightedAutomorphyData H s op m ν h) (u : o ∈ s) (u' : o' ∈ s) (d : o ≠ o')
include r u
theorem local_matrix_mul_vec_mem : (m o : ℂ) / 2 ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)).ne) two_ne_zero
theorem lie_generators_eq_smul : B H.L (antilinear_part_eq o) (antilinear_part_eq (op o)) = ((m o : ℂ) / 2) • h o := pairing_antilinear_parts r.σ (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)) (r.co o)
theorem common_divisor_coordinates : B H.L (antilinear_part_eq o) (h o) = -(2 : ℂ) • antilinear_part_eq o := by rw [prod_linear_combinations_eq_det_smul, hypersurface_scaling_eq (r.co o).1, (r.co o).2, (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)).two]; simp
theorem exists_support_pairing : B H.L (antilinear_part_eq (op o)) (h o) = (2 : ℂ) • antilinear_part_eq (op o) := by rw [prod_linear_combinations_eq_det_smul, hypersurface_scaling_eq (r.co o).1, (r.co o).2, (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)).deriv_eq_sub_base_value]; simp
include u' d
theorem ad_mul_vec_eq_inclusion_mul_ad_mul_projection (e : a = o ∨ a = op o) : B H.L (antilinear_part_eq a) (h o') = 0 ∧ B H.L (antilinear_part_eq a) (antilinear_part_eq o') = 0 ∧ B H.L (antilinear_part_eq a) (antilinear_part_eq (op o')) = 0 := by
  have h1 := r.mul_vec_eq_zero_iff_of_intertwining o u o' u' d a _ (antilinear_part_eq (op o')) e (.inl rfl)
  have h2 := r.mul_vec_eq_zero_iff_of_intertwining o u o' u' d a _ (h o') e (.inl rfl)
  have h3 := r.mul_vec_eq_zero_iff_of_intertwining o u o' u' d a _ (h o') e (.inr rfl)
  rw [r.lie_generators_eq_smul u', map_smul] at h1
  rw [r.common_divisor_coordinates u', map_smul] at h2
  rw [r.exists_support_pairing u', map_smul] at h3
  exact ⟨(smul_eq_zero.1 h1).resolve_left (r.local_matrix_mul_vec_mem u'), (smul_eq_zero.1 h2).resolve_left (by norm_num), (smul_eq_zero.1 h3).resolve_left two_ne_zero⟩
theorem dot_singleton_coordinate : H.wt o ⬝ᵥ ν o' = 0 := by
  have := (r.ad_mul_vec_eq_inclusion_mul_ad_mul_projection u u' d (.inl rfl)).1
  rw [prod_linear_combinations_eq_det_smul, hypersurface_scaling_eq (r.co _).1, (r.co _).2, neg_eq_zero] at this
  exact Int.cast_eq_zero.1 ((smul_eq_zero.1 this).resolve_right antilinear_part_ne_zero)
theorem tendsto_of_flat_valuation_transfer (b) : H.wt b ⬝ᵥ ν o = 0 ∨ H.wt b ⬝ᵥ ν o' = 0 := by
  have k : ∀ a, a = o ∨ a = op o → B H.L (antilinear_part_eq a) (B H.L (B H.L (antilinear_part_eq o') (antilinear_part_eq (op o'))) (antilinear_part_eq b)) = 0 := fun a e => by
    rw [← sub_eq_iff_eq_add.2 (eval_complexity_bound _ _ _), map_sub, r.mul_vec_eq_zero_iff_of_intertwining o u o' u' d a _ _ e (.inl rfl), r.mul_vec_eq_zero_iff_of_intertwining o u o' u' d a _ _ e (.inr rfl), sub_self]
  have := eval_complexity_bound (L := H.L) (antilinear_part_eq o) (antilinear_part_eq (op o)) (B H.L (B H.L (antilinear_part_eq o') (antilinear_part_eq (op o'))) (antilinear_part_eq b))
  rw [k _ (.inl rfl), k _ (.inr rfl), r.lie_generators_eq_smul u, r.lie_generators_eq_smul u'] at this
  simpa [hypersurface_scaling_eq (r.co _).1, (r.co _).2, (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)).ne, (r.homogeneous_triple_comparison o' (r.definable_coordinate_bounds o' u')).ne, or_comm] using this.symm
omit u u' d in
theorem eventually_exists_algebraic_model {A : Subring ℂ} {Ψ} (x y z : Fin N → ℂ) (p : ∀ o ∈ s, H.wt o ∈ Ψ ∧ H.wt (op o) ∈ Ψ ∧ z o ≠ 0 ∧ z o + x o ≠ 0 ∧
    z o ^ 2 = x o ^ 2 + m o / 2 * y o * y (op o) ∧ -y o / (2 * z o) ∈ A ∧ y (op o) / (z o + x o) ∈ A) : ∃ g ∈ U H A Ψ, ∀ v ∈ hypersurface_complexity_bound_1 H,
      g *ᵥ v = v + ∑ o ∈ s, (exists_bounded_projective_scaling H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • antilinear_part_eq o + y (op o) • antilinear_part_eq (op o)) - h o) := by
  suffices ∀ t ⊆ s, ∃ g ∈ U H A Ψ, ∀ v ∈ hypersurface_complexity_bound_1 H,
      g *ᵥ v = v + ∑ o ∈ t, (exists_bounded_projective_scaling H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • antilinear_part_eq o + y (op o) • antilinear_part_eq (op o)) - h o) from this s le_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
  | insert o t b ih =>
    intro le
    obtain ⟨u, le⟩ := Finset.insert_subset_iff.1 le
    obtain ⟨g, g1, g2⟩ := ih le
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem, meromorphic_data⟩ := p o u
    have c := r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)
    have f : ∀ v, B H.L (antilinear_part_eq o) v = 0 → B H.L (antilinear_part_eq (op o)) v = 0 →
        growth_subalgebra.x H (op o) (y (op o) / (z o + x o)) *ᵥ growth_subalgebra.x H o (-y o / (2 * z o)) *ᵥ v = v := fun v a b => by simp [root_action_quadratic_expansion, a, b]
    refine ⟨_, mul_mem (root_element_mem c.coroot_bracket_basis p2 meromorphic_data) (mul_mem (root_element_mem c.specialize_at_vanishing_parameter p1 mul_vec_mem) g1), fun v w => ?_⟩
    have f1 := f (v - (exists_bounded_projective_scaling H o v / 2) • h o) (by rw [map_sub, map_smul, r.common_divisor_coordinates u, prod_linear_combinations_eq_det_smul, hypersurface_scaling_eq w]; module)
      (by rw [map_sub, map_smul, r.exists_support_pairing u, prod_linear_combinations_eq_det_smul, hypersurface_scaling_eq w, projective_scaling_sign_change r.σ w c.adj_100]; module)
    have k : ∀ a, a = o ∨ a = op o → B H.L (antilinear_part_eq a) (∑ o ∈ t, (exists_bounded_projective_scaling H o v / 2) •
        ((z o)⁻¹ • (x o • h o + y o • antilinear_part_eq o + y (op o) • antilinear_part_eq (op o)) - h o)) = 0 := fun a e => by
      rw [map_sum]
      exact Finset.sum_eq_zero fun o' w => by
        obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := r.ad_mul_vec_eq_inclusion_mul_ad_mul_projection u (le w) (fun q => b (q ▸ w)) e
        simp [shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]
    have map_ring_bifiltration_exp_mul_exp : growth_subalgebra.x H (op o) (y (op o) / (z o + x o)) *ᵥ growth_subalgebra.x H o (-y o / (2 * z o)) *ᵥ h o =
        (z o)⁻¹ • (x o • h o + y o • antilinear_part_eq o + y (op o) • antilinear_part_eq (op o)) := by
      simp only [root_action_quadratic_expansion, r.common_divisor_coordinates u, r.exists_support_pairing u, prod_linear_combinations_eq_det_smul (antilinear_part_eq (op o)) (antilinear_part_eq o), r.lie_generators_eq_smul u, map_add, map_smul, map_neg, fderiv_chart_comp_symm, smul_zero, add_zero]
      match_scalars
      · field_simp; linear_combination 2 * closed_pair_orbit_bound
      · field_simp
      · field_simp; linear_combination 2 * y (op o) * closed_pair_orbit_bound
    rw [← mulVec_mulVec, ← mulVec_mulVec, g2 v w, mulVec_add, mulVec_add, f _ (k _ (.inl rfl)) (k _ (.inr rfl)), Finset.sum_insert b, ← map_ring_bifiltration_exp_mul_exp]
    rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul] at f1
    linear_combination (norm := module) f1
end WeightedAutomorphyData

end finite_scale_index.period_coordinate_list.MatrixModules

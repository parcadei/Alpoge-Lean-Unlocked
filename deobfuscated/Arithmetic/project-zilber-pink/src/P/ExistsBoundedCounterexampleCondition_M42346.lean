import P.AdjointRelationOfTraceSqEq_M86076
import P.CurvePointVanishingOfFiberHypotheses_M37183
import P.DifferentialGeneratingSystem_M58570

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.growth_subalgebra
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.LT.A finite_scale_index.period_coordinate_list.MatrixModules
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)

inductive InvariantLieSubalgebra {V : Type} [AddCommGroup V] (M : Set V) : ℕ → V → Prop
  | zero (k) : InvariantLieSubalgebra M k 0
  | add {k x y} : x ∈ M ∨ -x ∈ M → InvariantLieSubalgebra M k y → InvariantLieSubalgebra M (k + 1) (x + y)
section
variable {V V' : Type} [AddCommGroup V] [AddCommGroup V'] {M : Set V} {M' : Set V'} {k k' : ℕ} {x y : V}
theorem InvariantLieSubalgebra.le (a : InvariantLieSubalgebra M k x) : ∀ {k'}, k ≤ k' → InvariantLieSubalgebra M k' x := by
  induction a with
  | zero => exact fun _ => .zero _
  | add u _ ih => exact fun {k'} e => Nat.sub_add_cancel (le_of_add_le_right e) ▸ .add u (ih (by omega))
theorem InvariantLieSubalgebra.tendsto_of_flat_valuation_transfer (u : x ∈ M) : InvariantLieSubalgebra M 1 x := add_zero x ▸ .add (.inl u) (.zero 0)
theorem InvariantLieSubalgebra.plane_curve_parametrization_sum (a : InvariantLieSubalgebra M k x) (b : InvariantLieSubalgebra M k' y) : InvariantLieSubalgebra M (k' + k) (x + y) := by
  induction a with
  | zero => exact (zero_add y).symm ▸ b.le le_self_add
  | add u _ ih => exact (add_assoc _ _ y).symm ▸ .add u ih
theorem InvariantLieSubalgebra.exi_106 (a : InvariantLieSubalgebra M k x) : InvariantLieSubalgebra M k (-x) := by
  induction a with
  | zero => exact (neg_zero : -(0 : V) = 0).symm ▸ .zero _
  | add u _ ih => rw [neg_add]; exact .add (by simpa using u.symm) ih
theorem InvariantLieSubalgebra.map (T : V →+ V') (t : ∀ x ∈ M, InvariantLieSubalgebra M' k' (T x)) (a : InvariantLieSubalgebra M k x) : InvariantLieSubalgebra M' (k * k') (T x) := by
  induction a with
  | zero => exact (map_zero T).symm ▸ .zero _
  | add u _ ih => rw [map_add, add_one_mul]; exact (u.elim (t _) fun v => by simpa using (t _ v).exi_106).plane_curve_parametrization_sum ih
theorem InvariantLieSubalgebra.bounded_complexity_polynomial_locus (u : x ∈ M) (z : ℤ) : InvariantLieSubalgebra M z.natAbs (z • x) := by
  have : ∀ n : ℕ, InvariantLieSubalgebra M n (n • x) := fun n => n.rec ((zero_smul ℕ x).symm ▸ .zero _) fun n ih => succ_nsmul' x n ▸ .add (.inl u) ih
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  exacts [by simpa using this n, by simpa using (this n).exi_106]
theorem InvariantLieSubalgebra.int {c : ℂ} (a : InvariantLieSubalgebra {1} k c) : ∃ z : ℤ, z.natAbs ≤ k ∧ c = z := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | add u _ ih =>
    obtain ⟨z, p, rfl⟩ := ih
    exact u.elim (fun u => ⟨1 + z, by omega, by simp [show _ = (1 : ℂ) from u]⟩) fun u =>
      ⟨-1 + z, by omega, by simp [neg_eq_iff_eq_neg.1 (show _ = (1 : ℂ) from u)]⟩
end
variable {N l R j : ℕ} {H : WeightedLieBasis N l} {e f : Fin l → complex_coordinate_condition N ℂ} {ε : ℤˣ} {x y : complex_coordinate_condition N ℂ} {M : Set (complex_coordinate_condition N ℂ)}
variable (H e) in
inductive MonomialPhaseOperator : ℕ → complex_coordinate_condition N ℂ → Prop
  | one (k) : MonomialPhaseOperator 0 (e k)
  | exists_integral_commutator_expansion (k) {j x} : MonomialPhaseOperator j x → MonomialPhaseOperator (j + 1) (B H.L (e k) x)
variable (H) in
def ExtendedAuxiliaryPolynomialBounds : Set (complex_coordinate_condition N ℂ) := {h | ∃ ν, (∀ k, (ν k).natAbs ≤ 2) ∧ WeightedAutomorphyFactor H ν h}
variable (H e) in
def ThetaOrbitSeparation : Set (complex_coordinate_condition N ℂ) := ExtendedAuxiliaryPolynomialBounds H ∪ {x | ∃ j, MonomialPhaseOperator H e j x}
variable (H ε e f) in
structure PlaneCurveParametrizationData : Prop where
  σ : Std H
  he : ∀ k ν h, WeightedAutomorphyFactor H ν h → B H.L h (e k) = (ε * ν k : ℤ) • e k
  lie_generators_eq_smul : ∀ i j, B H.L (f j) (e i) ∈ ExtendedAuxiliaryPolynomialBounds H
  gen : ∀ a, 0 < ε * H.wt a ⬝ᵥ 1 → ∃ k, ∃ c : ℂ, c ≠ 0 ∧ (e k = c • antilinear_part_eq a ∨ ∃ j, H.wt j ≠ 0 ∧ ε * H.wt a ⬝ᵥ 1 = ε * H.wt j ⬝ᵥ 1 + 1 ∧
    B H.L (e k) (antilinear_part_eq j) = c • antilinear_part_eq a)
theorem bracket_mem_invariant_lie_subalgebra {C} (t : ∀ k, ∀ y ∈ M, InvariantLieSubalgebra M C (B H.L (e k) y)) (m : MonomialPhaseOperator H e j x) : ∀ y ∈ M, InvariantLieSubalgebra M ((2 * C) ^ (j + 1)) (B H.L x y) := by
  induction m with
  | one k => exact fun y u => (t k y u).le (by rw [pow_one]; omega)
  | exists_integral_commutator_expansion k _ ih =>
    intro y u
    rw [← sub_eq_iff_eq_add.2 (eval_complexity_bound _ _ _), sub_eq_add_neg]
    exact (((ih y u).map (B H.L _).toAddMonoidHom (t k)).plane_curve_parametrization_sum ((t k y u).map (B H.L _).toAddMonoidHom ih).exi_106).le (le_of_eq (by ring))
namespace PlaneCurveParametrizationData
variable (g : PlaneCurveParametrizationData H e f ε)
include g
theorem wt (m : MonomialPhaseOperator H e j x) {ν h} (c : WeightedAutomorphyFactor H ν h) : ∃ z : ℤ, B H.L h x = (ε * z : ℤ) • x ∧ (ν = 1 → z = j + 1) ∧
    ((∀ k, (ν k).natAbs ≤ 2) → z.natAbs ≤ 2 * (j + 1)) := by
  induction m with
  | one k => exact ⟨_, g.he k ν h c, fun u => by simp [u], fun u => u k⟩
  | exists_integral_commutator_expansion k _ ih =>
    obtain ⟨z, a, b, d⟩ := ih
    exact ⟨ν k + z, by rw [eval_complexity_bound, g.he k ν h c, a, map_zsmul, map_zsmul, LinearMap.smul_apply, mul_add, add_smul],
      fun u => by rw [b u, u]; push_cast; exact add_comm _ _, fun u => by have := u k; have := d u; omega⟩
theorem ht (m : MonomialPhaseOperator H e j x) {a} (z : x a ≠ 0) : H.wt a ⬝ᵥ 1 = ε * (j + 1) := by
  obtain ⟨h, c⟩ := exists_weighted_automorphy_factor g.σ 1
  obtain ⟨z', p, q, -⟩ := g.wt m c
  have := congrFun p a
  rw [diagonal_action_apply c.1, c.2, q rfl, Pi.smul_apply, zsmul_eq_mul] at this
  exact Int.cast_injective (mul_right_cancel₀ z this)
theorem sum_nat_abs_coeff_le (m : MonomialPhaseOperator H e j x) : x = 0 ∨ j + 1 < N := or_iff_not_imp_left.2 fun z => by
  obtain ⟨a, u⟩ := Function.ne_iff.1 z
  have := (pointed_extension_bound g.σ a).1
  rw [g.ht m u, Int.natAbs_mul, Int.units_natAbs] at this
  omega
theorem up (k) : ∀ y ∈ ThetaOrbitSeparation H e, InvariantLieSubalgebra (ThetaOrbitSeparation H e) 2 (B H.L (e k) y) := by
  rintro y (⟨ν, a, c⟩ | ⟨j, m⟩)
  · rw [prod_linear_combinations_eq_det_smul, g.he k ν y c]
    exact (InvariantLieSubalgebra.bounded_complexity_polynomial_locus (.inr ⟨_, .one k⟩) _).exi_106.le (by simpa [Int.natAbs_mul] using a k)
  · exact (InvariantLieSubalgebra.tendsto_of_flat_valuation_transfer (.inr ⟨_, .exists_integral_commutator_expansion k m⟩)).le one_le_two
theorem bounded_weighted_family_estimate (m : MonomialPhaseOperator H e j x) (u : y ∈ ExtendedAuxiliaryPolynomialBounds H) : InvariantLieSubalgebra (ThetaOrbitSeparation H e) (2 * (j + 1)) (B H.L y x) := by
  obtain ⟨ν, a, c⟩ := u
  obtain ⟨z, p, -, q⟩ := g.wt m c
  exact p ▸ (InvariantLieSubalgebra.bounded_complexity_polynomial_locus (.inr ⟨_, m⟩) _).le (by simpa [Int.natAbs_mul] using q a)
theorem exi_145 (k) (m : MonomialPhaseOperator H e j x) : InvariantLieSubalgebra (ThetaOrbitSeparation H e) (4 ^ j) (B H.L (f k) x) := by
  induction m with
  | one i => exact .tendsto_of_flat_valuation_transfer (.inl (g.lie_generators_eq_smul i k))
  | @exists_integral_commutator_expansion i j _ m ih =>
    have := Nat.lt_pow_self (n := j) (by omega : 1 < 4)
    exact eval_complexity_bound (f k) _ _ ▸ ((g.bounded_weighted_family_estimate m (g.lie_generators_eq_smul i k)).plane_curve_parametrization_sum (ih.map (B H.L _).toAddMonoidHom (g.up i))).le (by omega)
theorem exists_branched_fibers_and_pullback (n : ℕ) : ∀ a, ε * H.wt a ⬝ᵥ 1 = n + 1 → ∃ c : ℂ, c ≠ 0 ∧ MonomialPhaseOperator H e n (c • antilinear_part_eq a) := by
  induction n with
  | zero =>
    intro a u
    obtain ⟨k, c, p, q | ⟨j, q, r, -⟩⟩ := g.gen a (by omega)
    exacts [⟨c, p, q ▸ .one k⟩, (mul_ne_zero ε.ne_zero (binary_lie_comparison_property.bounded_product_of_standard (Λ := ⊤) g.σ j q trivial) (by omega)).elim]
  | succ n ih =>
    intro a u
    obtain ⟨k, c, p, q | ⟨j, -, r, q⟩⟩ := g.gen a (by omega)
    · rw [g.ht (.one k) (a := a) (by simpa [q] using p), ← mul_assoc, ← Units.val_mul, Int.units_mul_self] at u
      simp at u; omega
    · obtain ⟨d, s, t⟩ := ih j (by omega)
      exact ⟨d * c, mul_ne_zero s p, by simpa only [map_smul, q, smul_smul] using t.exists_integral_commutator_expansion k⟩
theorem frobenius_descent_of_stable {ε'} (g' : PlaneCurveParametrizationData H f e ε') (hM : M = ThetaOrbitSeparation H e ∪ ThetaOrbitSeparation H f) (m : MonomialPhaseOperator H e j x) : ∀ y ∈ M, InvariantLieSubalgebra M ((2 * 4 ^ N) ^ N) (B H.L x y) := by
  have s : ∀ {M' k x}, M' ⊆ M → InvariantLieSubalgebra M' k x → InvariantLieSubalgebra M k x := fun a b => (b.map (.id _) fun x u => .tendsto_of_flat_valuation_transfer (a u)).le (Nat.mul_one _).le
  rcases g.sum_nat_abs_coeff_le m with rfl | p
  · exact fun y _ => by simpa using InvariantLieSubalgebra.zero _
  have q := Nat.lt_pow_self (n := N) (by omega : 1 < 4)
  refine fun y u => (bracket_mem_invariant_lie_subalgebra (C := 4 ^ N) (fun k y u => ?_) m y u).le (Nat.pow_le_pow_right (by omega) p.le)
  rcases hM ▸ u with u | u | ⟨i, u⟩
  · exact (s (hM ▸ Set.subset_union_left) (g.up k y u)).le (by omega)
  · exact (s (hM ▸ Set.subset_union_left) (g.up k y (.inl u))).le (by omega)
  · rcases g'.sum_nat_abs_coeff_le u with rfl | r
    exacts [by simpa using InvariantLieSubalgebra.zero _, (s (hM ▸ Set.subset_union_right) (g'.exi_145 k u)).le (Nat.pow_le_pow_right (by omega) (by omega))]
end PlaneCurveParametrizationData
theorem basis_pairing_eq_structure_constant {i j} (a) : B H.L (antilinear_part_eq i) (antilinear_part_eq j) a = H.L.c i a j := by simp [bracket_eq_ad_mul_vec_1, coeff_derivative_recurrence]
theorem weight_proportional_or_successor {i i' m ν a} (c : InvariantPolynomialCorrespondence H i i' m ν) (p : 0 < H.wt a ⬝ᵥ ν) {d : ℂ} (d0 : d ≠ 0) (u : ε * H.wt i ⬝ᵥ 1 = 1) : ∃ c : ℂ, c ≠ 0 ∧
    (d • antilinear_part_eq i = c • antilinear_part_eq a ∨ ∃ j, H.wt j ≠ 0 ∧ ε * H.wt a ⬝ᵥ 1 = ε * H.wt j ⬝ᵥ 1 + 1 ∧ B H.L (d • antilinear_part_eq i) (antilinear_part_eq j) = c • antilinear_part_eq a) := by
  obtain ⟨j, q⟩ := binary_lie_comparison_property.exists_prime_le_of_derivative_det_not_mem c p
  have w := H.transfer_invariant_valuation_predicate _ _ _ q
  by_cases z : H.wt j = 0
  · exact ⟨d, d0, .inl (by rw [H.one i a (by rw [w, z, add_zero]) c.specialize_at_vanishing_parameter])⟩
  refine ⟨d * H.L.c i a j, mul_ne_zero d0 (Int.cast_ne_zero.2 q), .inr ⟨j, z, by rw [w, add_dotProduct, mul_add, u, add_comm], funext fun t => ?_⟩⟩
  rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, basis_pairing_eq_structure_constant]
  by_cases v : t = a
  · simp [v]
  · simp [v, not_not.1 fun r : H.L.c i t j ≠ 0 => v (H.one a t (w.trans (H.transfer_invariant_valuation_predicate _ _ _ r).symm) (binary_lie_comparison_property.weight_ne_zero_of_dot_ne_zero p.ne')).symm]
theorem exists_finite_bihomogeneous_relations (σ : Std H) {b : Fin l → Fin N} (hb : ∀ k, H.wt (b k) = Pi.single k 1) : ∃ f, PlaneCurveParametrizationData H (antilinear_part_eq ∘ b) f 1 ∧ PlaneCurveParametrizationData H f (antilinear_part_eq ∘ b) (-1) := by
  choose o m V c using fun k => σ.lie_compatible_of_orthogonal_splitting (i := b k) (by simp [hb])
  have m0 : ∀ k, ((m k : ℂ) / 2)⁻¹ ≠ 0 := fun k => inv_ne_zero (div_ne_zero (Int.cast_ne_zero.2 (c k).ne) two_ne_zero)
  have polynomial_family_relation_of_det_bound : ∀ y ∈ ExtendedAuxiliaryPolynomialBounds H, -y ∈ ExtendedAuxiliaryPolynomialBounds H := fun y ⟨ν, a, u⟩ =>
    ⟨-ν, by simpa using a, neg_mem u.1, fun i => by rw [map_neg, u.2, dotProduct_neg, Int.cast_neg]⟩
  have lie_generators_eq_smul : ∀ i j, B H.L (antilinear_part_eq (b j)) (((m i : ℂ) / 2)⁻¹ • antilinear_part_eq (o i)) ∈ ExtendedAuxiliaryPolynomialBounds H := fun i j => by
    rw [map_smul]
    by_cases u : j = i
    · obtain ⟨h, v⟩ := exists_weighted_automorphy_factor σ (V i)
      rw [u, pairing_antilinear_parts σ (c i) v, inv_smul_smul₀ (mt inv_eq_zero.2 (m0 i))]
      exact ⟨_, fun k => by have := (c i).norm_sq_mul_pow_le_sum_of_squares (b k); rw [hb, single_one_dotProduct] at this; omega, v⟩
    rw [show B H.L (antilinear_part_eq (b j)) (antilinear_part_eq (o i)) = 0 from funext fun a => (basis_pairing_eq_structure_constant a).trans (Int.cast_eq_zero.2 (by_contra fun r => by
      have w := H.transfer_invariant_valuation_predicate _ _ _ r
      rw [(c i).exi_106, hb, hb] at w
      rcases σ.base.2 a with t | t
      exacts [by simpa [w, u, Ne.symm u] using t i, by simpa [w, u, Ne.symm u] using t j])), smul_zero]
    exact ⟨0, by simp, zero_mem _, by simp⟩
  have derivative_transformed_section : ∀ a, 0 < H.wt a ⬝ᵥ 1 → ∃ k, 0 < H.wt a ⬝ᵥ V k := fun a p => by
    by_contra! q
    obtain ⟨_, _, ν, d⟩ := σ.lie_compatible_of_orthogonal_splitting (binary_lie_comparison_property.weight_ne_zero_of_dot_ne_zero p.ne')
    have z := (σ.base.2 a).resolve_right fun t => p.not_ge (Finset.sum_nonpos fun k _ => by simpa using t k)
    refine (d.two ▸ two_pos : 0 < H.wt a ⬝ᵥ ν).not_ge (Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (z k) ?_)
    have f1 := d.weight_pairing_identity (V k)
    have f2 := (c k).weight_pairing_identity ν
    rw [hb, single_one_dotProduct, Finset.sum_congr rfl fun a _ => mul_comm _ _, f1] at f2
    exact nonpos_of_mul_nonpos_right (f2 ▸ mul_nonpos_of_nonneg_of_nonpos d.localized_indicator_weight_sub_eq.le (q k)) (c k).localized_indicator_weight_sub_eq
  refine ⟨fun k => ((m k : ℂ) / 2)⁻¹ • antilinear_part_eq (o k), ⟨σ, fun k ν h u => by simp [hypersurface_scaling_eq u.1, u.2, hb, Int.cast_smul_eq_zsmul],
    fun i j => prod_linear_combinations_eq_det_smul _ _ ▸ polynomial_family_relation_of_det_bound _ (lie_generators_eq_smul j i), fun a p => (derivative_transformed_section a (by simpa using p)).imp fun k q => by
      simpa only [one_smul, Function.comp_apply] using weight_proportional_or_successor (ε := 1) (c k) q one_ne_zero (by simp [hb])⟩, ⟨σ, fun k ν h u => by
        rw [map_smul, hypersurface_scaling_eq u.1, u.2, (c k).exi_106, hb, smul_comm, Int.cast_smul_eq_zsmul]; simp, lie_generators_eq_smul, fun a p => ?_⟩⟩
  obtain ⟨a', u⟩ := binary_lie_comparison_property.adj_100 σ a
  exact (derivative_transformed_section a' (by simpa [binary_lie_comparison_property.weight_dot_eq_neg_of_add_eq_zero u] using p)).imp fun k q => weight_proportional_or_successor (c k).symm (by rwa [dotProduct_neg, ← binary_lie_comparison_property.weight_dot_eq_neg_of_add_eq_zero u]) (m0 k) (by
    simp [(c k).exi_106, hb])
theorem exists_integer_basis_of_coeff_bound (σ : Std H) : ∃ (x : Fin N → complex_coordinate_condition N ℂ) (ψ : Fin N → complex_coordinate_condition N ℂ →ₗ[ℂ] ℂ) (v : Fin N → ℤ) (u : Fin N → Fin N → Fin N → ℤ),
    (∀ a, x a ∈ integer_relation_submodule H ℂ {H.wt a} ∧ v a ≠ 0 ∧ SeparatingRingProjections ((2 * 4 ^ N) ^ N) 3 (v a) ∧ ∀ j, ψ a (x j) = if a = j then v a else 0) ∧
      ∀ i a j, SeparatingRingProjections ((2 * 4 ^ N) ^ N) 3 (u i a j) ∧ ψ a (B H.L (x i) (x j)) = u i a j := by
  choose b hb using σ.base.1
  obtain ⟨f, g, g'⟩ := exists_finite_bihomogeneous_relations σ hb
  obtain ⟨M, hM⟩ : ∃ M, M = ThetaOrbitSeparation H (antilinear_part_eq ∘ b) ∪ ThetaOrbitSeparation H f := ⟨_, rfl⟩
  have K0 : 0 < (2 * 4 ^ N) ^ N := by positivity
  have local_congruence_of_intertwining : ∀ x ∈ M, x ∈ ExtendedAuxiliaryPolynomialBounds H ∨ ∀ y ∈ M, InvariantLieSubalgebra M ((2 * 4 ^ N) ^ N) (B H.L x y) := fun x u => by
    rcases hM ▸ u with (u | ⟨i, u⟩) | u | ⟨i, u⟩
    exacts [.inl u, .inr (g.frobenius_descent_of_stable g' hM u), .inl u, .inr (g'.frobenius_descent_of_stable g (hM.trans (Set.union_comm _ _)) u)]
  generalize (2 * 4 ^ N) ^ N = K at *
  have op : ∀ y ∈ M, ∀ {k x}, InvariantLieSubalgebra M k x → InvariantLieSubalgebra M (k * K) (B H.L x y) := fun y v _ _ => InvariantLieSubalgebra.map ((B H.L).flip y).toAddMonoidHom fun x u =>
    (local_congruence_of_intertwining x u).elim (fun ⟨_, _, p⟩ => (local_congruence_of_intertwining y v).elim (fun ⟨_, _, q⟩ => (pairing_eq_zero_of_mem σ p.1 q.1).symm ▸ .zero _ : _ → InvariantLieSubalgebra M K (B H.L x y))
      fun q => prod_linear_combinations_eq_det_smul x y ▸ (q x u).exi_106) (· y v)
  have it : ∀ κ {k y}, InvariantLieSubalgebra M k y → ∃ z : ℤ, z.natAbs ≤ k * K ∧ exists_bounded_projective_scaling H (b κ) y = z := fun κ k y a => by
    simpa [bracket_eq_ad_mul_vec_1, adjoint_chart_relation] using ((op (antilinear_part_eq (b κ)) (hM ▸ .inl (.inr ⟨_, .one κ⟩)) a).map (Pi.evalAddMonoidHom _ (b κ)) (M' := {1}) (k' := 1)
      fun x u => by
        by_cases z : x (b κ) = 0
        · exact show InvariantLieSubalgebra _ _ (x (b κ)) by rw [z]; exact .zero _
        rcases hM ▸ u with (⟨_, _, u⟩ | ⟨i, u⟩) | ⟨_, _, u⟩ | ⟨i, u⟩
        · exact (z (u.1 _ (by simp [hb]))).elim
        · have := g.ht u z
          cases u with
          | one k => exact .tendsto_of_flat_valuation_transfer (by by_cases r : b κ = b k <;> simp_all)
          | exists_integral_commutator_expansion => simp [hb] at this; omega
        · exact (z (u.1 _ (by simp [hb]))).elim
        · have := g'.ht u z
          simp [hb] at this; omega).int
  let q := Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans σ.rank)
  have : ∀ a, ∃ x ∈ M, (∀ z : H.wt a = 0, WeightedAutomorphyFactor H (Pi.single (q ⟨a, z⟩) 1) x) ∧ (H.wt a ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ x = c • antilinear_part_eq a) := fun a => by
    by_cases z : H.wt a = 0
    · obtain ⟨h, c⟩ := exists_weighted_automorphy_factor σ (Pi.single (q ⟨a, z⟩) 1)
      exact ⟨h, hM ▸ .inl (.inl ⟨_, fun k => by rw [Pi.single_apply]; split_ifs <;> simp, c⟩), fun _ => c, fun u => (u z).elim⟩
    rcases (binary_lie_comparison_property.bounded_product_of_standard (Λ := ⊤) σ a z trivial).lt_or_gt with p | p
    · obtain ⟨c, s, t⟩ := g'.exists_branched_fibers_and_pullback ((H.wt a ⬝ᵥ 1).natAbs - 1) a (by simp only [Units.val_neg, Units.val_one]; omega)
      exact ⟨_, hM ▸ .inr (.inr ⟨_, t⟩), fun u => (z u).elim, fun _ => ⟨c, s, rfl⟩⟩
    · obtain ⟨c, s, t⟩ := g.exists_branched_fibers_and_pullback ((H.wt a ⬝ᵥ 1).natAbs - 1) a (by simp only [Units.val_one]; omega)
      exact ⟨_, hM ▸ .inl (.inr ⟨_, t⟩), fun u => (z u).elim, fun _ => ⟨c, s, rfl⟩⟩
  choose x xM x0 x1 using this
  have xs : ∀ a, x a ∈ integer_relation_submodule H ℂ {H.wt a} := fun a => (em (H.wt a = 0)).elim (fun z i r => (x0 a z).1 i (z ▸ r)) fun z =>
    let ⟨_, _, t⟩ := x1 a z; t ▸ Submodule.smul_mem _ _ (single_mem_relation_submodule rfl)
  have a0 : ∀ i {w y}, y ∈ integer_relation_submodule H ℂ {w} → w ≠ 0 → exists_bounded_projective_scaling H i y = 0 := fun i w y u z => ad_mem_of_support_subset u i i (by simpa using z.symm)
  have : ∀ a, ∃ ψ : complex_coordinate_condition N ℂ →ₗ[ℂ] ℂ, ψ (x a) ≠ 0 ∧ (∀ j, a ≠ j → ψ (x j) = 0) ∧ ∀ y, InvariantLieSubalgebra M K y → ∃ z : ℤ, SeparatingRingProjections K 3 z ∧ ψ y = z := fun a => by
    by_cases z : H.wt a = 0
    · refine ⟨exists_bounded_projective_scaling H (b (q ⟨a, z⟩)), by simp [(x0 a z).2, hb], fun j u => (em (H.wt j = 0)).elim (fun r => ?_) (a0 _ (xs j)), fun y u =>
        (it _ u).imp fun z r => ⟨r.1.trans ((sq K).ge.trans (Nat.pow_le_pow_right K0 (by omega))), r.2⟩⟩
      simp [(x0 j r).2, hb, u]
    obtain ⟨o, m, ν, c⟩ := σ.lie_compatible_of_orthogonal_splitting z
    obtain ⟨κ, r⟩ := Function.ne_iff.1 (show ν ≠ 0 from fun r => by simpa [r] using c.two)
    refine ⟨exists_bounded_projective_scaling H (b κ) ∘ₗ (B H.L).flip (x o), ?_, fun j u => a0 _ (mul_vec_mem_weight_submodule (S'' := {H.wt j + H.wt o}) (ad_mem_of_support_subset (xs j)) (xs o) (by
      rintro _ rfl _ rfl; rfl)) fun t => u (H.one _ _ (add_right_cancel (c.adj_100.trans t.symm)) z), fun y u =>
        (it κ (op _ (xM o) u)).imp fun z r => ⟨r.1.trans (pow_three' K).ge, r.2⟩⟩
    obtain ⟨h, w⟩ := exists_weighted_automorphy_factor σ ν
    obtain ⟨c1, s1, t1⟩ := x1 a z
    obtain ⟨c2, s2, t2⟩ := x1 o c.coroot_bracket_basis
    simpa [t1, t2, pairing_antilinear_parts σ c w, w.2, hb, s1, s2, c.ne] using r
  choose ψ p1 p2 projection_eq_of_bracket_eq_zero using this
  choose v v1 v2 using fun a => projection_eq_of_bracket_eq_zero a _ ((InvariantLieSubalgebra.tendsto_of_flat_valuation_transfer (xM a)).le K0)
  choose u u1 using fun i a j => projection_eq_of_bracket_eq_zero a _ (one_mul K ▸ op _ (xM j) (.tendsto_of_flat_valuation_transfer (xM i)))
  refine ⟨x, ψ, v, u, fun a => ⟨xs a, fun z => p1 a (by simp [v2, z]), v1 a, fun j => ?_⟩, u1⟩
  split_ifs with r
  exacts [r ▸ v2 a, (p2 a j r).trans Int.cast_zero.symm]
theorem differential_span_of_derivation_stability (σ : Std H) (s : N ≤ R) (h : 99 ≤ R) : ∃ H' : WeightedLieBasis N l, H'.wt = H.wt ∧ Std H' ∧ Sc (CompatibleLevelOperators R 4) H'.L ∧ ∃ β : transform_compatible N ℂ, IsUnit β ∧
    β ∈ HomogeneousMonomialCircuit H ℂ {0} ∧ ∀ x, β * ad H'.L ℂ x = ad H.L ℂ (β *ᵥ x) * β := by
  obtain ⟨x, ψ, v, u, p, q⟩ := exists_integer_basis_of_coeff_bound σ
  have padic_field_derivation : ((∏ a, v a : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => (p a).2.1)
  obtain ⟨β, hβ⟩ : ∃ β : transform_compatible N ℂ, ∀ a, βᵀ a = ((∏ a, v a : ℤ) : ℂ) • x a := ⟨(of fun a => _)ᵀ, fun _ => rfl⟩
  have ev : ∀ a y, ψ a (β *ᵥ y) = (∏ a, v a : ℤ) * v a * y a := fun a y => by
    rw [← vecMul_transpose, vecMul_eq_sum]
    simp only [map_sum, map_smul, row, hβ, (p a).2.2.2, smul_eq_mul]
    simp [mul_comm]
  have v0 : ∀ a, ((∏ a, v a : ℤ) * v a : ℂ) ≠ 0 := fun a => mul_ne_zero padic_field_derivation (Int.cast_ne_zero.2 (p a).2.1)
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun y z t => funext fun a => mul_left_cancel₀ (v0 a) (by rw [← ev, ← ev, t])
  have sh : β ∈ HomogeneousMonomialCircuit H ℂ {0} := fun i j t => (congrFun (hβ j) i).trans (mul_eq_zero_of_right _ ((p j).1 i fun r => t (sub_eq_zero.2 r)))
  obtain ⟨L, e, hm⟩ := RankedValueSpace.M.exists_integral_bracket_intertwining (L := H.L) un (c := fun i => of fun a j => u i a j * ∏ t ∈ Finset.univ.erase a, v t) fun i =>
    Matrix.ext fun a j => by
      obtain ⟨y, t⟩ := mulVec_surjective_iff_isUnit.2 un (B H.L (βᵀ i) (βᵀ j))
      refine Eq.trans (congrFun (congrArg β.mulVec (funext fun k => mul_left_cancel₀ (v0 k) ?_)) a) (congrFun t a)
      rw [← ev k y, t, hβ, hβ, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, (q i k j).2]
      simp only [RingHom.mapMatrix_apply, map_apply, of_apply, eq_intCast, ← Finset.mul_prod_erase _ v (Finset.mem_univ k), smul_eq_mul, Int.cast_mul]
      ring
  obtain ⟨β', ist_101⟩ := un.exists_right_inv
  have E : ∀ i, (Int.castRingHom ℂ).mapMatrix (L.c i) = β' * (ad H.L ℂ (βᵀ i) * β) := fun i => by
    rw [← RankedValueSpace.M.ad_single_eq_structure_matrix_1, show βᵀ i = β *ᵥ Pi.single i 1 from (mulVec_single_one β i).symm, ← hm, ← mul_assoc, mul_eq_one_comm.1 ist_101, one_mul]
  have xs : ∀ i, βᵀ i ∈ integer_relation_submodule H ℂ {H.wt i} := fun i => hβ i ▸ Submodule.smul_mem _ _ (p i).1
  have h_loc_730 : β' ∈ HomogeneousMonomialCircuit H ℂ {0} := fun i j t => binary_lie_comparison_property.Mat_100.exi_104 (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) ist_101 i j (sub_ne_zero.1 t)
  refine ⟨⟨L, H.wt, fun i j k t => by_contra fun r => t (Int.cast_eq_zero.1 ((congrFun₂ (E i) k j).trans (mul_mem_homogeneous_circuit (S'' := {H.wt i}) h_loc_730
    (mul_mem_homogeneous_circuit (S'' := {H.wt i}) (ad_mem_of_support_subset (xs i)) sh (by simp)) (by simp) k j fun o => r (sub_eq_iff_eq_add.1 o)))), H.one, fun i j t =>
      Submodule.mem_span_singleton.2 ⟨L.c i j j, funext fun a => ?_⟩⟩, rfl, ⟨fun z => ?_, fun i t => RankedValueSpace.M.inj_on_zpow_of_order_bound ?_, σ.base, σ.rank⟩,
    ⟨s.trans (term_le_fibre_bound h), fun i a j => ?_⟩, β, un, sh, hm⟩
  · have c : βᵀ i ∈ hypersurface_complexity_bound_1 H := fun a r => xs i a (t ▸ r)
    have := congrFun₂ (E i) a j
    rw [adjoint_eq_diagonal c, ← kernel_bracket_entry.2 fun a b r => projective_scaling_independent σ c (sub_eq_zero.1 (not_not.1 (mt (sh a b) r))).symm, ← mul_assoc, mul_eq_one_comm.1 ist_101, one_mul] at this
    by_cases r : a = j
    · simp [r, RankedValueSpace.M.ad_single_eq_structure_matrix_1]
    · simp [r, RankedValueSpace.M.ad_single_eq_structure_matrix_1, show L.c i a j = 0 from Int.cast_eq_zero.1 (this.trans (diagonal_apply_ne _ r))]
  · have := congrArg det (RankedValueSpace.M.killing_matrix_change_basis un hm)
    rw [det_mul, det_mul, det_transpose, show scaled_mul_mem_filtration L ℂ = (Rat.castHom ℂ).mapMatrix (scaled_mul_mem_filtration L ℚ) from Matrix.ext fun _ _ => by simp [scaled_mul_mem_filtration],
      ← RingHom.map_det, show (scaled_mul_mem_filtration L ℚ).det = 0 from z, map_zero] at this
    have d := ((isUnit_iff_isUnit_det _).1 un).ne_zero
    exact mul_ne_zero (mul_ne_zero d (mul_ad_eq_zero_of_weights σ)) d this.symm
  · have c : βᵀ i = β i i • antilinear_part_eq i := funext fun a => (em (a = i)).elim (fun r => by simp [r]) fun r => by
      simpa [r] using xs i a fun o => r (H.one i a (Eq.symm o) t).symm
    have := (SemiconjBy.pow_right (hm (Pi.single i 1)) 3).eq
    rw [mulVec_single_one, show β.col i = _ from c, ad_smul_of_comm_ring, smul_pow, (exists_uniform_factorial_threshold σ).1.mem_of_coordinate_extension i t, smul_zero, zero_mul, un.mul_right_eq_zero,
      RankedValueSpace.M.ad_single_eq_structure_matrix_1] at this
    rw [map_pow, map_zero, ← this, RankedValueSpace.M.ad_single_eq_structure_matrix_1]; rfl
  · have K : (2 * 4 ^ N) ^ N ≤ CompatibleLevelOperators R 2 ^ 2 := by
      rw [CompatibleLevelOperators, ← pow_mul]
      exact (Nat.pow_le_pow_left ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) N)).trans (pow_succ' R N).ge) N).trans
        ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))
    have c : (Finset.univ.erase a).card ≤ R := (Finset.card_le_univ _).trans (by simpa using s)
    rw [Int.abs_eq_natAbs, Int.ofNat_le, show L.c i a j = _ from congrFun₂ (congrFun e i) a j]
    exact le_trans ((q i a j).1.mul (separating_prod fun t => (p t).2.2.1)) ((Nat.pow_le_pow_left K _).trans ((pow_mul _ _ _).ge.trans
      (compatible_level_pow_le (e := 2) h (by nlinarith))))

end PolynomialMethods.growth_subalgebra

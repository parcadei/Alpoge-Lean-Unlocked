import P.PolynomialSubmoduleCriterion_M09907
import P.ExistsGaloisCompatibleLevel_M97553
import P.ExistsRingMapsWithNilpotentImages_M85509
import P.ExistsNsmulMemLatticeSpan_M93422
import P.ExistsIntegralAdjointSeparator_M70851
import P.EventuallyScaleEstimateOfLiftAndShadow_M59057

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.Ab
open Matrix finite_scale_index.L finite_scale_index.ClosedProjectiveEmbedding
open SiegelGeometry (upper_half_plane_relation toR exists_derivation_over_algebraic_extension complex_of_rooted_direction_system)
open E (Equ_100)
open IntegralExtensions (InvariantTensorStabilizer)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g : ℕ} {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : SiegelGeometry.WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}

lemma map_matrix_representation {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (x : complex_coordinate_condition D.n K) : (matrix_lattice_of_coprime_level ρ K x).map φ = ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp only [matrix_lattice_of_coprime_level, Fintype.linearCombination_apply, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_smul,
    mul_comm (x _), ← Rat.smul_def, Function.comp_apply, mul_comm (φ _)]
lemma inj_on_complexification (h : Set.InjOn ρ U) : Set.InjOn (matrix_lattice_of_coprime_level ρ ℂ) (exists_uniform_bound_of_small_sq_integral U) := fun x a z b e => sub_eq_zero.1 (funext fun j =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h (mem_cell_iff_scaled_bounds.1 (sub_mem a b) φ) U.zero_mem (by
    rw [← map_matrix_representation, map_sub, e, sub_self, map_zero, Matrix.map_zero _ (map_zero φ)])) j)
lemma rational_projection_mem_subspace {W : SiegelGeometry.Lie g} {Y : upper_half_plane_relation g ℝ} (h : Y ∈ SiegelGeometry.derivation_residue_set W) (φ : ℝ →ₗ[ℚ] ℚ) : Y.map φ ∈ W := by
  induction h using Submodule.span_induction generalizing φ with
  | mem Y h =>
    obtain ⟨A, a, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => ((mul_comm _ _).trans ((φ.map_smul (A i j) 1).symm.trans
      (congrArg φ (Rat.smul_one_eq_cast ℝ _)))).symm) (W.smul_mem (φ 1) a)
  | zero => exact (Matrix.map_zero _ (map_zero φ)).symm ▸ W.zero_mem
  | add Y Z _ _ a b => exact (Matrix.map_add _ (map_add φ) Y Z).symm ▸ W.add_mem (a φ) (b φ)
  | smul c Y _ a => exact a (φ ∘ₗ LinearMap.mulLeft ℚ c)
lemma commute_map_rat_linear {Y : upper_half_plane_relation g ℝ} {w : upper_half_plane_relation g ℚ} (h : Commute (toR w) Y) (φ : ℝ →ₗ[ℚ] ℚ) : w * Y.map φ = Y.map φ * w := Matrix.ext fun a b => by
  have := congrArg φ (congrFun (congrFun h.eq a) b)
  simp only [mul_apply, toR, map_apply, mul_comm (Y _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (φ _)] using this
lemma to_real_mul (a b : upper_half_plane_relation g ℚ) : toR (a * b) = toR a * toR b := Matrix.map_mul (f := Rat.castHom ℝ)
lemma real_extension_commutes_with_action {w : upper_half_plane_relation g ℚ} (h : ∀ u ∈ U, ρ u * w = w * ρ u) {x} (m : x ∈ derivation_residue_set U) : Commute (toR w) (matrix_lattice_of_coprime_level ρ ℝ x) :=
  (mul_vec_mem_of_generators (W := LinearMap.eqLocus (LinearMap.mulLeft ℝ (toR w) ∘ₗ matrix_lattice_of_coprime_level ρ ℝ) (LinearMap.mulRight ℝ (toR w) ∘ₗ matrix_lattice_of_coprime_level ρ ℝ))).2 (fun u a => by
    change toR w * matrix_lattice_of_coprime_level ρ ℝ _ = matrix_lattice_of_coprime_level ρ ℝ _ * toR w
    rw [rational_lattice_map_cast, ← toR, ← to_real_mul, ← to_real_mul, h u a]) m
def res_100 (r : Real D U ρ y τ) : SiegelGeometry.Lie g := { U.map ρ with
  lie_mem' := by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨_, r.1.1.2.1 a p b q, (r.2.2.2.1 a p).2 b q⟩ }
lemma representation_mem_restricted_span (r : Real D U ρ y τ) {x} (m : x ∈ derivation_residue_set U) : matrix_lattice_of_coprime_level ρ ℝ x ∈ SiegelGeometry.derivation_residue_set (res_100 r) :=
  (mul_vec_mem_of_generators (W := (SiegelGeometry.derivation_residue_set (res_100 r)).comap (matrix_lattice_of_coprime_level ρ ℝ))).2 (fun u a => Submodule.subset_span ⟨_, ⟨u, a, rfl⟩, (rational_lattice_map_cast ρ u).symm⟩) m
lemma commutator_eq_twice_1 (r : Real D U ρ y τ) {x} (m : x ∈ derivation_residue_set U) : complex_of_rooted_direction_system τ * matrix_lattice_of_coprime_level ρ ℝ x - matrix_lattice_of_coprime_level ρ ℝ x * complex_of_rooted_direction_system τ = (2 : ℝ) • matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨s, s1, s2⟩ := r.2.2.2.2
  obtain rfl : s = matrix_lattice_of_coprime_level ρ ℝ := LinearMap.ext fun x => (mul_vec_mem_of_generators (W := LinearMap.eqLocus s (matrix_lattice_of_coprime_level ρ ℝ))).2
    (fun u _ => (s1 u).trans (rational_lattice_map_cast ρ u).symm) mem_derivation_residue_set_top
  exact s2 x m
lemma ultrafilter_bounded_restriction (l1 : SiegelGeometry.coefficientNorm_1) (r : Real D U ρ y τ) : SiegelGeometry.ultrafilter_bounded (res_100 r) τ := by
  have galois_valuation_estimate := ad_mem_of_mem_derivation_residue r.1.1.2.2
  refine ⟨⟨r.2.1, ?_, ?_⟩, fun W h => ?_⟩
  · rintro _ ⟨a, p, rfl⟩
    exact (r.2.2.2.1 a p).1
  · rintro _ ⟨a, p, rfl⟩
    rw [toR, ← rational_lattice_map_cast, commutator_eq_twice_1 r (rational_cast_mem_real_span p)]
    exact Submodule.smul_mem _ _ (representation_mem_restricted_span r (galois_valuation_estimate _ (rational_cast_mem_real_span p)))
  rintro _ ⟨a, p, rfl⟩
  refine (r.1.2 (U ⊓ W.toSubmodule.comap ρ) (fun a p b q => ⟨r.1.1.2.1 a p.1 b q.1, show ρ _ ∈ W from
    ((r.2.2.2.1 a p.1).2 b q.1).symm ▸ W.lie_mem p.2 q.2⟩) (fun x m => mem_real_span_of_rational_duals.2 fun φ => ⟨mem_real_span_of_rational_duals.1 m.1 φ, show ρ _ ∈ W from
      map_matrix_representation φ x ▸ rational_projection_mem_subspace (h ⟨representation_mem_restricted_span r m.1, ?_⟩) φ⟩) p).2
  have e1 := commutator_eq_twice_1 r m.1
  have e2 := congrArg ((2 : ℝ) • ·) (commutator_eq_twice_1 r (galois_valuation_estimate _ m.1))
  have j := ((l1 g).1 τ r.2.1).1
  simp only [smul_sub, ← mul_smul_comm, ← smul_mul_assoc _ _ (complex_of_rooted_direction_system τ), ← e1, ad_sq_eq_neg r.1.1.1 m.2, map_neg] at e2
  change complex_of_rooted_direction_system τ * matrix_lattice_of_coprime_level ρ ℝ x + matrix_lattice_of_coprime_level ρ ℝ x * complex_of_rooted_direction_system τ = 0
  generalize complex_of_rooted_direction_system τ = J, matrix_lattice_of_coprime_level ρ ℝ x = X at j e2
  have spe_100 : J * X * J = X := smul_right_injective _ (two_ne_zero (α := ℝ)) (by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc X, j, neg_mul, one_mul, mul_neg, mul_one] at e2
    linear_combination (norm := module) -e2)
  rw [← congrArg (· * J) spe_100, mul_assoc, j, mul_neg, mul_one, add_neg_cancel]
lemma restrict_representation_le_weighted_submodule (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (h : PeriodIsogenyData y U ρ τ i) (d : D.aev_100 U = U) (m : U ≤ D.subobject_of_weighted_submodule y) : res_100 h.re ≤ SiegelGeometry.subobject_of_weighted_submodule τ := le_sInf fun W w => by
  have r := h.re
  obtain ⟨-, -, ⟨a, a1, a2⟩, not_countable_image_ball, -⟩ := count_le_succ_height_mul_pi D U y r.1.1
  let T := Subalgebra.centralizer ℚ (insert i (ρ '' U))
  let Z := T.toSubmodule ⊓ (Subalgebra.centralizer ℚ (T : Set (upper_half_plane_relation g ℚ))).toSubmodule
  have cm : ∀ w, (∀ u ∈ U, ρ u * w = w * ρ u) → i * w = w * i → Commute (toR w) ((2⁻¹ : ℝ) • complex_of_rooted_direction_system τ - matrix_lattice_of_coprime_level ρ ℝ a) := fun w p q =>
    ((Algebra.commute_of_mem_adjoin_of_forall_mem_commute (h.complex_of_rooted_direction_system a a1 a2) (by
      rintro _ (rfl | rfl)
      exacts [real_extension_commutes_with_action p a1, (to_real_mul _ _).symm.trans ((congrArg toR q.symm).trans (to_real_mul _ _))])).smul_right _).sub_right (real_extension_commutes_with_action p a1)
  have exists_integral_commutator_expansion : ∀ u ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ∀ v ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ρ (ad D.L ℚ u *ᵥ v) ∈ W := fun u p v q => by
    obtain ⟨s, s1, z, map_zeta_ratio_inv_action, e⟩ := Submodule.mem_sup.1 p.2
    obtain ⟨t, t1, z', determinant_product_equations_of_fintype, e'⟩ := Submodule.mem_sup.1 q.2
    have := W.lie_mem s1 t1
    rw [eq_sub_of_add_eq e, eq_sub_of_add_eq e', sub_lie, lie_sub, lie_sub, show ⁅z, z'⁆ = 0 from sub_eq_zero.2 (determinant_product_equations_of_fintype.2 z map_zeta_ratio_inv_action.1),
      show ⁅ρ u, z'⁆ = 0 from sub_eq_zero.2 (determinant_product_equations_of_fintype.1 _ (.inr ⟨u, p.1, rfl⟩)), show ⁅z, ρ v⁆ = 0 from
        sub_eq_zero.2 (map_zeta_ratio_inv_action.1 _ (.inr ⟨v, q.1, rfl⟩)).symm, sub_zero, sub_zero, sub_zero] at this
    exact ((r.2.2.2.1 u p.1).2 v q.1).symm ▸ this
  have am : a ∈ derivation_residue_set (U ⊓ (W.toSubmodule ⊔ Z).comap ρ) := mem_real_span_of_rational_duals.2 fun φ => ⟨mem_real_span_of_rational_duals.1 a1 φ, by
    change ρ _ ∈ W.toSubmodule ⊔ Z
    rw [← map_matrix_representation, ← sub_sub_cancel ((2⁻¹ : ℝ) • complex_of_rooted_direction_system τ) (matrix_lattice_of_coprime_level ρ ℝ a), Matrix.map_sub _ (map_sub φ)]
    refine sub_mem (Submodule.mem_sup_left (rational_projection_mem_subspace (Submodule.smul_mem _ _ w) φ)) (Submodule.mem_sup_right ⟨?_, fun w p =>
      commute_map_rat_linear (cm w (fun u q => p _ (.inr ⟨u, q, rfl⟩)) (p i (.inl rfl))) φ⟩)
    rintro _ (rfl | ⟨u, q, rfl⟩)
    · exact commute_map_rat_linear (cm _ (fun u q => (h.im.2.2 u q).symm) rfl) φ
    refine commute_map_rat_linear (sub_eq_zero.1 ?_) φ
    have e1 := commutator_eq_twice_1 r (rational_cast_mem_real_span q)
    have e2 : matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ a *ᵥ cartier_operator_of_perfect_field u) = matrix_lattice_of_coprime_level ρ ℝ a * toR (ρ u) - toR (ρ u) * matrix_lattice_of_coprime_level ρ ℝ a :=
      (mul_vec_mem_of_generators (W := LinearMap.eqLocus (matrix_lattice_of_coprime_level ρ ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (cartier_operator_of_perfect_field u) ∘ₗ matrix_to_derivation_polynomial D.L ℝ) ((LinearMap.mulRight ℝ (toR (ρ u)) -
        LinearMap.mulLeft ℝ (toR (ρ u))) ∘ₗ matrix_lattice_of_coprime_level ρ ℝ))).2 (fun v p => by
          change matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ _ *ᵥ _) = matrix_lattice_of_coprime_level ρ ℝ _ * _ - _ * matrix_lattice_of_coprime_level ρ ℝ _
          rw [real_ad_rat, rational_lattice_map_cast, rational_lattice_map_cast, (r.2.2.2.1 v p).2 u q, ← toR, ← toR, ← to_real_mul, ← to_real_mul]
          exact Matrix.map_sub _ Rat.cast_sub _ _) a1
    rw [← sub_add_cancel y a, ad_add_3, add_mulVec, ad_mul_vec_eq_neg_swap, mem_centralizer_iff_ad_mul_vec_eq_zero.1 a2 _ (rational_cast_mem_real_span q), neg_zero, zero_add, e2, rational_lattice_map_cast, ← toR] at e1
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    linear_combination (norm := module) -(2⁻¹ : ℝ) • e1⟩
  have le := m.trans (sInf_le (a := U ⊓ (W.toSubmodule ⊔ Z).comap ρ ⊔ D.exists_common_valuation_denominator U) ⟨fun x p x' q => by
    obtain ⟨u, u1, c, c1, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 q
    rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, mem_matrix_centralizer_iff.1 c2 u u1.1, ad_mul_vec_eq_neg_swap c v, mem_matrix_centralizer_iff.1 c1 v v1.1, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup ⟨r.1.1.2.1 u u1.1 v v1.1, Submodule.mem_sup_left (exists_integral_commutator_expansion u u1 v v1)⟩ (not_countable_image_ball.2.1 c c1 c' c2), by
      rw [derivation_residue_sup, ← add_sub_cancel a y]; exact Submodule.add_mem_sup am a2⟩)
  rintro _ ⟨x, p, rfl⟩
  refine (d.ge.trans (Submodule.span_le (p := W.toSubmodule.comap ρ).2 ?_)) p
  rintro _ ⟨x, p, x', q, rfl⟩
  obtain ⟨u, u1, c, c1, e⟩ := Submodule.mem_sup.1 (le p)
  obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 (le q)
  rw [mulVec_add, mem_matrix_centralizer_iff.1 c2 x p, add_zero, ← e, ad_add_3, add_mulVec, ad_mul_vec_eq_neg_swap c v, mem_matrix_centralizer_iff.1 c1 v v1.1, neg_zero, add_zero]
  exact exists_integral_commutator_expansion u u1 v v1

lemma exists_nsmul_mem_lattice_span {κ : Type} [Fintype κ] [DecidableEq κ] (V : Submodule ℚ (κ → ℚ)) : ∃ P : Matrix κ κ ℤ,
    (∀ a, (fun k => ((P *ᵥ a) k : ℚ)) ∈ V) ∧ ∀ a : κ → ℤ, (fun k => (a k : ℚ)) ∈ V → P *ᵥ a = a := by
  let f := V.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft κ
  have : IsAddTorsionFree ((κ → ℚ) ⧸ V) := .of_module_rat _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun a => (Submodule.Quotient.mk_eq_zero V).1 (show f _ = 0 from ?_),
    fun a m => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · exact (map_sub f _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict a))).symm)
  · exact sub_eq_self.2 ((congrArg s (Subtype.ext ((Submodule.Quotient.mk_eq_zero V).2 m))).trans (map_zero s))
def is_integrally_closed_mv_polynomial_fin (R : Type) [CommRing R] (a : complex_coordinate_condition n ℤ) : complex_coordinate_condition n R := Int.castRingHom R ∘ a
lemma map_integer_coordinates {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : complex_coordinate_condition n ℤ) : f ∘ is_integrally_closed_mv_polynomial_fin R a = is_integrally_closed_mv_polynomial_fin R' a :=
  funext fun _ => map_intCast f _
lemma complex_lift_reduction (a : complex_coordinate_condition n ℤ) : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) = is_integrally_closed_mv_polynomial_fin ℂ a := funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, is_integrally_closed_mv_polynomial_fin]
lemma polynomial_embedding_mem {U : RootCorootAxioms n} {W : Submodule ℂ (complex_coordinate_condition n ℂ)} : exists_uniform_bound_of_small_sq_integral U ≤ W ↔ ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → is_integrally_closed_mv_polynomial_fin ℂ a ∈ W :=
  ⟨fun h a m => h (Submodule.subset_span ⟨_, m, complex_lift_reduction a⟩), fun h => linear_map_mem_of_span fun x m => by
    obtain ⟨d, a, -, d0, e, -⟩ := fib_100.exists_common_denominator_pair x x
    have := h a (e ▸ U.smul_mem _ m)
    rwa [← complex_lift_reduction, e, show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field ((d : ℚ) • x)) = (d : ℂ) • block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) from funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this⟩

def BoundedAnalyticChart (k : Equ_100) : Subgroup InvariantTensorStabilizer := ⟨⟨⟨{σ | ∀ a ∈ k, σ a = a}, fun {σ _} p q a m => (congrArg σ (q a m)).trans (p a m)⟩,
  fun _ _ => rfl⟩, fun {σ} p a m => σ.symm_apply_eq.2 (p a m).symm⟩
def CutOutInWeight_1 {k : Equ_100} (H : Subgroup (BoundedAnalyticChart k)) (k' : Equ_100) : Prop := FiniteDimensional ℚ k' ∧ ∀ σ : BoundedAnalyticChart k, σ.1 ∈ BoundedAnalyticChart k' → σ ∈ H
open Polynomial in
lemma exists_cut_out_extension (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) {k k₁ : Equ_100} [FiniteDimensional ℚ k] {H : Subgroup (BoundedAnalyticChart k)} (h0 : H.index ≠ 0) (c : CutOutInWeight_1 H k₁) :
    ∃ k', k ≤ k' ∧ CutOutInWeight_1 H k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * H.index := by
  classical
  have := c.1
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ k₁
  have pr : ∀ σ : InvariantTensorStabilizer, σ a = a → σ ∈ BoundedAnalyticChart k₁ := fun σ e b m => by
    have : ∀ b ∈ IntermediateField.adjoin ℚ {a}, σ b.1 = b.1 := fun b m => by
      induction m using IntermediateField.adjoin_induction with
      | mem x h => exact h ▸ e
      | algebraMap x => simp
      | add x y _ _ p q => simp [p, q]
      | inv x _ p => simp [p]
      | mul x y _ _ p q => simp [p, q]
    exact this ⟨b, m⟩ (ha.ge trivial)
  obtain ⟨T, hT⟩ := (((minpoly ℚ a).rootSet_finite ℂ).subset (t := Set.range fun σ : H => σ.1.1 a) (by
    rintro _ ⟨σ, rfl⟩
    exact mem_rootSet.2 ⟨minpoly.ne_zero (.of_finite ℚ a), (aeval_algHom_apply (σ.1.1.toRingHom.toRatAlgHom.comp k₁.val) _ _).trans
      (by rw [minpoly.aeval, map_zero])⟩)).exists_finset
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ t ∈ T, (X - C t) := ⟨_, rfl⟩
  have fx : ∀ σ ∈ H, ∀ j, σ.1 (p.coeff j) = p.coeff j := fun σ m j => (coeff_map σ.1.toRingHom j).symm.trans (congrArg (coeff · j) (by
    have k : ∀ σ ∈ H, ∀ t ∈ T, σ.1 t ∈ T := fun σ m t q => ((hT t).1 q).elim fun s e => (hT _).2 ⟨(⟨σ, m⟩ : H) * s, congrArg σ.1 e⟩
    rw [hp, Polynomial.map_prod]
    exact Finset.prod_bij' (fun t _ => σ.1 t) (fun t _ => σ⁻¹.1 t) (k σ m) (k _ (inv_mem m)) (fun t _ => σ.1.symm_apply_apply t)
      (fun t _ => σ.1.apply_symm_apply t) fun t _ => by simp))
  have := Subgroup.fintypeOfIndexNeZero h0
  obtain ⟨k', f, le, d, m⟩ := f1 k _ (fun j : p.support => p.coeff j) (Finset.univ.image fun (q : BoundedAnalyticChart k ⧸ H) j => q.out.1 (p.coeff j))
    fun σ s => Finset.mem_image.2 ⟨(⟨σ, s⟩ : BoundedAnalyticChart k), Finset.mem_univ _, funext fun j => by
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, s⟩
      exact e ▸ congrArg σ (fx _ h.2 j)⟩
  refine ⟨k', le, ⟨f, fun σ s => ?_⟩, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm))⟩
  have e : p.map σ.1.toRingHom = p := Polynomial.ext fun j => (coeff_map _ j).trans (by
    by_cases z : j ∈ p.support
    exacts [s _ (m ⟨j, z⟩), by rw [notMem_support_iff.1 z, map_zero]])
  have r : ∀ z, p.eval z = 0 ↔ z ∈ T := fun z => by simp [hp, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  obtain ⟨h, e'⟩ := (hT _).1 ((r (σ.1 a)).1 (e ▸ (eval_map_apply σ.1.toRingHom _).trans (by rw [(r a).2 ((hT a).2 ⟨1, rfl⟩), map_zero])))
  exact (H.mul_mem_cancel_left (inv_mem h.2)).1 (c.2 _ (pr _ (h.1.1.symm_apply_eq.2 e'.symm)))

section
open SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
variable (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) {σ : InvariantTensorStabilizer} {v w : ℕ → upper_half_plane_relation g ℤ}
include l1 exists_square_decomposition_of_quartic
lemma power_basis_eq_of_congruent (m : GaloisLevelCompatibility σ τ τ v) (m' : GaloisLevelCompatibility σ τ τ w) (c : congruent_at_prime 3 (v 3) 1) (c' : congruent_at_prime 3 (w 3) 1) {N : ℕ} (is_compatible_lie_extension : 0 < N) :
    pow_100 N (w N) = pow_100 N (v N) := by
  obtain ⟨β, b, ⟨d, A, B, d0, hA, hB, l⟩, e⟩ := number_field_prime_condition_16.group_condition_of_nondegenerate_matrix l1 exists_square_decomposition_of_quartic g σ τ τ τ v w 1 (one_mem _) m (by rwa [((exists_square_decomposition_of_quartic g).2.2.1 τ).1])
  obtain ⟨u, m₁, o⟩ := (number_field_prime_condition_16.differential_property_of_coeff_norm l1 g σ τ τ v m).1
  obtain rfl : A = (d : ℤ) • 1 := number_field_prime_condition_16.integral_matrix_transform_injective (by rw [hA, number_field_prime_condition_16.rational_matrix_int_smul, exists_derivation_over_algebraic_extension, Matrix.map_one _ rfl rfl, Int.cast_natCast])
  have o' : ∀ N, 0 < N → pow_100 N (u N) * pow_100 N (v N) = 1 := fun N p => by rw [← map_mul, congruent_iff_reduction_eq_1.1 (o N p), map_one]
  choose B' e1 e2 using fun a b => fib_100.ResidueMatrixSubmodule.exists_nsmul_mem_lattice_span (f := fun N => (w N * u N) a b) (c := B a b) (fun N N' p q => congruent_iff_reduction_eq_1.2 (by
    rw [map_mul, map_mul, congruent_iff_reduction_eq_1.1 (m'.cyclotomic_exponents_compatible N N' p q), congruent_iff_reduction_eq_1.1 (m₁.cyclotomic_exponents_compatible N N' p q)]) a b) (Nat.cast_ne_zero.2 d0.ne') fun N p =>
      (congruent_iff_reduction_eq_1 (A := (d : ℤ) • (w N * u N))).2 (by
        rw [← smul_mul_assoc, ← mul_one (w N), ← mul_smul_comm, map_mul, congruent_iff_reduction_eq_1.1 (l N p), map_mul, mul_assoc,
          mul_eq_one_comm.1 (o' N p), mul_one]) a b
  have spe_100 : ∀ N, 0 < N → pow_100 N (w N) = pow_100 N (of B') * pow_100 N (v N) := fun N p => by
    rw [← (congruent_iff_reduction_eq_1 (A := w N * u N) (B := of B')).1 fun a b => e2 a b N p, map_mul, mul_assoc, o' N p, mul_one]
  have finite_prime_condition_of_max_valuation_diff := spe_100 3 three_pos
  rw [congruent_iff_reduction_eq_1.1 c, congruent_iff_reduction_eq_1.1 c', ← map_mul, mul_one] at finite_prime_condition_of_max_valuation_diff
  choose T hT using congruent_iff_reduction_eq_1.2 finite_prime_condition_of_max_valuation_diff.symm
  obtain rfl : β = exists_derivation_over_algebraic_extension (of B') := smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') (hB.symm.trans
    ((congrArg exists_derivation_over_algebraic_extension (Matrix.ext e1)).trans (number_field_prime_condition_16.rational_matrix_int_smul d (of B'))))
  have integral_polynomial_hypothesis_of_aux_conditions : toR (exists_derivation_over_algebraic_extension (of B')) = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun a b => by
    refine ((Rat.cast_intCast _).trans (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT a b)))).trans ?_
    simp [one_apply]
  have z := _root_.differential_continuity_condition.ClosedProjectiveEmbedding.invariant_subspace_isometry ((l1 g).1 τ m.src).2.2.1 (of T) (by
    have k := congrArg toR (SymplecticGroup.mem_iff'.1 b)
    have k' := (number_field_prime_condition_16.symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic b m.src).2
    rw [to_real_mul, to_real_mul, show toR (J (Fin g) ℚ) = J (Fin g) ℝ from Matrix.ext (by
      rintro (a | a) (b | b) <;> simp [J, toR, one_apply, apply_ite (Rat.cast : ℚ → ℝ)])] at k
    rw [← e] at k'
    rw [← integral_polynomial_hypothesis_of_aux_conditions, SiegelGeometry.finite_type_of_open_fiber_point, neg_mul, mul_neg, mul_assoc, ← k', ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * complex_of_rooted_direction_system τ)) k)
  rw [spe_100 N is_compatible_lie_extension, show of B' = 1 from sub_eq_zero.1 (Matrix.ext fun a b => (hT a b).trans
    ((congrArg (_ * ·) (congrFun (congrFun z a) b)).trans (mul_zero _))), map_one, one_mul]
open IntermediateField in
lemma exists_finite_equivariant_algebra (base : SiegelGeometry.absolute_value_hypothesis) (a1 : unlikely_intersection_height_bound_2) (pulled_back_operator_condition : integral_extension_condition_3) (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) {k : E.Equ_100} (o : Over k τ) {N : ℕ} (is_compatible_lie_extension : 0 < N) :
    ∃ k' : E.Equ_100, FiniteDimensional ℚ k' ∧ ∀ σ ∈ BoundedAnalyticChart k', ∃ v, GaloisLevelCompatibility σ τ τ v ∧ congruent_at_prime 3 (v 3) 1 ∧ congruent_at_prime N (v N) 1 := by
  obtain ⟨M₀, h0, H⟩ := polynomial_backward_orbit_and (base g 1 one_pos) (exists_galois_compatible_level exists_square_decomposition_of_quartic base a1 (number_field_prime_condition_16.ring_property_of_nondegenerate l1 exists_square_decomposition_of_quartic) pulled_back_operator_condition c2 g)
  have hM : 0 < 3 * N * M₀ := by positivity
  obtain ⟨⟨-, 𝒯, b⟩, lift_compatibility_of_intertwining⟩ := H _ hM (dvd_mul_left _ _)
  have d := dvd_mul_right (3 * N) M₀
  generalize 3 * N * M₀ = M at *
  obtain ⟨C, integral_base_of_positive_level⟩ := finite_dimensional_lift_estimate exists_square_decomposition_of_quartic pulled_back_operator_condition f1 b hM
  have := adjoin.finiteDimensional (((exponential_is_primitive_root hM).isIntegral (by positivity)).tower_top (A := ℚ))
  have := o.1
  obtain ⟨k₁, -, b, -⟩ := integral_base_of_positive_level τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => (o.2 σ fun a m => s a (le_sup_right (b := k) m)).elim fun v x => ⟨τ, v, 1, x, Finset.mem_singleton.2 (by
      rw [(exists_square_decomposition_of_quartic g).1]; exact (congrArg (upper_half_plane_action · τ) (Matrix.map_one _ rfl rfl)).trans ((exists_square_decomposition_of_quartic g).2.2.1 τ).1)⟩
  refine ⟨k₁, b.2.1, fun σ s => (lift_compatibility_of_intertwining τ k₁ σ b s).imp fun v x => ?_⟩
  have k := fun N d => congruent_iff_reduction_eq_1.2 ((congruent_iff_reduction_eq_1.1 (x.1.cyclotomic_exponents_compatible N M hM d)).trans (congruent_iff_reduction_eq_1.1 (congruent_of_dvd d x.2)))
  exact ⟨x.1, k _ ((dvd_mul_right _ _).trans d), k _ ((dvd_mul_left _ _).trans d)⟩
end

end finite_scale_index.BinaryPolynomial_1.Ab

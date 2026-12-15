import P.ValuationPowDegreeLeOfTotalDegreeLe_M17719
import P.ExistsIntegralTupleNonvanishing_M09199
import P.IntegralLieMatrixRealization_M70006
import P.ExistsAdjoinCoeffsOfValuationCover_M63792
import P.ExistsKernelVectorOrBoundedMultiplier_M24816
import P.PowerBasisDifferentBound_M82393
import P.MapRingBifiltrationExpMulExp_M82651
import P.CoordinateEqZeroOfSingleMemSpan_M10160
import P.CanonicalHeightEstimate_M54998
import P.ExistsAlgEquivOfFixedValues_M51786
import P.MatrixBoundsOfEntrywiseApprox_M29623
import P.SiegelZilberPinkHeightBound_M91952
import P.HeightBoundReduction_M84747

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.ModularLinearAlgebra
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open finite_scale_index.LT.A (B bracket_eq_ad_mul_vec_1 local_parameter not_mem_of_residue_relations local_parameter_ad_mul_vec local_parameter_mul local_parameter_one_1 bilinear_form_transform root_coordinate_mem)
open finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension (linear_map_mem_of_span mem_image_subspace_iff commutator_mem_scalar_extension aeval_eq_zero_iff_of_prime_relation)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le int_mul_vec_cast_rat integer_matrix_map_injective exists_common_denominator_pair exists_common_positive_denominator centralizes_rational_vector CompatibleLevelSystem Pair CanonicalAnticommutationRelations block_diagonal_adjoint thi_100 conjugate_period_lattice_refl)
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec map_ad_int_rat)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 root_coroot_compatibility ContainsSpecialLinear_1 intermediate_field_of_polynomial_hypotheses)
open finite_scale_index.Top.U (rat_matrix_mul_vec_scalar_extension)

variable {n m N p : ℕ} {L : IntegralLieBracket n}
section
variable {P : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, PadicComplexValuation p → Prop}
theorem eventually_ring_hom_of_prime_condition (h : eventual_valuation_property P) : EventuallyRingHom fun p v => P p v.V := h.imp fun _ a => ⟨a.1, fun p b c V d _ => a.2 p b c V d⟩
theorem eventually_ring_hom_mono_1 (h : EventuallyRingHom R) (k : ∀ p v, p.Prime → R p v → R' p v) : EventuallyRingHom R' :=
  h.imp fun _ a => ⟨a.1, fun p b c V d l => k p _ b (a.2 p b c V d l)⟩
theorem valuation_condition_and (h : EventuallyRingHom R) (k : EventuallyRingHom R') : EventuallyRingHom fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem eventually_ring_hom_forall {ι : Type} [Finite ι] {R : ι → ∀ p, PadicComplexValuation p → Prop} (h : ∀ i, EventuallyRingHom (R i)) : EventuallyRingHom fun p v => ∀ i, R i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem coprime_subgroup_coefficient_ring (h : 0 < N) : EventuallyRingHom fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem valuation_eq_one_of_coprime {v : PadicComplexValuation p} (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.valuation_nat_cast_eq_one_of_not_dvd v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem eventually_mem_of_is_algebraic {c : ℂ} (h : IsAlgebraic ℚ c) : EventuallyRingHom fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine eventually_ring_hom_mono_1 (coprime_subgroup_coefficient_ring (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuation_eq_one_of_coprime a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem finite_extension_of_finite_family {ι : Type} [Finite ι] {R : ι → ∀ p, PadicComplexValuation p → Prop} (h : ∀ i, holds_after_finite_extension (R i)) (k : EventuallyRingHom R') {Q : ∀ p, PadicComplexValuation p → Prop}
    (q : ∀ p v, p.Prime → (∀ i, R i p v) → R' p v → Q p v) : holds_after_finite_extension Q := by
  choose K f a using h
  exact ⟨⨆ i, K i, inferInstance, eventually_ring_hom_mono_1 (valuation_condition_and (eventually_ring_hom_forall a) k) fun p v b c s =>
    q p v b (fun i => c.1 i fun x t => s x (le_iSup K i t)) c.2⟩
end
theorem matrix_lift_mul_2 (A B : transform_compatible n ℚ) : intermediate_field_of_polynomial_hypotheses (A * B) = intermediate_field_of_polynomial_hypotheses A * intermediate_field_of_polynomial_hypotheses B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_map_sub (A B : transform_compatible n ℚ) : intermediate_field_of_polynomial_hypotheses (A - B) = intermediate_field_of_polynomial_hypotheses A - intermediate_field_of_polynomial_hypotheses B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem transform_single_one : intermediate_field_of_polynomial_hypotheses (1 : transform_compatible n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem one_entry_mem_subring (O : Subring ℂ) (i j : Fin n) : (1 : transform_compatible n ℂ) i j ∈ O := by by_cases q : i = j <;> simp [one_apply, q]
def weighted_integrality_condition (D : IsHypersurfacePresentation) (x : complex_coordinate_condition D.n ℂ) : Prop := ∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0
theorem eventually_exists_algebraic_model {y : complex_coordinate_condition n ℂ} (h : ad L ℂ y ^ 3 = -ad L ℂ y) {a b : ℂ} (e : a ^ 2 + b ^ 2 = 2 * b) :
    SurjectiveParabolicLieEndomorphism L (1 + a • ad L ℂ y + b • ad L ℂ y ^ 2) := fun x => by
  have g1 := coeff_eq_zero_of_independent_powers h x
  have g2 := adjoint_square_mul_eq_neg h x
  simp only [add_mulVec, one_mulVec, smul_mulVec, pow_two, pow_three, ← mulVec_mulVec, ad_add_3, ad_smul_of_comm_ring, ad_mul_vec_eq_commutator, mul_assoc] at h g1 g2 ⊢
  generalize ad L ℂ y = A at *
  generalize ad L ℂ x = X at *
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, h, g1, g2, mul_neg]
  match_scalars <;> first | ring1 | linear_combination e | linear_combination -e

theorem exists_matrix_descent (U : RootCorootAxioms n) : ∃ P : transform_compatible n ℤ, ∀ x, pairing_condition_of_abs_det_le P *ᵥ x ∈ U ∧ (x ∈ U → pairing_condition_of_abs_det_le P *ᵥ x = x) := by
  let f : complex_coordinate_condition n ℤ →ₗ[ℤ] complex_coordinate_condition n ℚ ⧸ U := U.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft (Fin n)
  have k : ∀ a, f.rangeRestrict a = 0 ↔ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U := fun a => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero U)
  have : IsAddTorsionFree (complex_coordinate_condition n ℚ ⧸ U) := .of_isTorsionFree ℚ _
  obtain ⟨s, e⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun x => ?_⟩
  obtain ⟨d, a, -, d0, q, -⟩ := exists_common_denominator_pair x x
  have d1 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← U.smul_mem_iff d1, ← U.smul_mem_iff (x := x) d1, ← fib_100.analytic_growth_of_local_bounds d0, ← mulVec_smul, ← q, ← int_mul_vec_cast_rat, ← k, ← k,
    LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  exact ⟨sub_eq_zero.2 (LinearMap.congr_fun e _).symm, fun z => by rw [z, map_zero, sub_zero]; rfl⟩

structure ComplexSubringIdeal where
  O : Subring ℂ
  I : AddSubgroup ℂ
  mul : ∀ a ∈ O, ∀ b ∈ I, a * b ∈ I
  le : ∀ a ∈ I, a ∈ O
def exists_finite_exceptional_valuation_set (O : Subring ℂ) (π : ℕ) : ComplexSubringIdeal := ⟨O, O.toAddSubgroup.map (AddMonoidHom.mulLeft (π : ℂ)),
  by rintro a u _ ⟨w, v, rfl⟩; exact ⟨a * w, O.mul_mem u v, mul_left_comm _ _ _⟩, by rintro _ ⟨w, v, rfl⟩; exact mul_mem (natCast_mem O π) v⟩
def homogeneous_relation_matrix (V : ValuationSubring ℂ) : ComplexSubringIdeal := ⟨V.toSubring, ⟨⟨⟨{a | V.valuation a < 1}, fun u v => V.valuation.map_add_lt u v⟩, by simp⟩,
  fun u => by simpa using u⟩, fun a u b v => (map_mul V.valuation a b).trans_lt
    ((mul_le_of_le_one_left' ((V.valuation_le_one_iff a).2 u)).trans_lt v), fun a u => (V.valuation_le_one_iff a).1 (le_of_lt u)⟩
def residue_factors_through_zmod (p : ℕ) : Subring ℂ where
  carrier := {a | ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * a = z}
  mul_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, z * w, by rw [Int.cast_mul, ← e, ← f]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, p ^ l * z + p ^ k * w, by push_cast; rw [← e, ← f]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨k, z, e⟩ => ⟨k, -z, by rw [Int.cast_neg, ← e, mul_neg]⟩
theorem equiv_iff_entrywise_congruent (p0 : p ≠ 0) {α β : transform_compatible n ℚ} : Eqv p N α β ↔ ∀ i j, (intermediate_field_of_polynomial_hypotheses α - intermediate_field_of_polynomial_hypotheses β) i j ∈ (exists_finite_exceptional_valuation_set (residue_factors_through_zmod p) N).I := by
  have p1 : ∀ k : ℕ, (p : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero k (Nat.cast_ne_zero.2 p0)
  refine ⟨fun ⟨k, A, e⟩ i j => ⟨A i j / p ^ k, ⟨k, _, mul_div_cancel₀ _ (p1 k)⟩, ?_⟩, fun h => ?_⟩
  · show (N : ℂ) * _ = _
    rw [← mul_div_assoc, div_eq_iff (p1 k), mul_comm _ (_ ^ k)]
    simpa using (congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)).symm
  have : ∀ i j, ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * (intermediate_field_of_polynomial_hypotheses α - intermediate_field_of_polynomial_hypotheses β) i j = N * z := fun i j =>
    let ⟨w, ⟨k, z, e⟩, f⟩ := h i j; ⟨k, z, by rw [← f, ← e]; exact mul_left_comm _ _ _⟩
  choose k z e using this
  obtain ⟨K, b⟩ := (Set.finite_range fun x : Fin n × Fin n => k x.1 x.2).bddAbove
  refine ⟨K, of fun i j => p ^ (K - k i j) * z i j, Matrix.ext fun i j => Rat.cast_injective (α := ℂ) ?_⟩
  have := congrArg ((p : ℂ) ^ (K - k i j) * ·) (e i j)
  simp only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (b ⟨(i, j), rfl⟩)] at this
  simpa [mul_assoc, mul_left_comm] using this
theorem residue_transform_mul {k : ℕ} (A : InvolutionPreservingRepresentation m n ℤ) (A' : InvolutionPreservingRepresentation n k ℤ) : not_mem_of_residue_relations (A * A') = not_mem_of_residue_relations A * not_mem_of_residue_relations A' := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem integer_matrix_image_eq_residue (A : transform_compatible n ℤ) : intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le A) = not_mem_of_residue_relations A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem deriv_mul_eventually (A : InvolutionPreservingRepresentation m n ℤ) {x : complex_coordinate_condition n ℤ} {z : ℤ} (h : ∀ i, z ∣ x i) (i) : z ∣ (A *ᵥ x) i :=
  show z ∣ ∑ j, A i j * x j from Finset.dvd_sum fun j _ => (h j).mul_left _
theorem aeval_tower_eq_eval_map {φ : InvolutionPreservingRepresentation n m ℤ} {δ : transform_compatible n ℚ} {δ₁ : transform_compatible m ℚ} (e : δ * pairing_condition_of_abs_det_le φ = pairing_condition_of_abs_det_le φ * δ₁) : intermediate_field_of_polynomial_hypotheses δ * not_mem_of_residue_relations φ = not_mem_of_residue_relations φ * intermediate_field_of_polynomial_hypotheses δ₁ := by
  rw [← show Top.U.minpoly_eq_of_monic_irreducible ℂ (pairing_condition_of_abs_det_le φ) = not_mem_of_residue_relations φ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (Top.U.map_rational_matrix_mul_1 δ _).symm.trans ((congrArg (Top.U.minpoly_eq_of_monic_irreducible ℂ) e).trans (Top.U.map_rational_matrix_mul_1 _ δ₁))
theorem rational_embedding_int_smul (k : ℤ) (a : complex_coordinate_condition n ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (k • a) = (k : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a := funext fun _ => Int.cast_mul _ _
def exists_nsmul_mem_lattice_span (W : Submodule ℤ (complex_coordinate_condition n ℤ)) : RootCorootAxioms n where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∃ a ∈ W, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = (d : ℚ) • x}
  add_mem' := by
    rintro x y ⟨d, d0, a, u, e⟩ ⟨d', d1, a', u', e'⟩
    refine ⟨d * d', mul_pos d0 d1, (d' : ℤ) • a + (d : ℤ) • a', add_mem (W.smul_mem _ u) (W.smul_mem _ u'), ?_⟩
    rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((d' : ℤ) • a + (d : ℤ) • a') = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ from funext fun _ => Int.cast_add _ _, rational_embedding_int_smul, rational_embedding_int_smul, e, e']
    push_cast; module
  zero_mem' := ⟨1, one_pos, 0, zero_mem _, by rw [fib_100.aeval_complex_zero_iff, smul_zero]⟩
  smul_mem' := by
    rintro q x ⟨d, d0, a, u, e⟩
    exact ⟨d * q.den, mul_pos d0 q.den_pos, q.num • a, W.smul_mem _ u, by
      rw [rational_embedding_int_smul, e, smul_smul, smul_smul, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, mul_comm]⟩
theorem complexify_ad_int (a : complex_coordinate_condition n ℤ) : not_mem_of_residue_relations (ad L ℤ a) = ad L ℂ (local_parameter a) := fib_100.map_ad_integral_lie_bracket L (Int.castRingHom ℂ) a
theorem local_parameter_of_coordinate (a : complex_coordinate_condition n ℤ) : LT.A.intermediate_field_of_polynomial_hypotheses (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = local_parameter a := funext fun _ => Rat.cast_intCast _
theorem coordinate_mul_vec_identity (a b : complex_coordinate_condition n ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (ad L ℤ a *ᵥ b) = ad L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b :=
  (int_mul_vec_cast_rat _ _).trans (congrArg (· *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) (fib_100.map_ad_integral_lie_bracket L (Int.castRingHom ℚ) a))

namespace ComplexSubringIdeal
variable (J : ComplexSubringIdeal) {A : InvolutionPreservingRepresentation m n ℂ} {x : complex_coordinate_condition n ℂ}
theorem mul_vec_mem_valuation_ring (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.O :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_mem (a i j) (b j)
theorem mul_vec_mem_ideal_1 (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.I) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => J.mul _ (a i j) _ (b j)
theorem mul_vec_mem_ideal (a : ∀ i j, A i j ∈ J.I) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_comm (x j) _ ▸ J.mul _ (b j) _ (a i j)
theorem matrix_entry_mem_valuation_ring (A : InvolutionPreservingRepresentation m n ℤ) (i j) : not_mem_of_residue_relations A i j ∈ J.O := intCast_mem _ _
theorem ad_entry_mem_ring (b : ∀ i, x i ∈ J.O) (i j) : ad L ℂ x i j ∈ J.O := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (b k) (intCast_mem _ _)
theorem ad_entry_mem_ideal (b : ∀ i, x i ∈ J.I) (i j) : ad L ℂ x i j ∈ J.I := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => (mul_comm _ _).subst (motive := (· ∈ J.I)) (J.mul _ (intCast_mem _ (L.c k i j)) _ (b k))
variable (hN : (N : ℂ) ∈ J.I)
include hN
theorem exists_monic_division_degree_bound {z : ℤ} (h : (N : ℤ) ∣ z) : (z : ℂ) ∈ J.I := by
  obtain ⟨w, rfl⟩ := h
  rw [mul_comm, Int.cast_mul, Int.cast_natCast]; exact J.mul _ (intCast_mem _ w) _ hN
theorem symplectic_similitude_restriction {A A' : InvolutionPreservingRepresentation m n ℤ} (h : ConjugatePeriodLattice N A A') (i j) : (not_mem_of_residue_relations A - not_mem_of_residue_relations A') i j ∈ J.I := by
  have := J.exists_monic_division_degree_bound hN (h i j); rwa [Matrix.sub_apply, Int.cast_sub] at this
theorem ad_equivariance_error_mem_ideal {u : transform_compatible n ℤ} (h : ∀ a, ConjugatePeriodLattice N (u * ad L ℤ a) (ad L ℤ (u *ᵥ a) * u)) (b : ∀ i, x i ∈ J.O) (i j) :
    (not_mem_of_residue_relations u * ad L ℂ x - ad L ℂ (not_mem_of_residue_relations u *ᵥ x) * not_mem_of_residue_relations u) i j ∈ J.I := by
  let F := LinearMap.mulLeft ℂ (not_mem_of_residue_relations u) ∘ₗ matrix_to_derivation_polynomial L ℂ - LinearMap.mulRight ℂ (not_mem_of_residue_relations u) ∘ₗ matrix_to_derivation_polynomial L ℂ ∘ₗ (not_mem_of_residue_relations u).mulVecLin
  show F x i j ∈ _
  rw [pi_eq_sum_univ' x, map_sum, Matrix.sum_apply]
  refine sum_mem fun k _ => ?_
  have := J.symplectic_similitude_restriction hN (h (Pi.single k 1)) i j
  rw [residue_transform_mul, residue_transform_mul, complexify_ad_int, complexify_ad_int, local_parameter_mul, local_parameter_one_1] at this
  rw [map_smul]
  exact J.mul _ (b k) _ this
end ComplexSubringIdeal

variable {D D₁ : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 U : RootCorootAxioms D.n}
def Num_100 (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) (W : Submodule ℤ (complex_coordinate_condition D.n ℤ)) : Prop := (∀ x ∈ W, ∀ y ∈ W, ad D.L ℤ x *ᵥ y ∈ W) ∧
  (∀ a, (∀ y ∈ D.X, centralizes_rational_vector D y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) → a ∈ W) ∧ ∀ U h x, root_coroot_compatibility c 𝔱 U → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero h ∈ 𝔱 → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ U → ad D.L ℤ h *ᵥ x ∈ W
def GeneralPosition_1 (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) (d : ℕ) : Prop := ∀ W, Num_100 c 𝔱 W → ∀ i, (d : ℤ) • (Pi.single i 1 : complex_coordinate_condition D.n ℤ) ∈ W
theorem gen (sp : fib_100.tagged_matrix_inverse_separation_condition) (b : ContainsSpecialLinear_1 D c 𝔱) : ∃ d, 0 < d ∧ GeneralPosition_1 c 𝔱 d := by
  let W₀ := sInf {W | Num_100 c 𝔱 W}
  have g : Num_100 c 𝔱 W₀ := ⟨fun x u y v => Submodule.mem_sInf.2 fun W k => k.1 x (Submodule.mem_sInf.1 u W k) y
    (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩
  have w : ∀ W, Num_100 c 𝔱 W → W₀ ≤ W := fun W k => sInf_le k
  clear_value W₀
  let U' := exists_nsmul_mem_lattice_span W₀
  have exists_integral_commutator_expansion : ∀ {d d' : ℕ} {a a' x x'}, 0 < d → 0 < d' → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = (d : ℚ) • x → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' = (d' : ℚ) • x' → ad D.L ℤ a *ᵥ a' ∈ W₀ →
      ad D.L ℚ x *ᵥ x' ∈ U' := fun d0 d1 e e' u =>
    ⟨_, mul_pos d0 d1, _, u, by rw [coordinate_mul_vec_identity, e, e', ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul, Nat.cast_mul]⟩
  obtain ⟨⟨U₀, is_integrally_closed_mv_polynomial_fin, ce, inu_100⟩, -⟩ := sp D
  have t : ⊤ ≤ U' := is_integrally_closed_mv_polynomial_fin.sup_eq_top.ge.trans (sup_le ((inu_100 c b.1.1).1.2 U' (fun x ⟨_, d0, a, u, e⟩ x' ⟨_, d1, a', u', e'⟩ =>
      exists_integral_commutator_expansion d0 d1 e e' (g.1 a u a' u')) fun w k => by
    rw [← neg_mem_iff, ← ad_sq_eq_neg b.1.1 k.2]
    refine Submodule.mem_comap.1 (b.2.2.trans (iSup₂_le (a := (derivation_residue_set U').comap (ad D.L ℝ c).mulVecLin) fun U r x u =>
      ad_mem_of_rational_generators (fun h s x s' => rational_cast_mem_real_span ?_) c b.1.2.2 x u) (LinearMap.mem_range_self _ w) :)
    obtain ⟨d, a, a', d0, e, e'⟩ := exists_common_denominator_pair h x
    exact exists_integral_commutator_expansion d0 d0 e e' (g.2.2 U a a' r (e ▸ 𝔱.smul_mem _ s) (e' ▸ U.smul_mem _ s'))) fun x u =>
      let ⟨d, a, _, d0, e, _⟩ := exists_common_denominator_pair x x; ⟨d, d0, a, g.2.1 a ((ce _).1 (e ▸ Submodule.smul_mem _ _ u)), e⟩)
  choose d d0 a u e using fun i => t (x := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1)) trivial
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => d0 i, fun W k i => ?_⟩
  obtain ⟨r, q⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [q, mul_comm, Nat.cast_mul, mul_smul, ← integer_matrix_map_injective ((e i).trans (rational_embedding_int_smul (d i) _).symm)]
  exact W.smul_mem _ (w W k (u i))

section
variable (b : ContainsSpecialLinear_1 D c 𝔱) (s : ∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U)
include b s
theorem exists_approx_of_decomposition_invariant {W : Submodule ℂ (complex_coordinate_condition D.n ℂ)} (h0 : exists_uniform_bound_of_small_sq_integral 𝔱 ≤ W) (h1 : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, x ≠ 0 →
    (∀ f : transform_compatible D.n ℂ, (∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) → ∃ r : ℂ, r • x = f *ᵥ x) → x ∈ W) : exists_uniform_bound_of_small_sq_integral U ≤ W := fun y u => by
  obtain ⟨I, _, β, χ, e, k⟩ := MinimalPolynomialReduction.exists_diagonalizing_matrix b.1 b.2.1
  refine LT.normalized_relation_descent β fun j d => (k j).elim (@h0 _) fun z => h1 _ (MinimalPolynomialReduction.exists_independent_subfamily_span_eq β (fun i f => (z i f).elim fun t g => ⟨_, _, e t, g,
    fun _ => commutator_mem_scalar_extension (fun r r' w w' => bilinear_form_transform (L := D.L) r w ▸ mem_image_subspace_iff.2 (s r r' w w')) t.2⟩) u d) (β.ne_zero j) fun f cm => ?_
  exact Submodule.mem_span_singleton.1 (LT.normalized_relation_descent β fun i q => by_contra fun o =>
    (z i fun w => o (w ▸ Submodule.mem_span_singleton_self _)).elim fun t g => g (MinimalPolynomialReduction.coefficient_eq_mul_exp β (e t) (by
      rw [bracket_eq_ad_mul_vec_1, mulVec_mulVec, ← cm _ t.2, ← mulVec_mulVec, ← bracket_eq_ad_mul_vec_1, e, mulVec_smul]) q).symm)
theorem completion_limit_of_lie_relations {f : transform_compatible D.n ℂ} (cm : ∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) (z : ∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, f *ᵥ t = 0) :
    ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, f *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral U :=
  exists_approx_of_decomposition_invariant b s (W := (exists_uniform_bound_of_small_sq_integral U).comap f.mulVecLin) (fun t u => (z t u).symm.subst (motive := (· ∈ exists_uniform_bound_of_small_sq_integral U)) (zero_mem _)) fun _ u _ h =>
    let ⟨r, e⟩ := h f cm; e.subst (motive := (· ∈ exists_uniform_bound_of_small_sq_integral U)) (Submodule.smul_mem _ r u)
variable {α : transform_compatible D.n ℚ} (h : SurjectiveParabolicLieEndomorphism D.L α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a)
include h f
omit b s in
theorem sub_one_annihilates_and_commutes_ad : ∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, (intermediate_field_of_polynomial_hypotheses α - 1) *ᵥ t = 0 ∧ (intermediate_field_of_polynomial_hypotheses α - 1) * ad D.L ℂ t = ad D.L ℂ t * (intermediate_field_of_polynomial_hypotheses α - 1) := fun t u => by
  have e : intermediate_field_of_polynomial_hypotheses α *ᵥ t = t := linear_map_mem_of_span (V := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses α).mulVecLin .id).2 (fun a o => (rat_matrix_mul_vec_scalar_extension α a).trans (congrArg _ (f a o))) u
  have : intermediate_field_of_polynomial_hypotheses α * _ = ad D.L ℂ (intermediate_field_of_polynomial_hypotheses α *ᵥ t) * intermediate_field_of_polynomial_hypotheses α := Top.U.rectangular_matrix_condition.derivation_valuation_bound_mono ℂ h t
  rw [sub_mulVec, e, one_mulVec, sub_self, sub_mul, mul_sub, this, e, one_mul, mul_one]
  exact ⟨rfl, rfl⟩
theorem valuation_specialization_of_integral_generator {x} (u : x ∈ U) : α *ᵥ x ∈ U := by
  have := add_mem (completion_limit_of_lie_relations b s (fun t u => (sub_one_annihilates_and_commutes_ad h f t u).2) (fun t u => (sub_one_annihilates_and_commutes_ad h f t u).1) _ (mem_image_subspace_iff.2 u)) (mem_image_subspace_iff.2 u)
  rw [sub_mulVec, one_mulVec, sub_add_cancel] at this
  exact mem_image_subspace_iff.1 ((rat_matrix_mul_vec_scalar_extension α x).subst (motive := (· ∈ exists_uniform_bound_of_small_sq_integral U)) this)
end

theorem orthogonal_relation_expansion {v : PadicComplexValuation p} (pp : p.Prime) (projection_eq_of_bracket_eq_zero : Nat.Coprime 3 p) (b : ContainsSpecialLinear_1 D c 𝔱) {δ : transform_compatible D.n ℚ} (t : SelfAdjointLieProjection v c 𝔱 δ) {a} (h : centralizes_rational_vector D c a) :
    intermediate_field_of_polynomial_hypotheses δ *ᵥ LT.A.intermediate_field_of_polynomial_hypotheses a = LT.A.intermediate_field_of_polynomial_hypotheses a := by
  obtain ⟨⟨j, -, hm, β, -, -, i, -⟩, f, ⟨k, A, e⟩, ty⟩ := t
  let H := aeval_eq_zero_iff_of_prime_relation (LinearMap.ker (B D.L (block_mem_lie_algebra_iff c)))
  have mem_iff_mul_vec_eq : exists_uniform_bound_of_small_sq_integral H ≤ LinearMap.ker (B D.L (block_mem_lie_algebra_iff c)) := linear_map_mem_of_span.2 fun _ u => u
  have s : ∀ t ∈ 𝔱, ∀ x ∈ H, ad D.L ℚ t *ᵥ x ∈ H := fun t u x (w : ad D.L ℂ (block_mem_lie_algebra_iff c) *ᵥ LT.A.intermediate_field_of_polynomial_hypotheses x = 0) => by
    show B D.L (block_mem_lie_algebra_iff c) (LT.A.intermediate_field_of_polynomial_hypotheses _) = 0
    rw [bilinear_form_transform, bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, exists_section_derivative_matrix, w, show ad D.L ℂ (block_mem_lie_algebra_iff c) *ᵥ LT.A.intermediate_field_of_polynomial_hypotheses t = 0 from MinimalPolynomialReduction.bilinear_form_eq_zero_on_subspace b.2.1 (root_coordinate_mem.2 b.1.2.2) (mem_image_subspace_iff.2 u), ad_zero_2,
      zero_mulVec, mulVec_zero, add_zero]
  obtain ⟨P, hP⟩ := exists_matrix_descent H
  have scaled_corrections_mem_valuation_subring : ∀ x, intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le P) *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral H := LT.A.mul_vec_mem_of_columns_mem fun j => by
    rw [← LT.A.transform_single_one]; exact (rat_matrix_mul_vec_scalar_extension (pairing_condition_of_abs_det_le P) _).symm.subst (motive := (· ∈ exists_uniform_bound_of_small_sq_integral H)) (mem_image_subspace_iff.2 (hP _).1)
  have BinaryPolynomial_1 : ∀ x ∈ exists_uniform_bound_of_small_sq_integral H, intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le P) *ᵥ x = x := linear_map_mem_of_span (V := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le P)).mulVecLin .id).2 fun a o =>
    (rat_matrix_mul_vec_scalar_extension _ a).trans (congrArg _ ((hP a).2 o))
  have q : ∀ x, intermediate_field_of_polynomial_hypotheses ((3 : ℚ)⁻¹ • ((δ - 1) * pairing_condition_of_abs_det_le P)) *ᵥ x = (3 : ℂ)⁻¹ • ((intermediate_field_of_polynomial_hypotheses δ - 1) *ᵥ intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le P) *ᵥ x) := fun x => by
    rw [mulVec_mulVec, ← smul_mulVec, ← transform_single_one, ← matrix_map_sub, ← matrix_lift_mul_2]
    exact congrArg (· *ᵥ x) (Matrix.ext fun i j => by simp)
  have F := sub_one_annihilates_and_commutes_ad hm.1 f
  have z := @MinimalPolynomialReduction.small D ((3 : ℚ)⁻¹ • ((δ - 1) * pairing_condition_of_abs_det_le P)) p (SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1) v pp k (A * P) (by
    rw [smul_comm, ← smul_mul_assoc, e, smul_mul_assoc, smul_smul]; simpa using coordinate_map_mul_vec A P) fun r ⟨x, x0, w⟩ => by
    obtain rfl | tendsto_inv_pow_at_top_zero := eq_or_ne r 0
    · simp
    rw [q] at w
    have u : x ∈ exists_uniform_bound_of_small_sq_integral H := (Submodule.smul_mem_iff _ tendsto_inv_pow_at_top_zero).1 (w ▸ Submodule.smul_mem _ _
      (completion_limit_of_lie_relations b s (fun t u => (F t u).2) (fun t u => (F t u).1) _ (scaled_corrections_mem_valuation_subring x)))
    rw [BinaryPolynomial_1 x u, inv_smul_eq_iff₀ three_ne_zero, sub_mulVec, one_mulVec, sub_eq_iff_eq_add, smul_smul] at w
    replace w : intermediate_field_of_polynomial_hypotheses δ *ᵥ x = (3 * r + 1) • x := by rw [w, add_smul, one_smul]
    have n1 := MinimalPolynomialReduction.exists_adjoin_coeffs_of_valuation_cover (s := 0) b.1.1 hm.1 i x0 w ((mem_iff_mul_vec_eq u).trans (zero_smul _ _).symm)
    have power_growth_estimate_of_le_pow := ty x 0 _ x0 (by rw [ad_smul_of_comm_ring, smul_mulVec, show ad D.L ℂ (block_mem_lie_algebra_iff c) *ᵥ x = 0 from mem_iff_mul_vec_eq u]; simp) w
    have polynomial_bound_by_sixth_power := norm_sub_le (3 * r + 1) 1
    rw [add_sub_cancel_right, n1, norm_mul, norm_one, Complex.norm_ofNat] at polynomial_bound_by_sixth_power
    have eight_mul_sq_le_add_three_cube := (v.V.valuation_le_one_iff _).2 (sub_mem ((v.V.valuation_le_one_iff _).1 (power_growth_estimate_of_le_pow.trans (zpow_zero _)).le) (one_mem _))
    rw [add_sub_cancel_right, map_mul, show v.V.valuation 3 = 1 from valuation_eq_one_of_coprime pp projection_eq_of_bracket_eq_zero, one_mul] at eight_mul_sq_le_add_three_cube
    exact ⟨(v.V.valuation_le_one_iff _).1 eight_mul_sq_le_add_three_cube, by linarith⟩
  have := exists_approx_of_decomposition_invariant b s (W := LinearMap.ker (intermediate_field_of_polynomial_hypotheses δ - 1).mulVecLin) (fun t u => (F t u).1) (fun x u x0 k => by
    obtain ⟨r, w⟩ := k _ fun t u => (F t u).2
    have := z (b := 3⁻¹ * r) ⟨x, x0, by rw [q, BinaryPolynomial_1 x u, ← w, smul_smul]⟩
    exact w.symm.trans (by rw [(mul_eq_zero.1 this).resolve_left (by norm_num), zero_smul]))
      (mem_image_subspace_iff (u := a).2 ((LT.A.coordinates_ad_mul_vec c (cartier_operator_of_perfect_field a)).symm.trans ((congrArg block_mem_lie_algebra_iff h).trans (funext fun _ => Complex.ofReal_zero))))
  rwa [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at this

def ind_102 (D : IsHypersurfacePresentation) (E : transform_compatible D.n ℂ) : Prop := E * E = E ∧ ∀ x, E * ad D.L ℂ x = ad D.L ℂ (E *ᵥ x) ∧ ad D.L ℂ x * E = ad D.L ℂ (E *ᵥ x)
theorem proj_comp_smul_add (D : IsHypersurfacePresentation) : ∃ E, ind_102 D E ∧ (∀ x, weighted_integrality_condition D x ↔ E *ᵥ x = x) ∧ EventuallyRingHom fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, contract_wedge, al, -⟩ := analytic_matrix_data.MatrixNorms.f670928 analytic_matrix_data.PolynomialShifts.mab_100 D
  obtain ⟨sq, complex_linear_part_basis, -⟩ := analytic_matrix_data.MatrixNorms.real_matrix_estimate_1 D e contract_wedge
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have aeval_tower_eq_eval_map : ∀ y, r e *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (e *ᵥ y) := fun y => (complexify_mul_vec_1 e y).symm
  replace complex_linear_part_basis : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := complex_linear_part_basis
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, ad_sub_1, (complex_linear_part_basis x).1, (complex_linear_part_basis x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    eventually_ring_hom_mono_1 (eventually_ring_hom_forall fun i => eventually_ring_hom_forall fun j => eventually_mem_of_is_algebraic ((al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))) fun p v _ h i j =>
      sub_mem (one_entry_mem_subring v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => eq_zero_of_ad_eq_zero D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, ← contract_wedge.1 y t, ← aeval_tower_eq_eval_map, ← (complex_linear_part_basis _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (complex_linear_part_basis x).2, ← mulVec_mulVec, show (Pi.single i 1 : complex_coordinate_condition D.n ℂ) = block_mem_lie_algebra_iff (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [block_mem_lie_algebra_iff, q], aeval_tower_eq_eval_map, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 (h y t))) (contract_wedge.2 _).1

theorem exists_quartic_duplication_matrix (J : ComplexSubringIdeal) (b : ContainsSpecialLinear_1 D c 𝔱) {d : ℕ} (G : GeneralPosition_1 c 𝔱 d) {u : transform_compatible D.n ℤ} (hN : (N : ℂ) ∈ J.I)
    (wf : ∀ a, ConjugatePeriodLattice N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧ ((∀ y ∈ D.X, centralizes_rational_vector D y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i))
    {g E : transform_compatible D.n ℂ} (hg : SurjectiveParabolicLieEndomorphism D.L g) (ce : ind_102 D E) (sum_range_double_even_odd : ∀ i j, E i j ∈ J.O)
    (fx : ∀ a, (∀ y ∈ D.X, centralizes_rational_vector D y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) → E *ᵥ local_parameter a = local_parameter a ∧ g *ᵥ local_parameter a = local_parameter a)
    (affine_lie_morphism_of_torsion_fixed : ∀ U, root_coroot_compatibility c 𝔱 U → ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, (∀ i, x i ∈ J.O) → E *ᵥ x = x → ∀ i, ((g - not_mem_of_residue_relations u) *ᵥ x) i ∈ J.I) (i j) :
    d * ((g - not_mem_of_residue_relations u) * E) i j ∈ J.I := by
  let W : Submodule ℤ (complex_coordinate_condition D.n ℤ) := (Submodule.pi .univ fun _ => AddSubgroup.toIntSubmodule J.I).comap
    (((g - not_mem_of_residue_relations u) * E).mulVecLin.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℂ).compLeft _)
  have w : ∀ a, a ∈ W ↔ ∀ i, ((g - not_mem_of_residue_relations u) *ᵥ E *ᵥ local_parameter a) i ∈ J.I := fun a => by
    rw [mulVec_mulVec]; exact ⟨fun h i => h i trivial, fun h i _ => h i⟩
  have o : ∀ a i, (E *ᵥ local_parameter a) i ∈ J.O := fun a => J.mul_vec_mem_valuation_ring sum_range_double_even_odd fun _ => intCast_mem _ _
  have hE : SurjectiveParabolicLieEndomorphism D.L E := fun x => by rw [← (ce.2 x).2, mul_assoc, ce.1, (ce.2 x).1, (ce.2 x).2]
  have := (w _).1 (G W ⟨fun x r y s => (w _).2 fun i => ?_, fun a r => (w _).2 fun i => ?_, fun U h x r s t => (w _).2
    (affine_lie_morphism_of_torsion_fixed U r _ ?_ (o _) (by rw [mulVec_mulVec, ce.1]))⟩ j) i
  · rwa [show local_parameter ((d : ℤ) • Pi.single j 1) = (d : ℂ) • local_parameter (Pi.single j 1) from funext fun _ => by simp [local_parameter], local_parameter_one_1, mulVec_mulVec,
      mulVec_smul, mulVec_single_one] at this
  · rw [w] at r s
    have h_loc_3758 := o x
    have h_mem_2506 := o y
    rw [local_parameter_ad_mul_vec, bracket_eq_ad_mul_vec_1, hE.exists_integral_commutator_expansion]
    generalize E *ᵥ local_parameter x = X at *
    generalize E *ᵥ local_parameter y = Y at *
    have gy : ∀ i, (g *ᵥ Y) i ∈ J.O := fun i => by
      simpa [sub_mulVec] using add_mem (J.le _ (s i)) (J.mul_vec_mem_valuation_ring (J.matrix_entry_mem_valuation_ring u) h_mem_2506 i)
    rw [show (g - not_mem_of_residue_relations u) *ᵥ ad D.L ℂ X *ᵥ Y = ad D.L ℂ ((g - not_mem_of_residue_relations u) *ᵥ X) *ᵥ g *ᵥ Y + ad D.L ℂ (not_mem_of_residue_relations u *ᵥ X) *ᵥ (g - not_mem_of_residue_relations u) *ᵥ Y -
      (not_mem_of_residue_relations u * ad D.L ℂ X - ad D.L ℂ (not_mem_of_residue_relations u *ᵥ X) * not_mem_of_residue_relations u) *ᵥ Y by
        simp only [sub_mulVec, hg.exists_integral_commutator_expansion, ad_sub_1, mulVec_sub, ← mulVec_mulVec]; abel]
    exact sub_mem (add_mem (J.mul_vec_mem_ideal (J.ad_entry_mem_ideal r) gy i) (J.mul_vec_mem_ideal_1 (J.ad_entry_mem_ring (J.mul_vec_mem_valuation_ring (J.matrix_entry_mem_valuation_ring u) h_loc_3758)) s i)) (J.mul_vec_mem_ideal (J.ad_equivariance_error_mem_ideal hN (fun a => (wf a).1) h_loc_3758) h_mem_2506 i)
  · rw [(fx a r).1, sub_mulVec, (fx a r).2, ← local_parameter_mul]
    simpa [local_parameter] using neg_mem (J.exists_monic_division_degree_bound hN ((wf a).2 r i))
  · have k := local_parameter_of_coordinate h ▸ mem_image_subspace_iff.2 s
    rw [local_parameter_ad_mul_vec, bracket_eq_ad_mul_vec_1, mulVec_mulVec]
    exact completion_limit_of_lie_relations b r.2.1 (fun t q => by
      have := (ad_mul_vec_eq_commutator (L := D.L) (local_parameter h) t).symm
      rw [show ad D.L ℂ (local_parameter h) *ᵥ t = 0 from MinimalPolynomialReduction.bilinear_form_eq_zero_on_subspace b.2.1 k q, ad_zero_2, sub_eq_zero] at this
      rw [mul_assoc, this, ← mul_assoc, (ce.2 t).1, ← (ce.2 t).2, mul_assoc]) (fun t q => by
      rw [← mulVec_mulVec, show ad D.L ℂ (local_parameter h) *ᵥ t = 0 from MinimalPolynomialReduction.bilinear_form_eq_zero_on_subspace b.2.1 k q, mulVec_zero]) _ (local_parameter_of_coordinate x ▸ mem_image_subspace_iff.2 t)

theorem commute_local_parameter_pow (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (matrix_reduction_of_auxiliary_bounds : fib_100.differential_continuity_condition_35) {T₁ : CompatibleLevelSystem D₁} {T : CompatibleLevelSystem D} (p : Pair T₁ T) {U : RootCorootAxioms D₁.n} {α : InvolutionPreservingRepresentation D.n D₁.n ℚ} {y₁ y σ u u₁}
    (partial_derivative_relations : CanonicalAnticommutationRelations D₁ D U α y₁ y) (m₁ : T₁.GaloisLevelCompatibility σ y₁ y₁ u₁) (m : T.GaloisLevelCompatibility σ y y u) (hN : 0 < N) {a A} (h : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U) (q : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A = α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) :
    ∃ b A', prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ U ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A' = α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∧ (∀ i, (N : ℤ) ∣ (u₁ N *ᵥ a - b) i) ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i := by
  obtain ⟨E, e, P, valuation_bound_polynomial_eval, matrix_family_bilinear_form, co⟩ := p
  obtain ⟨G, transfer_invariant_valuation_predicate⟩ := (fib_100.BoundedMatrixComparison.canonical_height_estimate D₁ D E e valuation_bound_polynomial_eval).1 U α
  obtain ⟨b, evr_100, blm_100⟩ := fib_100.descends_to_subfield.prefix_permutation_of_compatibility fib_100.map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi fib_100.local_matrix_mul_vec_mem fib_100.k matrix_reduction_of_auxiliary_bounds co ((matrix_family_bilinear_form σ _ _ fun N => block_diagonal_adjoint e (u₁ N) (u N)).2
    ⟨_, _, _, _, _, _, m₁, m, rfl, rfl, fun _ _ => conjugate_period_lattice_refl⟩) ((((fib_100.BoundedMatrixComparison.canonical_height_estimate D₁ D E e valuation_bound_polynomial_eval).2.2 _ _ G transfer_invariant_valuation_predicate).2.2 _ _).2 partial_derivative_relations) N hN (thi_100 e a A)
    ((transfer_invariant_valuation_predicate _).2 ⟨prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a, h, by rw [← q]; exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [thi_100, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]⟩)
  obtain ⟨x, nilpotent_ad_exp, hx⟩ := (transfer_invariant_valuation_predicate _).1 evr_100
  obtain rfl : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [thi_100])
  exact ⟨_, fun i => b (e (.inr i)), nilpotent_ad_exp, funext fun i => (congrFun hx _).trans (by simp [thi_100]),
    fun i => by simpa [fib_100.block_diagonal_adjoint, thi_100, mulVec, dotProduct, ← e.sum_comp] using blm_100 (e (.inl i)),
    fun i => by simpa [fib_100.block_diagonal_adjoint, thi_100, mulVec, dotProduct, ← e.sum_comp] using blm_100 (e (.inr i))⟩
theorem ad_intertwines_trace_ratio {α : InvolutionPreservingRepresentation D.n D₁.n ℚ} {z} (l : Top.AffineLieMorphism D₁ D α z) (y) : ad D.L ℝ (exists_positive_trace_ratio α *ᵥ y + z) * exists_positive_trace_ratio α = exists_positive_trace_ratio α * ad D₁.L ℝ y := by
  rw [ad_add_3, Matrix.add_mul, l.exists_common_valuation_denominator.1, add_zero]; exact (Top.U.rectangular_matrix_condition.derivation_valuation_bound_mono ℝ l.lie y).symm
theorem anticommutation_of_bounded {α : InvolutionPreservingRepresentation D.n D₁.n ℚ} {z y} {U : RootCorootAxioms D₁.n} (l : Top.AffineLieMorphism D₁ D α z) (t : D₁.ultrafilter_bounded U y) : CanonicalAnticommutationRelations D₁ D U α y (exists_positive_trace_ratio α *ᵥ y + z) :=
  ⟨t, l.mem y t.1.1, fun x _ => ⟨fun x' _ => by rw [mulVec_mulVec, l.lie, mulVec_mulVec],
    by rw [← lifted_matrix_mul_vec, mulVec_mulVec, ad_intertwines_trace_ratio l, mulVec_mulVec]⟩⟩

end finite_scale_index.ValuationLinearAlgebra.ModularLinearAlgebra

import P.ExistsGeometricBoundOfGenerators_M57893
import P.ExpMulExpNeg_M62028
import P.CommonFormallyEtaleHypersurfaceChart_M43593

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.Top.U
open Matrix Module finite_scale_index.L NormedSpace
variable {n m k : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {L'' : IntegralLieBracket k}

theorem exists_integral_lie_bracket_model {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] V)
    (a : ∀ x y, B x y = -B y x) (j : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z) :
    ∃ (L : IntegralLieBracket (finrank ℚ V)) (e : V ≃ₗ[ℚ] complex_coordinate_condition (finrank ℚ V) ℚ), ∀ x y, e (B x y) = ad L ℚ (e x) *ᵥ e y := by
  let b₀ := finBasis ℚ V
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin (finrank ℚ V) × Fin (finrank ℚ V) × Fin (finrank ℚ V) => b₀.repr (B (b₀ p.1) (b₀ p.2.2)) p.2.1)
  have d0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hd)
  choose c hc using h
  let b := b₀.isUnitSMul fun _ => d0.isUnit
  have hb : ∀ i, b i = (d : ℚ) • b₀ i := fun i => b₀.isUnitSMul_apply _ i
  let Φ : V →ₗ[ℚ] transform_compatible (finrank ℚ V) ℚ := (LinearMap.toMatrix b b).toLinearMap ∘ₗ B
  have wed_100 : ∀ x y, Φ x *ᵥ b.equivFun y = b.equivFun (B x y) := fun x y => LinearMap.toMatrix_mulVec_repr b b (B x) y
  have e : ∀ i j, B (b i) (b j) = ∑ k, (c (i, k, j) : ℚ) • b k := fun i j => by
    have : ∀ k, (c (i, k, j) : ℚ) = d * b₀.repr (B (b₀ i) (b₀ j)) k := fun k => (hc (i, k, j)).trans (zsmul_eq_mul _ _)
    simp only [hb, this, map_smul, LinearMap.smul_apply]
    conv_lhs => rw [← b₀.sum_repr (B (b₀ i) (b₀ j))]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have r : ∀ i j k, (c (i, k, j) : ℚ) = b.repr (B (b i) (b j)) k := fun i j k => by rw [e, b.repr_sum_self]
  have p : ∀ i, (of fun k j => c (i, k, j)).map (Int.cast : ℤ → ℚ) = Φ (b i) := fun i => Matrix.ext fun k j =>
    (r i j k).trans (LinearMap.toMatrix_apply b b (B (b i)) k j).symm
  refine ⟨⟨fun i => of fun k j => c (i, k, j), fun i j k => Int.cast_injective (α := ℚ) ?_, fun i i' => ?_⟩, b.equivFun,
    fun x y => ?_⟩
  · simp only [of_apply, Int.cast_neg, r]
    rw [a]; simp
  · refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    let F := (Int.castRingHom ℚ).mapMatrix (m := Fin (finrank ℚ V))
    have p' : ∀ i, F (of fun k j => c (i, k, j)) = Φ (b i) := p
    change F _ = F _
    simp only [map_sub, map_mul, map_sum, map_zsmul, p', of_apply, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [← map_smul]
    rw [← map_sum, ← e]
    refine ext_of_mulVec_single fun l => ?_
    obtain ⟨z, hz⟩ := b.equivFun.surjective (Pi.single l 1)
    rw [← hz, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, wed_100, wed_100, wed_100, wed_100, wed_100, ← map_sub, j]
  · rw [← wed_100, ad]
    simp only [p, ← map_smul]
    rw [← map_sum, b.sum_equivFun]

theorem exists_kernel_vector_or_bounded_multiplier : filtration_even_theta_condition := fun 𝔤 _ _ _ =>
  ⟨_, exists_integral_lie_bracket_model (LinearMap.mk₂ ℚ (fun x y : 𝔤 => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul) (fun x y => (lie_skew x y).symm)
    fun x y z => (lie_lie x y z).symm⟩

section
variable (R : Type) [Field R] [CharZero R]
def minpoly_eq_of_monic_irreducible {a b : Type} (α : Matrix a b ℚ) : Matrix a b R := α.map (Rat.cast : ℚ → R)
def exists_homogeneous_polynomial_over_algebra (x : complex_coordinate_condition n ℚ) : complex_coordinate_condition n R := fun i => x i
variable {R}
theorem map_rational_matrix_mul_1 (α : Matrix (Fin k) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) : minpoly_eq_of_monic_irreducible R (α * β) = minpoly_eq_of_monic_irreducible R α * minpoly_eq_of_monic_irreducible R β :=
  Matrix.map_mul (f := Rat.castHom R)
theorem matrix_invariant_one : minpoly_eq_of_monic_irreducible R (1 : transform_compatible n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_lift_zero : minpoly_eq_of_monic_irreducible R (0 : Matrix (Fin m) (Fin n) ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem polynomial_map_sum {ι : Type} [Fintype ι] (f : ι → Matrix (Fin m) (Fin n) ℚ) : minpoly_eq_of_monic_irreducible R (∑ i, f i) = ∑ i, minpoly_eq_of_monic_irreducible R (f i) :=
  Matrix.ext fun a b => by simp [minpoly_eq_of_monic_irreducible, Matrix.sum_apply]
theorem rat_matrix_mul_vec_scalar_extension (α : Matrix (Fin m) (Fin n) ℚ) (x : complex_coordinate_condition n ℚ) : minpoly_eq_of_monic_irreducible R α *ᵥ exists_homogeneous_polynomial_over_algebra R x = exists_homogeneous_polynomial_over_algebra R (α *ᵥ x) :=
  funext fun i => by simp [minpoly_eq_of_monic_irreducible, exists_homogeneous_polynomial_over_algebra, mulVec, dotProduct]
theorem ad_base_change_1 (x : complex_coordinate_condition n ℚ) : ad L R (exists_homogeneous_polynomial_over_algebra R x) = minpoly_eq_of_monic_irreducible R (ad L ℚ x) := Matrix.ext fun i j => by simp [ad, minpoly_eq_of_monic_irreducible, exists_homogeneous_polynomial_over_algebra, Matrix.sum_apply]
theorem gen {a b c : ℕ} {A : Matrix (Fin a) (Fin n) ℚ} {B : Matrix (Fin n) (Fin b) ℚ} {S : Matrix (Fin n) (Fin c) ℚ}
    {A' : Matrix (Fin a) (Fin m) ℚ} {B' : Matrix (Fin m) (Fin b) ℚ} {S' : Matrix (Fin m) (Fin c) ℚ}
    (h : ∀ x, A * ad L ℚ (S *ᵥ x) * B = A' * ad L' ℚ (S' *ᵥ x) * B') (y : complex_coordinate_condition c R) :
    minpoly_eq_of_monic_irreducible R A * ad L R (minpoly_eq_of_monic_irreducible R S *ᵥ y) * minpoly_eq_of_monic_irreducible R B = minpoly_eq_of_monic_irreducible R A' * ad L' R (minpoly_eq_of_monic_irreducible R S' *ᵥ y) * minpoly_eq_of_monic_irreducible R B' := by
  induction ((mem_rat_span_iff_forall_linear (U := ⊤)).2 fun _ => trivial : y ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    have := congrArg (minpoly_eq_of_monic_irreducible R) (h x)
    simp only [map_rational_matrix_mul_1, ← ad_base_change_1, ← rat_matrix_mul_vec_scalar_extension] at this
    exact this
  | zero => simp [ad_zero_2]
  | add x z _ _ a b => simp only [mulVec_add, ad_add_3, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => simp only [mulVec_smul, ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, a]

variable (L L') in
def rectangular_matrix_condition {R : Type} [CommRing R] (α : Matrix (Fin m) (Fin n) R) : Prop := ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α
variable (R) in
theorem rectangular_matrix_condition.derivation_valuation_bound_mono {α : Matrix (Fin m) (Fin n) ℚ} (h : rectangular_matrix_condition L L' α) : rectangular_matrix_condition L L' (minpoly_eq_of_monic_irreducible R α) := fun y => by
  simpa only [matrix_invariant_one, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
    gen (R := R) (L := L) (L' := L') (A := α) (S := 1) (B := 1) (A' := 1) (S' := α) (B' := α) (fun x => by simpa using h x) y
omit [CharZero R] in
theorem rectangular_matrix_condition.exists_integral_commutator_expansion {α : Matrix (Fin m) (Fin n) R} (h : rectangular_matrix_condition L L' α) (x y) : α *ᵥ ad L R x *ᵥ y = ad L' R (α *ᵥ x) *ᵥ α *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
omit [CharZero R] in
theorem rectangular_matrix_condition.mul {α : Matrix (Fin m) (Fin n) R} {β : Matrix (Fin k) (Fin m) R} (h : rectangular_matrix_condition L L' α) (h' : rectangular_matrix_condition L' L'' β) :
    rectangular_matrix_condition L L'' (β * α) := fun x => by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc, mulVec_mulVec]

variable (L L') in
structure WeightedIrreducibilityBounds {R : Type} [CommRing R] (ι : Matrix (Fin n) (Fin m) R) (π : Matrix (Fin m) (Fin n) R) : Prop where
  one : π * ι = 1
  inc : ∀ a, ad L R (ι *ᵥ a) = ι * ad L' R a * π
  proj_comp_smul_add : rectangular_matrix_condition L L' π
variable (R) in
theorem WeightedIrreducibilityBounds.derivation_valuation_bound_mono {ι : Matrix (Fin n) (Fin m) ℚ} {π} (h : WeightedIrreducibilityBounds L L' ι π) : WeightedIrreducibilityBounds L L' (minpoly_eq_of_monic_irreducible R ι) (minpoly_eq_of_monic_irreducible R π) :=
  ⟨by rw [← map_rational_matrix_mul_1, h.one, matrix_invariant_one], fun y => by
    simpa only [matrix_invariant_one, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
      gen (R := R) (L := L) (L' := L') (A := 1) (S := ι) (B := 1) (A' := ι) (S' := 1) (B' := π) (fun x => by simpa using h.inc x) y,
    h.proj_comp_smul_add.derivation_valuation_bound_mono R⟩
end

namespace WeightedIrreducibilityBounds
variable {R : Type} [Field R] {ι : Matrix (Fin n) (Fin m) R} {π : Matrix (Fin m) (Fin n) R} (h : WeightedIrreducibilityBounds L L' ι π)
include h
theorem wei_100 (a) : π *ᵥ ι *ᵥ a = a := by rw [mulVec_mulVec, h.one, one_mulVec]
theorem lie_hom_of_commutator : rectangular_matrix_condition L' L ι := fun a => by rw [h.inc, Matrix.mul_assoc, h.one, Matrix.mul_one]
theorem definable_formula_forall_of_reindex (x) : ad L R x * ι = ι * ad L' R (π *ᵥ x) := ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, ad_mul_vec_eq_neg_swap, h.inc, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap, mulVec_neg, neg_neg, mulVec_mulVec]
theorem derivation_bound_of_galois : ιᵀ * scaled_mul_mem_filtration L R = scaled_mul_mem_filtration L' R * π := by
  have : ∀ u v, u ⬝ᵥ (ιᵀ * scaled_mul_mem_filtration L R) *ᵥ v = u ⬝ᵥ (scaled_mul_mem_filtration L' R * π) *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, h.inc, Matrix.mul_assoc,
      h.proj_comp_smul_add, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.one, Matrix.one_mul]
  exact Matrix.ext fun i j => by simpa using this (Pi.single i 1) (Pi.single j 1)
theorem exists_uniform_valuation_bound_of_is_algebraic (x) (s : ℕ) : π * ad L R x ^ s = ad L' R (π *ᵥ x) ^ s * π := by
  induction s with
  | zero => simp
  | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h.proj_comp_smul_add, pow_succ, Matrix.mul_assoc]
theorem finite_type_of_open_fiber_point (x) : ιᵀ * -(scaled_mul_mem_filtration L R * affine_map_intertwines L x) = -(scaled_mul_mem_filtration L' R * affine_map_intertwines L' (π *ᵥ x)) * π := by
  rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h.derivation_bound_of_galois, Matrix.mul_assoc, Matrix.mul_assoc, affine_map_intertwines, affine_map_intertwines, Matrix.mul_add π,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h.exists_uniform_valuation_bound_of_is_algebraic, Matrix.mul_one, Matrix.one_mul]
end WeightedIrreducibilityBounds

theorem WeightedIrreducibilityBounds.field_range_le_of_ratios_generate {ι : Matrix (Fin n) (Fin m) ℝ} {π} (h : WeightedIrreducibilityBounds L L' ι π) {y : complex_coordinate_condition n ℝ} (a : y ∈ homogeneous_system_of_integral_extension L) : π *ᵥ y ∈ homogeneous_system_of_integral_extension L' := by
  refine ⟨?_, ?_⟩
  · have := congrArg (· * ι) (h.exists_uniform_valuation_bound_of_is_algebraic y 3)
    simp only [a.1, Matrix.mul_neg, h.proj_comp_smul_add y, Matrix.neg_mul, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
    exact this.symm
  · have := a.2.conjTranspose_mul_mul_same (B := ι) (Function.LeftInverse.injective h.wei_100)
    change (ιᵀ * -(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y) * ι).PosDef at this
    rwa [h.finite_type_of_open_fiber_point, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
theorem coordinate_bound_of_resolution {κ : Type} [Fintype κ] {m : κ → ℕ} {L' : ∀ j, IntegralLieBracket (m j)} {ι : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ}
    {π : ∀ j, Matrix (Fin (m j)) (Fin n) ℝ} (h : ∀ j, WeightedIrreducibilityBounds L (L' j) (ι j) (π j)) (e : ∑ j, ι j * π j = 1) {y : complex_coordinate_condition n ℝ}
    (a : ∀ j, π j *ᵥ y ∈ homogeneous_system_of_integral_extension (L' j)) : y ∈ homogeneous_system_of_integral_extension L := by
  refine ⟨?_, ?_⟩
  · rw [← one_mul (_ ^ 3), ← one_mul (-ad L ℝ y), ← e, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc, (h j).exists_uniform_valuation_bound_of_is_algebraic, (a j).1, Matrix.mul_assoc, Matrix.mul_neg (π j), (h j).proj_comp_smul_add, Matrix.neg_mul]
  · have q : -(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y) = ∑ j, (π j)ᴴ * -(scaled_mul_mem_filtration (L' j) ℝ * affine_map_intertwines (L' j) (π j *ᵥ y)) * π j := by
      rw [← one_mul (-(scaled_mul_mem_filtration L ℝ * _)), ← transpose_one, ← e, transpose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [transpose_mul, Matrix.mul_assoc, (h j).finite_type_of_open_fiber_point, Matrix.mul_assoc]; rfl
    change (-(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y)).PosDef
    have s := fun j => (a j).2.posSemidef.conjTranspose_mul_mul_same (π j)
    rw [q, posDef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_sum _ fun j _ => s j).1, fun v v0 => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, π j *ᵥ v ≠ 0 := not_forall.1 fun z => v0 (by
      rw [← one_mulVec v, ← e, sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => by rw [← mulVec_mulVec, z, mulVec_zero])
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s i).dotProduct_mulVec_nonneg v) ⟨j, Finset.mem_univ j, ?_⟩
    have := (a j).2.dotProduct_mulVec_pos hj
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this

theorem maps_to_substitution_relations {α : Matrix (Fin m) (Fin n) ℝ} (h : ∀ y ∈ homogeneous_system_of_integral_extension L, α *ᵥ y ∈ homogeneous_system_of_integral_extension L') {J y : complex_coordinate_condition n ℝ} (b : y ∈ prime_quotient_substitution_relations L J) :
    α *ᵥ y ∈ prime_quotient_substitution_relations L' (α *ᵥ J) :=
  (isPreconnected_connectedComponentIn.image α.mulVec (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
    ⟨J, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩), rfl⟩
    (by rintro _ ⟨u, hu, rfl⟩; exact h u (connectedComponentIn_subset _ _ hu)) ⟨y, b, rfl⟩

open scoped Matrix.Norms.Operator in
theorem intertwine_exp {φ : Matrix (Fin m) (Fin n) ℝ} {A : transform_compatible n ℝ} {B : transform_compatible m ℝ} (h : φ * A = B * φ) : φ * exp A = exp B * φ := by
  have p : ∀ s : ℕ, φ * A ^ s = B ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map (Matrix.addMonoidHomMulLeft φ) (continuous_const.matrix_mul continuous_id)
  have b := (exp_series_hasSum_exp' (𝕂 := ℝ) B).map (Matrix.addMonoidHomMulRight φ) (continuous_id.matrix_mul continuous_const)
  refine a.unique (b.congr_fun ?_)
  intro s
  simp [p]
theorem rectangular_matrix_condition.mollify_support_and_fderiv (hc : Lie.bounded_convex_lie_chart_laws) {α : Matrix (Fin m) (Fin n) ℝ} (h : rectangular_matrix_condition L L' α) {J y : complex_coordinate_condition n ℝ} (a : α *ᵥ J ∈ homogeneous_system_of_integral_extension L') (b : y ∈ prime_quotient_substitution_relations L J) :
    α *ᵥ y ∈ prime_quotient_substitution_relations L' (α *ᵥ J) := by
  obtain ⟨Y, -, -, rfl⟩ := (hc n L J (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩)).2.2.2.2.2.1 y b
  rw [mulVec_mulVec, intertwine_exp (h Y), ← mulVec_mulVec]
  exact exp_ad_mem _ (mem_connectedComponentIn a)
end finite_scale_index.Top.U

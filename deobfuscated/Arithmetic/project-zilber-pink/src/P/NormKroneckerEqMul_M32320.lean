import P.AdjointRelationOfTraceSqEq_M42061
import P.MemOfCoordinateExtension_M39962
import P.DotProductReflection_M48663

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.X
open Matrix LieAlgebra LieModule finite_scale_index.Lie finite_scale_index.LT Finset
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {𝔤 𝔲 V ι I : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔲] [LieAlgebra ℂ 𝔲] [AddCommGroup V] [Module ℂ V]
  [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V] [Fintype ι] [DecidableEq ι] [Fintype I] {H : LieSubalgebra ℂ 𝔤} {b : Basis ι H}
  {B : Module.Basis I ℂ V} {w : I → ι → ℤ} {o j : I} {p p' q m m' : ι → ℤ} {u : V} {c d : ℂ} {δ : ℤ} {n : ℚ} {M : Matrix ι ι ℤ}
  {N : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ} {𝔥 : LieSubalgebra ℂ 𝔲} {𝓜 : Set 𝔲} {f : 𝔲 →ₗ⁅ℂ⁆ 𝔤} {x μ : H} {y : 𝔤}

theorem theta_coordinate_injection_bound (h : PositiveDefiniteLatticeData M N) (a : WeightReflectionOrbit M p m) : m ⬝ᵥ M *ᵥ m = 2 * m ⬝ᵥ p := by
  have k : N (p - m ᵥ* M) (p - m ᵥ* M) = N p p := by
    induction a with
    | z => simp
    | s m i _ ih => rw [h.row_update_residual, ← ih, ← h.exists_root_reflection_matrix (p := p - m ᵥ* M) (h.eval_product_coeff_relation i), single_dotProduct, one_mul, h.row]
  simp only [h.homogeneous_eval_ne_zero_and_place, map_sub, LinearMap.sub_apply, h.definable_coordinate_bounds, h.pairing_mul_vec_eq_dot m p] at k
  exact_mod_cast (by linarith : ((m ⬝ᵥ M *ᵥ m : ℤ) : ℚ) = 2 * (m ⬝ᵥ p : ℤ))
theorem norm_kronecker_eq_mul (h : PositiveDefiniteLatticeData M N) (e : N p' p' = δ ^ 2 * n) (z : δ ≠ 0) (a : m ⬝ᵥ p' = δ * m ⬝ᵥ p) :
    4 * (m ⬝ᵥ p : ℤ) ≤ (m ⬝ᵥ M *ᵥ m : ℤ) + 4 * n ∧ ((m ⬝ᵥ M *ᵥ m : ℤ) + 4 * n ≤ 4 * (m ⬝ᵥ p : ℤ) → M *ᵥ δ • m = (2 : ℤ) • p') := by
  have k := h.sq_le_sum_norm_pow_sq δ (-2) (M *ᵥ m) p'
  have l : (0 : ℚ) < δ ^ 2 := by positivity
  rw [h.definable_coordinate_bounds, h.definable_coordinate_bounds, e, a, neg_smul, ← sub_eq_add_neg, ← mulVec_smul] at k
  push_cast at k
  exact ⟨by nlinarith [h.o153732 (M *ᵥ δ • m - (2 : ℤ) • p')], fun t => sub_eq_zero.1 (h.exists_bounded_local_ideal_expansion (by nlinarith))⟩
omit [Fintype I] in
theorem derive_coefficients {e : I → ℂ} (h : ∀ j, ⁅y, B j⁆ = e j • B j) (u : V) (j : I) : B.repr ⁅y, u⁆ j = e j * B.repr u j := by
  classical
  exact LinearMap.congr_fun (B.ext (f₁ := B.coord j ∘ₗ toEnd ℂ 𝔤 V y) (f₂ := e j • B.coord j) fun l => by
    by_cases q : l = j <;> simp [h, q]) u
theorem mul_vec_eq_zero_iff_of_intertwining [FiniteDimensional ℂ 𝔲] [IsKilling ℂ 𝔲] (h : ∀ z, ⁅y, f z⁆ = 0) (z : 𝔲) : killingForm ℂ 𝔤 y (f z) = 0 := by
  obtain ⟨t, a, e⟩ := W.exists_invariant_lift_mod_submodule (LieAlgebra.ad ℂ 𝔲) (Q := LinearMap.ker (killingForm ℂ 𝔤 y ∘ₗ f.toLinearMap)) le_top (fun x t _ =>
    (congrArg _ (f.map_lie x t)).trans ((traceForm_apply_lie_apply ℂ 𝔤 𝔤 y _ _).symm.trans (by simp [h])))
    (Submodule.mem_top (x := z))
  rwa [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (x := t) fun s => (lie_skew t s).symm.trans (neg_eq_zero.2 (a s)), sub_zero] at e
omit [DecidableEq ι] in
theorem sum_mul_pow_eq_pow_mul_sum (x : H) : ∃ c : ι → ℂ, x = ∑ i, c i • b.h' i := ((Submodule.mem_span_range_iff_exists_fun ℂ).1
  (b.coe_cartan_eq_span.le x.2)).imp fun _ e => Subtype.ext (by simp [← e, Basis.h'])
variable (b B w o p) in
structure PadicComplexRealization : Prop where
  mem_of_iterate_smul_relation : ∀ j, WeightReflectionOrbit b.A p (w j)
  inj : Function.Injective w
  z : w o = 0
  h : ∀ i j, ⁅b.h i, B j⁆ = ((p - w j ᵥ* b.A) i : ℂ) • B j
variable (B o) in
def lam : 𝔤 →ₗ[ℂ] ℂ := B.coord o ∘ₗ (toEnd ℂ 𝔤 V).toLinearMap.flip (B o)
namespace PadicComplexRealization
variable (k : PadicComplexRealization b B w o p)
include k
omit [Fintype I]
theorem lie_hom_of_commutator (i : ι) : lam B o (b.h i) = p i := by simp [lam, k.h, k.z]
theorem isolate_weight_component (x : H) (j : I) : ⁅x.1, B j⁆ = (lam B o x.1 - ∑ l, w j l * b.baseSupp l x) • B j := by
  obtain ⟨c, rfl⟩ := sum_mul_pow_eq_pow_mul_sum (b := b) x
  simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, map_smul, b.baseSupp_apply_h', sum_lie, smul_lie,
    show ∀ i, (b.h' i).1 = b.h i from fun _ => rfl, k.lie_hom_of_commutator, k.h, smul_smul, ← sum_smul, mul_sum]
  rw [sum_comm]
  simp [vecMul, dotProduct, mul_sub, mul_sum, mul_left_comm]
theorem ana_100 (e : ⁅x.1, u⁆ = (lam B o x.1 - c) • u) (z : B.repr u j ≠ 0) : ∑ l, w j l * b.baseSupp l x = c :=
  sub_right_injective (mul_right_cancel₀ z ((derive_coefficients (k.isolate_weight_component x) u j).symm.trans (by simp [e])))
theorem sq_le_sum_coeff_mul_sum_norm [Fintype I] {X : Submodule ℂ V} (s : ∀ u ∈ X, ⁅y, u⁆ ∈ X) (s' : ∀ u ∈ X, ∀ j, B.repr u j ≠ 0 → B j ∈ X) (a : differential_function_condition b x q)
    (t : ∀ j j', B j ∈ X → B j' ∈ X → (w j - w j') ⬝ᵥ q ≤ 1) (e : ⁅x.1, y⁆ = y ∨ ⁅x.1, y⁆ = -y) (m : u ∈ X) : ⁅y, ⁅y, u⁆⁆ = 0 :=
  normalized_relation_descent B (W := LinearMap.ker (toEnd ℂ 𝔤 V y ∘ₗ toEnd ℂ 𝔤 V y)) fun j z => B.forall_coord_eq_zero_iff.1 fun j' => by_contra fun z' => by
    obtain ⟨ε, l, e⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ⁅x.1, y⁆ = (ε : ℂ) • y :=
      e.elim (fun e => ⟨1, .inl rfl, by simpa⟩) fun e => ⟨-1, .inr rfl, by simpa⟩
    have v := k.ana_100 (c := (w j ⬝ᵥ q - ε - ε : ℤ)) ((wt e (wt e (k.isolate_weight_component x j))).trans (by rw [a.pol_100]; push_cast; congr 1; ring)) z'
    have g := s' u m j z
    have g' := s' _ (s _ (s _ g)) j' z'
    have := t _ _ g g'
    have := t _ _ g' g
    rw [a.pol_100, Int.cast_inj] at v
    rw [sub_dotProduct] at *
    omega
end PadicComplexRealization
variable [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤]
theorem lie_module_basis_weight_relation {r : ℕ} (b : Basis (Fin r) H) (dyadic_quadratic_valuation_bound : uniform_valuative_condition) {p : Fin r → ℤ} (a : is_admissible_weight b.A p) : ∃ (V I : Type) (_ : AddCommGroup V)
    (_ : Module ℂ V) (_ : LieRingModule 𝔤 V) (_ : LieModule ℂ 𝔤 V) (_ : Fintype I) (B : Module.Basis I ℂ V) (w : I → Fin r → ℤ)
    (o : I), PadicComplexRealization b B w o p := by
  obtain ⟨s, ρ, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := dyadic_quadratic_valuation_bound 𝔤 H r b p a
  let τ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (s → ℂ) := ⟨toLinAlgEquiv'.toLinearMap ∘ₗ ρ, fun {x y} =>
    (congrArg toLinAlgEquiv' (s2 x y)).trans (by rw [map_sub, map_mul, map_mul]; rfl)⟩
  let := LieRingModule.compLieHom (s → ℂ) τ
  refine ⟨s → ℂ, s, _, _, this, LieModule.compLieHom _ τ, inferInstance, Pi.basisFun ℂ s, Subtype.val, ⟨0, (s1 0).2 .z⟩,
    fun j => (s1 _).1 j.2, Subtype.val_injective, rfl, fun i j => ?_⟩
  change ρ (b.h i) *ᵥ _ = _
  rw [← (b.sl2 i).lie_e_f, s2, (mul_vec_eq_zero_of_det_ne_zero i).2, (mul_vec_eq_zero_of_det_ne_zero i).1, Pi.basisFun_apply]
  refine (congrArg (· *ᵥ _) (M.lie_bracket_transpose_eq_diagonal (paired_anticommutation_of_simple b).two (fun m o i => (s1 _).2 (.s m i ((s1 _).1 o)))
    (fun m o => M.bounded_pow_mul_vec_of_unipotent a.2 ((s1 _).1 o)) i)).trans ?_
  rw [diagonal_mulVec_single, ← Pi.single_smul, smul_eq_mul]
omit [FiniteDimensional ℂ 𝔤] in
theorem lie_bracket_zero_of_generators (k : PadicComplexRealization b B w o p) (z : p ≠ 0) (D : LieGeneratingWeights 𝔥 𝓜) (t : ∀ ν ∈ 𝓜, ∃ x : H, ∃ q, x.1 = f ν ∧ differential_function_condition b x q ∧ LieFactorIsomorphism b.A p q)
    (a : ∀ x ∈ 𝔥, ⁅f x, y⁆ = 0) (x : 𝔲) : ⁅f x, y⁆ = 0 := by
  have := B.finiteDimensional_of_finite
  refine (map_eq_zero_iff _ (injective_of_simple_nonzero (f := toEnd ℂ 𝔤 V) fun e => z (funext fun i => Int.cast_eq_zero.1 ((k.lie_hom_of_commutator i).symm.trans
    (by simp [lam, e, -toEnd_apply_apply]))))).1 ((LieHom.map_lie _ _ _).trans (sub_eq_zero.2 (hypersurface_bound_of_jacobian D ((toEnd ℂ 𝔤 V).comp f)
    (fun ν m x e => (pow_two _).trans (LinearMap.ext fun u => ?_)) (S := Subalgebra.centralizer ℂ {toEnd ℂ 𝔤 V y})
    (fun x m _ e => e ▸ (sub_eq_zero.1 (((toEnd ℂ 𝔤 V).map_lie (f x) y).symm.trans (by rw [a x m, map_zero]))).symm) x _ rfl).symm))
  obtain ⟨x', q, l, v, t⟩ := t ν m
  exact k.sq_le_sum_coeff_mul_sum_norm (X := ⊤) (y := f x) (fun _ _ => trivial) (fun _ _ _ _ => trivial) v (fun j j' _ _ => t _ _ (k.mem_of_iterate_smul_relation j) (k.mem_of_iterate_smul_relation j'))
    (by rw [l, ← f.map_lie, ← map_neg]; exact e.imp (congrArg f) (congrArg f)) trivial
variable (k : PadicComplexRealization b B w o p) (h : PositiveDefiniteLatticeData b.A N) (d0 : d ≠ 0) (mul_ad_eq_zero_of_weights : ∀ x x' p q, differential_function_condition b x p → differential_function_condition b x' q → killingForm ℂ 𝔤 x x' = N p q * d)
  (a : differential_function_condition b μ p)
include k h mul_ad_eq_zero_of_weights a
omit [Fintype I] in
theorem lambda_mul_eq_killing_form (y : 𝔤) : lam B o y * d = killingForm ℂ 𝔤 μ y := by
  obtain ⟨J, _, B', w', W⟩ := exists_orbit_chart_basis b
  refine (mul_comm _ _).trans (LinearMap.congr_fun (B'.ext (f₁ := d • lam B o) fun j => ?_) y)
  by_cases z : w' j = 0
  · obtain ⟨c, e⟩ := sum_mul_pow_eq_pow_mul_sum (b := b) ⟨_, W.tor j z⟩
    have := fun i => mul_ad_eq_zero_of_weights μ _ p _ a (cartan_weight_linear_combination (Pi.single i 1))
    simp only [h.pairing_mul_vec_eq_dot] at this
    simp [Pi.single_apply, Basis.h'] at this
    simp [show B' j = _ from congrArg Subtype.val e, Basis.h', k.lie_hom_of_commutator, this, mul_comm d]
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  obtain ⟨t, e⟩ := exists_prescribed_base_coordinates b (Pi.single i (w' j i : ℂ)⁻¹)
  have := b.isLieAbelian_cartan
  rw [show B' j = ⁅t.1, B' j⁆ by simp [W.isolate_weight_component, e, Pi.single_apply, show w' j i ≠ 0 from z], ← traceForm_apply_lie_apply,
    show ⁅μ.1, t.1⁆ = 0 from congrArg Subtype.val (trivial_lie_zero H H μ t)]
  change d * B.repr ⁅⁅t.1, B' j⁆, B o⁆ o = _
  rw [lie_lie, map_sub, Finsupp.sub_apply, derive_coefficients (k.isolate_weight_component t), k.isolate_weight_component]
  simp
omit [Fintype I] in
theorem inj (e : ⁅μ.1, y⁆ = -y) (z : ⁅y, B o⁆ = 0) : y = 0 := (IsKilling.ker_killingForm_eq_bot ℂ 𝔤).le (LinearMap.ext fun t => by
  have := lambda_mul_eq_killing_form k h mul_ad_eq_zero_of_weights a ⁅y, t⁆
  rw [← traceForm_apply_lie_apply, e, map_neg, LinearMap.neg_apply, show lam B o ⁅y, t⁆ = B.coord o ⁅⁅y, t⁆, B o⁆ from rfl, lie_lie, z,
    lie_zero, sub_zero, show B.coord o ⁅y, _⁆ = 0 from LinearMap.congr_fun (B.ext (f₁ := B.coord o ∘ₗ toEnd ℂ 𝔤 V y) (f₂ := 0)
      fun j => by_contra fun n => ?_) _, zero_mul] at this
  · exact zero_eq_neg.1 this
  have v := k.ana_100 (c := (w j ⬝ᵥ p + 1 : ℤ)) ((wt (e.trans (neg_one_smul ℂ y).symm) (k.isolate_weight_component μ j)).trans (by
    rw [a.pol_100]; push_cast; congr 1; ring)) n
  have g := theta_coordinate_injection_bound h (k.mem_of_iterate_smul_relation j)
  rw [a.pol_100, Int.cast_inj, k.z, zero_dotProduct] at v
  have := h.pos (w j) fun q => by simp [q] at v
  omega)
include d0 in
theorem lie_bracket_intertwining [FiniteDimensional ℂ 𝔲] [IsKilling ℂ 𝔲] [IsKilling ℂ 𝔥] (group_action_of_lie_data : Function.Injective f) (D : LieGeneratingWeights 𝔥 𝓜) (r : BoundedProductRing 𝔥)
    (t : ∀ ν ∈ 𝓜, ∃ x : H, ∃ q, differential_function_condition b x q ∧ integer_weight_condition b.A q ∧ ∀ y, ⁅x.1, f y⁆ = f ⁅ν, y⁆) {ν y : 𝔲} (m : ν ∈ 𝔥)
    (c : ∀ y : 𝔲, ⁅ν, ⁅ν, ⁅ν, y⁆⁆⁆ = ⁅ν, y⁆) (x1 : x.1 = f ν) (ac : ∀ y, ⁅μ.1, f y⁆ = f ⁅ν, y⁆) (z : δ ≠ 0) (deformed_anticommutator : differential_function_condition b (δ • x) p')
    (cubic_parameter_bound : killingForm ℂ 𝔤 μ x = n * d) (e : ⁅ν, y⁆ = -y) : (y ≠ 0 → 1 / 2 ≤ n) ∧ (n ≤ 1 → y ∈ 𝔥) := by
  have := B.finiteDimensional_of_finite
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ y, ⁅(μ - x).1, f y⁆ = 0 := fun y => (sub_lie _ _ _).trans (by rw [ac, x1, f.map_lie, sub_self])
  have nn : N p' p' = δ ^ 2 * n := by
    have s := mul_ad_eq_zero_of_weights _ _ _ _ deformed_anticommutator deformed_anticommutator
    have := mul_vec_eq_zero_iff_of_intertwining prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ν
    rw [← x1, AddSubgroupClass.coe_sub, map_sub, LinearMap.sub_apply, sub_eq_zero, cubic_parameter_bound] at this
    rw [AddSubgroupClass.coe_zsmul, map_zsmul, map_zsmul, LinearMap.smul_apply, ← this, smul_smul, zsmul_eq_mul, ← mul_assoc] at s
    exact_mod_cast (mul_right_cancel₀ d0 s).symm.trans (by push_cast; ring : _ = (δ : ℂ) ^ 2 * n)
  have ln : lam B o x.1 = n := mul_right_cancel₀ d0 ((lambda_mul_eq_killing_form k h mul_ad_eq_zero_of_weights a _).trans cubic_parameter_bound)
  let := LieRingModule.compLieHom V f
  have := LieModule.compLieHom V f
  let X : LieSubmodule ℂ 𝔲 V := ⟨(toEnd ℂ 𝔤 V (μ - x).1).eigenspace (lam B o (μ - x).1 - 0), fun {y u} s =>
    Module.End.mem_eigenspace_iff.2 (add_zero (_ - 0 : ℂ) ▸ wt ((prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y).trans (zero_smul ℂ _).symm) (Module.End.mem_eigenspace_iff.1 s))⟩
  have s1 : ∀ u ∈ X, ∀ j, B.repr u j ≠ 0 → B j ∈ X ∧ ∑ l, w j l * b.baseSupp l x = (w j ⬝ᵥ p : ℤ) ∧ w j ⬝ᵥ p' = δ * w j ⬝ᵥ p :=
    fun u s j n => by
    have v := k.ana_100 (Module.End.mem_eigenspace_iff.1 s :) n
    refine ⟨Module.End.mem_eigenspace_iff.2 (v ▸ k.isolate_weight_component _ j), ?_⟩
    simp only [map_sub, mul_sub, sum_sub_distrib, a.pol_100, sub_eq_zero] at v
    exact ⟨v.symm, Int.cast_injective (α := ℂ) (by rw [Int.cast_mul, v, ← deformed_anticommutator.pol_100]; simp [mul_sum, mul_left_comm])⟩
  have s2 : ∀ (u : X) (c : ℤ) t, t = (n - c : ℂ) → ⁅ν, u⁆ = t • u → ∀ j, B.repr u j ≠ 0 → w j ⬝ᵥ p = c := fun u c t g s j n =>
    Int.cast_injective ((s1 u u.2 j n).2.1.symm.trans (k.ana_100 (by rw [ln, x1, ← g]; exact congrArg Subtype.val s) n))
  have mul_vec_eq_zero_of_det_ne_zero : ∀ u u' : X, u ≠ 0 → (∀ j j', B.repr u j ≠ 0 → B.repr u j' ≠ 0 ∨ B.repr u' j' ≠ 0 → w j' = w j) → u' ∈ ℂ ∙ u :=
    fun u u' n g => by
    obtain ⟨j, l⟩ := Finsupp.ne_iff.1 (B.repr.map_ne_zero_iff.2 (mt Subtype.ext n :))
    refine Submodule.mem_span_singleton.2 ⟨B.repr u' j / B.repr u j, Subtype.ext (B.ext_elem fun i => ?_)⟩
    by_cases q : i = j
    · simp [q, show B.repr u j ≠ 0 from l]
    · have := not_or.1 fun t => q (k.inj (g j i l t))
      simp [not_not.1 this.1, not_not.1 this.2]
  have determinant_product_equations_of_pos := fun j => theta_coordinate_injection_bound h (k.mem_of_iterate_smul_relation j)
  have det_102 : ∀ j, w j ⬝ᵥ p ≤ 0 → w j = 0 := fun j l => by_contra fun n => by linarith [h.pos _ n, determinant_product_equations_of_pos j]
  have dominates_ackermann_of_graded_generators := fun u s j n => norm_kronecker_eq_mul h nn z (s1 u s j n).2.2
  simp only [determinant_product_equations_of_pos, Int.cast_mul, Int.cast_ofNat] at dominates_ackermann_of_graded_generators
  let v : X := ⟨B o, Module.End.mem_eigenspace_iff.2 (by simpa [k.z] using k.isolate_weight_component (μ - x) o)⟩
  have v0 : v ≠ 0 := fun q => B.ne_zero o (congrArg Subtype.val q)
  have v1 : ⁅ν, v⁆ = (n : ℂ) • v := Subtype.ext (by simpa [k.z, ← ln, x1] using! k.isolate_weight_component x o)
  have i : ∀ y : 𝔲, ⁅ν, y⁆ = -y → ⁅y, v⁆ = 0 → y = 0 := fun y e q => (map_eq_zero_iff f group_action_of_lie_data).1 (inj k h mul_ad_eq_zero_of_weights a (by rw [ac, e, map_neg])
    (congrArg Subtype.val q))
  have analytic_at_of_local_condition : ∀ u u' : X, u ≠ 0 → ⁅ν, u⁆ = (n : ℂ) • u → ⁅ν, u'⁆ = (n : ℂ) • u' → u' ∈ ℂ ∙ u := fun u u' n g g' => mul_vec_eq_zero_of_det_ne_zero u u' n fun j j' l l' =>
    (det_102 _ (l'.elim (s2 u 0 _ (by simp) g _) (s2 u' 0 _ (by simp) g' _)).le).trans (det_102 _ (s2 u 0 _ (by simp) g j l).le).symm
  refine ⟨fun q => ?_, fun l => l.eq_or_lt.elim ?_ fun l => matrix_comparison_of_valuative_condition c m D (fun ν' m y e u => ?_) v1 (fun u g => Subtype.ext
    (B.forall_coord_eq_zero_iff.1 fun j => by_contra fun n => ?_)) (fun u => analytic_at_of_local_condition v u v0 v1) i e⟩
  · obtain ⟨j, l⟩ := Finsupp.ne_iff.1 (B.repr.map_ne_zero_iff.2 (mt Subtype.ext (mt (i y e) q) :))
    have := (dominates_ackermann_of_graded_generators _ (⁅y, v⁆).2 j l).1
    rw [s2 _ 1 _ (by simp [sub_eq_add_neg]) (wt (e.trans (neg_one_smul ℂ y).symm) v1) j l] at this
    push_cast at this
    linarith
  · rintro rfl
    simp only [Rat.cast_one, one_smul] at *
    refine exi_110 c m (fun u => Subtype.ext (B.ext_elem fun j => ?_)) v1 v0 (fun u u' n g => g.elim (fun g => analytic_at_of_local_condition u u' n g.1 g.2) fun g =>
      mul_vec_eq_zero_of_det_ne_zero u u' n fun j j' l l' => ?_) r i e
    · change B.repr ⁅f ν, ⁅f ν, ⁅f ν, u.1⁆⁆⁆ j = B.repr ⁅f ν, u.1⁆ j
      simp only [← x1, derive_coefficients (k.isolate_weight_component x), ln]
      by_cases q : B.repr u j = 0
      · simp [q]
      have g : w j ⬝ᵥ p ≤ 2 := by exact_mod_cast (by linarith [(dominates_ackermann_of_graded_generators _ u.2 j q).1] : ((w j ⬝ᵥ p : ℤ) : ℚ) ≤ 2)
      have g' : 0 ≤ w j ⬝ᵥ p := le_of_not_gt fun t => by simp [det_102 j t.le] at t
      rw [(s1 _ u.2 j q).2.1]
      interval_cases w j ⬝ᵥ p <;> norm_num
    · have s : ∀ (u : X) j, ⁅-ν, u⁆ = u → B.repr u j ≠ 0 → b.A *ᵥ δ • w j = (2 : ℤ) • p' := fun u j g l => (dominates_ackermann_of_graded_generators _ u.2 j l).2 (by
        rw [s2 u 2 (-1) (by norm_num) (by rw [neg_one_smul, ← neg_eq_iff_eq_neg, ← neg_lie, g]) j l]; norm_num)
      exact smul_right_injective _ z (sub_eq_zero.1 (h.inj _ (by
        rw [mulVec_sub, l'.elim (s u j' g.1) (s u' j' g.2), s u j g.1 l, sub_self])))
  · obtain ⟨x', q, t1, t2, matrix_submodule_bound_combined⟩ := t ν' m
    refine Subtype.ext (k.sq_le_sum_coeff_mul_sum_norm (X := X.toSubmodule) (fun _ => X.lie_mem) (fun u s j n => (s1 u s j n).1) t1 (fun j j' g g' => ?_)
      (by rw [matrix_submodule_bound_combined, ← map_neg]; exact e.imp (congrArg f) (congrArg f)) u.2)
    have s := (norm_kronecker_eq_mul h nn z (m := w j + w j') (p := p) (by
      rw [add_dotProduct, add_dotProduct, (s1 _ g j (by simp)).2.2, (s1 _ g' j' (by simp)).2.2, mul_add])).1
    replace s : 4 * (w j + w j') ⬝ᵥ p < (w j + w j') ⬝ᵥ b.A *ᵥ (w j + w j') + 4 := by
      exact_mod_cast s.trans_lt (add_lt_add_right (by linarith : 4 * n < 4) _)
    by_cases q : w j - w j' = 0
    · simp [q]
    refine (abs_le.1 (t2 _ (h.local_period_chart ?_))).2
    have := h.pos _ q
    simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, determinant_product_equations_of_pos, h.bounded_polynomial_projection (w j') (w j)] at s this ⊢
    omega
  · have := s2 u (-1) _ (by simp) g j n
    simp [det_102 j (by omega)] at this

end finite_scale_index.BinaryPolynomial_1.X

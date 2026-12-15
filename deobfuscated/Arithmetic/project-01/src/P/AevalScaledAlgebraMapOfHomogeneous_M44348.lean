module
public import P.ExistsScalarPreimage_M00352
public import P.ThetaTermTranslate_M91051
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses w_arith.number_field_valuation_condition_1

open scoped ContDiff

private def coordinate_shift (i : period_matrix_index_type g) (r : ℂ) (x : period_matrix_index_type g → ℂ) : period_matrix_index_type g → ℂ :=
  fun k => (if k = i then r else 1) * x k

private theorem cont_diff_coordinate_scaling (i : period_matrix_index_type g) (r : ℂ) : ContDiff ℂ ∞ (coordinate_shift i r) := by
  refine contDiff_pi.2 fun k => ?_
  unfold coordinate_shift
  fun_prop

private theorem coordinate_shift_maps_to {i : period_matrix_index_type g} (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    Set.MapsTo (coordinate_shift i r) (period_domain_open g) (period_domain_open g) := by
  intro x hx
  have h : matrix_of_coordinates (fun s => coordinate_shift i r x (.inl s)) = matrix_of_coordinates fun s => x (.inl s) := by
    simp only [matrix_of_coordinates, coordinate_shift]
    congr 1
    funext p
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hi p).symm), one_mul]
  show Siegel_1 (matrix_of_coordinates _)
  rw [h]
  exact hx

private def matrix_index_algebra_endomorphism (i : period_matrix_index_type g) (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    matrix_index_family_3 g →ₐ[ℂ] matrix_index_family_3 g :=
  holomorphic_subalgebra.torus_approximation_of_linear_maps (coordinate_shift i r) (cont_diff_coordinate_scaling i r).contDiffOn (coordinate_shift_maps_to hi r)

private theorem coordinate_scaling_inv_cancel (i : period_matrix_index_type g) {r : ℂ} (hr : r ≠ 0) (x : period_matrix_index_type g → ℂ) :
    coordinate_shift i r (coordinate_shift i r⁻¹ x) = x := by
  funext k
  simp only [coordinate_shift]
  split_ifs
  · exact mul_inv_cancel_left₀ hr (x k)
  · rw [one_mul, one_mul]

private theorem injective_of_nonzero_scale {i : period_matrix_index_type g} (hi : ∀ p, i ≠ .inl (some p)) {r : ℂ} (hr : r ≠ 0) :
    Function.Injective (matrix_index_algebra_endomorphism i hi r) := by
  intro f f' h
  refine Subtype.ext (funext fun x => ?_)
  have h1 : f.1 ⟨coordinate_shift i r (coordinate_shift i r⁻¹ x), coordinate_shift_maps_to hi r (coordinate_shift_maps_to hi r⁻¹ x.2)⟩ =
      f'.1 ⟨coordinate_shift i r (coordinate_shift i r⁻¹ x), coordinate_shift_maps_to hi r (coordinate_shift_maps_to hi r⁻¹ x.2)⟩ :=
    congrArg (fun f : matrix_index_family_3 g => f.1 ⟨coordinate_shift i r⁻¹ x, coordinate_shift_maps_to hi r⁻¹ x.2⟩) h
  have hx : (⟨coordinate_shift i r (coordinate_shift i r⁻¹ x), coordinate_shift_maps_to hi r (coordinate_shift_maps_to hi r⁻¹ x.2)⟩ :
      period_domain_open g) = x := Subtype.ext (coordinate_scaling_inv_cancel i hr x)
  rwa [hx] at h1

private def function_field_pullback (φ : matrix_index_family_3 g →+* matrix_index_family_3 g) (hφ : Function.Injective φ) :
    period_scalar_algebra g →+* period_scalar_algebra g :=
  IsFractionRing.lift (g := (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g)).comp φ)
    ((IsFractionRing.injective _ _).comp hφ)

private theorem function_field_pullback_algebra_map (φ : matrix_index_family_3 g →+* matrix_index_family_3 g) (hφ : Function.Injective φ)
    (f : matrix_index_family_3 g) : function_field_pullback φ hφ (algebraMap _ _ f) = algebraMap _ _ (φ f) :=
  IsFractionRing.lift_algebraMap _ _

private theorem period_algebra_map_eq (F : polynomial_index_space_1 g) :
    period_algebra_map g F = algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (polynomial_algebra_map g F) := rfl

private theorem period_fraction_map_algebra_map (F : polynomial_index_space_1 g) :
    period_fraction_map g (algebraMap _ _ F) = period_algebra_map g F :=
  IsFractionRing.lift_algebraMap _ _

private theorem function_field_map_fixes_fraction (φ : matrix_index_family_3 g →+* matrix_index_family_3 g) (hφ : Function.Injective φ)
    (h : ∀ F, φ (polynomial_algebra_map g F) = polynomial_algebra_map g F) (x : FractionRing (polynomial_index_space_1 g)) :
    function_field_pullback φ hφ (period_fraction_map g x) = period_fraction_map g x := by
  have : (function_field_pullback φ hφ).comp (period_fraction_map g) = period_fraction_map g :=
    IsFractionRing.ringHom_ext (A := polynomial_index_space_1 g) fun F => by
      rw [RingHom.comp_apply, period_fraction_map_algebra_map, period_algebra_map_eq, function_field_pullback_algebra_map, h]
  exact congrArg (fun ψ : FractionRing (polynomial_index_space_1 g) →+* period_scalar_algebra g => ψ x) this

private theorem map_derivation_div {K : Type} [Field K] [Algebra ℂ K] (D : Derivation ℂ K K) (σ : K →+* K)
    {A B : K} (hB : B ≠ 0) (hA : σ (D A) = D (σ A)) (hB' : σ (D B) = D (σ B)) :
    σ (D (A / B)) = D (σ (A / B)) := by
  have key : ∀ {A B : K}, B ≠ 0 → D (A / B) * B = D A - A / B * D B := by
    intro A B hB
    have h1 : D (A / B * B) = A / B * D B + B * D (A / B) := D.leibniz (A / B) B
    rw [div_mul_cancel₀ _ hB] at h1
    rw [h1]
    ring
  have h_ne_zero_707 : σ B ≠ 0 := (map_ne_zero σ).2 hB
  apply mul_right_cancel₀ h_ne_zero_707
  rw [map_div₀ σ A B, key h_ne_zero_707, ← map_mul σ, key hB, map_sub, map_mul, map_div₀ σ A B, hA, hB']

private theorem function_field_map_commutes_derivation (φ : matrix_index_family_3 g →+* matrix_index_family_3 g) (hφ : Function.Injective φ)
    (j : Fin g) (h : ∀ f, φ (matrix_family_coordinate_derivation j f) = matrix_family_coordinate_derivation j (φ f)) (x : period_scalar_algebra g) :
    function_field_pullback φ hφ (period_coord_derivation j x) = period_coord_derivation j (function_field_pullback φ hφ x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := matrix_index_family_3 g) x
  have hD : ∀ f, period_coord_derivation j (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) f) =
      algebraMap _ _ (matrix_family_coordinate_derivation j f) := period_derivation_base_scalar j
  have hc : ∀ f, function_field_pullback φ hφ (period_coord_derivation j (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) f)) =
      period_coord_derivation j (function_field_pullback φ hφ (algebraMap _ _ f)) := by
    intro f
    rw [hD, function_field_pullback_algebra_map, function_field_pullback_algebra_map, h, hD]
  exact map_derivation_div _ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb) (hc a) (hc b)

private theorem right_scaling_fixes_polynomial (hi : ∀ p, (.inr none : period_matrix_index_type g) ≠ .inl (some p)) (r : ℂ)
    (F : polynomial_index_space_1 g) : matrix_index_algebra_endomorphism (.inr none) hi r (polynomial_algebra_map g F) = polynomial_algebra_map g F := by
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨_, _⟩ = F.1 ⟨_, _⟩
  refine congrArg F.1 (Subtype.ext (funext fun s => ?_))
  show coordinate_shift (.inr none) r x.1 (.inl s) = x.1 (.inl s)
  simp [coordinate_shift]

private theorem right_scaling_theta (hi : ∀ p, (.inr none : period_matrix_index_type g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : Der_100 g M) :
    matrix_index_algebra_endomorphism (.inr none) hi r (theta_period_value M c) = algebraMap ℂ _ r * theta_period_value M c := by
  refine Subtype.ext (funext fun x => ?_)
  show coordinate_shift (.inr none) r x.1 (.inr none) *
      theta_partial_derivative 0 M (matrix_of_coordinates fun s => coordinate_shift (.inr none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => coordinate_shift (.inr none) r x.1 (.inr (some j))) c =
    r * (x.1 (.inr none) * theta_partial_derivative 0 M (matrix_of_coordinates fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c)
  simp only [coordinate_shift]
  simp
  ring

private theorem left_scaling_fixes_theta (hi : ∀ p, (.inl none : period_matrix_index_type g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : Der_100 g M) :
    matrix_index_algebra_endomorphism (.inl none) hi r (theta_period_value M c) = theta_period_value M c := by
  refine Subtype.ext (funext fun x => ?_)
  show coordinate_shift (.inl none) r x.1 (.inr none) *
      theta_partial_derivative 0 M (matrix_of_coordinates fun s => coordinate_shift (.inl none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => coordinate_shift (.inl none) r x.1 (.inr (some j))) c =
    x.1 (.inr none) * theta_partial_derivative 0 M (matrix_of_coordinates fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c
  simp [coordinate_shift, matrix_of_coordinates]

private theorem left_scaling_homogeneous (hi : ∀ p, (.inl none : period_matrix_index_type g) ≠ .inl (some p)) (r : ℂ)
    {d : ℕ} {F : polynomial_index_space_1 g} (hF : period_degree_condition d F) :
    matrix_index_algebra_endomorphism (.inl none) hi r (polynomial_algebra_map g F) = algebraMap ℂ _ (r ^ d) * polynomial_algebra_map g F := by
  obtain ⟨f, hf⟩ := hF
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨fun s => coordinate_shift (.inl none) r x.1 (.inl s), _⟩ = r ^ d * F.1 ⟨fun s => x.1 (.inl s), x.2⟩
  rw [hf, hf]
  simp [coordinate_shift, matrix_of_coordinates, mul_pow]
  ring

private theorem left_scaling_commutes_derivation (hi : ∀ p, (.inl none : period_matrix_index_type g) ≠ .inl (some p))
    (r : ℂ) (j : Fin g) (f : matrix_index_family_3 g) :
    matrix_index_algebra_endomorphism (.inl none) hi r (matrix_family_coordinate_derivation j f) = matrix_family_coordinate_derivation j (matrix_index_algebra_endomorphism (.inl none) hi r f) := by
  refine Subtype.ext (funext fun x => ?_)
  set v : period_matrix_index_type g → ℂ := Pi.single (.inr (some j)) 1 with wed_100
  have coefficient_linear_map_3 : ∀ u : ℂ, coordinate_shift (.inl none) r (x.1 + u • v) = coordinate_shift (.inl none) r x.1 + u • v := by
    intro u
    funext k
    simp only [coordinate_shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wed_100]
    split_ifs with hk
    · subst hk
      simp
    · ring
  have hm := coordinate_shift_maps_to hi r x.2
  have hd : (holomorphic_subalgebra.period_derivation (period_domain_open g) v (matrix_index_algebra_endomorphism (.inl none) hi r f)).1 x =
      (holomorphic_subalgebra.period_derivation (period_domain_open g) v f).1 ⟨coordinate_shift (.inl none) r x.1, hm⟩ := by
    refine holomorphic_subalgebra.period_derivation_eq _ _
      (F := fun y => holomorphic_subalgebra.exists_countable_compatible_extension f (coordinate_shift (.inl none) r y))
      (fun y => (holomorphic_subalgebra.extend_apply_coe_1 f _).symm) x ?_
    rw [holomorphic_subalgebra.period_derivation_eq_coordinate]
    simp only [coefficient_linear_map_3]
    have hl : HasDerivAt (fun u : ℂ => coordinate_shift (.inl none) r x.1 + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (coordinate_shift (.inl none) r x.1)
    have hF : HasFDerivAt (holomorphic_subalgebra.exists_countable_compatible_extension f) (fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension f) (coordinate_shift (.inl none) r x.1))
        (coordinate_shift (.inl none) r x.1 + (0 : ℂ) • v) := by
      simpa using (holomorphic_subalgebra.differentiable_at_extension f hm).hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℂ) hl
  show (2 * Real.pi * I : ℂ)⁻¹ * (holomorphic_subalgebra.period_derivation (period_domain_open g) v f).1 ⟨_, hm⟩ =
    (2 * Real.pi * I : ℂ)⁻¹ * (holomorphic_subalgebra.period_derivation (period_domain_open g) v (matrix_index_algebra_endomorphism (.inl none) hi r f)).1 x
  rw [hd]


private theorem aeval_scaled_algebra_map_of_homogeneous {ι R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {H : MvPolynomial ι R} {m : ℕ} (hH : H.IsHomogeneous m) (c : S) (y : ι → S) :
    MvPolynomial.aeval (fun a => c * y a) H = c ^ m * MvPolynomial.aeval y H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : (∑ i ∈ d.support, d i) = m := by
    have h := hH (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem PeriodCoefficientAlgebra.rank_implies_polynomial_point {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] (T : PeriodCoefficientAlgebra g M c B) :
    coordinate_tuple_condition_2 B (period_scalar_of_rank_data_1 (g := g) M) := by
  classical
  intro G hG m
  have hi : ∀ p, (.inr none : period_matrix_index_type g) ≠ .inl (some p) := fun p h => by cases h
  set y := period_scalar_of_rank_data_1 (g := g) M with hy
  set N := G.totalDegree
  have eval_weighted_homogeneous_smul_1 : ∀ t : ℂ, t ≠ 0 → ∑ n ∈ Finset.range (N + 1),
      MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (period_scalar_algebra g) t ^ n = 0 := by
    intro t ht
    set σ := function_field_pullback (matrix_index_algebra_endomorphism (.inr none) hi t).toRingHom (injective_of_nonzero_scale hi ht)
    have h_ne_zero_707 : ∀ b : B, σ (algebraMap B (period_scalar_algebra g) b) = algebraMap B (period_scalar_algebra g) b := by
      intro b
      obtain ⟨x, hx⟩ := T.mem_range b
      rw [← hx]
      exact function_field_map_fixes_fraction _ _ (right_scaling_fixes_polynomial hi t) x
    let h_loc_21290 : period_scalar_algebra g →ₐ[B] period_scalar_algebra g := { σ with commutes' := h_ne_zero_707 }
    have h_loc_4598 : ∀ a, h_loc_21290 (y a) = algebraMap ℂ (period_scalar_algebra g) t * y a := by
      intro a
      show σ (algebraMap _ _ (theta_period_value M a)) = _
      rw [function_field_pullback_algebra_map]
      show algebraMap _ _ (matrix_index_algebra_endomorphism (.inr none) hi t (theta_period_value M a)) = _
      rw [right_scaling_theta, map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h1 : h_loc_21290 (MvPolynomial.aeval y G) = MvPolynomial.aeval (fun a => algebraMap ℂ (period_scalar_algebra g) t * y a) G := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [h_loc_4598]
    rw [hG, map_zero] at h1
    have h2 : MvPolynomial.aeval (fun a => algebraMap ℂ (period_scalar_algebra g) t * y a) G = ∑ n ∈ Finset.range (N + 1),
        MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (period_scalar_algebra g) t ^ n := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [aeval_scaled_algebra_map_of_homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous n G), mul_comm]
    exact h2.symm.trans h1.symm
  set P : Polynomial (period_scalar_algebra g) := ∑ n ∈ Finset.range (N + 1),
    Polynomial.monomial n (MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G)) with hP
  have scaled_root_bound : (algebraMap ℂ (period_scalar_algebra g)) '' {t | t ≠ 0} ⊆ {x | P.IsRoot x} := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    exact eval_weighted_homogeneous_smul_1 t ht
  have hinf : ((algebraMap ℂ (period_scalar_algebra g)) '' {t : ℂ | t ≠ 0}).Infinite :=
    Set.Infinite.image (fun _ _ _ _ h => (algebraMap ℂ (period_scalar_algebra g)).injective h)
      (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono scaled_root_bound)
  by_cases hm : m ≤ N
  · have h := congrArg (fun p : Polynomial (period_scalar_algebra g) => p.coeff m) hP0
    simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_of_le hm] using h
  · rw [MvPolynomial.homogeneousComponent_eq_zero (φ := G) (n := m) (by omega), map_zero]

private def scaled_period_vector (α : Fin g → ℝ) (β : Fin g → ℂ) (x : polynomial_grid g → ℂ) : period_matrix_index_type g → ℂ :=
  Sum.elim x fun o => o.elim (x none * theta_series_lattice_term (matrix_of_coordinates x) β α)
    fun j => (matrix_of_coordinates x *ᵥ fun k => (α k : ℂ)) j + β j

private theorem cont_diff_scaled_period (α : Fin g → ℝ) (β : Fin g → ℂ) : ContDiff ℂ ∞ (scaled_period_vector α β) := by
  refine contDiff_pi.2 fun k => ?_
  rcases k with s | _ | j
  · exact contDiff_apply ℂ ℂ s
  · have h : (fun x : polynomial_grid g → ℂ => scaled_period_vector α β x (.inr none)) = fun x => x none *
        exp (Real.pi * I * ∑ p, x (some p) * (2 * ((α p.1.1 : ℂ) * α p.1.2)) +
          2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ β)) := by
      funext x
      simp only [scaled_period_vector, Sum.elim_inr, Option.elim, theta_series_lattice_term, matrix_of_coordinates, symmetric_quadratic_form_eq_sum]
    rw [h]
    fun_prop
  · have h : (fun x : polynomial_grid g → ℂ => scaled_period_vector α β x (.inr (some j))) = fun x =>
        ∑ k, (∑ p, x (some p) * upper_triangular_basis_matrix p j k) * (α k : ℂ) + β j := by
      funext x
      simp [scaled_period_vector, matrix_of_coordinates, symmetric_matrix_of_upper, Matrix.mulVec, dotProduct, Matrix.sum_apply]
    rw [h]
    fun_prop

private theorem scaled_period_maps_to_domain (α : Fin g → ℝ) (β : Fin g → ℂ) :
    Set.MapsTo (scaled_period_vector α β) (complex_coordinate_domain g) (period_domain_open g) := fun _ hx => hx

private def period_specialization (α : Fin g → ℝ) (β : Fin g → ℂ) : matrix_index_family_3 g →ₐ[ℂ] polynomial_index_space_1 g :=
  holomorphic_subalgebra.torus_approximation_of_linear_maps (scaled_period_vector α β) (cont_diff_scaled_period α β).contDiffOn (scaled_period_maps_to_domain α β)

private theorem polynomial_retraction_algebra_map (α : Fin g → ℝ) (β : Fin g → ℂ) (F : polynomial_index_space_1 g) :
    period_specialization α β (polynomial_algebra_map g F) = F := rfl

private theorem theta_period_translation {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (A α : Fin g → ℝ)
    (β w : Fin g → ℂ) :
    theta_series_lattice_term τ β α * theta_multiderivative_term 0 τ A (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j) =
      exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ w))) * theta_multiderivative_term 0 τ (A + α) (fun j => β j + w j) := by
  have h1 := theta_term_translate hτ A α (fun j => β j + w j)
  have h2 := theta_term_add_smul τ β w 1 α
  rw [one_smul, mul_one] at h2
  have h_loc_9650 : (fun j => β j + w j) + τ *ᵥ (fun j => (α j : ℂ)) =
      fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j := by
    funext j
    simp only [Pi.add_apply]
    ring
  have hw : (fun j => β j + w j) = β + w := rfl
  rw [h1, h_loc_9650, hw, h2, mul_comm (theta_series_lattice_term τ β α) (cexp _), ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

private theorem exists_residue_character_power {M : ℕ} (hM : 0 < M) (q : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * q / (8 * M ^ 2)) = residue_character_component M ^ n := by
  have hm : (0 : ℤ) < 8 * M ^ 2 := by positivity
  refine ⟨(q % (8 * M ^ 2)).toNat, ?_⟩
  have hq : (q : ℂ) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ) := by
    have h0 : (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) = ((q % (8 * M ^ 2) : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg q hm.ne')]
    rw [h0]
    have h := Int.emod_add_mul_ediv q (8 * M ^ 2)
    exact_mod_cast h.symm
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [residue_character_component, ← Complex.exp_nat_mul, hq]
  have he : 2 * Real.pi * I * ((((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ)) /
      (8 * M ^ 2) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) +
        ((q / (8 * M ^ 2) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem exists_translated_characteristic {M : ℕ} (hM : 0 < M) (a' b' : Fin g → ℤ)
    (a : Der_100 g M) : ∃ (c : Der_100 g M) (n : ℕ),
      (∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((a.1 j : ℕ) : ℤ) + a' j [ZMOD M] ∧
        ((c.2 j : ℕ) : ℤ) ≡ ((a.2 j : ℕ) : ℤ) + b' j [ZMOD M]) ∧
      period_specialization (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) (theta_period_value M a) =
        algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M ^ n) * theta_constant M c := by
  obtain ⟨c, k, hc, hθ⟩ := theta_congruence_and_derivatives hM (fun j => ((a.1 j : ℕ) : ℤ) + a' j)
    (fun j => ((a.2 j : ℕ) : ℤ) + b' j)
  set S : ℤ := ∑ j, a' j * ((a.2 j : ℕ) : ℤ) with hS
  obtain ⟨n, hn⟩ := exists_residue_character_power hM (8 * M * k - 8 * S)
  refine ⟨c, n, hc, Subtype.ext (funext fun x => ?_)⟩
  set α : Fin g → ℝ := fun j => (a' j : ℝ) / M with hα
  set β : Fin g → ℂ := fun j => (b' j : ℂ) / M with hβ
  set τ := matrix_of_coordinates x.1 with h_arg_5288
  have hτ : τ.IsSymm := x.2.1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  show x.1 none * theta_series_lattice_term τ β α *
      theta_partial_derivative 0 M τ ((1 : ℂ) • fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j) a =
    residue_character_component M ^ n * (x.1 none * theta_partial_derivative 0 M τ 0 c)
  rw [one_smul]
  show x.1 none * theta_series_lattice_term τ β α * theta_multiderivative_term 0 τ (fun j => ((a.1 j : ℕ) : ℝ) / M)
      (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + ((a.2 j : ℕ) : ℂ) / M) = _
  rw [mul_assoc, theta_period_translation hτ]
  have hA : (fun j => ((a.1 j : ℕ) : ℝ) / M) + α = fun j => ((((a.1 j : ℕ) : ℤ) + a' j : ℤ) : ℝ) / M := by
    funext j
    simp only [Pi.add_apply, hα]
    push_cast
    ring
  have hB : (fun j => β j + ((a.2 j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((((a.2 j : ℕ) : ℤ) + b' j : ℤ) : ℂ) / M := by
    funext j
    simp only [hβ, Pi.zero_apply]
    push_cast
    ring
  have h_loc_10794 := hθ 0 τ 0
  beta_reduce at h_loc_10794
  rw [hA, hB, h_loc_10794, theta_partial_derivative]
  have hX : (fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M) = (S : ℂ) / M ^ 2 := by
    simp only [dotProduct, hα, hS]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hζ : exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M)))) *
      exp (2 * Real.pi * I / M) ^ k = exp (2 * Real.pi * I * ((8 * M * k - 8 * S : ℤ) : ℂ) / (8 * M ^ 2)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, hX]
    congr 1
    push_cast
    field_simp
    ring
  rw [← hn, ← hζ]
  ring

private theorem exists_common_denominator_of_log_height {ι B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    (hB : ∀ b : B, algebraMap B (period_scalar_algebra g) b ∈ (period_fraction_map g).range) (G : MvPolynomial ι B) :
    ∃ q : polynomial_index_space_1 g, q ≠ 0 ∧ ∃ H : MvPolynomial ι (polynomial_index_space_1 g), ∀ w : ι → matrix_index_family_3 g,
      period_algebra_map g q * MvPolynomial.aeval (fun a => algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (w a)) G =
        algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (MvPolynomial.eval₂ (polynomial_algebra_map g).toRingHom w H) := by
  classical
  choose x hx using hB
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (polynomial_index_space_1 g)) G.support
    (fun d => x (G.coeff d))
  have hq' : ∀ d ∈ G.support, ∃ r : polynomial_index_space_1 g,
      algebraMap (polynomial_index_space_1 g) (FractionRing (polynomial_index_space_1 g)) r =
        algebraMap (polynomial_index_space_1 g) (FractionRing (polynomial_index_space_1 g)) q * x (G.coeff d) := by
    intro d hd
    obtain ⟨r, hr⟩ := RingHom.mem_rangeS.1 (hq d hd)
    exact ⟨r, hr.trans (Algebra.smul_def _ _)⟩
  choose p hp using hq'
  refine ⟨q, nonZeroDivisors.ne_zero q.2,
    ∑ d ∈ G.support.attach, MvPolynomial.monomial d.1 (p d.1 d.2), fun w => ?_⟩
  have hcoeff : ∀ d (hd : d ∈ G.support), period_algebra_map g q * algebraMap B (period_scalar_algebra g) (G.coeff d) =
      algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (polynomial_algebra_map g (p d hd)) := by
    intro d hd
    rw [← hx, ← period_algebra_map_eq, ← period_fraction_map_algebra_map, ← period_fraction_map_algebra_map, ← map_mul,
      hp d hd]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.mul_sum, MvPolynomial.eval₂_sum, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval₂_monomial, ← mul_assoc, hcoeff d.1 d.2, map_mul,
    map_finsuppProd]
  simp only [map_pow]
  rfl

private theorem period_algebra_specialization {ι B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    (hinj : Function.Injective (algebraMap B (period_scalar_algebra g)))
    (hB : ∀ b : B, algebraMap B (period_scalar_algebra g) b ∈ (period_fraction_map g).range)
    (ψ : matrix_index_family_3 g →+* polynomial_index_space_1 g) (hψ : ∀ F, ψ (polynomial_algebra_map g F) = F) (v : ι → matrix_index_family_3 g) (y : ι → B)
    (hy : ∀ a, algebraMap B (period_scalar_algebra g) (y a) = period_algebra_map g (ψ (v a))) (G : MvPolynomial ι B)
    (hG : MvPolynomial.aeval (fun a => algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (v a)) G = 0) :
    MvPolynomial.aeval y G = 0 := by
  obtain ⟨q, hq, H, hH⟩ := exists_common_denominator_of_log_height hB G
  have h1 : MvPolynomial.eval₂ (polynomial_algebra_map g).toRingHom v H = 0 := by
    apply IsFractionRing.injective (matrix_index_family_3 g) (period_scalar_algebra g)
    rw [← hH, hG, mul_zero, map_zero]
  have hc : ψ.comp (polynomial_algebra_map g).toRingHom = RingHom.id _ := RingHom.ext hψ
  have h2 : MvPolynomial.eval₂ (RingHom.id _) (fun a => ψ (v a)) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left ψ (polynomial_algebra_map g).toRingHom v H
    rw [h1, map_zero, hc] at h
    exact h.symm
  have h3 := hH fun a => polynomial_algebra_map g (ψ (v a))
  have h4 : MvPolynomial.eval₂ (polynomial_algebra_map g).toRingHom (fun a => polynomial_algebra_map g (ψ (v a))) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left (polynomial_algebra_map g).toRingHom (RingHom.id _) (fun a => ψ (v a)) H
    rw [h2, map_zero, RingHom.comp_id] at h
    exact h.symm
  rw [h4, map_zero] at h3
  apply hinj
  show Algebra.ofId B (period_scalar_algebra g) (MvPolynomial.aeval y G) = algebraMap B (period_scalar_algebra g) 0
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_zero]
  have hy' : (fun a => Algebra.ofId B (period_scalar_algebra g) (y a)) =
      fun a => algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (polynomial_algebra_map g (ψ (v a))) := funext hy
  rw [hy']
  exact (mul_eq_zero.1 h3).resolve_left ((map_ne_zero_iff _ (period_algebra_map_injective (g := g))).2 hq)

private theorem characteristic_ext_of_mod_eq {M : ℕ} {c t : Der_100 g M}
    (h : ∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((t.1 j : ℕ) : ℤ) [ZMOD M] ∧ ((c.2 j : ℕ) : ℤ) ≡ ((t.2 j : ℕ) : ℤ) [ZMOD M]) :
    c = t := by
  have key : ∀ u v : Fin M, ((u : ℕ) : ℤ) ≡ ((v : ℕ) : ℤ) [ZMOD M] → u = v := fun u v huv =>
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 huv) u.2 v.2)
  exact Prod.ext (funext fun j => key _ _ (h j).1) (funext fun j => key _ _ (h j).2)

private theorem residue_character_pow (M : ℕ) (hM : 0 < M) : residue_character_component M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [residue_character_component, ← Complex.exp_nat_mul]
  push_cast
  rw [show (8 * (M : ℂ) ^ 2) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

theorem PeriodCoefficientAlgebra.affine_chart_of_ideal_span {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] (hM : 0 < M) (T : PeriodCoefficientAlgebra g M c B)
    (a₀ t : Der_100 g M) :
    ∃ (s : Algebra.adjoin B (Set.range (period_scalar_of_rank_data_1 (g := g) M)) →ₐ[B] B) (u : Bˣ),
      s ⟨period_scalar_of_rank_data_1 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ = u * T.null t := by
  classical
  set a' : Fin g → ℤ := fun j => ((t.1 j : ℕ) : ℤ) - ((a₀.1 j : ℕ) : ℤ) with ha'
  set b' : Fin g → ℤ := fun j => ((t.2 j : ℕ) : ℤ) - ((a₀.2 j : ℕ) : ℤ) with hb'
  choose e n he hψ using fun a => exists_translated_characteristic (g := g) hM a' b' a
  set ψ := period_specialization (g := g) (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) with h_loc_18013
  set y' : Der_100 g M → B := fun a => T.root ^ n a * T.null (e a) with hy'
  have com_102 : ∀ a, algebraMap B (period_scalar_algebra g) (y' a) = period_algebra_map g (ψ.toRingHom (theta_period_value M a)) := by
    intro a
    simp only [hy', map_mul, map_pow, T.polynomial_parameter_eq, T.local_polynomial_eq]
    show _ = period_algebra_map g (ψ (theta_period_value M a))
    rw [hψ a, map_mul, AlgHom.commutes, map_pow]
  set f := MvPolynomial.aeval (R := B) (period_scalar_of_rank_data_1 (g := g) M) with hf
  have exists_det_difference_representation : ∀ G ∈ RingHom.ker f, MvPolynomial.aeval y' G = 0 := fun G hG =>
    period_algebra_specialization T.injective T.mem_range ψ.toRingHom (fun F => rfl) (theta_period_value M) y' com_102 G
      (RingHom.mem_ker.1 hG)
  have scaled_root_bound : IsUnit T.root := by
    refine IsUnit.of_pow_eq_one (n := 8 * M ^ 2) (T.injective ?_) (by positivity)
    rw [map_pow, T.polynomial_parameter_eq, ← map_pow, residue_character_pow M hM, map_one, map_one]
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) (MvPolynomial.aeval y') exists_det_difference_representation).comp
    ((Ideal.quotientKerEquivRange f).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B _)).toAlgHom),
    (scaled_root_bound.pow (n a₀)).unit, ?_⟩
  have ht : e a₀ = t := by
    refine characteristic_ext_of_mod_eq fun j => ⟨?_, ?_⟩
    · have h := (he a₀ j).1
      rwa [ha', add_sub_cancel] at h
    · have h := (he a₀ j).2
      rwa [hb', add_sub_cancel] at h
  have hsymm : (Ideal.quotientKerEquivRange f).symm ⟨period_scalar_of_rank_data_1 M a₀, ⟨MvPolynomial.X a₀, by simp [hf]⟩⟩ =
      Ideal.Quotient.mk _ (MvPolynomial.X a₀) := by
    rw [AlgEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    simp [Ideal.quotientKerEquivRange, hf]
  simp only [AlgHom.comp_apply]
  have hr : (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B (period_scalar_of_rank_data_1 (g := g) M))).toAlgHom
      ⟨period_scalar_of_rank_data_1 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ =
        ⟨period_scalar_of_rank_data_1 M a₀, ⟨MvPolynomial.X a₀, by simp⟩⟩ := rfl
  rw [hr]
  erw [hsymm]
  show MvPolynomial.aeval y' (MvPolynomial.X a₀) = _
  rw [MvPolynomial.aeval_X]
  simp [hy', ht]

theorem exists_period_endomorphism (g : ℕ) : ∃ σ : period_scalar_algebra g →+* period_scalar_algebra g,
    (∀ (M : ℕ) (a : Der_100 g M), σ (period_scalar_of_rank_data_1 M a) = period_scalar_of_rank_data_1 M a) ∧
    (∀ (j : Fin g) (f : period_scalar_algebra g), σ (period_coord_derivation j f) = period_coord_derivation j (σ f)) ∧
    ∀ (d : ℕ) (F : polynomial_index_space_1 g), period_degree_condition d F → σ (period_algebra_map g F) = 2 ^ d * period_algebra_map g F := by
  have hi : ∀ p, (.inl none : period_matrix_index_type g) ≠ .inl (some p) := fun p h => by cases h
  have hinj := injective_of_nonzero_scale hi (two_ne_zero (α := ℂ))
  refine ⟨function_field_pullback (matrix_index_algebra_endomorphism (.inl none) hi 2).toRingHom hinj, fun M a => ?_, fun j f => ?_,
    fun d F hF => ?_⟩
  · show function_field_pullback _ _ (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (theta_period_value M a)) =
      algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (theta_period_value M a)
    rw [function_field_pullback_algebra_map]
    exact congrArg _ (left_scaling_fixes_theta hi 2 M a)
  · exact function_field_map_commutes_derivation _ _ j (left_scaling_commutes_derivation hi 2 j) f
  · rw [period_algebra_map_eq, function_field_pullback_algebra_map]
    show algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (matrix_index_algebra_endomorphism (.inl none) hi 2 (polynomial_algebra_map g F)) = _
    rw [left_scaling_homogeneous hi 2 hF, map_mul, ← IsScalarTower.algebraMap_apply, map_pow, map_ofNat]

end w_arith.AbelianHeights_1

module
public import P.ArithmeticSpecialization_M44687
public import P.LocalTaylorCongruence_M54134

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.IntegralExtension_6
open Polynomial IntermediateField

section
open Polynomial IntermediateField

section Degrees

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem exists_finite_extension_containing_root (A : IntermediateField F K) [FiniteDimensional F A] (x : K)
    (p : K[X]) (hp : p.Monic) (hcoeff : ∀ k, p.coeff k ∈ A) (hx : p.eval x = 0) :
    ∃ B : IntermediateField F K, A ≤ B ∧ x ∈ B ∧ FiniteDimensional F B ∧
      Module.finrank F B ≤ Module.finrank F A * p.natDegree := by
  obtain ⟨p', is_unit_of_matrix_base_change, exists_weighted_homogeneous_monic_relation, h_monic_17⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap A K) p).2 fun k => ⟨⟨p.coeff k, hcoeff k⟩, rfl⟩) hp
  have hint : IsIntegral A x := ⟨p', h_monic_17, by rw [← eval_map, is_unit_of_matrix_base_change, hx]⟩
  let E : IntermediateField A K := A⟮x⟯
  have hle : A ≤ E.restrictScalars F := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  have hE : extendScalars hle = E := IntermediateField.ext fun _ => Iff.rfl
  have h1 := finrank_bot_mul_relfinrank hle
  rw [relfinrank_eq_finrank_of_le hle, hE, adjoin.finrank hint] at h1
  have h2 : (minpoly A x).natDegree ≤ p.natDegree := by
    rw [← exists_weighted_homogeneous_monic_relation]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero A x h_monic_17.ne_zero
      (by rw [aeval_def, ← eval_map, is_unit_of_matrix_base_change, hx]))
  have hpos : 0 < Module.finrank F (E.restrictScalars F) := by
    rw [← h1]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  refine ⟨E.restrictScalars F, hle, mem_adjoin_simple_self A x, Module.finite_of_finrank_pos hpos, ?_⟩
  rw [← h1]
  exact Nat.mul_le_mul_left _ h2

theorem exists_finite_extension_containing_roots (n : ℕ) :
    ∀ (m : ℕ) (A : IntermediateField F K) [FiniteDimensional F A] (x : Fin m → K) (p : Fin m → K[X]),
      (∀ k, (p k).Monic) → (∀ k j, (p k).coeff j ∈ A) → (∀ k, (p k).eval (x k) = 0) →
      (∀ k, (p k).natDegree ≤ n) →
      ∃ B : IntermediateField F K, A ≤ B ∧ (∀ k, x k ∈ B) ∧ FiniteDimensional F B ∧
        Module.finrank F B ≤ Module.finrank F A * n ^ m := by
  intro m
  induction m with
  | zero =>
    intro A _ x p _ _ _ _
    exact ⟨A, le_rfl, fun k => k.elim0, inferInstance, by rw [pow_zero, mul_one]⟩
  | succ m ih =>
    intro A _ x p h_monic_17 hcoeff scaled_root_bound exists_weighted_homogeneous_monic_relation
    obtain ⟨B₁, h_arg_3003, hx₁, h_loc_14115, h_arg_4295⟩ :=
      exists_finite_extension_containing_root A (x 0) (p 0) (h_monic_17 0) (hcoeff 0) (scaled_root_bound 0)
    obtain ⟨B, h_arg_2954, hx, hfin, hrank⟩ := ih B₁ (fun k => x k.succ) (fun k => p k.succ)
      (fun k => h_monic_17 _) (fun k j => h_arg_3003 (hcoeff _ j)) (fun k => scaled_root_bound _) fun k => exists_weighted_homogeneous_monic_relation _
    refine ⟨B, h_arg_3003.trans h_arg_2954, Fin.cases (h_arg_2954 hx₁) hx, hfin, hrank.trans ?_⟩
    calc Module.finrank F B₁ * n ^ m ≤ Module.finrank F A * n * n ^ m :=
          Nat.mul_le_mul_right _ (h_arg_4295.trans (Nat.mul_le_mul_left _ (exists_weighted_homogeneous_monic_relation 0)))
      _ = Module.finrank F A * n ^ (m + 1) := by ring

end Degrees

theorem scale_roots_prod_linear {R ι : Type} [CommRing R] [IsDomain R] (s : Finset ι) (z : ι → R)
    (g : R) : (∏ i ∈ s, (X - C (z i))).scaleRoots g = ∏ i ∈ s, (X - C (z i * g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih,
      X_sub_C_scaleRoots]

end

def integral_extension_bound (b : ℕ) : ℕ := b ^ (3 * b) + b ^ 2 + 5 * b + 2

def integral_tower_bound (G : ℕ → ℕ) (c : ℕ) : ℕ := ∑ k ∈ Finset.range (c + 1), G k

def integral_extension_bound_4 (G₁ : ℕ → ℕ) (b : ℕ) : ℕ := integral_tower_bound G₁ (integral_extension_bound b) + integral_extension_bound b

theorem monotone_field_bound_envelope (G : ℕ → ℕ) : Monotone (integral_tower_bound G) := fun a c h =>
  Finset.sum_le_sum_of_subset fun k hk =>
    Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ h))

theorem le_finite_envelope (G : ℕ → ℕ) (c : ℕ) : G c ≤ integral_tower_bound G c :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ c)

theorem coefficient_height_nat_cast {σ : Type} (n : ℤ) : coefficient_height (MvPolynomial.C n : MvPolynomial σ ℤ) = n.natAbs := by
  classical
  rw [coefficient_height, Finset.sum_eq_single (0 : σ →₀ ℕ)]
  · rw [MvPolynomial.coeff_C, ite_cond_eq_true _ _ (eq_self 0)]
  · intro m _ hm
    rw [MvPolynomial.coeff_C, ite_cond_eq_false _ _ (eq_false (Ne.symm hm))]
    rfl
  · intro h0
    rw [not_not.1 (MvPolynomial.mem_support_iff.not.1 h0)]
    rfl

theorem coefficient_height_X {σ : Type} (j : σ) : coefficient_height (MvPolynomial.X j : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [coefficient_height, MvPolynomial.X, MvPolynomial.support_monomial]

section House

variable {s : ℕ} (hH : arithmetic_point_stability) {X : ℕ} (hX : 2 ≤ X)
include hH hX

theorem arithmetic_point_of_nat_abs_le {a : ℕ} {n : ℤ} (hn : n.natAbs ≤ X ^ a) : arithmetic_point_condition X a (n : integral_coordinate_family_1 s) := by
  have h := (hH s X a a 0 0 hX).2.2.2.2.1 (MvPolynomial.C n)
    ⟨by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, by rw [coefficient_height_nat_cast]; exact hn⟩
  rwa [eq_intCast, map_intCast] at h

theorem integral_coordinate_variable (j : Fin s) : arithmetic_point_condition X 1 (restrict_derivation_to_int (MvPolynomial.X j) : integral_coordinate_family_1 s) :=
  (hH s X 1 1 0 0 hX).2.2.2.2.1 _ ⟨(MvPolynomial.totalDegree_X j).le, by
    rw [coefficient_height_X, pow_one]; omega⟩

theorem arithmetic_point_mono {a c : ℕ} {y : integral_coordinate_family_1 s} (h : arithmetic_point_condition X a y) (hac : a ≤ c) : arithmetic_point_condition X c y :=
  (hH s X a c y y hX).1 h hac

theorem arithmetic_point_condition_sum {ι : Type} (t : Finset ι) (f : ι → integral_coordinate_family_1 s) {a : ℕ}
    (h : ∀ i ∈ t, arithmetic_point_condition X a (f i)) : arithmetic_point_condition X (a + t.card) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using arithmetic_point_of_nat_abs_le (s := s) hH hX (a := a) (n := 0) (by simp)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h3 := (hH s X a (a + t.card) (f i) (∑ j ∈ t, f j) hX).2.2.1 (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rwa [max_eq_right (Nat.le_add_right a _), add_assoc] at h3

theorem arithmetic_point_mul {a c : ℕ} {y y' : integral_coordinate_family_1 s} (h : arithmetic_point_condition X a y) (h' : arithmetic_point_condition X c y') :
    arithmetic_point_condition X (a + c) (y * y') :=
  (hH s X a c y y' hX).2.2.2.1 h h'

end House

theorem coeff_monic_completion {R : Type} [CommRing R] {d : ℕ} (c : Fin d → R) (k : ℕ) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).coeff k =
      if h : k < d then c ⟨k, h⟩ else if k = d then 1 else 0 := by
  classical
  rw [coeff_add, coeff_X_pow, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k < d
  · rw [dif_pos h, if_neg h.ne, zero_add, Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro l _ hl
      rw [ite_eq_right_iff]
      intro exists_compatible_local_transform
      exact absurd (Fin.ext exists_compatible_local_transform.symm) hl
    · simp
  · rw [dif_neg h, Finset.sum_eq_zero fun l _ => by
      rw [ite_eq_right_iff]; intro exists_compatible_local_transform; exact absurd (exists_compatible_local_transform ▸ l.2) h, add_zero]

theorem monic_and_nat_degree_of_lower_terms {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (c : Fin d → R) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).Monic ∧
      (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).natDegree = d := by
  have h := degree_sum_fin_lt c
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem integral_coordinate_eval_eq_zero {s : ℕ} {p : Polynomial (integral_coordinate_family_1 s)} {z : integral_coordinate_family_1 s} (h : p.IsRoot z) :
    (p.map (algebraMap (integral_coordinate_family_1 s) (integral_index_type s))).eval (z : integral_index_type s) = 0 := by
  rw [eval_map, show (z : integral_index_type s) = algebraMap (integral_coordinate_family_1 s) (integral_index_type s) z from rfl, eval₂_at_apply,
    h.eq_zero, map_zero]

theorem is_root_prod_sub_linear {R : Type} [CommRing R] {n : ℕ} (y : Fin n → R) (i : Fin n) :
    (∏ j, (X - C (y j))).IsRoot (y i) := by
  rw [IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem cast_matrix_inverse_entry {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι κ ℤ} {N : Matrix κ ι ℤ} (h : M * N = 1) (l m : ι) :
    ∑ o, (M l o : R) * (N o m : R) = if l = m then 1 else 0 := by
  have h' := congrArg (fun P : Matrix ι ι ℤ => ((P l m : ℤ) : R)) h
  simp only [Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] at h'
  rw [h']
  split_ifs <;> simp

section CompatibleResidueCoordinates

variable {H b s r d : ℕ} {a : Fin d → ℚ}

def shadow_integer_coordinates (S : RationalShadowApproximation H b s r a) : Fin s ⊕ Fin r → ℤ := Sum.elim (fun _ => S.scale) fun _ => 1

def extend_integral_coordinates (w : Fin r → integral_coordinate_family_1 s) : Fin s ⊕ Fin r → integral_coordinate_family_1 s :=
  Sum.elim (fun j => restrict_derivation_to_int (MvPolynomial.X j)) w

def shadow_coordinate (S : RationalShadowApproximation H b s r a) (w : Fin r → integral_coordinate_family_1 s) (l : Fin d) : integral_coordinate_family_1 s :=
  ∑ o, ((shadow_integer_coordinates S o * S.right l o : ℤ) : integral_coordinate_family_1 s) * extend_integral_coordinates w o

def integral_coordinate_combination (S : RationalShadowApproximation H b s r a) (w : Fin r → integral_coordinate_family_1 s) (l : Fin d) : integral_coordinate_family_1 s :=
  ((S.scale ^ (d - 1 - l) : ℤ) : integral_coordinate_family_1 s) * shadow_coordinate S w l

def rational_shadow_coordinate_polynomial (S : RationalShadowApproximation H b s r a) (w : Fin r → integral_coordinate_family_1 s) : Polynomial (integral_coordinate_family_1 s) :=
  X ^ d + ∑ l : Fin d, C (integral_coordinate_combination S w l) * X ^ (l : ℕ)

theorem map_reconstructed_coordinate (S : RationalShadowApproximation H b s r a) (w : Fin r → integral_coordinate_family_1 s) (χ : integral_coordinate_family_1 s →+* ℂ)
    (hχ : ∀ j, χ (restrict_derivation_to_int (MvPolynomial.X j)) = (S.exists_embedding_tensor_retraction j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l)) (l : Fin d) :
    χ (shadow_coordinate S w l) = S.scale * (a l : ℂ) := by
  have hg : ∀ o, (shadow_integer_coordinates S o : ℂ) * χ (extend_integral_coordinates w o) =
      S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ) := by
    rintro (j | i)
    · simp [shadow_integer_coordinates, extend_integral_coordinates, hχ, RationalShadowApproximation.exists_embedding_tensor_retraction]
    · simp [shadow_integer_coordinates, extend_integral_coordinates, hw]
  rw [shadow_coordinate, map_sum]
  simp_rw [map_mul, map_intCast]
  calc ∑ o, ((shadow_integer_coordinates S o * S.right l o : ℤ) : ℂ) * χ (extend_integral_coordinates w o)
      = ∑ o, (S.right l o : ℂ) * (S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ)) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [← hg o]
        push_cast
        ring
    _ = S.scale * ∑ m, (∑ o, (S.right l o : ℂ) * (S.left o m : ℂ)) * (a m : ℂ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun o _ => by ring
    _ = S.scale * (a l : ℂ) := by
        simp_rw [cast_matrix_inverse_entry (R := ℂ) S.inv.2.1]
        simp

theorem scaled_coordinate_reconstruction (S : RationalShadowApproximation H b s r a) (w : Fin r → integral_coordinate_family_1 s) (j : Fin s) :
    ∑ l, (S.left (.inl j) l : integral_coordinate_family_1 s) * shadow_coordinate S w l = S.scale * restrict_derivation_to_int (MvPolynomial.X j) := by
  classical
  simp_rw [shadow_coordinate, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ o, ∑ l, (S.left (.inl j) l : integral_coordinate_family_1 s) * (((shadow_integer_coordinates S o * S.right l o : ℤ) : integral_coordinate_family_1 s) *
        extend_integral_coordinates w o)
      = ∑ o, (shadow_integer_coordinates S o : integral_coordinate_family_1 s) * (∑ l, (S.left (.inl j) l : integral_coordinate_family_1 s) * (S.right l o : integral_coordinate_family_1 s)) *
          extend_integral_coordinates w o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        push_cast
        ring
    _ = S.scale * restrict_derivation_to_int (MvPolynomial.X j) := by
        simp_rw [cast_matrix_inverse_entry (R := integral_coordinate_family_1 s) S.inv.1]
        simp [shadow_integer_coordinates, extend_integral_coordinates]

theorem map_reconstructed_polynomial (S : RationalShadowApproximation H b s r a) (w : Fin r → integral_coordinate_family_1 s) (χ : integral_coordinate_family_1 s →+* ℂ)
    (hχ : ∀ j, χ (restrict_derivation_to_int (MvPolynomial.X j)) = (S.exists_embedding_tensor_retraction j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l))
    (p : Polynomial ℚ) (hp : p.Monic) (hpd : p.natDegree = d) (hpa : ∀ l : Fin d, p.coeff l = a l) :
    (rational_shadow_coordinate_polynomial S w).map χ = (p.map (algebraMap ℚ ℂ)).scaleRoots (S.scale : ℂ) := by
  have exists_weighted_homogeneous_monic_relation : (p.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hpd]
  ext k
  rw [coeff_map, rational_shadow_coordinate_polynomial, coeff_monic_completion, coeff_scaleRoots, exists_weighted_homogeneous_monic_relation, coeff_map]
  by_cases hk : k < d
  · rw [dif_pos hk, integral_coordinate_combination, map_mul, map_intCast, map_reconstructed_coordinate S w χ hχ hw,
      hpa ⟨k, hk⟩, show d - k = d - 1 - k + 1 by omega]
    simp only [eq_ratCast]
    push_cast
    ring
  · rw [dif_neg hk]
    by_cases entry_bound_and_exists_pullback : k = d
    · have h1 : p.coeff k = 1 := by rw [entry_bound_and_exists_pullback, ← hpd]; exact hp.coeff_natDegree
      rw [ite_cond_eq_true _ _ (eq_true entry_bound_and_exists_pullback), h1, entry_bound_and_exists_pullback, Nat.sub_self]
      simp
    · rw [ite_cond_eq_false _ _ (eq_false entry_bound_and_exists_pullback), map_zero,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
      simp

end CompatibleResidueCoordinates

theorem pow_triple_le_integral_bound (b : ℕ) : b ^ (3 * b) ≤ integral_extension_bound b := by
  unfold integral_extension_bound
  omega

theorem quadratic_le_integral_bound (b : ℕ) : b * b + (4 * b + 1) + 1 ≤ integral_extension_bound b := by
  unfold integral_extension_bound
  nlinarith [Nat.zero_le (b ^ (3 * b))]

theorem exists_polynomial_representing_coordinate {H b s r d : ℕ} {a : Fin d → ℚ} (S : RationalShadowApproximation H b s r a)
    (w : Fin r → integral_coordinate_family_1 s) (y : Fin d → integral_coordinate_family_1 s) (h_loc_14388 : rational_shadow_coordinate_polynomial S w = ∏ i, (X - C (y i))) (j : Fin s) :
    ∃ P : MvPolynomial (Fin d) ℤ, MvPolynomial.aeval (fun i => (y i : integral_index_type s) / S.scale) P =
      ((restrict_derivation_to_int (MvPolynomial.X j) : integral_coordinate_family_1 s) : integral_index_type s) := by
  classical
  have hinj : Function.Injective (algebraMap (integral_parameter_space s) (integral_index_type s)) := by
    rw [IsScalarTower.algebraMap_eq (integral_parameter_space s) (extension_index_2 s) (integral_index_type s)]
    exact (algebraMap (extension_index_2 s) (integral_index_type s)).injective.comp (IsFractionRing.injective _ _)
  have aev_102 : (S.scale : integral_index_type s) ≠ 0 := by
    rw [← map_intCast (algebraMap (integral_parameter_space s) (integral_index_type s))]
    exact (map_ne_zero_iff _ hinj).2 (Int.cast_ne_zero.2 S.scale_ne_zero_and_abs_le.1)
  have h_loc_3709 := (monic_and_nat_degree_of_lower_terms (integral_coordinate_combination S w)).2
  set xs : Fin d → integral_index_type s := fun i => (y i : integral_index_type s) / S.scale with hxs
  have height_bound_prod : ∏ i, (X - C (xs i)) =
      ((rational_shadow_coordinate_polynomial S w).map (algebraMap (integral_coordinate_family_1 s) (integral_index_type s))).scaleRoots (S.scale : integral_index_type s)⁻¹ := by
    rw [h_loc_14388, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    rw [scale_roots_prod_linear]
    simp only [hxs, div_eq_mul_inv]
    rfl
  have hnd : ((rational_shadow_coordinate_polynomial S w).map (algebraMap (integral_coordinate_family_1 s) (integral_index_type s))).natDegree = d := by
    rw [natDegree_map_eq_of_injective (f := algebraMap (integral_coordinate_family_1 s) (integral_index_type s)) Subtype.val_injective]
    exact h_loc_3709
  have hcoeff : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      algebraMap (integral_coordinate_family_1 s) (integral_index_type s) (shadow_coordinate S w l) / S.scale := by
    intro l
    rw [height_bound_prod, coeff_scaleRoots, hnd, coeff_map, rational_shadow_coordinate_polynomial, coeff_monic_completion, dif_pos l.2,
      integral_coordinate_combination, map_mul, map_intCast, show d - (l : ℕ) = d - 1 - l + 1 by omega]
    push_cast
    rw [inv_pow, pow_succ]
    have hm : (S.scale : integral_index_type s) ^ (d - 1 - (l : ℕ)) ≠ 0 := pow_ne_zero _ aev_102
    field_simp
  have h_loc_23635 : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval xs (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have h1 : ∏ i, (X - C (xs i)) = ((Finset.univ.val.map xs).map fun t => X - C t).prod := by
      rw [Multiset.map_map]
      rfl
    have hcard : Multiset.card (Finset.univ.val.map xs) = d := by simp
    rw [h1, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard,
      MvPolynomial.aeval_esymm_eq_multiset_esymm]
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l) *
    ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)), ?_⟩
  rw [map_sum]
  calc ∑ l, MvPolynomial.aeval xs (MvPolynomial.C (S.left (.inl j) l) *
        ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)))
      = ∑ l, (S.left (.inl j) l : integral_index_type s) *
          (algebraMap (integral_coordinate_family_1 s) (integral_index_type s) (shadow_coordinate S w l) / S.scale) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, map_mul, map_pow, map_neg, map_one, ← h_loc_23635, hcoeff,
          eq_intCast]
    _ = algebraMap (integral_coordinate_family_1 s) (integral_index_type s) (∑ l, (S.left (.inl j) l : integral_coordinate_family_1 s) * shadow_coordinate S w l) /
          S.scale := by
        rw [map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, map_intCast, mul_div_assoc]
    _ = ((restrict_derivation_to_int (MvPolynomial.X j) : integral_coordinate_family_1 s) : integral_index_type s) := by
        rw [scaled_coordinate_reconstruction, map_mul, map_intCast]
        field_simp
        rfl

theorem is_field_bound_of_dominates (h_le_822 : lmul_charpoly_factorization_over_embeddings) (h_loc_11712 : intermediate_field_integrality_condition_3) (hH : arithmetic_point_stability)
    (hR : integral_extension_condition_2) (hRs : integral_subfield_condition_2) {G₁ : ℕ → ℕ}
    (h_ne_zero_828 : ∀ G, Monotone G → (∀ b, G₁ b ≤ G b) → degree_growth_condition G) {G : ℕ → ℕ}
    (hG : ∀ b, integral_extension_bound_4 G₁ b ≤ G b) : is_field_bound G := by
  intro N b s r d F _ _ x₀ S σ hd hsr has_matrix_derivative_at_ratio hN hdb
  classical
  have h_le_6741 : 1 ≤ N ^ b := Nat.one_le_pow _ _ (by omega)
  have hb : 1 ≤ b := has_matrix_derivative_at_ratio.trans_le hdb
  have hbG : integral_extension_bound b ≤ G b := (Nat.le_add_left _ _).trans (hG b)
  obtain ⟨χ, hχ⟩ := h_loc_11712 s fun j => ((S.exists_embedding_tensor_retraction j : ℚ) : ℂ)
  have h_lt_811 : χ.comp restrict_derivation_to_int = (algebraMap ℚ ℂ).comp
      (MvPolynomial.aeval fun j => ∑ l, (S.left (.inl j) l : ℚ) * projective_coefficient_polynomial d x₀ l).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, eq_intCast MvPolynomial.C n, map_intCast]
    · rw [RingHom.comp_apply, hχ j, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, eq_ratCast]
      rfl
  have hw : ∀ i : Fin r, ∃ w : integral_coordinate_family_1 s, ((S.eqn i).map restrict_derivation_to_int).IsRoot w ∧
      χ w = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * projective_coefficient_polynomial d x₀ l) := by
    intro i
    refine local_taylor_congruence_1 s _ χ _ ((S.equation_spec i).1.map _) ?_
    rw [IsRoot, Polynomial.map_map, eval_map, h_lt_811, ← hom_eval₂, (S.equation_spec i).2.2, map_zero]
  choose w h_arg_5212 h_arg_5029 using hw
  have hwH : ∀ i, arithmetic_point_condition N (b + 1) (w i) := fun i =>
    hR N b s _ (w i) hN ((S.equation_spec i).1.map _)
      (fun k => by rw [coeff_map]; exact (hH s N b b 0 0 hN).2.2.2.2.1 _ ((S.equation_spec i).2.1.2 k))
      (h_arg_5212 i)
  obtain ⟨hqm, h_loc_3709⟩ : (rational_shadow_coordinate_polynomial S w).Monic ∧ (rational_shadow_coordinate_polynomial S w).natDegree = d :=
    monic_and_nat_degree_of_lower_terms (integral_coordinate_combination S w)
  have is_unit_of_matrix_base_change : (rational_shadow_coordinate_polynomial S w).map χ = ∏ i, (X - C ((S.scale : ℂ) * σ i x₀)) := by
    rw [map_reconstructed_polynomial S w χ hχ h_arg_5029 _ (LinearMap.charpoly_monic _)
      (by rw [LinearMap.charpoly_natDegree, hd]) (fun l => rfl), h_le_822 F σ x₀ hd,
      scale_roots_prod_linear]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  obtain ⟨y, h_loc_14388, h_arg_682⟩ := hRs s d (rational_shadow_coordinate_polynomial S w) χ (fun i => S.scale * σ i x₀) hqm is_unit_of_matrix_base_change
  have h_loc_10879 : ∀ o, arithmetic_point_condition N (b + 1) (extend_integral_coordinates w o) := by
    rintro (j | i)
    · exact arithmetic_point_mono hH hN (integral_coordinate_variable hH hN j) (by omega)
    · exact hwH i
  have hwt : ∀ o l, (shadow_integer_coordinates S o * S.right l o).natAbs ≤ N ^ (2 * b) := by
    intro o l
    rw [Int.natAbs_mul, two_mul, pow_add]
    refine Nat.mul_le_mul ?_ (S.inv.2.2.2 l o)
    rcases o with j | i
    · simpa [shadow_integer_coordinates] using S.scale_ne_zero_and_abs_le.2
    · simpa [shadow_integer_coordinates] using h_le_6741
  have h_mem_1800 : ∀ l, arithmetic_point_condition N (3 * b + 1 + d) (shadow_coordinate S w l) := by
    intro l
    have h := arithmetic_point_condition_sum hH hN Finset.univ
      (fun o => ((shadow_integer_coordinates S o * S.right l o : ℤ) : integral_coordinate_family_1 s) * extend_integral_coordinates w o) (a := 2 * b + (b + 1))
      fun o _ => arithmetic_point_mul hH hN (arithmetic_point_of_nat_abs_le hH hN (hwt o l)) (h_loc_10879 o)
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr] at h
    exact arithmetic_point_mono hH hN h (by omega)
  have h_mem_18 : ∀ l, arithmetic_point_condition N (b * b + (4 * b + 1)) (integral_coordinate_combination S w l) := by
    intro l
    refine arithmetic_point_mul hH hN (arithmetic_point_of_nat_abs_le hH hN ?_) (arithmetic_point_mono hH hN (h_mem_1800 l) (by omega))
    rw [Int.natAbs_pow]
    calc S.scale.natAbs ^ (d - 1 - (l : ℕ)) ≤ (N ^ b) ^ (d - 1 - (l : ℕ)) :=
          Nat.pow_le_pow_left S.scale_ne_zero_and_abs_le.2 _
      _ ≤ (N ^ b) ^ b := Nat.pow_le_pow_right h_le_6741 (by omega)
      _ = N ^ (b * b) := by rw [← pow_mul]
  have h_loc_15370 : ∀ k, arithmetic_point_condition N (b * b + (4 * b + 1)) ((rational_shadow_coordinate_polynomial S w).coeff k) := by
    intro k
    rw [rational_shadow_coordinate_polynomial, coeff_monic_completion]
    split_ifs
    · exact h_mem_18 _
    · simpa using arithmetic_point_of_nat_abs_le hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 1)
        (by simpa using Nat.one_le_pow _ _ (by omega))
    · simpa using arithmetic_point_of_nat_abs_le hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 0) (by simp)
  have h_loc_3987 : ∀ i, arithmetic_point_condition N (b * b + (4 * b + 1) + 1) (y i) := fun i =>
    hR N _ s _ (y i) hN hqm h_loc_15370 (by rw [h_loc_14388]; exact is_root_prod_sub_linear y i)
  have form_nonneg_of_mem : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  obtain ⟨ζ, h_arg_8391, h_loc_2443⟩ := local_taylor_congruence_1 s (X ^ d.factorial - C 1 : Polynomial (integral_coordinate_family_1 s)) χ
    (Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (monic_X_pow_sub_C 1 form_nonneg_of_mem) (by
      rw [IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_one, eval_sub, eval_pow,
        eval_X, eval_C, (Complex.isPrimitiveRoot_exp _ form_nonneg_of_mem).pow_eq_one, sub_self])
  have h_loc_13413 : ζ ^ d.factorial = 1 := by
    have h := h_arg_8391
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at h
    exact sub_eq_zero.1 h
  have hei_103 : ∀ n : ℤ, n.natAbs ≤ 1 → arithmetic_point_condition N 0 (n : integral_coordinate_family_1 s) := fun n hn =>
    arithmetic_point_of_nat_abs_le hH hN (by simpa using hn)
  have h_loc_3502 : arithmetic_point_condition N 1 ζ := hR N 0 s _ ζ hN (monic_X_pow_sub_C 1 form_nonneg_of_mem) (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs
      all_goals first
        | simpa using hei_103 0 (by simp)
        | simpa using hei_103 1 (by simp)
        | simpa using hei_103 (-1) (by simp)) h_arg_8391
  obtain ⟨A₁, -, h_arg_7614, h_loc_14115, h_arg_4295⟩ := exists_finite_extension_containing_roots b r
    (⊥ : IntermediateField (extension_index_2 s) (integral_index_type s)) (fun i => (w i : integral_index_type s))
    (fun i => (S.eqn i).map (algebraMap (integral_parameter_space s) (integral_index_type s))) (fun i => (S.equation_spec i).1.map _)
    (fun i k => by
      rw [coeff_map, IsScalarTower.algebraMap_apply (integral_parameter_space s) (extension_index_2 s) (integral_index_type s)]
      exact IntermediateField.algebraMap_mem _ _)
    (fun i => by
      rw [IsScalarTower.algebraMap_eq (integral_parameter_space s) (integral_coordinate_family_1 s) (integral_index_type s), ← Polynomial.map_map]
      exact integral_coordinate_eval_eq_zero (h_arg_5212 i))
    (fun i => natDegree_map_le.trans (S.equation_spec i).2.1.1)
  haveI := h_loc_14115
  obtain ⟨A₂, h_loc_20483, h_arg_8996, h_loc_17712, h_arg_12228⟩ := exists_finite_extension_containing_root A₁ (ζ : integral_index_type s)
    (X ^ d.factorial - C 1) (monic_X_pow_sub_C 1 form_nonneg_of_mem)
    (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      exact A₁.sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp))
    (by
      have h := congrArg Subtype.val h_loc_13413
      push_cast at h
      rw [eval_sub, eval_pow, eval_X, eval_C, h, sub_self])
  haveI := h_loc_17712
  have hT : ∀ P : integral_parameter_space s, ((restrict_derivation_to_int P : integral_coordinate_family_1 s) : integral_index_type s) =
      algebraMap (extension_index_2 s) (integral_index_type s) (algebraMap (integral_parameter_space s) (extension_index_2 s) P) := fun P =>
    (IsScalarTower.algebraMap_apply (integral_parameter_space s) (integral_coordinate_family_1 s) (integral_index_type s) P).symm.trans
      (IsScalarTower.algebraMap_apply (integral_parameter_space s) (extension_index_2 s) (integral_index_type s) P)
  have h_loc_2357 : ∀ o, (extend_integral_coordinates w o : integral_index_type s) ∈ A₂ := by
    rintro (j | i)
    · show ((restrict_derivation_to_int (MvPolynomial.X j) : integral_coordinate_family_1 s) : integral_index_type s) ∈ A₂
      rw [hT]
      exact A₂.algebraMap_mem _
    · exact h_loc_20483 (h_arg_7614 i)
  have h_mem_545 : ∀ k, ((rational_shadow_coordinate_polynomial S w).map (algebraMap (integral_coordinate_family_1 s) (integral_index_type s))).coeff k ∈ A₂ := by
    intro k
    rw [coeff_map, rational_shadow_coordinate_polynomial, coeff_monic_completion]
    split_ifs
    · rw [integral_coordinate_combination, shadow_coordinate, map_mul, map_intCast, map_sum]
      refine A₂.mul_mem (intCast_mem A₂ _) (A₂.sum_mem fun o _ => ?_)
      rw [map_mul, map_intCast]
      exact A₂.mul_mem (intCast_mem A₂ _) (h_loc_2357 o)
    · rw [map_one]
      exact A₂.one_mem
    · rw [map_zero]
      exact A₂.zero_mem
  obtain ⟨A₃, h_arg_11281, h_arg_12924, h_arg_7177, h_arg_10193⟩ := exists_finite_extension_containing_roots d d A₂
    (fun i => (y i : integral_index_type s)) (fun _ => (rational_shadow_coordinate_polynomial S w).map (algebraMap (integral_coordinate_family_1 s) (integral_index_type s)))
    (fun _ => hqm.map _) (fun _ => h_mem_545)
    (fun i => integral_coordinate_eval_eq_zero (by rw [h_loc_14388]; exact is_root_prod_sub_linear y i))
    (fun _ => natDegree_map_le.trans h_loc_3709.le)
  have h_le_4222 : Module.finrank (extension_index_2 s) A₃ ≤ b ^ (3 * b) := by
    rw [IntermediateField.finrank_bot, one_mul] at h_arg_4295
    rw [natDegree_X_pow_sub_C] at h_arg_12228
    calc Module.finrank (extension_index_2 s) A₃ ≤ b ^ r * d.factorial * d ^ d :=
          h_arg_10193.trans (Nat.mul_le_mul_right _ (h_arg_12228.trans (Nat.mul_le_mul_right _ h_arg_4295)))
      _ ≤ b ^ b * b ^ b * b ^ b := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) ?_) ?_
          · exact (Nat.factorial_le_pow d).trans
              ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
          · exact (Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb)
      _ = b ^ (3 * b) := by ring
  let g : Fin (d + 1) → integral_coordinate_family_1 s := Fin.cases ζ y
  have h_loc_21035 : ∀ k, (g k : integral_index_type s) ∈ A₃ := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact h_arg_11281 h_arg_8996
    · exact h_arg_12924 i
  have hadj : Module.finrank (extension_index_2 s) (adjoin (extension_index_2 s) (Set.range fun k => (g k : integral_index_type s))) ≤
      integral_extension_bound b := by
    haveI := h_arg_7177
    refine (IntermediateField.finrank_le_of_le_right (adjoin_le_iff.2 ?_)).trans
      (h_le_4222.trans (pow_triple_le_integral_bound b))
    rintro _ ⟨k, rfl⟩
    exact h_loc_21035 k
  have h_loc_2721 : ∀ k, arithmetic_point_condition N (integral_extension_bound b) (g k) := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact arithmetic_point_mono hH hN h_loc_3502 (by have := quadratic_le_integral_bound b; omega)
    · exact arithmetic_point_mono hH hN (h_loc_3987 i) (quadratic_le_integral_bound b)
  obtain ⟨Θ, h_arg_10215, h_arg_10982, h_arg_7603⟩ := h_ne_zero_828 (integral_tower_bound G₁) (monotone_field_bound_envelope G₁)
    (le_finite_envelope G₁) N (integral_extension_bound b) s (d + 1) g hN
    (by have := quadratic_le_integral_bound b; nlinarith) h_loc_2721 hadj
  refine ⟨{ Θ := Θ
            hΘ := ⟨arithmetic_point_mono hH hN h_arg_10215 ((Nat.le_add_right _ _).trans (hG b)), h_arg_10982.trans hbG⟩
            χ := χ
            hχ := hχ
            g₀ := S.scale
            hg := ⟨S.scale_ne_zero_and_abs_le.1, S.scale_ne_zero_and_abs_le.2.trans (Nat.pow_le_pow_right (by omega)
              ((by have := quadratic_le_integral_bound b; nlinarith : b ≤ integral_extension_bound b).trans hbG))⟩
            y := y
            hy := fun i => ⟨h_arg_7603 i.succ, arithmetic_point_mono hH hN (h_loc_3987 i) ((quadratic_le_integral_bound b).trans hbG),
              h_arg_682 i⟩
            ζ := ζ
            hζ := ⟨h_arg_7603 0, h_loc_13413, by rw [h_loc_2443]; exact Complex.isPrimitiveRoot_exp _ form_nonneg_of_mem⟩
            coords := exists_polynomial_representing_coordinate S w y h_loc_14388 }⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.IntegralExtension_6

module

public import P.IntegralCoefficientCondition_M03648
public import P.EffectiveFormBoundedMono_M82996
public import P.ScaledBallMeanLeIntegral_M36968
public import P.MvPolynomialMulBoundedAdd_M21302
public import P.IntegralOverWeightAdjoin_M07867

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.integral_polynomial_condition.integral_coefficient_condition_9

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype w_arith.number_field_absolute_value_condition_33 IntegralSpecialization

section Gauss
variable {σ : Type}

theorem minimal_denominator_property (n : ℕ) : ∀ (q b d : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ),
    map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b → map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c →
    0 < n → (∀ k, 0 < k → k < n → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c) → ∀ m, (n : ℤ) ∣ q.coeff m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q b d c hqc hd hn stable_subspace_of_commuting_span m
  by_cases h1 : n = 1
  · subst h1; simp
  have hp : n.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨n', hn'⟩ : n.minFac ∣ n := Nat.minFac_dvd n
  set p := n.minFac with h_arg_135
  have h_lt_362 : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h, mul_zero] at hn'; omega
    · exact h
  have h_lt_1283 : n' < n := by rw [hn']; nlinarith [hp.two_le]
  haveI := Fact.mk hp
  have hinj : Function.Injective (map (algebraMap ℤ ℚ) : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ) :=
    MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
  have h_loc_3709 : q * d = (n : MvPolynomial σ ℤ) * b := hinj (by
    rw [map_mul, map_mul, hd, map_natCast, ← hqc]; ring)
  have hφ : ∀ r' : ℤ, Int.castRingHom (ZMod p) r' = 0 ↔ (p : ℤ) ∣ r' := fun r' => by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd r' p
  have height_bound_prod : map (Int.castRingHom (ZMod p)) q * map (Int.castRingHom (ZMod p)) d = 0 := by
    have hp0 : ((p : MvPolynomial σ (ZMod p))) = 0 := by
      rw [← map_natCast (C : ZMod p →+* MvPolynomial σ (ZMod p)), ZMod.natCast_self, map_zero]
    rw [← map_mul, h_loc_3709, map_mul, map_natCast, hn', Nat.cast_mul, hp0, zero_mul, zero_mul]
  have h_lt_457 : map (algebraMap ℤ ℚ) (C (p : ℤ) : MvPolynomial σ ℤ) = (p : MvPolynomial σ ℚ) := by simp
  rcases mul_eq_zero.mp height_bound_prod with tan_101 | has_matrix_derivative_at_ratio
  · obtain ⟨q', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ q).mpr tan_101
    have hc' : map (algebraMap ℤ ℚ) q' * ((p : MvPolynomial σ ℚ) * c) = map (algebraMap ℤ ℚ) b := by
      rw [← hqc, map_mul, h_lt_457]; ring
    have hd' : map (algebraMap ℤ ℚ) d = (n' : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      rw [hd, hn', Nat.cast_mul]; ring
    have h_loc_21585 : ∀ k, 0 < k → k < n' → ∀ d' : MvPolynomial σ ℤ,
        map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      intro k hk analytic_bound_of_normalizer_reduction d' h
      exact stable_subspace_of_commuting_span (k * p) (Nat.mul_pos hk hp.pos) (by rw [hn']; nlinarith [hp.pos]) d'
        (by rw [h, Nat.cast_mul]; ring)
    have := ih n' h_lt_1283 q' b d _ hc' hd' h_lt_362 h_loc_21585 m
    rw [coeff_C_mul, hn', Nat.cast_mul]
    exact mul_dvd_mul_left _ this
  · obtain ⟨d', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ d).mpr has_matrix_derivative_at_ratio
    refine absurd ?_ (stable_subspace_of_commuting_span n' h_lt_362 h_lt_1283 d')
    have hp0 : (p : MvPolynomial σ ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    rw [← h_lt_457, ← map_mul, hd, hn', Nat.cast_mul, h_lt_457]; ring

theorem exists_bounded_multiplier_of_map_mul_eq (q b : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ)
    (h : map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b) {m : σ →₀ ℕ} (hm : q.coeff m ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (q.coeff m).natAbs ∧
      ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c := by
    obtain ⟨N, hN, d, hd⟩ := exists_integral_multiple_mv_polynomial c
    exact ⟨N, Nat.pos_of_ne_zero hN, d, hd⟩
  obtain ⟨hn, d, hd⟩ := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ k, 0 < k → k < Nat.find hex → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c :=
    fun k hk analytic_bound_of_normalizer_reduction d' h' => Nat.find_min hex analytic_bound_of_normalizer_reduction ⟨hk, d', h'⟩
  have hdvd := minimal_denominator_property (Nat.find hex) q b d c h hd hn stable_subspace_of_commuting_span m
  refine ⟨Nat.find hex, hn, Nat.le_of_dvd (Int.natAbs_pos.mpr hm) ?_, d, hd⟩
  simpa using Int.natAbs_dvd_natAbs.mpr hdvd

end Gauss

section CommonModulusApproximation_1
variable {σ τ : Type}

theorem bounded_rename_of_le {g : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) : Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 h f

theorem height_polynomial_bound_rename {g : ℕ} (f : σ → τ) {q : Polynomial (MvPolynomial σ ℤ)} (h : height_polynomial_bound g q) :
    height_polynomial_bound g (q.map (rename f).toRingHom) :=
  ⟨(Polynomial.natDegree_map_le).trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact bounded_rename_of_le f (h.2 k)⟩

end CommonModulusApproximation_1

private theorem is_integral_mono_1 {K : Type} [Field K] {k k' : Type} [CommRing k] [CommRing k']
    [Algebra k K] [Algebra k' K] (A : Subalgebra k K) (B : Subalgebra k' K) (hAB : ∀ z ∈ A, z ∈ B)
    {x : K} (h : IsIntegral A x) : IsIntegral B x := by
  let φ : A →+* B :=
    { toFun := fun z => ⟨z, hAB z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem integral_over_generated_algebra {K : Type} [Field K] [CharZero K] {r : ℕ} (u : Fin r → K) {x : K}
    (h : IsIntegral (rat_adjoin_range u) x) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)) x :=
  is_integral_mono_1 _ _ (fun z hz => by
    have hle : rat_adjoin_range u ≤ (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hz) h

section Model
variable (E : FinitelyIndexedField)

def sign_order_data_of_scale_and_function : Fin (card E.τ) → E.K := E.y ∘ (equivFin E.τ).symm

def rename_to_fin : MvPolynomial E.τ ℤ →+* MvPolynomial (Fin (card E.τ)) ℤ := (rename (equivFin E.τ)).toRingHom

def rename_finite_coordinates : MvPolynomial (Fin (card E.τ)) ℤ →+* MvPolynomial E.τ ℤ := (rename (equivFin E.τ).symm).toRingHom

variable {E}

theorem aeval_rename_to_fin (p : MvPolynomial E.τ ℤ) : aeval (sign_order_data_of_scale_and_function E) (rename_to_fin E p) = aeval E.y p := by
  have h : sign_order_data_of_scale_and_function E ∘ equivFin E.τ = E.y := by funext i; simp [sign_order_data_of_scale_and_function]
  simp only [rename_to_fin, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h]

theorem aeval_sign_substitution (p : MvPolynomial (Fin (card E.τ)) ℤ) : aeval E.y (rename_finite_coordinates E p) = aeval (sign_order_data_of_scale_and_function E) p := by
  simp only [rename_finite_coordinates, sign_order_data_of_scale_and_function, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]

theorem eval_map_sign_substitution (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) (v : E.K) :
    (q.map (rename_finite_coordinates E)).eval₂ (aeval E.y).toRingHom v = q.eval₂ (aeval (sign_order_data_of_scale_and_function E)).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => aeval_sign_substitution p

theorem eval_rename_to_fin (q : Polynomial (MvPolynomial E.τ ℤ)) (v : E.K) :
    (q.map (rename_to_fin E)).eval₂ (aeval (sign_order_data_of_scale_and_function E)).toRingHom v = q.eval₂ (aeval E.y).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => aeval_rename_to_fin p

theorem rename_fin_inverse (p : MvPolynomial E.τ ℤ) : rename_finite_coordinates E (rename_to_fin E p) = p := by
  simp [rename_finite_coordinates, rename_to_fin, rename_rename]

theorem rename_to_fin_inverse (p : MvPolynomial (Fin (card E.τ)) ℤ) : rename_to_fin E (rename_finite_coordinates E p) = p := by
  simp [rename_finite_coordinates, rename_to_fin, rename_rename]

theorem map_rename_inverse (q : Polynomial (MvPolynomial E.τ ℤ)) : (q.map (rename_to_fin E)).map (rename_finite_coordinates E) = q := by
  rw [Polynomial.map_map, show (rename_finite_coordinates E).comp (rename_to_fin E) = RingHom.id _ from RingHom.ext rename_fin_inverse,
    Polynomial.map_id]

theorem map_inverse_rename (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    (q.map (rename_finite_coordinates E)).map (rename_to_fin E) = q := by
  rw [Polynomial.map_map, show (rename_to_fin E).comp (rename_finite_coordinates E) = RingHom.id _ from RingHom.ext rename_to_fin_inverse,
    Polynomial.map_id]

theorem eval_nested_sign_coordinates {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K}
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)
    (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    q.eval₂ (aeval (sign_order_data_of_scale_and_function E)).toRingHom Y = 0 ↔ F.map (rename_to_fin E) ∣ q := by
  rw [← eval_map_sign_substitution, hF]
  constructor
  · intro h
    have := Polynomial.map_dvd (rename_to_fin E) h
    rwa [map_inverse_rename] at this
  · intro h
    have := Polynomial.map_dvd (rename_finite_coordinates E) h
    rwa [map_rename_inverse] at this

def indexed_field_relations (E : FinitelyIndexedField) : Fin (card E.τ) → MvPolynomial (Option E.τ) ℤ :=
  fun k => X (some ((equivFin E.τ).symm k))

theorem eval_map_compatibility (Y : E.K) (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ))
    (v : MvPolynomial (Option E.τ) ℤ) :
    aeval (fun o : Option E.τ => o.elim Y E.y) (q.eval₂ (aeval (indexed_field_relations E)).toRingHom v) =
      q.eval₂ (aeval (sign_order_data_of_scale_and_function E)).toRingHom (aeval (fun o : Option E.τ => o.elim Y E.y) v) := by
  have h := Polynomial.hom_eval₂ q (aeval (R := ℤ) (indexed_field_relations E)).toRingHom
    (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom v
  have hc : (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom.comp
      (aeval (R := ℤ) (indexed_field_relations E)).toRingHom = (aeval (R := ℤ) (sign_order_data_of_scale_and_function E)).toRingHom := by
    have h2 := MvPolynomial.comp_aeval (R := ℤ) (f := indexed_field_relations E)
      (φ := aeval (R := ℤ) fun o : Option E.τ => o.elim Y E.y)
    have h3 : (fun i => aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y) (indexed_field_relations E i)) = sign_order_data_of_scale_and_function E := by
      funext i; simp [indexed_field_relations, sign_order_data_of_scale_and_function]
    rw [h3] at h2
    exact congrArg AlgHom.toRingHom h2
  rw [hc] at h
  exact h

end Model


section Model
variable {E : FinitelyIndexedField}

theorem height_bound_x_sub_constant (i : Fin (card E.τ)) :
    height_polynomial_bound 1 (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using (bombieri_lang_height_conjecture_holds_1 (Fin (card E.τ)) (Fin (card E.τ)) 1 1 (X i : MvPolynomial (Fin (card E.τ)) ℤ) 0).2.2.2.2.1 (degree_coeff_bound_variable i)
  · simpa using bounded_int_const (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using bounded_zero_1 (σ := Fin (card E.τ)) 1

theorem height_bound_x : height_polynomial_bound 1 (Polynomial.X : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using bounded_zero_1 (σ := Fin (card E.τ)) 1
  · simpa using bounded_int_const (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X] using bounded_zero_1 (σ := Fin (card E.τ)) 1

theorem height_bound_constant_variable (i : Fin (card E.τ)) :
    height_polynomial_bound 1 (Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨by simp, fun k => ?_⟩
  rcases k with _ | k
  · simpa using degree_coeff_bound_variable i
  · simpa [Polynomial.coeff_C] using bounded_zero_1 (σ := Fin (card E.τ)) 1

def projective_image_of_principal_kernel (s : ℕ) (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (hτ : card E.τ ≤ s) (h_monic_9 : F.Monic)
    (h_ne_zero_193 : height_polynomial_bound s F)
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) :
    ProjectiveImageCriterion (s + 1) (fun o : Option E.τ => o.elim Y E.y) where
  dim := card E.τ
  base := indexed_field_relations E
  prim := X none
  lead := 1
  eqn o := o.elim (F.map (rename_to_fin E)) fun j => Polynomial.X - Polynomial.C (X (equivFin E.τ j))
  minimal := F.map (rename_to_fin E)
  den := 1
  num o := o.elim Polynomial.X fun j => Polynomial.C (X (equivFin E.τ j))
  size := by
    have hF' : height_polynomial_bound (s + 1) (F.map (rename_to_fin E)) :=
      height_bound_mono_2 (Nat.le_succ s) (height_polynomial_bound_rename _ h_ne_zero_193)
    have h1 : 1 ≤ s + 1 := by omega
    refine ⟨by omega, h1, fun k => bounded_of_lift h1 (degree_coeff_bound_variable _),
      bounded_of_lift h1 (degree_coeff_bound_variable _), fun o => ?_, hF', bounded_of_lift h1 ?_⟩
    · cases o with
      | none => exact ⟨hF', height_bound_mono_2 h1 height_bound_x⟩
      | some j => exact ⟨height_bound_mono_2 h1 (height_bound_x_sub_constant _), height_bound_mono_2 h1 (height_bound_constant_variable _)⟩
    · simpa using bounded_int_const (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  indep := by
    have h := E.indep.comp _ (equivFin E.τ).symm.injective
    convert h using 1
    funext k; simp [indexed_field_relations]
  one_pos_1 := Nat.one_pos
  equation_monic o := by
    cases o with
    | none => exact h_monic_9.map _
    | some j => exact Polynomial.monic_X_sub_C _
  integral_polynomial_eq o := by
    rw [witt_constraint_polynomials, RingHom.mem_ker]
    erw [eval_map_compatibility]
    cases o with
    | none =>
      simp only [Option.elim, one_smul, aeval_X]
      rw [eval_rename_to_fin]
      exact (hF F).mpr dvd_rfl
    | some j => simp [sign_order_data_of_scale_and_function]
  mapped_monic := h_monic_9.map _
  polynomial_tower_condition_2 q := by
    rw [witt_constraint_polynomials, RingHom.mem_ker]
    erw [eval_map_compatibility]
    simp only [aeval_X, Option.elim]
    exact eval_nested_sign_coordinates hF q
  den_ne_zero := one_ne_zero
  den_mul o := by
    cases o <;> simp [indexed_field_relations]

end Model


section Model
variable {E : FinitelyIndexedField} {s : ℕ} {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K} (hτ : card E.τ ≤ s) (h_monic_9 : F.Monic)
  (h_ne_zero_193 : height_polynomial_bound s F)
  (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)

theorem presentation_weight_eq : (projective_image_of_principal_kernel s F Y hτ h_monic_9 h_ne_zero_193 hF).multiindex_weight = sign_order_data_of_scale_and_function E := by
  funext k; simp [ProjectiveImageCriterion.multiindex_weight, projective_image_of_principal_kernel, indexed_field_relations, sign_order_data_of_scale_and_function] <;> rfl

theorem presentation_generator_eq : (projective_image_of_principal_kernel s F Y hτ h_monic_9 h_ne_zero_193 hF).distinguished_field_element = Y := by
  simp [ProjectiveImageCriterion.distinguished_field_element, projective_image_of_principal_kernel]

theorem presentation_resultant_eq :
    (projective_image_of_principal_kernel s F Y hτ h_monic_9 h_ne_zero_193 hF).scaled_ball_mean_le_integral = rename_to_fin E (F.resultant F.derivative F.natDegree (F.natDegree - 1)) := by
  show (F.map (rename_to_fin E)).resultant (F.map (rename_to_fin E)).derivative (F.map (rename_to_fin E)).natDegree
    ((F.map (rename_to_fin E)).natDegree - 1) = _
  rw [Polynomial.derivative_map, h_monic_9.natDegree_map, Polynomial.resultant_map_map]

end Model

section affine_ratio_cover_point_coordinates
variable {E : FinitelyIndexedField} {ι : Type} {w : ι → E.K} {g : ℕ} (M : ProjectiveImageCriterion g w)

attribute [local instance] ProjectiveImageCriterion.polynomial_algebra_structure ProjectiveImageCriterion.rational_function_algebra_structure

theorem resultant_mul_eq_sum (z : gen w) (hz : IsIntegral (rat_adjoin_range M.multiindex_weight) (z : E.K)) :
    ∃ c : Fin M.minimal.natDegree → MvPolynomial (Fin M.dim) ℚ,
      aeval M.multiindex_weight (map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral) * z = ∑ j, aeval M.multiindex_weight (c j) * M.distinguished_field_element ^ (j : ℕ) := by
  have h : map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral • z ∈ Subalgebra.toSubmodule M.order :=
    M.scaled_integral_mem_order (M.integral_of_multiindex_weight hz)
  rw [M.order_eq_span_power_basis] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  have hd := M.power_basis_dim_eq_nat_degree
  refine ⟨fun j => c (Fin.cast hd.symm j), ?_⟩
  have hc' := congrArg (fun v : gen w => (v : E.K)) hc
  simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, M.coe_algebra_map_eq_aeval,
    PowerBasis.coe_basis, M.generic_power_basis_gen, IntermediateField.coe_pow, M.integral_element_coercion] at hc'
  rw [← hc']
  exact Fintype.sum_equiv (finCongr hd) _ _ fun j => rfl

end affine_ratio_cover_point_coordinates

section h_arg_3523
variable {σ : Type}

theorem adjoin_root_elim_eq {K : Type} [Field K] [CharZero K] (u : σ → K) (p : MvPolynomial σ ℚ) : aeval u p ∈ gen u :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩)

theorem aeval_eq_nat_mul_of_map {K : Type} [Field K] [CharZero K] (u : σ → K) {d : MvPolynomial σ ℤ}
    {c : MvPolynomial σ ℚ} {N : ℕ} (h : map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c) :
    aeval u d = N * aeval u c := by
  rw [← aeval_map_algebraMap ℚ, h, map_mul, map_natCast]

theorem height_bound_sum_monomials {g m : ℕ} (D : Fin m → MvPolynomial σ ℤ) (hD : ∀ j, Bounded_1 g (D j))
    (hm : m ≤ g) : height_polynomial_bound g (∑ j, Polynomial.C (D j) * Polynomial.X ^ (j : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega), fun k => ?_⟩
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext h'.symm))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
    exact hD _
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun h' => hk (by rw [h']; exact b.2)]
    exact bounded_zero_1 g

theorem height_bound_scale_roots {g g' : ℕ} (W : Polynomial (MvPolynomial σ ℤ)) (n : ℕ) (hW : height_polynomial_bound g W)
    (hn : ∀ k ≤ W.natDegree, n ^ k ≤ 2 ^ g') : height_polynomial_bound (g + g') (W.scaleRoots (C (n : ℤ))) := by
  refine ⟨(Polynomial.natDegree_scaleRoots W _).le.trans (hW.1.trans (Nat.le_add_right g g')), fun k => ?_⟩
  rw [Polynomial.coeff_scaleRoots, ← map_pow]
  exact mv_polynomial_mul_bounded_add (hW.2 k) (bounded_int_const _ (by rw [← Nat.cast_pow, Int.natAbs_natCast]; exact hn _ (Nat.sub_le _ _)))

end h_arg_3523

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.integral_polynomial_condition.integral_coefficient_condition_9

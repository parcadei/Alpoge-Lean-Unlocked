module
public import P.ModelLiftingPrinciples_M44629

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin.is_adapted_family
open NumberField Height Real Module Polynomial IntermediateField w_arith.V.EffectiveForm_1 Corollaries_1.Curves_1

namespace intermediate_field_bound_condition_4

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev subalgebra_to_adjoin (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem adjoin_map_comp_eq_aeval (t : K) :
    (algebraMap k⟮t⟯ K).comp (subalgebra_to_adjoin t) = (aeval t : k[X] →ₐ[k] K).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [subalgebra_to_adjoin]

theorem subalgebra_to_adjoin_injective {t : K} (ht : Transcendental k t) : Function.Injective (subalgebra_to_adjoin (k := k) t) := by
  intro a b hab
  have h := congrArg (algebraMap k⟮t⟯ K) hab
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, adjoin_map_comp_eq_aeval] at h
  exact (transcendental_iff_injective.mp ht) h

theorem aeval_map_adjoin_1 (t y : K) (G : k[X][X]) :
    aeval y (G.map (subalgebra_to_adjoin t)) = G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  rw [aeval_def, eval₂_map, adjoin_map_comp_eq_aeval]

theorem irreducible_map_adjoin_iff {t : K} (ht : Transcendental k t) (G : k[X][X]) :
    Irreducible (G.map (subalgebra_to_adjoin t)) ↔ Irreducible (G.map (algebraMap k[X] (RatFunc k))) := by
  have h : G.map (subalgebra_to_adjoin t) =
      mapEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv (G.map (algebraMap k[X] (RatFunc k))) := by
    rw [mapEquiv_apply, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun g => ?_
    simp [subalgebra_to_adjoin]
  rw [h]
  exact MulEquiv.irreducible_iff (mapEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv).toMulEquiv

theorem finrank_eq_minpoly_degree_of_generators {t y : K} (htop : k⟮t, y⟯ = ⊤) (hy : IsIntegral k⟮t⟯ y) :
    finrank k⟮t⟯ K = (minpoly k⟮t⟯ y).natDegree := by
  have h : k⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top, htop]
  rw [← IntermediateField.adjoin.finrank hy, h, IntermediateField.finrank_top']

end Field

variable {K : Type} [Field K] [Algebra ℚ K]

theorem irreducible_of_primitive_family {G : ℚ[X][X]} {t y : K} (hM : IntegralProjectiveFamily G t y) (hG : G.IsPrimitive) :
    Irreducible G := by
  rw [hG.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ),
    ← irreducible_map_adjoin_iff hM.transcendental]
  have hn : 0 < finrank ℚ⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional ℚ⟮t⟯ K := Module.finite_of_finrank_pos hn
  have hyi : IsIntegral ℚ⟮t⟯ y := IsIntegral.of_finite ℚ⟮t⟯ y
  have scaled_root_bound : aeval y (G.map (subalgebra_to_adjoin t)) = 0 := by rw [aeval_map_adjoin_1]; exact hM.root
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ⟮t⟯ y scaled_root_bound
  have exists_weighted_homogeneous_monic_relation : (G.map (subalgebra_to_adjoin t)).natDegree = (minpoly ℚ⟮t⟯ y).natDegree := by
    rw [natDegree_map_eq_of_injective (subalgebra_to_adjoin_injective hM.transcendental), hM.natDegree_eq,
      finrank_eq_minpoly_degree_of_generators hM.adjoin_eq hyi]
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    rw [hr, natDegree_zero] at exists_weighted_homogeneous_monic_relation
    exact (minpoly.natDegree_pos hyi).ne' exists_weighted_homogeneous_monic_relation.symm
  have hr1 : r.natDegree = 0 := by
    have h := natDegree_mul (minpoly.ne_zero hyi) hr0
    rw [← hr, exists_weighted_homogeneous_monic_relation] at h
    omega
  have hu : IsUnit r := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hr0, hr1]; rfl
  rw [hr]
  exact (irreducible_mul_isUnit hu).mpr (minpoly.irreducible hyi)

theorem degree_eq_extension_rank {G : ℚ[X][X]} {t y : K} (ht : Transcendental ℚ t) (htop : ℚ⟮t, y⟯ = ⊤)
    (hmo : G.Monic) (hG : Irreducible G) (scaled_root_bound : G.eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0) :
    G.natDegree = finrank ℚ⟮t⟯ K := by
  have hirr : Irreducible (G.map (subalgebra_to_adjoin t)) := (irreducible_map_adjoin_iff ht G).mpr
    ((hmo.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hG)
  have h_loc_7870 := hmo.map (subalgebra_to_adjoin t)
  have hr : aeval y (G.map (subalgebra_to_adjoin t)) = 0 := by rw [aeval_map_adjoin_1]; exact scaled_root_bound
  have hyi : IsIntegral ℚ⟮t⟯ y := ⟨_, h_loc_7870, by rwa [aeval_def] at hr⟩
  rw [finrank_eq_minpoly_degree_of_generators htop hyi, ← minpoly.eq_of_irreducible_of_monic hirr hr h_loc_7870,
    natDegree_map_eq_of_injective (subalgebra_to_adjoin_injective ht)]

abbrev degree_condition_one (c : ℚ) : ℚ[X][X] := C X + C (C c) * X

def finite_polynomial_system_estimate (c : ℚ) : ℚ[X][X] →+* ℚ[X][X] := eval₂RingHom (eval₂RingHom (C.comp C) (degree_condition_one c)) X

theorem eval_shear {S : Type} [CommRing S] (f : ℚ[X] →+* S) (y : S) (c : ℚ) (P : ℚ[X][X]) :
    (finite_polynomial_system_estimate c P).eval₂ f y = P.eval₂ (eval₂RingHom (f.comp C) (f X + f (C c) * y)) y := by
  have h : (eval₂RingHom f y).comp (finite_polynomial_system_estimate c) = eval₂RingHom (eval₂RingHom (f.comp C) (f X + f (C c) * y)) y := by
    ext <;> simp [finite_polynomial_system_estimate]
  exact congrArg (fun φ : ℚ[X][X] →+* S => φ P) h

theorem eval_eval_shear_1 (c u v : ℚ) (P : ℚ[X][X]) : (finite_polynomial_system_estimate c P).evalEval u v = P.evalEval (u + c * v) v := by
  rw [← eval₂_evalRingHom, ← eval₂_evalRingHom, eval_shear]
  have h : eval₂RingHom ((evalRingHom u).comp C) ((evalRingHom u) X + (evalRingHom u) (C c) * v) =
      evalRingHom (u + c * v) := by
    ext <;> simp
  rw [h]

theorem eval_two_shear (c : ℚ) (t y : K) (P : ℚ[X][X]) :
    (finite_polynomial_system_estimate c P).eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y =
      P.eval₂ (aeval (t + algebraMap ℚ K c * y) : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  rw [eval_shear]
  have h : eval₂RingHom ((aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom.comp C)
      ((aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom X + (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom (C c) * y) =
      (aeval (t + algebraMap ℚ K c * y) : ℚ[X] →ₐ[ℚ] K).toRingHom := by
    ext <;> simp
  rw [h]

theorem negative_shift_cancels_shift (c : ℚ) (P : ℚ[X][X]) : finite_polynomial_system_estimate (-c) (finite_polynomial_system_estimate c P) = P := by
  have h : (finite_polynomial_system_estimate (-c)).comp (finite_polynomial_system_estimate c) = RingHom.id _ := by
    ext <;> simp [finite_polynomial_system_estimate]
  exact congrArg (fun φ : ℚ[X][X] →+* ℚ[X][X] => φ P) h

def bivariate_total_degree_le (Q : ℚ[X][X]) (m : ℕ) : Prop := ∀ i j, (Q.coeff i).coeff j ≠ 0 → i + j ≤ m

namespace bivariate_total_degree_le

theorem mono {Q : ℚ[X][X]} {m m' : ℕ} (h : bivariate_total_degree_le Q m) (hm : m ≤ m') : bivariate_total_degree_le Q m' :=
  fun i j hij => (h i j hij).trans hm

theorem exists_bounded_local_ideal_expansion (m : ℕ) : bivariate_total_degree_le 0 m := fun i j h => by simp at h

theorem add {Q R : ℚ[X][X]} {m : ℕ} (hQ : bivariate_total_degree_le Q m) (hR : bivariate_total_degree_le R m) : bivariate_total_degree_le (Q + R) m := by
  intro i j h
  rw [coeff_add, coeff_add] at h
  by_cases hq : (Q.coeff i).coeff j = 0
  · rw [hq, zero_add] at h; exact hR i j h
  · exact hQ i j hq

theorem pol_100 {ι : Type} (s : Finset ι) (f : ι → ℚ[X][X]) {m : ℕ} (h : ∀ a ∈ s, bivariate_total_degree_le (f a) m) :
    bivariate_total_degree_le (∑ a ∈ s, f a) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exists_bounded_local_ideal_expansion m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem mul {Q R : ℚ[X][X]} {a b : ℕ} (hQ : bivariate_total_degree_le Q a) (hR : bivariate_total_degree_le R b) : bivariate_total_degree_le (Q * R) (a + b) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff] at h
  obtain ⟨⟨k, l⟩, exists_compatible_local_transform, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at h1
  obtain ⟨⟨k', l'⟩, h_le_1483, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h3 := hQ k k' (left_ne_zero_of_mul h2)
  have h4 := hR l l' (right_ne_zero_of_mul h2)
  have e1 := Finset.HasAntidiagonal.mem_antidiagonal.mp exists_compatible_local_transform
  have e2 := Finset.HasAntidiagonal.mem_antidiagonal.mp h_le_1483
  simp only at e1 e2 h3 h4
  omega

theorem const (q : ℚ) : bivariate_total_degree_le (C (C q)) 0 := by
  intro i j h
  rcases i with _ | i
  · rcases j with _ | j
    · exact le_rfl
    · simp [coeff_C] at h
  · simp at h

theorem pow {Q : ℚ[X][X]} {a : ℕ} (hQ : bivariate_total_degree_le Q a) (j : ℕ) : bivariate_total_degree_le (Q ^ j) (j * a) := by
  induction j with
  | zero => rw [pow_zero, zero_mul]; simpa using const 1
  | succ j ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hQ

theorem polynomial_size_x_pow (i : ℕ) : bivariate_total_degree_le (X ^ i) i := by
  intro k j h
  by_cases hk : k = i
  · subst hk
    rcases j with _ | j
    · exact le_rfl
    · simp [coeff_X_pow, coeff_one] at h
  · simp [coeff_X_pow, hk] at h

theorem degree_condition_one (c : ℚ) : bivariate_total_degree_le (degree_condition_one c) 1 := by
  intro i j h
  rcases i with _ | _ | i
  · have : j = 1 := by
      by_contra hj
      simp [intermediate_field_bound_condition_4.degree_condition_one, coeff_X, Ne.symm hj] at h
    omega
  · have : j = 0 := by
      by_contra hj
      simp [intermediate_field_bound_condition_4.degree_condition_one, coeff_C, hj] at h
    omega
  · simp [intermediate_field_bound_condition_4.degree_condition_one] at h

theorem local_approximation_of_place_bounds {Q : ℚ[X][X]} {m i : ℕ} (h : bivariate_total_degree_le Q m) (hi : m < i) : Q.coeff i = 0 := by
  ext j
  by_contra hj
  have := h i j hj
  omega

theorem minpoly_nat_degree_le_of_size {Q : ℚ[X][X]} {m : ℕ} (h : bivariate_total_degree_le Q m) : Q.natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => h.local_approximation_of_place_bounds (by exact_mod_cast hi)

theorem coeff_degree_le_of_order {Q : ℚ[X][X]} {m : ℕ} (h : bivariate_total_degree_le Q m) (i : ℕ) : (Q.coeff i).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    by_contra eva_108
    have := h i j eva_108
    have : m < j := by exact_mod_cast hj
    omega

end bivariate_total_degree_le

theorem polynomial_estimate_constant (c : ℚ) (p : ℚ[X]) : finite_polynomial_system_estimate c (C p) = p.eval₂ (C.comp C) (degree_condition_one c) := by
  simp [finite_polynomial_system_estimate]

theorem shear_variable (c : ℚ) : finite_polynomial_system_estimate c X = X := by
  simp [finite_polynomial_system_estimate]

theorem bivariate_polynomial_expansion (c : ℚ) (P : ℚ[X][X]) : finite_polynomial_system_estimate c P = ∑ i ∈ Finset.range (P.natDegree + 1),
    ∑ j ∈ Finset.range ((P.coeff i).natDegree + 1), C (C ((P.coeff i).coeff j)) * degree_condition_one c ^ j * X ^ i := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, polynomial_estimate_constant, shear_variable, eval₂_eq_sum_range, Finset.sum_mul,
    RingHom.comp_apply]

theorem shear_preserves_bivariate_degree {P : ℚ[X][X]} {m : ℕ} (h : bivariate_total_degree_le P m) (c : ℚ) : bivariate_total_degree_le (finite_polynomial_system_estimate c P) m := by
  rw [bivariate_polynomial_expansion]
  refine bivariate_total_degree_le.pol_100 _ _ fun i _ => bivariate_total_degree_le.pol_100 _ _ fun j _ => ?_
  by_cases hq : (P.coeff i).coeff j = 0
  · rw [hq]; simpa using bivariate_total_degree_le.exists_bounded_local_ideal_expansion m
  · have := h i j hq
    exact (((bivariate_total_degree_le.const _).mul ((bivariate_total_degree_le.degree_condition_one c).pow j)).mul (bivariate_total_degree_le.polynomial_size_x_pow i)).mono (by omega)

def derivation_volume_form (P : ℚ[X][X]) (D : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C ((P.coeff i).coeff (D - i)) * X ^ (D - i)

theorem shear_power_diagonal_coeff (c : ℚ) (j : ℕ) : (degree_condition_one c ^ j).coeff j = C (c ^ j) := by
  have h := coeff_pow_of_natDegree_le (p := degree_condition_one c) (m := j) (bivariate_total_degree_le.degree_condition_one c).minpoly_nat_degree_le_of_size
  rw [mul_one] at h
  rw [h]
  simp [degree_condition_one, coeff_C]

theorem homogeneous_component_substitution {P : ℚ[X][X]} {D : ℕ} (h : bivariate_total_degree_le P D) (c : ℚ) :
    (finite_polynomial_system_estimate c P).coeff D = C ((derivation_volume_form P D).eval c) := by
  rw [bivariate_polynomial_expansion, finsetSum_coeff, derivation_volume_form, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsetSum_coeff, Finset.sum_eq_single (D - i)]
  · by_cases hi : i ≤ D
    · rw [coeff_mul_X_pow']
      simp only [hi, ↓reduceIte]
      rw [coeff_C_mul, shear_power_diagonal_coeff]
      simp
    · have hq : (P.coeff i).coeff (D - i) = 0 := by
        by_contra hq
        have := h i _ hq
        omega
      simp [hq]
  · intro j _ hj
    by_cases hq : (P.coeff i).coeff j = 0
    · simp [hq]
    · have hij := h i j hq
      rw [coeff_mul_X_pow']
      simp only [show i ≤ D by omega, ↓reduceIte]
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := degree_condition_one c ^ j), mul_zero]
      calc (degree_condition_one c ^ j).natDegree ≤ j * 1 := ((bivariate_total_degree_le.degree_condition_one c).pow j).minpoly_nat_degree_le_of_size
        _ < D - i := by omega
  · intro hj
    have hq : (P.coeff i).coeff (D - i) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hj; omega)
    simp [hq]

theorem leading_form_degree_le (P : ℚ[X][X]) (D : ℕ) : (derivation_volume_form P D).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

def total_multiplicity (P : ℚ[X][X]) : ℕ := P.support.sup fun i => i + (P.coeff i).natDegree

theorem bivariate_degree_total_multiplicity (P : ℚ[X][X]) : bivariate_total_degree_le P (total_multiplicity P) := by
  intro i j h
  have hi : i ∈ P.support := mem_support_iff.mpr fun h0 => h (by simp [h0])
  exact (Nat.add_le_add_left (le_natDegree_of_ne_zero h) i).trans
    (Finset.le_sup (f := fun i => i + (P.coeff i).natDegree) hi)

theorem leading_form_ne_zero {P : ℚ[X][X]} (hP : P ≠ 0) : derivation_volume_form P (total_multiplicity P) ≠ 0 := by
  have eva_108 : P.support.Nonempty := support_nonempty.mpr hP
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup P.support eva_108 fun i => i + (P.coeff i).natDegree
  have differential_condition := bivariate_degree_total_multiplicity P
  have hD : total_multiplicity P = i₀ + (P.coeff i₀).natDegree := hmax
  intro h0
  have hc := congrArg (fun p => p.coeff (total_multiplicity P - i₀)) h0
  simp only [derivation_volume_form, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · simp only [↓reduceIte] at hc
    rw [show total_multiplicity P - i₀ = (P.coeff i₀).natDegree by omega] at hc
    exact (mem_support_iff.mp hi₀) (leadingCoeff_eq_zero.mp hc)
  · intro i _ hne'
    split_ifs with heq
    · by_contra hq
      have := differential_condition i _ hq
      omega
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i₀ hi₀))) h

theorem exists_nonzero_multihomogeneous_eval (h : ℚ[X]) (h0 : h ≠ 0) (N : ℕ) (hN : h.natDegree ≤ N) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ N + 1 ∧ h.eval (c : ℚ) ≠ 0 := by
  classical
  have hcard : h.roots.toFinset.card < ((Finset.Icc 1 (N + 1)).image fun c : ℕ => (c : ℚ)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    calc h.roots.toFinset.card ≤ Multiset.card h.roots := Multiset.toFinset_card_le _
      _ ≤ h.natDegree := card_roots' h
      _ < N + 1 + 1 - 1 := by omega
  obtain ⟨x, hx, hxr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_Icc] at hc
  refine ⟨c, hc.1, hc.2, fun he => hxr ?_⟩
  rw [Multiset.mem_toFinset, mem_roots h0]
  exact he

def coordinate_triple_equiv (c : ℚ) : ℚ[X][X] ≃+* ℚ[X][X] :=
  RingEquiv.ofRingHom (finite_polynomial_system_estimate c) (finite_polynomial_system_estimate (-c))
    (RingHom.ext fun P => by simpa using negative_shift_cancels_shift (-c) P)
    (RingHom.ext fun P => negative_shift_cancels_shift c P)

theorem log_height_sub_mul_le (a b : ℚ) (c n : ℕ) (hc : 1 ≤ c) (uniform_point_valuation_bound : c ≤ 2 * n + 1) :
    logHeight₁ (a - c * b) ≤ logHeight₁ a + logHeight₁ b + (2 * n + 1) := by
  have : NeZero c := ⟨by omega⟩
  have hw : (totalWeight ℚ : ℝ) = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]; simp
  have h1 := logHeight₁_sub_le a ((c : ℚ) * b)
  have h2 := logHeight₁_mul_le (c : ℚ) b
  rw [Rat.logHeight₁_natCast] at h2
  have h3 : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < c))
  have h4 := Real.log_two_lt_d9
  have h5 : (c : ℝ) ≤ 2 * n + 1 := by exact_mod_cast uniform_point_valuation_bound
  rw [hw] at h1
  linarith

theorem geometric_recurrence_bound {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : 3 * G (2 * n + 1) ≤ G' n := by
  have hg := hG.1
  have h0 : n ≤ G^[1] n := hg.le_iterate_of_growth 1 n
  have h1 : n + 1 ≤ G^[1] n := by rw [Function.iterate_one]; exact hg.weight_lt_of_boundary_bound n
  have h2 : 2 * n + 1 ≤ G^[2] n := by have := hg.lev_100 h0 h1; rw [two_mul, add_assoc]; exact this
  have h3 : G (2 * n + 1) ≤ G^[3] n := hg.apply_le_iterate_succ h2
  have h4 : 3 ≤ G^[3] n := hg.up ((by norm_num : 3 ≤ 1000).trans (hg.thousand_le_majorant n)) (by norm_num)
  exact hG.le (hg.mat_101 h4 h3) (by norm_num)

end intermediate_field_bound_condition_4

open intermediate_field_bound_condition_4 in
theorem intermediate_field_bound_of_monic (G G' : ℕ → ℕ) (hG : Lift G G') (monic : uniform_bivariate_bound_1 Polynomial.Monic G) :
    intermediate_field_bound_condition_4 G' := by
  intro n J K _ _ P x y T blo_104 hK h_loc_17065 hM exists_weighted_homogeneous_monic_relation hprim _ hT
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have differential_condition := bivariate_degree_total_multiplicity P
  have h_le_7956 : total_multiplicity P ≤ 2 * n := Finset.sup_le fun i hi => by
    have := le_natDegree_of_mem_supp i hi
    have := exists_weighted_homogeneous_monic_relation.2 i
    have := exists_weighted_homogeneous_monic_relation.1
    omega
  have hlt_101 : P.natDegree ≤ total_multiplicity P :=
    (Nat.le_add_right _ _).trans (Finset.le_sup (f := fun i => i + (P.coeff i).natDegree)
      (natDegree_mem_support_of_nonzero hP0))
  obtain ⟨c, hc1, nor_101, hc⟩ := exists_nonzero_multihomogeneous_eval _ (leading_form_ne_zero hP0) (2 * n)
    ((leading_form_degree_le P _).trans h_le_7956)
  set a := (derivation_volume_form P (total_multiplicity P)).eval (c : ℚ)
  set P' := finite_polynomial_system_estimate c P * C (C a⁻¹) with hP'
  have h_loc_3370 : bivariate_total_degree_le P' (total_multiplicity P) := ((shear_preserves_bivariate_degree differential_condition c).mul (bivariate_total_degree_le.const _)).mono (by omega)
  have hcoeff : P'.coeff (total_multiplicity P) = 1 := by
    rw [hP', coeff_mul_C, homogeneous_component_substitution differential_condition, ← C_mul, mul_inv_cancel₀ hc, C_1]
  have log_height_nat_cast_le_finrank_mul : P'.natDegree = total_multiplicity P :=
    le_antisymm h_loc_3370.minpoly_nat_degree_le_of_size (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hmonic : P'.Monic := by rw [Monic, leadingCoeff, log_height_nat_cast_le_finrank_mul, hcoeff]
  have hirr : Irreducible P' := by
    have h1 : Irreducible (finite_polynomial_system_estimate c P) :=
      (MulEquiv.irreducible_iff (coordinate_triple_equiv c).toMulEquiv).mpr (irreducible_of_primitive_family hM hprim)
    exact (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_C.mpr (inv_ne_zero hc).isUnit))).mpr h1
  set x' := x - algebraMap ℚ K c * y with hx'
  have hx : x = x' + algebraMap ℚ K c * y := by rw [hx']; ring
  have scaled_root_bound : P'.eval₂ (aeval x' : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0 := by
    rw [hP', eval₂_mul, eval_two_shear, ← hx, hM.root, zero_mul]
  have htop : ℚ⟮x', y⟯ = ⊤ := by
    rw [eq_top_iff, ← hM.adjoin_eq, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · rw [hx]
      exact add_mem (subset_adjoin _ _ (by simp))
        (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ (by simp)))
    · exact subset_adjoin _ _ (by simp)
  have trace_bound_of_entry_bounds : Transcendental ℚ x' := by
    intro halg
    obtain ⟨q, hq⟩ := hK.2 x' halg
    have h_loc_18858 : IsAlgebraic ℚ y := by
      refine ⟨P'.map (evalRingHom q), (hmonic.map _).ne_zero, ?_⟩
      rw [aeval_def, eval₂_map, ← scaled_root_bound]
      congr 1
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [← hq]
    apply hM.transcendental
    rw [hx, ← hq]
    exact (isAlgebraic_algebraMap q).add ((isAlgebraic_algebraMap (c : ℚ)).mul h_loc_18858)
  have hM' : IntegralProjectiveFamily P' x' y :=
    ⟨trace_bound_of_entry_bounds, htop, scaled_root_bound, by have := hM.natDegree_pos; omega, degree_eq_extension_rank trace_bound_of_entry_bounds htop hmonic hirr scaled_root_bound⟩
  set T' := T.image fun z : ℚ × ℚ => (z.1 - c * z.2, z.2)
  have hcard : T'.card = T.card := by
    refine Finset.card_image_of_injective _ fun z w h => ?_
    simp only [Prod.mk.injEq] at h
    ext
    · linear_combination h.1 + (c : ℚ) * h.2
    · exact h.2
  have int_109 : integral_pair_condition P' (2 * J + (2 * n + 1)) T' := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h1, h2, h3⟩ := hT z hz
    refine ⟨?_, by linarith, ?_⟩
    · have := log_height_sub_mul_le z.1 z.2 c n hc1 nor_101
      linarith
    · rw [hP', evalEval_mul, eval_eval_shear_1, sub_add_cancel, h3, zero_mul]
  have h_loc_18314 := monic (2 * n + 1) (2 * J + (2 * n + 1)) K P' x' y T' (by positivity) hK h_loc_17065 hM'
    ⟨h_loc_3370.minpoly_nat_degree_le_of_size.trans (by omega), fun i => (h_loc_3370.coeff_degree_le_of_order i).trans (by omega)⟩
    hmonic.isPrimitive hmonic int_109
  rw [hcard] at h_loc_18314
  have hn : (0 : ℝ) < n + 1 := by positivity
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) ≤ 3 * exp (J / (n + 1)) := by
    have hle : (2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1) ≤ J / (n + 1) + 1 := by
      rw [div_le_iff₀ (by positivity), add_mul, div_mul_eq_mul_div, mul_div_assoc]
      push_cast
      rw [show (2 * (n : ℝ) + 1 + 1) / (n + 1) = 2 by field_simp; ring]
      linarith
    calc exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.mpr hle
      _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
      _ ≤ 3 * exp (J / (n + 1)) := by
        gcongr
        have := Real.exp_one_lt_d9
        linarith
  have lift_compatibility_1 : (3 * G (2 * n + 1) : ℝ) ≤ G' n := by exact_mod_cast geometric_recurrence_bound hG n
  calc (T.card : ℝ) ≤ G (2 * n + 1) * exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) := h_loc_18314
    _ ≤ G (2 * n + 1) * (3 * exp (J / (n + 1))) := by gcongr
    _ = 3 * G (2 * n + 1) * exp (J / (n + 1)) := by ring
    _ ≤ G' n * exp (J / (n + 1)) := by gcongr

end Corollaries_1.PolynomialAdjoin.is_adapted_family

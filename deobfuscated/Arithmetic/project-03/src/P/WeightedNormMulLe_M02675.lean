module
public import P.WittFiltrationFinsetProd_M50026
public import P.ExistsIntegrallyClosedPolynomialQuotie_M05803

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g : ℕ}

abbrev relative_polynomial_of_rank (M : ℕ) (a : Der_100 g M) : relative_polynomial g :=
  algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (theta_constant M a)

structure WeightedGenerators (g M : ℕ) where
  η : Type
  [integral_polynomial_instance : Fintype η]
  [integral_instance : DecidableEq η]
  wt : η → ℕ
  gen : η → relative_polynomial g
  root : η
  general_position_singleton_of_pow_eq_one : gen root = algebraMap ℂ (relative_polynomial g) (residue_character_component M)
  root_weight_eq_zero : wt root = 0
  generator_weight_condition : ∀ y, relative_degree_bound_2 (wt y) (gen y)
  generator_mem_2 : ∀ y, gen y ∈ level_function_field g M
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℤ), q.Monic ∧
    q.eval₂ (eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M)) (gen y) = 0
  le_adjoin_generators : relative_polynomial_subalgebra g M ≤ Algebra.adjoin ℚ (Set.range (Sum.elim (relative_polynomial_of_rank M) gen))
  normal : IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (Sum.elim (relative_polynomial_of_rank M) gen)))

attribute [instance] WeightedGenerators.integral_polynomial_instance WeightedGenerators.integral_instance

namespace WeightedGenerators

variable {M : ℕ} (P : WeightedGenerators g M)

abbrev sta_100 : Type := Der_100 g M ⊕ P.η

def standard_monomial : P.sta_100 → relative_polynomial g := Sum.elim (relative_polynomial_of_rank M) P.gen

def weighted_norm_mul_le : P.sta_100 → ℕ := Sum.elim (fun _ => 1) P.wt

def valuation_approximation_of_dedekind : Ideal (MvPolynomial P.sta_100 ℤ) :=
  RingHom.ker (aeval P.standard_monomial : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] relative_polynomial g)

def ring : Subalgebra ℚ (relative_polynomial g) := Algebra.adjoin ℚ (Set.range P.standard_monomial)

end WeightedGenerators



private theorem period_degree_one_1 : period_degree_condition 0 (1 : polynomial_index_space_1 g) := by
  simpa using constant_has_degree_zero (g := g) 1

private theorem period_degree_pow_1 {d : ℕ} {F : polynomial_index_space_1 g} (hF : period_degree_condition d F) (n : ℕ) :
    period_degree_condition (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using period_degree_one_1 (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem period_degree_aeval_monomial_1 {σ : Type*} {w : σ → ℕ} {v : σ → polynomial_index_space_1 g}
    (wed_100 : ∀ s, period_degree_condition (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    period_degree_condition (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : period_degree_condition (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using period_degree_one_1 (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (period_degree_pow_1 (wed_100 a) (u a)).mul ih
  have h' := (constant_has_degree_zero (g := g) (algebraMap ℚ ℂ c)).mul h
  rwa [zero_add, ← IsScalarTower.algebraMap_apply ℚ ℂ (polynomial_index_space_1 g)] at h'

private theorem period_degree_of_weighted_homogeneous {σ : Type*} {w : σ → ℕ} {v : σ → polynomial_index_space_1 g}
    (wed_100 : ∀ s, period_degree_condition (w s) (v s)) {P : MvPolynomial σ ℚ} {m : ℕ}
    (hP : P.IsWeightedHomogeneous w m) : period_degree_condition m (aeval v P) := by
  classical
  rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (period_degree_condition m) (fun _ _ h₁ h₂ => h₁.add h₂)
    ⟨0, fun x => by simp⟩ ?_
  intro u hu
  rw [← hP (mem_support_iff.mp hu)]
  exact period_degree_aeval_monomial_1 wed_100 u _

private theorem sum_weighted_homogeneous_components {τ : Type*} (w : τ → ℕ) (P : MvPolynomial τ ℚ) :
    ∑ k ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w k P = P := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k P) ⊆
      (P.support.image (Finsupp.weight w) : Set ℕ) := fun k hk => by
    by_contra galois_compatibility_of_surjective_hom
    refine hk (weightedHomogeneousComponent_eq_zero' k P fun d hd hdk => galois_compatibility_of_surjective_hom ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdk⟩)
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem aeval_weighted_component_eq_zero {σ : Type*} {w : σ → ℕ}
    {v : σ → polynomial_index_space_1 g} (wed_100 : ∀ s, period_degree_condition (w s) (v s)) {P : MvPolynomial σ ℚ}
    (hP : aeval v P = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m P) = 0 := by
  classical
  set s := P.support.image (Finsupp.weight w) with hs
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k P) = 0 := by
      rw [← map_sum, hs, sum_weighted_homogeneous_components, hP]
    exact period_degree_condition.integral_relation_of_relatively_closed
      (fun k _ => period_degree_of_weighted_homogeneous wed_100 (weightedHomogeneousComponent_isWeightedHomogeneous k P))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

private theorem weighted_component_x_mul {τ : Type*} (w : τ → ℕ) (i : τ) (n : ℕ)
    (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w (w i + n) (X i * p) = X i * weightedHomogeneousComponent w n p := by
  classical
  ext m
  simp only [coeff_weightedHomogeneousComponent, coeff_X_mul']
  by_cases hi : i ∈ m.support
  · have hw := Finsupp.weight_sub_single_add (w := w) (Finsupp.mem_support_iff.mp hi)
    simp only [hi, ite_true]
    have h : (Finsupp.weight w m = w i + n) ↔ (Finsupp.weight w (m - Finsupp.single i 1) = n) := by
      omega
    simp only [h]
  · simp only [hi, ite_false, ite_self]

private theorem weighted_component_rename_inl {τ κ : Type*} (w : τ → ℕ) (w' : κ → ℕ)
    (n : ℕ) (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent (Sum.elim w w') n (rename Sum.inl p) =
      rename Sum.inl (weightedHomogeneousComponent w n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have h_loc_17619 : Finsupp.weight (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) =
        Finsupp.weight w u := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
      rfl
    rw [rename_monomial,
      weightedHomogeneousComponent_of_mem (m := n) (n := Finsupp.weight w u)
        (isWeightedHomogeneous_monomial _ _ _ rfl),
      weightedHomogeneousComponent_of_mem (m := n)
        (isWeightedHomogeneous_monomial (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) c h_loc_17619)]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem exists_bounded_multiplier_of_map_mul_eq {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem integral_relative_polynomial_condition {M : ℕ} {x : relative_polynomial g}
    (hx : IsIntegral (Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))) x) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M)) ((n : relative_polynomial g) * x) = 0 := by
  classical
  set h_loc_11803 := Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))
  set φ := eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank (g := g) M)
  have hφ : ∀ w : MvPolynomial (Der_100 g M) ℤ,
      φ w = aeval (relative_polynomial_of_rank M) (map (Int.castRingHom ℚ) w) := fun w => by
    rw [aeval_def, MvPolynomial.eval₂_map, RingHom.ext_int ((algebraMap ℚ _).comp _) (Int.castRingHom _)]
    rfl
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hx
  have h_loc_16179 : ∀ i, ∃ r : MvPolynomial (Der_100 g M) ℚ,
      aeval (relative_polynomial_of_rank M) r = ((p.coeff i : h_loc_11803) : relative_polynomial g) := fun i => by
    simpa [h_loc_11803, Algebra.adjoin_range_eq_range_aeval] using (p.coeff i).2
  choose r hr using h_loc_16179
  choose rational_matrix_algebra_condition_1 h_loc_11437 sum_imaginary_smul_eq hzi using fun i => exists_bounded_multiplier_of_map_mul_eq (r i)
  set N := ∏ i ∈ Finset.range p.natDegree, rational_matrix_algebra_condition_1 i
  have hN : 0 < N := Finset.prod_pos fun i _ => h_loc_11437 i
  set pB := p.map (algebraMap h_loc_11803 (relative_polynomial g))
  have h_monic_25 : pB.Monic := projection_intertwines_matrix.map _
  have h_loc_10435 : pB.natDegree = p.natDegree := projection_intertwines_matrix.natDegree_map _
  have scaled_root_bound : pB.eval₂ (RingHom.id _) x = 0 := by
    rw [Polynomial.eval₂_map]
    simpa using hp
  set q' := pB.scaleRoots (N : relative_polynomial g)
  have h_loc_19677 : q'.eval₂ (RingHom.id _) ((N : relative_polynomial g) * x) = 0 := by
    simpa using Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id _) (s := (N : relative_polynomial g)) scaled_root_bound
  have h_monic_5 : q'.Monic := (Polynomial.monic_scaleRoots_iff _).mpr h_monic_25
  have hlift : q' ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, h_loc_10435]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨K, hK⟩ : rational_matrix_algebra_condition_1 i ∣ N := Finset.dvd_prod_of_mem rational_matrix_algebra_condition_1 (Finset.mem_range.mpr hi)
      obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      refine ⟨(N : MvPolynomial (Der_100 g M) ℤ) ^ k * ((K : MvPolynomial _ ℤ) * sum_imaginary_smul_eq i), ?_⟩
      have hc : pB.coeff i = ((p.coeff i : h_loc_11803) : relative_polynomial g) := (Polynomial.coeff_map _ _).trans rfl
      simp only [hk, map_mul, map_pow, map_natCast, hφ, hzi, hr, pow_succ, hc, hK, Nat.cast_mul]
      ring
    · refine ⟨1, ?_⟩
      rw [map_one, Nat.sub_self, pow_zero, mul_one, ← h_loc_10435]
      exact h_monic_25.coeff_natDegree.symm
    · refine ⟨0, ?_⟩
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  obtain ⟨q, h_loc_3965, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift h_monic_5
  refine ⟨N, hN, q, hqm, ?_⟩
  rw [← h_loc_19677, ← h_loc_3965, Polynomial.eval₂_map, RingHom.id_comp]

private theorem adjoin_relative_polynomials {M : ℕ} :
    Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M)) ≤ relative_polynomial_subalgebra g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨theta_constant M a, derivation_matrix_mem M a, rfl⟩)

private theorem mem_adjoin_theta_constants {M : ℕ} {r : polynomial_index_space_1 g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))) :
    algebraMap (polynomial_index_space_1 g) (relative_polynomial g) r ∈ Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem theta_span_identity {M : ℕ} {s : Finset (polynomial_index_space_1 g)}
    (hs : (rational_polynomial_subalgebra g M : Set (polynomial_index_space_1 g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))) (s : Set (polynomial_index_space_1 g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))) (relative_polynomial g))
    (hN : ∀ F ∈ s, algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F ∈ N) {y : relative_polynomial g}
    (hy : y ∈ relative_polynomial_subalgebra g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, mem_adjoin_theta_constants a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem integral_of_mem_relative_subalgebra {M : ℕ} (hfin : field_level_condition g M) {x : relative_polynomial g}
    (hx : x ∈ relative_polynomial_subalgebra g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set h_loc_11803 := Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g)
  set N : Submodule h_loc_11803 (relative_polynomial g) := Submodule.span h_loc_11803 (f '' (s : Set (polynomial_index_space_1 g)))
  have hsub₁ : ∀ y ∈ relative_polynomial_subalgebra g M, y ∈ N := fun y hy =>
    theta_span_identity hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have h_mem_2138 : ∀ y ∈ N, y ∈ relative_polynomial_subalgebra g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (adjoin_relative_polynomials a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (h_mem_2138 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem integral_over_relative_generators {M : ℕ} (hfin : field_level_condition g M) {R : Type*}
    [CommRing R] (f : R →+* relative_polynomial g) (hf : ∀ r, f r ∈ relative_polynomial_subalgebra g M) {x : relative_polynomial g}
    (hx : f.IsIntegralElem x) :
    IsIntegral (Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))) x := by
  set h_loc_11803 := Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))
  set C := integralClosure h_loc_11803 (relative_polynomial g)
  have hC : ∀ r, f r ∈ C := fun r => integral_of_mem_relative_subalgebra hfin (hf r)
  let f' : R →+* C := f.codRestrict C hC
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f', projection_intertwines_matrix.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem ring_homs_agree_on_rationals {τ K : Type*} [Semiring K] (f₁ f₂ : MvPolynomial τ ℚ →+* K) (r : ℚ) :
    f₁ (C r) = f₂ (C r) :=
  RingHom.congr_fun (RingHom.ext_rat (f₁.comp C) (f₂.comp C)) r

private theorem exists_integrally_closed_adjoin (hN : dedekind_fiber.exists_integrally_closed_polynomial_quotient_1) {σ : Type} [Fintype σ]
    {w : σ → ℕ} {v : σ → polynomial_index_space_1 g} (wed_100 : ∀ s, period_degree_condition (w s) (v s)) :
    ∃ (η : Type) (_ : Fintype η) (wt : η → ℕ) (Y : η → relative_polynomial g),
      IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range
        (Sum.elim (fun s => algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (v s)) Y))) ∧
      (∀ y, relative_degree_bound_2 (wt y) (Y y)) ∧
      (∀ y, ∃ P Q : MvPolynomial σ ℚ, aeval v Q ≠ 0 ∧
        Y y = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (aeval v P) /
          algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (aeval v Q)) ∧
      (∀ y, ((algebraMap (polynomial_index_space_1 g) (relative_polynomial g)).comp (aeval (R := ℚ) v).toRingHom).IsIntegralElem (Y y)) := by
  classical
  set π : MvPolynomial σ ℚ →ₐ[ℚ] polynomial_index_space_1 g := aeval v with h_arg_5047
  set 𝔭 : Ideal (MvPolynomial σ ℚ) := RingHom.ker π with h_arg_3575
  have h_prime_4 : 𝔭.IsPrime := RingHom.ker_isPrime π
  have hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭 := fun P hP m =>
    RingHom.mem_ker.mpr (aeval_weighted_component_eq_zero wed_100 (RingHom.mem_ker.mp hP) m)
  obtain ⟨η, hη, wt, J, blo_104, hcomap, h_arg_14495, hint, h_loc_19293, hclosed⟩ := hN σ w 𝔭 h_prime_4 hhom
  choose P Q hQ hPQ using h_loc_19293
  let ιR : polynomial_index_space_1 g →+* relative_polynomial g := algebraMap (polynomial_index_space_1 g) (relative_polynomial g)
  have h_inj_34 : Function.Injective ιR := IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g)
  let h_loc_10323 : MvPolynomial σ ℚ ⧸ 𝔭 →+* relative_polynomial g :=
    Ideal.Quotient.lift 𝔭 (ιR.comp π.toRingHom) fun a ha => by
      simp [RingHom.mem_ker.mp ha]
  have h_loc_10901 : Function.Injective h_loc_10323 := RingHom.lift_injective_of_ker_le_ideal 𝔭 _ fun a ha =>
    RingHom.mem_ker.mpr ((map_eq_zero_iff ιR h_inj_34).mp (RingHom.mem_ker.mp ha))
  let exists_germ_in_orbit := FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)
  let exists_subgroup_matrix_decomposition := FractionRing (MvPolynomial (σ ⊕ η) ℚ ⧸ J)
  let h_loc_17458 : exists_germ_in_orbit →+* relative_polynomial g := IsFractionRing.lift h_loc_10901
  have hle : 𝔭 ≤ J.comap (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom := hcomap.ge
  let h_loc_5389 : MvPolynomial σ ℚ ⧸ 𝔭 →+* MvPolynomial (σ ⊕ η) ℚ ⧸ J :=
    Ideal.quotientMap J (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom hle
  have h_inj_107 : Function.Injective h_loc_5389 := Ideal.quotientMap_injective' hcomap.le
  let eval_to_adjoin : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* exists_subgroup_matrix_decomposition := algebraMap _ exists_subgroup_matrix_decomposition
  have h_inj_43 : Function.Injective eval_to_adjoin := IsFractionRing.injective _ _
  let h_loc_12470 : exists_germ_in_orbit →+* exists_subgroup_matrix_decomposition := IsFractionRing.lift (g := eval_to_adjoin.comp h_loc_5389) (h_inj_43.comp h_inj_107)
  let h_loc_12167 : MvPolynomial σ ℚ ⧸ 𝔭 →+* exists_germ_in_orbit := algebraMap _ exists_germ_in_orbit
  let W : σ ⊕ η → exists_germ_in_orbit := Sum.elim (fun s => h_loc_12167 (Ideal.Quotient.mk 𝔭 (X s)))
    (fun y => h_loc_12167 (Ideal.Quotient.mk 𝔭 (P y)) / h_loc_12167 (Ideal.Quotient.mk 𝔭 (Q y)))
  let ψ : MvPolynomial (σ ⊕ η) ℚ →+* exists_germ_in_orbit := eval₂Hom (h_loc_12167.comp (algebraMap ℚ _)) W
  have h_ne_zero_983 : ∀ y, eval_to_adjoin (Ideal.Quotient.mk J (rename Sum.inl (Q y))) ≠ 0 := fun y h => hQ y (by
    rw [← hcomap, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff eval_to_adjoin h_inj_43).mp h))
  have h_loc_19634 : h_loc_12470.comp ψ = eval_to_adjoin.comp (Ideal.Quotient.mk J) := by
    refine MvPolynomial.ringHom_ext (fun r => ring_homs_agree_on_rationals _ _ r) (fun i => ?_)
    rcases i with s | y
    · simp [ψ, W, h_loc_12470, h_loc_12167, IsFractionRing.lift_algebraMap, h_loc_5389, Ideal.quotientMap_mk]
    · simp only [RingHom.comp_apply, ψ, coe_eval₂Hom, eval₂_X, W, Sum.elim_inr, map_div₀, h_loc_12470, h_loc_12167,
        IsFractionRing.lift_algebraMap, h_loc_5389, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [div_eq_iff (h_ne_zero_983 y), ← map_mul, ← map_mul]
      congr 1
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_sub]
      exact J.neg_mem (hPQ y)
  have h_mem_479 : ∀ G ∈ J, ψ G = 0 := fun G hG => h_loc_12470.injective (by
    rw [map_zero, ← RingHom.comp_apply, h_loc_19634, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero])
  let ψ' : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* exists_germ_in_orbit := Ideal.Quotient.lift J ψ h_mem_479
  have h_inj_142 : Function.Injective ψ' := by
    have h : h_loc_12470.comp ψ' = eval_to_adjoin := Ideal.Quotient.ringHom_ext (RingHom.ext fun G => by
      simpa [ψ'] using RingHom.congr_fun h_loc_19634 G)
    exact Function.Injective.of_comp (f := h_loc_12470) (by rw [← RingHom.coe_comp, h]; exact h_inj_43)
  let Φ : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* relative_polynomial g := h_loc_17458.comp ψ'
  have h_inj_132 : Function.Injective Φ := h_loc_17458.injective.comp h_inj_142
  let V : σ ⊕ η → relative_polynomial g := fun i => h_loc_17458 (W i)
  have h_loc_22108 : ∀ G, Φ (Ideal.Quotient.mk J G) = aeval V G := by
    intro G
    have h : h_loc_17458.comp ψ = (aeval V).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => ring_homs_agree_on_rationals _ _ r) (fun i => by simp [ψ, V])
    simpa [Φ, ψ'] using RingHom.congr_fun h G
  have h_mem_788 : ∀ G ∈ J, aeval V G = 0 := fun G hG => by
    rw [← h_loc_22108, Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
  have hVl : ∀ s, V (Sum.inl s) = ιR (v s) := fun s => by
    simp [V, W, h_loc_17458, h_loc_12167, IsFractionRing.lift_algebraMap, h_loc_10323, π, ιR]
  have hVr : ∀ y, V (Sum.inr y) = ιR (π (P y)) / ιR (π (Q y)) := fun y => by
    simp [V, W, h_loc_17458, h_loc_12167, map_div₀, IsFractionRing.lift_algebraMap, h_loc_10323, ιR]
  have h_loc_18891 : ∀ R : MvPolynomial σ ℚ, aeval V (rename Sum.inl R) = ιR (π R) := fun R => by
    rw [aeval_rename, show V ∘ Sum.inl = fun s => (IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g))
      (v s) from funext hVl, ← comp_aeval, AlgHom.comp_apply]
    rfl
  refine ⟨η, hη, wt, fun y => V (Sum.inr y), ?_, ?_, ?_, ?_⟩
  ·
    have hV : Sum.elim (fun s => ιR (v s)) (fun y => V (Sum.inr y)) = V :=
      funext fun i => i.casesOn (fun s => (hVl s).symm) fun _ => rfl
    have hrange : Algebra.adjoin ℚ (Set.range V) = Φ.toRatAlgHom.range := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      ext z
      refine ⟨fun ⟨G, hG⟩ => ⟨Ideal.Quotient.mk J G, (h_loc_22108 G).trans hG⟩, fun ⟨a, ha⟩ => ?_⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, (h_loc_22108 G).symm.trans ha⟩
    rw [hV, hrange]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective Φ.toRatAlgHom h_inj_132).toRingEquiv
  ·
    intro y
    obtain ⟨e, he⟩ : ∃ e, π (weightedHomogeneousComponent w e (Q y)) ≠ 0 := by
      by_contra! h
      apply hQ y
      rw [RingHom.mem_ker, ← sum_weighted_homogeneous_components w (Q y), map_sum]
      exact Finset.sum_eq_zero fun k _ => h k
    have hcomp := h_arg_14495 _ (hPQ y) (wt y + e)
    rw [map_sub, show wt y + e = Sum.elim w wt (Sum.inr y) + e from rfl,
      weighted_component_x_mul, weighted_component_rename_inl,
      weighted_component_rename_inl] at hcomp
    have h0 := h_mem_788 _ hcomp
    rw [map_sub, map_mul, aeval_X, h_loc_18891, h_loc_18891, sub_eq_zero] at h0
    exact ⟨e, π (weightedHomogeneousComponent w (wt y + e) (P y)),
      π (weightedHomogeneousComponent w e (Q y)), he,
      period_degree_of_weighted_homogeneous wed_100 (weightedHomogeneousComponent_isWeightedHomogeneous _ _),
      period_degree_of_weighted_homogeneous wed_100 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), h0⟩
  ·
    intro y
    exact ⟨P y, Q y, fun h => hQ y (RingHom.mem_ker.mpr h), hVr y⟩
  ·
    intro y
    obtain ⟨q, hqm, hq⟩ := hint y
    refine ⟨q, hqm, ?_⟩
    have h := h_mem_788 _ hq
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
    have hcomp : ((aeval (R := ℚ) V : MvPolynomial (σ ⊕ η) ℚ →ₐ[ℚ] relative_polynomial g) :
        MvPolynomial (σ ⊕ η) ℚ →+* relative_polynomial g).comp
        (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom = ιR.comp π.toRingHom :=
      RingHom.ext fun R => by simpa using h_loc_18891 R
    rw [hcomp, RingHom.coe_coe, aeval_X] at h
    exact h

private theorem mem_of_nat_mul_mem_2 {S : Subalgebra ℚ (relative_polynomial g)} {x : relative_polynomial g} {n : ℕ}
    (hn : 0 < n) (h : (n : relative_polynomial g) * x ∈ S) : x ∈ S := by
  have hn' : (n : relative_polynomial g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (relative_polynomial g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem residue_character_relation (M : ℕ) :
    ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M))
        (algebraMap ℂ (relative_polynomial g) (residue_character_component M)) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, ?_⟩
    simp [residue_character_component]
  · have hk : 8 * M ^ 2 ≠ 0 := by positivity
    refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hk, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hk).pow_eq_one
    push_cast at h
    simp [residue_character_component, ← map_pow, h]

theorem nonempty_weighted_generators (hN : dedekind_fiber.exists_integrally_closed_polynomial_quotient_1) {M : ℕ} (hfin : field_level_condition g M)
    (hgr : relative_polynomial_condition_2 g M) : Nonempty (WeightedGenerators g M) := by
  classical
  obtain ⟨s, hs⟩ := id hfin
  have h_loc_6553 : ∀ f : s, ∃ (D : ℕ) (G : ℕ → polynomial_index_space_1 g),
      (∀ d, G d ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition d (G d)) ∧ (f : polynomial_index_space_1 g) = ∑ d ∈ Finset.range D, G d :=
    fun f => hgr f (by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span f.2)
  choose D G hG hfG using h_loc_6553
  set ιR : polynomial_index_space_1 g →+* relative_polynomial g := algebraMap (polynomial_index_space_1 g) (relative_polynomial g)
  let v : Der_100 g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → polynomial_index_space_1 g :=
    Sum.elim (theta_constant M) (Sum.elim (fun p => G p.1 p.2) fun _ => algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M))
  let w : Der_100 g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → ℕ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0)
  have wed_100 : ∀ i, period_degree_condition (w i) (v i) := by
    rintro (a | p | _)
    exacts [theta_constant_period_degree M a, (hG p.1 p.2).2, constant_has_degree_zero _]
  have h_mem_2323 : ∀ i, v i ∈ rational_polynomial_subalgebra g M := by
    rintro (a | p | _)
    exacts [derivation_matrix_mem M a, (hG p.1 p.2).1, residue_character_mem_subalgebra M]
  have h_loc_1185 : ∀ r : MvPolynomial _ ℚ, aeval v r ∈ rational_polynomial_subalgebra g M := fun r =>
    Algebra.adjoin_le (Set.range_subset_iff.mpr h_mem_2323)
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨r, rfl⟩)
  have hsub : ∀ F ∈ rational_polynomial_subalgebra g M, ιR F ∈ relative_polynomial_subalgebra g M := fun F hF =>
    Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩
  obtain ⟨η', complex_coordinates, coordinate_absolute_weight, Y, hclosed, h_arg_7837, h_arg_10967, h_loc_24746⟩ := exists_integrally_closed_adjoin hN wed_100
  choose prime_power_coordinate_2 h_arg_3736 h_arg_6829 using fun p : Σ f : s, Fin (D f) =>
    integral_relative_polynomial_condition (integral_of_mem_relative_subalgebra hfin (hsub _ (hG p.1 p.2).1))
  choose log_growth_bound_1 h_le_60 h_arg_14461 using fun y => integral_relative_polynomial_condition
    (integral_over_relative_generators hfin (ιR.comp (aeval (R := ℚ) v).toRingHom)
      (fun r => hsub _ (h_loc_1185 r)) (h_loc_24746 y))
  let gen : ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η' → relative_polynomial g :=
    Sum.elim (Sum.elim (fun p => (prime_power_coordinate_2 p : relative_polynomial g) * ιR (G p.1 p.2))
      fun _ => algebraMap ℂ (relative_polynomial g) (residue_character_component M)) fun y => (log_growth_bound_1 y : relative_polynomial g) * Y y
  have scaled_root_bound : algebraMap ℂ (relative_polynomial g) (residue_character_component M) = ιR (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M)) :=
    IsScalarTower.algebraMap_apply ℂ (polynomial_index_space_1 g) (relative_polynomial g) _
  have h_loc_12145 : Algebra.adjoin ℚ (Set.range (Sum.elim (relative_polynomial_of_rank M) gen)) =
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun i => ιR (v i)) Y)) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro (a | (p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inl a), rfl⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inr ())), scaled_root_bound.symm⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr y, rfl⟩)
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro ((a | p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
      · exact mem_of_nat_mul_mem_2 (h_arg_3736 p)
          (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inr ())), scaled_root_bound⟩
      · exact mem_of_nat_mul_mem_2 (h_le_60 y) (Algebra.subset_adjoin ⟨Sum.inr (Sum.inr y), rfl⟩)
  refine ⟨{
    η := ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η'
    integral_polynomial_instance := inferInstance
    integral_instance := inferInstance
    wt := Sum.elim (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0) coordinate_absolute_weight
    gen := gen
    root := Sum.inl (Sum.inr ())
    general_position_singleton_of_pow_eq_one := rfl
    root_weight_eq_zero := rfl
    generator_weight_condition := ?_
    generator_mem_2 := ?_
    integral := ?_
    le_adjoin_generators := ?_
    normal := ?_ }⟩
  · rintro ((p | _) | y)
    · have h := (relative_degree_algebra_map (hG p.1 p.2).2).period_degree_nat_mul (prime_power_coordinate_2 p : ℤ)
      rwa [Int.cast_natCast] at h
    · show relative_degree_bound_2 0 (algebraMap ℂ (relative_polynomial g) (residue_character_component M))
      rw [scaled_root_bound]
      exact relative_degree_algebra_map (constant_has_degree_zero _)
    · have h := (h_arg_7837 y).period_degree_nat_mul (log_growth_bound_1 y : ℤ)
      rwa [Int.cast_natCast] at h
  · rintro ((p | _) | y)
    · exact mul_mem (natCast_mem _ _) (relative_subalgebra_subset g M (hsub _ (hG p.1 p.2).1))
    · show algebraMap ℂ (relative_polynomial g) (residue_character_component M) ∈ level_function_field g M
      rw [scaled_root_bound]
      exact relative_subalgebra_subset g M (hsub _ (residue_character_mem_subalgebra M))
    · obtain ⟨P, Q, -, hPQ⟩ := h_arg_10967 y
      refine mul_mem (natCast_mem _ _) ?_
      rw [hPQ]
      exact div_mem (relative_subalgebra_subset g M (hsub _ (h_loc_1185 P)))
        (relative_subalgebra_subset g M (hsub _ (h_loc_1185 Q)))
  · rintro ((p | _) | y)
    exacts [h_arg_6829 p, residue_character_relation M, h_arg_14461 y]
  · intro y hy
    have hRT : Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M)) ≤
        Algebra.adjoin ℚ (Set.range (Sum.elim (relative_polynomial_of_rank M) gen)) :=
      Algebra.adjoin_mono (by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl b, rfl⟩)
    let N : Submodule (Algebra.adjoin ℚ (Set.range (relative_polynomial_of_rank (g := g) M))) (relative_polynomial g) :=
      { carrier := Algebra.adjoin ℚ (Set.range (Sum.elim (relative_polynomial_of_rank M) gen))
        add_mem' := add_mem
        zero_mem' := zero_mem _
        smul_mem' := fun c _ hx => mul_mem (hRT c.2) hx }
    refine theta_span_identity hs N (fun f hf => ?_) hy
    show ιR f ∈ Algebra.adjoin ℚ _
    rw [show f = ((⟨f, hf⟩ : s) : polynomial_index_space_1 g) from rfl, hfG, map_sum, Finset.sum_range]
    exact sum_mem fun d _ => mem_of_nat_mul_mem_2 (h_arg_3736 ⟨⟨f, hf⟩, d⟩)
      (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl ⟨⟨f, hf⟩, d⟩)), rfl⟩)
  · rw [h_loc_12145]
    exact hclosed

end w_arith.AbelianHeights_1

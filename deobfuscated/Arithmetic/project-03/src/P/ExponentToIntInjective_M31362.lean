module
public import P.WittGrowthCondition_M00354

@[expose] public section

noncomputable section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial GradedFreeComplex

variable {ι B : Type*} [CommRing B]

private def subset_scalar_term [DecidableEq ι] (J : Finset ι) (z : ℤ) : polynomial_algebra_2 ι B :=
  AddMonoidAlgebra.single (fun i => if i ∈ J then z else 0) 1

private theorem subset_scalar_term_mul [DecidableEq ι] (J : Finset ι) (a b : ℤ) :
    (subset_scalar_term J a : polynomial_algebra_2 ι B) * subset_scalar_term J b = subset_scalar_term J (a + b) := by
  rw [subset_scalar_term, subset_scalar_term, AddMonoidAlgebra.single_mul_single, mul_one, subset_scalar_term]
  congr 1
  funext i
  split_ifs <;> simp_all

private theorem subset_scalar_term_zero [DecidableEq ι] (J : Finset ι) :
    (subset_scalar_term J 0 : polynomial_algebra_2 ι B) = 1 := by
  rw [subset_scalar_term, AddMonoidAlgebra.one_def]
  congr 1
  funext i
  simp

private theorem subset_scalar_term_empty [DecidableEq ι] (z : ℤ) :
    (subset_scalar_term ∅ z : polynomial_algebra_2 ι B) = 1 := by
  rw [subset_scalar_term, AddMonoidAlgebra.one_def]
  congr 1

private theorem subset_scalar_term_neg_cancel [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (g : polynomial_algebra_2 ι B) : subset_scalar_term J (-z) * (subset_scalar_term J z * g) = g := by
  rw [← mul_assoc, subset_scalar_term_mul, neg_add_cancel, subset_scalar_term_zero, one_mul]

private theorem subset_scalar_term_erase [DecidableEq ι] {J : Finset ι} {j : ι} (hj : j ∈ J)
    (z : ℤ) : (subset_scalar_term J z : polynomial_algebra_2 ι B) = subset_scalar_term {j} z * subset_scalar_term (J.erase j) z := by
  rw [subset_scalar_term, subset_scalar_term, subset_scalar_term, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp [hj]
  · simp [h]

private theorem polynomial_ring_hom_X_pow [DecidableEq ι] (i : ι) (n : ℕ) :
    polynomial_ring_hom ι B (X i ^ n) = subset_scalar_term {i} n := by
  rw [map_pow, subset_scalar_term]
  simp only [polynomial_ring_hom, X, AddMonoidAlgebra.mapDomainRingHom_apply]
  erw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow]
  congr 1
  · funext k
    by_cases h : k = i <;> simp [exponent_to_int, h]
  · simp

private theorem map_prod_variable_pow [DecidableEq ι] (J : Finset ι) (n : ℕ) :
    polynomial_ring_hom ι B (∏ i ∈ J, X i ^ n) = subset_scalar_term J n := by
  induction J using Finset.induction_on with
  | empty => simp [subset_scalar_term_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, ih, polynomial_ring_hom_X_pow,
      subset_scalar_term_erase (Finset.mem_insert_self a s), Finset.erase_insert ha]

private theorem exponent_to_int_injective : Function.Injective (exponent_to_int ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [exponent_to_int] using congrFun h i

private theorem polynomial_ring_hom_injective : Function.Injective (polynomial_ring_hom ι B) :=
  AddMonoidAlgebra.mapDomain_injective exponent_to_int_injective

private theorem coeff_polynomial_ring_hom (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (polynomial_ring_hom ι B p).coeff (exponent_to_int ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective exponent_to_int_injective _ _

private theorem exists_support_of_mem_coeff_support {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (polynomial_ring_hom ι B p).coeff.support) :
    ∃ d ∈ p.support, exponent_to_int ι d = a := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support ha)

private theorem exists_polynomial_of_nonneg_support [Finite ι] (f : polynomial_algebra_2 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, polynomial_ring_hom ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ exponent_to_int_injective f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [exponent_to_int, hf a ha i]

private theorem neg_add_mem_support_of_shift {b a : ι → ℤ} {f : polynomial_algebra_2 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

private theorem supported_on_variables_mul_polynomial [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (p : MvPolynomial ι B) : supported_on_variables J (subset_scalar_term J z * polynomial_ring_hom ι B p) := fun a ha i hi => by
  obtain ⟨d, -, hd⟩ := exists_support_of_mem_coeff_support (neg_add_mem_support_of_shift ha)
  have := congrFun hd i
  simp only [exponent_to_int, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.neg_apply, hi,
    ↓reduceIte, neg_zero, zero_add] at this
  omega

private theorem homogeneous_subset_scalar_mul [Fintype ι] [DecidableEq ι] {d : ℤ}
    {g : polynomial_algebra_2 ι B} (hg : is_homogeneous_degree d g) (J : Finset ι) (z : ℤ) :
    is_homogeneous_degree (d + z * J.card) (subset_scalar_term J z * g) := fun a ha => by
  have := hg _ (neg_add_mem_support_of_shift ha)
  have hs : ∑ i, (if i ∈ J then z else 0) = z * J.card := by
    simp [Finset.sum_ite_mem, mul_comm]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib] at this
  linarith

private theorem polynomial_ring_hom_preserves_homogeneity [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) : is_homogeneous_degree n (polynomial_ring_hom ι B p) := fun a ha => by
  obtain ⟨d, hd, rfl⟩ := exists_support_of_mem_coeff_support ha
  have h := hp (Finsupp.mem_support_iff.1 hd)
  change Finsupp.weight (fun _ => 1) d = n at h
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at h
  simp only [exponent_to_int, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact_mod_cast h

private theorem mem_homogeneous_submodule_of_degree [Fintype ι] {p : MvPolynomial ι B}
    {n : ℕ} (h : is_homogeneous_degree n (polynomial_ring_hom ι B p)) : p ∈ homogeneousSubmodule ι B n := by
  rw [mem_homogeneousSubmodule]
  intro d hd
  have h' := h _ (by rwa [Finsupp.mem_support_iff, coeff_polynomial_ring_hom])
  change Finsupp.weight (fun _ => 1) d = n
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  simp only [exponent_to_int, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h'
  exact_mod_cast h'

private theorem eventually_exists_polynomial_lift_1 [Finite ι] [DecidableEq ι] {K : Finset ι}
    {g : polynomial_algebra_2 ι B} (hg : supported_on_variables K g) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∃ r, polynomial_ring_hom ι B r = subset_scalar_term K n * g := by
  have := Fintype.ofFinite ι
  refine ⟨g.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat,
    fun n hn => exists_polynomial_of_nonneg_support _ fun a ha i => ?_⟩
  have ha' := neg_add_mem_support_of_shift ha
  have h1 := (Finset.le_sup
    (f := fun i => (-(-(fun i => if i ∈ K then (n : ℤ) else 0) + a) i).toNat)
    (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha')
  by_cases hi : i ∈ K
  · simp only [Pi.add_apply, Pi.neg_apply, hi, ↓reduceIte] at h1
    omega
  · have := hg _ ha' i hi
    simpa [hi] using this

private theorem double_sum_bound {α β : Type*} [Fintype α] [Fintype β] (F : α → β → ℕ) (a : α) (b : β) :
    F a b ≤ ∑ a, ∑ b, F a b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

private theorem prod_mul_left_pow_apply [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (I : Finset ι)
    (n : ℕ) (v : MvPolynomial ι B ⧸ 𝔞) :
    (finset_endomorphism (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) I ^ n) v =
      Ideal.Quotient.mk 𝔞 (∏ i ∈ I, X i ^ n) * v := by
  have hlist : ∀ l : List ι,
      (l.map fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).prod =
        LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (l.map X).prod) := by
    intro l
    induction l with
    | nil => simp [LinearMap.mulLeft_one]; rfl
    | cons a l ih => simp [ih, LinearMap.mulLeft_mul, Module.End.mul_eq_comp]
  have h_le_702 : ((I.sort (· ≤ ·)).map X).prod = ∏ i ∈ I, (X i : MvPolynomial ι B) := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq I (r := (· ≤ ·)), Multiset.map_coe,
      Multiset.prod_coe]
  rw [finset_endomorphism, hlist, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, ← map_pow, h_le_702,
    Finset.prod_pow]

private theorem alternating_quotient_sum [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (N : ℕ)
    (r : Finset ι → MvPolynomial ι B) (J : Finset ι) :
    finset_operator_sum (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N
        (fun K => Ideal.Quotient.mk 𝔞 (r K)) J =
      Ideal.Quotient.mk 𝔞
        (∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * r (J.erase j))) := by
  simp [finset_operator_sum, LinearMap.pow_mulLeft, map_sum]

private theorem alternating_subset_scalar_sum [LinearOrder ι] (g : Finset ι → polynomial_algebra_2 ι B)
    (J : Finset ι) (z : ℤ) :
    subset_scalar_term J z * alternating_face_sum g J = ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card •
      (subset_scalar_term {j} z * (subset_scalar_term (J.erase j) z * g (J.erase j))) := by
  rw [alternating_face_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, subset_scalar_term_erase hj, mul_assoc]

theorem homogeneous_polynomial_principle : polynomial_tensor_extension_condition.{u} := by
  intro ι B _ _ _ C 𝔞 hrank h_arg_6268 hpres q m hex N c hc h_loc_20504
  set L := polynomial_ring_hom ι B
  set k₀ : Fin (C.rank 0) := ⟨0, by omega⟩
  have hlift : ∀ I : Finset ι, ∃ p : MvPolynomial ι B, p ∈ homogeneousSubmodule ι B (m + q * N) ∧
      (I.card = q → Ideal.Quotient.mk 𝔞 p = c I) ∧ (I.card ≠ q → p = 0) := by
    intro I
    by_cases hI : I.card = q
    · obtain ⟨⟨p, hp⟩, hpc⟩ := LinearMap.mem_range.1 (hc I hI)
      exact ⟨p, hp, fun _ => hpc, fun h => (h hI).elim⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => (hI h).elim, fun _ => rfl⟩
  choose P h_loc_23806 hPc hP0 using hlift
  set g : Finset ι → MvPolynomial ι B := fun J =>
    ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * P (J.erase j))
  have hg0 : ∀ J : Finset ι, J.card ≠ q + 1 → g J = 0 := fun J blo_104 =>
    Finset.sum_eq_zero fun j hj => by
      have := Finset.card_pos.2 ⟨j, hj⟩
      rw [hP0 _ (by rw [Finset.card_erase_of_mem hj]; omega), mul_zero, smul_zero]
  have h_loc_19198 : ∀ J : Finset ι, ∃ (M : ℕ) (U : Fin (C.rank 1) → MvPolynomial ι B),
      (J.card ≠ q + 1 → U = 0) ∧ (C.diff 0).mulVec U = fun _ => (∏ i ∈ J, X i ^ M) * g J := by
    intro J
    by_cases blo_104 : J.card = q + 1
    · obtain ⟨M, hM⟩ := h_loc_20504 J blo_104
      have hk : finset_operator_sum (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N c J =
          Ideal.Quotient.mk 𝔞 (g J) := by
        rw [← alternating_quotient_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only
        rw [hPc _ (by rw [Finset.card_erase_of_mem hj, blo_104]; rfl)]
      have hmem : (∏ i ∈ J, X i ^ M) * g J ∈ 𝔞 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← prod_mul_left_pow_apply, ← hk, hM]
      obtain ⟨U, hU⟩ := (hpres fun _ => (∏ i ∈ J, X i ^ M) * g J).2 fun _ => hmem
      exact ⟨M, U, fun h => (h blo_104).elim, hU⟩
    · exact ⟨0, 0, fun _ => rfl, by rw [Matrix.mulVec_zero, hg0 J blo_104, mul_zero]; rfl⟩
  choose M U h_loc_10578 hU using h_loc_19198
  set c' : Finset ι → Fin (C.rank 0) → polynomial_algebra_2 ι B := fun I _ => subset_scalar_term I (-N) * L (P I)
  set e : Finset ι → Fin (C.rank 1) → polynomial_algebra_2 ι B :=
    fun J => (subset_scalar_term J (-(N + M J : ℤ)) : polynomial_algebra_2 ι B) • (L ∘ U J)
  have hc' : FixedSupportCoefficients q c' :=
    ⟨fun I hI => by_contra fun h => hI (funext fun _ => by simp [c', hP0 I h]),
      fun I _ => supported_on_variables_mul_polynomial _ _ _⟩
  have h_loc_24456 : weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction 0 m) c' := fun I k => by
    by_cases hI : I.card = q
    · have := homogeneous_subset_scalar_mul
        (polynomial_ring_hom_preserves_homogeneity ((mem_homogeneousSubmodule _ _).1 (h_loc_23806 I))) I (-N)
      convert this using 1
      simp [GradedFreeComplex.polynomial_bound_of_radial_contraction, h_arg_6268, hI]
      ring
    · simp [c', hP0 I hI, is_homogeneous_degree]
  have he : FixedSupportCoefficients (q + 1) e :=
    ⟨fun J blo_104 => by_contra fun h => blo_104 (funext fun l => by simp [e, h_loc_10578 J h]),
      fun J l => show supported_on_variables J (subset_scalar_term J _ * L (U J l)) from supported_on_variables_mul_polynomial _ _ _⟩
  have h_loc_21703 : ∀ J, subset_scalar_term J N * alternating_face_sum (fun I => subset_scalar_term I (-N) * L (P I)) J = L (g J) := by
    intro J
    rw [alternating_subset_scalar_sum]
    simp only [g, map_sum, map_zsmul, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [polynomial_ring_hom_X_pow, ← mul_assoc (subset_scalar_term (J.erase j) _), subset_scalar_term_mul,
      add_neg_cancel, subset_scalar_term_zero, one_mul]
  have hcd : alternating_face_sum c' = C.graded_boundary 0 e := by
    funext J k
    have h1 : alternating_face_sum c' J k = alternating_face_sum (fun I => subset_scalar_term I (-N) * L (P I)) J := by
      simp [alternating_face_sum, c', Finset.sum_apply]
    rw [h1, ← subset_scalar_term_neg_cancel J N (alternating_face_sum _ J), h_loc_21703, graded_boundary, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul, ← RingHom.map_mulVec, hU, map_mul, map_prod_variable_pow,
      ← mul_assoc, subset_scalar_term_mul]
    congr 3
    ring
  obtain ⟨b', f, hb', h_arg_2589, hf, -, hcf⟩ := hex c' e hc' h_loc_24456 he hcd
  choose ScaleDominates h_le_2509 using fun K l => eventually_exists_polynomial_lift_1 (hb'.supported_on_of_depends_on K l)
  choose Nf h_loc_23878 using fun K l => eventually_exists_polynomial_lift_1 (hf.supported_on_of_depends_on K l)
  set N' := ∑ K, ∑ l, ScaleDominates K l + ∑ K, ∑ l, Nf K l
  choose r hr using fun K l => h_le_2509 K l (N + N') (by have := double_sum_bound ScaleDominates K l; omega)
  choose s hs using fun K l => h_loc_23878 K l (N + N') (by have := double_sum_bound Nf K l; omega)
  refine ⟨N', fun K => Ideal.Quotient.mk 𝔞 (r K k₀), fun K _ => ?_, fun I hI => ?_⟩
  · refine LinearMap.mem_range.2 ⟨⟨r K k₀, mem_homogeneous_submodule_of_degree ?_⟩, rfl⟩
    rw [hr]
    convert homogeneous_subset_scalar_mul (h_arg_2589 K k₀) K (N + N' : ℕ) using 1
    simp [GradedFreeComplex.polynomial_bound_of_radial_contraction, h_arg_6268]
    ring
  ·
    have key : L ((∏ i ∈ I, X i ^ N') * P I) = L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
        (X j ^ (N + N') * r (I.erase j) k₀) + (C.diff 0).mulVec (s I) k₀) := by
      have h := congrArg (subset_scalar_term I (N + N' : ℕ) * ·) (congrFun (congrFun hcf I) k₀)
      simp only [Pi.add_apply, mul_add] at h
      have h_loc_21971 : subset_scalar_term I (N + N' : ℕ) * c' I k₀ = L ((∏ i ∈ I, X i ^ N') * P I) := by
        rw [map_mul, map_prod_variable_pow, ← mul_assoc, subset_scalar_term_mul]
        congr 2
        push_cast
        ring
      have h_loc_7212 : subset_scalar_term I (N + N' : ℕ) * alternating_face_sum b' I k₀ =
          L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
            (X j ^ (N + N') * r (I.erase j) k₀)) := by
        have : alternating_face_sum b' I k₀ = alternating_face_sum (fun K => b' K k₀) I := by
          simp [alternating_face_sum, Finset.sum_apply]
        rw [this, alternating_subset_scalar_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, map_mul, polynomial_ring_hom_X_pow, hr]
      have hfI : subset_scalar_term I (N + N' : ℕ) * C.graded_boundary 0 f I k₀ =
          L ((C.diff 0).mulVec (s I) k₀) := by
        have : (subset_scalar_term I (N + N' : ℕ) : polynomial_algebra_2 ι B) • f I = L ∘ s I :=
          funext fun l => (hs I l).symm
        rw [graded_boundary, ← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul, this,
          ← RingHom.map_mulVec]
      rw [map_add, ← h_loc_21971, ← h_loc_7212, ← hfI, h]
    have exists_mvpolynomial_of_bivariate := polynomial_ring_hom_injective key
    rw [prod_mul_left_pow_apply, ← hPc I hI, ← map_mul, alternating_quotient_sum, exists_mvpolynomial_of_bivariate, map_add, add_eq_left.2]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hpres _).1 ⟨s I, rfl⟩ k₀

end w_arith.AbelianHeights_1.curve_open_pair_data

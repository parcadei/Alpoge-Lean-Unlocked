module
public import P.PolynomialExpressionBoundMapOfMonomial_M56476

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses.mv_polynomial_criterion_2
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.exists_symplectic_action_with_shift.DifferentialExactness w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)
open Fintype (card)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
lemma frobenius_substitution_x {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : RelationTerm fun _ : ι => m + 1) :
    polynomial_expression_bound_map_of_monomials p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
lemma substitution_const {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (s : S) :
    polynomial_expression_bound_map_of_monomials p m J (C s : Pol_101 S fun _ : ι => m + 1) = C s :=
  MvPolynomial.aeval_C _ _

lemma map_linear_fraction_generators {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S] [CharP S p]
    (J : ι → κ → S) (B : κ → μ → S) (P : Pol_101 S fun _ : ι => m + 1) :
    polynomial_expression_bound_map_of_monomials p m B (polynomial_expression_bound_map_of_monomials p m J P) = polynomial_expression_bound_map_of_monomials p m (fun l a => ∑ k, J l k * B k a) P := by
  have : ExpChar S p := ExpChar.prime (Fact.out)
  have h : (polynomial_expression_bound_map_of_monomials p m B).comp (polynomial_expression_bound_map_of_monomials p m J) = polynomial_expression_bound_map_of_monomials p m (fun l a => ∑ k, J l k * B k a) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, frobenius_substitution_x, frobenius_substitution_x, map_sum]
    simp only [map_mul, substitution_const, sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [frobenius_substitution_x]
    simp only [Finset.mul_sum]
  exact congrArg (fun φ => φ P) h

omit [Fact p.Prime] in
lemma map_fraction_generators {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (J : ι → κ → S) (P : Pol_101 S fun _ : ι => m + 1) :
    (polynomial_expression_bound_map_of_monomials p m J P).map f = polynomial_expression_bound_map_of_monomials p m (fun l k => f (J l k)) (P.map f) := by
  have h : (MvPolynomial.map f).comp (polynomial_expression_bound_map_of_monomials p m J).toRingHom =
      (polynomial_expression_bound_map_of_monomials p m (fun l k => f (J l k))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substitution_const,
        MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, frobenius_substitution_x,
        MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (MvPolynomial.map_X _ _)
  exact congrArg (fun φ => φ P) h

lemma map_coordinate_eval {ι K S S' : Type} [CommRing K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (z : WittCoordinateLift p ι S) (Q : Pol_101 K dep) :
    f (ev K dep z Q) = ev K dep (WittCoordinateLift.map (f : S →+* S') z) Q := by
  simp only [Ari_102.Pri_101.PolynomialElimination_2.ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

lemma polynomial_hom_of_constants_and_variables {ι K S S' : Type} [Field K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] (f : S →ₐ[K] S') (x : WittCoordinateLift p ι S) (Q : AnalyticCoordinateData K (m + 1) ι) :
    (shift p m x Q).map (f : S →+* S') = shift p m (WittCoordinateLift.map (f : S →+* S') x) Q := by
  have h := map_coordinate_eval (MvPolynomial.mapAlgHom (σ := RelationTerm fun _ : ι => m + 1) f)
    (WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : ι => m + 1) x + exists_universal_support_polynomial p _ S) Q
  rw [MvPolynomial.mapAlgHom_apply] at h
  have hz : WittCoordinateLift.map ((MvPolynomial.mapAlgHom (σ := RelationTerm fun _ : ι => m + 1) f :
      Pol_101 S (fun _ : ι => m + 1) →ₐ[K] Pol_101 S' fun _ : ι => m + 1) :
      Pol_101 S (fun _ : ι => m + 1) →+* Pol_101 S' fun _ : ι => m + 1)
      (WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : ι => m + 1) x + exists_universal_support_polynomial p _ S) =
      WittCoordinateLift.map (C : S' →+* Pol_101 S' fun _ : ι => m + 1) (WittCoordinateLift.map (f : S →+* S') x) + exists_universal_support_polynomial p _ S' := by
    funext l
    simp only [WittCoordinateLift.map, Pi.add_apply, map_add]
    congr 1
    · refine WittVector.ext fun j => ?_
      simp [WittVector.map_coeff]
    · refine WittVector.ext fun j => ?_
      simp only [WittVector.map_coeff, Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial, WittVector.coeff_mk]
      split_ifs
      · exact MvPolynomial.map_X _ _
      · simp
  unfold shift
  rw [h, hz]

omit [Fact p.Prime] in
lemma map_weighted_sum_on_count_fiber {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (w : ℕ)
    (P : Pol_101 S fun _ : ι => m + 1) : (weighted_sum_on_count_fibre p m w P).map f = weighted_sum_on_count_fibre p m w (P.map f) := by
  classical
  ext a
  simp only [weighted_sum_on_count_fibre, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

omit [Fact p.Prime] in
lemma map_submodule_eq_sup_of_surjective {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {w : ℕ}
    {P : Pol_101 S fun _ : ι => m + 1} (h : UniformSectionFrameBounds p m w P) : UniformSectionFrameBounds p m w (P.map f) :=
  fun a ha => h a (support_map_subset f P ha)

lemma shift_congr {ι K S : Type} [Field K] [CommRing S] [Algebra K S] {x y : WittCoordinateLift p ι S}
    (h : ∀ l, ∀ j < m + 1, (x l).coeff j = (y l).coeff j) (Q : AnalyticCoordinateData K (m + 1) ι) :
    shift p m x Q = shift p m y Q := by
  unfold shift
  congr 1
  apply Ari_102.Pri_101.PolynomialElimination_2.ev_eq_of_truncate_eq
  intro l
  simp only [Pi.add_apply, map_add]
  congr 1
  ext i
  simp only [WittCoordinateLift.map, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [h l i i.2]

omit [Fact p.Prime] in
lemma universal_witt_coeff {ι S : Type} [CommRing S] (v : RelationTerm fun _ : ι => m + 1) :
    (Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial p (fun _ : ι => m + 1) S v.1.1).coeff v.1.2 = X v := by
  unfold Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial
  simp only [WittVector.coeff_mk, v.2, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
lemma monomial_fixed_by_truncation {ι K S : Type} [Field K] [CommRing S] [Algebra K S]
    (I : Mat_100 fun _ : ι => m + 1) :
    ev K _ (exists_universal_support_polynomial p (fun _ : ι => m + 1) S) (monomial I (1 : K)) = monomial I 1 := by
  rw [Ari_102.Pri_101.PolynomialElimination_2.ev, aeval_monomial, monomial_eq, map_one, one_mul, C_1, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (· ^ I v) (universal_witt_coeff (p := p) v)

lemma fourier_coeff_translate {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S)
    (Q : AnalyticCoordinateData K (m + 1) ι) (a : Mat_100 fun _ : ι => m + 1) :
    (shift p m x Q).coeff a = ev K _ x (D p K a Q) := by
  classical
  have key := exists_eval_sub_eq_sum (WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : ι => m + 1) x) (exists_universal_support_polynomial p _ S) Q
    (subset_refl _)
  have hC : ∀ I, ev K _ (WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : ι => m + 1) x) (D p K I Q) =
      C (ev K _ x (D p K I Q)) := by
    intro I
    simp only [Ari_102.Pri_101.PolynomialElimination_2.ev]
    rw [← MvPolynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1
  rw [shift, key, coeff_sum]
  simp_rw [hC, monomial_fixed_by_truncation, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [derivation_eq_sum_pderiv_1, h, map_zero]

lemma valuation_refinement_mono {ι K S : Type} [Field K] [CommRing S] [Algebra K S] [DecidableEq ι]
    (x : WittCoordinateLift p ι S) (Q : AnalyticCoordinateData K (m + 1) ι) :
    ∀ a ∈ (shift p m x Q).support, ∃ b ∈ Q.support, ∀ l, exists_ring_maps_with_nilpotent_images p a l ≤ exists_ring_maps_with_nilpotent_images p b l := by
  intro a ha
  rw [mem_support_iff, fourier_coeff_translate] at ha
  have hD : D p K a Q ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨a', ha'⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  obtain ⟨b, hb, hbt⟩ := exists_support_of_derivative_support ha'
  exact ⟨b, hb, fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _⟩

lemma coeff_eq_constant_coeff_derivative {ι K : Type} [Field K] (Q : AnalyticCoordinateData K (m + 1) ι)
    (a : Mat_100 fun _ : ι => m + 1) : Q.coeff a = constantCoeff (D p K a Q) := by
  have h1 : shift p m (0 : WittCoordinateLift p ι K) Q = Q := by
    have h0 : WittCoordinateLift.map (C : K →+* Pol_101 K fun _ : ι => m + 1) (0 : WittCoordinateLift p ι K) + exists_universal_support_polynomial p _ K =
        exists_universal_support_polynomial p _ K := by
      funext l
      simp [WittCoordinateLift.map]
    rw [shift, h0]
    conv_rhs => rw [← AlgHom.id_apply (R := K) Q, ← aeval_X_left]
    simp only [Ari_102.Pri_101.PolynomialElimination_2.ev]
    congr 2
    funext v
    exact universal_witt_coeff v
  have h2 := fourier_coeff_translate (p := p) (m := m) (0 : WittCoordinateLift p ι K) Q a
  rw [h1] at h2
  rw [h2]
  simp only [Ari_102.Pri_101.PolynomialElimination_2.ev, WittVector.zero_coeff, Pi.zero_apply]
  rw [← eval_zero, ← coe_aeval_eq_eval]
  rfl

omit [Fact p.Prime] in
lemma term_le_fibre_bound {ι : Type} [DecidableEq ι] (a : Mat_100 fun _ : ι => m + 1)
    (v : RelationTerm fun _ : ι => m + 1) : a v * p ^ v.1.2 ≤ exists_ring_maps_with_nilpotent_images p a v.1.1 := by
  classical
  rw [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum]
  by_cases wed_100 : v ∈ a.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => a u • (if u.1.1 = v.1.1 then
      p ^ u.1.2 else 0)) (fun _ _ => Nat.zero_le _) wed_100)
    simp
  · rw [Finsupp.notMem_support_iff.mp wed_100, zero_mul]
    exact Nat.zero_le _

lemma shift_frame_bounds_nonzero {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : WittCoordinateLift p ι Ω)
    (Q : AnalyticCoordinateData K (m + 1) ι) (hQ : Q ≠ 0) :
    ∃ w, UniformSectionFrameBounds p m w (shift p m x Q) ∧ weighted_sum_on_count_fibre p m w (shift p m x Q) ≠ 0 := by
  classical
  have eva_108 : shift p m x Q ≠ 0 := by
    have hs : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
    obtain ⟨t, ht⟩ := Finset.exists_maximal (hs.image (exists_ring_maps_with_nilpotent_images p))
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht.1
    have hsupp : ∀ a' ∈ (D p K I Q).support, a' = 0 := by
      intro a' ha'
      obtain ⟨b, hb, hbt⟩ := exists_support_of_derivative_support ha'
      have hle : exists_ring_maps_with_nilpotent_images p I ≤ exists_ring_maps_with_nilpotent_images p b := fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _
      have has_independent_restrictions := ht.2 (Finset.mem_image_of_mem _ hb) hle
      have hz : ∀ l, exists_ring_maps_with_nilpotent_images p a' l = 0 := by
        intro l
        have h1 := has_independent_restrictions l
        rw [hbt, Pi.add_apply] at h1
        exact Nat.le_zero.mp (add_le_iff_nonpos_left.mp h1)
      ext v
      by_contra wed_100
      have h1 := term_le_fibre_bound (p := p) a' v
      rw [hz] at h1
      have : 0 < a' v * p ^ v.1.2 :=
        Nat.mul_pos (Nat.pos_of_ne_zero wed_100) (pow_pos (Fact.out : p.Prime).pos _)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at wed_100
      omega
    have h_le_1179 : D p K I Q = C (Q.coeff I) := by
      ext a
      rw [coeff_C]
      split_ifs with h
      · subst h
        rw [coeff_eq_constant_coeff_derivative (p := p) (m := m) Q I, constantCoeff_eq]
      · by_contra hc
        exact h (hsupp a (mem_support_iff.mpr hc)).symm
    intro h0
    have h1 : (shift p m x Q).coeff I = 0 := by rw [h0, coeff_zero_mem_weight_filtration]
    rw [fourier_coeff_translate, h_le_1179] at h1
    simp only [Ari_102.Pri_101.PolynomialElimination_2.ev, aeval_C] at h1
    exact (mem_support_iff.mp hI) ((map_eq_zero_iff _ (algebraMap K Ω).injective).mp h1)
  have hs : (shift p m x Q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp eva_108)
  obtain ⟨a₀, ha₀, stable_subspace_of_commuting_span⟩ := (shift p m x Q).support.exists_min_image
    (Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) => relation_term_weight_2 p m v.1.2)) hs
  refine ⟨Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) => relation_term_weight_2 p m v.1.2) a₀,
    fun a ha => stable_subspace_of_commuting_span a ha, fun h => ?_⟩
  have h1 := congrArg (fun F : Pol_101 Ω (fun _ : ι => m + 1) => F.coeff a₀) h
  simp only [coeff_zero_mem_weight_filtration] at h1
  rw [weighted_sum_on_count_fibre, coeff_weightedHomogeneousComponent] at h1
  simp only [↓reduceIte] at h1
  exact mem_support_iff.mp ha₀ h1

omit [Fact p.Prime] in
lemma relation_weight_eq {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (a : Mat_100 dep)
    (U : Finset ι) :
    ∑ k ∈ U, exists_ring_maps_with_nilpotent_images p a k =
      Finsupp.weight (fun v : RelationTerm dep => if v.1.1 ∈ U then p ^ v.1.2 else 0) a := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]

omit [Fact p.Prime] in
lemma weight_single_one_1 {τ : Type} (ω : τ → ℕ) (v : τ) :
    Finsupp.weight ω (Finsupp.single v 1) = ω v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

lemma weight_mul_le_1 {τ S : Type} [CommRing S] (ω : τ → ℕ) {F G : MvPolynomial τ S}
    {c d : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c)
    (hG : ∀ a ∈ G.support, Finsupp.weight ω a ≤ d) :
    ∀ a ∈ (F * G).support, Finsupp.weight ω a ≤ c + d := by
  classical
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [map_add]
  exact add_le_add (hF y hy) (hG z hz)

lemma weight_le_mul_prime_pow {τ S : Type} [CommRing S] (ω : τ → ℕ) {F : MvPolynomial τ S}
    {c : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c) (n : ℕ) :
    ∀ a ∈ (F ^ n).support, Finsupp.weight ω a ≤ n * c := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    have := weight_mul_le_1 ω ih hF a ha
    linarith [this, show (n + 1) * c = n * c + c by ring]

lemma support_weight_prod_le {τ S α : Type} [CommRing S] (ω : τ → ℕ) (s : Finset α)
    (F : α → MvPolynomial τ S) (c : α → ℕ) (hF : ∀ i ∈ s, ∀ a ∈ (F i).support,
      Finsupp.weight ω a ≤ c i) :
    ∀ a ∈ (∏ i ∈ s, F i).support, Finsupp.weight ω a ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | insert j s hj ih =>
    intro a ha
    rw [Finset.prod_insert hj] at ha
    rw [Finset.sum_insert hj]
    exact weight_mul_le_1 ω (hF j (Finset.mem_insert_self j s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)) a ha

lemma linear_substitution_support {ι κ S : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing S] (J : ι → κ → S) (P : Pol_101 S fun _ : ι => m + 1) (U : Finset κ) (V : Finset ι)
    (hUV : ∀ l k, k ∈ U → J l k ≠ 0 → l ∈ V) :
    ∀ a ∈ (polynomial_expression_bound_map_of_monomials p m J P).support, ∃ b ∈ P.support, ∑ k ∈ U, exists_ring_maps_with_nilpotent_images p a k ≤ ∑ l ∈ V, exists_ring_maps_with_nilpotent_images p b l := by
  classical
  set h_loc_23455 : RelationTerm (fun _ : κ => m + 1) → ℕ := fun v => if v.1.1 ∈ U then p ^ v.1.2 else 0
  set h_loc_3400 : RelationTerm (fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 ∈ V then p ^ v.1.2 else 0
  have hX : ∀ v : RelationTerm (fun _ : ι => m + 1), ∀ a ∈ (polynomial_expression_bound_map_of_monomials p m J (X v)).support,
      Finsupp.weight h_loc_23455 a ≤ h_loc_3400 v := by
    intro v a ha
    simp only [polynomial_expression_bound_map_of_monomials, aeval_X] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (support_sum ha)
    have hk' := support_mul _ _ hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hk'
    rw [C_apply] at hy
    have hy0 : y = 0 := Finset.mem_singleton.mp (support_monomial_subset hy)
    change z ∈ (monomial (Finsupp.single _ 1) (1 : S)).support at hz
    have h_loc_8439 := Finset.mem_singleton.mp (support_monomial_subset hz)
    subst hy0; subst h_loc_8439
    rw [zero_add]
    erw [weight_single_one_1]
    simp only [h_loc_23455, h_loc_3400]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 (hUV _ _ h1 fun h0 => ?_)
      rw [h0, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)), C_0, zero_mul] at hk
      simp at hk
    · exact Nat.zero_le _
    · exact le_rfl
  have h_monic_17 : ∀ (b : Mat_100 fun _ : ι => m + 1) (c : S), ∀ a ∈ (polynomial_expression_bound_map_of_monomials p m J (monomial b c)).support,
      Finsupp.weight h_loc_23455 a ≤ Finsupp.weight h_loc_3400 b := by
    intro b c a ha
    simp only [polynomial_expression_bound_map_of_monomials, aeval_monomial] at ha
    have h1 : ∀ a ∈ (algebraMap S (Pol_101 S fun _ : κ => m + 1) c).support, Finsupp.weight h_loc_23455 a ≤ 0 := by
      intro a ha
      rw [MvPolynomial.algebraMap_eq, C_apply] at ha
      rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
    have h2 := support_weight_prod_le h_loc_23455 b.support (fun v => (polynomial_expression_bound_map_of_monomials p m J (X v)) ^ b v) (fun v => b v * h_loc_3400 v)
      (fun v _ => weight_le_mul_prime_pow h_loc_23455 (hX v) (b v))
    have := weight_mul_le_1 h_loc_23455 h1 (by simpa [Finsupp.prod, polynomial_expression_bound_map_of_monomials] using h2) a ha
    rw [zero_add] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  intro a ha
  rw [as_sum P, map_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, ?_⟩
  rw [relation_weight_eq, relation_weight_eq]
  exact h_monic_17 b _ a hab

lemma adjoint_weight_one_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι] (I : Mat_100 fun _ : ι => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) I = ((∑ i, exists_ring_maps_with_nilpotent_images p I i : ℕ) : ℝ) / (p : ℝ) ^ m := by
  rw [show (∑ i, exists_ring_maps_with_nilpotent_images p I i) = ∑ i ∈ Finset.univ, exists_ring_maps_with_nilpotent_images p I i from rfl, relation_weight_eq]
  simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul,
    Finset.mem_univ, ite_true, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [nsmul_eq_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

lemma weighted_homogeneous_subst {σ τ R : Type} [CommSemiring R] {w : σ → ℕ}
    {w' : τ → ℕ} (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v))
    {F : MvPolynomial σ R} {n : ℕ} (hF : IsWeightedHomogeneous w F n) :
    IsWeightedHomogeneous w' (aeval g F) n := by
  classical
  rw [F.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  rw [aeval_monomial, Finsupp.prod]
  have ha' : Finsupp.weight w a = n := hF (mem_support_iff.mp ha)
  have h := (IsWeightedHomogeneous.prod a.support (fun i => g i ^ a i) (fun i => a i • w i)
    (fun i _ => (hg i).pow (a i))).C_mul (F.coeff a)
  convert h using 1
  · rw [algebraMap_eq]
  · rw [← ha', Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
lemma weighted_sum_support_weight {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (w : ℕ)
    (P : Pol_101 S fun _ : ι => m + 1) :
    ∀ a ∈ (polynomial_expression_bound_map_of_monomials p m J (weighted_sum_on_count_fibre p m w P)).support,
      Finsupp.weight (fun v => relation_term_weight_2 p m v.1.2) a = w := by
  intro a ha
  have hom := weighted_homogeneous_subst
    (w := fun v : RelationTerm (fun _ : ι => m + 1) => relation_term_weight_2 p m v.1.2)
    (w' := fun v : RelationTerm (fun _ : κ => m + 1) => relation_term_weight_2 p m v.1.2)
    (fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : RelationTerm fun _ : κ => m + 1))
    (fun v => by
      apply IsWeightedHomogeneous.sum
      intro k _
      have h := (isWeightedHomogeneous_C
        (fun v : RelationTerm (fun _ : κ => m + 1) => relation_term_weight_2 p m v.1.2) (J v.1.1 k ^ p ^ v.1.2)).mul
        (isWeightedHomogeneous_X S (fun v : RelationTerm (fun _ : κ => m + 1) => relation_term_weight_2 p m v.1.2)
          (⟨(k, v.1.2), v.2⟩ : RelationTerm fun _ : κ => m + 1))
      rw [zero_add] at h
      exact h)
    (weightedHomogeneousComponent_isWeightedHomogeneous w P)
  exact hom (mem_support_iff.mp ha)

def bivariate_to_trivariate_substitution (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    RelationTerm (fun _ : μ => m + 1) → RelationTerm (fun _ : ν => m + 1) :=
  fun v => ⟨(e v.1.1, v.1.2), v.2⟩

lemma coordinate_substitution_injective (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Function.Injective (bivariate_to_trivariate_substitution m e) := by
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun z => z.1) h
  simp only [bivariate_to_trivariate_substitution, Prod.mk.injEq] at h'
  exact Prod.ext (e.injective h'.1) h'.2

omit [Fact p.Prime] in
lemma derivative_rename_equiv {μ ν S : Type} [Fintype μ] [Fintype ν] [CommRing S] (e : μ ≃ ν)
    (a : μ → μ → S) (P : Pol_101 S fun _ : μ => m + 1) :
    polynomial_expression_bound_map_of_monomials p m (fun i j => a (e.symm i) (e.symm j)) (rename (bivariate_to_trivariate_substitution m e) P) =
      rename (bivariate_to_trivariate_substitution m e) (polynomial_expression_bound_map_of_monomials p m a P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  simp only [polynomial_expression_bound_map_of_monomials, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul, rename_C]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · simp [bivariate_to_trivariate_substitution]
  · exact (rename_X (R := S) (bivariate_to_trivariate_substitution m e) (⟨(k, v.1.2), v.2⟩ : RelationTerm fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
lemma reindexed_weight_eq {μ ν : Type} [DecidableEq μ] [DecidableEq ν] (e : μ ≃ ν)
    (I : Mat_100 fun _ : μ => m + 1) (i : μ) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.mapDomain (bivariate_to_trivariate_substitution m e) I) (e i) = exists_ring_maps_with_nilpotent_images p I i := by
  unfold exists_ring_maps_with_nilpotent_images
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [bivariate_to_trivariate_substitution]

lemma lex_support_substitution (hT : derivation_finset_family_compatibility) {μ : Type} [Fintype μ] [DecidableEq μ] {n : ℕ}
    (e : μ ≃ Fin n) {S : Type} [CommRing S] (P : Pol_101 S fun _ : μ => m + 1)
    (I : Mat_100 fun _ : μ => m + 1) (a : μ → μ → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => exists_ring_maps_with_nilpotent_images p I' (e.symm i)) ≤
      toLex (fun i => exists_ring_maps_with_nilpotent_images p I (e.symm i)))
    (ha : ∀ i j, e j < e i → a i j = 0) :
    (polynomial_expression_bound_map_of_monomials p m a P).coeff I = (∏ i, a i i ^ exists_ring_maps_with_nilpotent_images p I i) * P.coeff I := by
  classical
  have hlo_166 : ∀ J : Mat_100 fun _ : μ => m + 1,
      exists_ring_maps_with_nilpotent_images p (Finsupp.mapDomain (bivariate_to_trivariate_substitution m e) J) = fun i => exists_ring_maps_with_nilpotent_images p J (e.symm i) := by
    intro J
    funext i
    simpa using reindexed_weight_eq (p := p) e J (e.symm i)
  have key := hT p m n S (rename (bivariate_to_trivariate_substitution m e) P) (Finsupp.mapDomain (bivariate_to_trivariate_substitution m e) I)
    (fun i j => a (e.symm i) (e.symm j)) ?_ ?_
  · rw [derivative_rename_equiv, coeff_rename_mapDomain _ (coordinate_substitution_injective m e),
      coeff_rename_mapDomain _ (coordinate_substitution_injective m e)] at key
    rw [key]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [reindexed_weight_eq]
  · intro I' hI'
    rw [support_rename_of_injective (coordinate_substitution_injective m e), Finset.mem_image] at hI'
    obtain ⟨J, blo_104, rfl⟩ := hI'
    rw [hlo_166, hlo_166]
    exact hI J blo_104
  · intro i j hij
    apply ha
    simpa using hij

lemma lex_leading_term (hT : derivation_finset_family_compatibility) {r' r : ℕ} {S : Type} [CommRing S]
    (P : Pol_101 S fun _ : Fin r' ⊕ Fin r => m + 1) (I : Mat_100 fun _ : Fin r' ⊕ Fin r => m + 1)
    (a : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => exists_ring_maps_with_nilpotent_images p I' (finSumFinEquiv.symm i)) ≤
      toLex (fun i => exists_ring_maps_with_nilpotent_images p I (finSumFinEquiv.symm i)))
    (ha : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → a i j = 0) :
    (polynomial_expression_bound_map_of_monomials p m a P).coeff I = (∏ i, a i i ^ exists_ring_maps_with_nilpotent_images p I i) * P.coeff I :=
  lex_support_substitution hT finSumFinEquiv P I a hI ha


end Helpers

end w_arith.V.CoprimeSumHypotheses.mv_polynomial_criterion_2

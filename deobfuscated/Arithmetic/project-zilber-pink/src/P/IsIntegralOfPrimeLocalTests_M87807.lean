import P.PolynomialExpressionBoundMapOfMonomial_M48035

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMethods.M.PolynomialAlgebras
open MvPolynomial Set Function finite_scale_index.exists_large_orbit_image_subset
open Algebra (adjoin subset_adjoin adjoin_le)
variable {k R κ τ : Type} [Field k] [CommRing R] [Algebra k R] {O K : Subring k} {z : κ → R}

theorem coeff_add_3 {A : Type} [CommRing A] (P Q : MvPolynomial κ A) (d : κ →₀ ℕ) : (P + Q).coeff d = P.coeff d + Q.coeff d := by simp
theorem lift {P : MvPolynomial κ k} (h : ∀ d, P.coeff d ∈ O) : ∃ Q, map O.subtype Q = P :=
  mem_range_map_iff_coeffs_subset.2 fun c u => by
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 u
    exact ⟨⟨_, h d⟩, rfl⟩
theorem aeval_mem_adjoin_of_coeff_mem (z : κ → R) {P : MvPolynomial κ k} (h : ∀ d, P.coeff d ∈ O) : aeval z P ∈ adjoin O (range z) :=
  (lift h).elim fun Q e => adjugate_entry_mem.2 ⟨Q, by rw [← e, map_aeval_int_1]⟩
theorem support_sum_eq_eval {A : Type} [CommRing A] [Algebra A R] (z : κ → R) (P : MvPolynomial κ A) :
    ∑ d ∈ P.support, P.coeff d • d.prod (fun i n => z i ^ n) = aeval z P := by
  rw [aeval_def, eval₂_eq]
  exact Finset.sum_congr rfl fun d _ => Algebra.smul_def _ _
theorem mem_submonoid_of_conjugate_period_lattice {A : Type} [CommRing A] [Algebra A R] {S : Subalgebra A R} (h : ∀ i, z i ∈ S) (d : κ →₀ ℕ) :
    d.prod (fun i n => z i ^ n) ∈ S := prod_mem (S := S) fun i _ => pow_mem (h i) _

def LieDirectSumDecomposition (K : Subring k) (z : κ → R) : Prop := ∀ (φ : k →ₗ[K] K) (ι : Type) (t : Finset ι) (c : ι → k) (f : ι → R) (g : R),
  (∀ j ∈ t, f j ∈ adjoin K (range z)) → g ∈ adjoin K (range z) → ∑ j ∈ t, c j • f j = g → ∑ j ∈ t, φ (c j) • f j = φ 1 • g
theorem derivative_transformed_section {G : Set (MvPolynomial κ k)} (hG : RingHom.ker (aeval (R := k) z) = Ideal.span G)
    (l : ∀ g ∈ G, ∀ d, g.coeff d ∈ K) : LieDirectSumDecomposition K z := fun φ ι t c f g h h' e => by
  classical
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : MvPolynomial κ k →+ MvPolynomial κ k, ∀ P d, (Φ P).coeff d = φ (P.coeff d) := by
    have u : ∀ (P : MvPolynomial κ k) d, (∑ a ∈ P.support, monomial a (φ (P.coeff a)).1).coeff d = φ (P.coeff d) :=
      fun P d => by
        simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
        split_ifs with m
        · rfl
        · rw [notMem_support_iff.1 m, map_zero]; rfl
    exact ⟨AddMonoidHom.mk' (fun P => ∑ a ∈ P.support, monomial a (φ (P.coeff a)).1) fun P Q => MvPolynomial.ext _ _ fun d => by
      rw [coeff_add_3, u, u, u, coeff_add_3, map_add]; rfl, u⟩
  have p : ∀ (a : k) (P : MvPolynomial κ k), (∀ d, P.coeff d ∈ K) → Φ (a • P) = (φ a).1 • P := fun a P u =>
    MvPolynomial.ext _ _ fun d => by
      rw [hΦ, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ a).1]
      exact congrArg Subtype.val (φ.map_smul ⟨_, u d⟩ a)
  have q : ∀ P ∈ Ideal.span G, ∀ Q, aeval z (Φ (Q * P)) = 0 := fun P u => by
    induction u using Submodule.span_induction with
    | mem g u =>
      intro Q
      induction Q using MvPolynomial.induction_on' with
      | monomial a b =>
        rw [show monomial a b * g = b • (monomial a 1 * g) by rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one],
          p _ _ fun d => by
            rw [coeff_monomial_mul']
            split_ifs
            exacts [mul_mem (one_mem _) (l g u _), zero_mem _],
          map_smul, map_mul, show aeval z g = 0 from hG.ge (Ideal.subset_span u), mul_zero, smul_zero]
      | add _ _ a b => rw [add_mul, map_add, map_add, a, b, add_zero]
    | zero => simp
    | add _ _ _ _ a b => intro Q; rw [mul_add, map_add, map_add, a, b, add_zero]
    | smul a _ _ b => intro Q; rw [smul_eq_mul, ← mul_assoc, b]
  have p' : ∀ (a : k) (P : MvPolynomial κ K), aeval z (Φ (a • map K.subtype P)) = φ a • aeval z P := fun a P => by
    rw [p _ _ fun d => by rw [coeff_map]; exact Subtype.property _, map_smul, map_aeval_int_1]
    rfl
  choose! P hP using fun j u => adjugate_entry_mem.1 (h j u)
  obtain ⟨Q, rfl⟩ := adjugate_entry_mem.1 h'
  have := q (∑ j ∈ t, c j • map K.subtype (P j) - (1 : k) • map K.subtype Q) (hG.le (by
    rw [RingHom.mem_ker, map_sub, map_sum, one_smul, map_aeval_int_1, ← e, sub_eq_zero]
    exact Finset.sum_congr rfl fun j u => by rw [map_smul, map_aeval_int_1, hP j u])) 1
  rw [one_mul, map_sub, map_sub, map_sum, map_sum, p', sub_eq_zero] at this
  exact (Finset.sum_congr rfl fun j u => by rw [p', hP j u]).trans this

theorem exists_embedding_transcendental_image (o : IsField K) : Module.Free K k := by
  let := o.toField
  exact Module.Free.of_divisionRing K k
theorem LieDirectSumDecomposition.algebraic_independent_of_adjoin_eq_top [Nontrivial R] (h : LieDirectSumDecomposition K z) (o : IsField K) {s : Set R} (u : ∀ f ∈ s, f ∈ adjoin K (range z))
    (v : LinearIndepOn (K.map (algebraMap k R)) id s) : LinearIndepOn k id s := by
  have := exists_embedding_transcendental_image o
  refine linearIndepOn_iff'.2 fun t g w e i hi => (Module.forall_dual_apply_eq_zero_iff K (g i)).1 fun φ => ?_
  exact Subtype.ext ((map_eq_zero _).1 (congrArg Subtype.val (linearIndepOn_iff'.1 v t
    (fun j => ⟨_, (φ (g j)).1, (φ (g j)).2, rfl⟩) w ((Finset.sum_congr rfl fun j _ => (Algebra.smul_def (φ (g j)).1 j).symm).trans
      ((h φ _ t g id 0 (fun j a => u j (w a)) (zero_mem _) e).trans (smul_zero _))) i hi)))
theorem LieDirectSumDecomposition.exists_nonzero_coeff_expansion (h : LieDirectSumDecomposition K z) (o : IsField K) {ι : Type} (t : Finset ι) (c : ι → k) {f : ι → R} {g : R}
    (a : ∀ j ∈ t, f j ∈ adjoin K (range z)) (b : g ∈ adjoin K (range z)) (e : ∑ j ∈ t, c j • f j = g) :
    ∃ c' : ι → K, ∑ j ∈ t, c' j • f j = g := by
  have := exists_embedding_transcendental_image o
  obtain ⟨φ, n⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K (1 : k)).1 one_ne_zero)
  obtain ⟨u, v⟩ := o.mul_inv_cancel n
  exact ⟨_, (h (u • φ) ι t c f g a b e).trans (by rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, v, one_smul])⟩
theorem LieDirectSumDecomposition.exists_prime_le_of_derivative_det_not_mem (h : LieDirectSumDecomposition K z) (o : IsField K) {w : τ → R} (a : ∀ i, w i ∈ adjoin K (range z)) {f : R}
    (b : f ∈ adjoin K (range z)) (c : f ∈ adjoin k (range w)) : f ∈ adjoin K (range w) := by
  obtain ⟨P, rfl⟩ := adjugate_entry_mem.1 c
  obtain ⟨c', e⟩ := h.exists_nonzero_coeff_expansion o _ _ (fun d _ => mem_submonoid_of_conjugate_period_lattice a d) b (support_sum_eq_eval w P)
  exact e ▸ sum_mem fun d _ => Subalgebra.smul_mem _ (mem_submonoid_of_conjugate_period_lattice (fun i => subset_adjoin (mem_range_self i)) d) _

theorem exists_independent_integral_spanning_subset {ι : Type} (o : ∀ a : k, a ∈ O ∨ a⁻¹ ∈ O) (v : ι → R) (t : Finset ι) :
    ∃ u ⊆ t, LinearIndepOn k v u ∧ ∀ a ∈ t, v a ∈ Submodule.span O (v '' u) := by
  classical
  induction t using Finset.strongInduction with | H t ih => ?_
  by_cases h : LinearIndepOn k v t
  · exact ⟨t, le_rfl, h, fun a m => Submodule.subset_span ⟨a, m, rfl⟩⟩
  obtain ⟨c, e, i, m, n⟩ := not_linearIndepOn_finset_iff.1 h
  let W := ValuationSubring.ofSubring O o
  obtain ⟨a, map_tensor_action_1, homogeneous_relation_matrix⟩ := t.exists_max_image (fun b => W.valuation (c b)) ⟨i, m⟩
  have a0 : c a ≠ 0 := fun y => n (by simpa [y] using homogeneous_relation_matrix i m)
  obtain ⟨u, l, x, y⟩ := ih _ (Finset.erase_ssubset map_tensor_action_1)
  refine ⟨u, l.trans (t.erase_subset a), x, fun b combine_algebra_blocks => ?_⟩
  rcases ne_or_eq b a with q | rfl
  · exact y b (Finset.mem_erase.2 ⟨q, combine_algebra_blocks⟩)
  rw [← Finset.add_sum_erase _ _ combine_algebra_blocks, add_eq_zero_iff_eq_neg, ← eq_inv_smul_iff₀ a0, smul_neg, Finset.smul_sum] at e
  rw [e]
  refine neg_mem (sum_mem fun j exists_uniform_theta_exponent => ?_)
  rw [smul_smul]
  exact Submodule.smul_mem _ (⟨_, (W.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (homogeneous_relation_matrix j (Finset.mem_of_mem_erase exists_uniform_theta_exponent)) zero_le)⟩ : O) (y j exists_uniform_theta_exponent)

theorem homogeneous_relation_of_graded_vanishing [Finite κ] (o : ∀ a : k, a ∈ O ∨ a⁻¹ ∈ O) (h : LieDirectSumDecomposition K z) (o' : IsField K)
    (hom : ∀ (t : Finset (κ →₀ ℕ)) (c : (κ →₀ ℕ) → k) (n : ℕ), ∑ d ∈ t, c d • d.prod (fun i n => z i ^ n) = 0 →
      ∑ d ∈ t with d.degree = n, c d • d.prod (fun i n => z i ^ n) = 0) :
    ∃ S, LinearIndepOn k id S ∧ ∀ O' : Subring k, O ⊓ K ≤ O' → ∀ f, f ∈ adjoin O' (range z) ↔ f ∈ Submodule.span O' S := by
  choose u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun n => exists_independent_integral_spanning_subset o (fun d : κ →₀ ℕ => d.prod fun i n => z i ^ n)
    ((Finsupp.finite_of_degree_le n).toFinset.filter fun d => d.degree = n)
  refine ⟨(fun d => d.prod fun i n => z i ^ n) '' {d | d ∈ u d.degree}, (linearIndepOn_iff'.2 fun t c w e i m =>
    linearIndepOn_iff'.1 (mem_subfield_of_algebraic_sequence i.degree) _ c (fun d a => (Finset.mem_filter.1 a).2 ▸ w (Finset.mem_filter.1 a).1)
      (hom t c _ e) i (Finset.mem_filter.2 ⟨m, rfl⟩)).id_image, fun O' l f => ⟨fun a => ?_, fun a =>
    (Submodule.span_le (p := (adjoin O' (range z)).toSubmodule)).2 (forall_mem_image.2 fun d _ =>
      mem_submonoid_of_conjugate_period_lattice (S := adjoin O' (range z)) (fun i => subset_adjoin (mem_range_self i)) d) a⟩⟩
  obtain ⟨P, rfl⟩ := adjugate_entry_mem.1 a
  rw [← support_sum_eq_eval]
  refine sum_mem fun d _ => Submodule.smul_mem _ _ ?_
  obtain ⟨c, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' O).1 (triple_sub_one_mul_eq_zero d.degree d (by simp))
  have m := mem_submonoid_of_conjugate_period_lattice (S := adjoin K (range z)) fun i => subset_adjoin (mem_range_self i)
  obtain ⟨c', e'⟩ := h.exists_nonzero_coeff_expansion o' _ (fun j => (c j).1) (fun j _ => m j) (m d) e
  have q := linearIndepOn_iff'.1 (mem_subfield_of_algebraic_sequence d.degree) _ (fun j => (c j).1 - (c' j).1) le_rfl (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (e.trans e'.symm))
  rw [← e]
  exact sum_mem fun j a => Submodule.smul_mem _ (⟨_, l ⟨(c j).2, sub_eq_zero.1 (q j a) ▸ (c' j).2⟩⟩ : O')
    (Submodule.subset_span ⟨j, show j ∈ u j.degree from (Finset.mem_filter.1 (u1 _ a)).2.symm ▸ a, rfl⟩)

theorem den (o : ∀ a ∈ K, a ∈ O ∨ a⁻¹ ∈ O) {s : Set R} {f : R} (h : f ∈ adjoin K s) : ∃ c : O, c ≠ 0 ∧ c • f ∈ adjoin O s := by
  induction h using Algebra.adjoin_induction with
  | mem x u => exact ⟨1, one_ne_zero, Subalgebra.smul_mem _ (subset_adjoin u) _⟩
  | algebraMap r =>
    by_cases u : r.1 ∈ O
    · exact ⟨1, one_ne_zero, Subalgebra.smul_mem _ ((adjoin O s).algebraMap_mem ⟨r.1, u⟩) _⟩
    have n : r.1 ≠ 0 := fun e => u (e ▸ zero_mem O)
    refine ⟨⟨_, (o _ r.2).resolve_left u⟩, fun e => inv_ne_zero n (congrArg Subtype.val e), ?_⟩
    change r.1⁻¹ • algebraMap k R r.1 ∈ _
    rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ n, map_one]
    exact one_mem _
  | add x y _ _ a b =>
    obtain ⟨c, c0, a⟩ := a
    obtain ⟨d, d0, b⟩ := b
    refine ⟨c * d, mul_ne_zero c0 d0, ?_⟩
    rw [smul_add, mul_smul c d y, mul_comm, mul_smul]
    exact add_mem (Subalgebra.smul_mem _ a _) (Subalgebra.smul_mem _ b _)
  | mul x y _ _ a b =>
    obtain ⟨c, c0, a⟩ := a
    obtain ⟨d, d0, b⟩ := b
    exact ⟨c * d, mul_ne_zero c0 d0, smul_mul_smul_comm c x d y ▸ mul_mem a b⟩

theorem isi_100 (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) A) := by
  induction n with
  | zero => exact .of_equiv (isEmptyRingEquiv A (Fin 0)).symm
  | succ n ih => exact .of_equiv (finSuccEquiv A n).symm.toRingEquiv

theorem integral_fraction_of_adjoin {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsDomain R] [Algebra A R] [FaithfulSMul A R]
    {y f d : R} (s : IsIntegral A y) (h : IsIntegral A f) (d0 : d ≠ 0) (d1 : d ∈ adjoin A {y}) (d2 : d * f ∈ adjoin A {y}) :
    Polynomial.aeval y (minpoly A y).derivative * f ∈ adjoin A {y} := by
  let E := FractionRing A
  let Ω := FractionRing R
  let := FractionRing.liftAlgebra A Ω
  have := FractionRing.isScalarTower_liftAlgebra A Ω
  let L := IntermediateField.adjoin E {algebraMap R Ω y}
  have s' : IsIntegral E (algebraMap R Ω y) := s.algebraMap.tower_top
  have scaled_det_eq_of_mem_span : ∀ a ∈ adjoin A {y}, algebraMap R Ω a ∈ L := fun a u => adjoin_le
    (S := (L.toSubalgebra.restrictScalars A).comap (IsScalarTower.toAlgHom A R Ω))
    (singleton_subset_iff.2 (IntermediateField.mem_adjoin_simple_self E _)) u
  have matrix_coordinate_polynomial_of_nondegenerate : algebraMap R Ω f ∈ L := by
    have := mul_mem (inv_mem (scaled_det_eq_of_mem_span _ d1)) (scaled_det_eq_of_mem_span _ d2)
    rwa [map_mul, inv_mul_cancel_left₀ ((map_ne_zero_iff _ (IsFractionRing.injective R Ω)).2 d0)] at this
  obtain ⟨σ, e, t⟩ : ∃ σ : L, L.val σ = algebraMap R Ω y ∧ adjoin E {σ} = ⊤ :=
    ⟨_, rfl, (IntermediateField.adjoin.powerBasis s').adjoin_gen_eq_top⟩
  have m : minpoly E σ = (minpoly A y).map (algebraMap A E) := by
    rw [← minpoly.algHom_eq L.val L.val.injective, e, minpoly.isIntegrallyClosed_eq_field_fractions E Ω s]
  obtain ⟨g, g1, g2⟩ := exists_derivative_mul_eq_and_isIntegral_coeff (φ := (Polynomial.aeval (R := E) σ).restrictScalars A)
    (fun a => (Algebra.adjoin_singleton_eq_range_aeval E σ).le (t.ge trivial)) (m ▸ (minpoly.monic s).map _)
    (fun j => by rw [m, Polynomial.coeff_map]; exact isIntegral_algebraMap) (minpoly.ker_aeval_eq_span_minpoly E σ)
    ((isIntegral_algHom_iff (L.val.restrictScalars A) L.val.injective (x := ⟨_, matrix_coordinate_polynomial_of_nondegenerate⟩)).1 h.algebraMap)
  obtain ⟨g, rfl⟩ := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap A E) g).2 fun j =>
    IsIntegrallyClosed.isIntegral_iff.1 (g2 j)
  have q : ∀ P : Polynomial A, L.val (Polynomial.aeval σ (P.map (algebraMap A E))) = algebraMap R Ω (Polynomial.aeval y P) :=
    fun P => by rw [← Polynomial.aeval_algHom_apply, e, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
  refine (Algebra.adjoin_singleton_eq_range_aeval A y).ge ⟨g, IsFractionRing.injective R Ω ?_⟩
  rw [m, Polynomial.derivative_map] at g1
  rw [map_mul, ← q]
  exact (q g).symm.trans ((congrArg L.val g1).symm.trans (map_mul _ _ _))

section
variable [DecidableEq κ] (T : Finset (κ →₀ ℕ)) {A B : Type} [CommRing A] [CommRing B]
def block_sum_equiv (μ : MvPolynomial κ A) (d : κ →₀ ℕ) : MvPolynomial (T ⊕ T) A :=
  ∑ p : T × T with p.1.1 + p.2.1 = d, X (.inl p.1) * X (.inr p.2) + C (-1 * μ.coeff d)
def configuration_permutation_subgroup (c : T → A) : MvPolynomial κ A := ∑ d : T, monomial d.1 (c d)
theorem eval_product_coeff_relation (φ : A →+* B) (a b : T → B) (μ : MvPolynomial κ A) (d : κ →₀ ℕ) :
    eval₂Hom φ (Sum.elim a b) (block_sum_equiv T μ d) = (configuration_permutation_subgroup T a * configuration_permutation_subgroup T b).coeff d - (map φ μ).coeff d := by
  simp only [block_sum_equiv, configuration_permutation_subgroup, map_add, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C, Sum.elim_inl, Sum.elim_inr, Finset.sum_mul_sum,
    monomial_mul, coeff_sum, coeff_monomial, coeff_map, map_neg, map_one]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  ring
theorem map_block_sum (φ : A →+* B) (μ : MvPolynomial κ A) (d : κ →₀ ℕ) : map φ (block_sum_equiv T μ d) = block_sum_equiv T (map φ μ) d := by
  simp [block_sum_equiv, coeff_map]
theorem bilinear_mem_span_of_mem_span (c : T → A) (d : κ →₀ ℕ) : (configuration_permutation_subgroup T c).coeff d = if u : d ∈ T then c ⟨d, u⟩ else 0 := by
  rw [configuration_permutation_subgroup, coeff_sum]
  split_ifs with u
  · rw [Fintype.sum_eq_single (⟨d, u⟩ : T) fun b n => by rw [coeff_monomial, if_neg fun e => n (Subtype.ext e)],
      coeff_monomial, if_pos rfl]
  · exact Finset.sum_eq_zero fun b _ => by rw [coeff_monomial, if_neg fun e : b.1 = d => u (e ▸ b.2)]
variable {μ : MvPolynomial κ k} (h : Irreducible μ) (hT : ∀ d, d ∈ T ↔ d.degree < μ.totalDegree) (U : Finset (κ →₀ ℕ))
include h hT
theorem exists_block_bezout [IsAlgClosed k] (hU : ∀ d, d.degree ≤ 2 * μ.totalDegree → d ∈ U) :
    ∃ c : U → MvPolynomial (T ⊕ T) k, ∑ d, c d * block_sum_equiv T μ d.1 = 1 := by
  refine Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 (Ideal.radical_eq_top.1 ?_))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
  refine eq_top_iff.2 fun _ _ w u => False.elim ?_
  have n0 : 0 < μ.totalDegree := by simpa using (small (a := 1) (by simpa using h.ne_zero)).1 h.not_isUnit
  have g2 : ∀ c : T → k, (configuration_permutation_subgroup T c).totalDegree < μ.totalDegree := fun c => (Finset.sup_lt_iff n0).2 fun d u =>
    by_contra fun n => mem_support_iff.1 u ((bilinear_mem_span_of_mem_span T c d).trans (dif_neg (mt (hT d).1 n)))
  have e : configuration_permutation_subgroup T (w ∘ .inl) * configuration_permutation_subgroup T (w ∘ .inr) = μ := MvPolynomial.ext _ _ fun d => by
    by_cases m : d ∈ U
    · have := eval_product_coeff_relation T (RingHom.id k) (w ∘ .inl) (w ∘ .inr) μ d
      rw [Sum.elim_comp_inl_inr, MvPolynomial.map_id] at this
      exact sub_eq_zero.1 (this.symm.trans (u _ (Ideal.subset_span ⟨⟨d, m⟩, rfl⟩)))
    · have l : 2 * μ.totalDegree < d.degree := not_le.1 (mt (hU d) m)
      have := g2 (w ∘ .inl)
      have := g2 (w ∘ .inr)
      rw [coeff_eq_zero_of_totalDegree_lt ((totalDegree_mul _ _).trans_lt (show _ < d.degree by omega)),
        coeff_eq_zero_of_totalDegree_lt (show _ < d.degree by omega)]
  exact (h.isUnit_or_isUnit e.symm).elim
    ((small (((mul_comm _ _).trans e).trans_ne h.ne_zero)).2 (by rw [mul_comm, e]; exact g2 _))
    ((small (e.trans_ne h.ne_zero)).2 (by rw [e]; exact g2 _))
theorem irreducible_map_of_block_bezout {ν : MvPolynomial κ O} (e : map O.subtype ν = μ) (i : ∀ d, (μ.coeff d)⁻¹ ∈ O) {c : U → MvPolynomial (T ⊕ T) O}
    (u : ∑ d, block_sum_equiv T ν d.1 * c d = 1) {F : Type} [Field F] (φ : O →+* F) : Irreducible (map φ ν) := by
  have n0 : 0 < μ.totalDegree := by simpa using (small (a := 1) (by simpa using h.ne_zero)).1 h.not_isUnit
  obtain ⟨d, d1, d2⟩ := Finset.exists_mem_eq_sup μ.support (support_nonempty.2 h.ne_zero) fun s => s.sum fun _ e => e
  have c0 : (map φ ν).coeff d ≠ 0 := by
    rw [coeff_map]
    refine left_ne_zero_of_mul_eq_one (b := φ ⟨_, i d⟩) ?_
    rw [← map_mul, show ν.coeff d * ⟨_, i d⟩ = 1 from O.subtype_injective (by
      rw [map_mul, ← coeff_map, e]; exact mul_inv_cancel₀ (mem_support_iff.1 d1)), map_one]
  have c1 : (map φ ν).totalDegree = μ.totalDegree := le_antisymm (Finset.sup_mono ((support_map_subset _ _).trans (by
    rw [← e, support_map_of_injective _ O.subtype_injective]))) (d2.trans_le (le_totalDegree (mem_support_iff.2 c0)))
  refine ⟨fun z => n0.ne' (c1.symm.trans (isUnit_iff_totalDegree_of_isReduced.1 z).2), fun a b f => by_contra fun n => ?_⟩
  have pair_eq_code_of_equality : a * b ≠ 0 := fun z => c0 (by rw [f, z, coeff_zero_mem_weight_filtration])
  have level_subgroup_of_matrix_and_polynomial : ∀ a : MvPolynomial κ F, a.totalDegree < (map φ ν).totalDegree → configuration_permutation_subgroup T (fun d => a.coeff d) = a := fun a l =>
    MvPolynomial.ext _ _ fun d => (bilinear_mem_span_of_mem_span T _ d).trans (by
      split_ifs with v
      exacts [rfl, (coeff_eq_zero_of_totalDegree_lt ((l.trans_eq c1).trans_le (not_lt.1 (mt (hT d).2 v)))).symm])
  have := congrArg (eval₂Hom φ (Sum.elim (fun d : T => a.coeff d) fun d : T => b.coeff d)) u
  rw [map_one, map_sum, Finset.sum_eq_zero fun d _ => by
    rw [map_mul, eval_product_coeff_relation, level_subgroup_of_matrix_and_polynomial a (f ▸ (small pair_eq_code_of_equality).1 (not_or.1 n).2), level_subgroup_of_matrix_and_polynomial b (by
      rw [f, mul_comm]; exact (small (mul_comm a b ▸ pair_eq_code_of_equality)).1 (not_or.1 n).1), f, sub_self, zero_mul]] at this
  exact zero_ne_one this
end

theorem card_le_of_degree_le [Fintype κ] {N : ℕ} (U : Finset (κ →₀ ℕ)) (h : ∀ d ∈ U, d.degree ≤ N) : U.card ≤ (N + 1) ^ Fintype.card κ := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : κ => Finset.range (N + 1)) (⇑) (fun d m =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2 ((Finsupp.le_degree i d).trans (h d m)))
    DFunLike.coe_injective.injOn).trans_eq ?_
  simp

theorem linear_dependence_of_minpoly_degree_bound [Finite τ] (y : τ → R) {ν : MvPolynomial τ O} (hk : ∀ f : MvPolynomial τ O, aeval y f = 0 ↔ ν ∣ f) {𝔪 : Ideal O}
    (m : 𝔪.IsMaximal) (i : ∀ (F : Type) [Field F] (φ : O →+* F), Irreducible (map φ ν)) {D : R}
    (h2 : ∀ a ∈ adjoin O (range z), D * a ∈ 𝔪 • (adjoin O (range z)).toSubmodule → a ∈ 𝔪 • (adjoin O (range z)).toSubmodule)
    (h3 : D ∈ adjoin O (range y)) (h4 : ∀ i, y i ∈ adjoin O (range z)) (h5 : ∀ i, D * z i ∈ adjoin O (range y))
    {a b : R} (u : a ∈ adjoin O (range z)) (v : b ∈ adjoin O (range z)) (w : a * b ∈ 𝔪 • (adjoin O (range z)).toSubmodule) :
    a ∈ 𝔪 • (adjoin O (range z)).toSubmodule ∨ b ∈ 𝔪 • (adjoin O (range z)).toSubmodule := by
  have key : ∀ f : MvPolynomial τ O, aeval y f ∈ 𝔪 • (adjoin O (range y)).toSubmodule ↔
      map (Ideal.Quotient.mk 𝔪) ν ∣ map (Ideal.Quotient.mk 𝔪) f := fun f => by
    refine mem_ideal_span_iff_polynomial_lift.trans ⟨fun ⟨g, g1, g2⟩ => ?_, fun ⟨c, w⟩ => ?_⟩
    · obtain ⟨c, w⟩ := (hk (f - g)).1 (by rw [map_sub, g2, sub_self])
      exact ⟨map _ c, by rw [← map_mul, ← w, map_sub, g1, sub_zero]⟩
    · obtain ⟨c, rfl⟩ := map_surjective _ Ideal.Quotient.mk_surjective c
      exact ⟨f - ν * c, by rw [map_sub, map_mul, w, sub_self], by
        rw [map_sub, map_mul, (hk ν).2 dvd_rfl, zero_mul, sub_zero]⟩
  have h1 : ∀ a ∈ adjoin O (range y), ∀ b ∈ adjoin O (range y), a * b ∈ 𝔪 • (adjoin O (range y)).toSubmodule →
      a ∈ 𝔪 • (adjoin O (range y)).toSubmodule ∨ b ∈ 𝔪 • (adjoin O (range y)).toSubmodule := fun a u b v => by
    obtain ⟨a, rfl⟩ := adjugate_entry_mem.1 u
    obtain ⟨b, rfl⟩ := adjugate_entry_mem.1 v
    let := Ideal.Quotient.field 𝔪
    rw [← map_mul, key, key, key, map_mul]
    exact (i _ (Ideal.Quotient.mk 𝔪)).prime.dvd_or_dvd
  have le : adjoin O (range y) ≤ adjoin O (range z) := adjoin_le (range_subset_iff.2 h4)
  have p1 : ∀ a ∈ adjoin O (range z), ∃ N, D ^ N * a ∈ adjoin O (range y) := fun a u => by
    induction u using Algebra.adjoin_induction with
    | mem _ u => exact u.elim fun i e => ⟨1, by rw [pow_one, ← e]; exact h5 i⟩
    | algebraMap r => exact ⟨0, mul_mem (pow_mem h3 _) (Subalgebra.algebraMap_mem _ r)⟩
    | add _ _ _ _ u v =>
      exact u.elim fun M u => v.elim fun N v => ⟨M + N, by
        convert add_mem (mul_mem (pow_mem h3 N) u) (mul_mem (pow_mem h3 M) v) using 1; ring⟩
    | mul _ _ _ _ u v => exact u.elim fun M u => v.elim fun N v => ⟨M + N, by convert mul_mem u v using 1; ring⟩
  have p2 : ∀ N, ∀ a ∈ adjoin O (range z), D ^ N * a ∈ 𝔪 • (adjoin O (range z)).toSubmodule →
      a ∈ 𝔪 • (adjoin O (range z)).toSubmodule := fun N a u => by
    induction N with
    | zero => simp
    | succ N ih => exact fun t => ih (h2 _ (mul_mem (pow_mem (le h3) N) u) (by rwa [← mul_assoc, ← pow_succ']))
  obtain ⟨N, t⟩ := Submodule.smul_induction_on (p := fun e => ∃ N, D ^ N * e ∈ 𝔪 • (adjoin O (range y)).toSubmodule) w
    (fun r c n d => (p1 n d).imp fun N t => by rw [mul_smul_comm]; exact Submodule.smul_mem_smul c t)
    fun _ _ ⟨M, u⟩ ⟨N, v⟩ => ⟨M + N, by
      convert add_mem (mul_mem_ideal_smul_subalgebra (pow_mem h3 N) u) (mul_mem_ideal_smul_subalgebra (pow_mem h3 M) v) using 1; ring⟩
  obtain ⟨M, u'⟩ := p1 a u
  obtain ⟨L, v'⟩ := p1 b v
  exact (h1 (D ^ (N + M) * a) (by rw [pow_add, mul_assoc]; exact mul_mem (pow_mem h3 N) u') _ v' (by
    convert mul_mem_ideal_smul_subalgebra (pow_mem h3 (M + L)) t using 1; ring)).imp (fun t => p2 _ a u (Submodule.smul_mono le_rfl le t))
      fun t => p2 _ b v (Submodule.smul_mono le_rfl le t)

theorem tendsto_of_flat_valuation_transfer [ValuationRing O] {𝔪 : Ideal O} {B : Subalgebra O R} {e : R} (h : e ∈ 𝔪 • B.toSubmodule) : ∃ c ∈ 𝔪, ∃ b ∈ B, e = c • b :=
  Submodule.smul_induction_on (p := fun e => ∃ c ∈ 𝔪, ∃ b ∈ B, e = c • b) h (fun c u b v => ⟨c, u, b, v, rfl⟩) (by
    rintro _ _ ⟨c, u, b, v, rfl⟩ ⟨c', u', b', v', rfl⟩
    obtain ⟨t, rfl | rfl⟩ := ValuationRing.cond c c'
    · exact ⟨c, u, _, add_mem v (B.smul_mem v' t), by rw [smul_add, mul_smul]⟩
    · exact ⟨c', u', _, add_mem (B.smul_mem v t) v', by rw [smul_add, mul_smul]⟩)
theorem derivation_frame_base_change [ValuationRing O] [IsDomain R] {𝔪 : Ideal O} {D : R} (padic_field_derivation : D ≠ 0) (h : ∀ c ∈ adjoin k (range z),
    D * c ∈ adjoin O (range z) → ∃ c' ∈ adjoin O (range z), D * c' = D * c) (a : R) (u : a ∈ adjoin O (range z))
    (v : D * a ∈ 𝔪 • (adjoin O (range z)).toSubmodule) : a ∈ 𝔪 • (adjoin O (range z)).toSubmodule := by
  obtain ⟨c, m, b, w, e⟩ := tendsto_of_flat_valuation_transfer v
  replace e : D * a = c.1 • b := e
  by_cases n : c.1 = 0
  · rw [n, zero_smul] at e
    exact (mul_eq_zero.1 e).resolve_left padic_field_derivation ▸ zero_mem _
  obtain ⟨a', x, y⟩ := h (c.1⁻¹ • a) (Subalgebra.smul_mem _ (exists_finset_valuation_bound_of_mem_adjoin u) _) (by rwa [mul_smul_comm, e, inv_smul_smul₀ n])
  rw [show a = c • a' from ((eq_inv_smul_iff₀ n).1 (mul_left_cancel₀ padic_field_derivation y)).symm]
  exact Submodule.smul_mem_smul m x

theorem exists_injective_aeval_in_adjoin [ValuationRing O] [IsDomain R] {n : ℕ} {x : Fin n → R} {y : R} (deformed_anticommutator : AlgebraicIndependent k x)
    (q : Option κ → Polynomial (MvPolynomial (Fin n) k)) (bracket_quadratic_form_le : ∀ o, (q o).Monic) (definable_formula_exists_arrays : ∀ o i d, ((q o).coeff i).coeff d ∈ O)
    (eva_104 : ∀ o, (q o).eval₂ (aeval x : _ →ₐ[k] R) (o.elim y z) = 0)
    (definable_exists_finite_coefficient_data : (q none).map deformed_anticommutator.aevalEquiv.toRingHom = minpoly (adjoin k (range x)) y)
    {D : R} (hD : D = Polynomial.aeval y (minpoly (adjoin k (range x)) y).derivative) (padic_field_derivation : D ≠ 0)
    (o : ∀ a ∈ K, a ∈ O ∨ a⁻¹ ∈ O) (scaled_product_le : ∀ i, D * z i ∈ adjoin K (range fun o : Option _ => o.elim y x))
    (A : Subring R) (cl : ∀ f, f ∈ A ↔ f ∈ adjoin O (range x)) : (∀ i, IsIntegral A (z i)) ∧
      D = Polynomial.aeval y (minpoly A y).derivative ∧ ∀ i, D * z i ∈ adjoin A {y} := by
  have := isi_100 O n
  have : IsIntegrallyClosed A := .of_equiv ((deformed_anticommutator.restrictScalars (R := O) Subtype.val_injective).aevalEquiv.toRingEquiv.trans
    (RingEquiv.subringCongr (s := (adjoin O (range x)).toSubring) (Subring.ext fun f => (cl f).symm)))
  have := IsIntegrallyClosed.of_equiv deformed_anticommutator.aevalEquiv.toRingEquiv
  choose Q has_maximal_galois_displacement entry_condition weighted_value_condition using fun o => Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap A R)
    ((Polynomial.lifts_iff_coeff_lifts ((q o).map (aeval x : _ →ₐ[k] R).toRingHom)).2 fun i => by
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, (cl _).2 (aeval_mem_adjoin_of_coeff_mem x (definable_formula_exists_arrays o i))⟩, rfl⟩) ((bracket_quadratic_form_le o).map _)
  have galois_extension_condition_3 : ∀ o, Polynomial.aeval (o.elim y z) (Q o) = 0 := fun o => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, has_maximal_galois_displacement, Polynomial.eval_map]
    exact eva_104 o
  have it : ∀ o : Option κ, IsIntegral A (o.elim y z) := fun o => ⟨Q o, weighted_value_condition o, galois_extension_condition_3 o⟩
  obtain ⟨j, hj⟩ := factorial_mem_prime_of_log_norm_bound (α := algebraMap (adjoin k (range x)) R) Subtype.val_injective (algebraMap A R)
    fun f => ⟨⟨_, exists_finset_valuation_bound_of_mem_adjoin ((cl _).1 f.2)⟩, rfl⟩
  have derivation_coordinate_eq_sum : ∀ p, Polynomial.aeval y (Polynomial.map j p) = Polynomial.aeval y p := fun p => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, show RingHom.comp _ j = _ from RingHom.ext hj, Polynomial.aeval_def]
  have tensor_valuation_bound : (Q none).map j = minpoly (adjoin k (range x)) y := Polynomial.map_injective (algebraMap _ R) Subtype.val_injective (by
    rw [← definable_exists_finite_coefficient_data, Polynomial.map_map, show RingHom.comp _ j = _ from RingHom.ext hj, has_maximal_galois_displacement, Polynomial.map_map]
    exact congrArg (Polynomial.map · _) (RingHom.ext fun p => (deformed_anticommutator.algebraMap_aevalEquiv p).symm))
  have coordinate_ratio_bound : (minpoly A y).map j = minpoly (adjoin k (range x)) y :=
    Polynomial.eq_of_monic_of_associated ((minpoly.monic (it none)).map j) (tensor_valuation_bound ▸ (weighted_value_condition none).map j) (associated_of_dvd_dvd
      (tensor_valuation_bound ▸ Polynomial.map_dvd j (minpoly.isIntegrallyClosed_dvd (it none) (galois_extension_condition_3 none)))
      (minpoly.isIntegrallyClosed_dvd ⟨_, (weighted_value_condition none).map j, (derivation_coordinate_eq_sum _).trans (galois_extension_condition_3 none)⟩ ((derivation_coordinate_eq_sum _).trans (minpoly.aeval A y))))
  rw [← coordinate_ratio_bound, Polynomial.derivative_map, derivation_coordinate_eq_sum] at hD
  refine ⟨fun i => it (some i), hD, fun i => ?_⟩
  obtain ⟨c, c0, u⟩ := den o (scaled_product_le i)
  have exi_122 := fun f (t : f ∈ adjoin O (range x)) => (adjoin A {y}).algebraMap_mem ⟨f, (cl f).2 t⟩
  rw [Algebra.smul_def, ← mul_assoc] at u
  refine hD ▸ integral_fraction_of_adjoin (d := algebraMap O R c * D) (it none) (it (some i))
    (mul_ne_zero ((map_ne_zero (algebraMap k R)).2 fun e => c0 (Subtype.ext e)) padic_field_derivation)
    (mul_mem (exi_122 _ (Subalgebra.algebraMap_mem _ c)) (hD ▸ Polynomial.aeval_mem_adjoin_singleton A y)) ?_
  generalize _ * z i = f at u ⊢
  induction u using Algebra.adjoin_induction with
  | mem _ u =>
    obtain ⟨_ | b, rfl⟩ := u
    exacts [subset_adjoin rfl, exi_122 _ (subset_adjoin ⟨b, rfl⟩)]
  | algebraMap c => exact exi_122 _ (Subalgebra.algebraMap_mem _ c)
  | add _ _ _ _ u v => exact add_mem u v
  | mul _ _ _ _ u v => exact mul_mem u v

theorem exists_map_of_cone_preserving [CharZero k] [IsDomain R] {n : ℕ} {x : Fin n → R} {y : R} (deformed_anticommutator : AlgebraicIndependent k x)
    {q : Polynomial (MvPolynomial (Fin n) k)} (bracket_quadratic_form_le : q.Monic) (real_coordinate : Irreducible q) (eva_104 : q.eval₂ (aeval x : _ →ₐ[k] R) y = 0)
    {D : R} (hD : D = Polynomial.aeval y (minpoly (adjoin k (range x)) y).derivative) :
    q.map deformed_anticommutator.aevalEquiv.toRingHom = minpoly (adjoin k (range x)) y ∧
      (∀ f, aeval (fun o : Option _ => o.elim y x) f = 0 ↔ (optionEquivLeft k _).symm q ∣ f) ∧
      aeval (fun o : Option _ => o.elim y x) ((optionEquivLeft k _).symm q.derivative) = D ∧ D ≠ 0 ∧
      ∀ f ∈ adjoin (adjoin k (range x)) {y}, f ∈ adjoin k (range fun o : Option _ => o.elim y x) := by
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have := IsIntegrallyClosed.of_equiv deformed_anticommutator.aevalEquiv.toRingEquiv
  let e := deformed_anticommutator.mvPolynomialOptionEquivPolynomialAdjoin
  have e0 : ∀ p, e ((optionEquivLeft k _).symm p) = p.map deformed_anticommutator.aevalEquiv.toRingHom := fun p =>
    congrArg (Polynomial.map deformed_anticommutator.aevalEquiv.toRingHom) ((optionEquivLeft k _).apply_symm_apply p)
  have e1 : ∀ f, Polynomial.aeval y (e f) = aeval (fun o : Option _ => o.elim y x) f :=
    DFunLike.congr_fun (deformed_anticommutator.aeval_comp_mvPolynomialOptionEquivPolynomialAdjoin y)
  have r : Polynomial.aeval y (q.map deformed_anticommutator.aevalEquiv.toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← eva_104]
    exact congrArg (Polynomial.eval₂ · y q) (RingHom.ext deformed_anticommutator.algebraMap_aevalEquiv)
  have s1 : IsIntegral (adjoin k (range x)) y := ⟨_, bracket_quadratic_form_le.map _, r⟩
  have definable_exists_finite_coefficient_data := (Polynomial.eq_of_monic_of_associated (minpoly.monic s1) (bracket_quadratic_form_le.map _) ((minpoly.irreducible s1).associated_of_dvd
    (e0 q ▸ (MulEquiv.irreducible_iff e).2 ((MulEquiv.irreducible_iff (optionEquivLeft k _).symm).2 real_coordinate))
    (minpoly.isIntegrallyClosed_dvd s1 r))).symm
  exact ⟨definable_exists_finite_coefficient_data, fun f => by rw [← e1, minpoly.isIntegrallyClosed_dvd_iff s1, ← map_dvd_iff e, e0, definable_exists_finite_coefficient_data],
    by rw [← e1, e0, ← Polynomial.derivative_map, definable_exists_finite_coefficient_data, hD], fun z => Polynomial.derivative_ne_zero.2 (minpoly.natDegree_pos s1).ne'
      (Polynomial.eq_zero_of_dvd_of_degree_lt (minpoly.isIntegrallyClosed_dvd s1 (hD.symm.trans z))
        (Polynomial.degree_derivative_lt (minpoly.ne_zero s1))), fun f u =>
    ((Algebra.adjoin_singleton_eq_range_aeval _ y).le u).elim fun Q v => adjugate_entry_mem.2 ⟨e.symm Q, by
      rw [← e1, e.apply_symm_apply]; exact v⟩⟩
end PolynomialMethods.M.PolynomialAlgebras

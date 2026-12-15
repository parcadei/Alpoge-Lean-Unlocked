import Mathlib
import P.MeasureContinuityCondition_M49724

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.C

open MvPolynomial

noncomputable section

namespace ArithmeticCoordinates_2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def scalar_tower_polynomial_comparison {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F : MvPolynomial σ K) : MvPolynomial σ k :=
  ∑ m ∈ F.support, monomial m (b.repr (F.coeff m) i)

theorem coeff_basis_component {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (scalar_tower_polynomial_comparison b i F).coeff m = b.repr (F.coeff m) i := by
  classical
  unfold scalar_tower_polynomial_comparison
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm]; simp

theorem basis_component_add {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F G : MvPolynomial σ K) :
    scalar_tower_polynomial_comparison b i (F + G) = scalar_tower_polynomial_comparison b i F + scalar_tower_polynomial_comparison b i G := by
  ext m; simp only [coeff_basis_component, MvPolynomial.coeff_add, map_add, Finsupp.add_apply]

theorem basis_component_monomial {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (m : σ →₀ ℕ) (c : K) :
    scalar_tower_polynomial_comparison b i (monomial m c) = monomial m (b.repr c i) := by
  classical
  ext m'; rw [coeff_basis_component, coeff_monomial, coeff_monomial]; split_ifs <;> simp

theorem eval_basis_coordinate {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F : MvPolynomial σ K) (a : σ → k) :
    eval a (scalar_tower_polynomial_comparison b i F) = b.repr (eval (algebraMap k K ∘ a) F) i := by
  induction F using MvPolynomial.induction_on'
  next m c =>
    rw [basis_component_monomial, eval_monomial, eval_monomial]
    have h : (m.prod fun n e => (algebraMap k K ∘ a) n ^ e) =
        algebraMap k K (m.prod fun n e => a n ^ e) := by
      simp [Finsupp.prod, map_prod, map_pow]
    rw [h, ← Algebra.commutes, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
      mul_comm]
  next F G hF hG =>
    simp only [basis_component_add, map_add, hF, hG, Finsupp.add_apply]

theorem eval_map_algebra_map_1 {σ : Type} (a : σ → k) (p : MvPolynomial σ k) :
    eval (algebraMap k K ∘ a) (map (algebraMap k K) p) = algebraMap k K (eval a p) := by
  rw [eval_map]
  exact (eval₂_comp_left (algebraMap k K) (RingHom.id k) a p).symm

theorem eval_eq_zero_of_mem_zero_locus {σ : Type} (P : Ideal (MvPolynomial σ k)) (F : MvPolynomial σ K)
    (hF : F ∈ Ideal.map (map (algebraMap k K)) P) (a : σ → k) (ha : a ∈ zeroLocus k P) :
    eval (algebraMap k K ∘ a) F = 0 := by
  have hle : Ideal.map (map (algebraMap k K)) P ≤ RingHom.ker (eval (algebraMap k K ∘ a)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    have h0 : eval a p = 0 := ha p hp
    rw [Ideal.mem_comap, RingHom.mem_ker, eval_map_algebra_map_1, h0, map_zero]
  exact hle hF

theorem exists_finset_basis_expansion {σ ι : Type} (b : Module.Basis ι k K) (F : MvPolynomial σ K) :
    ∃ T : Finset ι, F = ∑ i ∈ T, C (b i) * map (algebraMap k K) (scalar_tower_polynomial_comparison b i F) := by
  classical
  refine ⟨F.support.biUnion (fun m => (b.repr (F.coeff m)).support), ?_⟩
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_basis_component]
  have hsub : (b.repr (F.coeff m)).support ⊆
      F.support.biUnion (fun m => (b.repr (F.coeff m)).support) := by
    by_cases hm : m ∈ F.support
    · exact Finset.subset_biUnion_of_mem (fun m => (b.repr (F.coeff m)).support) hm
    · rw [mem_support_iff, not_not] at hm
      rw [hm]; simp
  conv_lhs => rw [← b.linearCombination_repr (F.coeff m), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun i _ => zero_smul k (b i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm]

theorem mem_map_of_basis_coeff_mem {σ ι : Type} (P : Ideal (MvPolynomial σ k)) (b : Module.Basis ι k K)
    (F : MvPolynomial σ K) (h : ∀ i, scalar_tower_polynomial_comparison b i F ∈ P) : F ∈ Ideal.map (map (algebraMap k K)) P := by
  obtain ⟨T, hT⟩ := exists_finset_basis_expansion b F
  rw [hT]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h i))

variable [IsAlgClosed k]

theorem mem_locus_of_regularity {σ : Type} [Finite σ] (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (G : MvPolynomial σ k) (h : ∀ a ∈ zeroLocus k P, eval a G = 0) : G ∈ P := by
  have wed_100 : G ∈ vanishingIdeal k (zeroLocus k P) := by
    rw [mem_vanishingIdeal_iff]
    intro a ha
    exact h a ha
  rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at wed_100

theorem is_prime_map_scalar_extension {σ ι : Type} [Finite σ] (P : Ideal (MvPolynomial σ k)) [hP : P.IsPrime]
    (b : Module.Basis ι k K) : (Ideal.map (map (algebraMap k K)) P).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ K) ∈ Ideal.map (map (algebraMap k K)) P := by
      rw [htop]; trivial
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    apply mem_locus_of_regularity P
    intro a ha
    have := eval_eq_zero_of_mem_zero_locus P 1 h1 a ha
    simp at this
  · intro F G hFG
    by_contra eva_108
    push_neg at eva_108
    obtain ⟨hF, hG⟩ := eva_108
    have hex : ∃ i, scalar_tower_polynomial_comparison b i F ∉ P := by
      by_contra hc; push_neg at hc; exact hF (mem_map_of_basis_coeff_mem P b F hc)
    obtain ⟨i0, mul_vec_mem_kernel⟩ := hex
    apply hG
    apply mem_map_of_basis_coeff_mem P b G
    intro j
    have height_bound_prod : scalar_tower_polynomial_comparison b i0 F * scalar_tower_polynomial_comparison b j G ∈ P := by
      apply mem_locus_of_regularity P
      intro a ha
      have h0 := eval_eq_zero_of_mem_zero_locus P _ hFG a ha
      rw [map_mul, mul_eq_zero] at h0
      rw [map_mul, mul_eq_zero]
      rcases h0 with h0 | h0
      · left; rw [eval_basis_coordinate, h0, map_zero, Finsupp.zero_apply]
      · right; rw [eval_basis_coordinate, h0, map_zero, Finsupp.zero_apply]
    exact (hP.mem_or_mem height_bound_prod).resolve_left mul_vec_mem_kernel

theorem aeval_subtype_eq_mk_rename {σ : Type} (Q : Ideal (MvPolynomial σ K)) (s : Set σ) (p : MvPolynomial s K) :
    aeval (fun i : s => Ideal.Quotient.mk Q (X (i : σ))) p =
      Ideal.Quotient.mk Q (rename Subtype.val p) := by
  have h : (aeval (fun i : s => Ideal.Quotient.mk Q (X (i : σ))) : MvPolynomial s K →ₐ[K] _) =
      (Ideal.Quotient.mkₐ K Q).comp (rename Subtype.val) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  rw [h]; rfl

theorem algebraic_indep_on_base_change {σ ι : Type} [Finite σ] (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (b : Module.Basis ι k K) (ξ : σ → K) (hP : P = RingHom.ker (aeval ξ : MvPolynomial σ k →ₐ[k] K))
    (s : Set σ) (hs : AlgebraicIndepOn k ξ s) :
    AlgebraicIndepOn K (fun j => Ideal.Quotient.mk (Ideal.map (map (algebraMap k K)) P) (X j)) s := by
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  have hp' : Ideal.Quotient.mk (Ideal.map (map (algebraMap k K)) P) (rename Subtype.val p) = 0 :=
    (aeval_subtype_eq_mk_rename _ s p).symm.trans hp
  rw [Ideal.Quotient.eq_zero_iff_mem] at hp'
  have wed_100 := eval_eq_zero_of_mem_zero_locus P _ hp'
  have hc : ∀ i, scalar_tower_polynomial_comparison b i p = 0 := by
    intro i
    have hmem : rename Subtype.val (scalar_tower_polynomial_comparison b i p) ∈ P := by
      apply mem_locus_of_regularity P
      intro a ha
      rw [eval_rename, eval_basis_coordinate]
      have h2 := wed_100 a ha
      rw [eval_rename] at h2
      rw [show algebraMap k K ∘ (a ∘ Subtype.val) = (algebraMap k K ∘ a) ∘ Subtype.val from rfl, h2]
      simp
    rw [hP, RingHom.mem_ker, aeval_rename] at hmem
    exact hs.eq_zero_of_aeval_eq_zero _ hmem
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  apply b.repr.injective
  ext i
  have := congrArg (·.coeff m) (hc i)
  rw [coeff_basis_component, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  rw [this, map_zero, Finsupp.zero_apply]

theorem algebraic_indep_on_of_base_change {σ : Type} (P : Ideal (MvPolynomial σ k))
    (ξ : σ → K) (hP : P = RingHom.ker (aeval ξ : MvPolynomial σ k →ₐ[k] K))
    (s : Set σ)
    (hs : AlgebraicIndepOn K (fun j => Ideal.Quotient.mk (Ideal.map (map (algebraMap k K)) P) (X j)) s) :
    AlgebraicIndepOn k ξ s := by
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  have h1 : map (algebraMap k K) p = 0 := by
    apply hs.eq_zero_of_aeval_eq_zero
    refine (aeval_subtype_eq_mk_rename _ s _).trans ?_
    rw [Ideal.Quotient.eq_zero_iff_mem, ← map_rename]
    apply Ideal.mem_map_of_mem
    rw [hP, RingHom.mem_ker, aeval_rename]
    exact hp
  exact map_injective _ (algebraMap k K).injective (h1.trans (map_zero _).symm)

theorem trdeg_quotient_of_ker_aeval {n : ℕ} {ι : Type} (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
    (b : Module.Basis ι k K) (ξ : Fin n → K)
    (hP : P = RingHom.ker (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K)) :
    (Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P)).toNat =
      ((AlgebraicIndependent.matroid k K).eRk (Set.range ξ)).toNat := by
  classical
  haveI hQ : (Ideal.map (map (algebraMap k K)) P).IsPrime := is_prime_map_scalar_extension P b
  let f : Fin n → MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P :=
    fun j => Ideal.Quotient.mk _ (X j)
  obtain ⟨I, h_iff_25, h_loc_16466⟩ := Finset.exists_max_image
    (Finset.univ.filter fun s : Finset (Fin n) => AlgebraicIndepOn k ξ (s : Set (Fin n)))
    Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]
      first
        | exact algebraicIndependent_empty_type_iff.mpr (algebraMap k K).injective
        | exact algebraicIndependent_empty_type⟩⟩
  have h_loc_9664 : AlgebraicIndepOn k ξ (I : Set (Fin n)) := (Finset.mem_filter.mp h_iff_25).2
  have hnot : ∀ j ∉ I, ¬ AlgebraicIndepOn k ξ (insert j (I : Set (Fin n))) := by
    intro j hj hind
    have hmem : insert j I ∈
        Finset.univ.filter fun s : Finset (Fin n) => AlgebraicIndepOn k ξ (s : Set (Fin n)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.coe_insert]; exact hind⟩
    have h1 := h_loc_16466 _ hmem
    have h2 := Finset.card_lt_card (Finset.ssubset_insert hj)
    omega
  have hIB : AlgebraicIndepOn K f (I : Set (Fin n)) := algebraic_indep_on_base_change P b ξ hP _ h_loc_9664
  have h_loc_20542 : ∀ j, IsAlgebraic (Algebra.adjoin K (f '' (I : Set (Fin n)))) (f j) := by
    intro j
    by_cases hj : j ∈ I
    · exact isAlgebraic_algebraMap
        (⟨f j, Algebra.subset_adjoin ⟨j, hj, rfl⟩⟩ : Algebra.adjoin K (f '' (I : Set (Fin n))))
    · by_contra trace_bound_of_entry_bounds
      exact hnot j hj (algebraic_indep_on_of_base_change P ξ hP _
        ((AlgebraicIndepOn.insert_iff (fun h => hj (Finset.mem_coe.mp h))).mpr ⟨hIB, trace_bound_of_entry_bounds⟩))
  have h_loc_15134 : ∀ a : MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P,
      a ∈ Algebra.adjoin K (Set.range f) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : (aeval f : MvPolynomial (Fin n) K →ₐ[K] _) =
        Ideal.Quotient.mkₐ K (Ideal.map (map (algebraMap k K)) P) := by
      apply MvPolynomial.algHom_ext; intro j; simp [f]
    rw [Algebra.adjoin_range_eq_range_aeval, h1]
    exact ⟨p, rfl⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (f '' (I : Set (Fin n))))
      (MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P) := by
    constructor
    intro a
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range f) ?_
      (isAlgebraic_algebraMap (⟨a, h_loc_15134 a⟩ : Algebra.adjoin K (Set.range f)))
    rintro x ⟨⟨j, rfl⟩, -⟩
    exact h_loc_20542 j
  have h_loc_17789 : IsTranscendenceBasis K (fun i : (I : Set (Fin n)) => f i) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨hIB, ?_⟩
    rw [← Set.image_eq_range]; exact halg
  have hB : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P) =
      I.card := by
    rw [← h_loc_17789.cardinalMk_eq_trdeg]; simp
  have h_loc_17598 : ∀ j, IsAlgebraic (Algebra.adjoin k (ξ '' (I : Set (Fin n)))) (ξ j) := by
    intro j
    by_cases hj : j ∈ I
    · exact isAlgebraic_algebraMap
        (⟨ξ j, Algebra.subset_adjoin ⟨j, hj, rfl⟩⟩ : Algebra.adjoin k (ξ '' (I : Set (Fin n))))
    · by_contra trace_bound_of_entry_bounds
      exact hnot j hj
        ((AlgebraicIndepOn.insert_iff (fun h => hj (Finset.mem_coe.mp h))).mpr ⟨h_loc_9664, trace_bound_of_entry_bounds⟩)
  have hbasis : (AlgebraicIndependent.matroid k K).IsBasis (ξ '' (I : Set (Fin n))) (Set.range ξ) := by
    rw [AlgebraicIndependent.matroid_isBasis_iff]
    refine ⟨h_loc_9664.image, Set.image_subset_range _ _, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact h_loc_17598 j
  have hinj : Set.InjOn ξ (I : Set (Fin n)) := Set.injOn_iff_injective.mpr h_loc_9664.injective
  rw [← hbasis.encard_eq_eRk, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, hB]
  simp

end ArithmeticCoordinates_2

open ArithmeticCoordinates_2 in
theorem is_alg_closed_of_mem_of_is_algebraic (com_109 : IntermediateField ℚ ℂ) (h : ∀ z : ℂ, IsAlgebraic com_109 z → z ∈ com_109) :
    IsAlgClosed com_109 := by
  refine IsAlgClosed.of_exists_root _ fun p h_monic_17 hirr => ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap com_109 ℂ)) (by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne')
  have halg : IsAlgebraic com_109 z :=
    ⟨p, h_monic_17.ne_zero, by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz⟩
  refine ⟨⟨z, h z halg⟩, ?_⟩
  have h1 : algebraMap com_109 ℂ (p.eval ⟨z, h z halg⟩) = 0 := by
    rw [← Polynomial.eval₂_hom, show algebraMap com_109 ℂ ⟨z, h z halg⟩ = z from rfl,
      ← Polynomial.eval_map]
    exact hz
  exact (map_eq_zero_iff _ (algebraMap com_109 ℂ).injective).mp h1

theorem finite_field_extension_criterion : measure_continuity_condition_5 := by
  intro n com_109 matrix_comparison_of_local_data ξ
  haveI : IsAlgClosed com_109 := is_alg_closed_of_mem_of_is_algebraic com_109 matrix_comparison_of_local_data
  haveI hP : (RingHom.ker (aeval ξ : MvPolynomial (Fin n) com_109 →ₐ[com_109] ℂ)).IsPrime :=
    RingHom.ker_isPrime _
  refine ⟨ArithmeticCoordinates_2.is_prime_map_scalar_extension _ (Module.Basis.ofVectorSpace com_109 ℂ), ?_⟩
  unfold AnalyticFieldExtensions_1.polynomial_ideal_complexity differentiable_map_condition_3.total_degree_aeval_le_sq AnalyticFieldExtensions_1.exi_111
  exact ArithmeticCoordinates_2.trdeg_quotient_of_ker_aeval _ (Module.Basis.ofVectorSpace com_109 ℂ) ξ rfl

end

end AnalyticFieldExtensions_2.C

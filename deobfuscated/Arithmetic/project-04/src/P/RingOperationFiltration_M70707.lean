import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M33801

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial E291425
noncomputable section

abbrev weierstrass_rational_function_3 (V : ValuationSubring base_field) : Type := IsLocalRing.ResidueField V

open Classical in
def valuation_submodule_element (V : ValuationSubring base_field) (a : base_field) : weierstrass_rational_function_3 V :=
  if h : a ∈ V then IsLocalRing.residue V ⟨a, h⟩ else 0

def reduce_polynomial {ι : Type} (V : ValuationSubring base_field) (P : MvPolynomial ι base_field) : MvPolynomial ι (weierstrass_rational_function_3 V) :=
  ∑ m ∈ P.support, monomial m (valuation_submodule_element V (P.coeff m))

def theta_relation_ideal_1 (S : DerivationEmbeddingInvariance base_field) (V : ValuationSubring base_field) : Ideal (MvPolynomial S.ι (weierstrass_rational_function_3 V)) :=
  Ideal.span (reduce_polynomial V '' {P | P ∈ S.I ∧ ∀ m, P.coeff m ∈ V})

def RingOperationFiltration (S : DerivationEmbeddingInvariance base_field) (V : ValuationSubring base_field) (i : S.ι) : MvPolynomial S.ι (weierstrass_rational_function_3 V) := reduce_polynomial V (S.F i)

structure NormalThetaReduction (S : DerivationEmbeddingInvariance base_field) (V : ValuationSubring base_field) : Prop where
  coef : ∀ i m, (S.F i).coeff m ∈ V
  prime : (theta_relation_ideal_1 S V).IsPrime
  normal : IsIntegrallyClosed (MvPolynomial S.ι (weierstrass_rational_function_3 V) ⧸ theta_relation_ideal_1 S V)
  indep : ∀ P : MvPolynomial (Fin S.n) (weierstrass_rational_function_3 V), rename Sum.inl P ∈ theta_relation_ideal_1 S V → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin S.n) (weierstrass_rational_function_3 V)), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[weierstrass_rational_function_3 V] MvPolynomial S.ι (weierstrass_rational_function_3 V)).toRingHom (X (Sum.inr j)) ∈ theta_relation_ideal_1 S V
  maps : ∀ P ∈ theta_relation_ideal_1 S V, bind₁ (RingOperationFiltration S V) P ∈ theta_relation_ideal_1 S V
  pole : ∀ (Ω : Type) [Field Ω] [Algebra (weierstrass_rational_function_3 V) Ω] (y : S.ι → Ω) (O : ValuationSubring Ω), Over (weierstrass_rational_function_3 V) O →
    theta_relation_ideal_1 S V ≤ eval_eq_zero_of_mapped_theta_vanishing (weierstrass_rational_function_3 V) y →
    max 1 (sup_coordinate_valuation O fun i => aeval y (RingOperationFiltration S V (.inl i))) = max 1 (sup_coordinate_valuation O fun i => y (.inl i)) ^ S.d

def reduced_theta_ideal (S : DerivationEmbeddingInvariance base_field) (V : ValuationSubring base_field) (h : NormalThetaReduction S V) : BigradedVariableIdeal (weierstrass_rational_function_3 V) where
  n := S.n
  M := S.M
  d := S.d
  two_le := S.two_le
  I := theta_relation_ideal_1 S V
  prime := h.prime
  normal := h.normal
  indep := h.indep
  integral := h.integral
  F := RingOperationFiltration S V
  maps := h.maps
  pole := h.pole

theorem residue_field_is_alg_closed_2 (V : ValuationSubring base_field) : IsAlgClosed (weierstrass_rational_function_3 V) := by
  open Polynomial in
  refine IsAlgClosed.of_exists_root _ (fun p projection_intertwines_matrix hirr => ?_)
  obtain ⟨q, h_loc_3965, h_loc_14663, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective p) projection_intertwines_matrix
  have exists_weighted_homogeneous_monic_relation : (q.map (algebraMap V base_field)).degree ≠ 0 := by
    rw [hqm.degree_map, h_loc_14663]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ exists_weighted_homogeneous_monic_relation
  have hint : IsIntegral V a := ⟨q, hqm, by rw [← Polynomial.eval_map]; exact ha⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := base_field)).1 hint
  have hy : q.eval y = 0 := by
    have h0 : algebraMap V base_field (q.eval y) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact ha
    exact (map_eq_zero_iff _ (IsFractionRing.injective V base_field)).1 h0
  refine ⟨IsLocalRing.residue V y, ?_⟩
  rw [← h_loc_3965, Polynomial.eval_map, Polynomial.eval₂_at_apply, hy, map_zero]

theorem comap_prime_valuation_lt_one (Ω : Type) [Field Ω] [Algebra base_field Ω] (O : ValuationSubring Ω) (p : ℕ)
    (h : O.valuation (p : Ω) < 1) : (O.comap (algebraMap base_field Ω)).valuation (p : base_field) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have hmem : ((p : base_field)) ∈ O.comap (algebraMap base_field Ω) := by
    rw [ValuationSubring.mem_comap, map_natCast]
    exact natCast_mem O p
  have h1 : (O.comap (algebraMap base_field Ω)).valuation (p : base_field) = 1 :=
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 hmem) hc
  have hinv : ((p : base_field))⁻¹ ∈ O.comap (algebraMap base_field Ω) := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  rw [ValuationSubring.mem_comap, map_inv₀, map_natCast, ← ValuationSubring.valuation_le_one_iff,
    map_inv₀] at hinv
  have hp0 : O.valuation (p : Ω) ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hinv
    have : (p : base_field) = 0 := by
      rw [← map_eq_zero_iff _ (algebraMap base_field Ω).injective, map_natCast]
      exact (Valuation.zero_iff _).1 h0
    rw [this, map_zero] at h1
    exact zero_ne_one h1
  have := (inv_le_one₀ (pos_iff_ne_zero.2 hp0)).1 hinv
  exact absurd h (not_lt.2 this)

theorem valuation_element_coe (V : ValuationSubring base_field) (a : V) : valuation_submodule_element V (a : base_field) = IsLocalRing.residue V a := by
  simp [valuation_submodule_element, a.2]

theorem exists_polynomial_reduction_lift {ι : Type} (V : ValuationSubring base_field) (P : MvPolynomial ι base_field)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = reduce_polynomial V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold reduce_polynomial
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← valuation_element_coe V ⟨P.coeff m, hP m⟩]

theorem eval_reduce_polynomial {ι : Type} (V : ValuationSubring base_field) (P : MvPolynomial ι base_field)
    (hP : ∀ m, P.coeff m ∈ V) (w : ι → base_field) (hw : ∀ i, w i ∈ V) :
    aeval (fun i => valuation_submodule_element V (w i)) (reduce_polynomial V P) = valuation_submodule_element V (aeval w P) := by
  obtain ⟨Q, h1, h2⟩ := exists_polynomial_reduction_lift V P hP
  set w' : ι → V := fun i => ⟨w i, hw i⟩
  have hw1 : (fun i => valuation_submodule_element V (w i)) = fun i => IsLocalRing.residue V (w' i) := by
    funext i; exact valuation_element_coe V (w' i)
  have exists_norm_reduction : w = fun i => V.subtype (w' i) := by funext i; rfl
  rw [← h2, ← h1, hw1, exists_norm_reduction, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have e1 : eval₂ ((algebraMap (weierstrass_rational_function_3 V) (weierstrass_rational_function_3 V)).comp (IsLocalRing.residue V))
      (fun i => IsLocalRing.residue V (w' i)) Q = IsLocalRing.residue V (eval w' Q) := by
    rw [eval_eq, eval₂_eq, map_sum]
    simp [map_prod, map_pow]
  have e2 : eval₂ ((algebraMap base_field base_field).comp V.subtype) (fun i => V.subtype (w' i)) Q =
      ((eval w' Q : V) : base_field) := by
    rw [eval_eq, eval₂_eq]
    simp
  rw [e1, e2, valuation_element_coe]

theorem reduction_commutes_with_evaluation (S : DerivationEmbeddingInvariance base_field) (V : ValuationSubring base_field) (h : NormalThetaReduction S V) (w : S.ι → base_field) (hw : ∀ i, w i ∈ V) :
    (reduced_theta_ideal S V h).cont_diff_at_complex_linear_apply (fun i => valuation_submodule_element V (w i)) = fun i => valuation_submodule_element V (S.cont_diff_at_complex_linear_apply w i) := by
  funext j
  show aeval (fun i => valuation_submodule_element V (w i)) (RingOperationFiltration S V j) = valuation_submodule_element V (aeval w (S.F j))
  exact eval_reduce_polynomial V (S.F j) (h.coef j) w hw

theorem coordinate_mem_valuation_ring (S : DerivationEmbeddingInvariance base_field) (V : ValuationSubring base_field) (h : NormalThetaReduction S V) (w : S.ι → base_field)
    (hw : ∀ i, w i ∈ V) (i : S.ι) : S.cont_diff_at_complex_linear_apply w i ∈ V := by
  show aeval w (S.F i) ∈ V
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine V.toSubring.sum_mem fun m _ => V.toSubring.mul_mem ?_ ?_
  · simpa using h.coef i m
  · exact V.toSubring.prod_mem fun j _ => V.toSubring.pow_mem (hw j) _

theorem iterate_mem_valuation_ring (S : DerivationEmbeddingInvariance base_field) (V : ValuationSubring base_field) (h : NormalThetaReduction S V) (x : S.ι → base_field) (hx : ∀ i, x i ∈ V) :
    ∀ n i, S.cont_diff_at_complex_linear_apply^[n] x i ∈ V := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact coordinate_mem_valuation_ring S V h _ ih i

theorem residue_subfield_description (K : IntermediateField ℚ base_field) (hK : FiniteDimensional ℚ K)
    (V : ValuationSubring base_field) (p : ℕ) (hp : p.Prime) (hV : V.valuation (p : base_field) < 1) :
    {r : weierstrass_rational_function_3 V | ∃ a : V, (a : base_field) ∈ K ∧ IsLocalRing.residue V a = r}.Finite := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpk : ((p : ℕ) : weierstrass_rational_function_3 V) = 0 := by
    have hm : (p : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [ValuationSubring.valuation_lt_one_iff]; simpa using hV
    rw [← map_natCast (IsLocalRing.residue V)]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hm
  have : CharP (weierstrass_rational_function_3 V) p := (CharP.charP_iff_prime_eq_zero hp).2 hpk
  let _ : Algebra (ZMod p) (weierstrass_rational_function_3 V) := ZMod.algebra (weierstrass_rational_function_3 V) p
  set S0 := {r : weierstrass_rational_function_3 V | ∃ a : V, (a : base_field) ∈ K ∧ IsLocalRing.residue V a = r} with hS0
  have key : ∀ t : Finset (weierstrass_rational_function_3 V), (LinearIndependent (ZMod p) fun i : t => (i : weierstrass_rational_function_3 V)) →
      (t : Set (weierstrass_rational_function_3 V)) ⊆ S0 → t.card ≤ Module.finrank ℚ K := by
    intro t ht polynomial_criterion_of_level_bounds
    have hlift : ∀ i : t, ∃ a : V, (a : base_field) ∈ K ∧ IsLocalRing.residue V a = i := fun i => polynomial_criterion_of_level_bounds i.2
    choose a haK ball_subset_of_local_bounds using hlift
    let f : t → K := fun i => ⟨a i, haK i⟩
    have h_linIndep_9 : LinearIndependent ℤ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra eva_108
      push Not at eva_108
      obtain ⟨i0, mul_vec_mem_kernel⟩ := eva_108
      obtain ⟨h, hgh, hgcd⟩ := Finset.extract_gcd g (Finset.univ_nonempty_iff.2 ⟨i0⟩)
      have hd : Finset.univ.gcd g ≠ 0 := by
        intro has_matrix_derivative_at_ratio; apply mul_vec_mem_kernel; rw [Finset.gcd_eq_zero_iff] at has_matrix_derivative_at_ratio; exact has_matrix_derivative_at_ratio i0 (Finset.mem_univ _)
      have hh : ∑ i, h i • f i = 0 := by
        have h2 : (Finset.univ.gcd g) • ∑ i, h i • f i = 0 := by
          rw [Finset.smul_sum, ← hg]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hgh i (Finset.mem_univ _), mul_smul]
        exact (smul_eq_zero.1 h2).resolve_left hd
      have hV0 : ∑ i, (h i : V) * a i = 0 := by
        apply Subtype.ext
        have h3 := congrArg (fun z : K => (z : base_field)) hh
        simpa [f, zsmul_eq_mul] using h3
      have hk : ∑ i, ((h i : ZMod p)) • (i : weierstrass_rational_function_3 V) = 0 := by
        have h4 := congrArg (IsLocalRing.residue V) hV0
        rw [map_sum, map_zero] at h4
        rw [← h4]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_intCast, ball_subset_of_local_bounds i, Algebra.smul_def, map_intCast]
      have szp_100 : ∀ i, (p : ℤ) ∣ h i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((Fintype.linearIndependent_iff.1 ht) (fun i => (h i : ZMod p)) hk i)
      have h5 : (p : ℤ) ∣ Finset.univ.gcd h := Finset.dvd_gcd fun i _ => szp_100 i
      rw [hgcd] at h5
      have abv_100 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h5
      exact hp.ne_one (by exact_mod_cast abv_100)
    have h_mem_1557 : LinearIndependent ℚ f := (LinearIndependent.iff_fractionRing ℤ ℚ).1 h_linIndep_9
    have h7 := h_mem_1557.fintype_card_le_finrank
    simpa using h7
  obtain ⟨b, h_le_3715, h_loc_21399, h_loc_3763⟩ := exists_linearIndependent (ZMod p) S0
  have h_finite_27 : b.Finite := by
    by_contra hinf
    obtain ⟨t, denominator_mul_height_le_prod, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℚ K + 1)
    have h_loc_21122 : LinearIndependent (ZMod p) fun i : t => (i : weierstrass_rational_function_3 V) := h_loc_3763.comp (fun i : t => (⟨i.1, denominator_mul_height_le_prod i.2⟩ : b)) (fun i j hij => by simp only [Subtype.mk.injEq] at hij; exact Subtype.ext hij)
    have := key t h_loc_21122 (denominator_mul_height_le_prod.trans h_le_3715)
    omega
  have : FiniteDimensional (ZMod p) (Submodule.span (ZMod p) S0) := by
    rw [← h_loc_21399]; exact FiniteDimensional.span_of_finite (ZMod p) h_finite_27
  have : Finite (Submodule.span (ZMod p) S0) := Module.finite_of_finite (ZMod p)
  exact (Set.toFinite ((Submodule.span (ZMod p) S0 : Set (weierstrass_rational_function_3 V)))).subset Submodule.subset_span

theorem finite_reduced_orbit (S : DerivationEmbeddingInvariance base_field) (x : S.ι → base_field) (V : ValuationSubring base_field) (p : ℕ) (hp : p.Prime)
    (hV : V.valuation (p : base_field) < 1) : {u : S.ι → weierstrass_rational_function_3 V | ∃ n, u = fun i => valuation_submodule_element V (S.cont_diff_at_complex_linear_apply^[n] x i)}.Finite := by
  classical
  set G : Set base_field := Set.range x ∪ ⋃ i, (fun m => (S.F i).coeff m) '' ((S.F i).support : Set _) with hG
  have hGf : G.Finite :=
    (Set.finite_range x).union (Set.finite_iUnion fun i => (Finset.finite_toSet _).image _)
  have : Finite G := hGf.to_subtype
  have hK : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have h_loc_16179 : ∀ i m, (S.F i).coeff m ∈ IntermediateField.adjoin ℚ G := by
    intro i m
    by_cases hm : m ∈ (S.F i).support
    · exact IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_iUnion.2 ⟨i, m, hm, rfl⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]; exact zero_mem _
  have h_mem_439 : ∀ n i, S.cont_diff_at_complex_linear_apply^[n] x i ∈ IntermediateField.adjoin ℚ G := by
    intro n
    induction n with
    | zero => intro i; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      simp only [BigradedVariableIdeal.cont_diff_at_complex_linear_apply]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      exact sum_mem fun m _ => mul_mem (by simpa using h_loc_16179 i m) (prod_mem fun j _ => pow_mem (ih j) _)
  have hT := (residue_subfield_description (IntermediateField.adjoin ℚ G) hK V p hp hV).insert 0
  refine (Set.Finite.pi (t := fun _ : S.ι => insert (0 : weierstrass_rational_function_3 V)
    {r : weierstrass_rational_function_3 V | ∃ a : V, (a : base_field) ∈ IntermediateField.adjoin ℚ G ∧ IsLocalRing.residue V a = r})
    fun _ => hT).subset ?_
  rintro u ⟨n, rfl⟩
  rw [Set.mem_univ_pi]
  intro i
  simp only [valuation_submodule_element]
  split_ifs with h
  · exact Or.inr ⟨⟨_, h⟩, h_mem_439 n i, rfl⟩
  · exact Or.inl rfl

theorem valuation_algebra_map_sub (Ω : Type) [Field Ω] [Algebra base_field Ω] (O : ValuationSubring Ω) (a c : base_field)
    (ha : a ∈ O.comap (algebraMap base_field Ω)) (hc : c ∈ O.comap (algebraMap base_field Ω))
    (h : O.valuation (algebraMap base_field Ω a - algebraMap base_field Ω c) < 1) :
    valuation_submodule_element (O.comap (algebraMap base_field Ω)) a = valuation_submodule_element (O.comap (algebraMap base_field Ω)) c := by
  unfold valuation_submodule_element
  simp only [ha, hc, ↓reduceDIte]
  apply (Ideal.Quotient.eq).2
  by_contra hn
  have hu : IsUnit ((⟨a, ha⟩ : O.comap (algebraMap base_field Ω)) - ⟨c, hc⟩) := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
  obtain ⟨u, hu⟩ := hu
  have com_102 : ((u : O.comap (algebraMap base_field Ω)) : base_field) = a - c := by rw [hu]; rfl
  have hinv : ((u : O.comap (algebraMap base_field Ω)) : base_field) * (((u⁻¹ : (O.comap (algebraMap base_field Ω))ˣ) :
      O.comap (algebraMap base_field Ω)) : base_field) = 1 := by
    have := congrArg Subtype.val u.mul_inv
    exact this
  have hmem : algebraMap base_field Ω (((u⁻¹ : (O.comap (algebraMap base_field Ω))ˣ) : O.comap (algebraMap base_field Ω)) : base_field) ∈ O :=
    ValuationSubring.mem_comap.1 (((u⁻¹ : (O.comap (algebraMap base_field Ω))ˣ) : O.comap (algebraMap base_field Ω)).2)
  have hle := (ValuationSubring.valuation_le_one_iff O _).2 hmem
  have h1 := congrArg (fun z => O.valuation (algebraMap base_field Ω z)) hinv
  simp only [map_mul, map_one, com_102, map_sub] at h1
  have : O.valuation (algebraMap base_field Ω a - algebraMap base_field Ω c) *
      O.valuation (algebraMap base_field Ω (((u⁻¹ : (O.comap (algebraMap base_field Ω))ˣ) : O.comap (algebraMap base_field Ω)) : base_field))
      < 1 :=
    lt_of_le_of_lt (by
      calc _ ≤ O.valuation (algebraMap base_field Ω a - algebraMap base_field Ω c) * 1 := by gcongr
        _ = _ := mul_one _) h
  rw [h1] at this
  exact lt_irrefl _ this

theorem valuation_coordinate_comparison_1 (ι : Type) (Ω : Type) [Field Ω] [Algebra base_field Ω] (O : ValuationSubring Ω)
    (P : MvPolynomial ι base_field) (hP : ∀ m, P.coeff m ∈ O.comap (algebraMap base_field Ω)) (u v : ι → Ω)
    (hu : ∀ i, u i ∈ O) (wed_100 : ∀ i, v i ∈ O) (huv : ∀ i, O.valuation (u i - v i) < 1) :
    O.valuation (aeval u P - aeval v P) < 1 := by
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (MvPolynomial.map (O.comap (algebraMap base_field Ω)).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.1 hx
    exact ⟨⟨_, hP m⟩, rfl⟩
  let g : O.comap (algebraMap base_field Ω) →+* O :=
    ((algebraMap base_field Ω).comp (O.comap (algebraMap base_field Ω)).subtype).codRestrict O (fun x => x.2)
  have key : ∀ (w : ι → Ω) (w' : ι → O), (∀ i, (w' i : Ω) = w i) →
      aeval w (MvPolynomial.map (O.comap (algebraMap base_field Ω)).subtype Q) = ((eval₂ g w' Q : O) : Ω) := by
    intro w w' hw
    have e1 : ((eval₂ g w' Q : O) : Ω) = eval₂ (O.subtype.comp g) (O.subtype ∘ w') Q :=
      eval₂_comp_left O.subtype g w' Q
    rw [e1, aeval_def, eval₂_map]
    congr 1
    funext i
    exact (hw i).symm
  rw [key u (fun i => ⟨u i, hu i⟩) (fun _ => rfl), key v (fun i => ⟨v i, wed_100 i⟩) (fun _ => rfl)]
  show O.valuation ((eval₂ g (fun i => ⟨u i, hu i⟩) Q - eval₂ g (fun i => ⟨v i, wed_100 i⟩) Q : O) : Ω) < 1
  rw [← ValuationSubring.valuation_lt_one_iff, ← Ideal.Quotient.eq, eval₂_comp_left, eval₂_comp_left]
  congr 1
  funext i
  exact Ideal.Quotient.eq.2 ((ValuationSubring.valuation_lt_one_iff O _).2 (huv i))

theorem backward_orbit_reduction (S : DerivationEmbeddingInvariance base_field) (Ω : Type) [Field Ω] [Algebra base_field Ω] (O : ValuationSubring Ω)
    (h : NormalThetaReduction S (O.comap (algebraMap base_field Ω))) (y : ℤ → S.ι → Ω) (w : ℤ → S.ι → base_field)
    (hy : ∀ b, S.cont_diff_at_complex_linear_apply (y (b + 1)) = y b)
    (hw : ∀ b i, w b i ∈ O.comap (algebraMap base_field Ω) ∧ O.valuation (y b i - algebraMap base_field Ω (w b i)) < 1) (b : ℤ) :
    (fun i => valuation_submodule_element (O.comap (algebraMap base_field Ω)) (S.cont_diff_at_complex_linear_apply (w (b + 1)) i)) =
      fun i => valuation_submodule_element (O.comap (algebraMap base_field Ω)) (w b i) := by
  funext i
  have h_mem_1530 : ∀ c j, y c j ∈ O := fun c j => by
    have h1 := (hw c j).2
    have h2 := ValuationSubring.mem_comap.1 (hw c j).1
    have e : y c j = (y c j - algebraMap base_field Ω (w c j)) + algebraMap base_field Ω (w c j) := by ring
    rw [e]
    exact O.add_mem _ _ ((ValuationSubring.valuation_le_one_iff O _).1 (le_of_lt h1)) h2
  have happ : ∀ c j, S.cont_diff_at_complex_linear_apply (w c) j = aeval (w c) (S.F j) := fun _ _ => rfl
  apply valuation_algebra_map_sub Ω O
  · rw [happ]
    show eval (w (b + 1)) (S.F i) ∈ _
    exact eval_mem (fun m _ => h.coef i m) (fun j => (hw (b + 1) j).1)
  · exact (hw b i).1
  · have e1 : algebraMap base_field Ω (S.cont_diff_at_complex_linear_apply (w (b + 1)) i) =
        aeval (fun j => algebraMap base_field Ω (w (b + 1) j)) (S.F i) := by
      rw [happ]
      exact (aeval_algebraMap_apply Ω (w (b + 1)) (S.F i)).symm
    have e2 : y b i = aeval (y (b + 1)) (S.F i) := by rw [← hy b]; rfl
    have spe_100 : algebraMap base_field Ω (S.cont_diff_at_complex_linear_apply (w (b + 1)) i) - algebraMap base_field Ω (w b i) =
        (aeval (fun j => algebraMap base_field Ω (w (b + 1) j)) (S.F i) - aeval (y (b + 1)) (S.F i)) +
          (y b i - algebraMap base_field Ω (w b i)) := by
      rw [e1, ← e2]; ring
    rw [spe_100]
    apply Valuation.map_add_lt _ _ (hw b i).2
    apply valuation_coordinate_comparison_1 _ Ω O (S.F i) (fun m => h.coef i m)
    · exact fun j => ValuationSubring.mem_comap.1 (hw (b + 1) j).1
    · exact h_mem_1530 (b + 1)
    · intro j
      rw [Valuation.map_sub_swap]
      exact (hw (b + 1) j).2

theorem iterate_backward_orbit {α : Type} (f : α → α) (z : ℤ → α) (h : ∀ b, f (z (b + 1)) = z b)
    (b : ℤ) (k : ℕ) : f^[k] (z (b + k)) = z b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show b + ((k + 1 : ℕ) : ℤ) = (b + k) + 1 by push_cast; ring, h, ih]

theorem periodic_of_finite_backward_orbit {α : Type} (f : α → α) (z : ℤ → α) (T : Set α) (hT : T.Finite) (hz : ∀ b, z b ∈ T)
    (h : ∀ b, f (z (b + 1)) = z b) : ∃ π : ℕ, 0 < π ∧ ∀ b, z (b + π) = z b := by
  classical
  set n := hT.toFinset.card with hn
  refine ⟨n.factorial, Nat.factorial_pos _, fun b => ?_⟩
  have key : ∀ i j : ℕ, i < j → j ≤ n →
      z (b + n.factorial + i) = z (b + n.factorial + j) → z (b + n.factorial) = z b := by
    intro i j hij hjn he
    set y := z (b + n.factorial + i) with hy
    have hp : f^[j - i] y = y := by
      have h1 := iterate_backward_orbit f z h (b + n.factorial + i) (j - i)
      rw [show b + (n.factorial : ℤ) + i + ((j - i : ℕ) : ℤ) = b + n.factorial + j by
        push_cast [hij.le]; ring, ← he] at h1
      exact h1
    have hper : Function.IsPeriodicPt f (j - i) y := hp
    have hdvd : j - i ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have hfix : f^[n.factorial] y = y := by
      rw [hm]; exact (hper.mul_const m).eq
    have e1 := iterate_backward_orbit f z h (b + n.factorial) i
    have e2 := iterate_backward_orbit f z h b (i + n.factorial)
    rw [show b + ((i + n.factorial : ℕ) : ℤ) = b + n.factorial + i by push_cast; ring,
      Function.iterate_add_apply, ← hy, hfix] at e2
    rw [← e1, ← e2]
  have hmaps : ∀ j ∈ Finset.range (n + 1), z (b + n.factorial + j) ∈ hT.toFinset :=
    fun j _ => by simpa using hz _
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [hn]) hmaps
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt (by omega) heq
  · exact key j i hlt (by omega) heq.symm

end
end ValuedFieldExtensions_6

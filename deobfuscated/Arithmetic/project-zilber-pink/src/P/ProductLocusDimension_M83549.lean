import Mathlib
import P.WeightedIrreducibilityBounds_M71291

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators

theorem map_aeval_int_8 {σ X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : σ → X)
    (P : MvPolynomial σ ℤ) : g (MvPolynomial.aeval x P) = MvPolynomial.aeval (g ∘ x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem map_aeval_int_2 {X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : X)
    (P : Polynomial ℤ) : g (Polynomial.aeval x P) = Polynomial.aeval (g x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem mv_aeval_map_zmod {σ B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : σ → B)
    (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval v (MvPolynomial.map (Int.castRingHom (ZMod p)) P) = MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem aeval_map_zmod {B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : B)
    (P : Polynomial ℤ) :
    Polynomial.aeval v (Polynomial.map (Int.castRingHom (ZMod p)) P) = Polynomial.aeval v P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem algebraic_of_nonzero_reduction {B : Type} [CommRing B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] (c : B)
    (P : Polynomial ℤ) (hP : Polynomial.aeval c P = 0) (hc : ∃ n, ¬ (p : ℤ) ∣ P.coeff n) :
    IsAlgebraic (ZMod p) c := by
  refine ⟨P.map (Int.castRingHom (ZMod p)), ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hc
    intro h0
    apply hn
    have h1 := congrArg (fun q => Polynomial.coeff q n) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  · rw [aeval_map_zmod]; exact hP

theorem exists_coeff_not_divisible_of_primitive (p : ℕ) [Fact p.Prime] (P : Polynomial ℤ) (hP : P.IsPrimitive) :
    ∃ n, ¬ (p : ℤ) ∣ P.coeff n := by
  by_contra szp_100
  push Not at szp_100
  have hd : Polynomial.C (p : ℤ) ∣ P := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 szp_100
  have hu := hP _ hd
  have h2 := Int.isUnit_iff.1 hu
  have h3 := (Fact.out : p.Prime).two_le
  omega

theorem subring_closure_preserves_root_axioms {R B : Type} [CommRing R] [CommRing B] (G : Set R) (f : Subring.closure G →+* B)
    (RootCorootAxioms : Subring B) (h : ∀ g (hg : g ∈ G), f ⟨g, Subring.subset_closure hg⟩ ∈ RootCorootAxioms)
    (a : Subring.closure G) : f a ∈ RootCorootAxioms := by
  have hle : Subring.closure G ≤ (RootCorootAxioms.comap f).map (Subring.closure G).subtype := by
    rw [Subring.closure_le]
    intro g hg
    exact ⟨⟨g, Subring.subset_closure hg⟩, h g hg, rfl⟩
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]; exact ha'

theorem algebraic_independence_reduction_criterion {B : Type} [CommRing B] [IsDomain B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]
    {L : Type} [Field L] (χ : B →+* L) {N : ℕ} (x y : Fin N → B)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range x)) B)
    (hind : ∀ Q : MvPolynomial (Fin N) (ZMod p), χ (MvPolynomial.aeval y Q) = 0 → Q = 0)
    (b : B) (hb : χ b = 0) : b = 0 := by
  have := halg
  by_contra eva_108
  have h_loc_9687 : AlgebraicIndependent (ZMod p) y := by
    show Function.Injective (MvPolynomial.aeval (R := ZMod p) y)
    refine (injective_iff_map_eq_zero (MvPolynomial.aeval (R := ZMod p) y).toRingHom).2 ?_
    intro Q hQ
    exact hind Q (by rw [show MvPolynomial.aeval y Q = 0 from hQ, map_zero])
  have trace_bound_of_entry_bounds : Algebra.trdeg (ZMod p) B ≤ Cardinal.mk (Fin N) :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk (ZMod p) (Set.range x)).trans Cardinal.mk_range_le
  have hB := h_loc_9687.isTranscendenceBasis_of_trdeg_le_of_finite trace_bound_of_entry_bounds
  have := hB.isAlgebraic
  have h_loc_1699 : IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range y)) b :=
    Algebra.IsAlgebraic.isAlgebraic b
  obtain ⟨r, hr0, t, ht⟩ := h_loc_1699.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero eva_108)
  have hr : (r : B) ∈ (MvPolynomial.aeval (R := ZMod p) y).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact r.2
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hr
  have hχ : χ (MvPolynomial.aeval y Q) = 0 := by
    have e : MvPolynomial.aeval y Q = b * t := by rw [hQ]; exact ht
    rw [e, map_mul, hb, zero_mul]
  have h_ne_zero_368 := hind Q hχ
  apply hr0
  apply Subtype.ext
  simp [← hQ, h_ne_zero_368]

theorem algebraic_number_algebraic_over_int (b : Alg_100) : IsAlgebraic ℤ b := by
  have h : IsAlgebraic ℚ b := Algebra.IsAlgebraic.isAlgebraic b
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ Alg_100).2 h

section tower_1
variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (V : ValuationSubring ℂ)

theorem prime_mem_valuation_ideal (p : ℕ) (hp : V.valuation (p : ℂ) < 1) : (p : m.A V ⊤) ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ := by
  apply Ideal.subset_span
  refine ⟨(p : Alg_100), ?_, ?_⟩
  · simpa using hp
  · simp

theorem residue_class_algebraic (K' : IntermediateField ℚ ℂ) (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) (m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤)] (u : T.R) (hu : u ∈ T.algebraic_relation_of_cofinite_specializations V K') (h_le_5357 : u ∈ m.A V ⊤) :
    IsAlgebraic (ZMod p) (Ideal.Quotient.mk (m.map_aeval_eq_zero_of_ker_le V ⊤) ⟨u, h_le_5357⟩) := by
  obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hu
  obtain ⟨P, hP0, hPb⟩ := algebraic_number_algebraic_over_int b
  have h_loc_11322 : Polynomial.aeval b P.primPart = 0 := Polynomial.aeval_primPart_eq_zero hP0 hPb
  refine algebraic_of_nonzero_reduction p _ P.primPart ?_ (exists_coeff_not_divisible_of_primitive p _ (Polynomial.isPrimitive_primPart P))
  have e2 : Polynomial.aeval (⟨algebraMap Alg_100 T.R b, h_le_5357⟩ : m.A V ⊤) P.primPart = 0 := by
    apply Subtype.ext
    calc ((Polynomial.aeval (⟨algebraMap Alg_100 T.R b, h_le_5357⟩ : m.A V ⊤) P.primPart : m.A V ⊤) : T.R)
        = (m.A V ⊤).subtype (Polynomial.aeval (⟨algebraMap Alg_100 T.R b, h_le_5357⟩ : m.A V ⊤) P.primPart) := rfl
      _ = Polynomial.aeval (algebraMap Alg_100 T.R b) P.primPart :=
          map_aeval_int_2 (m.A V ⊤).subtype (⟨algebraMap Alg_100 T.R b, h_le_5357⟩ : m.A V ⊤) P.primPart
      _ = algebraMap Alg_100 T.R (Polynomial.aeval b P.primPart) := (map_aeval_int_2 (algebraMap Alg_100 T.R) b P.primPart).symm
      _ = ((0 : m.A V ⊤) : T.R) := by simp [h_loc_11322]
  rw [← map_aeval_int_2 (Ideal.Quotient.mk (m.map_aeval_eq_zero_of_ker_le V ⊤)) _ P.primPart, e2, map_zero]

theorem product_locus_dimension : product_locus_dimension_bound_1 := by
  intro T m V p h_loc_19712 L _ χ y I hy commuting_matrix_polynomial_relation hind a ha
  obtain ⟨hp, K, π, s, -, hlo_168⟩ := h_loc_19712
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (m.map_aeval_eq_zero_of_ker_le V ⊤).IsPrime := hlo_168.linear_dependence_of_minpoly_degree_bound
  have hp0 : ((p : ℕ) : m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (m.map_aeval_eq_zero_of_ker_le V ⊤))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (prime_mem_valuation_ideal m V p hlo_168.derivation_of_leibniz_1.1)
  haveI : CharP (m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤) p := by
    exact (CharP.charP_iff_prime_eq_zero hp).2 hp0
  letI : Algebra (ZMod p) (m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤) := ZMod.algebra _ p
  let q := Ideal.Quotient.mk (m.map_aeval_eq_zero_of_ker_le V ⊤)
  let h_loc_8385 : m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤ →+* L := Ideal.Quotient.lift (m.map_aeval_eq_zero_of_ker_le V ⊤) χ commuting_matrix_polynomial_relation
  let x : Fin (T.n + 1) → T.R := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  let A₀ : Subring T.R := Subring.closure ((T.algebraic_relation_of_cofinite_specializations V K : Set T.R) ∪ Set.range x)
  have hint : ∀ i, IsIntegral A₀ (m.z i) := hlo_168.exists_injective_aeval_in_adjoin.2.1
  have h_analytic_18 : ∀ i, m.z i ∈ m.A V ⊤ := fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  have hxA : ∀ j, x j ∈ m.A V ⊤ := by
    intro j
    simp only [x, Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact sum_mem (fun i _ => mul_mem (intCast_mem _ _) (h_analytic_18 i))
  have hcst : ∀ u, u ∈ T.algebraic_relation_of_cofinite_specializations V K → u ∈ m.A V ⊤ := by
    intro u hu
    apply Subring.subset_closure
    left
    obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 hu
    refine Subring.mem_map.2 ⟨b, ?_, rfl⟩
    simp only [Subring.mem_comap, Subring.mem_inf] at hb ⊢
    exact ⟨hb.1, by simp⟩
  have h_le_517 : A₀ ≤ m.A V ⊤ := by
    refine Subring.closure_le.2 ?_
    rintro u (hu | ⟨j, rfl⟩)
    · exact hcst u hu
    · exact hxA j
  let filtration_height_data : Fin (T.n + 1) → m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤ := fun j => q ⟨x j, hxA j⟩
  let S₀ := Algebra.adjoin (ZMod p) (Set.range filtration_height_data)
  let C := Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤)
  have h_loc_12194 : ∀ K' u (hu : u ∈ T.algebraic_relation_of_cofinite_specializations V K') (h_le_5357 : u ∈ m.A V ⊤), q ⟨u, h_le_5357⟩ ∈ C := by
    intro K' u hu h_le_5357
    show IsAlgebraic S₀ _
    exact (residue_class_algebraic m V K' p u hu h_le_5357).extendScalars (algebraMap (ZMod p) S₀).injective
  have h_loc_6743 : ∀ a₀ : A₀, q (Subring.inclusion h_le_517 a₀) ∈ C := by
    intro a₀
    refine subring_closure_preserves_root_axioms _ (q.comp (Subring.inclusion h_le_517)) C.toSubring ?_ a₀
    rintro g (hg | ⟨j, rfl⟩)
    · exact h_loc_12194 K g hg (h_le_517 (Subring.subset_closure (Or.inl hg)))
    · show IsAlgebraic S₀ _
      exact isAlgebraic_algebraMap (⟨filtration_height_data j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S₀)
  have hzC : ∀ i, q ⟨m.z i, h_analytic_18 i⟩ ∈ C := by
    intro i
    let ψ : A₀ →+* C := (q.comp (Subring.inclusion h_le_517)).codRestrict C h_loc_6743
    obtain ⟨f, hfm, hf⟩ := hint i
    have hI : IsIntegral C (q ⟨m.z i, h_analytic_18 i⟩) := by
      refine ⟨f.map ψ, hfm.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap C (m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤)).comp ψ = q.comp (Subring.inclusion h_le_517) := by
        rfl
      rw [e1, ← Polynomial.hom_eval₂]
      have e2 : f.eval₂ (Subring.inclusion h_le_517) ⟨m.z i, h_analytic_18 i⟩ = 0 := by
        apply Subtype.ext
        have h3 := Polynomial.hom_eval₂ f (Subring.inclusion h_le_517) (m.A V ⊤).subtype ⟨m.z i, h_analytic_18 i⟩
        rw [show (m.A V ⊤).subtype.comp (Subring.inclusion h_le_517) = algebraMap A₀ T.R from
          RingHom.ext fun _ => rfl] at h3
        exact h3.trans hf
      rw [e2, map_zero]
    haveI : Algebra.IsAlgebraic S₀ C :=
      inferInstanceAs (Algebra.IsAlgebraic S₀ (Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤)))
    show IsAlgebraic S₀ _
    exact hI.trans_isAlgebraic S₀
  have h_loc_20542 : Algebra.IsAlgebraic S₀ (m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective b
    refine subring_closure_preserves_root_axioms ((T.algebraic_relation_of_cofinite_specializations V ⊤ : Set T.R) ∪ Set.range m.z) q C.toSubring ?_ a'
    rintro g (hg | ⟨i, rfl⟩)
    · exact h_loc_12194 ⊤ g hg (Subring.subset_closure (Or.inl hg))
    · exact hzC i
  haveI := h_loc_20542
  let yb : Fin (T.n + 1) → m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤ := fun b => q (y b)
  have h_inj_21 : ∀ Q : MvPolynomial (Fin (T.n + 1)) (ZMod p),
      h_loc_8385 (MvPolynomial.aeval yb Q) = 0 → Q = 0 := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective Q
    have e : h_loc_8385 (MvPolynomial.aeval yb (MvPolynomial.map (Int.castRingHom (ZMod p)) P)) =
        χ (MvPolynomial.aeval y P) := by
      rw [mv_aeval_map_zmod p yb P]
      exact (congrArg h_loc_8385 (map_aeval_int_8 q y P)).symm
    have hQ' : χ (MvPolynomial.aeval y P) = 0 := e.symm.trans hQ
    have height_ratio_le := hind P hQ'
    ext μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (height_ratio_le μ)
  have h0 := algebraic_independence_reduction_criterion p h_loc_8385 filtration_height_data yb h_loc_20542 h_inj_21 (q a) ha
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end tower_1

end finite_scale_index.IntegralValuations

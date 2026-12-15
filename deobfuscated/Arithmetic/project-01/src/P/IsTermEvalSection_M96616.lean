import P.WeierstrassInvariantsAndTorsionMem_M61655

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6.rational_matrix_subspace_power_bounds
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

def is_term_eval_section (t : ι → Ω) (χ : Polynomial (MvPolynomial ι k)) : Polynomial Ω :=
  χ.map (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom
def Isn_100 (k : Type) [Field k] [Algebra k Ω] (O : ValuationSubring Ω) (t : ι → Ω) (θ : Ω) : Prop :=
  ∃ χ : Polynomial (MvPolynomial ι k), χ.Monic ∧ (is_term_eval_section t χ).eval θ = 0 ∧ O.valuation ((is_term_eval_section t χ).derivative.eval θ) = 1
def exists_unique_power_series_lift (t : ι → Ω) (u : ι → k) : MvPolynomial ι k →+* PowerSeries Ω :=
  (aeval fun i => PowerSeries.C (t i) + PowerSeries.C (algebraMap k Ω (u i)) * PowerSeries.X :
    MvPolynomial ι k →ₐ[k] PowerSeries Ω).toRingHom

variable {t : ι → Ω} {O : ValuationSubring Ω}

theorem aeval_mem_generated_ring (t : ι → Ω) (P : MvPolynomial ι k) : aeval t P ∈ weierstrass_invariants_and_torsion_mem k t := by
  rw [weierstrass_invariants_and_torsion_mem, Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩

theorem integral_over_invariant_ring {b : Ω} (hb : b ∈ weierstrass_invariants_and_torsion_mem k t) : IsIntegral (weierstrass_invariants_and_torsion_mem k t) b :=
  isIntegral_algebraMap (R := weierstrass_invariants_and_torsion_mem k t) (x := ⟨b, hb⟩)

theorem exists_section_of_polynomial {p : Polynomial (weierstrass_invariants_and_torsion_mem k t)} (hp : p.Monic) : ∃ χ : Polynomial (MvPolynomial ι k), χ.Monic ∧
    is_term_eval_section t χ = p.map (algebraMap (weierstrass_invariants_and_torsion_mem k t) Ω) := by
  let f : MvPolynomial ι k →+* weierstrass_invariants_and_torsion_mem k t :=
    (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict (weierstrass_invariants_and_torsion_mem k t) (aeval_mem_generated_ring t)
  have hf : Function.Surjective f := by
    rintro ⟨a, ha⟩
    rw [weierstrass_invariants_and_torsion_mem, Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    exact ⟨P, rfl⟩
  obtain ⟨χ, h2, -, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective f hf p)) hp
  refine ⟨χ, h3, ?_⟩
  rw [← h2, Polynomial.map_map]; rfl

theorem is_integral_of_section_root {χ : Polynomial (MvPolynomial ι k)} (hm : χ.Monic) {θ : Ω} (h : (is_term_eval_section t χ).eval θ = 0) :
    IsIntegral (weierstrass_invariants_and_torsion_mem k t) θ := by
  let f : MvPolynomial ι k →+* weierstrass_invariants_and_torsion_mem k t :=
    (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict (weierstrass_invariants_and_torsion_mem k t) (aeval_mem_generated_ring t)
  refine ⟨χ.map f, hm.map f, ?_⟩
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_eval_map]; exact h

theorem is_separable_of_le {E E' : IntermediateField k Ω} (h : E ≤ E') {a : Ω} (ha : IsSeparable E a) : IsSeparable E' a := by
  letI := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ha.tower_top E'

theorem algebraic_of_intermediate_field_le {E E' : IntermediateField k Ω} (h : E ≤ E') (ha : Algebra.IsAlgebraic E Ω) :
    Algebra.IsAlgebraic E' Ω := by
  letI := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := E) E'

theorem mem_derivative_block (t : ι → Ω) (i : ι) : t i ∈ fderiv_block_component k t := subset_adjoin _ _ ⟨i, rfl⟩

theorem mem_of_separable_fixed [IsAlgClosed Ω] (E : IntermediateField k Ω) (hE : Algebra.IsAlgebraic E Ω) {a : Ω}
    (hs : IsSeparable E a) (h : ∀ τ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, τ x = x) → τ a = a) : a ∈ E := by
  have hi := hs.isIntegral
  have h1 : ((minpoly E a).map (algebraMap E Ω)).roots ≤ {a} := by
    rw [Multiset.le_iff_subset (Polynomial.nodup_roots (Polynomial.Separable.map hs))]
    intro b hb
    have := (Polynomial.mem_roots'.1 hb).2
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at this
    obtain ⟨τ, h1, h2⟩ := exists_automorphism_of_minpoly_root E hE this
    rw [← h2, h τ h1]; simp
  have h2 := Multiset.card_le_card h1
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map, Multiset.card_singleton] at h2
  obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.1 (le_antisymm h2 (minpoly.natDegree_pos hi))
  rw [← hx]; exact x.2

theorem mapped_minpoly_identity (hn : IsIntegrallyClosed (weierstrass_invariants_and_torsion_mem k t)) {a : Ω} (ha : IsIntegral (weierstrass_invariants_and_torsion_mem k t) a) :
    ∃ χ : Polynomial (MvPolynomial ι k), χ.Monic ∧ is_term_eval_section t χ = (minpoly (fderiv_block_component k t) a).map (algebraMap (fderiv_block_component k t) Ω) := by
  open scoped algebraAdjoinAdjoin in
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (R := weierstrass_invariants_and_torsion_mem k t) (fderiv_block_component k t) ha
  obtain ⟨χ, h2, h3⟩ := exists_section_of_polynomial (minpoly.monic ha)
  refine ⟨χ, h2, ?_⟩
  rw [h3, h1, Polynomial.map_map]; rfl


theorem mem_of_fixed_generators [IsAlgClosed Ω] (ht : Algebra.IsAlgebraic (fderiv_block_component k t) Ω) (hn : IsIntegrallyClosed (weierstrass_invariants_and_torsion_mem k t)) {θ : Ω}
    (hθ : IsIntegral (weierstrass_invariants_and_torsion_mem k t) θ) (hs : IsSeparable (fderiv_block_component k t) θ)
    (h : ∀ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → τ θ ≠ θ → O.valuation (τ θ - θ) = 1) : Isn_100 k O t θ := by
  classical
  obtain ⟨χ, h1, h2⟩ := mapped_minpoly_identity hn hθ
  have hm : ((minpoly (fderiv_block_component k t) θ).map (algebraMap (fderiv_block_component k t) Ω)).Monic := (minpoly.monic hs.isIntegral).map _
  have h0 : ((minpoly (fderiv_block_component k t) θ).map (algebraMap (fderiv_block_component k t) Ω)).eval θ = 0 := by
    rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
  refine ⟨χ, h1, h2 ▸ h0, ?_⟩
  rw [h2, (IsAlgClosed.splits _).eval_root_derivative hm ((Polynomial.mem_roots hm.ne_zero).2 h0), map_multiset_prod,
    Multiset.map_map]
  refine Multiset.prod_eq_one fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hb1, hb2⟩ := (Polynomial.nodup_roots (Polynomial.Separable.map hs)).mem_erase_iff.1 hb
  have := (Polynomial.mem_roots'.1 hb2).2
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at this
  obtain ⟨τ, h3, rfl⟩ := exists_automorphism_of_minpoly_root _ ht this
  show O.valuation (θ - τ θ) = 1
  rw [Valuation.map_sub_swap]
  exact h τ (fun i => h3 _ (mem_derivative_block t i)) hb1


theorem integrally_closed_of_relative_closure (R : Subalgebra k Ω) (L : IntermediateField k Ω) (h : ∀ x ∈ R, x ∈ L)
    (h' : ∀ x ∈ L, IsIntegral R x → x ∈ R) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  let φ : FractionRing R →ₐ[R] Ω := IsFractionRing.liftAlgHom (g := Algebra.ofId R Ω) Subtype.val_injective
  have h1 : φ x ∈ L := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    rw [map_div₀, φ.commutes, φ.commutes]
    exact div_mem (h _ a.2) (h _ b.2)
  refine ⟨⟨φ x, h' _ h1 (hx.map φ)⟩, φ.toRingHom.injective ?_⟩
  exact φ.commutes _

theorem exists_polynomial_of_sized [IsAlgClosed Ω] [Infinite k] (ht : Algebra.IsAlgebraic (fderiv_block_component k t) Ω)
    (hn : IsIntegrallyClosed (weierstrass_invariants_and_torsion_mem k t)) (hO : Over k O) (h_mem_1748 : ∀ i, t i ∈ O) {a : Ω} (ha : IsIntegral (weierstrass_invariants_and_torsion_mem k t) a)
    (hs : IsSeparable (fderiv_block_component k t) a) (h : ∀ τ ∈ valuation_congruence_of_fixed_coordinates k O t, τ a = a) : ∃ θ, IsSeparable (fderiv_block_component k t) θ ∧ Isn_100 k O t θ ∧
      Isn_100 k O t (θ + a) ∧ a ∈ fderiv_block_component k t ⊔ k⟮θ⟯ := by
  classical
  let t' : Option ι → Ω := fun o => o.elim a t
  let R : Subalgebra k Ω := (fderiv_block_component k t').toSubalgebra ⊓ (integralClosure (weierstrass_invariants_and_torsion_mem k t) Ω).restrictScalars k
  have hR : ∀ {x}, x ∈ R ↔ x ∈ fderiv_block_component k t' ∧ IsIntegral (weierstrass_invariants_and_torsion_mem k t) x := Iff.rfl
  have h_loc_5131 : IsIntegrallyClosed R := integrally_closed_of_relative_closure R (fderiv_block_component k t') (fun x hx => hx.1) fun x hx hi => hR.2 ⟨hx, by
    refine integral_over_generated_ring (y := fun r : R => (r : Ω)) (fun r => r.2.2) ?_
    have : weierstrass_invariants_and_torsion_mem k (fun r : R => (r : Ω)) = R := (congrArg (Algebra.adjoin k) Subtype.range_coe).trans (Algebra.adjoin_eq R)
    rw [this]; exact hi⟩
  have h_mem_925 : a ∈ R := hR.2 ⟨mem_derivative_block t' none, ha⟩
  have agree : ∀ τ τ' : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → (∀ i, τ' (t i) = t i) → τ a = τ' a → ∀ b ∈ R, τ b = τ' b := by
    intro τ τ' h1 h2 h3 b hb
    have := fixed_of_mem_generated_field (t := t') (τ := τ.trans τ'.symm) (by
      rintro (_ | i)
      · exact τ'.symm_apply_eq.2 h3
      · exact τ'.symm_apply_eq.2 ((h1 i).trans (h2 i).symm)) hb.1
    exact τ'.symm_apply_eq.1 this
  let I := {a' : Ω | a' ≠ a ∧ ∃ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) ∧ τ a = a'}
  have hI : I.Finite := by
    refine ((minpoly (fderiv_block_component k t) a).rootSet_finite Ω).subset ?_
    rintro _ ⟨-, τ, h1, rfl⟩
    let τ' : Ω →ₐ[fderiv_block_component k t] Ω := { (τ : Ω →+* Ω) with commutes' := fun x => fixed_of_mem_generated_field h1 x.2 }
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hs.isIntegral, ?_⟩
    rw [show τ a = τ' a from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  haveI := hI.to_subtype
  let W : I → Submodule k R := fun a' =>
    { carrier := {b | ∀ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → τ a = a' → O.valuation (τ b - b) < 1}
      zero_mem' := fun τ _ _ => by simp
      add_mem' := fun {b c} hb hc τ h1 h2 => by
        have : τ ((b + c : R) : Ω) - (b + c : R) = (τ b - b) + (τ c - c) := by push_cast; rw [map_add]; ring
        rw [this]; exact O.valuation.map_add_lt (hb τ h1 h2) (hc τ h1 h2)
      smul_mem' := fun c b hb τ h1 h2 => by
        have : τ ((c • b : R) : Ω) - (c • b : R) = (τ b - b) * algebraMap k Ω c := by
          rw [Subalgebra.coe_smul, map_smul, Algebra.smul_def, Algebra.smul_def]; ring
        rw [this, map_mul]
        exact mul_lt_one_of_lt_of_le (hb τ h1 h2) ((O.valuation_le_one_iff _).2 (hO c)) }
  have hW : ∀ a', W a' ≠ ⊤ := by
    rintro ⟨_, h0, τ, h1, rfl⟩ htop
    obtain ⟨τ', h2, h3⟩ := valuation_comparison_of_integrally_closed ht hO h_mem_1748 R h_loc_5131
      (fun i => hR.2 ⟨mem_derivative_block t' (some i), integral_over_invariant_ring (Algebra.subset_adjoin ⟨i, rfl⟩)⟩) (fun b hb => hb.2) τ h1
      (fun b hb => (Submodule.eq_top_iff'.1 htop ⟨b, hb⟩) τ h1 rfl)
    exact h0 ((h3 a h_mem_925).symm.trans (h τ' h2))
  have good : ∀ b : R, (∀ a', b ∉ W a') → ∀ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → τ a ≠ a →
      O.valuation (τ b - b) = 1 := by
    intro b hb τ h1 h2
    refine le_antisymm ((O.valuation_le_one_iff _).2 (sub_mem (mem_valuation_subring_of_integral hO h_mem_1748 (integral_adjoin_map h1 b.2.2))
      (mem_valuation_subring_of_integral hO h_mem_1748 b.2.2))) (not_lt.1 fun hlt => hb ⟨τ a, h2, τ, h1, rfl⟩ fun τ' h3 h4 => ?_)
    rwa [agree τ' τ h3 h1 h4 b b.2]
  have hsep : ∀ b : R, IsSeparable (fderiv_block_component k t) (b : Ω) := fun b => by
    have : fderiv_block_component k t' ≤ (separableClosure (fderiv_block_component k t) Ω).restrictScalars k := adjoin_le_iff.2 (by
      rintro _ ⟨_ | i, rfl⟩
      · exact hs
      · exact (separableClosure (fderiv_block_component k t) Ω).algebraMap_mem ⟨_, mem_derivative_block t i⟩)
    exact this b.2.1
  have simple : ∀ b : R, (∀ a', b ∉ W a') → Isn_100 k O t b := fun b hb =>
    mem_of_fixed_generators ht hn b.2.2 (hsep b) fun τ h1 h2 => good b hb τ h1 fun h3 =>
      h2 (agree τ 1 h1 (fun _ => rfl) h3 b b.2)
  obtain ⟨θ, hθ⟩ : ∃ θ : R, ∀ a', θ ∉ W a' := by
    by_contra hc
    push Not at hc
    obtain ⟨a', h'⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := W)
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hc x))
    exact hW a' h'
  have hfin : (insert 0 (⋃ a', {c : k | c • θ + ⟨a, h_mem_925⟩ ∈ W a'})).Finite := by
    refine (Set.finite_iUnion fun a' => Set.Subsingleton.finite fun c hc c' hc' => ?_).insert 0
    by_contra eva_108
    have := (W a').sub_mem (x := c • θ + ⟨a, h_mem_925⟩) (y := c' • θ + ⟨a, h_mem_925⟩) hc hc'
    rw [add_sub_add_right_eq_sub, ← sub_smul, (W a').smul_mem_iff (sub_ne_zero.2 eva_108)] at this
    exact hθ a' this
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists] at hc
  have h_loc_10794 : ∀ a', c • θ ∉ W a' := fun a' hh => hθ a' (((W a').smul_mem_iff hc.1).1 hh)
  refine ⟨(c • θ : R), hsep _, simple _ h_loc_10794, simple _ hc.2, ?_⟩
  refine mem_of_separable_fixed _ (algebraic_of_intermediate_field_le le_sup_left ht) (is_separable_of_le le_sup_left hs) fun τ hτ => ?_
  by_contra eva_108
  have := good _ h_loc_10794 τ (fun i => hτ _ ((le_sup_left : fderiv_block_component k t ≤ _) (mem_derivative_block t i))) eva_108
  rw [hτ _ ((le_sup_right : k⟮((c • θ : R) : Ω)⟯ ≤ _) (mem_adjoin_simple_self k _))] at this
  simp at this


theorem integral_separable_element [IsAlgClosed Ω] [Infinite k] (ht : Algebra.IsAlgebraic (fderiv_block_component k t) Ω)
    (hn : IsIntegrallyClosed (weierstrass_invariants_and_torsion_mem k t)) (hO : Over k O) (h_mem_1748 : ∀ i, t i ∈ O) {a : Ω} (ha : IsIntegral (weierstrass_invariants_and_torsion_mem k t) a)
    (hs : IsSeparable (fderiv_block_component k t) a) (h : ∀ τ ∈ valuation_congruence_of_fixed_coordinates k O t, τ a = a) (v : Place_1 k (fderiv_block_component k t))
    (wed_100 : O.comap (algebraMap (fderiv_block_component k t) Ω) = place_valuation_subring v) (h1 : O.valuation a < 1) :
    O.valuation a ≤ O.valuation (v.eventually_norm_sub_fderiv_le_second_variable : Ω) := by
  obtain ⟨θ, -, ⟨χ, h2, h3, h4⟩, -, h5⟩ := exists_polynomial_of_sized ht hn hO h_mem_1748 ha hs h
  obtain ⟨b, hb, hab⟩ := monic_root_valuation_control O (fderiv_block_component k t) v wed_100 (is_term_eval_section t χ) (h2.map _) (fun i => by
    rw [is_term_eval_section, Polynomial.coeff_map]
    exact ⟨algebra_adjoin_le_adjoin _ _ (aeval_mem_generated_ring t _), mem_valuation_subring_of_integral hO h_mem_1748 (integral_aeval_of_invariants t _)⟩) h3 h4 a h5
  rw [hab] at h1 ⊢
  have e := v.val.isEquiv_valuation_valuationSubring
  have abv_100 := comap_valuation_lt_one_iff_map_lt_one_1 (algebraMap (fderiv_block_component k t) Ω) O ⟨b, hb⟩
  have h7 := residue_finrank_bound_of_degree (algebraMap (fderiv_block_component k t) Ω) O ⟨b, hb⟩ v.eventually_norm_sub_fderiv_le_second_variable
  rw [wed_100] at abv_100 h7
  refine h7.1 ((e _ _).1 ?_)
  rw [v.valuation_gap_value]
  exact v.order_sub_const_iff.2 (e.lt_one_iff_lt_one.2 (abv_100.2 h1))


theorem place_of_relfinrank_ne_zero (hO : Over k O) (E E' M : IntermediateField k Ω) (h : E ≤ E') (h' : E' ≤ M)
    (hG : IsGalois E (extendScalars (h.trans h'))) (hp : ((E.relfinrank M : ℕ) : k) ≠ 0) (v : Place_1 k E)
    (wed_100 : O.comap (algebraMap E Ω) = place_valuation_subring v) (τ : Ω ≃ₐ[k] Ω) (hE : ∀ a ∈ E, τ a = a)
    (hτ : ∀ b ∈ O, O.valuation (τ b - b) < 1)
    (com_102 : ∀ a ∈ E', ∃ (r : ℕ) (b : Ω), τ b = b ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b) :
    ∀ a ∈ E', τ a = a := by
  set N := E.relfinrank M with hN
  have lie_103 : N ≠ 0 := fun h0 => hp (by rw [h0]; simp)
  have h_loc_20061 : O.valuation ((N : Ω)⁻¹) ≤ 1 := by
    rw [O.valuation_le_one_iff, ← map_natCast (algebraMap k Ω), ← map_inv₀]; exact hO _
  have h_loc_17695 : (N : Ω) ≠ 0 := by rw [← map_natCast (algebraMap k Ω)]; exact (map_ne_zero _).2 hp
  have hfr : Module.finrank E (extendScalars (h.trans h')) = N := (relfinrank_eq_finrank_of_le _).symm
  haveI : FiniteDimensional E (extendScalars (h.trans h')) := Module.finite_of_finrank_pos (by omega)
  let h_loc_4744 : Ω ≃ₐ[E] Ω := { (τ : Ω ≃+* Ω) with commutes' := fun x => hE x x.2 }
  let ρ := h_loc_4744.restrictNormal (extendScalars (h.trans h'))
  have hρ : ∀ (i : ℕ) (b : extendScalars (h.trans h')), (((ρ ^ i) b : extendScalars (h.trans h')) : Ω) = (τ ^ i) b := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← ih]
      exact h_loc_4744.restrictNormal_commutes (extendScalars (h.trans h')) ((ρ ^ i) b)
  have hM : ∀ (i : ℕ), ∀ b ∈ M, (τ ^ i) b ∈ M := fun i b hb => by
    rw [← hρ i ⟨b, hb⟩]; exact ((ρ ^ i) ⟨b, hb⟩).2
  have hper : ∀ b ∈ M, (τ ^ N) b = b := fun b hb => by
    rw [← hρ N ⟨b, hb⟩, ← hfr, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']; rfl
  have hfix : ∀ b, τ b = b → ∀ i : ℕ, (τ ^ i) b = b := fun b hb i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hb, ih]
  have hτi : ∀ b ∈ O, ∀ i : ℕ, O.valuation ((τ ^ i) b - b) < 1 := fun b hb i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : (τ ^ i) b ∈ O := by
        have := add_mem ((O.valuation_le_one_iff _).1 ih.le) hb
        rwa [sub_add_cancel] at this
      have : (τ ^ (i + 1)) b - b = (τ ((τ ^ i) b) - (τ ^ i) b) + ((τ ^ i) b - b) := by
        rw [pow_succ', AlgEquiv.mul_apply]; ring
      rw [this]; exact O.valuation.map_add_lt (hτ _ h1) ih
  let TorsionActionCompatibility : Ω → Ω := fun a => (N : Ω)⁻¹ * ∑ i ∈ Finset.range N, (τ ^ i) a
  have hAv : ∀ a ∈ M, τ (TorsionActionCompatibility a) = TorsionActionCompatibility a := fun a ha => by
    have h1 := Finset.sum_range_succ' (fun i => (τ ^ i) a) N
    rw [Finset.sum_range_succ, hper a ha, pow_zero, AlgEquiv.one_apply, add_left_inj] at h1
    simp only [TorsionActionCompatibility]
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    conv_rhs => rw [h1]
    simp only [pow_succ', AlgEquiv.mul_apply]
  haveI : ExpChar Ω (ringExpChar k) := expChar_of_injective_algebraMap (algebraMap k Ω).injective _
  have key : ∀ (a b : Ω) (r : ℕ), τ b = b → O.valuation a ^ ringExpChar k ^ r = O.valuation b →
      O.valuation a = O.valuation (TorsionActionCompatibility a) := by
    intro a b r hb hab
    by_cases ha : a = 0
    · simp [ha, TorsionActionCompatibility]
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h0 => by
      rw [h0, map_zero, ← map_pow, Valuation.zero_iff] at hab
      exact pow_ne_zero _ ha hab
    have hw : O.valuation (a ^ ringExpChar k ^ r / b) = 1 := by
      rw [map_div₀, map_pow, hab, div_self ((Valuation.ne_zero_iff _).2 analytic_polynomial_condition_of_special_linear)]
    have h1 : ∀ i : ℕ, O.valuation ((τ ^ i) a / a - 1) < 1 := fun i => by
      have h2 := hτi _ ((O.valuation_le_one_iff _).1 hw.le) i
      have h3 : (τ ^ i) (a ^ ringExpChar k ^ r / b) - a ^ ringExpChar k ^ r / b =
          ((τ ^ i) a / a - 1) ^ ringExpChar k ^ r * (a ^ ringExpChar k ^ r / b) := by
        rw [sub_pow_expChar_pow, map_div₀, map_pow, hfix b hb, div_pow, one_pow]
        field_simp
      rw [h3, map_mul, hw, mul_one, map_pow] at h2
      exact not_le.1 fun hle => not_le.2 h2 (one_le_pow₀ hle)
    have h4 : TorsionActionCompatibility a = a * (1 + (∑ i ∈ Finset.range N, ((τ ^ i) a / a - 1)) * (N : Ω)⁻¹) := by
      simp only [TorsionActionCompatibility]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      ring
    rw [h4, map_mul, O.valuation.map_one_add_of_lt, mul_one]
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le (O.valuation.map_sum_lt one_ne_zero fun i _ => h1 i) h_loc_20061
  let E₁ : IntermediateField k Ω := M ⊓ fixedField (Subgroup.zpowers τ)
  have h_loc_9427 : ∀ {x}, x ∈ E₁ ↔ x ∈ M ∧ τ x = x := fun {x} => by
    refine and_congr Iff.rfl ((mem_fixedField_iff _ x).trans ⟨fun H => H τ (Subgroup.mem_zpowers τ), fun H f hf => ?_⟩)
    exact (Subgroup.zpowers_le (H := MulAction.stabilizer (Ω ≃ₐ[k] Ω) x)).2 H hf
  have h_mem_2202 : ∀ a ∈ M, TorsionActionCompatibility a ∈ E₁ := fun a ha =>
    h_loc_9427.2 ⟨mul_mem (inv_mem (_root_.natCast_mem M N)) (sum_mem fun i _ => hM i a ha), hAv a ha⟩
  have hle : E ≤ E₁ := fun x hx => h_loc_9427.2 ⟨h' (h hx), hE x hx⟩
  have hab := @galois_intermediate_degree_comparison k Ω _ _ _ O hO E E₁ E' M hle h inf_le_left h' hG hp v wed_100 (fun a ha => by
    obtain ⟨r, b, h1, h2⟩ := com_102 a ha
    exact ⟨TorsionActionCompatibility a, h_mem_2202 a (h' ha), key a b r h1 h2⟩)
  intro a ha
  obtain ⟨b, hb, h1⟩ := hab (a - TorsionActionCompatibility a)
    (sub_mem ((le_sup_right : E' ≤ E₁ ⊔ E') ha) ((le_sup_left : E₁ ≤ E₁ ⊔ E') (h_mem_2202 a (h' ha))))
  have h2 := key (a - TorsionActionCompatibility a) b 0 (h_loc_9427.1 hb).2 (by simpa using h1)
  have h3 : TorsionActionCompatibility (a - TorsionActionCompatibility a) = 0 := by
    have := hfix _ (hAv a (h' ha))
    show (N : Ω)⁻¹ * ∑ i ∈ Finset.range N, (τ ^ i) (a - TorsionActionCompatibility a) = 0
    simp only [map_sub, this]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ h_loc_17695, one_mul]
    exact sub_self _
  rw [h3, map_zero, Valuation.zero_iff, sub_eq_zero] at h2
  rw [h2]; exact hAv a (h' ha)


theorem constant_coeff_series_lift (t : ι → Ω) (u : ι → k) : (PowerSeries.constantCoeff (R := Ω)).comp (exists_unique_power_series_lift t u) =
    (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  · simp [exists_unique_power_series_lift, PowerSeries.algebraMap_apply]
  · simp [exists_unique_power_series_lift]

theorem constant_coeff_eval_lift (t : ι → Ω) (u : ι → k) (χ : Polynomial (MvPolynomial ι k)) (x : PowerSeries Ω) :
    PowerSeries.constantCoeff ((χ.map (exists_unique_power_series_lift t u)).eval x) = (is_term_eval_section t χ).eval (PowerSeries.constantCoeff x) := by
  rw [is_term_eval_section, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, constant_coeff_series_lift]

theorem exists_lift_to_adic_complete {K L A : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] [CommRing A] (I : Ideal A)
    [IsAdicComplete I A] (φ : K →+* A) (f : L →+* A ⧸ I)
    (h : ∀ x, f (algebraMap K L x) = Ideal.Quotient.mk I (φ x)) :
    ∃ T : L →+* A, (∀ a, Ideal.Quotient.mk I (T a) = f a) ∧ ∀ x, T (algebraMap K L x) = φ x := by
  letI := φ.toAlgebra
  haveI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  obtain ⟨T, hT⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := K) (A := L) (I := I)
    { f with commutes' := h }
  exact ⟨T, fun a => DFunLike.congr_fun hT a, T.commutes⟩

theorem constant_coeff_of_separable (ht : AlgebraicIndependent k t) (u : ι → k) : ∃ T : Ω → PowerSeries Ω,
    (∀ a b, IsSeparable (fderiv_block_component k t) a → IsSeparable (fderiv_block_component k t) b → T (a - b) = T a - T b) ∧
    ∀ a, IsSeparable (fderiv_block_component k t) a → PowerSeries.constantCoeff (T a) = a ∧
      ∀ χ : Polynomial (MvPolynomial ι k), (is_term_eval_section t χ).eval a = 0 → (χ.map (exists_unique_power_series_lift t u)).eval (T a) = 0 := by
  classical
  open scoped algebraAdjoinAdjoin in
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : fderiv_block_component k t →+* PowerSeries Ω, (∀ x, PowerSeries.constantCoeff (φ x) = x) ∧
      ∀ P, φ ⟨aeval t P, algebra_adjoin_le_adjoin _ _ (aeval_mem_generated_ring t P)⟩ = exists_unique_power_series_lift t u P := by
    let g : weierstrass_invariants_and_torsion_mem k t →+* PowerSeries Ω := (exists_unique_power_series_lift t u).comp ht.aevalEquiv.symm.toRingEquiv.toRingHom
    have hg0 : ∀ P, g (ht.aevalEquiv P) = exists_unique_power_series_lift t u P := fun P => congrArg (exists_unique_power_series_lift t u) (ht.aevalEquiv.symm_apply_apply P)
    have hg : ∀ x, PowerSeries.constantCoeff (g x) = x := fun x => by
      obtain ⟨P, rfl⟩ := ht.aevalEquiv.surjective x
      rw [hg0]
      exact DFunLike.congr_fun (constant_coeff_series_lift t u) P
    have hu : ∀ x : nonZeroDivisors (weierstrass_invariants_and_torsion_mem k t), IsUnit (g x) := fun x => by
      rw [PowerSeries.isUnit_iff_constantCoeff, hg, isUnit_iff_ne_zero]
      exact fun h0 => nonZeroDivisors.ne_zero x.2 (Subtype.ext h0)
    refine ⟨IsLocalization.lift hu, fun x => ?_, fun P => ?_⟩
    · have : (PowerSeries.constantCoeff (R := Ω)).comp (IsLocalization.lift (S := fderiv_block_component k t) hu) = algebraMap _ Ω := by
        refine IsLocalization.ringHom_ext (nonZeroDivisors (weierstrass_invariants_and_torsion_mem k t)) (RingHom.ext fun x => ?_)
        rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.lift_eq, hg]; rfl
      exact DFunLike.congr_fun this x
    · rw [← hg0]
      exact IsLocalization.lift_eq (S := fderiv_block_component k t) hu (ht.aevalEquiv P)
  let L := separableClosure (fderiv_block_component k t) Ω
  have hq : ∀ x y : PowerSeries Ω, Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) x =
      Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) y ↔ PowerSeries.constantCoeff x = PowerSeries.constantCoeff y :=
    fun x y => by rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero]
  obtain ⟨T, h1, h2⟩ := exists_lift_to_adic_complete (K := fderiv_block_component k t) (L := L) (Ideal.span {(PowerSeries.X : PowerSeries Ω)}) φ
    ((Ideal.Quotient.mk _).comp ((PowerSeries.C (R := Ω)).comp (algebraMap L Ω))) fun x =>
      (hq _ _).2 (by rw [hφ]; exact PowerSeries.constantCoeff_C _)
  refine ⟨fun a => if h : a ∈ L then T ⟨a, h⟩ else 0, fun a b (ha : a ∈ L) (hb : b ∈ L) => ?_,
    fun a (ha : a ∈ L) => ⟨?_, fun χ hχ => ?_⟩⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (sub_mem ha hb)]
    exact map_sub T ⟨a, ha⟩ ⟨b, hb⟩
  · simp only [dif_pos ha]
    exact ((hq _ _).1 (h1 ⟨a, ha⟩)).trans (PowerSeries.constantCoeff_C _)
  · simp only [dif_pos ha]
    let g : MvPolynomial ι k →+* L := (algebraMap (fderiv_block_component k t) L).comp
      ((aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict (fderiv_block_component k t)
        fun P => algebra_adjoin_le_adjoin _ _ (aeval_mem_generated_ring t P))
    have h3 : T.comp g = exists_unique_power_series_lift t u := RingHom.ext fun P => (h2 _).trans (hφ' P)
    have h4 : χ.eval₂ g ⟨a, ha⟩ = 0 := by
      refine (algebraMap L Ω).injective ?_
      rw [Polynomial.hom_eval₂, map_zero, ← hχ, is_term_eval_section, Polynomial.eval_map]; rfl
    rw [Polynomial.eval_map, ← h3, ← Polynomial.hom_eval₂, h4, map_zero]

theorem power_series_root_unique (u : ι → k) {χ : Polynomial (MvPolynomial ι k)} {x x' : PowerSeries Ω}
    (hx : (χ.map (exists_unique_power_series_lift t u)).eval x = 0) (hx' : (χ.map (exists_unique_power_series_lift t u)).eval x' = 0)
    (h : PowerSeries.constantCoeff x = PowerSeries.constantCoeff x')
    (hd : (is_term_eval_section t χ).derivative.eval (PowerSeries.constantCoeff x) ≠ 0) : x = x' := by
  obtain ⟨z, hz⟩ := (χ.map (exists_unique_power_series_lift t u)).binomExpansion x (x' - x)
  rw [add_sub_cancel, hx, hx'] at hz
  have h1 : (x' - x) * ((χ.map (exists_unique_power_series_lift t u)).derivative.eval x + z * (x' - x)) = 0 := by rw [hz]; ring
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact (sub_eq_zero.1 h2).symm
  · have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_add, map_mul, map_sub, h, sub_self, mul_zero, add_zero, map_zero, Polynomial.derivative_map,
      constant_coeff_eval_lift] at h3
    rw [is_term_eval_section, Polynomial.derivative_map] at hd
    exact absurd h3 hd

theorem exists_compatible_residue_lift (hO : Over k O) (h_mem_1748 : ∀ i, t i ∈ O) (u : ι → k) : ∃ g : MvPolynomial ι k →+* PowerSeries O,
    ∀ (K : Type) [Field K] [Algebra k K] (π : O →+* K), (∀ c, π ⟨_, hO c⟩ = algebraMap k K c) →
      (PowerSeries.map π).comp g = exists_unique_power_series_lift (fun i => π ⟨_, h_mem_1748 i⟩) u := by
  refine ⟨eval₂Hom ((PowerSeries.C (R := O)).comp ((algebraMap k Ω).codRestrict O hO)) fun i =>
    PowerSeries.C ⟨_, h_mem_1748 i⟩ + PowerSeries.C ⟨_, hO (u i)⟩ * PowerSeries.X, fun K _ _ π hπ => ?_⟩
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  · simp only [exists_unique_power_series_lift, RingHom.comp_apply, eval₂Hom_C, PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      algHom_C, PowerSeries.algebraMap_apply, ← hπ]
    rfl
  · simp [exists_unique_power_series_lift, hπ]

theorem constant_coeff_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.map f x) = f (PowerSeries.constantCoeff x) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem eval_vanishing_transfer (hO : Over k O) (h_mem_1748 : ∀ i, t i ∈ O) (u : ι → k) {x : PowerSeries Ω} {θ : Ω} (hθ : Isn_100 k O t θ)
    (h0 : PowerSeries.constantCoeff x = θ)
    (hx : ∀ χ : Polynomial (MvPolynomial ι k), (is_term_eval_section t χ).eval θ = 0 → (χ.map (exists_unique_power_series_lift t u)).eval x = 0) (j : ℕ) :
    PowerSeries.coeff j x ∈ O := by
  obtain ⟨χ, h1, h2, h3⟩ := hθ
  have h_mem_1882 : θ ∈ O := mem_valuation_subring_of_integral hO h_mem_1748 (is_integral_of_section_root h1 h2)
  obtain ⟨g, hg⟩ := exists_compatible_residue_lift hO h_mem_1748 u
  have hg' : (PowerSeries.map O.subtype).comp g = exists_unique_power_series_lift t u := hg Ω O.subtype fun _ => rfl
  have exi_115 : ∀ (Q : Polynomial (MvPolynomial ι k)) (a : PowerSeries O),
      PowerSeries.map O.subtype ((Q.map g).eval a) = (Q.map (exists_unique_power_series_lift t u)).eval (PowerSeries.map O.subtype a) := fun Q a => by
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hg']
  have hcc : ∀ Q : Polynomial (MvPolynomial ι k),
      O.subtype (PowerSeries.constantCoeff ((Q.map g).eval (PowerSeries.C ⟨θ, h_mem_1882⟩))) = (is_term_eval_section t Q).eval θ := fun Q => by
    rw [← constant_coeff_map, exi_115, constant_coeff_eval_lift, PowerSeries.map_C, PowerSeries.constantCoeff_C]; rfl
  obtain ⟨a, ha, ha'⟩ := HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : PowerSeries O)}) (χ.map g)
    (h1.map g) (PowerSeries.C ⟨θ, h_mem_1882⟩) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      exact Subtype.ext ((hcc χ).trans h2)) (by
      refine IsUnit.map _ ?_
      rw [PowerSeries.isUnit_iff_constantCoeff, O.valuation_eq_one_iff, Polynomial.derivative_map]
      rw [is_term_eval_section, Polynomial.derivative_map] at h3
      exact (congrArg O.valuation (hcc _)).trans h3)
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero, PowerSeries.constantCoeff_C] at ha'
  have : x = PowerSeries.map O.subtype a := power_series_root_unique u (hx χ h2) (by rw [← exi_115, ha.eq_zero, map_zero])
    (by rw [constant_coeff_map, ha', h0]; rfl) (by
      rw [h0]; intro h; rw [h] at h3; simp at h3)
  rw [this, PowerSeries.coeff_map]
  exact (PowerSeries.coeff j a).2

theorem eq_zero_of_all_series_zero [Infinite k] {P : MvPolynomial ι k} (h : ∀ u, exists_unique_power_series_lift t u P = 0) : P = 0 := by
  refine MvPolynomial.map_injective _ (algebraMap k Ω).injective ?_
  refine MvPolynomial.funext_set (fun i => Set.range fun c : k => t i + algebraMap k Ω c)
    (fun i => Set.infinite_range_of_injective fun a b hab => (algebraMap k Ω).injective (add_left_cancel hab)) ?_
  intro x hx
  choose u hu using fun i => hx i (Set.mem_univ i)
  let g : MvPolynomial ι k →+* Polynomial Ω := eval₂Hom (Polynomial.C.comp (algebraMap k Ω)) fun i =>
    Polynomial.C (t i) + Polynomial.C (algebraMap k Ω (u i)) * Polynomial.X
  have h1 : Polynomial.coeToPowerSeries.ringHom.comp g = exists_unique_power_series_lift t u := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp [exists_unique_power_series_lift, g, PowerSeries.algebraMap_apply]
    · simp [exists_unique_power_series_lift, g]
  have h2 : (Polynomial.evalRingHom 1).comp g = (eval x).comp (MvPolynomial.map (algebraMap k Ω)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp [g]
    · simp [g, ← hu i]
  have h3 : g P = 0 := Polynomial.coe_eq_zero_iff.1 ((DFunLike.congr_fun h1 P).trans (h u))
  have h4 := DFunLike.congr_fun h2 P
  rw [RingHom.comp_apply, h3, map_zero] at h4
  rw [map_zero, map_zero]
  exact h4.symm

theorem exists_small_power_series [Infinite k] [Finite ι] (hO : Over k O) (h_mem_1748 : ∀ i, t i ∈ O) {δ : Ω}
    (hδ : IsIntegral (weierstrass_invariants_and_torsion_mem k t) δ) (h : ∀ u : ι → k, ∃ x : PowerSeries Ω, (∀ j, O.valuation (PowerSeries.coeff j x) < 1) ∧
      ∀ χ : Polynomial (MvPolynomial ι k), (is_term_eval_section t χ).eval δ = 0 → (χ.map (exists_unique_power_series_lift t u)).eval x = 0) : δ = 0 := by
  letI : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp ((algebraMap k Ω).codRestrict O hO)).toAlgebra
  have key : ∀ χ : Polynomial (MvPolynomial ι k), (is_term_eval_section t χ).eval δ = 0 → χ.coeff 0 = 0 := fun χ hχ => by
    refine eq_zero_of_all_series_zero (t := fun i => IsLocalRing.residue O ⟨_, h_mem_1748 i⟩) fun u => ?_
    obtain ⟨x, h1, h2⟩ := h u
    obtain ⟨g, hg⟩ := exists_compatible_residue_lift hO h_mem_1748 u
    have hg' : (PowerSeries.map O.subtype).comp g = exists_unique_power_series_lift t u := hg Ω O.subtype fun _ => rfl
    let a : PowerSeries O := PowerSeries.mk fun j => ⟨_, (O.valuation_le_one_iff _).1 (h1 j).le⟩
    have ha : PowerSeries.map O.subtype a = x := by ext j; simp [a]
    have ha' : PowerSeries.map (IsLocalRing.residue O) a = 0 := by
      ext j
      rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, PowerSeries.coeff_mk]
      exact h1 j
    have h3 : χ.eval₂ g a = 0 := by
      refine PowerSeries.map_injective O.subtype Subtype.val_injective ?_
      rw [Polynomial.hom_eval₂, hg', ha, map_zero, ← Polynomial.eval_map, h2 χ hχ]
    have h4 := congrArg (PowerSeries.map (IsLocalRing.residue O)) h3
    rwa [Polynomial.hom_eval₂, hg _ _ (fun _ => rfl), ha', map_zero, Polynomial.eval₂_at_zero] at h4
  by_contra h0
  obtain ⟨p, hp, hp'⟩ := hδ
  obtain ⟨χ, h1, h2⟩ := exists_section_of_polynomial hp
  obtain ⟨Q, h3, h4⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ h1.ne_zero 0
  rw [map_zero, sub_zero] at h3 h4
  refine h4 (Polynomial.X_dvd_iff.2 (key Q ?_))
  rw [← Polynomial.eval_map, ← h2, h3, is_term_eval_section, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hp'
  exact (mul_eq_zero.1 hp').resolve_left (pow_ne_zero _ h0)


section sys
variable [IsAlgClosed k] {S : BigradedVariableIdeal k} {y y' : S.ι → Ω} {D : Ideal S.R}

omit [IsAlgClosed k] in
theorem nat_cast_ne_zero_of_prime_condition {m : ℕ} (hm : m ≠ 0) (h : ∀ p : ℕ, p.Prime → (p : k) = 0 → ¬ p ∣ m) : (m : k) ≠ 0 := by
  intro h0
  have h1 := (ringChar.spec k m).1 h0
  rcases CharP.char_is_prime_or_zero k (ringChar k) with h2 | h2
  · exact h _ h2 ((ringChar.spec k _).2 dvd_rfl) h1
  · rw [h2] at h1; exact hm (Nat.eq_zero_of_zero_dvd h1)

omit [IsAlgClosed k] in
theorem is_separable_of_finrank_lt_char {E E' : IntermediateField k Ω} (h : E ≤ E') (h0 : 0 < E.relfinrank E')
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → E.relfinrank E' < p) {a : Ω} (ha : a ∈ E') : IsSeparable E a := by
  rw [relfinrank_eq_finrank_of_le h] at h0 hp
  haveI : FiniteDimensional E (extendScalars h) := Module.finite_of_finrank_pos h0
  refine IsSeparable.map (x := (⟨a, ha⟩ : extendScalars h)) (extendScalars h).val Subtype.val_injective ?_
  set x : extendScalars h := ⟨a, ha⟩
  have hi : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  have h1 := minpoly.natDegree_pos hi
  have h2 := Nat.le_of_dvd h0 (minpoly.degree_dvd hi)
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hi)).2 fun h3 => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
  have h4 := Polynomial.coeff_derivative (minpoly E x) m
  have h5 : (minpoly E x).coeff (m + 1) = 1 := by
    have := (minpoly.monic hi).coeff_natDegree
    rwa [hm] at this
  rw [h3, h5, Polynomial.coeff_zero, one_mul, ← Nat.cast_succ, ← map_natCast (algebraMap k E), eq_comm,
    map_eq_zero] at h4
  exact nat_cast_ne_zero_of_prime_condition (Nat.succ_ne_zero m) (fun p abv_100 h7 h_loc_9582 => by
    have := Nat.le_of_dvd (Nat.succ_pos m) h_loc_9582
    have := hp p abv_100 h7
    omega) h4

omit [IsAlgClosed k] in
theorem is_separable_trans {E E' : IntermediateField k Ω} (h : E ≤ E') (h1 : ∀ b ∈ E', IsSeparable E b) {a : Ω}
    (ha : IsSeparable E' a) : IsSeparable E a := by
  letI := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable E E' := ⟨fun b => IsSeparable.tower_bot (E := Ω) (h1 b b.2)⟩
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable E ha

omit [IsAlgClosed k] in
theorem integral_of_subalgebra_inclusion {a : Ω} (ha : IsIntegral (weierstrass_invariants_and_torsion_mem k t) a) : IsIntegral (fderiv_block_component k t) a := by
  open scoped algebraAdjoinAdjoin in
  exact ha.tower_top

omit [IsAlgClosed k] in
theorem derivative_block_le_conjugate_bound (y : S.ι → Ω) : fderiv_block_component k (S.field_range_le_of_ratios_generate y) ≤ S.exists_bounded_conjugate_fields y := adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)

theorem iterate_conjugate_bound_le (y : S.ι → Ω) (l : ℕ) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y) ≤ S.exists_bounded_conjugate_fields y :=
  adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact algebra_adjoin_le_adjoin _ _ (iterate_coordinates_mem_subfield y l i))

theorem iterated_field_degree_bound (h : S.power_series_evaluation_condition y) : 0 < (fderiv_block_component k (S.field_range_le_of_ratios_generate y)).relfinrank (S.exists_bounded_conjugate_fields y) := by
  rw [relfinrank_eq_finrank_of_le (derivative_block_le_conjugate_bound y), show extendScalars (derivative_block_le_conjugate_bound y) = _ from extendScalars_adjoin (derivative_block_le_conjugate_bound y)]
  haveI := finiteDimensional_adjoin (K := fderiv_block_component k (S.field_range_le_of_ratios_generate y)) (S := Set.range y)
    (by rintro _ ⟨j, rfl⟩; exact integral_of_subalgebra_inclusion (coordinate_is_integral h j))
  exact Module.finrank_pos

theorem relfinrank_and_pow_lt_char (hS : S.SublatticeShiftAndTailConditions) (h : S.GeneralPosition_1 y) {p : ℕ} (hp : p.Prime) (h0 : (p : k) = 0) :
    (fderiv_block_component k (S.field_range_le_of_ratios_generate y)).relfinrank (S.exists_bounded_conjugate_fields y) < p ∧ S.d ^ S.n < p := by
  have h1 : (fderiv_block_component k (S.field_range_le_of_ratios_generate y)).relfinrank (S.exists_bounded_conjugate_fields y) * S.d ^ S.n < p := hS p hp h0 Ω y h
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos (lt_of_lt_of_le two_pos S.two_le) _)) h1,
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (iterated_field_degree_bound (evaluation_of_general_position h))) h1⟩

theorem parity_system_evaluation_compatibility (hS : S.SublatticeShiftAndTailConditions) (h : S.GeneralPosition_1 y) : ∀ a ∈ S.exists_bounded_conjugate_fields y, IsSeparable (fderiv_block_component k (S.field_range_le_of_ratios_generate y)) a := by
  exact fun a ha => is_separable_of_finrank_lt_char (derivative_block_le_conjugate_bound y) (iterated_field_degree_bound (evaluation_of_general_position h)) (fun p h1 h2 => (relfinrank_and_pow_lt_char hS h h1 h2).1) ha

theorem is_separable_over_iterated_field (hS : S.SublatticeShiftAndTailConditions) (l : ℕ) : ∀ {y : S.ι → Ω}, S.GeneralPosition_1 y → ∀ a ∈ S.exists_bounded_conjugate_fields y,
    IsSeparable (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)) a := by
  induction l with
  | zero => intro y _ a ha; exact isSeparable_algebraMap (F := S.exists_bounded_conjugate_fields y) (K := Ω) ⟨a, ha⟩
  | succ l ih =>
    intro y h a ha
    refine is_separable_trans (iterate_conjugate_bound_le (S.cont_diff_at_complex_linear_apply y) l) (ih ((S.general_position_transform_iff (evaluation_of_general_position h)).2 h)) (is_separable_of_finrank_lt_char (iterate_conjugate_bound_le y 1) ?_ ?_ ha)
    · exact (S.relative_rank_eq_degree_pow h).symm ▸ pow_pos (lt_of_lt_of_le two_pos S.two_le) _
    · exact fun p h1 h2 => (S.relative_rank_eq_degree_pow h).symm ▸ (relfinrank_and_pow_lt_char hS h h1 h2).2

omit [IsAlgClosed k] in
theorem iterate_comp_embedding {K : Type} [Field K] [Algebra k K] (φ : K →ₐ[k] Ω) (l : ℕ) : ∀ w : S.ι → K,
    S.cont_diff_at_complex_linear_apply^[l] (φ ∘ w) = φ ∘ S.cont_diff_at_complex_linear_apply^[l] w := by
  induction l with
  | zero => intro w; rfl
  | succ l ih =>
    intro w
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    exact (comp_aeval_apply w φ (S.F i)).symm

omit [IsAlgClosed k] in
theorem evaluation_condition_comp_iff {K : Type} [Field K] [Algebra k K] (φ : K →ₐ[k] Ω) (w : S.ι → K) : S.power_series_evaluation_condition (φ ∘ w) ↔ S.power_series_evaluation_condition w := by
  refine forall_congr' fun P => forall_congr' fun _ => ?_
  show aeval (φ ∘ w) P = 0 ↔ aeval w P = 0
  rw [← map_eq_zero_iff φ φ.injective, comp_aeval_apply]; rfl

theorem iterate_equivariant_general_position [IsAlgClosed Ω] (hS : S.SublatticeShiftAndTailConditions) {K : Type} [Field K] [Algebra k K] (φ : K →ₐ[k] Ω)
    (ρ : K ≃ₐ[k] K) {p : ℕ} (hp : p.Prime) (h0 : (p : k) = 0) (hρ : ρ ^ p = 1) (l : ℕ) : ∀ w : S.ι → K,
    S.GeneralPosition_1 (φ ∘ w) → ρ ∘ S.cont_diff_at_complex_linear_apply^[l] w = S.cont_diff_at_complex_linear_apply^[l] w → ρ ∘ w = w := by
  induction l with
  | zero => exact fun w _ h => h
  | succ l ih =>
    intro w hw h
    have hg : S.GeneralPosition_1 (φ ∘ S.cont_diff_at_complex_linear_apply w) := iterate_comp_embedding φ 1 w ▸ (general_position_iterate_iff_2 (evaluation_of_general_position hw) 1).2 hw
    have h1 := ih (S.cont_diff_at_complex_linear_apply w) hg h
    by_contra eva_108
    haveI := Fact.mk hp
    let f : (S.ι → K) → S.ι → K := fun w => ρ ∘ w
    have hf : ∀ i : ℕ, f^[i] w = (ρ ^ i) ∘ w := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
    have hf' : ∀ i : ℕ, S.power_series_evaluation_condition (f^[i] w) ∧ S.cont_diff_at_complex_linear_apply (f^[i] w) = S.cont_diff_at_complex_linear_apply w := fun i => by
      induction i with
      | zero => exact ⟨(evaluation_condition_comp_iff φ w).1 (evaluation_of_general_position hw), rfl⟩
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨evaluation_condition_map ih.1 ρ, (iterate_comp_automorphism ρ _ 1).trans ((congrArg (ρ ∘ ·) ih.2).trans h1)⟩
    have h2 : Function.minimalPeriod f w = p :=
      Function.minimalPeriod_eq_prime (show f^[p] w = w by rw [hf, hρ]; rfl) eva_108
    have h3 := Set.ncard_le_ncard_of_injOn (s := Set.Iio p) (fun i => φ ∘ f^[i] w)
      (t := {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[1] y = φ ∘ S.cont_diff_at_complex_linear_apply w})
      (fun i _ => ⟨(evaluation_condition_comp_iff φ _).2 (hf' i).1, (iterate_comp_embedding φ 1 _).trans (congrArg (φ ∘ ·) (hf' i).2)⟩)
      (fun i hi j hj hij => Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := w) (h2 ▸ hi) (h2 ▸ hj)
        (funext fun a => φ.injective (congrFun hij a))) (S.exists_finite_field_parameters 1 _)
    rw [S.ncard_iterate_fiber hS 1 hg, one_mul, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range] at h3
    exact absurd (relfinrank_and_pow_lt_char hS hw hp h0).2 (not_lt.2 h3)

theorem exists_conjugate_field_extension [IsAlgClosed Ω] (hS : S.SublatticeShiftAndTailConditions) (l : ℕ) {z : S.ι → Ω} (hz : S.GeneralPosition_1 z) :
    ∃ (M : IntermediateField k Ω) (h : S.exists_bounded_conjugate_fields z ≤ M), IsGalois (S.exists_bounded_conjugate_fields z) (extendScalars h) ∧
      (((S.exists_bounded_conjugate_fields z).relfinrank M : ℕ) : k) ≠ 0 ∧ ∀ w, S.power_series_evaluation_condition w → S.cont_diff_at_complex_linear_apply^[l] w = z → S.exists_bounded_conjugate_fields w ≤ M := by
  let s : Set Ω := ⋃ w ∈ {w | S.power_series_evaluation_condition w ∧ S.cont_diff_at_complex_linear_apply^[l] w = z}, Set.range w
  have hs : ∀ {x}, x ∈ s ↔ ∃ w, (S.power_series_evaluation_condition w ∧ S.cont_diff_at_complex_linear_apply^[l] w = z) ∧ ∃ i, w i = x := fun {x} => by simp [s]
  haveI : Finite s := ((S.exists_finite_field_parameters l z).biUnion fun w _ => Set.finite_range w).to_subtype
  have hsep : ∀ x ∈ s, IsSeparable (S.exists_bounded_conjugate_fields z) x := fun x hx => by
    obtain ⟨w, ⟨h1, rfl⟩, i, rfl⟩ := hs.1 hx
    exact is_separable_over_iterated_field hS l ((general_position_iterate_iff_2 h1 l).1 hz) _ (mem_derivative_block w i)
  let M := adjoin (S.exists_bounded_conjugate_fields z) s
  have hle : S.exists_bounded_conjugate_fields z ≤ M.restrictScalars k := fun x hx => M.algebraMap_mem ⟨x, hx⟩
  have he : extendScalars hle = M := rfl
  haveI : FiniteDimensional (S.exists_bounded_conjugate_fields z) M := finiteDimensional_adjoin fun x hx => (hsep x hx).isIntegral
  haveI : Algebra.IsSeparable (S.exists_bounded_conjugate_fields z) M := (isSeparable_adjoin_iff_isSeparable _ _).2 hsep
  have lift : ∀ x ∈ s, ∃ (w : S.ι → M) (i : S.ι), (w i : Ω) = x ∧ S.GeneralPosition_1 (M.val.restrictScalars k ∘ w) ∧
      ∀ j, S.cont_diff_at_complex_linear_apply^[l] w j = algebraMap (S.exists_bounded_conjugate_fields z) M ⟨z j, mem_derivative_block z j⟩ := fun x hx => by
    obtain ⟨w, ⟨h1, h2⟩, i, rfl⟩ := hs.1 hx
    refine ⟨fun j => ⟨w j, subset_adjoin _ _ (hs.2 ⟨w, ⟨h1, h2⟩, j, rfl⟩)⟩, i, rfl,
      (general_position_iterate_iff_2 h1 l).1 (h2.symm ▸ hz), fun j => Subtype.ext ?_⟩
    exact (congrFun (iterate_comp_embedding (M.val.restrictScalars k) l _) j).symm.trans (congrFun h2 j)
  haveI : Normal (S.exists_bounded_conjugate_fields z) M := by
    have h1 : normalClosure (S.exists_bounded_conjugate_fields z) M Ω = M := by
      refine le_antisymm (normalClosure_le_iff.2 fun f => ?_) (le_normalClosure M)
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      refine adjoin_induction (S.exists_bounded_conjugate_fields z) (p := fun x hx => f ⟨x, hx⟩ ∈ M) ?_ ?_ ?_ ?_ ?_ hx
      · intro x hx
        obtain ⟨w, i, rfl, h1, h2⟩ := lift x hx
        refine subset_adjoin _ _ (hs.2 ⟨f.restrictScalars k ∘ w,
          ⟨(evaluation_condition_comp_iff _ w).2 ((evaluation_condition_comp_iff _ w).1 (evaluation_of_general_position h1)), ?_⟩, i, rfl⟩)
        rw [iterate_comp_embedding]
        funext j
        exact (congrArg f (h2 j)).trans (f.commutes _)
      · intro x
        exact (f.commutes x).symm ▸ M.algebraMap_mem x
      · intro x y hx hy h1 h2
        exact (map_add f ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem h1 h2
      · intro x hx h1
        exact (map_inv₀ f ⟨x, hx⟩).symm ▸ inv_mem h1
      · intro x y hx hy h1 h2
        exact (map_mul f ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ mul_mem h1 h2
    have h2 := (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := S.exists_bounded_conjugate_fields z) (K := M) (L := Ω)
      fun x => IsAlgClosed.splits _).normal
    rwa [h1] at h2
  haveI hG : IsGalois (S.exists_bounded_conjugate_fields z) M := {}
  refine ⟨M.restrictScalars k, hle, hG, ?_, fun w h1 h2 => adjoin_le_iff.2 ?_⟩
  · rw [relfinrank_eq_finrank_of_le hle, he]
    refine nat_cast_ne_zero_of_prime_condition Module.finrank_pos.ne' fun p hp h0 hd => ?_
    haveI := Fact.mk hp
    rw [← IsGalois.card_aut_eq_finrank] at hd
    obtain ⟨ρ, hρ⟩ := exists_prime_orderOf_dvd_card' p hd
    have h1 : (ρ.restrictScalars k) ^ p = 1 := by
      ext1 x
      have := DFunLike.congr_fun (pow_orderOf_eq_one ρ) x
      rw [hρ, AlgEquiv.coe_pow] at this
      rw [AlgEquiv.coe_pow]
      exact this
    have h2 : (ρ : M →ₐ[S.exists_bounded_conjugate_fields z] M) = AlgHom.id _ _ := adjoin_algHom_ext _ fun x hx => by
      obtain ⟨w, i, rfl, h3, h4⟩ := lift x hx
      exact congrFun (iterate_equivariant_general_position hS _ _ hp h0 h1 l w h3 (funext fun j => by
        rw [Function.comp_apply, h4]; exact ρ.commutes _)) i
    have h3 : ρ = 1 := AlgEquiv.ext fun x => DFunLike.congr_fun h2 x
    rw [h3, orderOf_one] at hρ
    exact hp.one_lt.ne hρ
  · rintro _ ⟨i, rfl⟩
    exact subset_adjoin (S.exists_bounded_conjugate_fields z) s (hs.2 ⟨w, ⟨h1, h2⟩, i, rfl⟩)

theorem separable_over_coordinate_field [IsAlgClosed Ω] (hS : S.SublatticeShiftAndTailConditions) (h : S.GeneralPosition_1 y) (h' : S.power_series_evaluation_condition y') {l : ℕ} (hl : S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y) :
    ∀ a ∈ S.exists_bounded_conjugate_fields y', IsSeparable (fderiv_block_component k (S.field_range_le_of_ratios_generate y)) a := by
  intro a ha
  have := is_separable_over_iterated_field hS l ((general_position_iterate_iff_2 h' l).1 (hl ▸ (general_position_iterate_iff_2 (evaluation_of_general_position h) l).2 h)) a ha
  rw [hl] at this
  exact is_separable_trans (derivative_block_le_conjugate_bound y) (parity_system_evaluation_compatibility hS h) (is_separable_of_le (iterate_conjugate_bound_le y l) this)

omit [IsAlgClosed k] in
theorem eval_section_aut {τ : Ω ≃ₐ[k] Ω} (h : ∀ i, τ (t i) = t i) (χ : Polynomial (MvPolynomial ι k)) (a : Ω) :
    (is_term_eval_section t χ).eval (τ a) = τ ((is_term_eval_section t χ).eval a) := by
  have : (τ : Ω →+* Ω).comp (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom =
      (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom :=
    RingHom.ext fun P => fixed_of_mem_generated_field h (algebra_adjoin_le_adjoin _ _ (aeval_mem_generated_ring t P))
  have h2 := Polynomial.hom_eval₂ χ (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom (τ : Ω →+* Ω) a
  rw [this] at h2
  rw [is_term_eval_section, Polynomial.eval_map, Polynomial.eval_map]
  exact h2.symm

omit [IsAlgClosed k] in
theorem eq_of_close_simple_roots (hO : Over k O) (h_mem_1748 : ∀ i, t i ∈ O) {χ : Polynomial (MvPolynomial ι k)} {a b : Ω} (ha : a ∈ O)
    (h1 : (is_term_eval_section t χ).eval a = 0) (h2 : (is_term_eval_section t χ).eval b = 0) (h3 : O.valuation (b - a) < 1)
    (h4 : ¬ O.valuation ((is_term_eval_section t χ.derivative).eval a) < 1) : b = a := by
  let g : MvPolynomial ι k →+* O := (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict O
    fun P => mem_valuation_subring_of_integral hO h_mem_1748 (integral_aeval_of_invariants t P)
  have hg : ∀ (Q : Polynomial (MvPolynomial ι k)) (x : O), O.subtype ((Q.map g).eval x) = (is_term_eval_section t Q).eval (x : Ω) :=
    fun Q x => by rw [is_term_eval_section, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]; rfl
  obtain ⟨z, hz⟩ := (χ.map g).binomExpansion ⟨a, ha⟩ ⟨b - a, (O.valuation_le_one_iff _).1 h3.le⟩
  have h5 := congrArg O.subtype hz
  rw [map_add, map_add, map_mul, map_mul, map_pow, Polynomial.derivative_map, hg, hg, hg] at h5
  have abv_100 : (is_term_eval_section t χ).eval (a + (b - a)) =
    (is_term_eval_section t χ).eval a + (is_term_eval_section t χ.derivative).eval a * (b - a) + (z : Ω) * (b - a) ^ 2 := h5
  rw [add_sub_cancel, h1, h2] at abv_100
  by_contra eva_108
  have h7 : (is_term_eval_section t χ.derivative).eval a = -((b - a) * z) :=
    mul_right_cancel₀ (sub_ne_zero.2 eva_108) (by linear_combination -abv_100)
  rw [h7, Valuation.map_neg, map_mul] at h4
  exact h4 (mul_lt_one_of_lt_of_le h3 (O.valuation_le_one z))

theorem coordinate_field_le_valuation_congruence (hS : S.SublatticeShiftAndTailConditions) : ∃ Δ ∉ S.I, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω)
    (O : ValuationSubring Ω) (D : Ideal S.R), S.power_series_evaluation_condition y → valuation_relation_condition O y D → Δ ∉ D → valuation_congruence_of_fixed_coordinates k O (S.field_range_le_of_ratios_generate y) ≤ valuation_congruence_of_fixed_coordinates k O y := by
  obtain ⟨K, _, _, z, hz, -⟩ := S.exists_witt_coefficients_of_support_bound
  choose χ h1 h2 using fun j => mapped_minpoly_identity (integrally_closed_of_algebraic_independent (algebraic_independent_of_general_position hz)) (coordinate_is_integral (evaluation_of_general_position hz) j)
  let ev : Polynomial (MvPolynomial (Fin S.n) k) → S.ι → S.R := fun Q j =>
    Q.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X j)
  have exi_115 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) Q j,
      aeval y (ev Q j) = (is_term_eval_section (S.field_range_le_of_ratios_generate y) Q).eval (y j) := fun Ω _ _ y Q j => by
    have := Polynomial.hom_eval₂ Q (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (aeval y : S.R →ₐ[k] Ω).toRingHom (X j)
    rw [is_term_eval_section, Polynomial.eval_map]
    refine this.trans ?_
    congr 1
    · exact RingHom.ext fun P => aeval_rename _ _ P
    · exact aeval_X y j
  have h3 : ∀ j, ev (χ j) j ∈ S.I := fun j => by
    rw [← hz]
    show aeval z _ = 0
    rw [exi_115, h2, Polynomial.eval_map_algebraMap, minpoly.aeval]
  haveI := S.prime
  refine ⟨∏ j, ev (χ j).derivative j, fun h => ?_, fun Ω _ _ y O D hy hc hD τ hτ => ⟨fun j => ?_, fun b hb =>
    hτ.2 b (integral_over_generated_ring (coordinate_is_integral hy) hb)⟩⟩
  · obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    rw [← hz] at hj
    have hj' : aeval z (ev (χ j).derivative j) = 0 := hj
    rw [exi_115, is_term_eval_section, ← Polynomial.derivative_map, ← is_term_eval_section, h2, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap] at hj'
    exact Polynomial.Separable.aeval_derivative_ne_zero (parity_system_evaluation_compatibility hS hz _ (mem_derivative_block z j)) (minpoly.aeval _ _) hj'
  · have h4 : (is_term_eval_section (S.field_range_le_of_ratios_generate y) (χ j)).eval (y j) = 0 := (exi_115 Ω y _ j).symm.trans (hy (h3 j))
    refine eq_of_close_simple_roots (t := S.field_range_le_of_ratios_generate y) hc.1 (fun i => hc.2.1 _) (hc.2.1 j) h4 (by rw [eval_section_aut hτ.1, h4, map_zero])
      (hτ.2 _ (coordinate_is_integral hy j)) fun h5 => hD ?_
    rw [← exi_115, ← hc.2.2] at h5
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) h5

theorem interpolant_valuation_compatibility [IsAlgClosed Ω] (hS : S.SublatticeShiftAndTailConditions) (h : S.GeneralPosition_1 y) (ha : Algebra.IsAlgebraic (S.exists_bounded_conjugate_fields y) Ω) (h' : S.power_series_evaluation_condition y') {l : ℕ}
    (hl : S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y) (hD : S.is_metric_interpolant D) (hc : valuation_relation_condition O y D)
    (com_102 : ∀ a ∈ S.exists_bounded_conjugate_fields y', ∃ (r : ℕ) (b : Ω), b ∈ S.exists_bounded_conjugate_fields y ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b) :
    ∀ τ ∈ valuation_congruence_of_fixed_coordinates k O y, τ ∘ y' = y' := by
  intro τ hτ
  have hg := (general_position_iterate_iff_2 (evaluation_of_general_position h) l).2 h
  obtain ⟨M, h1, h2, h3, h4⟩ := exists_conjugate_field_extension hS l hg
  obtain ⟨v, wed_100⟩ := exists_place_of_valuation_relation hg (iterate_preserves_interpolation hc hD l).2 (iterate_preserves_interpolation hc hD l).1
  funext j
  refine place_of_relfinrank_ne_zero hc.1 _ (S.exists_bounded_conjugate_fields y') M (hl ▸ iterate_conjugate_bound_le y' l) (h4 y' h' hl) h2 h3 v wed_100 τ
    (fun a ha => fixed_of_mem_generated_field hτ.1 (iterate_conjugate_bound_le y l ha)) (fun b hb => ?_) (fun a ha => ?_) _ (mem_derivative_block y' j)
  · obtain ⟨s, h5, abv_100, h7⟩ := exists_integral_unit_multiplier h hD hc hb (ha.isAlgebraic b)
    have h_loc_9582 := hτ.2 s abv_100
    have h_loc_102 : O.valuation (τ s) = 1 := by
      rw [← h5]; exact O.valuation.map_eq_of_sub_lt (h5 ▸ h_loc_9582)
    have : τ s * (τ b - b) = (τ (s * b) - s * b) - (τ s - s) * b := by rw [map_mul]; ring
    rw [← one_mul (O.valuation _), ← h_loc_102, ← map_mul, this, h_loc_102]
    refine O.valuation.map_sub_lt (hτ.2 _ h7) ?_
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le h_loc_9582 ((O.valuation_le_one_iff b).2 hb)
  · obtain ⟨r, b, h5, abv_100⟩ := com_102 a ha
    exact ⟨r, b, fixed_of_mem_generated_field hτ.1 h5, abv_100⟩

theorem valuation_criterion_of_integral_separable [IsAlgClosed Ω] (h : S.GeneralPosition_1 y) (halg : Algebra.IsAlgebraic (S.exists_bounded_conjugate_fields y) Ω) (hc : valuation_relation_condition O y D) {a : Ω}
    (ha : IsIntegral (weierstrass_invariants_and_torsion_mem k (S.field_range_le_of_ratios_generate y)) a) (hs : IsSeparable (fderiv_block_component k (S.field_range_le_of_ratios_generate y)) a)
    (H : ∀ (O' : ValuationSubring Ω) (D' : Ideal S.R), S.is_metric_interpolant D' → D' ≤ D → valuation_relation_condition O' y D' →
      ∀ τ ∈ valuation_congruence_of_fixed_coordinates k O' (S.field_range_le_of_ratios_generate y), τ a = a) : ∀ τ ∈ valuation_congruence_of_fixed_coordinates k O y, τ a = a := by
  intro τ hτ
  have h_loc_24378 : ∀ i, τ (S.field_range_le_of_ratios_generate y i) = S.field_range_le_of_ratios_generate y i := fun i => hτ.1 _
  have hn := integrally_closed_of_algebraic_independent (algebraic_independent_of_general_position h)
  have dependent_of_height_axioms := algebraic_over_coordinate_field (coordinate_is_integral (evaluation_of_general_position h)) halg
  let τ' : Ω →ₐ[fderiv_block_component k (S.field_range_le_of_ratios_generate y)] Ω := { (τ : Ω →+* Ω) with commutes' := fun x => fixed_of_mem_generated_field h_loc_24378 x.2 }
  have hs' : IsSeparable (fderiv_block_component k (S.field_range_le_of_ratios_generate y)) (τ a) := hs.map τ' τ.injective
  rw [← sub_eq_zero]
  refine exists_small_power_series (t := S.field_range_le_of_ratios_generate y) hc.1 (fun i => hc.2.1 _) ((integral_adjoin_map h_loc_24378 ha).sub ha) fun u => ?_
  obtain ⟨T, h1, h2⟩ := constant_coeff_of_separable (algebraic_independent_of_general_position h) u
  refine ⟨T (τ a - a), fun j => ?_, (h2 _ (Field.isSeparable_sub hs' hs)).2⟩
  obtain ⟨χ, -, hχ⟩ := mapped_minpoly_identity hn ha
  have h3 : (is_term_eval_section (S.field_range_le_of_ratios_generate y) χ).eval a = 0 := by rw [hχ, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have h4 : (is_term_eval_section (S.field_range_le_of_ratios_generate y) χ).eval (τ a) = 0 := by rw [eval_section_aut h_loc_24378, h3, map_zero]
  have h5 : T (τ a) = PowerSeries.map (τ : Ω →+* Ω) (T a) := by
    refine power_series_root_unique (t := S.field_range_le_of_ratios_generate y) u ((h2 _ hs').2 χ h4) ?_ ?_ ?_
    · have abv_100 : (PowerSeries.map (τ : Ω →+* Ω)).comp (exists_unique_power_series_lift (S.field_range_le_of_ratios_generate y) u) = exists_unique_power_series_lift (S.field_range_le_of_ratios_generate y) u := by
        refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
        · simp [exists_unique_power_series_lift, PowerSeries.algebraMap_apply]
        · simp [exists_unique_power_series_lift, h_loc_24378]
      rw [Polynomial.eval_map, ← abv_100, ← Polynomial.hom_eval₂, ← Polynomial.eval_map, (h2 _ hs).2 χ h3, map_zero]
    · rw [constant_coeff_map, (h2 _ hs).1, (h2 _ hs').1]; rfl
    · rw [(h2 _ hs').1, hχ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
      refine Polynomial.Separable.aeval_derivative_ne_zero hs ?_
      rwa [hχ, Polynomial.eval_map_algebraMap] at h4
  obtain ⟨s, abv_100, h7⟩ := exists_local_integral_of_valuation_mem h (prime_and_contains_annihilator_of_valuation hc).1 (halg.isAlgebraic (PowerSeries.coeff j (T a)))
    fun O' D' a1 a2 a3 => by
      obtain ⟨θ, evr_100, blm_100, def_100, -⟩ := exists_polynomial_of_sized dependent_of_height_axioms hn a3.1 (fun i => a3.2.1 _) ha hs (H O' D' a1 a2 a3)
      have par_102 := Field.isSeparable_add evr_100 hs
      rw [← add_sub_cancel_left θ a, h1 _ _ par_102 evr_100, map_sub]
      exact sub_mem (eval_vanishing_transfer a3.1 (fun i => a3.2.1 _) u def_100 (h2 _ par_102).1 (h2 _ par_102).2 j)
        (eval_vanishing_transfer a3.1 (fun i => a3.2.1 _) u blm_100 (h2 _ evr_100).1 (h2 _ evr_100).2 j)
  have h_loc_9582 := hτ.2 _ h7
  have h_loc_102 : O.valuation (aeval y s) = 1 := le_antisymm
    ((O.valuation_le_one_iff _).2 (mem_valuation_subring_of_integral hc.1 hc.2.1 (integral_aeval_of_invariants y s))) (not_lt.1 (mt (hc.2.2 s).2 abv_100))
  rw [map_mul, fixed_of_mem_generated_field hτ.1 (algebra_adjoin_le_adjoin _ _ (aeval_mem_generated_ring y s)), ← mul_sub, map_mul, h_loc_102, one_mul] at h_loc_9582
  rw [h1 _ _ hs' hs, h5, map_sub, PowerSeries.coeff_map]
  exact h_loc_9582

end sys

end
end ValuedFieldExtensions_6.rational_matrix_subspace_power_bounds

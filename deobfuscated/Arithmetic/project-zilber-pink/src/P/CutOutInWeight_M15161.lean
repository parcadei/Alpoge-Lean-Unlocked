import P.WittCoordinateLift_M30652
import P.ExistsValuationPreservingHom_M18574
import P.MemValuationSubringOfIsIntegral_M63615

set_option autoImplicit false

namespace finite_scale_index.valuation_polynomial_data_1.ValuationSubrings
open CompatibleLevelOperators finite_scale_index.dist_le_of_observable_family_close.T Polynomial

variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {w : ValuationSubring T.Ω}

theorem mem_top_specializations_iff {a : T.R} : a ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ ↔ ∃ b : Alg_100, b.1 ∈ V ∧ algebraMap Alg_100 T.R b = a :=
  exists_congr fun _ => and_congr_left' (and_iff_left trivial)

theorem relation_algebra_le : T.algebraic_relation_of_cofinite_specializations V ⊤ ≤ m.A V ⊤ :=
  fun _ h => Subring.subset_closure (.inl h)

theorem projective_filtration_family (i : m.κ) : m.z i ∈ m.A V ⊤ :=
  Subring.subset_closure (.inr ⟨i, rfl⟩)

theorem coefficient_ring_le_top (K : IntermediateField ℚ ℂ) : m.A V K ≤ m.A V ⊤ :=
  Subring.closure_mono (Set.union_subset_union_left _ fun _ ⟨b, h, e⟩ => ⟨b, ⟨h.1, trivial⟩, e⟩)

theorem mem_valuation_of_integral (hw : m.ValuationIntegralityCriterion V w) {g : T.R} (h : IsIntegral (m.A V ⊤) g) : T.ι g ∈ w :=
  mem_valuation_subring_of_is_integral_1 (h.algebraMap (B := T.Ω)) w fun a => (hw a).1

theorem integral_of_mem_subring {A : Subgroup T.G} {g : T.R} (h : g ∈ m.B V A) : IsIntegral (m.A V ⊤) g :=
  (Subring.closure_le (t := (integralClosure (m.A V ⊤) T.R).toSubring)).mpr (fun _ h => h.2) h

theorem submodule_bound_of_compatible_valuations {Ω : Type} [Field Ω] {w : ValuationSubring Ω} (a : w) : IsLocalRing.residue w a = 0 ↔ w.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (w.valuation_lt_one_iff a)

def CutOutInWeight_1 (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (f : T.R) : Ideal (m.A V ⊤) where
  carrier := {a | ∃ b, IsIntegral (m.A V ⊤) b ∧ ∀ w, m.ValuationIntegralityCriterion V w → (w.valuation (T.ι f) < 1 → w.valuation (T.ι b) < 1) ∧
    (¬ w.valuation (T.ι f) < 1 → w.valuation (T.ι (b - a.1)) < 1)}
  zero_mem' := ⟨0, isIntegral_zero, fun w _ => by simp⟩
  add_mem' := fun ⟨b, i, h⟩ ⟨b', i', h'⟩ => ⟨b + b', i.add i', fun w hw => by
    rw [Subring.coe_add, add_sub_add_comm, map_add T.ι, map_add T.ι]
    exact ⟨fun k => w.valuation.map_add_lt ((h w hw).1 k) ((h' w hw).1 k),
      fun k => w.valuation.map_add_lt ((h w hw).2 k) ((h' w hw).2 k)⟩⟩
  smul_mem' := fun c _ ⟨b, i, h⟩ => ⟨c * b, isIntegral_algebraMap.mul i, fun w hw => by
    have l := (w.valuation_le_one_iff _).mpr (hw c).1
    rw [smul_eq_mul, Subring.coe_mul, ← mul_sub, map_mul T.ι, map_mul T.ι, map_mul w.valuation, map_mul w.valuation]
    exact ⟨fun k => (mul_le_of_le_one_left' l).trans_lt ((h w hw).1 k), fun k => (mul_le_of_le_one_left' l).trans_lt ((h w hw).2 k)⟩⟩

theorem filtration_mem_radical {K π s p} (hG : m.Num_100 V K π s p) (hC : m.theta_family_condition V) {A : Subgroup T.G} (hE : m.SplitInvariantFrame V A) {f : T.R} (hf : f ∈ m.B V A)
    (i : m.κ) : (⟨_, projective_filtration_family i⟩ : m.A V ⊤) ∈ (CutOutInWeight_1 m V f).radical := by
  obtain ⟨l, hE⟩ := hE
  have image_mem_of_dual_frames : ∀ c, m.compare_compatible_matrix_images c ∈ m.A V ⊤ := fun c => prod_mem fun i _ => pow_mem (projective_filtration_family i) _
  have eval_det_mul_det_mem : ∀ I, m.z (I 0) * m.J I ∈ m.A V ⊤ := fun I => mul_mem (projective_filtration_family _) (coefficient_ring_le_top K (hG.gen.1 I))
  have := hG.linear_dependence_of_minpoly_degree_bound
  set M := (m.map_aeval_eq_zero_of_ker_le V ⊤).comap (Subring.inclusion relation_algebra_le)
  have : M.IsMaximal := Ideal.isMaximal_iff.mpr ⟨(Ideal.ne_top_iff_one _).mp (Ideal.comap_ne_top _ hG.linear_dependence_of_minpoly_degree_bound.ne_top),
    fun J a _ n blo_104 => by
      obtain ⟨b, bV, e⟩ := mem_top_specializations_iff.mp a.2
      have n' : ¬ V.valuation b.1 < 1 := fun h => n (Ideal.subset_span ⟨b, h, e.symm⟩)
      rw [← V.mem_nonunits_iff, V.mem_nonunits_iff_or, not_or, not_not] at n'
      have : (⟨_, mem_top_specializations_iff.mpr ⟨b⁻¹, n'.2, rfl⟩⟩ : T.algebraic_relation_of_cofinite_specializations V ⊤) * a = 1 := Subtype.ext (by
        rw [Subring.coe_mul, ← e, ← map_mul, inv_mul_cancel₀ fun h => n'.1 (congrArg Subtype.val h), map_one]; rfl)
      exact this ▸ J.mul_mem_left _ blo_104⟩
  let _ := Ideal.Quotient.field M
  have h1 : ∀ c ∈ m.χ, ∀ I, (⟨_, image_mem_of_dual_frames c⟩ * ⟨_, eval_det_mul_det_mem I⟩ : m.A V ⊤) ∈ (CutOutInWeight_1 m V f).radical := fun c hc I => by
    by_cases hs : (⟨_, image_mem_of_dual_frames c⟩ * ⟨_, eval_det_mul_det_mem I⟩ : m.A V ⊤) ∈ m.map_aeval_eq_zero_of_ker_le V ⊤
    · exact Ideal.le_radical ⟨0, isIntegral_zero, fun w hw => ⟨fun _ => by simp, fun _ => by
        rw [zero_sub, map_neg, Valuation.map_neg]; exact (hw _).2.mpr hs⟩⟩
    obtain ⟨N, b, H⟩ := localization_integral_relation (MvPolynomial.map (Ideal.Quotient.mk M)) (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)
      _ (Subring.inclusion l) ⟨_, image_mem_of_dual_frames c⟩ ⟨_, eval_det_mul_det_mem I⟩ (hG.exists_unique_adic_variable_lift ⊤ le_top c hc I _ relation_algebra_le (fun b => ⟨_, projective_filtration_family (I b)⟩) rfl fun _ => rfl)
      (hE c hc _ rfl).1 ⟨f, hf⟩
    refine ⟨N, b, integral_of_mem_subring b.2, fun w hw => ?_⟩
    let ψ : m.B V A →+* w := (T.ι.comp (m.B V A).subtype).codRestrict w.toSubring fun g => mem_valuation_of_integral hw (integral_of_mem_subring g.2)
    have k : ∀ a, ((IsLocalRing.residue w).comp ψ) (Subring.inclusion l a) = 0 ↔ a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ := fun a => (submodule_bound_of_compatible_valuations _).trans (hw a).2
    have := H _ ((IsLocalRing.residue w).comp ψ) (fun e => hs ((k _).mp e)) (fun q hq => (k _).mpr ?_)
      fun q hq => Ideal.span_le.mpr ?_ ((k _).mp hq)
    · refine ⟨fun h => (submodule_bound_of_compatible_valuations _).mp (this.1 ((submodule_bound_of_compatible_valuations _).mpr h)), fun h => ?_⟩
      have := sub_eq_zero.mpr (this.2 fun e => h ((submodule_bound_of_compatible_valuations _).mp e))
      rw [← map_pow, ← map_sub] at this
      exact (submodule_bound_of_compatible_valuations _).mp this
    · rw [← RingHom.mem_ker, MvPolynomial.ker_map, Ideal.mk_ker] at hq
      exact Ideal.map_le_iff_le_comap (K := (m.map_aeval_eq_zero_of_ker_le V ⊤).comap _).mpr
        (fun a ha => by rw [Ideal.mem_comap, Ideal.mem_comap, MvPolynomial.eval₂Hom_C]; exact ha) hq
    · rintro a ⟨b, hb, e⟩
      have coeff_add_2 : a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ := mem_top_specializations_iff.mpr ⟨b, (V.valuation_le_one_iff _).mp hb.le, e.symm⟩
      have := Ideal.mem_map_of_mem (MvPolynomial.eval₂Hom (Subring.inclusion relation_algebra_le) fun b => (⟨_, projective_filtration_family (I b)⟩ : m.A V ⊤))
        (show MvPolynomial.C ⟨_, coeff_add_2⟩ ∈ RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk M)) by
          rw [RingHom.mem_ker, MvPolynomial.map_C, (Ideal.Quotient.eq_zero_iff_mem (I := M) (a := ⟨_, coeff_add_2⟩)).mpr
            (show a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ from Ideal.subset_span ⟨b, hb, e⟩), map_zero])
      rwa [MvPolynomial.eval₂Hom_C] at this
  have h2 : ∀ c ∈ m.χ, (⟨_, image_mem_of_dual_frames c⟩ : m.A V ⊤) ∈ (CutOutInWeight_1 m V f).radical := fun c hc => by
    obtain ⟨N, a, e⟩ := hG.gen.2 c hc
    refine Ideal.mem_radical_of_pow_mem (m := N + 1) ?_
    convert sum_mem fun I (_ : I ∈ Finset.univ) => Ideal.mul_mem_left _ (Subring.inclusion (coefficient_ring_le_top K) (a I)) (h1 c hc I)
    ext
    simp [pow_succ', e, Finset.mul_sum, mul_left_comm]
  obtain ⟨N, a, e⟩ := hC i
  refine Ideal.mem_radical_of_pow_mem (m := N) ?_
  convert sum_mem fun c hc => Ideal.mul_mem_left _ (a c) (h2 c hc)
  ext
  simp [e]

variable (ev : ∀ f, (∀ x, T.ev x f = 0) → f = 0) {γ : T.R →ₐ[Alg_100] T.R[X]}
  (hγ : ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f)
include ev hγ

theorem action_eq_monomial {j : ℕ} {g : T.R} (h : T.ideal_tuple_condition j g) : γ g = monomial j g := by
  refine sub_eq_zero.mp (Polynomial.ext fun n => ev _ fun x => ?_)
  have := eq_zero_of_infinite_isRoot ((γ g - monomial j g).map (T.ev x : T.R →+* ℂ))
    ((Set.finite_singleton 0).infinite_compl.mono fun s hs => by
      have : eval₂ _ s _ = s ^ j * T.ev x g := (hγ g x (Units.mk0 s hs)).trans (h _ x)
      rw [Set.mem_setOf_eq, IsRoot, eval_map, eval₂_sub, this, eval₂_monomial, mul_comm]
      exact sub_self _)
  exact (coeff_map (T.ev x : T.R →+* ℂ) n).symm.trans (by rw [this]; rfl)

theorem eval_gamma_one (g : T.R) : (γ g).eval 1 = g :=
  sub_eq_zero.mp (ev _ fun x => by
    have := hγ g x 1
    rw [one_smul, Units.val_one, eval₂_at_one] at this
    rw [map_sub]; exact sub_eq_zero.mpr this)

attribute [local instance] Polynomial.algebra in
theorem is_integral_gamma_coeff {g : T.R} (h : IsIntegral (m.A V ⊤) g) (j : ℕ) : IsIntegral (m.A V ⊤) ((γ g).coeff j) := by
  obtain ⟨P, hP, h0⟩ := h
  have A : ∀ a ∈ m.A V ⊤, γ a ∈ (algebraMap (m.A V ⊤)[X] T.R[X]).range :=
    (Subring.closure_le (t := (RingHom.range _).comap (γ : T.R →+* T.R[X]))).mpr (by
      rintro a (h | ⟨i, rfl⟩)
      · obtain ⟨b, -, rfl⟩ := id h
        exact ⟨C ⟨_, relation_algebra_le h⟩, (map_C _).trans (γ.commutes b).symm⟩
      · exact ⟨monomial 1 ⟨_, projective_filtration_family i⟩, (map_monomial _).trans (action_eq_monomial ev hγ (m.map_zeta_ratio_inv_action i)).symm⟩)
  obtain ⟨Q, e, -, hQ⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (m.A V ⊤)[X] T.R[X])
    (p := P.map ((γ : T.R →+* T.R[X]).comp (algebraMap _ _)))
    ((lifts_iff_coeff_lifts _).mpr fun i => by rw [coeff_map]; exact A _ (P.coeff i).2) (hP.map _)
  exact isIntegral_iff_isIntegral_coeff.mp ⟨Q, hQ, by
    rw [← eval_map, e, eval_map]; exact (hom_eval₂ P _ (γ : T.R →+* T.R[X]) g).symm.trans (by rw [h0, map_zero])⟩ j

theorem valuation_gamma_coeff_lt_one (hw : m.ValuationIntegralityCriterion V w) {g : T.R} (h : IsIntegral (m.A V ⊤) g) (l : w.valuation (T.ι g) < 1) (j : ℕ) :
    w.valuation (T.ι ((γ g).coeff j)) < 1 := by
  set B := integralClosure (m.A V ⊤) T.R
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : B →+* w[X], ∀ b, (Γ b).map w.subtype = (γ b).map T.ι := by
    let e := RingEquiv.ofBijective (mapRingHom w.subtype).rangeRestrict
      ⟨fun a b h => map_injective _ Subtype.val_injective (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
    exact ⟨e.symm.toRingHom.comp (((mapRingHom T.ι).comp ((γ : T.R →+* T.R[X]).comp B.val.toRingHom)).codRestrict _ fun b =>
      (lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_, mem_valuation_of_integral hw (is_integral_gamma_coeff ev hγ b.2 i)⟩, (coeff_map _ _).symm⟩),
      fun b => congrArg Subtype.val (e.apply_symm_apply _)⟩
  have cf : ∀ b i, ((Γ b).coeff i : T.Ω) = T.ι ((γ b).coeff i) := fun b i =>
    (coeff_map w.subtype i).symm.trans (by rw [hΓ, coeff_map])
  set ψ := (mapRingHom (IsLocalRing.residue w)).comp Γ
  have k : ∀ b : B, b ∈ RingHom.ker ((evalRingHom 1).comp ψ) ↔ w.valuation (T.ι b) < 1 := fun b => by
    have : w.subtype ((Γ b).eval 1) = T.ι b := by rw [← eval_one_map, hΓ, eval_one_map, eval_gamma_one ev hγ]
    rw [← this]
    exact (Eq.congr_left (eval_one_map _ _)).trans (submodule_bound_of_compatible_valuations _)
  have k' : ∀ b : B, b ∈ RingHom.ker ψ ↔ ∀ i, w.valuation (T.ι ((γ b).coeff i)) < 1 := fun b =>
    Polynomial.ext_iff.trans (forall_congr' fun i => (Eq.congr_left (coeff_map _ i)).trans (cf b i ▸ submodule_bound_of_compatible_valuations _))
  have := RingHom.ker_isPrime ψ
  have le : RingHom.ker ψ ≤ RingHom.ker ((evalRingHom 1).comp ψ) := fun b hb =>
    (congrArg (evalRingHom 1) hb).trans (map_zero _)
  refine (k' ⟨g, h⟩).mp ((le.eq_or_lt.resolve_right fun lt => (Ideal.IsIntegral.under_lt_under (R := m.A V ⊤) lt).not_ge
    fun a ha => Ideal.span_le.mpr ?_ ((hw a).2.mp ((k _).mp ha))).ge ((k _).mpr l)) j
  rintro a ⟨b, hb, e⟩
  refine (k' _).mpr fun i => ?_
  have : γ a.1 = C a.1 := e ▸ γ.commutes b
  show w.valuation (T.ι ((γ a.1).coeff i)) < 1
  rw [this, coeff_C]
  split_ifs
  exacts [(hw a).2.mpr (Ideal.subset_span ⟨b, hb, e⟩), by simp]

end finite_scale_index.valuation_polynomial_data_1.ValuationSubrings
